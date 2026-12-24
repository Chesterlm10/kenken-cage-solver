import os
from functools import reduce
from operator import or_

POP = [i.bit_count() for i in range(256)]
VALUES = [tuple(v for v in range(1, 9) if mask >> (v - 1) & 1)
          for mask in range(256)]
MINV = [0] * 256
MAXV = [0] * 256
for _mask in range(1, 256):
    _vals = VALUES[_mask]
    MINV[_mask] = _vals[0]
    MAXV[_mask] = _vals[-1]
RANGE_MASK = [[0] * 10 for _ in range(10)]
for _lo in range(1, 10):
    _m = 0
    for _hi in range(_lo, 9):
        _m |= 1 << (_hi - 1)
        RANGE_MASK[_lo][_hi] = _m
DIGITS = bytes.maketrans(bytes([1, 2, 4, 8, 16, 32, 64, 128]),
                         b"12345678")
ROWS = [None] + [[c // n for c in range(n * n)] for n in range(1, 9)]
COLS = [None] + [[c % n for c in range(n * n)] for n in range(1, 9)]
UNITS = [None] + [
    [tuple(r * n + c for c in range(n)) for r in range(n)]
    + [tuple(r * n + c for r in range(n)) for c in range(n)]
    for n in range(1, 9)
]
CELL_UNITS = [None] + [
    [(c // n, n + c % n) for c in range(n * n)] for n in range(1, 9)
]
PEERS = [None] + [
    [tuple([r * n + cc for cc in range(n) if cc != c]
           + [rr * n + c for rr in range(n) if rr != r])
     for r in range(n) for c in range(n)]
    for n in range(1, 9)
]
# per-unit value counts packed 4 bits per value, starting at n each
COUNT_CODE = [0] + [sum(n << (4 * (v - 1)) for v in range(1, n + 1))
                    for n in range(1, 9)]
_templates = {}
_div_masks = {}


def div_mask(target, n):
    key = (target, n)
    hit = _div_masks.get(key)
    if hit is None:
        hit = 0
        for v in range(1, n + 1):
            if target % v == 0:
                hit |= 1 << (v - 1)
        _div_masks[key] = hit
    return hit


def make_template(op, target, m, n, conf_code, allowed_code=0):
    """Cage options as packed ints, cached across puzzles.

    An option packs one bit per position: bit 8*i + (v-1) set when
    position i holds value v. Filtering a cage against current cell
    masks is then one AND per option against the packed allowed
    masks, and the union of surviving options gives each position's
    surviving values directly. Big cages (m>=4) start on bounds
    propagation and convert to packed options once initial
    propagation has shrunk their masks (see solve); generation is
    then restricted to those masks, which cuts the option count
    sharply, and their cache key includes the masks.
    Returns (options list, unions tuple).
    """
    if m >= 4:
        key = (op, target, m, n, conf_code, allowed_code)
    else:
        key = (op, target, m, n, conf_code)
    hit = _templates.get(key)
    if hit is not None:
        return hit
    options = []
    append = options.append
    if m == 2:
        conf = conf_code & 2
        if op == 45:  # -
            for a in range(1, n + 1):
                b = a + target
                if b <= n:
                    append((1 << (a - 1)) | (1 << (8 + b - 1)))
                    append((1 << (b - 1)) | (1 << (8 + a - 1)))
        elif op == 47:  # /
            for a in range(1, n + 1):
                b = a * target
                if b <= n and (b != a or not conf):
                    append((1 << (a - 1)) | (1 << (8 + b - 1)))
                    if b != a:
                        append((1 << (b - 1)) | (1 << (8 + a - 1)))
        elif op == 43:  # +
            for a in range(1, n + 1):
                b = target - a
                if 1 <= b <= n and (a != b or not conf):
                    append((1 << (a - 1)) | (1 << (8 + b - 1)))
        else:  # *
            for a in range(1, n + 1):
                if target % a == 0:
                    b = target // a
                    if 1 <= b <= n and (a != b or not conf):
                        append((1 << (a - 1)) | (1 << (8 + b - 1)))
    elif m == 3:
        c01 = conf_code >> 5 & 1
        c02 = conf_code >> 10 & 1
        c12 = conf_code >> 11 & 1
        if op == 43:  # +
            for a in range(max(1, target - 2 * n), min(n, target - 2) + 1):
                for b in range(max(1, target - a - n),
                               min(n, target - a - 1) + 1):
                    c = target - a - b
                    if 1 <= c <= n and not (c01 and a == b) \
                            and not (c02 and a == c) \
                            and not (c12 and b == c):
                        append((1 << (a - 1)) | (1 << (8 + b - 1))
                               | (1 << (16 + c - 1)))
        else:  # *
            for a in range(1, n + 1):
                if target % a:
                    continue
                rest = target // a
                for b in range(1, n + 1):
                    if rest % b:
                        continue
                    c = rest // b
                    if 1 <= c <= n and not (c01 and a == b) \
                            and not (c02 and a == c) \
                            and not (c12 and b == c):
                        append((1 << (a - 1)) | (1 << (8 + b - 1))
                               | (1 << (16 + c - 1)))
    else:
        plus = op == 43
        conflicts = [tuple(j for j in range(i)
                           if conf_code >> (i * 5 + j) & 1)
                     for i in range(m)]
        values = [VALUES[(allowed_code >> (8 * i)) & 255]
                  for i in range(m)]
        cur = [0] * m
        powers = [n ** i for i in range(m)]

        def rec(pos, rem, code):
            if pos == m:
                if rem == (0 if plus else 1):
                    append(code)
                return
            left = m - pos - 1
            conf = conflicts[pos]
            shift = 8 * pos
            if plus:
                lo = rem - left * n
                hi = rem - left
                for v in values[pos]:
                    if v < lo or v > hi:
                        continue
                    for j in conf:
                        if cur[j] == v:
                            break
                    else:
                        cur[pos] = v
                        rec(pos + 1, rem - v, code | (1 << (shift + v - 1)))
            else:
                lo = -(-rem // powers[left])
                for v in values[pos]:
                    if v < lo or v > rem or rem % v:
                        continue
                    for j in conf:
                        if cur[j] == v:
                            break
                    else:
                        cur[pos] = v
                        rec(pos + 1, rem // v, code | (1 << (shift + v - 1)))

        rec(0, target, 0)
    union_code = reduce(or_, options, 0)
    unions = tuple((union_code >> (8 * i)) & 255 for i in range(m))
    tmpl = (options, unions)
    _templates[key] = tmpl
    return tmpl


class _Retry(Exception):
    pass


def solve(n, cage_data, masks, threshold=1024, node_budget=30):
    ncells = n * n
    full = (1 << n) - 1
    units = UNITS[n]
    cell_units = CELL_UNITS[n]
    peers = PEERS[n]
    cage_cells = []
    cage_opts = []
    cage_kind = []  # 0 packed options, 1 big cage still on bounds
    cage_bounds = []
    cell_cage = [-1] * ncells
    for ci, (cells, tmpl, bounds) in enumerate(cage_data):
        cage_cells.append(cells)
        if tmpl is None:
            cage_kind.append(1)
            cage_opts.append(None)
            op, target, conf_code = bounds
            dm = div_mask(target, n) if op == 42 else 0
            cage_bounds.append((op, target, dm, conf_code))
            if op == 43:
                m = len(cells)
                lo = target - (m - 1) * n
                hi = target - (m - 1)
                union = RANGE_MASK[max(lo, 1)][min(hi, n)] \
                    if lo <= n and hi >= 1 else 0
            else:
                union = dm
            for cell in cells:
                cell_cage[cell] = ci
                masks[cell] &= union
        else:
            options, unions = tmpl
            cage_kind.append(0)
            cage_opts.append(options)
            cage_bounds.append(None)
            for i, cell in enumerate(cells):
                cell_cage[cell] = ci
                masks[cell] &= unions[i]
    ncages = len(cage_cells)
    inq = bytearray(ncages + ncells)

    # Event-driven propagation. Stack items are cage indices, or
    # ncages + cell for a cell whose mask shrank since last processed
    # (proc_mask). Row/column effects are handled at shrink time:
    # per-unit value counts (packed 4 bits each) spot hidden singles
    # when a count falls to 1, and a new singleton removes its value
    # from all peers. No whole-unit rescans.
    def propagate(masks, cage_opts, proc_mask, count_codes,
                  unit_singles, stack):
        append = stack.append
        pop = stack.pop
        values_table = VALUES
        cage_cells_l = cage_cells
        cage_kind_l = cage_kind
        cage_bounds_l = cage_bounds
        cell_cage_l = cell_cage
        inq_l = inq
        ncages_l = ncages
        cell_units_l = cell_units
        units_l = units
        peers_l = peers
        minv = MINV
        maxv = MAXV
        range_mask = RANGE_MASK
        while stack:
            item = pop()
            inq_l[item] = 0
            if item >= ncages_l:
                cell = item - ncages
                mask = masks[cell]
                old = proc_mask[cell]
                if mask == old:
                    continue
                if not mask:
                    for x in stack:
                        inq_l[x] = 0
                    return False
                proc_mask[cell] = mask
                removed = old & ~mask
                if removed:
                    for u in cell_units_l[cell]:
                        code = count_codes[u]
                        for v in values_table[removed]:
                            shift = 4 * (v - 1)
                            code -= 1 << shift
                            cnt = (code >> shift) & 15
                            if cnt == 0:
                                for x in stack:
                                    inq_l[x] = 0
                                return False
                            if cnt == 1:
                                bit = 1 << (v - 1)
                                sole = -1
                                for c in units_l[u]:
                                    if masks[c] & bit:
                                        sole = c
                                        break
                                if sole < 0:
                                    for x in stack:
                                        inq_l[x] = 0
                                    return False
                                if masks[sole] != bit:
                                    masks[sole] = bit
                                    q = ncages_l + sole
                                    if not inq_l[q]:
                                        inq_l[q] = 1
                                        append(q)
                                    ci = cell_cage_l[sole]
                                    if ci >= 0 and not inq_l[ci]:
                                        inq_l[ci] = 1
                                        append(ci)
                        count_codes[u] = code
                if mask & (mask - 1) == 0 and old & (old - 1):
                    for u in cell_units_l[cell]:
                        if unit_singles[u] & mask:
                            for x in stack:
                                inq_l[x] = 0
                            return False
                        unit_singles[u] |= mask
                    for peer in peers_l[cell]:
                        pm = masks[peer]
                        if pm & mask:
                            new = pm & ~mask
                            if not new:
                                for x in stack:
                                    inq_l[x] = 0
                                return False
                            masks[peer] = new
                            q = ncages_l + peer
                            if not inq_l[q]:
                                inq_l[q] = 1
                                append(q)
                            ci = cell_cage_l[peer]
                            if ci >= 0 and not inq_l[ci]:
                                inq_l[ci] = 1
                                append(ci)
                continue
            ci = item
            cells = cage_cells_l[ci]
            if cage_kind_l[ci] == 1:
                # big cage on bounds until conversion (see solve)
                op, target, dm, _conf = cage_bounds_l[ci]
                shrunk = []
                changed = True
                while changed:
                    changed = False
                    if op == 43:  # + bounds
                        sum_min = 0
                        sum_max = 0
                        mins = []
                        maxs = []
                        for cell in cells:
                            mask = masks[cell]
                            mn = minv[mask]
                            mx = maxv[mask]
                            mins.append(mn)
                            maxs.append(mx)
                            sum_min += mn
                            sum_max += mx
                        if sum_min > target or sum_max < target:
                            for x in stack:
                                inq_l[x] = 0
                            return False
                        for i, cell in enumerate(cells):
                            mask = masks[cell]
                            lo = target - (sum_max - maxs[i])
                            hi = target - (sum_min - mins[i])
                            if lo < 1:
                                lo = 1
                            if hi > n:
                                hi = n
                            if lo > hi:
                                for x in stack:
                                    inq_l[x] = 0
                                return False
                            new = mask & range_mask[lo][hi]
                            if not new:
                                for x in stack:
                                    inq_l[x] = 0
                                return False
                            if new != mask:
                                masks[cell] = new
                                changed = True
                                shrunk.append(cell)
                    else:  # * bounds + divisor
                        prod_min = 1
                        prod_max = 1
                        mins = []
                        maxs = []
                        for cell in cells:
                            mask = masks[cell]
                            mn = minv[mask]
                            mx = maxv[mask]
                            mins.append(mn)
                            maxs.append(mx)
                            prod_min *= mn
                            prod_max *= mx
                        if prod_min > target or prod_max < target:
                            for x in stack:
                                inq_l[x] = 0
                            return False
                        for i, cell in enumerate(cells):
                            mask = masks[cell]
                            rest_min = prod_min // mins[i]
                            rest_max = prod_max // maxs[i]
                            hi = target // rest_min
                            lo = -(-target // rest_max)
                            if lo < 1:
                                lo = 1
                            if hi > n:
                                hi = n
                            if lo > hi:
                                for x in stack:
                                    inq_l[x] = 0
                                return False
                            new = mask & dm & range_mask[lo][hi]
                            if not new:
                                for x in stack:
                                    inq_l[x] = 0
                                return False
                            if new != mask:
                                masks[cell] = new
                                changed = True
                                shrunk.append(cell)
                for cell in shrunk:
                    q = ncages_l + cell
                    if not inq_l[q]:
                        inq_l[q] = 1
                        append(q)
                continue
            opts = cage_opts[ci]
            if len(cells) == 2:
                allowed = masks[cells[0]] | masks[cells[1]] << 8
            elif len(cells) == 3:
                allowed = (masks[cells[0]] | masks[cells[1]] << 8
                           | masks[cells[2]] << 16)
            else:
                allowed = 0
                for i, cell in enumerate(cells):
                    allowed |= masks[cell] << (8 * i)
            forbidden = ~allowed
            kept = [o for o in opts if not o & forbidden]
            if not kept:
                for x in stack:
                    inq_l[x] = 0
                return False
            if len(kept) == len(opts):
                continue
            cage_opts[ci] = kept
            union_code = reduce(or_, kept, 0)
            for i, cell in enumerate(cells):
                mask = masks[cell]
                new = mask & ((union_code >> (8 * i)) & 255)
                if not new:
                    for x in stack:
                        inq_l[x] = 0
                    return False
                if new != mask:
                    masks[cell] = new
                    q = ncages_l + cell
                    if not inq_l[q]:
                        inq_l[q] = 1
                        append(q)
        return True

    nodes = [0]

    def search(masks, cage_opts, proc_mask, count_codes, unit_singles):
        nodes[0] += 1
        if nodes[0] > node_budget:
            raise _Retry
        best = -1
        best_cnt = 99
        best_mask = 0
        for cell in range(ncells):
            mask = masks[cell]
            cnt = POP[mask]
            if cnt > 1 and cnt < best_cnt:
                best_cnt = cnt
                best = cell
                best_mask = mask
                if cnt == 2:
                    break
        if best < 0:
            return masks
        mm = best_mask
        while mm:
            b = mm & -mm
            mm ^= b
            new_masks = masks[:]
            new_masks[best] = b
            new_opts = cage_opts[:]
            new_proc = proc_mask[:]
            new_counts = count_codes[:]
            new_singles = unit_singles[:]
            stack = []
            ci = cell_cage[best]
            if ci >= 0:
                inq[ci] = 1
                stack.append(ci)
            q = ncages + best
            inq[q] = 1
            stack.append(q)
            if propagate(new_masks, new_opts, new_proc, new_counts,
                         new_singles, stack):
                got = search(new_masks, new_opts, new_proc, new_counts,
                             new_singles)
                if got is not None:
                    return got
        return None

    proc_mask = [full] * ncells
    count_codes = [COUNT_CODE[n]] * (2 * n)
    unit_singles = [0] * (2 * n)
    stack = sorted(range(ncages),
                   key=lambda ci: len(cage_opts[ci])
                   if cage_opts[ci] is not None else 1 << 30,
                   reverse=True)
    for ci in stack:
        inq[ci] = 1
    for cell in range(ncells):
        if masks[cell] != full:
            q = ncages + cell
            inq[q] = 1
            stack.append(q)
    if not propagate(masks, cage_opts, proc_mask, count_codes,
                     unit_singles, stack):
        return None
    # Convert big cages from bounds to packed GAC options now that
    # initial propagation has shrunk their masks: generation
    # restricted to current masks is far cheaper than at parse time,
    # and stronger propagation pays in fewer search nodes. Done
    # before search, so it is valid for every branch. Cages whose
    # masks are still wide stay on bounds (exact at singletons).
    stack = []
    for ci in range(ncages):
        if cage_kind[ci] != 1:
            continue
        cells = cage_cells[ci]
        allowed_code = 0
        space = 1
        for i, cell in enumerate(cells):
            mask = masks[cell]
            allowed_code |= mask << (8 * i)
            space *= POP[mask]
        if space > threshold:
            continue
        op, target, dm, conf_code = cage_bounds[ci]
        options, unions = make_template(op, target, len(cells), n,
                                        conf_code, allowed_code)
        cage_kind[ci] = 0
        cage_opts[ci] = options
        for i, cell in enumerate(cells):
            new = masks[cell] & unions[i]
            if new != masks[cell]:
                masks[cell] = new
                q = ncages + cell
                if not inq[q]:
                    inq[q] = 1
                    stack.append(q)
        inq[ci] = 1
        stack.append(ci)
    if stack and not propagate(masks, cage_opts, proc_mask,
                               count_codes, unit_singles, stack):
        return None
    return search(masks, cage_opts, proc_mask, count_codes,
                  unit_singles)


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    name = os.listdir(in_dir)[0]
    with open(os.path.join(in_dir, name), "rb") as f:
        data = f.read()
    # operators sit at line starts; turn them into their byte values so
    # the whole file parses as ints in one C-level map
    data = (data.replace(b"\n+ ", b"\n43 ").replace(b"\n- ", b"\n45 ")
            .replace(b"\n* ", b"\n42 ").replace(b"\n/ ", b"\n47 ")
            .replace(b"\n= ", b"\n61 "))
    nums = list(map(int, data.split()))
    pos = 0
    total = nums[pos]
    pos += 1
    answers = []
    for _ in range(total):
        n = nums[pos]
        k = nums[pos + 1]
        pos += 2
        masks = [(1 << n) - 1] * (n * n)
        row_of = ROWS[n]
        col_of = COLS[n]
        raw = []
        givens = []
        for _ in range(k):
            op = nums[pos]
            target = nums[pos + 1]
            m = nums[pos + 2]
            pos += 3
            cells = []
            for _ in range(m):
                cells.append(nums[pos] * n + nums[pos + 1])
                pos += 2
            if op == 61:  # = given: no cage needed, units propagate it
                masks[cells[0]] = 1 << (target - 1)
                givens.append(cells[0])
            else:
                raw.append((op, target, m, cells))
        # remove given values from peers up front: big-cage option
        # generation is restricted to these initial masks
        for cell in givens:
            bit = masks[cell]
            for peer in PEERS[n][cell]:
                masks[peer] &= ~bit
        cage_data = []
        for op, target, m, cells in raw:
            allowed_code = 0
            if m == 2:
                conf_code = 2 if row_of[cells[0]] == row_of[cells[1]] \
                    or col_of[cells[0]] == col_of[cells[1]] else 0
            elif m == 3:
                conf_code = 0
                if row_of[cells[0]] == row_of[cells[1]] \
                        or col_of[cells[0]] == col_of[cells[1]]:
                    conf_code |= 1 << 5
                if row_of[cells[0]] == row_of[cells[2]] \
                        or col_of[cells[0]] == col_of[cells[2]]:
                    conf_code |= 1 << 10
                if row_of[cells[1]] == row_of[cells[2]] \
                        or col_of[cells[1]] == col_of[cells[2]]:
                    conf_code |= 1 << 11
            else:
                conf_code = 0
                for i in range(m):
                    ri = row_of[cells[i]]
                    ci_ = col_of[cells[i]]
                    for j in range(i):
                        if row_of[cells[j]] == ri \
                                or col_of[cells[j]] == ci_:
                            conf_code |= 1 << (i * 5 + j)
            if m >= 4:
                cage_data.append((tuple(cells), None,
                                  (op, target, conf_code)))
            else:
                cage_data.append((tuple(cells),
                                  make_template(op, target, m, n,
                                                conf_code, allowed_code),
                                  None))
        try:
            solved = solve(n, cage_data, masks[:])
        except _Retry:
            # bounds propagation was too weak for this puzzle:
            # restart converting every big cage to GAC options
            solved = solve(n, cage_data, masks[:],
                           threshold=1 << 62, node_budget=1 << 62)
        answers.append(bytes(solved).translate(DIGITS))
    out_name = name[:-3] + ".out" if name.endswith(".in") else name + ".out"
    with open(os.path.join(out_dir, out_name), "wb") as f:
        f.write(b"\n".join(answers) + b"\n")


main()
