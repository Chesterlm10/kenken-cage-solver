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
RANGE_MASK = [0] * 100
for _lo in range(1, 10):
    _m = 0
    for _hi in range(_lo, 9):
        _m |= 1 << (_hi - 1)
        RANGE_MASK[_lo * 10 + _hi] = _m
DIGITS = bytes.maketrans(bytes([1, 2, 4, 8, 16, 32, 64, 128]),
                         b"12345678")
# operator bytes -> digit codes 5..9 (+ - * / =), one translate pass
OP_TABLE = bytes.maketrans(b"+-*/=", b"56789")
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
DEC = [sum(1 << (4 * (v - 1)) for v in VALUES[mask])
       for mask in range(256)]
SHIFT_BIT = [tuple((4 * (v - 1), 1 << (v - 1)) for v in VALUES[mask])
             for mask in range(256)]
PEER_MASK = [None] + [
    [((((1 << n) - 1) << (r * n))
      | sum(1 << (rr * n + c) for rr in range(n)))
     ^ (1 << (r * n + c))
     for r in range(n) for c in range(n)]
    for n in range(1, 9)
]
BIT0 = (0, 1, 2, 4, 8, 16, 32, 64, 128)
BIT1 = tuple(b << 8 for b in BIT0)
BIT2 = tuple(b << 16 for b in BIT0)
_templates = {}
_div_masks = {}


def div_mask(target, n):
    key = (target << 4) | n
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
        key = (m << 34) | (conf_code << 22) | (target << 10) | (op << 4) | n
    hit = _templates.get(key)
    if hit is not None:
        return hit
    options = []
    append = options.append
    if m == 2:
        conf = conf_code & 2
        if op == 6:  # -
            for a in range(1, n + 1):
                b = a + target
                if b <= n:
                    append(BIT0[a] | BIT1[b])
                    append(BIT0[b] | BIT1[a])
        elif op == 8:  # /
            for a in range(1, n + 1):
                b = a * target
                if b <= n and (b != a or not conf):
                    append(BIT0[a] | BIT1[b])
                    if b != a:
                        append(BIT0[b] | BIT1[a])
        elif op == 5:  # +
            for a in range(1, n + 1):
                b = target - a
                if 1 <= b <= n and (a != b or not conf):
                    append(BIT0[a] | BIT1[b])
        else:  # *
            for a in range(1, n + 1):
                if target % a == 0:
                    b = target // a
                    if 1 <= b <= n and (a != b or not conf):
                        append(BIT0[a] | BIT1[b])
    elif m == 3:
        c01 = conf_code >> 5 & 1
        c02 = conf_code >> 10 & 1
        c12 = conf_code >> 11 & 1
        if op == 5:  # +
            for a in range(max(1, target - 2 * n), min(n, target - 2) + 1):
                for b in range(max(1, target - a - n),
                               min(n, target - a - 1) + 1):
                    c = target - a - b
                    if 1 <= c <= n and not (c01 and a == b) \
                            and not (c02 and a == c) \
                            and not (c12 and b == c):
                        append(BIT0[a] | BIT1[b] | BIT2[c])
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
                        append(BIT0[a] | BIT1[b] | BIT2[c])
    else:
        plus = op == 5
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


def solve(n, cage_cells, cage_opts_in, cage_bounds,
          cell_cage, masks, threshold=2048, node_budget=45):
    ncells = n * n
    full = (1 << n) - 1
    units = UNITS[n]
    cell_units = CELL_UNITS[n]
    peers = PEERS[n]
    cage_opts = cage_opts_in[:]
    ncages = len(cage_cells)
    inq = [0] * (ncages + ncells)
    epoch = [0]

    # Event-driven propagation. Stack items are cage indices, or
    # ncages + cell for a cell whose mask shrank since last processed
    # (proc_mask). Row/column effects are handled at shrink time:
    # per-unit value counts (packed 4 bits each) spot hidden singles
    # when a count falls to 1, and a new singleton removes its value
    # from all peers. No whole-unit rescans.
    def propagate(masks, cage_opts, proc_mask, count_codes,
                  unit_singles, stack):
        epoch[0] += 1
        ep = epoch[0]
        append = stack.append
        pop = stack.pop
        cage_cells_l = cage_cells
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
        mins = [0] * 5
        maxs = [0] * 5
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
                    return False
                proc_mask[cell] = mask
                removed = old & ~mask
                if removed:
                    dec = DEC[removed]
                    for u in cell_units_l[cell]:
                        code = count_codes[u] - dec
                        count_codes[u] = code
                        for shift, bit in SHIFT_BIT[removed]:
                            cnt = (code >> shift) & 15
                            if cnt == 0:
                                return False
                            if cnt == 1:
                                sole = -1
                                for c in units_l[u]:
                                    if masks[c] & bit:
                                        sole = c
                                        break
                                if sole < 0:
                                    return False
                                if masks[sole] != bit:
                                    masks[sole] = bit
                                    q = ncages_l + sole
                                    if inq_l[q] != ep:
                                        inq_l[q] = ep
                                        append(q)
                                    ci = cell_cage_l[sole]
                                    if ci >= 0 and inq_l[ci] != ep:
                                        inq_l[ci] = ep
                                        append(ci)
                if mask & (mask - 1) == 0 and old & (old - 1):
                    for u in cell_units_l[cell]:
                        if unit_singles[u] & mask:
                            return False
                        unit_singles[u] |= mask
                    for peer in peers_l[cell]:
                        pm = masks[peer]
                        if pm & mask:
                            new = pm & ~mask
                            if not new:
                                return False
                            masks[peer] = new
                            q = ncages_l + peer
                            if inq_l[q] != ep:
                                inq_l[q] = ep
                                append(q)
                            ci = cell_cage_l[peer]
                            if ci >= 0 and inq_l[ci] != ep:
                                inq_l[ci] = ep
                                append(ci)
                continue
            ci = item
            cells = cage_cells_l[ci]
            if cage_opts[ci] is None:
                # big cage on bounds until conversion (see solve)
                op, target, dm, _conf = cage_bounds_l[ci]
                changed = True
                while changed:
                    changed = False
                    if op == 5:  # + bounds
                        sum_min = 0
                        sum_max = 0
                        for i, cell in enumerate(cells):
                            mask = masks[cell]
                            mn = minv[mask]
                            mx = maxv[mask]
                            mins[i] = mn
                            maxs[i] = mx
                            sum_min += mn
                            sum_max += mx
                        if sum_min > target or sum_max < target:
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
                                return False
                            new = mask & range_mask[lo * 10 + hi]
                            if not new:
                                return False
                            if new != mask:
                                masks[cell] = new
                                changed = True
                                q = ncages_l + cell
                                if inq_l[q] != ep:
                                    inq_l[q] = ep
                                    append(q)
                    else:  # * bounds + divisor
                        prod_min = 1
                        prod_max = 1
                        for i, cell in enumerate(cells):
                            mask = masks[cell]
                            mn = minv[mask]
                            mx = maxv[mask]
                            mins[i] = mn
                            maxs[i] = mx
                            prod_min *= mn
                            prod_max *= mx
                        if prod_min > target or prod_max < target:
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
                                return False
                            new = mask & dm & range_mask[lo * 10 + hi]
                            if not new:
                                return False
                            if new != mask:
                                masks[cell] = new
                                changed = True
                                q = ncages_l + cell
                                if inq_l[q] != ep:
                                    inq_l[q] = ep
                                    append(q)
                continue
            opts = cage_opts[ci]
            m = len(cells)
            if m == 2:
                allowed = masks[cells[0]] | masks[cells[1]] << 8
            elif m == 3:
                allowed = (masks[cells[0]] | masks[cells[1]] << 8
                           | masks[cells[2]] << 16)
            else:
                allowed = 0
                shift = 0
                for cell in cells:
                    allowed |= masks[cell] << shift
                    shift += 8
            forbidden = ~allowed
            opts_len = len(opts)
            kept = [o for o in opts if not o & forbidden]
            if not kept:
                return False
            if len(kept) == opts_len:
                continue
            cage_opts[ci] = kept
            union_code = reduce(or_, kept, 0)
            if m == 2:
                cell = cells[0]
                mask = masks[cell]
                new = mask & union_code & 255
                if not new:
                    return False
                if new != mask:
                    masks[cell] = new
                    q = ncages_l + cell
                    if inq_l[q] != ep:
                        inq_l[q] = ep
                        append(q)
                cell = cells[1]
                mask = masks[cell]
                new = mask & (union_code >> 8) & 255
                if not new:
                    return False
                if new != mask:
                    masks[cell] = new
                    q = ncages_l + cell
                    if inq_l[q] != ep:
                        inq_l[q] = ep
                        append(q)
            else:
                shift = 0
                for cell in cells:
                    mask = masks[cell]
                    new = mask & (union_code >> shift) & 255
                    if not new:
                        return False
                    if new != mask:
                        masks[cell] = new
                        q = ncages_l + cell
                        if inq_l[q] != ep:
                            inq_l[q] = ep
                            append(q)
                    shift += 8
        return True

    nodes = [0]

    def search(masks, cage_opts, proc_mask, count_codes, unit_singles):
        nodes[0] += 1
        if nodes[0] > node_budget:
            raise _Retry
        best = -1
        best_cnt = 99
        best_mask = 0
        best_deg = 1 << 30
        for cell, mask in enumerate(masks):
            cnt = POP[mask]
            if cnt > 1:
                ci = cell_cage[cell]
                deg = len(cage_opts[ci]) if ci >= 0 and cage_opts[ci] else 999
                score = cnt * 20 + deg
                if score < best_deg:
                    best_cnt = cnt
                    best = cell
                    best_mask = mask
                    best_deg = score
                    if cnt == 2 and deg <= 3:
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
                inq[ci] = epoch[0] + 1
                stack.append(ci)
            q = ncages + best
            inq[q] = epoch[0] + 1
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
    stack = [ci for _, ci in sorted(
        ((len(cage_opts[ci]) if cage_opts[ci] is not None else 1 << 30, ci)
         for ci in range(ncages)), reverse=True)]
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
        if cage_opts[ci] is not None:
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
        cage_opts[ci] = options
        for i, cell in enumerate(cells):
            new = masks[cell] & unions[i]
            if new != masks[cell]:
                masks[cell] = new
                inq[ncages + cell] = epoch[0] + 1
                stack.append(ncages + cell)
        inq[ci] = epoch[0] + 1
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
    data = data.translate(OP_TABLE)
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
        peer_mask = PEER_MASK[n]
        cage_cells = []
        cage_opts = []
        cage_bounds = []
        cell_cage = [-1] * (n * n)
        givens = []
        templates_get = _templates.get
        for _ in range(k):
            op = nums[pos]
            target = nums[pos + 1]
            m = nums[pos + 2]
            pos += 3
            if m == 1:
                cell = nums[pos] * n + nums[pos + 1]
                pos += 2
                masks[cell] = 1 << (target - 1)
                givens.append(cell)
                continue
            cells = []
            append_cell = cells.append
            for _ in range(m):
                append_cell(nums[pos] * n + nums[pos + 1])
                pos += 2
            if m == 2:
                conf_code = 2 if peer_mask[cells[0]] >> cells[1] & 1 else 0
            elif m == 3:
                conf_code = 0
                if peer_mask[cells[0]] >> cells[1] & 1:
                    conf_code |= 1 << 5
                if peer_mask[cells[0]] >> cells[2] & 1:
                    conf_code |= 1 << 10
                if peer_mask[cells[1]] >> cells[2] & 1:
                    conf_code |= 1 << 11
            else:
                conf_code = 0
                for i in range(m):
                    pm = peer_mask[cells[i]]
                    for j in range(i):
                        if pm >> cells[j] & 1:
                            conf_code |= 1 << (i * 5 + j)
                ci = len(cage_cells)
                cage_cells.append(tuple(cells))
                cage_opts.append(None)
                dm = div_mask(target, n) if op == 7 else 0
                cage_bounds.append((op, target, dm, conf_code))
                if op == 5:
                    lo = target - (m - 1) * n
                    hi = target - (m - 1)
                    union = RANGE_MASK[max(lo, 1) * 10 + min(hi, n)] \
                        if lo <= n and hi >= 1 else 0
                else:
                    union = dm
                for cell in cells:
                    cell_cage[cell] = ci
                    masks[cell] &= union
                continue
            key = (m << 34) | (conf_code << 22) | (target << 10) \
                | (op << 4) | n
            tmpl = templates_get(key)
            if tmpl is None:
                tmpl = make_template(op, target, m, n, conf_code)
            ci = len(cage_cells)
            cage_cells.append(tuple(cells))
            options, unions = tmpl
            cage_opts.append(options)
            cage_bounds.append(None)
            for i, cell in enumerate(cells):
                cell_cage[cell] = ci
                masks[cell] &= unions[i]
        # remove given values from peers up front: big-cage option
        # generation is restricted to these initial masks
        peers_n = PEERS[n]
        for cell in givens:
            bit = masks[cell]
            for peer in peers_n[cell]:
                masks[peer] &= ~bit
        try:
            solved = solve(n, cage_cells, cage_opts, cage_bounds,
                           cell_cage, masks[:])
        except _Retry:
            # bounds propagation was too weak for this puzzle:
            # restart converting every big cage to GAC options
            solved = solve(n, cage_cells, cage_opts, cage_bounds,
                           cell_cage, masks[:],
                           threshold=1 << 62, node_budget=1 << 62)
        answers.append(bytes(solved).translate(DIGITS))
    out_name = name[:-3] + ".out" if name.endswith(".in") else name + ".out"
    with open(os.path.join(out_dir, out_name), "wb") as f:
        f.write(b"\n".join(answers) + b"\n")


main()
