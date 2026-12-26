"""KenKen solver: cage arc consistency + bitboard hidden singles.

m=2 +/- cages use O(1) bit reflect/shift; m=2 */ use lazily filled
partner-union tables; m=3 + uses sumset reflect; m=3 * uses packed
options; m>=4 uses bounds, converting + cages (and, on retry, *)
to packed options when the tuple space is small. Row/column value
bitboards give hidden singles and singleton peer removal touching
only cells still holding the value. Branch on fewest candidates (largest cage on ties), values descending.
"""
import os

OP_TABLE = bytes.maketrans(b"+-*/=", b"56789")
DIGITS = bytes.maketrans(bytes([1, 2, 4, 8, 16, 32, 64, 128]), b"12345678")
REV = bytes(((i & 1) << 7) | ((i & 2) << 5) | ((i & 4) << 3) | ((i & 8) << 1)
            | ((i & 16) >> 1) | ((i & 32) >> 3) | ((i & 64) >> 5)
            | ((i & 128) >> 7) for i in range(256))
POP = bytes(i.bit_count() for i in range(256))
VALB = [0] * 129
BITPOS = [0] * 256
for _i in range(8):
    VALB[1 << _i] = _i + 1
    BITPOS[1 << _i] = _i
_per_n = {}
_partner = {}
_divmask = {}
_opts3 = {}
_values_of = [None] * 256


def per_n(n):
    hit = _per_n.get(n)
    if hit is not None:
        return hit
    rows = [tuple(r * n + c for c in range(n)) for r in range(n)]
    cols = [tuple(r * n + c for r in range(n)) for c in range(n)]
    # per cell: row board base, col bit, col board base, row bit,
    # row unit, col unit, row index, col unit index
    board_info = [(r * 9, 1 << c, (n + c) * 9, 1 << r, rows[r], cols[c], r, n + c)
                  for r in range(n) for c in range(n)]
    hit = board_info
    _per_n[n] = hit
    return hit


def partner_tables(op, target, n, conf):
    key = ((op * 512 + target) * 9 + n) * 2 + conf
    hit = _partner.get(key)
    if hit is not None:
        return hit
    part_a = [0] * 9
    part_b = [0] * 9
    union = 0
    for a in range(1, n + 1):
        if op == 7:  # *
            if target % a:
                continue
            b = target // a
            if b > n or (conf and a == b):
                continue
            part_a[b] |= 1 << (a - 1)
            part_b[a] |= 1 << (b - 1)
            union |= 1 << (a - 1)
        else:  # /
            if a * target <= n and not (conf and a == a * target):
                b = a * target
                part_a[b] |= 1 << (a - 1)
                part_b[a] |= 1 << (b - 1)
                union |= 1 << (a - 1)
            if a % target == 0:
                b = a // target
                if not (conf and a == b):
                    part_a[b] |= 1 << (a - 1)
                    part_b[a] |= 1 << (b - 1)
                    union |= 1 << (a - 1)
    hit = ([-1] * 256, [-1] * 256, part_a, part_b, union)
    _partner[key] = hit
    return hit


def div_mask(target, n):
    key = (target << 4) | n
    hit = _divmask.get(key)
    if hit is None:
        hit = 0
        for v in range(1, n + 1):
            if target % v == 0:
                hit |= 1 << (v - 1)
        _divmask[key] = hit
    return hit


def options3_mul(target, n, c01, c02, c12):
    key = ((((target * 9 + n) * 2 + c01) * 2 + c02) * 2 + c12)
    hit = _opts3.get(key)
    if hit is not None:
        return hit
    opts = []
    append = opts.append
    for a in range(1, n + 1):
        if target % a:
            continue
        rest = target // a
        ba = 1 << (a - 1)
        for b in range(1, n + 1):
            if rest % b:
                continue
            c = rest // b
            if c > n:
                continue
            if (c01 and a == b) or (c02 and a == c) or (c12 and b == c):
                continue
            append(ba | (1 << (b - 1)) << 8 | (1 << (c - 1)) << 16)
    _opts3[key] = opts
    return opts


class _Retry(Exception):
    pass


def solve(n, cage_cells, cage_op, cage_target, cage_aux, cage_opts,
          cell_cage, masks, threshold=1024, node_budget=60, convert_mul=False):
    ncells = n * n
    full = (1 << n) - 1
    board_info = per_n(n)
    ncages = len(cage_cells)
    inq = [0] * (ncages + ncells)
    epoch = [0]

    def propagate(masks, cage_opts, proc, counts, singles, stack):
        epoch[0] += 1
        ep = epoch[0]
        append = stack.append
        pop = stack.pop
        cells_l = cage_cells
        op_l = cage_op
        target_l = cage_target
        aux_l = cage_aux
        cell_cage_l = cell_cage
        inq_l = inq
        ncages_l = ncages
        board_info_l = board_info
        rev_l = REV
        valb_l = VALB
        bitpos_l = BITPOS
        n_l = n
        mins = [0] * 5
        maxs = [0] * 5
        while stack:
            item = pop()
            inq_l[item] = 0
            if item >= ncages_l:
                cell = item - ncages_l
                mask = masks[cell]
                old = proc[cell]
                if mask == old:
                    continue
                if not mask:
                    return False
                proc[cell] = mask
                removed = old & ~mask
                rbase, cbit, cbase, rbit, runit, cunit, ru, cu = board_info_l[cell]
                if removed:
                    mm = removed
                    while mm:
                        b = mm & -mm
                        mm ^= b
                        v = valb_l[b]
                        idx = rbase + v
                        board = counts[idx] & ~cbit
                        counts[idx] = board
                        if not board:
                            return False
                        if board & (board - 1) == 0:
                            sole = runit[bitpos_l[board]]
                            if masks[sole] & b and masks[sole] != b:
                                masks[sole] = b
                                q = ncages_l + sole
                                if inq_l[q] != ep:
                                    inq_l[q] = ep
                                    append(q)
                                ci2 = cell_cage_l[sole]
                                if ci2 >= 0 and inq_l[ci2] != ep:
                                    inq_l[ci2] = ep
                                    append(ci2)
                        idx = cbase + v
                        board = counts[idx] & ~rbit
                        counts[idx] = board
                        if not board:
                            return False
                        if board & (board - 1) == 0:
                            sole = cunit[bitpos_l[board]]
                            if masks[sole] & b and masks[sole] != b:
                                masks[sole] = b
                                q = ncages_l + sole
                                if inq_l[q] != ep:
                                    inq_l[q] = ep
                                    append(q)
                                ci2 = cell_cage_l[sole]
                                if ci2 >= 0 and inq_l[ci2] != ep:
                                    inq_l[ci2] = ep
                                    append(ci2)
                if mask & (mask - 1) == 0 and old & (old - 1):
                    if singles[ru] & mask or singles[cu] & mask:
                        return False
                    singles[ru] |= mask
                    singles[cu] |= mask
                    nmask = ~mask
                    v = valb_l[mask]
                    board = counts[rbase + v] & ~cbit
                    while board:
                        pb = board & -board
                        board ^= pb
                        peer = runit[bitpos_l[pb]]
                        pm = masks[peer]
                        if pm & mask:
                            new = pm & nmask
                            if not new:
                                return False
                            masks[peer] = new
                            q = ncages_l + peer
                            if inq_l[q] != ep:
                                inq_l[q] = ep
                                append(q)
                            ci2 = cell_cage_l[peer]
                            if ci2 >= 0 and inq_l[ci2] != ep:
                                inq_l[ci2] = ep
                                append(ci2)
                    board = counts[cbase + v] & ~rbit
                    while board:
                        pb = board & -board
                        board ^= pb
                        peer = cunit[bitpos_l[pb]]
                        pm = masks[peer]
                        if pm & mask:
                            new = pm & nmask
                            if not new:
                                return False
                            masks[peer] = new
                            q = ncages_l + peer
                            if inq_l[q] != ep:
                                inq_l[q] = ep
                                append(q)
                            ci2 = cell_cage_l[peer]
                            if ci2 >= 0 and inq_l[ci2] != ep:
                                inq_l[ci2] = ep
                                append(ci2)
                continue
            ci = item
            cells = cells_l[ci]
            m = len(cells)
            op = op_l[ci]
            target = target_l[ci]
            if m == 2:
                c0, c1 = cells
                A = masks[c0]
                B = masks[c1]
                if op == 5:  # +
                    rB = rev_l[B]
                    rA = rev_l[A]
                    if target <= 9:
                        s = 9 - target
                        nA = A & (rB >> s)
                        nB = B & (rA >> s)
                    else:
                        s = target - 9
                        nA = A & (rB << s)
                        nB = B & (rA << s)
                    aux = aux_l[ci]
                    if aux:  # conf: clear a == b == target/2
                        nA &= ~aux
                        nB &= ~aux
                elif op == 6:  # -
                    nA = A & ((B >> target) | (B << target))
                    nB = B & ((A >> target) | (A << target))
                else:  # * or / partner tables
                    tab_a, tab_b, part_a, part_b, _u = aux_l[ci]
                    nA = tab_a[B]
                    if nA < 0:
                        nA = 0
                        mm = B
                        while mm:
                            b = mm & -mm
                            mm ^= b
                            nA |= part_a[valb_l[b]]
                        tab_a[B] = nA
                    nA &= A
                    nB = tab_b[A]
                    if nB < 0:
                        nB = 0
                        mm = A
                        while mm:
                            b = mm & -mm
                            mm ^= b
                            nB |= part_b[valb_l[b]]
                        tab_b[A] = nB
                    nB &= B
                if not nA or not nB:
                    return False
                if nA != A:
                    masks[c0] = nA
                    q = ncages_l + c0
                    if inq_l[q] != ep:
                        inq_l[q] = ep
                        append(q)
                if nB != B:
                    masks[c1] = nB
                    q = ncages_l + c1
                    if inq_l[q] != ep:
                        inq_l[q] = ep
                        append(q)
                continue
            if m == 3 and op == 5:  # + : a valid iff target-a in sumset(B,C)
                c0, c1, c2 = cells
                A = masks[c0]
                B = masks[c1]
                C = masks[c2]
                # sumset bits: bit s set iff s = x + y, x in X, y in Y
                sBC = 0
                mm = B
                while mm:
                    b = mm & -mm
                    mm ^= b
                    sBC |= C << valb_l[b]
                sAC = 0
                mm = A
                while mm:
                    b = mm & -mm
                    mm ^= b
                    sAC |= C << valb_l[b]
                sAB = 0
                mm = A
                while mm:
                    b = mm & -mm
                    mm ^= b
                    sAB |= B << valb_l[b]
                # reflect: value a kept iff bit (target-a) of sumset set;
                # rev16(s) has bit (16-s); shift so bit (a-1) aligns
                if target <= 17:
                    sh = 17 - target
                    nA = A & (((rev_l[sBC & 255] << 8) | rev_l[sBC >> 8]) >> sh)
                    nB = B & (((rev_l[sAC & 255] << 8) | rev_l[sAC >> 8]) >> sh)
                    nC = C & (((rev_l[sAB & 255] << 8) | rev_l[sAB >> 8]) >> sh)
                else:
                    sh = target - 17
                    nA = A & (((rev_l[sBC & 255] << 8) | rev_l[sBC >> 8]) << sh)
                    nB = B & (((rev_l[sAC & 255] << 8) | rev_l[sAC >> 8]) << sh)
                    nC = C & (((rev_l[sAB & 255] << 8) | rev_l[sAB >> 8]) << sh)
                if not nA or not nB or not nC:
                    return False
                if nA != A:
                    masks[c0] = nA
                    q = ncages_l + c0
                    if inq_l[q] != ep:
                        inq_l[q] = ep
                        append(q)
                if nB != B:
                    masks[c1] = nB
                    q = ncages_l + c1
                    if inq_l[q] != ep:
                        inq_l[q] = ep
                        append(q)
                if nC != C:
                    masks[c2] = nC
                    q = ncages_l + c2
                    if inq_l[q] != ep:
                        inq_l[q] = ep
                        append(q)
                continue
            opts = cage_opts[ci]
            if opts is None:
                # big cage bounds (+ or *)
                changed = True
                while changed:
                    changed = False
                    if op == 5:
                        smin = 0
                        smax = 0
                        min_mn = 9
                        max_mx = 0
                        for i, cell in enumerate(cells):
                            mask = masks[cell]
                            mn = valb_l[mask & -mask]
                            mx = mask.bit_length()
                            mins[i] = mn
                            maxs[i] = mx
                            smin += mn
                            smax += mx
                            if mn < min_mn:
                                min_mn = mn
                            if mx > max_mx:
                                max_mx = mx
                        if smin > target or smax < target:
                            return False
                        if target - smax + max_mx <= 1 and target - smin + min_mn >= n_l:
                            break
                        for i, cell in enumerate(cells):
                            lo = target - (smax - maxs[i])
                            hi = target - (smin - mins[i])
                            if lo < 1:
                                lo = 1
                            if hi > n_l:
                                hi = n_l
                            if lo > hi:
                                return False
                            mask = masks[cell]
                            new = mask & ((1 << hi) - (1 << (lo - 1)))
                            if not new:
                                return False
                            if new != mask:
                                masks[cell] = new
                                changed = True
                                q = ncages_l + cell
                                if inq_l[q] != ep:
                                    inq_l[q] = ep
                                    append(q)
                    else:
                        pmin = 1
                        pmax = 1
                        min_mn = 9
                        max_mx = 0
                        for i, cell in enumerate(cells):
                            mask = masks[cell]
                            mn = valb_l[mask & -mask]
                            mx = mask.bit_length()
                            mins[i] = mn
                            maxs[i] = mx
                            pmin *= mn
                            pmax *= mx
                            if mn < min_mn:
                                min_mn = mn
                            if mx > max_mx:
                                max_mx = mx
                        if pmin > target or pmax < target:
                            return False
                        if target // (pmin // min_mn) >= n_l and \
                                -(-target // (pmax // max_mx)) <= 1:
                            break
                        for i, cell in enumerate(cells):
                            hi = target // (pmin // mins[i])
                            lo = -(-target // (pmax // maxs[i]))
                            if lo < 1:
                                lo = 1
                            if hi > n_l:
                                hi = n_l
                            if lo > hi:
                                return False
                            mask = masks[cell]
                            new = mask & ((1 << hi) - (1 << (lo - 1)))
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
            # options GAC (m3 *, converted big cages)
            allowed = 0
            shift = 0
            for cell in cells:
                allowed |= masks[cell] << shift
                shift += 8
            forbidden = ~allowed
            kept = [o for o in opts if not o & forbidden]
            if not kept:
                return False
            if len(kept) == len(opts):
                continue
            cage_opts[ci] = kept
            union = 0
            for o in kept:
                union |= o
            shift = 0
            for cell in cells:
                mask = masks[cell]
                new = mask & (union >> shift) & 255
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

    def search(masks, cage_opts, proc, counts, singles):
        nodes[0] += 1
        if nodes[0] > node_budget:
            raise _Retry
        best = -1
        best_cnt = 99
        best_mask = 0
        best_deg = -1
        for cell, mask in enumerate(masks):
            cnt = POP[mask]
            if 1 < cnt <= best_cnt:
                ci = cell_cage[cell]
                deg = len(cage_cells[ci]) if ci >= 0 else 1
                if cnt < best_cnt or deg > best_deg:
                    best_cnt = cnt
                    best = cell
                    best_mask = mask
                    best_deg = deg
        if best < 0:
            return masks
        mm = best_mask
        while mm:
            b = 1 << (mm.bit_length() - 1)
            mm ^= b
            new_masks = masks[:]
            new_masks[best] = b
            new_opts = cage_opts[:]
            new_proc = proc[:]
            new_counts = counts[:]
            new_singles = singles[:]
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

    proc = [full] * ncells
    counts = [(1 << n) - 1] * (18 * n)
    singles = [0] * (2 * n)
    # initial stack: largest cages at the bottom, m=2 popped first,
    # given cells on top (popped before any cage)
    buckets = [[], [], [], []]
    for ci in range(ncages):
        buckets[len(cage_cells[ci]) - 2].append(ci)
        inq[ci] = 1
    stack = buckets[3] + buckets[2] + buckets[1] + buckets[0]
    for cell, mask in enumerate(masks):
        if mask != full:
            q = ncages + cell
            inq[q] = 1
            stack.append(q)
    if not propagate(masks, cage_opts, proc, counts, singles, stack):
        return None
    # convert big cages to options if space small
    stack = []
    for ci in range(ncages):
        cells = cage_cells[ci]
        if cage_opts[ci] is not None or len(cells) < 4:
            continue
        op = cage_op[ci]
        if op == 7 and not convert_mul:
            continue
        space = 1
        for cell in cells:
            space *= POP[masks[cell]]
        if space > threshold:
            continue
        target = cage_target[ci]
        m = len(cells)
        vals = []
        for cell in cells:
            mask = masks[cell]
            vt = _values_of[mask]
            if vt is None:
                vt = tuple(v for v in range(1, 9) if mask >> (v - 1) & 1)
                _values_of[mask] = vt
            vals.append(vt)
        rc = [(cell // n, cell % n) for cell in cells]
        confs = [[j for j in range(i) if rc[j][0] == rc[i][0] or rc[j][1] == rc[i][1]]
                 for i in range(m)]
        opts = []
        cur = [0] * m
        if op == 5:
            def rec(pos, rem, code, m=m, vals=vals, confs=confs, cur=cur,
                    opts=opts, n=n):
                if pos == m:
                    if rem == 0:
                        opts.append(code)
                    return
                left = m - pos - 1
                lo = rem - left * n
                hi = rem - left
                for v in vals[pos]:
                    if v < lo or v > hi:
                        continue
                    for j in confs[pos]:
                        if cur[j] == v:
                            break
                    else:
                        cur[pos] = v
                        rec(pos + 1, rem - v, code | (1 << (8 * pos + v - 1)))
        else:
            powers = [n ** i for i in range(m)]

            def rec(pos, rem, code, m=m, vals=vals, confs=confs, cur=cur,
                    opts=opts, powers=powers):
                if pos == m:
                    if rem == 1:
                        opts.append(code)
                    return
                lo = -(-rem // powers[m - pos - 1])
                for v in vals[pos]:
                    if v < lo or v > rem or rem % v:
                        continue
                    for j in confs[pos]:
                        if cur[j] == v:
                            break
                    else:
                        cur[pos] = v
                        rec(pos + 1, rem // v, code | (1 << (8 * pos + v - 1)))
        rec(0, target, 0)
        if not opts:
            return None
        cage_opts[ci] = opts
        union = 0
        for o in opts:
            union |= o
        for i, cell in enumerate(cells):
            new = masks[cell] & (union >> (8 * i)) & 255
            if new != masks[cell]:
                masks[cell] = new
                q = ncages + cell
                inq[q] = epoch[0] + 1
                stack.append(q)
        inq[ci] = epoch[0] + 1
        stack.append(ci)
    if stack and not propagate(masks, cage_opts, proc, counts, singles, stack):
        return None
    return search(masks, cage_opts, proc, counts, singles)


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    name = os.listdir(in_dir)[0]
    with open(os.path.join(in_dir, name), "rb") as f:
        data = f.read()
    nums = list(map(int, data.translate(OP_TABLE).split()))
    pos = 1
    total = nums[0]
    answers = []
    for _ in range(total):
        n = nums[pos]
        k = nums[pos + 1]
        pos += 2
        full = (1 << n) - 1
        masks = [full] * (n * n)
        cage_cells = []
        cage_op = []
        cage_target = []
        cage_aux = []
        cage_opts = []
        cell_cage = [-1] * (n * n)
        givens = 0
        for _ in range(k):
            op = nums[pos]
            target = nums[pos + 1]
            m = nums[pos + 2]
            pos += 3
            if m == 1:
                cell = nums[pos] * n + nums[pos + 1]
                pos += 2
                masks[cell] = 1 << (target - 1)
                givens += 1
                continue
            ci = len(cage_cells)
            if m == 2:
                r0 = nums[pos]
                c0 = nums[pos + 1]
                r1 = nums[pos + 2]
                c1 = nums[pos + 3]
                pos += 4
                cells = (r0 * n + c0, r1 * n + c1)
                cell_cage[cells[0]] = ci
                cell_cage[cells[1]] = ci
                conf = (r0 == r1 or c0 == c1)
                if op == 5:
                    lo = target - n
                    hi = target - 1
                    if lo < 1:
                        lo = 1
                    if hi > n:
                        hi = n
                    union = (1 << hi) - (1 << (lo - 1)) if lo <= hi else 0
                    aux = (1 << (target // 2 - 1)) if conf and target % 2 == 0 \
                        and 1 <= target // 2 <= n else 0
                elif op == 6:
                    union = ((1 << (n - target)) - 1) | (full & ~((1 << target) - 1)) \
                        if target < n else 0
                    aux = 0
                else:
                    aux = partner_tables(op, target, n, conf)
                    union = aux[4]
                cage_cells.append(cells)
                cage_op.append(op)
                cage_target.append(target)
                cage_aux.append(aux)
                cage_opts.append(None)
                masks[cells[0]] &= union
                masks[cells[1]] &= union
            elif m == 3:
                r0 = nums[pos]
                c0 = nums[pos + 1]
                r1 = nums[pos + 2]
                c1 = nums[pos + 3]
                r2 = nums[pos + 4]
                c2 = nums[pos + 5]
                pos += 6
                cells = (r0 * n + c0, r1 * n + c1, r2 * n + c2)
                for cell in cells:
                    cell_cage[cell] = ci
                if op == 5:
                    lo = target - 2 * n
                    hi = target - 2
                    if lo < 1:
                        lo = 1
                    if hi > n:
                        hi = n
                    union = (1 << hi) - (1 << (lo - 1)) if lo <= hi else 0
                    cage_opts.append(None)
                else:
                    union = div_mask(target, n)
                    cage_opts.append(options3_mul(
                        target, n,
                        r0 == r1 or c0 == c1, r0 == r2 or c0 == c2,
                        r1 == r2 or c1 == c2))
                cage_cells.append(cells)
                cage_op.append(op)
                cage_target.append(target)
                cage_aux.append(0)
                for cell in cells:
                    masks[cell] &= union
            else:
                cells = []
                for _ in range(m):
                    cells.append(nums[pos] * n + nums[pos + 1])
                    pos += 2
                cells = tuple(cells)
                for cell in cells:
                    cell_cage[cell] = ci
                if op == 5:
                    lo = target - (m - 1) * n
                    hi = target - (m - 1)
                    if lo < 1:
                        lo = 1
                    if hi > n:
                        hi = n
                    union = (1 << hi) - (1 << (lo - 1)) if lo <= hi else 0
                    aux = 0
                else:
                    union = div_mask(target, n)
                    aux = union
                cage_cells.append(cells)
                cage_op.append(op)
                cage_target.append(target)
                cage_aux.append(aux)
                cage_opts.append(None)
                for cell in cells:
                    masks[cell] &= union
        if givens == n * n:
            answers.append(bytes(masks).translate(DIGITS))
            continue
        try:
            solved = solve(n, cage_cells, cage_op, cage_target, cage_aux,
                           cage_opts, cell_cage, masks[:])
        except _Retry:
            solved = solve(n, cage_cells, cage_op, cage_target, cage_aux,
                           cage_opts, cell_cage, masks[:],
                           threshold=1 << 62, node_budget=1 << 62,
                           convert_mul=True)
        answers.append(bytes(solved).translate(DIGITS))
    out_name = name[:-3] + ".out" if name.endswith(".in") else name + ".out"
    with open(os.path.join(out_dir, out_name), "wb") as f:
        f.write(b"\n".join(answers) + b"\n")


main()
