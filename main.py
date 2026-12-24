"""KenKen prototype: arithmetic cage GAC + bitboard hidden singles.

Differences from v3 (packed-option GAC for every cage):
- m=2 '+'/'-' cages: O(1) bit-reflect/shift arc consistency, no options.
- m=2 '*'/'/' cages: lazily-filled partner-union tables (mask -> union).
- m=3 '+' cages: sumset/reflect GAC (conflicts ignored, weaker but cheap);
  m=3 '*' cages: packed options as in v3.
- m>=4: bounds propagation; only '+' cages convert to packed options
  after initial propagation (space <= 1024), '*' stays on bounds
  (retry converts everything if search exceeds node budget).
- Hidden singles + naked-single peer removal via per-(unit,value)
  cell bitboards: sole-cell lookup and peer iteration touch only
  cells still containing the value, instead of packed count codes
  plus unit rescans / full peer lists.
- No heavy module-level tables: REV/MINV/MAXV/POP are bytes literals,
  per-n structures built lazily; all-given puzzles short-circuit.
"""
import os
from functools import reduce
from operator import or_

OP_TABLE = bytes.maketrans(b"+-*/=", b"56789")
DIGITS = bytes.maketrans(bytes([1,2,4,8,16,32,64,128]), b"12345678")
POP = b'\x00\x01\x01\x02\x01\x02\x02\x03\x01\x02\x02\x03\x02\x03\x03\x04\x01\x02\x02\x03\x02\x03\x03\x04\x02\x03\x03\x04\x03\x04\x04\x05\x01\x02\x02\x03\x02\x03\x03\x04\x02\x03\x03\x04\x03\x04\x04\x05\x02\x03\x03\x04\x03\x04\x04\x05\x03\x04\x04\x05\x04\x05\x05\x06\x01\x02\x02\x03\x02\x03\x03\x04\x02\x03\x03\x04\x03\x04\x04\x05\x02\x03\x03\x04\x03\x04\x04\x05\x03\x04\x04\x05\x04\x05\x05\x06\x02\x03\x03\x04\x03\x04\x04\x05\x03\x04\x04\x05\x04\x05\x05\x06\x03\x04\x04\x05\x04\x05\x05\x06\x04\x05\x05\x06\x05\x06\x06\x07\x01\x02\x02\x03\x02\x03\x03\x04\x02\x03\x03\x04\x03\x04\x04\x05\x02\x03\x03\x04\x03\x04\x04\x05\x03\x04\x04\x05\x04\x05\x05\x06\x02\x03\x03\x04\x03\x04\x04\x05\x03\x04\x04\x05\x04\x05\x05\x06\x03\x04\x04\x05\x04\x05\x05\x06\x04\x05\x05\x06\x05\x06\x06\x07\x02\x03\x03\x04\x03\x04\x04\x05\x03\x04\x04\x05\x04\x05\x05\x06\x03\x04\x04\x05\x04\x05\x05\x06\x04\x05\x05\x06\x05\x06\x06\x07\x03\x04\x04\x05\x04\x05\x05\x06\x04\x05\x05\x06\x05\x06\x06\x07\x04\x05\x05\x06\x05\x06\x06\x07\x05\x06\x06\x07\x06\x07\x07\x08'
REV = b'\x00\x80@\xc0 \xa0`\xe0\x10\x90P\xd00\xb0p\xf0\x08\x88H\xc8(\xa8h\xe8\x18\x98X\xd88\xb8x\xf8\x04\x84D\xc4$\xa4d\xe4\x14\x94T\xd44\xb4t\xf4\x0c\x8cL\xcc,\xacl\xec\x1c\x9c\\\xdc<\xbc|\xfc\x02\x82B\xc2"\xa2b\xe2\x12\x92R\xd22\xb2r\xf2\n\x8aJ\xca*\xaaj\xea\x1a\x9aZ\xda:\xbaz\xfa\x06\x86F\xc6&\xa6f\xe6\x16\x96V\xd66\xb6v\xf6\x0e\x8eN\xce.\xaen\xee\x1e\x9e^\xde>\xbe~\xfe\x01\x81A\xc1!\xa1a\xe1\x11\x91Q\xd11\xb1q\xf1\t\x89I\xc9)\xa9i\xe9\x19\x99Y\xd99\xb9y\xf9\x05\x85E\xc5%\xa5e\xe5\x15\x95U\xd55\xb5u\xf5\r\x8dM\xcd-\xadm\xed\x1d\x9d]\xdd=\xbd}\xfd\x03\x83C\xc3#\xa3c\xe3\x13\x93S\xd33\xb3s\xf3\x0b\x8bK\xcb+\xabk\xeb\x1b\x9b[\xdb;\xbb{\xfb\x07\x87G\xc7\'\xa7g\xe7\x17\x97W\xd77\xb7w\xf7\x0f\x8fO\xcf/\xafo\xef\x1f\x9f_\xdf?\xbf\x7f\xff'
MINV = b'\x00\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x05\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x06\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x05\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x07\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x05\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x06\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x05\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x08\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x05\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x06\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x05\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x07\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x05\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x06\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x05\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01'
MAXV = b'\x00\x01\x02\x02\x03\x03\x03\x03\x04\x04\x04\x04\x04\x04\x04\x04\x05\x05\x05\x05\x05\x05\x05\x05\x05\x05\x05\x05\x05\x05\x05\x05\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08'
VAL = {1:1,2:2,4:3,8:4,16:5,32:6,64:7,128:8}
_per_n = {}
_partner = {}   # (op,target,n,conf) -> (tab_a, tab_b, part_a, part_b, union_mask)
_divmask = {}
_templates3 = {}  # m3 * options
_values_of = {}
_cache = _partner

def clear_caches():
    _partner.clear(); _divmask.clear(); _templates3.clear(); _per_n.clear(); _values_of.clear()

def per_n(n):
    hit = _per_n.get(n)
    if hit is not None: return hit
    rows = [tuple(r*n+c for c in range(n)) for r in range(n)]
    cols = [tuple(r*n+c for r in range(n)) for c in range(n)]
    units = rows + cols
    cell_units = [(r, n+c) for r in range(n) for c in range(n)]
    board_info = [(r*9, 1<<c, (n+c)*9, 1<<r)
                  for r in range(n) for c in range(n)]
    hit = (units, cell_units, board_info)
    _per_n[n] = hit
    return hit

def partner_tables(op, target, n, conf):
    """m=2 * or / : tab_a[mask_b]=union of a partners, tab_b[mask_a]=union of b.
    Entries computed lazily (-1 sentinel)."""
    key = (op,target,n,conf)
    hit = _partner.get(key)
    if hit is not None: return hit
    part_a = [0]*9; part_b = [0]*9; union = 0
    for a in range(1,n+1):
        if op == 7:  # *
            if target % a: continue
            b = target//a
            if b > n or (conf and a == b): continue
        else:  # /
            bs = []
            if a*target <= n: bs.append(a*target)
            if a % target == 0: bs.append(a//target)
            for b in bs:
                if conf and a == b: continue
                part_a[b] |= 1<<(a-1)
                part_b[a] |= 1<<(b-1)
                union |= 1<<(a-1)
            continue
        if conf and a == b: continue
        part_a[b] |= 1<<(a-1)
        part_b[a] |= 1<<(b-1)
        union |= 1<<(a-1)
    hit = ([-1]*256, [-1]*256, part_a, part_b, union)
    _partner[key] = hit
    return hit

def div_mask(target, n):
    key = (target<<4)|n
    hit = _divmask.get(key)
    if hit is None:
        hit = 0
        for v in range(1,n+1):
            if target % v == 0: hit |= 1<<(v-1)
        _divmask[key] = hit
    return hit

def options3_mul(target, n, c01, c02, c12):
    key = (target,n,c01,c02,c12)
    hit = _templates3.get(key)
    if hit is not None: return hit
    opts = []; append = opts.append
    for a in range(1,n+1):
        if target % a: continue
        rest = target//a
        ba = 1<<(a-1)
        for b in range(1,n+1):
            if rest % b: continue
            c = rest//b
            if c > n: continue
            if (c01 and a==b) or (c02 and a==c) or (c12 and b==c): continue
            append(ba | (1<<(b-1))<<8 | (1<<(c-1))<<16)
    _templates3[key] = opts
    return opts

class _Retry(Exception): pass

def solve(n, cage_info, cage_opts,
          cell_cage, masks, threshold=1024, node_budget=60, convert_mul=False):
    ncells = n*n; full = (1<<n)-1
    units, cell_units, board_info = per_n(n)
    ncages = len(cage_info)
    inq = [0]*(ncages+ncells)
    epoch = [0]

    def propagate(masks, cage_opts, proc, counts, singles, stack):
        epoch[0] += 1; ep = epoch[0]
        append = stack.append; pop = stack.pop
        cage_info_l = cage_info
        cell_cage_l = cell_cage; inq_l = inq; ncages_l = ncages
        units_l = units; cell_units_l = cell_units
        board_info_l = board_info
        rev_l = REV
        minv_l = MINV; maxv_l = MAXV; val_l = VAL; n_l = n
        mins = [0]*5; maxs = [0]*5
        while stack:
            item = pop(); inq_l[item] = 0
            if item >= ncages_l:
                cell = item - ncages_l
                mask = masks[cell]; old = proc[cell]
                if mask == old: continue
                if not mask: return False
                proc[cell] = mask
                removed = old & ~mask
                rbase, cbit, cbase, rbit = board_info_l[cell]
                if removed:
                    mm = removed
                    while mm:
                        b = mm & -mm; mm ^= b
                        v = val_l[b]
                        idx = rbase + v
                        board = counts[idx] & ~cbit; counts[idx] = board
                        if not board: return False
                        if board & (board-1) == 0:
                            sole = units_l[rbase//9][board.bit_length()-1]
                            if masks[sole] & b and masks[sole] != b:
                                masks[sole] = b
                                q = ncages_l+sole
                                if inq_l[q] != ep: inq_l[q]=ep; append(q)
                                ci2 = cell_cage_l[sole]
                                if ci2 >= 0 and inq_l[ci2] != ep:
                                    inq_l[ci2]=ep; append(ci2)
                        idx = cbase + v
                        board = counts[idx] & ~rbit; counts[idx] = board
                        if not board: return False
                        if board & (board-1) == 0:
                            sole = units_l[cbase//9][board.bit_length()-1]
                            if masks[sole] & b and masks[sole] != b:
                                masks[sole] = b
                                q = ncages_l+sole
                                if inq_l[q] != ep: inq_l[q]=ep; append(q)
                                ci2 = cell_cage_l[sole]
                                if ci2 >= 0 and inq_l[ci2] != ep:
                                    inq_l[ci2]=ep; append(ci2)
                if mask & (mask-1) == 0 and old & (old-1):
                    ru, cu = cell_units_l[cell]
                    if singles[ru] & mask or singles[cu] & mask: return False
                    singles[ru] |= mask; singles[cu] |= mask
                    nmask = ~mask
                    v = val_l[mask]
                    board = counts[rbase+v] & ~cbit
                    while board:
                        pb = board & -board; board ^= pb
                        peer = units_l[ru][pb.bit_length()-1]
                        pm = masks[peer]
                        if pm & mask:
                            new = pm & nmask
                            if not new: return False
                            masks[peer] = new
                            q = ncages_l+peer
                            if inq_l[q] != ep: inq_l[q]=ep; append(q)
                            ci2 = cell_cage_l[peer]
                            if ci2 >= 0 and inq_l[ci2] != ep:
                                inq_l[ci2]=ep; append(ci2)
                    board = counts[cbase+v] & ~rbit
                    while board:
                        pb = board & -board; board ^= pb
                        peer = units_l[cu][pb.bit_length()-1]
                        pm = masks[peer]
                        if pm & mask:
                            new = pm & nmask
                            if not new: return False
                            masks[peer] = new
                            q = ncages_l+peer
                            if inq_l[q] != ep: inq_l[q]=ep; append(q)
                            ci2 = cell_cage_l[peer]
                            if ci2 >= 0 and inq_l[ci2] != ep:
                                inq_l[ci2]=ep; append(ci2)
                continue
            ci = item
            cells, op, target, aux = cage_info_l[ci]; m = len(cells)
            if m == 2:
                c0, c1 = cells
                A = masks[c0]; B = masks[c1]
                if op == 5:  # +
                    rB = rev_l[B]; rA = rev_l[A]
                    if target <= 9:
                        s = 9-target; nA = A & (rB >> s); nB = B & (rA >> s)
                    else:
                        s = target-9; nA = A & (rB << s); nB = B & (rA << s)
                    if aux:  # conf: clear a==b==target/2
                        nA &= ~aux; nB &= ~aux
                elif op == 6:  # -
                    nA = A & ((B >> target) | (B << target))
                    nB = B & ((A >> target) | (A << target))
                else:  # * or / partner tables
                    tab_a, tab_b, part_a, part_b, _u = aux
                    nA = tab_a[B]
                    if nA < 0:
                        nA = 0; mm = B
                        while mm:
                            b = mm & -mm; mm ^= b
                            nA |= part_a[val_l[b]]
                        tab_a[B] = nA
                    nA &= A
                    nB = tab_b[A]
                    if nB < 0:
                        nB = 0; mm = A
                        while mm:
                            b = mm & -mm; mm ^= b
                            nB |= part_b[val_l[b]]
                        tab_b[A] = nB
                    nB &= B
                if not nA or not nB: return False
                if nA != A:
                    masks[c0] = nA; q = ncages_l+c0
                    if inq_l[q] != ep: inq_l[q]=ep; append(q)
                if nB != B:
                    masks[c1] = nB; q = ncages_l+c1
                    if inq_l[q] != ep: inq_l[q]=ep; append(q)
                continue
            if m == 3 and op == 5:  # + sumset GAC (conflicts ignored: weaker)
                c0, c1, c2 = cells
                A = masks[c0]; B = masks[c1]; C = masks[c2]
                rA = rev_l[A]; rB = rev_l[B]; rC = rev_l[C]
                nA = 0; mm = B
                while mm:
                    b = mm & -mm; mm ^= b
                    # c in C, a = target-b-c ; iterate via shifted rev trick:
                    # values a with target-b-a in C  <=> a in reflect(C, target-b)
                    t = target - val_l[b]
                    if t <= 9: nA |= rC >> (9-t) if t >= 1 else 0
                    else: nA |= rC << (t-9)
                nA &= A
                nB = 0; mm = A
                while mm:
                    b = mm & -mm; mm ^= b
                    t = target - val_l[b]
                    if t <= 9: nB |= rC >> (9-t) if t >= 1 else 0
                    else: nB |= rC << (t-9)
                nB &= B
                nC = 0; mm = A
                while mm:
                    b = mm & -mm; mm ^= b
                    t = target - val_l[b]
                    if t <= 9: nC |= rB >> (9-t) if t >= 1 else 0
                    else: nC |= rB << (t-9)
                nC &= C
                if not nA or not nB or not nC: return False
                if nA != A:
                    masks[c0] = nA; q = ncages_l+c0
                    if inq_l[q] != ep: inq_l[q]=ep; append(q)
                if nB != B:
                    masks[c1] = nB; q = ncages_l+c1
                    if inq_l[q] != ep: inq_l[q]=ep; append(q)
                if nC != C:
                    masks[c2] = nC; q = ncages_l+c2
                    if inq_l[q] != ep: inq_l[q]=ep; append(q)
                continue
            opts = cage_opts[ci]
            if opts is None:
                # big cage bounds (+ or *)
                dm = aux  # divisor mask for *, 0 for +
                changed = True
                while changed:
                    changed = False
                    if op == 5:
                        smin = 0; smax = 0; min_mn = 9; max_mx = 0
                        for i, cell in enumerate(cells):
                            mask = masks[cell]
                            mn = minv_l[mask]; mx = maxv_l[mask]
                            mins[i] = mn; maxs[i] = mx; smin += mn; smax += mx
                            if mn < min_mn: min_mn = mn
                            if mx > max_mx: max_mx = mx
                        if smin > target or smax < target: return False
                        if target-smax+max_mx <= 1 and target-smin+min_mn >= n_l:
                            break
                        for i, cell in enumerate(cells):
                            lo = target - (smax - maxs[i]); hi = target - (smin - mins[i])
                            if lo < 1: lo = 1
                            if hi > n_l: hi = n_l
                            if lo > hi: return False
                            mask = masks[cell]
                            new = mask & ((1<<hi) - (1<<(lo-1)))
                            if not new: return False
                            if new != mask:
                                masks[cell] = new; changed = True
                                q = ncages_l+cell
                                if inq_l[q] != ep: inq_l[q]=ep; append(q)
                    else:
                        pmin = 1; pmax = 1; min_mn = 9; max_mx = 0
                        for i, cell in enumerate(cells):
                            mask = masks[cell]
                            mn = minv_l[mask]; mx = maxv_l[mask]
                            mins[i] = mn; maxs[i] = mx; pmin *= mn; pmax *= mx
                            if mn < min_mn: min_mn = mn
                            if mx > max_mx: max_mx = mx
                        if pmin > target or pmax < target: return False
                        if target//(pmin//min_mn) >= n_l and \
                                -(-target//(pmax//max_mx)) <= 1:
                            break
                        for i, cell in enumerate(cells):
                            hi = target // (pmin // mins[i])
                            lo = -(-target // (pmax // maxs[i]))
                            if lo < 1: lo = 1
                            if hi > n_l: hi = n_l
                            if lo > hi: return False
                            mask = masks[cell]
                            new = mask & ((1<<hi) - (1<<(lo-1)))
                            if not new: return False
                            if new != mask:
                                masks[cell] = new; changed = True
                                q = ncages_l+cell
                                if inq_l[q] != ep: inq_l[q]=ep; append(q)
                continue
            # options GAC (m3 *, converted big cages)
            allowed = 0; shift = 0
            for cell in cells:
                allowed |= masks[cell] << shift; shift += 8
            forbidden = ~allowed
            kept = [o for o in opts if not o & forbidden]
            if not kept: return False
            if len(kept) == len(opts): continue
            cage_opts[ci] = kept
            union = reduce(or_, kept, 0)
            shift = 0
            for cell in cells:
                mask = masks[cell]
                new = mask & (union >> shift) & 255
                if not new: return False
                if new != mask:
                    masks[cell] = new; q = ncages_l+cell
                    if inq_l[q] != ep: inq_l[q]=ep; append(q)
                shift += 8
        return True

    nodes = [0]
    def search(masks, cage_opts, proc, counts, singles):
        nodes[0] += 1
        if nodes[0] > node_budget: raise _Retry
        best = -1; best_cnt = 99; best_mask = 0
        for cell, mask in enumerate(masks):
            cnt = POP[mask]
            if 1 < cnt < best_cnt:
                best_cnt = cnt; best = cell; best_mask = mask
                if cnt == 2: break
        if best < 0: return masks
        mm = best_mask
        while mm:
            b = mm & -mm; mm ^= b
            new_masks = masks[:]; new_masks[best] = b
            new_opts = cage_opts[:]; new_proc = proc[:]
            new_counts = counts[:]; new_singles = singles[:]
            stack = []
            ci = cell_cage[best]
            if ci >= 0: inq[ci] = epoch[0]+1; stack.append(ci)
            q = ncages+best; inq[q] = epoch[0]+1; stack.append(q)
            if propagate(new_masks, new_opts, new_proc, new_counts,
                         new_singles, stack):
                got = search(new_masks, new_opts, new_proc, new_counts,
                             new_singles)
                if got is not None: return got
        return None

    proc = [full]*ncells
    counts = [(1<<n)-1]*(18*n)
    singles = [0]*(2*n)
    inq[:ncages] = [1]*ncages
    stack = sorted(range(ncages), key=lambda ci: len(cage_info[ci][0]), reverse=True)
    for cell, mask in enumerate(masks):
        if mask != full:
            q = ncages+cell; inq[q] = 1; stack.append(q)
    if not propagate(masks, cage_opts, proc, counts, singles, stack):
        return None
    # convert big cages to options if space small
    stack = []
    for ci in range(ncages):
        cells, op, target, aux = cage_info[ci]
        if cage_opts[ci] is not None or len(cells) < 4 or (op == 7 and not convert_mul): continue
        space = 1
        for cell in cells: space *= POP[masks[cell]]
        if space > threshold: continue
        m = len(cells)
        vals = []
        for cell in cells:
            mask = masks[cell]
            vt = _values_of.get(mask)
            if vt is None:
                vt = tuple(v for v in range(1,9) if mask >> (v-1) & 1)
                _values_of[mask] = vt
            vals.append(vt)
        rc = [(cell//n, cell%n) for cell in cells]
        confs = [[j for j in range(i) if rc[j][0] == rc[i][0] or rc[j][1] == rc[i][1]]
                 for i in range(m)]
        opts = []; cur = [0]*m
        if op == 5:
            def rec(pos, rem, code, m=m, vals=vals, confs=confs, cur=cur, opts=opts, n=n):
                if pos == m:
                    if rem == 0: opts.append(code)
                    return
                left = m-pos-1
                lo = rem-left*n; hi = rem-left
                for v in vals[pos]:
                    if v < lo or v > hi: continue
                    for j in confs[pos]:
                        if cur[j] == v: break
                    else:
                        cur[pos] = v
                        rec(pos+1, rem-v, code | (1 << (8*pos+v-1)))
        else:
            powers = [n**i for i in range(m)]
            def rec(pos, rem, code, m=m, vals=vals, confs=confs, cur=cur, opts=opts, powers=powers):
                if pos == m:
                    if rem == 1: opts.append(code)
                    return
                lo = -(-rem // powers[m-pos-1])
                for v in vals[pos]:
                    if v < lo or v > rem or rem % v: continue
                    for j in confs[pos]:
                        if cur[j] == v: break
                    else:
                        cur[pos] = v
                        rec(pos+1, rem//v, code | (1 << (8*pos+v-1)))
        rec(0, target, 0)
        if not opts: return None
        cage_opts[ci] = opts
        union = reduce(or_, opts, 0)
        for i, cell in enumerate(cells):
            new = masks[cell] & (union >> (8*i)) & 255
            if new != masks[cell]:
                masks[cell] = new; q = ncages+cell
                inq[q] = epoch[0]+1; stack.append(q)
        inq[ci] = epoch[0]+1; stack.append(ci)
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
    pos = 1; total = nums[0]
    answers = []
    for _ in range(total):
        n = nums[pos]; k = nums[pos+1]; pos += 2
        full = (1<<n)-1
        masks = [full]*(n*n)
        cage_info = []; cage_opts = []
        cell_cage = [-1]*(n*n)
        givens = 0
        for _ in range(k):
            op = nums[pos]; target = nums[pos+1]; m = nums[pos+2]; pos += 3
            if m == 1:
                cell = nums[pos]*n + nums[pos+1]; pos += 2
                masks[cell] = 1 << (target-1); givens += 1
                continue
            ci = len(cage_info)
            if m == 2:
                r0 = nums[pos]; c0 = nums[pos+1]; r1 = nums[pos+2]; c1 = nums[pos+3]
                pos += 4
                cells = (r0*n+c0, r1*n+c1)
                cell_cage[cells[0]] = ci; cell_cage[cells[1]] = ci
                conf = (r0 == r1 or c0 == c1)
                if op == 5:
                    lo = target-n; hi = target-1
                    if lo < 1: lo = 1
                    if hi > n: hi = n
                    union = (1<<hi) - (1<<(lo-1)) if lo <= hi else 0
                    aux = (1 << (target//2 - 1)) if conf and target % 2 == 0 \
                        and 1 <= target//2 <= n else 0
                elif op == 6:
                    union = ((1 << (n-target)) - 1) | (full & ~((1<<target)-1)) \
                        if target < n else 0
                    aux = 0
                else:
                    aux = partner_tables(op, target, n, conf)
                    union = aux[4]
                cage_info.append((cells, op, target, aux)); cage_opts.append(None)
                masks[cells[0]] &= union; masks[cells[1]] &= union
            elif m == 3:
                r0 = nums[pos]; c0 = nums[pos+1]; r1 = nums[pos+2]; c1 = nums[pos+3]
                r2 = nums[pos+4]; c2 = nums[pos+5]; pos += 6
                cells = (r0*n+c0, r1*n+c1, r2*n+c2)
                for cell in cells: cell_cage[cell] = ci
                if op == 5:
                    lo = target-2*n; hi = target-2
                    if lo < 1: lo = 1
                    if hi > n: hi = n
                    union = (1<<hi) - (1<<(lo-1)) if lo <= hi else 0
                    cage_opts.append(None)
                else:
                    union = div_mask(target, n)
                    cage_opts.append(options3_mul(
                        target, n,
                        r0==r1 or c0==c1, r0==r2 or c0==c2, r1==r2 or c1==c2))
                cage_info.append((cells, op, target, 0))
                for cell in cells: masks[cell] &= union
            else:
                cells = []
                for _ in range(m):
                    cells.append(nums[pos]*n + nums[pos+1]); pos += 2
                cells = tuple(cells)
                for cell in cells: cell_cage[cell] = ci
                if op == 5:
                    lo = target-(m-1)*n; hi = target-(m-1)
                    if lo < 1: lo = 1
                    if hi > n: hi = n
                    union = (1<<hi) - (1<<(lo-1)) if lo <= hi else 0
                    aux = 0
                else:
                    union = div_mask(target, n)
                    aux = union
                cage_info.append((cells, op, target, aux)); cage_opts.append(None)
                for cell in cells: masks[cell] &= union
        if givens == n*n:
            answers.append(bytes(masks).translate(DIGITS)); continue
        try:
            solved = solve(n, cage_info, cage_opts, cell_cage, masks[:])
        except _Retry:
            solved = solve(n, cage_info, cage_opts, cell_cage, masks[:],
                           threshold=1<<62, node_budget=1<<62, convert_mul=True)
        answers.append(bytes(solved).translate(DIGITS))
    out_name = name[:-3] + ".out" if name.endswith(".in") else name + ".out"
    with open(os.path.join(out_dir, out_name), "wb") as f:
        f.write(b"\n".join(answers) + b"\n")

main()
