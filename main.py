import os

BIT = (0, 1, 2, 4, 8, 16, 32, 64, 128)
POP = [i.bit_count() for i in range(256)]
VALUES = [tuple(v for v in range(1, 9) if mask & BIT[v]) for mask in range(256)]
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
_cache = {}


def gen_tuples(op, target, m, n, conf_code, allowed_code):
    # conf_code: bit i*5+j set when positions i>j share a row or column
    # allowed_code: per-position candidate masks packed 8 bits each (+ and *)
    if op == 43 or op == 42:
        key = (op, target, m, n, conf_code, allowed_code)
    else:
        key = (op, target, m, n, conf_code)
    hit = _cache.get(key)
    if hit is not None:
        return hit
    out = []
    if op == 61:  # =
        if 1 <= target <= n:
            out.append(bytes((target,)))
    elif op == 45:  # -
        for a in range(1, n + 1):
            b = a + target
            if b <= n:
                out.append(bytes((a, b)))
                out.append(bytes((b, a)))
    elif op == 47:  # /
        for a in range(1, n + 1):
            b = a * target
            if b <= n:
                out.append(bytes((a, b)))
                if b != a:
                    out.append(bytes((b, a)))
    else:
        cur = [0] * m
        plus = op == 43
        powers = [n ** i for i in range(m)]
        append = out.append
        conflicts = [
            tuple(j for j in range(i) if conf_code >> (i * 5 + j) & 1)
            for i in range(m)
        ]
        values = [VALUES[(allowed_code >> (8 * i)) & 255] for i in range(m)]

        def rec(pos, rem):
            if pos == m:
                if rem == (0 if plus else 1):
                    append(bytes(cur))
                return
            left = m - pos - 1
            conf = conflicts[pos]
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
                        rec(pos + 1, rem - v)
            else:
                cap = powers[left]
                lo = -(-rem // cap)
                for v in values[pos]:
                    if v < lo or v > rem or rem % v:
                        continue
                    for j in conf:
                        if cur[j] == v:
                            break
                    else:
                        cur[pos] = v
                        rec(pos + 1, rem // v)

        rec(0, target)
    unions = [0] * m
    for t in out:
        for i in range(m):
            unions[i] |= BIT[t[i]]
    result = (out, tuple(unions))
    _cache[key] = result
    return result


def solve(n, cages, init):
    ncells = n * n
    full = (1 << n) - 1
    masks = init[:]
    cage_cells = []
    cage_tuples = []
    cell_cage = [0] * ncells
    for ci, (cells, tuples, unions) in enumerate(cages):
        cage_cells.append(cells)
        cage_tuples.append(list(tuples))
        for i, cell in enumerate(cells):
            cell_cage[cell] = ci
            masks[cell] &= unions[i]
    units = UNITS[n]
    cell_units = CELL_UNITS[n]

    def propagate(masks, cage_tuples, cage_stack, unit_stack):
        in_cage = bytearray(len(cage_cells))
        in_unit = bytearray(2 * n)
        for x in cage_stack:
            in_cage[x] = 1
        for x in unit_stack:
            in_unit[x] = 1
        while cage_stack or unit_stack:
            while cage_stack:
                ci = cage_stack.pop()
                in_cage[ci] = 0
                cells = cage_cells[ci]
                m = len(cells)
                tuples = cage_tuples[ci]
                if m == 1:
                    cm = masks[cells[0]]
                    kept = [t for t in tuples if cm & BIT[t[0]]]
                elif m == 2:
                    m0 = masks[cells[0]]
                    m1 = masks[cells[1]]
                    kept = [t for t in tuples
                            if m0 & BIT[t[0]] and m1 & BIT[t[1]]]
                elif m == 3:
                    m0 = masks[cells[0]]
                    m1 = masks[cells[1]]
                    m2 = masks[cells[2]]
                    kept = [t for t in tuples
                            if m0 & BIT[t[0]] and m1 & BIT[t[1]]
                            and m2 & BIT[t[2]]]
                elif m == 4:
                    m0 = masks[cells[0]]
                    m1 = masks[cells[1]]
                    m2 = masks[cells[2]]
                    m3 = masks[cells[3]]
                    kept = [t for t in tuples
                            if m0 & BIT[t[0]] and m1 & BIT[t[1]]
                            and m2 & BIT[t[2]] and m3 & BIT[t[3]]]
                else:
                    m0 = masks[cells[0]]
                    m1 = masks[cells[1]]
                    m2 = masks[cells[2]]
                    m3 = masks[cells[3]]
                    m4 = masks[cells[4]]
                    kept = [t for t in tuples
                            if m0 & BIT[t[0]] and m1 & BIT[t[1]]
                            and m2 & BIT[t[2]] and m3 & BIT[t[3]]
                            and m4 & BIT[t[4]]]
                if not kept:
                    return False
                if len(kept) == len(tuples):
                    continue
                cage_tuples[ci] = kept
                unions = [0] * m
                for t in kept:
                    for i in range(m):
                        unions[i] |= BIT[t[i]]
                for i in range(m):
                    cell = cells[i]
                    new = masks[cell] & unions[i]
                    if not new:
                        return False
                    if new != masks[cell]:
                        masks[cell] = new
                        for u in cell_units[cell]:
                            if not in_unit[u]:
                                in_unit[u] = 1
                                unit_stack.append(u)
            while unit_stack:
                ui = unit_stack.pop()
                in_unit[ui] = 0
                unit = units[ui]
                once = 0
                twice = 0
                singles = 0
                for cell in unit:
                    mask = masks[cell]
                    if mask & (mask - 1) == 0:
                        if singles & mask:
                            return False
                        singles |= mask
                    twice |= once & mask
                    once |= mask
                if once != full:
                    return False
                hidden = once & ~twice & ~singles
                for cell in unit:
                    mask = masks[cell]
                    if mask & (mask - 1):
                        new = mask & ~singles
                        if not new:
                            return False
                        if new != mask:
                            masks[cell] = new
                            ci = cell_cage[cell]
                            if not in_cage[ci]:
                                in_cage[ci] = 1
                                cage_stack.append(ci)
                            for u in cell_units[cell]:
                                if not in_unit[u]:
                                    in_unit[u] = 1
                                    unit_stack.append(u)
                while hidden:
                    b = hidden & -hidden
                    hidden ^= b
                    for cell in unit:
                        if masks[cell] & b:
                            if masks[cell] & (masks[cell] - 1) == 0 \
                                    and masks[cell] != b:
                                return False
                            if masks[cell] != b:
                                masks[cell] = b
                                ci = cell_cage[cell]
                                if not in_cage[ci]:
                                    in_cage[ci] = 1
                                    cage_stack.append(ci)
                                for u in cell_units[cell]:
                                    if not in_unit[u]:
                                        in_unit[u] = 1
                                        unit_stack.append(u)
                            break
        return True

    def search(masks, cage_tuples):
        best = -1
        best_cnt = 99
        best_mask = 0
        for cell in range(ncells):
            mask = masks[cell]
            if not mask:
                return None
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
            new_tuples = cage_tuples[:]
            ci = cell_cage[best]
            if propagate(new_masks, new_tuples, [ci], list(cell_units[best])):
                got = search(new_masks, new_tuples)
                if got is not None:
                    return got
        return None

    if not propagate(masks, cage_tuples,
                     list(range(len(cage_cells))), list(range(2 * n))):
        return None
    return search(masks, cage_tuples)


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    name = os.listdir(in_dir)[0]
    with open(os.path.join(in_dir, name), "rb") as f:
        toks = f.read().split()
    pos = 0
    total = int(toks[pos])
    pos += 1
    answers = []
    for _ in range(total):
        n = int(toks[pos])
        k = int(toks[pos + 1])
        pos += 2
        raw = []
        init = [(1 << n) - 1] * (n * n)
        for _ in range(k):
            op = toks[pos][0]
            target = int(toks[pos + 1])
            m = int(toks[pos + 2])
            pos += 3
            cells = []
            for _ in range(m):
                cells.append(int(toks[pos]) * n + int(toks[pos + 1]))
                pos += 2
            raw.append((op, target, m, cells))
            if op == 61:
                init[cells[0]] = BIT[target]
        # remove given values from row/col peers
        row_of = ROWS[n]
        col_of = COLS[n]
        for op, target, m, cells in raw:
            if op == 61:
                bit = BIT[target]
                given = cells[0]
                r0 = row_of[given] * n
                for c in range(n):
                    cell = r0 + c
                    if cell != given:
                        init[cell] &= ~bit
                c0 = col_of[given]
                for r in range(n):
                    cell = r * n + c0
                    if cell != given:
                        init[cell] &= ~bit
        cages = []
        for op, target, m, cells in raw:
            conf_code = 0
            allowed_code = 0
            for i in range(m):
                allowed_code |= init[cells[i]] << (8 * i)
                ri = row_of[cells[i]]
                ci_ = col_of[cells[i]]
                for j in range(i):
                    if row_of[cells[j]] == ri or col_of[cells[j]] == ci_:
                        conf_code |= 1 << (i * 5 + j)
            tuples, unions = gen_tuples(op, target, m, n,
                                        conf_code, allowed_code)
            cages.append((tuple(cells), tuples, unions))
        masks = solve(n, cages, init)
        answers.append("".join(str(mask.bit_length()) for mask in masks))
    out_name = name[:-3] + ".out" if name.endswith(".in") else name + ".out"
    with open(os.path.join(out_dir, out_name), "w") as f:
        f.write("\n".join(answers) + "\n")


main()
