import os

OP_TABLE = bytes.maketrans(b"+-*/=", b"56789")
DIGITS = bytes.maketrans(bytes([1, 2, 4, 8, 16, 32, 64, 128]), b"12345678")
REV = bytes(int(bin(i)[2:].zfill(8)[::-1], 2) for i in range(256))
POP = bytes(i.bit_count() for i in range(256))
db = bytes((i & -i).bit_length() for i in range(256))
dc = bytes(i.bit_length() for i in range(256))
dd = [(1 << t) - (1 << (s - 1)) if 1 <= s <= t else 0 for s in range(10) for t in range(10)]
VALB = [0] * 129
BITPOS = [0] * 256

for bd in range(8):
	VALB[1 << bd] = bd + 1
	BITPOS[1 << bd] = bd

_per_n = {}
_partner = {}
_divmask = {}
_opts3 = {}
_values_of = [None] * 256
de = [None] * 256


def per_n(n):
	D = _per_n.get(n)
	if D is not None:
		return D
	b3 = [tuple(range(r * n, (r + 1) * n)) for r in range(n)]
	df = list(zip(*b3))
	bv = [(r * 9, 1 << c, (n + c) * 9, 1 << r, b3[r], df[c], r, n + c) for r in range(n) for c in range(n)]
	D = bv
	_per_n[n] = D
	return D


def partner_tables(F, d, n, ak):
	ac = ((F * 512 + d) * 9 + n) * 2 + ak
	D = _partner.get(ac)
	if D is not None:
		return D
	ar = [0] * 9
	at = [0] * 9
	w = 0
	for a in range(1, n + 1):
		if F == 7:
			if d % a:
				continue
			b = d // a
			if b > n or (ak and a == b):
				continue
			ar[b] |= 1 << (a - 1)
			at[a] |= 1 << (b - 1)
			w |= 1 << (a - 1)
		else:
			if a * d <= n and not (ak and a == a * d):
				b = a * d
				ar[b] |= 1 << (a - 1)
				at[a] |= 1 << (b - 1)
				w |= 1 << (a - 1)
			if a % d == 0:
				b = a // d
				if not (ak and a == b):
					ar[b] |= 1 << (a - 1)
					at[a] |= 1 << (b - 1)
					w |= 1 << (a - 1)
	D = ([-1] * 256, [-1] * 256, ar, at, w)
	_partner[ac] = D
	return D


def div_mask(d, n):
	ac = (d << 4) | n
	D = _divmask.get(ac)
	if D is None:
		D = sum(1 << (v - 1) for v in range(1, n + 1) if d % v == 0)
		_divmask[ac] = D
	return D


def options3_mul(d, n, b4, b5, b6):
	ac = ((((d * 9 + n) * 2 + b4) * 2 + b5) * 2 + b6)
	D = _opts3.get(ac)
	if D is not None:
		return D
	H = []
	G = H.append
	for a in range(1, n + 1):
		if d % a:
			continue
		b7 = d // a
		dg = 1 << (a - 1)
		for b in range(1, n + 1):
			if b7 % b:
				continue
			c = b7 // b
			if c > n:
				continue
			if (b4 and a == b) or (b5 and a == c) or (b6 and b == c):
				continue
			G(dg | (1 << (b - 1)) << 8 | (1 << (c - 1)) << 16)
	_opts3[ac] = H
	return H


class _Retry(Exception):
	pass


def solve(n, Q, ad, ae, al, I, af, U, e, b8=256, b9=60, ca=False):
	ag = n * n
	a2 = (1 << n) - 1
	bv = per_n(n)
	be = len(Q)
	am = [0] * (be + ag)
	cb = U
	au = [0]

	def propagate(e, I, ah, R, V, M):
		au[0] += 1
		ai = au[0]
		G = M.append
		dh = M.pop
		di = Q
		ds = ad
		dj = af
		bw = ae
		cc = al
		dt = U
		X = am
		du = be
		cd = ag
		bf = cb
		dk = bv
		L = REV
		av = VALB
		ce = db
		cf = dc
		cg = dd
		ch = de
		bg = BITPOS
		aw = n
		bh = [0] * 5
		bi = [0] * 5
		while M:
			T = dh()
			X[T] = 0
			if T < cd:
				g = T
				h = e[g]
				ci = ah[g]
				if h == ci:
					continue
				if not h:
					return False
				ah[g] = h
				bj = ci & ~h
				cj, ck, cl, cm, cn, co, cp, cq = dk[g]
				if bj:
					bk = ch[bj]
					if bk is None:
						bk = tuple((v, 1 << (v - 1)) for v in range(1, 9) if bj >> (v - 1) & 1)
						ch[bj] = bk
					for v, b in bk:
						a3 = cj + v
						x = R[a3] & ~ck
						R[a3] = x
						if x & (x - 1) == 0:
							if not x:
								return False
							Y = cn[bg[x]]
							a4 = e[Y]
							if a4 != b and a4 & b:
								e[Y] = b
								G(Y)
								E = bf[Y]
								if E >= 0 and X[E] != ai:
									X[E] = ai
									G(E)
						a3 = cl + v
						x = R[a3] & ~cm
						R[a3] = x
						if x & (x - 1) == 0:
							if not x:
								return False
							Y = co[bg[x]]
							a4 = e[Y]
							if a4 != b and a4 & b:
								e[Y] = b
								G(Y)
								E = bf[Y]
								if E >= 0 and X[E] != ai:
									X[E] = ai
									G(E)
				if h & (h - 1) == 0:
					if V[cp] & h or V[cq] & h:
						return False
					V[cp] |= h
					V[cq] |= h
					cr = ~h
					v = av[h]
					x = R[cj + v] & ~ck
					while x:
						a5 = x & -x
						x ^= a5
						Z = cn[bg[a5]]
						a6 = e[Z]
						if a6 & h:
							y = a6 & cr
							if not y:
								return False
							e[Z] = y
							G(Z)
							E = bf[Z]
							if E >= 0 and X[E] != ai:
								X[E] = ai
								G(E)
					x = R[cl + v] & ~cm
					while x:
						a5 = x & -x
						x ^= a5
						Z = co[bg[a5]]
						a6 = e[Z]
						if a6 & h:
							y = a6 & cr
							if not y:
								return False
							e[Z] = y
							G(Z)
							E = bf[Z]
							if E >= 0 and X[E] != ai:
								X[E] = ai
								G(E)
				continue
			p = T - cd
			q = di[p]
			ax = dj[p]
			if ax < 4:
				N, O = q
				A = e[N]
				B = e[O]
				if ax < 2:
					P = cc[p]
					S = P & 15
					if ax:
						J = A & (L[B] << S)
						K = B & (L[A] << S)
					else:
						J = A & (L[B] >> S)
						K = B & (L[A] >> S)
					P >>= 4
					if P:
						J &= ~P
						K &= ~P
				elif ax == 2:
					d = bw[p]
					J = A & ((B >> d) | (B << d))
					K = B & ((A >> d) | (A << d))
				else:
					cs, ct, ar, at, dv = cc[p]
					J = cs[B]
					if J < 0:
						J = 0
						u = B
						while u:
							b = u & -u
							u ^= b
							J |= ar[av[b]]
						cs[B] = J
					J &= A
					K = ct[A]
					if K < 0:
						K = 0
						u = A
						while u:
							b = u & -u
							u ^= b
							K |= at[av[b]]
						ct[A] = K
					K &= B
				if not J or not K:
					return False
				if J != A:
					e[N] = J
					G(N)
				if K != B:
					e[O] = K
					G(O)
				continue
			if ax == 4:
				d = bw[p]
				N, O, an = q
				A = e[N]
				B = e[O]
				C = e[an]
				a7 = 0
				u = B
				while u:
					b = u & -u
					u ^= b
					a7 |= C << av[b]
				a8 = 0
				u = A
				while u:
					b = u & -u
					u ^= b
					a8 |= C << av[b]
				a9 = 0
				u = A
				while u:
					b = u & -u
					u ^= b
					a9 |= B << av[b]
				if d <= 17:
					S = 17 - d
					J = A & (((L[a7 & 255] << 8) | L[a7 >> 8]) >> S)
					K = B & (((L[a8 & 255] << 8) | L[a8 >> 8]) >> S)
					bl = C & (((L[a9 & 255] << 8) | L[a9 >> 8]) >> S)
				else:
					S = d - 17
					J = A & (((L[a7 & 255] << 8) | L[a7 >> 8]) << S)
					K = B & (((L[a8 & 255] << 8) | L[a8 >> 8]) << S)
					bl = C & (((L[a9 & 255] << 8) | L[a9 >> 8]) << S)
				if not J or not K or not bl:
					return False
				if J != A:
					e[N] = J
					G(N)
				if K != B:
					e[O] = K
					G(O)
				if bl != C:
					e[an] = bl
					G(an)
				continue
			H = I[p]
			if H is None:
				d = bw[p]
				bm = True
				while bm:
					bm = False
					if ax == 5:
						bn = 0
						bo = 0
						ao = 9
						ap = 0
						for i, g in enumerate(q):
							h = e[g]
							aa = ce[h]
							ab = cf[h]
							bh[i] = aa
							bi[i] = ab
							bn += aa
							bo += ab
							if aa < ao:
								ao = aa
							if ab > ap:
								ap = ab
						if bn > d or bo < d:
							return False
						if d - bo + ap <= 1 and d - bn + ao >= aw:
							break
						for i, g in enumerate(q):
							s = d - (bo - bi[i])
							t = d - (bn - bh[i])
							if s < 1:
								s = 1
							if t > aw:
								t = aw
							if s > t:
								return False
							h = e[g]
							y = h & cg[s * 10 + t]
							if not y:
								return False
							if y != h:
								e[g] = y
								bm = True
								G(g)
					else:
						bp = 1
						bq = 1
						ao = 9
						ap = 0
						for i, g in enumerate(q):
							h = e[g]
							aa = ce[h]
							ab = cf[h]
							bh[i] = aa
							bi[i] = ab
							bp *= aa
							bq *= ab
							if aa < ao:
								ao = aa
							if ab > ap:
								ap = ab
						if bp > d or bq < d:
							return False
						if d // (bp // ao) >= aw and -(-d // (bq // ap)) <= 1:
							break
						for i, g in enumerate(q):
							t = d // (bp // bh[i])
							s = -(-d // (bq // bi[i]))
							if s < 1:
								s = 1
							if t > aw:
								t = aw
							if s > t:
								return False
							h = e[g]
							y = h & cg[s * 10 + t]
							if not y:
								return False
							if y != h:
								e[g] = y
								bm = True
								G(g)
				continue
			cu = 0
			ba = 0
			for g in q:
				cu |= e[g] << ba
				ba += 8
			dl = ~cu
			br = [o for o in H if not o & dl]
			if not br:
				return False
			if len(br) == len(H):
				continue
			I[p] = br
			w = 0
			for o in br:
				w |= o
			ba = 0
			for g in q:
				h = e[g]
				y = h & (w >> ba) & 255
				if not y:
					return False
				if y != h:
					e[g] = y
					G(g)
				ba += 8
		return True

	cv = [0]

	def search(e, I, ah, R, V):
		cv[0] += 1
		if cv[0] > b9:
			raise _Retry
		ay = -1
		bx = 99
		cw = 0
		cx = -1
		for g, h in enumerate(e):
			by = POP[h]
			if 1 < by <= bx:
				p = U[g]
				cy = len(Q[p - ag]) if p >= 0 else 1
				if by < bx or cy > cx:
					bx = by
					ay = g
					cw = h
					cx = cy
		if ay < 0:
			return e
		u = cw
		while u:
			b = 1 << (u.bit_length() - 1)
			u ^= b
			bz = e[:]
			bz[ay] = b
			cz = I[:]
			c0 = ah[:]
			c1 = R[:]
			c2 = V[:]
			M = []
			p = cb[ay]
			if p >= 0:
				am[p] = au[0] + 1
				M.append(p)
			am[ay] = au[0] + 1
			M.append(ay)
			if propagate(bz, cz, c0, c1, c2, M):
				c3 = search(bz, cz, c0, c1, c2)
				if c3 is not None:
					return c3
		return None

	ah = [a2] * ag
	R = [(1 << n) - 1] * (18 * n)
	V = [0] * (2 * n)
	bb = [[], [], [], []]
	for p in range(be):
		bb[len(Q[p]) - 2].append(ag + p)
		am[ag + p] = 1
	M = bb[3] + bb[2] + bb[1] + bb[0]
	for g, h in enumerate(e):
		if h != a2:
			am[g] = 1
			M.append(g)
	if not propagate(e, I, ah, R, V, M):
		return None
	if not any(h & (h - 1) for h in e):
		return e
	M = []
	for p in range(be):
		q = Q[p]
		if I[p] is not None or len(q) < 4:
			continue
		F = ad[p]
		if F == 7 and not ca:
			continue
		c4 = 1
		for g in q:
			c4 *= POP[e[g]]
		if c4 > b8:
			continue
		d = ae[p]
		m = len(q)
		aq = []
		for g in q:
			h = e[g]
			bs = _values_of[h]
			if bs is None:
				bs = tuple(v for v in range(1, 9) if h >> (v - 1) & 1)
				_values_of[h] = bs
			aq.append(bs)
		bt = [(g // n, g % n) for g in q]
		az = [[j for j in range(i) if bt[j][0] == bt[i][0] or bt[j][1] == bt[i][1]] for i in range(m)]
		H = []
		aj = [0] * m
		if F == 5:
			def rec(l, W, bc, m=m, aq=aq, az=az, aj=aj, H=H, n=n):
				if l == m:
					if W == 0:
						H.append(bc)
					return
				c5 = m - l - 1
				s = W - c5 * n
				t = W - c5
				for v in aq[l]:
					if v < s or v > t:
						continue
					for j in az[l]:
						if aj[j] == v:
							break
					else:
						aj[l] = v
						rec(l + 1, W - v, bc | (1 << (8 * l + v - 1)))
		else:
			b0 = [n ** i for i in range(m)]

			def rec(l, W, bc, m=m, aq=aq, az=az, aj=aj, H=H, b0=b0):
				if l == m:
					if W == 1:
						H.append(bc)
					return
				s = -(-W // b0[m - l - 1])
				for v in aq[l]:
					if v < s or v > W or W % v:
						continue
					for j in az[l]:
						if aj[j] == v:
							break
					else:
						aj[l] = v
						rec(l + 1, W // v, bc | (1 << (8 * l + v - 1)))
		rec(0, d, 0)
		if not H:
			return None
		I[p] = H
		w = 0
		for o in H:
			w |= o
		for i, g in enumerate(q):
			y = e[g] & (w >> (8 * i)) & 255
			if y != e[g]:
				e[g] = y
				am[g] = au[0] + 1
				M.append(g)
		am[ag + p] = au[0] + 1
		M.append(ag + p)
	if M and not propagate(e, I, ah, R, V, M):
		return None
	return search(e, I, ah, R, V)


def main():
	c6 = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
	dm = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
	bu = os.listdir(c6)[0]
	with open(os.path.join(c6, bu), "rb") as f:
		dn = f.read()
	z = list(map(int, dn.translate(OP_TABLE).split()))
	do = partner_tables
	c7 = div_mask
	dp = options3_mul
	c8 = solve
	l = 1
	dq = z[0]
	b1 = []
	for _ in range(dq):
		n = z[l]
		k = z[l + 1]
		l += 2
		a2 = (1 << n) - 1
		e = [a2] * (n * n)
		Q = []
		ad = []
		ae = []
		al = []
		I = []
		af = []
		U = [-1] * (n * n)
		c9 = 0
		for _ in range(k):
			F = z[l]
			d = z[l + 1]
			m = z[l + 2]
			l += 3
			if m == 1:
				g = z[l] * n + z[l + 1]
				l += 2
				e[g] = 1 << (d - 1)
				c9 += 1
				continue
			p = len(Q)
			if m == 2:
				a0 = z[l]
				N = z[l + 1]
				a1 = z[l + 2]
				O = z[l + 3]
				l += 4
				q = (a0 * n + N, a1 * n + O)
				T = n * n + p
				U[q[0]] = T
				U[q[1]] = T
				ak = (a0 == a1 or N == O)
				if F == 5:
					s = d - n
					t = d - 1
					if s < 1:
						s = 1
					if t > n:
						t = n
					w = (1 << t) - (1 << (s - 1)) if s <= t else 0
					P = abs(9 - d) + ((((1 << (d // 2 - 1)) if ak and d % 2 == 0 and 1 <= d // 2 <= n else 0)) << 4)
				elif F == 6:
					w = ((1 << (n - d)) - 1) | (a2 & ~((1 << d) - 1)) if d < n else 0
					P = 0
				else:
					P = do(F, d, n, ak)
					w = P[4]
				Q.append(q)
				ad.append(F)
				ae.append(d)
				al.append(P)
				I.append(None)
				af.append(0 if d <= 9 else 1) if F == 5 else af.append(2 if F == 6 else 3)
				e[q[0]] &= w
				e[q[1]] &= w
			elif m == 3:
				a0 = z[l]
				N = z[l + 1]
				a1 = z[l + 2]
				O = z[l + 3]
				b2 = z[l + 4]
				an = z[l + 5]
				l += 6
				q = (a0 * n + N, a1 * n + O, b2 * n + an)
				T = n * n + p
				for g in q:
					U[g] = T
				if F == 5:
					s = d - 2 * n
					t = d - 2
					if s < 1:
						s = 1
					if t > n:
						t = n
					w = (1 << t) - (1 << (s - 1)) if s <= t else 0
					I.append(None)
				else:
					w = c7(d, n)
					I.append(dp(d, n, a0 == a1 or N == O, a0 == b2 or N == an, a1 == b2 or O == an))
				Q.append(q)
				ad.append(F)
				ae.append(d)
				al.append(0)
				af.append(4 if F == 5 else 7)
				for g in q:
					e[g] &= w
			else:
				q = []
				for _ in range(m):
					q.append(z[l] * n + z[l + 1])
					l += 2
				q = tuple(q)
				T = n * n + p
				for g in q:
					U[g] = T
				if F == 5:
					s = d - (m - 1) * n
					t = d - (m - 1)
					if s < 1:
						s = 1
					if t > n:
						t = n
					w = (1 << t) - (1 << (s - 1)) if s <= t else 0
					P = 0
				else:
					w = c7(d, n)
					P = w
				Q.append(q)
				ad.append(F)
				ae.append(d)
				al.append(P)
				I.append(None)
				af.append(5 if F == 5 else 6)
				for g in q:
					e[g] &= w
		if c9 == n * n:
			b1.append(bytes(e).translate(DIGITS))
			continue
		try:
			da = c8(n, Q, ad, ae, al, I, af, U, e[:])
		except _Retry:
			da = c8(n, Q, ad, ae, al, I, af, U, e[:], b8=1 << 62, b9=1 << 62, ca=True)
		b1.append(bytes(da).translate(DIGITS))
	dr = bu[:-3] + ".out" if bu.endswith(".in") else bu + ".out"
	with open(os.path.join(dm, dr), "wb") as f:
		f.write(b"\n".join(b1) + b"\n")


main()
