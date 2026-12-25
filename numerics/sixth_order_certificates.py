"""Exact-arithmetic certificates for Lemma 2.6(viii) and Theorem 3.11 (fourth-order upper bound R <= P4).

Run:  python3 numerics/sixth_order_certificates.py      (sympy, fractions; about 1 minute)
Every check below is done in exact rational arithmetic (sympy Poly, Sturm root counting, Bernstein
coefficients as Fractions); no floating-point value is used in any decision. Sections:
  [1] symbolic identities used in the proof of Theorem 3.11 (Steps 2-6);
  [2] Lemma 2.6(viii), y in (0,2]: power series of E, CF - T8', Bernstein certificate for p_A;
  [3] Lemma 2.6(viii), y >= 2: chained tangent lines (25 intervals), cubic/quadratic root counts;
  [4] Theorem 3.11, Step 7: the polynomials p1, p2 and their Bernstein certificates.
"""
import sympy as sp
from fractions import Fraction as Fr
from math import comb
print('[1] identities')
x, w, k, e, s, sig, mu = sp.symbols('x w k e s sigma mu', positive=True)
l = sp.symbols('l', positive=True)
# (1) J identity: with c2 = l/x^2, c4 = (12l^2+24l-x^2)/(8x^4), s = w^2/8, k = 8c2, e = 8(1-3k)/x^2
c2 = l/x**2; c4 = (12*l**2 + 24*l - x**2)/(8*x**4)
g0 = 1 - c2*w**2 + c4*w**4; Th0 = 1 - 3*c2*w**2 + 5*c4*w**4
Jalg = x**2/(2*w**2)*(1/g0**2 - 1) - l - w**2/8          # J = Jalg - log Th0
kk = 8*c2; d = 1 - 3*kk; ee = 8*d/x**2; m = sp.Rational(3,2)*kk**2 - ee; ss = w**2/8
g = 1 - kk*ss + m*ss**2; Th = 1 - 3*kk*ss + 5*m*ss**2
Q = kk*(m + kk**2) - m*(4*kk**2 - m)/2*ss + kk*m**2*ss**2
print('(1a) g, Theta match:', sp.simplify(g - g0) == 0, sp.simplify(Th - Th0) == 0)
print('(1b) J identity:', sp.simplify(Jalg - ((d*ss - (d/ee)*ss**2*Q)/g**2 - ss)) == 0)
print('(1c) x^2/8 = delta/e:', sp.simplify(x**2/8 - d/ee) == 0)
# (2) Jt = A/k + B with sig = k s, mu = m/k^2 (e = k^2(3/2 - mu))
d = 1 - 3*k; E = k**2*(sp.Rational(3,2) - mu); m = mu*k**2; s_ = sig/k
g = 1 - k*s_ + m*s_**2; Th = 1 - 3*k*s_ + 5*m*s_**2
Q = k*(m + k**2) - m*(4*k**2 - m)/2*s_ + k*m**2*s_**2
D = 2*(5*E + 3*k - 12*k**2)/(5*k**3)
Jt_alg = (d*s_ - D*s_**2*Q)/g**2 - s_                    # Jt = Jt_alg - log Theta
gh = 1 - sig + mu*sig**2
Qh = (mu + 1) - mu*(4 - mu)/2*sig + mu**2*sig**2
a = (4 - 6*mu)/5 + (-1 + sp.Rational(2,5)*mu - sp.Rational(3,5)*mu**2)*sig + 2*mu*(1 - sp.Rational(3,5)*mu)*sig**2 - mu**2*sig**3
A = sig**2*a/gh**2; Bal = sig*(-3 + (9 + 10*mu)/5*sig*Qh)/gh**2
print('(2a) g = gh:', sp.simplify(g - gh) == 0, ' Theta:', sp.simplify(Th - (1 - 3*sig + 5*mu*sig**2)) == 0)
print('(2b) Jt = A/k + B:', sp.simplify(Jt_alg - (A/k + Bal)) == 0)
print('(2c) A = sig(1-g^2-(6/5)sig Qh)/g^2:', sp.simplify(A - sig*(1 - gh**2 - sp.Rational(6,5)*sig*Qh)/gh**2) == 0)
# (3) V and its values
V = lambda kk_, ee_: 5*ee_**2 + ee_*(3*kk_ - 12*kk_**2) - sp.Rational(5,2)*kk_**3*(1 - 3*kk_)
print('(3) V(k, 5k^2/6) =', sp.factor(V(k, sp.Rational(5,6)*k**2)))
ks = 4*(3*mu - 2)/(20*mu**2 - 12*mu + 3)
print('(4) V on parametrized boundary:', sp.simplify(V(ks, ks**2*(sp.Rational(3,2) - mu))))
print('    dk*/dmu numerator:', sp.factor(sp.numer(sp.together(sp.diff(ks, mu)))))
print('    k*(9/10) =', ks.subs(mu, sp.Rational(9,10)), ' k*(2/3) =', ks.subs(mu, sp.Rational(2,3)))
# (5) (viii) <=> V <= 0 : V * y^8/(4(y^2-6l)) with k = 2l/y^2, e = 2(y^2-6l)/y^4
y = sp.symbols('y', positive=True)
Vy = V(2*l/y**2, 2*(y**2 - 6*l)/y**4)
print('(5) V*y^8/(4(y^2-6l)) =', sp.factor(sp.simplify(Vy*y**8/(4*(y**2 - 6*l)))))
# (6) Q discriminant
mm = sp.symbols('m', positive=True)
Qm = k*(mm + k**2) - mm*(4*k**2 - mm)/2*s + k*mm**2*s**2
print('(6) disc_s Q =', sp.factor(sp.discriminant(Qm, s)))
# (7) small-sig coefficient of f1 = 3A + B: sigma^2 coefficient
f1 = sp.series(3*A + Bal - sp.log(1 - 3*sig + 5*mu*sig**2), sig, 0, 3).removeO()
print('(7) f1 sigma^2 coeff:', sp.factor(f1.coeff(sig, 2)))

print('[2] Lemma 2.6(viii) on (0,2]')
y = sp.symbols('y', positive=True)
E = (y*sp.cosh(y)-sp.sinh(y))*(945+105*y**2+y**4) - y**2*(315+14*y**2)*sp.sinh(y)
ser = sp.expand(sp.series(E, y, 0, 24).removeO())
claim = sum(sp.Rational(32*N*(N-1)*(N-2)*(N-3)*(N-4), sp.factorial(2*N+1))*y**(2*N+1) for N in range(0, 12))
print('  E series = sum_N 32N(N-1)(N-2)(N-3)(N-4) y^(2N+1)/(2N+1)! up to y^23:', sp.expand(ser - claim) == 0)
Mm = sp.symbols('M')
print('  coefficient identity:', sp.expand(Mm*(945 + (105*Mm - 525)*(Mm+1) + (Mm-18)*(Mm-2)*(Mm-1)*(Mm+1)) - Mm*(Mm-2)*(Mm-4)*(Mm-6)*(Mm-8)) == 0)
T8 = y**2/6 - y**4/180 + y**6/2835 - y**8/37800
print('  (CF - T8\')*(945+105y^2+y^4) =', sp.factor(sp.expand(y*(315+14*y**2) - sp.diff(T8, y)*(945+105*y**2+y**4))))
S, M, z, t, u = sp.symbols('sigma mu z t u')
def to_dict2(expr, X, Y):
    P = sp.Poly(sp.expand(expr), X, Y)
    return {mon: Fr(int(sp.Rational(c).p), int(sp.Rational(c).q)) for mon, c in P.terms()}
def bern2(coef, n, m):
    # coef[(i,l)] power basis on [0,1]^2 -> Bernstein b[j][k]
    b = [[Fr(0)]*(m+1) for _ in range(n+1)]
    for j in range(n+1):
        for k in range(m+1):
            s = Fr(0)
            for (i, l), a in coef.items():
                if i <= j and l <= k:
                    s += a*Fr(comb(j, i)*comb(k, l), comb(n, i)*comb(m, l))
            b[j][k] = s
    return b
def casteljau_split(b, axis):
    # split Bernstein net at 1/2 along axis (0: first index, 1: second)
    if axis == 1:
        bt = [list(r) for r in zip(*b)]; L, R = casteljau_split(bt, 0)
        return [list(r) for r in zip(*L)], [list(r) for r in zip(*R)]
    n = len(b) - 1; m = len(b[0]) - 1
    L = [[None]*(m+1) for _ in range(n+1)]; R = [[None]*(m+1) for _ in range(n+1)]
    for k in range(m+1):
        col = [b[j][k] for j in range(n+1)]
        left = [col[0]]; right = [col[-1]]
        cur = col
        for r in range(1, n+1):
            cur = [(cur[i] + cur[i+1])/2 for i in range(len(cur)-1)]
            left.append(cur[0]); right.append(cur[-1])
        for j in range(n+1):
            L[j][k] = left[j]; R[j][k] = right[n-j]
    return L, R
def certify(b, depth=0, maxdepth=14, stats=None):
    mn = min(min(r) for r in b)
    if mn >= 0: stats['leaves'] += 1; return True
    if depth >= maxdepth: return False
    # split along the direction of larger degree first, alternating
    axis = depth % 2
    L, R = casteljau_split(b, axis)
    return certify(L, depth+1, maxdepth, stats) and certify(R, depth+1, maxdepth, stats)
def run(label, expr, X, Y, Xmap, Ymap):
    e = sp.expand(expr.subs({X: Xmap, Y: Ymap}, simultaneous=True))
    e = sp.expand(sp.together(e)); num, den = sp.fraction(sp.factor(e)) if False else (e, 1)
    P = sp.Poly(e, t, u)
    n = P.degree(t); m = P.degree(u)
    coef = {mon: Fr(int(sp.Rational(c).p), int(sp.Rational(c).q)) for mon, c in P.terms()}
    b = bern2(coef, n, m)
    st = {'leaves': 0}
    ok = certify(b, stats=st)
    print(f'  {label}: degrees ({n},{m}), certified={ok}, leaves={st["leaves"]}, min initial coeff={float(min(min(r) for r in b)):.3e}')
    return ok

FA = sp.expand((T8*(5*T8**2 + 24*T8 + 30) - y**2*(3*T8 + 5))/y**6)
FAz = sp.expand(FA.subs(y, sp.sqrt(z)))
print('  p_A(z) = Phi(y,T8(y))/y^6, z = y^2:', sp.Poly(FAz, z).as_expr())
okA = run('p_A(4t), t in [0,1]', FAz + 0*u, z, u, 4*t, u)

print('[3] Lemma 2.6(viii) on [2,inf)')
def T8(t): return t**2/6 - t**4/180 + t**6/2835 - t**8/37800
def CF(t): return t*(315 + 14*t**2)/(945 + 105*t**2 + t**4)
def p_of(a): return max(CF(a), 1 - 1/a)
def R(t): return sp.Rational(t.numerator, t.denominator)
y = sp.symbols('y')
def pos_on(poly, a, b):
    """True if poly > 0 on [a,b] (b may be None = inf), exact (sympy real root isolation)."""
    P = sp.Poly(sp.expand(poly), y)
    if P.eval(R(a)) <= 0: return False
    if b is None:
        return P.LC() > 0 and P.count_roots(R(a), None) == 0
    return P.count_roots(R(a), R(b)) == 0 and P.eval(R(b)) > 0
pts = [Fr(2) + Fr(j, 10) for j in range(0, 11)] + [Fr(3) + Fr(j, 4) for j in range(1, 5)] + [Fr(j, 2) for j in range(9, 13)] + \
      [Fr(7), Fr(8), Fr(10), Fr(12), Fr(15), Fr(20)]
q = Fr(T8(Fr(2)))
ok = True
for i, a in enumerate(pts):
    b = pts[i+1] if i+1 < len(pts) else None
    p = Fr(p_of(a))
    ell = sp.Rational(q.numerator, q.denominator) + sp.Rational(p.numerator, p.denominator)*(y - sp.Rational(a.numerator, a.denominator))
    F = ell*(5*ell**2 + 24*ell + 30) - y**2*(3*ell + 5)
    dF = 15*ell**2 + 48*ell + 30 - 3*y**2
    c1 = pos_on(F, a, b); c2 = pos_on(dF, a, b); c3 = (q >= 0)
    Fa = float(sp.Poly(sp.expand(F), y).eval(sp.Rational(a.numerator, a.denominator)))
    print(f'  [{float(a):5.2f}, {"inf" if b is None else float(b):>5}]  q(a)={float(q):.6f} p(a)={float(p):.6f}  F(a,ell)={Fa:.4f}  F>0:{c1} dF>0:{c2} ell>=0:{c3}')
    ok = ok and c1 and c2 and c3
    if b is not None: q = q + p*(b - a)
print('ALL OK' if ok else 'FAILED')

print('[4] Theorem 3.11, Step 7')
S, M = sp.symbols('sigma mu', positive=True)
g = 1 - S + M*S**2; Th = 1 - 3*S + 5*M*S**2
Qh = (M + 1) - M*(4 - M)/2*S + M**2*S**2
a = (4 - 6*M)/5 + (-1 + sp.Rational(2,5)*M - sp.Rational(3,5)*M**2)*S + 2*M*(1 - sp.Rational(3,5)*M)*S**2 - M**2*S**3
A = S**2*a/g**2
Bnl = S*(-3 + (9 + 10*M)/5*S*Qh)/g**2
def dpoly(coefA):
    expr = sp.diff(coefA*A + Bnl, S)*g**3*Th - sp.diff(Th, S)*g**3
    return sp.factor(sp.together(sp.expand(sp.simplify(expr))))
P1 = dpoly(3)
p1 = sp.expand(sp.cancel(-10*P1/S))
print('  g^3 Theta d(3A+B)/dsigma = -sigma p1/10 with p1 =', p1)
kinv = (20*M**2 - 12*M + 3)/(4*(3*M - 2))
P2 = dpoly(kinv)
num2, den2 = sp.fraction(sp.factor(P2))
print('  g^3 Theta d(A/k*+B)/dsigma = -p2/(%s), p2 has degrees' % den2, sp.Poly(-num2, S, M).degree(S), sp.Poly(-num2, S, M).degree(M))
p2 = sp.expand(-num2)
oks = []
for lab, pol, m1, m2 in [('p1', p1, sp.Rational(9,10), sp.Rational(3,2)), ('p2', p2, sp.Rational(2,3), sp.Rational(9,10))]:
    degS = sp.Poly(pol, S, M).degree(S)
    oks.append(run(lab + ', sigma in [0,1]', pol, S, M, t, m1 + (m2-m1)*u))
    oks.append(run(lab + ', sigma in [1,inf) via t = 1/sigma', sp.expand(pol.subs(S, 1/t)*t**degS), t, M, t, m1 + (m2-m1)*u))
print('ALL CERTIFICATES OK' if (ok and okA and all(oks)) else 'SOME CERTIFICATE FAILED')
