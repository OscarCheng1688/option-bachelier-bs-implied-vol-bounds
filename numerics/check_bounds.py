"""Numerical sanity checks (not proofs) for the bounds of the paper.

R(x, v) = sigma_N / (L sigma_B) is computed from out-of-the-money time values with
mpmath (40 significant digits) and bisection on the normalised Bachelier volatility.
Synthetic parameters only.  Run:  python3 check_bounds.py
"""
import mpmath as mp

mp.mp.dps = 40
Phi, phi = mp.ncdf, mp.npdf


def tv_black(x, v):
    """Black time value / K for F/K = e^x, total vol v (OTM representation)."""
    k = mp.e ** (-x)              # K/F
    d1 = (x + v * v / 2) / v
    d2 = d1 - v
    # time value per unit F: C/F - (1-k)^+ = OTM put/F for x>0, OTM call/F for x<=0
    return k * Phi(-d2) - Phi(-d1) if x > 0 else Phi(d1) - k * Phi(d2)


def tv_bach(x, s):
    """Bachelier time value per unit F with normal total vol s (per unit F)."""
    k = mp.e ** (-x)
    a = abs(1 - k) / s
    return s * (phi(a) - a * Phi(-a))


def ratio(x, v):
    c = tv_black(x, v)
    L = (1 - mp.e ** (-x)) / x      # logarithmic mean / F
    lo, hi = mp.mpf(0), 2 * L * v
    for _ in range(160):
        mid = (lo + hi) / 2
        if tv_bach(x, mid) > c:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2 / (L * v)


G = lambda v: mp.sqrt(2 * mp.pi) * (2 * Phi(v / 2) - 1)
lnS = lambda x: mp.log(mp.sinh(x / 2) / (x / 2))


def beta_star(x, v):
    """Smallest beta >= 2 lnS/x^2 with lnS + v^2/8 <= beta x^2/2 + 1.5 log(1+beta v^2)."""
    h = lambda b: b * x * x / 2 + mp.mpf(3) / 2 * mp.log(1 + b * v * v) - lnS(x) - v * v / 8
    lo = 2 * lnS(x) / x ** 2
    if h(lo) >= 0:
        return lo
    hi = lo + 1
    while h(hi) < 0:
        hi *= 2
    for _ in range(200):
        mid = (lo + hi) / 2
        if h(mid) >= 0:
            hi = mid
        else:
            lo = mid
    return hi


xs = ['0.001', '0.05', '0.2', '0.5', '1', '2', '3', '5', '8', '12', '20', '40']
vs = ['0.01', '0.05', '0.2', '0.5', '1', '1.5', '2', '3', '5', '8', '12']
viol = {'U': 0, 'G': 0, 'B1': 0, 'Bstar': 0, 'T36_lo': 0, 'T36_hi': 0, 'T39': 0}
Rtab = {}
for xs_ in xs:
    x = mp.mpf(xs_)
    for vs_ in vs:
        v = mp.mpf(vs_)
        r = ratio(x, v)
        Rtab[(xs_, vs_)] = r
        U = (1 + 2 * v * v * lnS(x) / x ** 2) ** mp.mpf(-0.5)
        B1 = (1 + (2 * v * v / x ** 2) * (lnS(x) + v * v / 8)) ** mp.mpf(-0.5)
        Bs = (1 + beta_star(x, v) * v * v) ** mp.mpf(-0.5)
        viol['U'] += not (r <= U)
        viol['G'] += not (r >= G(v) / v)
        viol['B1'] += not (r >= B1)
        viol['Bstar'] += not (r >= Bs * (1 - mp.mpf(10) ** -30))
        c = lnS(x) / x ** 2                                    # c_2(x) = beta(x)/2
        e = r - 1 + c * v * v
        viol['T36_lo'] += not (e >= 0)                          # Theorem 3.6, lower (all v)
        viol['T36_hi'] += not (e <= mp.mpf(3) / 2 * c * c * v ** 4)  # Theorem 3.6, upper (all v)
        viol['T39'] += not (e <= min(mp.mpf(3) / 2 * c * c, mp.mpf(1) / 640) * v ** 4)  # Theorem 3.9
print('grid', len(xs), 'x', len(vs), 'violations:', viol)

# monotonicity in v (Theorem 3.5) and in x (Theorem 3.8) on the grid
mono_v = sum(1 for xs_ in xs for i in range(len(vs) - 1)
             if not Rtab[(xs_, vs[i + 1])] < Rtab[(xs_, vs[i])])
mono_x = sum(1 for vs_ in vs for i in range(len(xs) - 1)
             if not Rtab[(xs[i + 1], vs_)] > Rtab[(xs[i], vs_)])
print('monotonicity violations: in v', mono_v, ' in x', mono_x)

# extreme values of (R - 1 + c v^2) / v^4 for v <= 1 (finer v grid)
worst = mp.mpf(0)
lowest = mp.mpf(1)
for xs_ in xs:
    x = mp.mpf(xs_)
    c = lnS(x) / x ** 2
    for vs_ in ['0.05', '0.1', '0.25', '0.5', '0.75', '1']:
        v = mp.mpf(vs_)
        e = (ratio(x, v) - 1 + c * v * v) / v ** 4
        worst = max(worst, e)
        lowest = min(lowest, e)
print('(R-1+c v^2)/v^4 over v<=1 grid: max', mp.nstr(worst, 6), '(Thm 3.6: <= 1/384 = 0.0026)',
      ' min', mp.nstr(lowest, 6), '(Thm 3.6: >= 0)')

# Theorem 3.6 lower bound on a denser set with 1 - c_2 v^2 > 0 (where it is not trivial)
bad, low = 0, mp.mpf(1)
for xs_ in ['0.001', '0.1', '0.5', '1', '2', '4', '7', '10', '15', '25']:
    x = mp.mpf(xs_)
    c = lnS(x) / x ** 2
    vmax = 1 / mp.sqrt(c)
    for j in range(1, 12):
        v = vmax * j / 12
        e = ratio(x, v) - 1 + c * v * v
        bad += not (e >= 0)
        low = min(low, e)
print('Theorem 3.6 lower bound on 110 points with c_2 v^2 < 1: violations', bad,
      ' min of R-(1-c_2 v^2):', mp.nstr(low, 6))

# Theorem 3.9 (upper bound v^4/640) where it improves Theorem 3.6, i.e. 24 c_2(x) > sqrt(3/5)
# (|x| < 6.673), on 9 x 10 points
bad, top = 0, mp.mpf(0)
for xs_ in ['0.001', '0.5', '1', '2', '3', '4', '5', '6', '6.6']:
    x = mp.mpf(xs_)
    c = lnS(x) / x ** 2
    for vs_ in ['0.1', '0.3', '0.6', '1', '1.5', '2', '2.5', '3', '4', '6']:
        v = mp.mpf(vs_)
        e = (ratio(x, v) - 1 + c * v * v) / v ** 4
        bad += not (e <= mp.mpf(1) / 640)
        top = max(top, e)
print('Theorem 3.9 on 90 points with |x| < 6.673: violations', bad,
      ' max of (R-1+c_2 v^2)/v^4:', mp.nstr(top, 8), ' (1/640 =', mp.nstr(mp.mpf(1) / 640, 8), ')')

# Lemma 2.6(iv): log S(x) >= x^2/24 - x^4/2880;  Lemma 2.6(vi): 1 + log S(x) >= sqrt(1 + x^2/12);
# inequality (eq:langevin): coth y - 1/y >= y/3 - y^3/45
# Lemma 2.6(vii): (1 + log S(x))^2 <= 1 + x^2/12 + x^4/960;
# inequality (eq:pade): coth y - 1/y <= y(35 + y^2)/(105 + 10 y^2)
bad4 = bad6 = badL = bad7 = badP = 0
for i in range(1, 4001):
    x = mp.mpf(i) / 50
    bad4 += not (lnS(x) >= x ** 2 / 24 - x ** 4 / 2880)
    bad6 += not (1 + lnS(x) >= mp.sqrt(1 + x * x / 12))
    y = x / 2
    badL += not (mp.coth(y) - 1 / y >= y / 3 - y ** 3 / 45)
    bad7 += not ((1 + lnS(x)) ** 2 <= 1 + x * x / 12 + x ** 4 / 960)
    badP += not (mp.coth(y) - 1 / y <= y * (35 + y * y) / (105 + 10 * y * y))
print('violations on x = i/50, i=1..4000: Lemma (iv)', bad4, ' Lemma (vi)', bad6,
      ' Langevin bound (y = x/2)', badL, ' Lemma (vii)', bad7, ' Pade bound (y = x/2)', badP)

# second-order coefficient: (1 - R)/v^2 versus c_2(x) = lnS(x)/x^2 for small v
for xs_ in ['0.3', '1', '4', '10']:
    x = mp.mpf(xs_)
    for vs_ in ['0.01', '0.001']:
        v = mp.mpf(vs_)
        r = ratio(x, v)
        print('x', xs_, 'v', vs_, ' (1-R)/v^2 =', mp.nstr((1 - r) / v ** 2, 10),
              ' lnS/x^2 =', mp.nstr(lnS(x) / x ** 2, 10))
