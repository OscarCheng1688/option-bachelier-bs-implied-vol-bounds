# Floating-point sanity check (not part of any proof) of Theorem 3.11, R(x,v) <= 1 - c2 v^2 + c4(x) v^4,
# and of the conjectured remainder bound 1 - c2 v^2 + c4 v^4 - R <= v^6/21504 (Section 7).
# R is computed from the integrals A, B of Lemma 2.1 (mpmath, 30 digits).
import mpmath as mp
mp.mp.dps = 30
def phi(z): return mp.exp(-z*z/2)/mp.sqrt(2*mp.pi)
def S(x): return mp.sinh(x/2)/(x/2)
def pts(r): return [0, r/2] + [r*(1-mp.mpf(10)**(-k)) for k in range(1, 6)] + [r]
def A(x, r): return mp.quad(lambda u: phi(x/u), pts(r))
def B(x, v): return mp.quad(lambda w: phi(x/w)*mp.exp(-w*w/8), pts(v))
worst = None
for x in [mp.mpf(s) for s in ['0.25','0.5','1','2','3','5','8','12']]:
    c2 = mp.log(S(x))/x**2
    c4 = mp.mpf(3)/2*c2**2 - (mp.mpf(1)/8 - 3*c2)/x**2
    row = []
    for v in [mp.mpf(s) for s in ['0.3','0.5','1','1.5','2','3','4','6']]:
        lt = mp.log(B(x, v)) - mp.log(S(x))
        g = v*max(mp.mpf('0.05'), 1 - c2*v**2)
        rho = mp.findroot(lambda r: mp.log(A(x, r)) - lt, g, tol=mp.mpf(10)**-25)
        R = rho/v
        gap = (1 - c2*v**2 + c4*v**4) - R   # conjecture: gap >= 0
        row.append(float(gap/v**6))
        if worst is None or gap < worst[0]: worst = (gap, float(x), float(v))
    print(f"x={float(x):5.2f} c4={float(c4):.3e}  gap/v^6:", ' '.join(f"{t:+.2e}" for t in row))
print("min gap", worst)
