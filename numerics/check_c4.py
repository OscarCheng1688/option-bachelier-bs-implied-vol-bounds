"""Consistency check (not a proof) of the formal v^4 coefficient
c4(x) = (3/2) c2(x)^2 - (1/8 - 3 c2(x)) / x^2  (x != 0),  c2(x) = log S(x) / x^2,
in R(x, v) = rho / v, where rho solves S(x) A(x, rho) = B(x, v).
The equation is solved on a log scale (the integrals are tiny for v << |x|); the integrands are
concentrated near the right endpoint, so the quadrature interval is split there.
Synthetic parameters only."""
import mpmath as mp
mp.mp.dps = 60

def phi(z):
    return mp.exp(-z * z / 2) / mp.sqrt(2 * mp.pi)

def S(x):
    return mp.sinh(x / 2) / (x / 2)

def pts(r):
    return [0, r / 2] + [r * (1 - mp.mpf(10) ** (-k)) for k in range(1, 7)] + [r]

def A(x, r):
    return mp.quad(lambda u: phi(x / u), pts(r))

def B(x, v):
    return mp.quad(lambda w: phi(x / w) * mp.exp(-w * w / 8), pts(v))

if __name__ == "__main__":
    for x in [mp.mpf('0.5'), mp.mpf(1), mp.mpf(2)]:
        c2 = mp.log(S(x)) / x ** 2
        c4 = mp.mpf(3) / 2 * c2 ** 2 - (mp.mpf(1) / 8 - 3 * c2) / x ** 2
        for v in [mp.mpf('0.2'), mp.mpf('0.1')]:
            lt = mp.log(B(x, v)) - mp.log(S(x))
            rho = mp.findroot(lambda r: mp.log(A(x, r)) - lt, v * (1 - c2 * v ** 2),
                              tol=mp.mpf(10) ** -45)
            est = (rho / v - 1 + c2 * v ** 2) / v ** 4
            print(f"x={float(x):4.1f} v={float(v):4.2f} c4={mp.nstr(c4, 10)} "
                  f"(R-1+c2 v^2)/v^4={mp.nstr(est, 10)} diff={mp.nstr(est - c4, 3)}")
