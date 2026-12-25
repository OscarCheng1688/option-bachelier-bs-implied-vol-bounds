"""Consistency check (not a proof) of the formal v^4 coefficient
c4(x) = (3/2) c2(x)^2 - (1/8 - 3 c2(x)) / x^2  (x != 0),  c2(x) = log S(x) / x^2,
in R(x, v) = rho / v. R is computed from the closed-form Black and Bachelier formulas
(numerics/closed_form.py, 80 digits). Synthetic parameters only."""
import mpmath as mp
from closed_form import R

def S(x):
    return mp.sinh(x / 2) / (x / 2)

if __name__ == "__main__":
    for x in [mp.mpf('0.5'), mp.mpf(1), mp.mpf(2), mp.mpf(4)]:
        c2 = mp.log(S(x)) / x ** 2
        c4 = mp.mpf(3) / 2 * c2 ** 2 - (mp.mpf(1) / 8 - 3 * c2) / x ** 2
        for v in [mp.mpf('0.2'), mp.mpf('0.1'), mp.mpf('0.05')]:
            est = (R(x, v) - 1 + c2 * v ** 2) / v ** 4
            print(f"x={float(x):4.1f} v={float(v):4.2f} c4={mp.nstr(c4, 10)} "
                  f"(R-1+c2 v^2)/v^4={mp.nstr(est, 10)} diff={mp.nstr(est - c4, 4)} diff/v^2={mp.nstr((est - c4)/v**2, 4)}")
