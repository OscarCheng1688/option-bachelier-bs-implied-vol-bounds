"""R(x, v) from the closed-form Black and Bachelier formulas (forward prices, zero rate), in high precision (80 digits; the out-of-the-money time values lose at most a few digits).

F = e^{x/2}, K = e^{-x/2}, so x = log(F/K) and L = (F - K)/x = S(x). For x > 0 the out-of-the-money put
is used (time value); for x < 0 the call; x = 0 is the at-the-money case. The Bachelier volatility
s = sigma_N sqrt(T) is found by bisection on a log scale; rho = s / L, R = rho / v.
Synthetic parameters only; floating-point checks, not proofs."""
import mpmath as mp
mp.mp.dps = 80

def black_tv(x, v):
    F, K = mp.exp(x / 2), mp.exp(-x / 2)
    d1 = (x + v * v / 2) / v; d2 = d1 - v
    if x >= 0:   # OTM put
        return K * mp.ncdf(-d2) - F * mp.ncdf(-d1)
    return F * mp.ncdf(d1) - K * mp.ncdf(d2)  # OTM call

def bach_tv(x, s):
    F, K = mp.exp(x / 2), mp.exp(-x / 2)
    m = abs(F - K)
    d = m / s
    return -m * mp.ncdf(-d) + s * mp.npdf(d)

def R(x, v):
    x = mp.mpf(x); v = mp.mpf(v)
    L = mp.sinh(x / 2) / (x / 2) if x != 0 else mp.mpf(1)
    target = mp.log(black_tv(x, v))
    lo, hi = v * L / 10, v * L * 2          # R lies in (G(v)/v, 1) subset (1/10, 2)
    for _ in range(300):                     # bisection: 2^-300 relative accuracy
        mid = (lo + hi) / 2
        if mp.log(bach_tv(x, mid)) < target: lo = mid
        else: hi = mid
    return (lo + hi) / 2 / L / v
