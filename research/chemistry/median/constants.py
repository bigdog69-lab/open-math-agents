"""Exact numerical inequalities in the median eigenvalue note."""
from fractions import Fraction as F


def chebyshev(j, x):
    a, b = F(1), x
    for _ in range(j):
        a, b = b, 2*x*b-a
    return a


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    # The two weighted tests for missing links.
    assert 18 * (7-12+F(25,7)) < -(7+6*F(25,49))
    assert 18 * (17-24+F(49,9)) < -(17+8*F(49,81))
    # 8*(234+2*sqrt(11232)) < 3568
    assert 18*13 == 234 and 8*13*108 == 11232
    assert F(3568,8)-234 > 0 and (F(3568,8)-234)**2 > 4*11232
    # Squaring is only used with positive sides.
    u, v = 1+F(2,14*18), 1+F(4,14*33)
    assert (u,v) == (F(127,126), F(233,231))
    a, b = chebyshev(43,u), chebyshev(43,v)
    assert a > 112 and b > 142
    A, B = F(13,111), F(108,33*141)
    q = F(1,4)-A-B
    assert q > 0 and q*q > 4*A*B
    print("OK. Chebyshev floors", int(a), int(b))
    print("Odd girth at least 87. Central count strictly greater than n/3568.")


if __name__ == "__main__":
    main()
