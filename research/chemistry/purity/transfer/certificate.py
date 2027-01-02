"""Exact scalar certificate.  Python 3.10+, standard library."""
from fractions import Fraction as F
from math import comb, factorial


def require(condition):
    if not condition:
        raise ArithmeticError("certificate failure")


def small(i):
    """Ascending coefficients in t = n - 146.

    Multiply the margin through index r by
        1000 * 2**(2*i) * n*(n-1)*...*(n-r+1).
    The two powers of 2 clear the central factor and U_r.
    """
    middle = comb(i, i // 2)
    coeff = []
    for r in range(i + 1):
        # Previous summands gain a factor n-r+1.
        coeff = [(147-r)*a+b for a, b in zip(coeff+[0], [0]+coeff)]
        # Weight in thousandths on U_r before subtracting the central term.
        fee = {0: 1000, 1: -970, 2: 1120, 7: 512}.get(
            r, 200 if r >= 9 and r % 2 == 1 else 0)
        coeff[0] += ((fee * 2**i - 1000 * middle)
                     * comb(i, r) * comb(i+r, r) * factorial(r) * 2**(i-r))
    require(len(coeff) == i+1)
    require(min(coeff) > 0)
    return coeff


def seventh():
    """The two changes of variable on the large-index polynomial."""
    p = [F(1), -F(49, 100), F(14, 100), F(0), F(0), F(0), F(0),
         F(35, 100) * F(49, 100)**7 / factorial(7)]
    for r in range(7):
        p[r] -= F(73, 1000) * F(52, 100)**r / factorial(r)
    # p(10+t) and (1+t)^7 p(10/(1+t))
    right = [sum(p[j]*comb(j, i)*10**(j-i) for j in range(i, 8))
             for i in range(8)]
    left = [sum(p[j]*comb(7-j, i)*10**j for j in range(8-i))
            for i in range(8)]
    require(min(left + right) > 0)
    return p, left, right


def constants():
    require(F(comb(120, 60), 2**120) < F(73, 1000))
    require(4*F(65, 100)**2 >= F(27, 16))
    require(F(265, 100)*F(73, 1000) <= F(1, 5))
    require(F(512, 1000) - F(165, 100)*F(73, 1000) >= F(35, 100))
    require(F(1, 2) / (1 - F(5, 146)) <= F(52, 100))
    require((1-F(42, 120*121))/2 >= F(49, 100))
    require(F(485, 1000) + F(28, 100*145) < F(49, 100))
    require(F(49, 100)**2 < 4*F(14, 100))
    # For the one-particle deficit and the odd-transfer tail.
    require(F(3, 2) + F(15, 2*145) < F(1552, 1000))
    require(F(13, 11)**3 / 16 < F(13, 40)**2)
    require(F(10, 3)**2 > 11)
    require(F(9, 512) + F(110, 2048)/(1-F(13, 40)) < F(1, 10))
    gap = (F(485, 1000) - F(28, 100)*F(1552, 1000) - F(4, 1000)*7
           - F(1, 5)*F(1, 10))
    require(gap > F(1, 500))
    return gap


if __name__ == "__main__":
    count = sum(len(small(i)) for i in range(4, 120, 4))
    print("29 finite indices,", count, "strictly positive coefficients")
    p, left, right = seventh()
    print("Positive coefficients on both halves:", len(left), len(right))
    print("Stability coefficient before rounding down:", constants())
    print("PASS")
