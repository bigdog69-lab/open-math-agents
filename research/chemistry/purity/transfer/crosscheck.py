"""Independent tests for the scalar proof. Run in the paper directory.
Only the Python standard library is required.
"""
from fractions import Fraction as Q
from math import comb as C, prod, factorial
from pathlib import Path
from runpy import run_path

proof = run_path(str(Path(__file__).with_name("certificate.py")))


def verify(a, b):
    if a != b:
        raise ArithmeticError((a, b))


def U(n, i, r):
    if r < 0 or r > i:
        return Q(0)
    return Q(C(i, r) * C(i+r, r), 2**r * C(n, r))


def central(n, i):
    # Direct central coefficient in the Legendre polynomial.
    k = n // 2
    return Q(sum((-1)**r * C(i, r)**2 * C(n-i, k-r)
                 for r in range(min(i, k)+1)), C(n, k))


def horner(c, x):
    y = 0
    for f in reversed(c):
        y = f + x*y
    return y


def check_margins():
    count = 0
    for i in range(4, 120, 4):
        p = proof["small"](i)
        # Degree <= i, so i+1 distinct arguments check the polynomial identity.
        for n in range(146, 146+2*(i+1), 2):
            b = sum(U(n, i, r) for r in range(9, i+1, 2))
            delta = (1 - central(n, i) - Q(97, 200)*Q(i*(i+1), n)
                     + Q(7, 25)*4*U(n, i, 2) + Q(1, 250)*128*U(n, i, 7)
                     + Q(b, 5))
            verify(horner(p, n-146),
                   delta*1000*2**(2*i)*prod(range(n-i+1, n+1)))
            count += 1
    print(count, "polynomial evaluations against direct central coefficients")
    p, left, right = proof["seventh"]()
    for x in range(8):
        for t in (Q(10, 1+x), Q(10+x)):
            q = (1-Q(49, 100)*t+Q(7, 50)*t*t
                 + Q(7, 20)*(Q(49, 100)*t)**7/factorial(7)
                 - Q(73, 1000)*sum((Q(13, 25)*t)**r/factorial(r)
                                   for r in range(7)))
            verify(q, horner(p, t))
        verify(horner(left, x), (1+x)**7*horner(p, Q(10, 1+x)))
        verify(horner(right, x), horner(p, 10+x))
    print("Both degree-seven changes of variable match")


def recurrences():
    cases = steps = 0
    for n in [*range(2, 50, 2), 100, 146, 148, 200, 242]:
        for i in range(n+1):
            a = sum(U(n, i, r) for r in range(i+1))
            if i % 2 == 0:
                m = i // 2
                b = prod(Q(n+2*j+2, n-2*j-1) for j in range(m))
                verify(a, b)
                verify(central(n, i), (-1)**m * Q(C(i, m), 2**i) * a)
                verify(central(n, i), (-1)**m * Q(C(n//2+m, m)*C(n//2, m), C(n, i)))
            else:
                verify(central(n, i), 0)
            cases += 1
            if i+2 <= n:
                for r in range(i+3):
                    verify((n-i-1)*U(n, i+2, r) - (n+i+2)*U(n, i, r),
                           (2*i+3)*(U(n, i+1, r-1)-U(n, i+1, r)))
                    steps += 1
    print(cases, "central coefficients,", steps, "summand identities")


if __name__ == "__main__":
    check_margins()
    recurrences()
    print("PASS")
