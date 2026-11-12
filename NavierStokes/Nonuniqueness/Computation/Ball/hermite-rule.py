#!/usr/bin/env python3
"""Rational Hermite-exact quadrature rule on [-1, 1] for the certified ball quadrature.

The nodes are the Gauss-Legendre nodes of order n rounded to the grid 2^-bits; the value and
slope weights are the exact rational solution of the 2n moment equations
sum_i (w_i x_i^k + v_i k x_i^(k-1)) = int_{-1}^1 x^k, k < 2n, so the rule integrates every
polynomial of degree below 2n exactly. The script checks the moments, the order of the nodes
and prints the slope mass sum |v_i| and int prod (x - x_i)^2 / (2n)!. With --write FILE it
writes the JSON table read by Ball/RadialRule.lean (exact rationals as "numerator/denominator"
strings); --check FILE regenerates the table and compares it byte for byte.

Usage: python3 -I hermite-rule.py [--n 32] [--bits 96] [--write FILE | --check FILE]
"""
import argparse
import hashlib
import json
import math
import sys
from fractions import Fraction as F

import mpmath as mp


def gauss_nodes(n, dps):
    mp.mp.dps = dps
    xs = []
    for i in range(1, n + 1):
        x = mp.cos(mp.pi * (i - mp.mpf(1) / 4) / (n + mp.mpf(1) / 2))
        for _ in range(200):
            p0, p1 = mp.mpf(1), x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < mp.mpf(10) ** (-dps + 5):
                break
        xs.append(x)
    return sorted(xs)


def moment(k):
    return F(2, k + 1) if k % 2 == 0 else F(0)


def solve(A, b):
    n = len(A)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        inv = 1 / M[c][c]
        M[c] = [v * inv for v in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [a - f * e for a, e in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]


def rule(n, bits):
    xs = gauss_nodes(n, 3 * bits)
    nodes = [F(int(mp.nint(x * 2 ** bits)), 2 ** bits) for x in xs]
    A, b = [], []
    for k in range(2 * n):
        A.append([x ** k for x in nodes] + [k * x ** (k - 1) if k else F(0) for x in nodes])
        b.append(moment(k))
    sol = solve(A, b)
    w, v = sol[:n], sol[n:]
    for k in range(2 * n):
        s = sum(w[i] * nodes[i] ** k + (v[i] * k * nodes[i] ** (k - 1) if k else 0)
                for i in range(n))
        if s != moment(k):
            raise ValueError("moment %d not exact" % k)
    if any(nodes[i] >= nodes[i + 1] for i in range(n - 1)) or nodes[0] < -1 or nodes[-1] > 1:
        raise ValueError("nodes not increasing in [-1, 1]")
    coeffs = [F(1)]
    for c in nodes:
        for _ in range(2):
            new = [F(0)] * (len(coeffs) + 1)
            for j, a in enumerate(coeffs):
                new[j + 1] += a
                new[j] -= c * a
            coeffs = new
    nodal = sum(a * moment(j) for j, a in enumerate(coeffs))
    return nodes, w, v, nodal


def rat(q):
    return "%d/%d" % (q.numerator, q.denominator)


def document(n, bits, nodes, w, v):
    data = {"n": n, "bits": bits, "node": [rat(q) for q in nodes],
            "weight": [rat(q) for q in w], "slope": [rat(q) for q in v]}
    return json.dumps(data, indent=1) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=32)
    ap.add_argument("--bits", type=int, default=96)
    ap.add_argument("--write")
    ap.add_argument("--check")
    a = ap.parse_args()
    nodes, w, v, nodal = rule(a.n, a.bits)
    print("n %d bits %d slope mass %.4e nodal integral / (2n)! %.4e min weight %.4e" % (
        a.n, a.bits, float(sum(abs(x) for x in v)), float(nodal / math.factorial(2 * a.n)),
        float(min(w))))
    text = document(a.n, a.bits, nodes, w, v)
    print("sha256", hashlib.sha256(text.encode()).hexdigest())
    if a.write:
        with open(a.write, "w", encoding="utf-8") as f:
            f.write(text)
    if a.check:
        with open(a.check, encoding="utf-8") as f:
            if f.read() != text:
                print("table differs from the generated text", file=sys.stderr)
                sys.exit(1)
        print("table matches")


if __name__ == "__main__":
    main()
