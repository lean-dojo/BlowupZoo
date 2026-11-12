"""Double-double arithmetic on numpy arrays.

A double-double number is an unevaluated sum hi + lo of two binary64 numbers with
|lo| <= ulp(hi)/2, which carries about 106 significant bits. The class DD wraps a pair of
equally shaped float64 arrays and supports broadcasting, indexing and the four arithmetic
operations with the error-free transformations of Dekker and Knuth. Matrix products use the
error-free splitting of Ozaki, Ogita, Oishi and Rump: each factor is cut into slices whose
pairwise products are exact in binary64 (see exact_matmul for the condition), so ordinary BLAS
calls produce exact partial products that are then summed in double-double.

Sines and cosines at rational multiples of pi are tabulated with mpmath and reduced by exact
integer arithmetic, so trigonometric tables on uniform grids are correct to double-double
accuracy.
"""

import math

import mpmath
import numpy as np

_SPLITTER = 134217729.0  # 2^27 + 1


def two_sum(a, b):
    s = a + b
    bb = s - a
    return s, (a - (s - bb)) + (b - bb)


def quick_two_sum(a, b):
    s = a + b
    return s, b - (s - a)


def _split(a):
    t = _SPLITTER * a
    hi = t - (t - a)
    return hi, a - hi


def two_prod(a, b):
    p = a * b
    ah, al = _split(a)
    bh, bl = _split(b)
    return p, ((ah * bh - p) + ah * bl + al * bh) + al * bl


class DD:
    """Array of double-double numbers."""

    __array_priority__ = 1000
    __slots__ = ("hi", "lo")

    def __init__(self, hi, lo=None):
        self.hi = np.asarray(hi, dtype=np.float64)
        self.lo = np.zeros_like(self.hi) if lo is None else np.asarray(lo, dtype=np.float64)

    # structure
    @property
    def shape(self):
        return self.hi.shape

    @property
    def T(self):
        return DD(self.hi.T, self.lo.T)

    def __len__(self):
        return len(self.hi)

    def __getitem__(self, idx):
        return DD(self.hi[idx], self.lo[idx])

    def __setitem__(self, idx, value):
        v = as_dd(value)
        self.hi[idx] = v.hi
        self.lo[idx] = v.lo

    def copy(self):
        return DD(self.hi.copy(), self.lo.copy())

    def reshape(self, *shape):
        return DD(self.hi.reshape(*shape), self.lo.reshape(*shape))

    def to_float(self):
        return self.hi + self.lo

    # arithmetic
    def __neg__(self):
        return DD(-self.hi, -self.lo)

    def __add__(self, other):
        o = as_dd(other)
        s, e = two_sum(self.hi, o.hi)
        t, f = two_sum(self.lo, o.lo)
        e = e + t
        s, e = quick_two_sum(s, e)
        e = e + f
        return DD(*quick_two_sum(s, e))

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-as_dd(other))

    def __rsub__(self, other):
        return as_dd(other) + (-self)

    def __mul__(self, other):
        o = as_dd(other)
        p, e = two_prod(self.hi, o.hi)
        e = e + (self.hi * o.lo + self.lo * o.hi)
        return DD(*quick_two_sum(p, e))

    __rmul__ = __mul__

    def __truediv__(self, other):
        o = as_dd(other)
        q1 = self.hi / o.hi
        r = self - o * q1
        q2 = r.hi / o.hi
        r = r - o * q2
        q3 = r.hi / o.hi
        s, e = quick_two_sum(q1, q2)
        return DD(s, e) + q3

    def __rtruediv__(self, other):
        return as_dd(other) / self

    def square(self):
        return self * self


def as_dd(x):
    return x if isinstance(x, DD) else DD(np.asarray(x, dtype=np.float64))


def dd_from_mpf(values):
    """Round an array of mpmath numbers to double-double."""
    arr = np.asarray(values, dtype=object)
    hi = np.empty(arr.shape)
    lo = np.empty(arr.shape)
    for idx, v in np.ndenumerate(arr):
        h = float(v)
        hi[idx] = h
        lo[idx] = float(v - h)
    return DD(hi, lo)


def dd_sum(x, axis=None):
    """Sum a DD array along an axis (or entirely) with double-double accumulation."""
    if axis is None:
        x = x.reshape(-1)
        axis = 0
    hi = np.moveaxis(x.hi, axis, 0)
    lo = np.moveaxis(x.lo, axis, 0)
    acc = DD(np.zeros(hi.shape[1:]))
    for k in range(hi.shape[0]):
        acc = acc + DD(hi[k], lo[k])
    return acc


# Error-free matrix products.

def _slices(X, axis, nslices, bits):
    """Cut X into slices relative to the maximum of each row (axis = 1) or column (axis = 0).
    With that maximum below 2^e, slice s (s = 0, 1, ...) is an integer multiple
    m * 2^(e - (s + 1) bits) with |m| <= 2^bits, and the slices sum to X up to a tail of at most
    2^(e - nslices bits) per entry."""
    X = np.array(X, dtype=np.float64, copy=True)
    out = []
    mx = np.max(np.abs(X), axis=axis, keepdims=True)
    mx = np.where(mx > 0, mx, 1.0)
    _, e = np.frexp(mx)  # mx < 2^e
    e = e.astype(np.float64)
    for _ in range(nslices):
        sigma = np.ldexp(1.0, (e + 53 - bits).astype(np.int64))
        q = (X + sigma) - sigma
        out.append(q)
        X = X - q
        e = e - bits
    return out


def exact_matmul(X, Y, nslices=6):
    """Double-double product of two float64 matrices by error-free splitting.

    With inner dimension k the slices have b = (53 - ceil(log2 k)) // 2 bits. Every entry of a
    slice product is then a sum of k integers of magnitude at most 2^(2 b) <= 2^53 / k in a
    common power-of-two unit, so every partial sum is an integer of magnitude at most 2^53 and
    BLAS computes it exactly in any summation order (barring underflow). The products of slices
    s and t with s + t < nslices are summed in double-double; six slices keep at least 120 bits
    relative to each row and column maximum for k <= 8192."""
    X = np.asarray(X, dtype=np.float64)
    Y = np.asarray(Y, dtype=np.float64)
    k = X.shape[1]
    bits = (53 - math.ceil(math.log2(max(k, 2)))) // 2
    xs = _slices(X, 1, nslices, bits)
    ys = _slices(Y, 0, nslices, bits)
    terms = []
    for s in range(nslices):
        for p in range(s + 1):
            terms.append(xs[p] @ ys[s - p])
    acc = DD(terms[0])
    for t in terms[1:]:
        acc = acc + t
    return acc


def dd_matmul(A, B):
    """Double-double matrix product; either factor may be a DD or a float64 array."""
    A = as_dd(A)
    B = as_dd(B)
    out = exact_matmul(A.hi, B.hi)
    corr = np.zeros(out.shape)
    if np.any(A.lo):
        corr = corr + A.lo @ B.hi
    if np.any(B.lo):
        corr = corr + A.hi @ B.lo
    return out + corr


# Trigonometric values at rational multiples of pi.

_TABLES = {}


def _pi_table(den):
    """sin(pi k / den) and cos(pi k / den) for k = 0 .. 2 den - 1 in double-double."""
    if den not in _TABLES:
        with mpmath.workdps(40):
            ks = range(2 * den)
            s = dd_from_mpf([mpmath.sinpi(mpmath.mpf(k) / den) for k in ks])
            c = dd_from_mpf([mpmath.cospi(mpmath.mpf(k) / den) for k in ks])
        _TABLES[den] = (s, c)
    return _TABLES[den]


def sincos_rational(num, den):
    """sin and cos of pi * num / den for an integer array num, as DD arrays."""
    s, c = _pi_table(den)
    k = np.mod(np.asarray(num, dtype=np.int64), 2 * den)
    return s[k], c[k]


def pi_dd():
    with mpmath.workdps(40):
        return dd_from_mpf([mpmath.pi])[0]
