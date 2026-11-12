#!/usr/bin/env python3
"""Record the exact coefficient map and provenance of the pinned UP.mat input.

This produces metadata, not a Lean certificate. Every finite binary64 value is
interpreted by its exact rational value. The polar array is reconstructed with
the source's `div_mat(..., "01")` stencil and negative angular eigenvalue scale.
No Julia notebook or large numerical workload is executed.
"""

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path

import numpy as np
from scipy.io import loadmat


COMMIT = "615ee6f3eca3abad7b5814fe9334bcd80bea0328"
RADIAL_MODES = 300
ANGULAR_MODES = 150
SHAPES = {
    "u1": (RADIAL_MODES, ANGULAR_MODES),
    "u2": (RADIAL_MODES + 1, ANGULAR_MODES),
    "u3": (RADIAL_MODES, ANGULAR_MODES),
    "p": (RADIAL_MODES, ANGULAR_MODES),
}


def rational_text(value):
    value = Fraction(value)
    return f"{value.numerator}/{value.denominator}"


def exact_matrix(array):
    return [[Fraction(float(value)) for value in row] for row in array]


def rational_digest(matrix):
    """Hash one n/d entry per line, rows first, with a trailing newline."""
    digest = hashlib.sha256()
    for row in matrix:
        for value in row:
            digest.update((rational_text(value) + "\n").encode("ascii"))
    return digest.hexdigest()


def polar_overwrite(radial):
    rows, columns = len(radial), len(radial[0])

    def entry(m, l):
        return radial[m][l] if 0 <= m < rows else Fraction(0)

    return [
        [
            -(
                Fraction(3, 2) * entry(m, l)
                + Fraction(m, 2) * entry(m - 1, l)
                - Fraction(m + 1, 2) * entry(m + 1, l)
            ) / ((2 * l + 2) * (2 * l + 3))
            for l in range(columns)
        ]
        for m in range(rows + 1)
    ]


def inspect(source_directory):
    source_directory = Path(source_directory)
    path = source_directory / "UP.mat"
    raw = loadmat(path)
    matrices = {}
    arrays = {}
    for name, shape in SHAPES.items():
        array = raw[name]
        if array.shape != shape or array.dtype != np.dtype("float64"):
            raise ValueError(f"Unexpected {name} schema: {array.shape}, {array.dtype}")
        if not np.isfinite(array).all():
            raise ValueError(f"Nonfinite value in {name}")
        arrays[name] = exact_matrix(array)
        matrices[name] = {
            "shape": list(shape),
            "storage": "IEEE-754 binary64 interpreted as exact rationals",
            "rational_sha256": rational_digest(arrays[name]),
        }

    scale = int(raw["scl_fac"].item())
    grid_shape = raw["shape"].reshape(-1).tolist()
    if scale != 22 or grid_shape != [4097, 2049]:
        raise ValueError(f"Unexpected scale/grid: {scale}, {grid_shape}")

    polar = polar_overwrite(arrays["u1"])
    max_difference = max(
        abs(polar[m][l] - arrays["u2"][m][l])
        for m in range(RADIAL_MODES + 1)
        for l in range(ANGULAR_MODES)
    )
    source_hashes = {
        name: hashlib.sha256((source_directory / name).read_bytes()).hexdigest()
        for name in ["UP.mat", "My_Vector.jl", "My_Scalar.jl", "My_Fourier.jl"]
    }
    return {
        "repository": "https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness",
        "commit": COMMIT,
        "source_sha256": source_hashes,
        "input_matrices": matrices,
        "scale": scale,
        "display_grid_shape": grid_shape,
        "indexing": "Zero-based row m and column l; source Julia indices are m+1 and l+1",
        "digest_encoding": "ASCII numerator/denominator plus newline, row-major order",
        "loader": {
            "boundary_index": 2,
            "domain": "frequency",
            "radial_coordinate": "beta = atan(physical_radius / 22)",
            "physical_velocity": "cos(beta) times compactified spherical components",
            "u1": "sin((2m+1)*beta) times even angular harmonic 2l+2",
            "u2": "Overwrite stored coefficients, then use negative angular derivative basis",
            "u3": "sin((2m+1)*beta) times sin((2l+1)*theta)",
            "p": "cos((2m+1)*beta) times cos(2l*theta)",
            "angular_conversion": "Direction 1 evaluation matrices; no in-place u1 conversion",
        },
        "reconstructed_polar": {
            "shape": [RADIAL_MODES + 1, ANGULAR_MODES],
            "formula": "-(3*B[m,l]+m*B[m-1,l]-(m+1)*B[m+1,l])/(2*(2l+2)*(2l+3))",
            "out_of_range_radial_entries": "0",
            "rational_sha256": rational_digest(polar),
            "maximum_exact_difference_from_stored_u2": rational_text(max_difference),
        },
        "trust": "Provenance and coefficient semantics only; no continuum estimate is certified",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source_directory", type=Path)
    parser.add_argument("--output", type=Path,
                        help="write the record here (the tracked copy is "
                             "NavierStokes/Nonuniqueness/Computation/profile-source.json); "
                             "print it otherwise")
    args = parser.parse_args()
    result = json.dumps(inspect(args.source_directory), indent=2) + "\n"
    if args.output:
        args.output.write_text(result)
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
