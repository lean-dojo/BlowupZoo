# The November data of Hou, Wang and Yang, as exact binary64 words

The computation behind [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3) starts from 48 MAT files of the authors'
repository,
[HouGroup2026/3d-navier-stokes-nonuniqueness](https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness/tree/1e20aa460d161a20ac11737ef6b5bc03ccf3801f)
at commit `1e20aa4`, folder `data/external/`. This folder has every binary64 number of those files in Lean: 9,411,269
numbers in 194 tables and 79 scalars, each as its 64-bit word. Nothing is rounded and no decimal is read.

| Folder | Source | What it is | Numbers |
|---|---|---|---:|
| `Profile/` | `UP.mat` | the approximate profile, 700 radial by 350 angular modes | 980,350 |
| `Eigenpair/` | `up_eig.mat` | the raw approximate unstable eigenpair, 300 by 150 | 180,150 |
| `Auxiliary/` | `up_w.mat` | the trial field behind the bound on `M₅ᵛ` | 180,150 |
| `Compensation/` | `approx_Q.mat` | the six entries of the compensation matrix `Q` | 270,000 |
| `BallEigenpairs/` | `eig.mat` | the 18 even and 25 odd retained eigenpairs of `Q` on the ball | 54,169 |
| `InverseEven/` | `phi_even/UP_phi_0.mat` to `UP_phi_17.mat` | the 18 raw even inverse trial fields | 3,242,700 |
| `InverseOdd/` | `phi_odd/up_phi_0.mat` to `up_phi_24.mat` | the 25 raw odd inverse trial fields | 4,503,750 |

Each folder has the text files of its tables, one word of 16 hexadecimal digits per line, a `provenance.json`, and the
Lean modules that embed the texts with `pinned_hex%` of SymLean. The record says, for every array, the source file and
its SHA-256, the variable, the basis and the normalization as the authors' loader reads them, and the equation of the
paper that uses it. A module does not build unless each text has the length and the digest written in the module.

[`Layout.lean`](Layout.lean) says how an entry is read: `word rows m l` is the binary64 word at row `m` and column `l`,
`value` its exact rational value, and `Field` bundles the four tables `u1`, `u2`, `u3`, `p` of a velocity and pressure
file, so the profile, the eigenpair, the auxiliary field and the 43 inverse trial fields are 46 values of one type.
[`Samples.lean`](Samples.lean) reads a few entries in the kernel. For instance the stored eigenvalue:

```lean
theorem eigenvalue_eq :
    binary64DyadicValue Eigenpair.eigenvalue = -4077108353970909 / 2 ^ 55 := by
  cega
```

These are data. No residual and no bound of the paper is proved here. The certificates of `ExactCert/`, and with them
the proof of Theorems 1 and 2 for the November data, read their numbers from these modules. The determinant route of
level 8 (`NavierStokes.nonuniqueness`) does not import them.
One thing to know before using them: the authors' loader recomputes `u2` from `u1` when it reads a field file, so the
stored `u2` tables are not what their computation uses.

## Building and checking

```sh
lake build NavierStokesNonuniquenessExactData
```

builds the 56 modules. It is not a default target. Building them checks every text file against the length and the
SHA-256 digest that its module gives, and the `provenance.json` of each folder records the SHA-256 digest of its MAT
files, which can be compared with the files of the commit above. Two tools that are not in the public repository
compare all the words with the MAT files. `NavierStokes/Nonuniqueness/Computation/Exact/check-data.py` checks the
SHA-256 digest of each of the 48 MAT files and compares every word of the text files and of the modules with the
arrays of the MAT files. With `--dump` it compares the words that the kernel reduces the compiled tables to, which
`scripts/DataWords.lean` writes: every one of the 9,411,269 entries of the tables and the 79 scalars. Writing the text
files and the records again uses `Computation/Compensation/extract-word-inputs.py`, and writing the modules again
uses `Computation/Exact/data-modules.py`. The three programs are in the folder
`generation/NavierStokes/Nonuniqueness/Computation/` of the Zenodo archive of the paper
([10.5281/zenodo.24760820](https://doi.org/10.5281/zenodo.24760820)), and the script is in its folder
`verification/scripts/`. The header of `check-data.py` gives the commands.
