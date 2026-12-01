/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.Binary64
public import CAS.Numerics.VectorLookup
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Published compensation coefficient data

All 270,000 binary64 frequency coefficients from pinned `approx_Q.mat` are
decoded as exact dyadic rationals. The MATLAB v7.3 array dimensions are
transposed before row-major extraction to retain the Julia radial-row and
angular-column interpretation.

The two derivative-bound endpoint tables are imported as proposals. Their
nonnegativity and ordering are finite checks; these checks do not establish
the represented matrix's continuum derivative bounds or the compensation
inequality for the fluid profile.

The module contains only data, its decoding and the natural frequencies of the
source bases. Certificates that read the coefficients import it without the
analytic definition of the compensation matrix. The finite checks use
`cega [fast]`, which follows the `cega.nativeCertificates` profile.

`Computation/Compensation/extract-compensation-inputs.py` extracts the words of `approx_Q.mat`
and `Q_bound.mat` and transposes the MATLAB arrays to radial-row, angular-column order. The
`generate-compensation-*.py` programs of the same folder propose the modules of
`Profile/Certificates/`, and `validate-compensation-grid-generators.py` decodes all 270,000 words
independently and compares the regenerated modules and tables with the tracked ones byte for
byte.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Source-ordered word trees for `A11,A12,A13,A22,A23,A33`. -/
def publishedCompensationWords : Fin 6 → Binary64WordTree (300 * 150) :=
  ![binary64_words% (include_str "Data/Compensation/A11.hex"),
    binary64_words% (include_str "Data/Compensation/A12.hex"),
    binary64_words% (include_str "Data/Compensation/A13.hex"),
    binary64_words% (include_str "Data/Compensation/A22.hex"),
    binary64_words% (include_str "Data/Compensation/A23.hex"),
    binary64_words% (include_str "Data/Compensation/A33.hex")]

/-- Exact rational decoding in the authenticated radial-row/angular-column indexing. -/
def publishedCompensationCoefficient (slot : Fin 6) (m : Fin 300) (l : Fin 150) : ℚ :=
  (publishedCompensationWords slot).value
    ⟨150 * m.val + l.val, by have := m.isLt; have := l.isLt; omega⟩

/-- Natural radial frequencies before casting to a scalar field. -/
def compensationRadialFrequencyNat (slot : Fin 6) (m : ℕ) : ℕ :=
  ![2 * m + 1, 2 * m + 1, 2 * m + 2, 2 * m + 1, 2 * m + 2, 2 * m + 2] slot

/-- Natural angular frequencies in source entry order. -/
def compensationAngularFrequencyNat (slot : Fin 6) (l : ℕ) : ℕ :=
  ![2 * l, 2 * l + 2, 2 * l + 1, 2 * l, 2 * l + 2, 2 * l] slot

end NavierStokes.SpectralProfile
