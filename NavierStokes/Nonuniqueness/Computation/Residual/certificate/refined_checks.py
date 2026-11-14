# generator of the row checks of the refined data rows and their assembly
import sys, os
import os
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.join(HERE, *(['..'] * 7))
BOUNDS = os.environ.get('RESIDUAL_BOUNDS', os.path.join(HERE, 'bounds'))
P = "NavierStokes/Nonuniqueness/Profile"
HDR = """/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module
"""
DATA = "NavierStokes.Nonuniqueness.Profile.RefinedResidualData"
ARR = [("Radial", "radial"), ("Swirl", "swirl"), ("Pressure", "pressure")]
RANGES = [(0, 400), (400, 400), (800, 400)]
PRANGES = [(0, 600), (600, 601)]

import textwrap


def _doc(text):
    parts = text.split('`')
    for i in range(1, len(parts), 2):
        parts[i] = parts[i].replace(' ', '\u00a0')
    return textwrap.fill('/-- ' + '`'.join(parts) + '\u00a0-/', 100,
                         break_long_words=False, break_on_hyphens=False).replace('\u00a0', ' ') + '\n'


def data_shard(name, low, k, start, count):
    return f"""{HDR}
public import {DATA}
public import CAS.Numerics.Tactic
meta import {DATA}

/-!
# Rows {start} to {start + count - 1} of the refined {low} data rows

Each stored row holds the truncated numerators of its words, at most `2 ^ 125` (`cega [fast]`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

/-- Refined {low} rows `{start} ≤ m < {start + count}` contain the `150` binary64
coefficients truncated toward zero on the grid `2^-120`, in signed `224`-bit slots.
Every integer numerator has absolute value at most `2^125`; the local range index is relative
to row `{start}`. -/
theorem refined{name}Rows_range{k} : RangeAll (fun m : Fin 1200 ↦
    dataRowCheck (refined{name}Row m) (refined{name}WordRows.getNat m) = true) {start} {count} := by
  unfold RangeAll
  cega [fast, batch := 20]

end NavierStokes.SpectralProfile
"""

def polar_shard(k, start, count):
    return f"""{HDR}
public import {DATA}
public import CAS.Numerics.Tactic
meta import {DATA}

/-!
# Rows {start} to {start + count - 1} of the refined polar data rows

Each stored polar row passes the stencil check against the radial rows and has entries at most
`2 ^ 125` (`cega [fast]`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics CompactifiedTrig

/-- For polar rows `{start} ≤ m < {start + count}` and all `l < 150`, the signed `224`-bit
numerators satisfy `|2 μ_l p_m + 3 x_m + m x_(m-1) - (m+1) x_(m+1)| ≤ μ_l`, where
`μ_l = (2l+2)(2l+3)` and radial coefficients are zero outside `m < 1200`.
The polar numerators are bounded by `2^125` in absolute value, at coefficient scale `2^120`;
the local range index is relative to row `{start}`. -/
theorem refinedPolarRows_range{k} : RangeAll (fun m : Fin (1200 + 1) ↦
    (polarStencilCheck 224 224 1200 150 refinedRadialRow refinedPolarRow m &&
      guardRowCheck (refinedPolarRow m)) = true) {start} {count} := by
  unfold RangeAll
  cega [fast, batch := 20]

end NavierStokes.SpectralProfile
"""

def assembly():
    imps = []
    for name, low in ARR:
        for k in range(len(RANGES)):
            imps.append(f"public import NavierStokes.Nonuniqueness.Profile.Certificates.Refined{name}ResidualRows{k}")
    for k in range(len(PRANGES)):
        imps.append(f"public import NavierStokes.Nonuniqueness.Profile.Certificates.RefinedPolarResidualRows{k}")
    body = []
    for name, low in ARR:
        body.append(f"""{_doc(f'All 1200 refined {low} rows pass the scale-`2^120` word-truncation check and the signed coefficient guard.')}theorem refined{name}Rows_check :
    ∀ m : Fin 1200, dataRowCheck (refined{name}Row m) (refined{name}WordRows.getNat m) = true :=
  forall_of_rangeAll (rangeAll_append (rangeAll_append refined{name}Rows_range0
    refined{name}Rows_range1) refined{name}Rows_range2)

/-- The refined {low} rows are packed rows of the residual program. -/
theorem packedRows_refined{name}Row : PackedRows 1200 refined{name}Row :=
  packedRows_of_guardRowCheck (fun _ ↦ slot_lt _ _ _) fun m hm ↦ by
    have h := refined{name}Rows_check ⟨m, hm⟩
    simp only [dataRowCheck, Bool.and_eq_true] at h
    exact h.2

/-- The refined {low} coefficients are within `2 ^ -120` of the rows. -/
theorem abs_refined{name}_sub_rowArray_le (m : Fin 1200) (l : Fin 150) :
    |((publishedCoefficient refined{name}Words m l : ℚ) : ℝ) -
        ((rowArray 1200 refined{name}Row m l : ℚ) : ℝ)| ≤ 1 / 2 ^ 120 :=
  abs_publishedCoefficient_sub_rowArray_le refined{name}Words_get refined{name}Rows_check m l
""")
    body.append("""/-- All 1201 refined polar rows pass both the rounded radial-overwrite stencil check and the signed
coefficient guard. -/
theorem refinedPolarRows_check : ∀ m : Fin (1200 + 1),
    (polarStencilCheck 224 224 1200 150 refinedRadialRow refinedPolarRow m &&
      guardRowCheck (refinedPolarRow m)) = true :=
  forall_of_rangeAll (show RangeAll _ 0 (600 + 601) from
    rangeAll_append refinedPolarRows_range0 refinedPolarRows_range1)

/-- The refined polar rows pass the stencil check against the radial rows. -/
theorem refinedPolarRows_stencil (m : Fin (1200 + 1)) :
    polarStencilCheck 224 224 1200 150 refinedRadialRow refinedPolarRow m = true := by
  have h := refinedPolarRows_check m
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- The refined polar rows are packed rows of the residual program. -/
theorem packedRows_refinedPolarRow : PackedRows (1200 + 1) refinedPolarRow :=
  packedRows_of_guardRowCheck (fun _ ↦ slot_lt _ _ _) fun m hm ↦ by
    have h := refinedPolarRows_check ⟨m, hm⟩
    simp only [Bool.and_eq_true] at h
    exact h.2
""")
    return f"""{HDR}
{chr(10).join(imps)}

/-!
# The refined candidate's data rows for the residual certificate

The checked rows give what the residual certificate needs of the refined candidate: the radial,
swirl and pressure coefficients are within `2 ^ -120` of packed rows with entries at most
`2 ^ 125`, and the stored polar rows pass the stencil check against the radial rows.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics CompactifiedTrig

{chr(10).join(body)}
end NavierStokes.SpectralProfile
"""

if __name__ == "__main__":
    root = sys.argv[1]
    for name, low in ARR:
        for k, (st, c) in enumerate(RANGES):
            open(f"{root}/{P}/Certificates/Refined{name}ResidualRows{k}.lean", "w").write(data_shard(name, low, k, st, c))
    for k, (st, c) in enumerate(PRANGES):
        open(f"{root}/{P}/Certificates/RefinedPolarResidualRows{k}.lean", "w").write(polar_shard(k, st, c))
    open(f"{root}/{P}/RefinedResidualCandidate.lean", "w").write(assembly())
