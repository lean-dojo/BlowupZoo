/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.ResidualFinalChecks
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualTableGram

/-!
# The residual Gram enclosure of the lower family

The residual certificate of the shifted fields of the lower endpoint (`μ = 21/200`,
`residualCertificate`, checked in `ResidualFinalChecks`) has the rows `qRowAt` of `Q` as the rows of
its subtracted table (`dataRow_table`), so that `Shifted.abs_integral_inner_tableResidual_sub_le`
encloses the Gram entries of the residuals `tableResidual family qRowAt` within `residualRadius` of
`residualCenter`, and the weighted radii with the weights `4 κ_j` are at most `resEpsA` (`res_hεA`).
Written by `Computation/Shifted/residual-final.py`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open MeasureTheory CAS.Numerics
open Determinant (residualKernel oddTableField gramRad)
open scoped RealInnerProductSpace

/-- The rows of the subtracted table of the kernel are the rows `qRowAt` of `Q`. -/
theorem dataRow_table : ∀ k < 3, ∀ m < 301,
    residualCertificate.kernel.dataRow (4 + k) m = qRowAt k m := by
  intro k hk m hm
  have key : ∀ (l : List ℕ) (c : ℕ), l.length = 301 →
      listCheckFrom (qRowAt c) (fun _ ↦ true) 0 l.reverse = true →
        l.reverse.getD m 0 = qRowAt c m := fun l c hl hc ↦ by
      have h := (listCheckFrom_spec hc (k := m) (by rw [List.length_reverse, hl]; exact hm)).1
      rwa [Nat.zero_add] at h
  have hlen : ∀ k < 3, (dataLists (4 + k)).length = residualKernel.nrows (4 + k) := fun k hk ↦ by
    interval_cases k
    exacts [dataList_length.2.2.2.2.1, dataList_length.2.2.2.2.2.1, dataList_length.2.2.2.2.2.2]
  rw [show residualCertificate.kernel = residualKernelOf dataLists dataSums from rfl,
    residualKernelOf_dataRow (hlen k hk)
      (by interval_cases k <;> exact hm)]
  interval_cases k
  · exact key _ 0 dataList_length.2.2.2.2.1 dataList4_check
  · exact key _ 1 dataList_length.2.2.2.2.2.1 dataList5_check
  · exact key _ 2 dataList_length.2.2.2.2.2.2 dataList6_check

/-- The bound of the weighted radii of the Gram enclosure: `24816760927 / 2^60`, above
`16 kHi_ab 22³ E_ab ≤ 2.1525e-08` for every pair. -/
def resEpsA : ℚ := 24816760927 / 2 ^ 60

/-- **The weighted radii** with the weights `4 κ_j` are at most `resEpsA`. -/
theorem res_hεA (a b : Fin 25) :
    |shiftedWeight a * shiftedWeight b| * Ball.eigenvectorNormalization ^ 2 *
      residualRadius residualCertificate (min a b) (max a b) ≤ (resEpsA : ℝ) :=
  weighted_residualRadius_le residualCertificate (by decide +kernel) a b

end NavierStokes.Nonuniqueness.Shifted.Lower
