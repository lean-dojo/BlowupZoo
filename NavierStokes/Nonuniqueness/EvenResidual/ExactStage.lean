/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.StageBounds
public import NavierStokes.Nonuniqueness.EvenResidual.FieldRows
public import NavierStokes.Nonuniqueness.EvenResidual.PressureLaurent
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FrozenEvenFields
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorEnergy

/-!
# The first stage of the even kernel on the paper fields

The data entries of the even kernel are the coefficients of the paper even fields
(`paperEvenFieldN a`, the stored fields with the pressure of the paper) on the grid `2^-37`:
the radial, swirl and pressure coefficients, the doubled divergence stencil of the radial
coefficients, which is `-2μ_l` times the overwritten polar coefficients (`evDataInt_polar`), and
minus the coefficients of the intermediate tables (`evSrcInt_table`). So the real first-stage
values `evStage a v l β` (the values `evStageReal` of the kernel at the scale of the
coefficients) are the first-stage rows `fieldRow` of the velocity components with the transforms
of the vector, `-2μ_l` times those of the polar component, the pressure rows `pressRow` with the
modes `-(2m+1) sin ((2m+1)β)` and `cos ((2m+1)β) / cos β`, and minus the `β` coefficients of the
intermediate tables (`evStage_radial` and its companions).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics Finset NavierStokes.Nonuniqueness.Determinant
open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.SpectralProfile

/-- The paper even field `a`, the field `0` beyond the stored fields. -/
def paperEvenFieldN (a : ℕ) : DecayingCoefficients 300 150 :=
  paperEvenField (if h : a < 19 then ⟨a, h⟩ else 0)

/-- The coefficients of the intermediate table of the field `a`, those of `0` beyond the stored
fields. -/
def interCoeffsN (a : ℕ) : Fin 3 → Fin 301 → Fin 150 → ℝ :=
  intermediateCoeffs (if h : a < 19 then ⟨a, h⟩ else 0)

/-- Every paper even field uses compactification scale 22, including the fallback field selected
outside the stored index range. -/
theorem paperEvenFieldN_scale (a : ℕ) : (paperEvenFieldN a).scale = 22 :=
  storedEvenField_scale (if h : a < 19 then ⟨a, h⟩ else 0)

/-- The real first-stage value of the vector `v` of the field `a` at the column `l` at `β`, at
the scale of the coefficients. -/
def evStage (a v l : ℕ) (β : ℝ) : ℝ := evStageReal a v l β / 2 ^ 37

/-! ### The data entries -/

section Data

variable {a : ℕ} (ha : a < 19) {l : ℕ} (hl : l < 150)
include ha hl

/-- For a stored field, radial mode `m < 300` and angular column `l < 150`, the kernel radial
integer is the paper coefficient scaled by `2^37`. -/
theorem evDataInt_radial {m : ℕ} (hm : m < 300) :
    (evDataInt a 0 l m : ℝ) = 2 ^ 37 * (paperEvenFieldN a).radial ⟨m, hm⟩ ⟨l, hl⟩ := by
  have hp := (storedEvenTables_precision ⟨a, ha⟩).2.1
  change (evRadialAt a l m : ℝ) = _
  unfold evRadialAt paperEvenFieldN
  rw [dite_eq_left ⟨ha, hm, hl⟩, dite_eq_left ha]
  change _ = 2 ^ 37 * (storedEvenField ⟨a, ha⟩).radial ⟨m, hm⟩ ⟨l, hl⟩
  rw [storedEvenField_radial]
  push_cast
  have e : (2 : ℝ) ^ 37 = 2 ^ (37 - (storedEvenTables ⟨a, ha⟩).radialPrecision) *
      2 ^ (storedEvenTables ⟨a, ha⟩).radialPrecision := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  field_simp

/-- The halved radial integer represents the paper radial coefficient at scale `2^36`, providing the
integral input to the doubled divergence stencil. -/
theorem evRadialHalf_eq {m : ℕ} (hm : m < 300) :
    (evRadialHalf a l m : ℝ) = 2 ^ 36 * (paperEvenFieldN a).radial ⟨m, hm⟩ ⟨l, hl⟩ := by
  have h := evDataInt_radial ha hl hm
  change (evRadialAt a l m : ℝ) = _ at h
  rw [evRadialAt_eq_two_mul] at h
  push_cast at h
  linarith

/-- The kernel swirl integer represents the paper swirl coefficient at scale `2^37` for stored
fields and the 300 by 150 mode window. -/
theorem evDataInt_swirl {m : ℕ} (hm : m < 300) :
    (evDataInt a 2 l m : ℝ) = 2 ^ 37 * (paperEvenFieldN a).swirl ⟨m, hm⟩ ⟨l, hl⟩ := by
  have hp := (storedEvenTables_precision ⟨a, ha⟩).2.2.2.1
  change (evSwirlAt a l m : ℝ) = _
  unfold evSwirlAt paperEvenFieldN
  rw [dite_eq_left ⟨ha, hm, hl⟩, dite_eq_left ha]
  change _ = 2 ^ 37 * (storedEvenField ⟨a, ha⟩).swirl ⟨m, hm⟩ ⟨l, hl⟩
  rw [storedEvenField_swirl]
  push_cast
  have e : (2 : ℝ) ^ 37 = 2 ^ (37 - (storedEvenTables ⟨a, ha⟩).swirlPrecision) *
      2 ^ (storedEvenTables ⟨a, ha⟩).swirlPrecision := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  field_simp

/-- The signed kernel pressure integer is the paper pressure coefficient at scale `2^37`; the sign
accounts for the pressure convention of the paper field. -/
theorem evDataInt_pressure {m : ℕ} (hm : m < 300) :
    (evDataInt a 3 l m : ℝ) = 2 ^ 37 * (paperEvenFieldN a).pressure ⟨m, hm⟩ ⟨l, hl⟩ := by
  have hp := (storedEvenTables_precision ⟨a, ha⟩).2.2.2.2.2
  change ((-evPressureAt a l m : ℤ) : ℝ) = _
  unfold evPressureAt paperEvenFieldN
  rw [dite_eq_left ⟨ha, hm, hl⟩, dite_eq_left ha]
  change _ = 2 ^ 37 * (-(storedEvenField ⟨a, ha⟩).pressure ⟨m, hm⟩ ⟨l, hl⟩)
  rw [storedEvenField_pressure]
  push_cast
  have e : (2 : ℝ) ^ 37 = 2 ^ (37 - (storedEvenTables ⟨a, ha⟩).pressurePrecision) *
      2 ^ (storedEvenTables ⟨a, ha⟩).pressurePrecision := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  field_simp

end Data

private theorem sum_fin_ite_eq {n : ℕ} (f : Fin n → ℝ) (P : Fin n → Prop) [DecidablePred P]
    (k0 : Fin n) (hP : ∀ k, P k ↔ k = k0) :
    ∑ k, (if P k then f k else 0) = f k0 := by
  rw [sum_eq_single k0 (fun k _ hk ↦ by rw [ite_eq_right (mt (hP k).mp hk)]) (by simp),
    ite_eq_left ((hP k0).mpr rfl)]

private theorem sum_fin_ite_none {n : ℕ} (f : Fin n → ℝ) (P : Fin n → Prop) [DecidablePred P]
    (hP : ∀ k, ¬P k) : ∑ k, (if P k then f k else 0) = 0 :=
  sum_eq_zero fun k _ ↦ ite_eq_right (hP k)

/-- The entry `m` of the divergence stencil of the even sines. -/
theorem divergenceCoefficients_evenSine_apply (c : Fin 300 → ℝ) (m : Fin 301) :
    Eigenpair.divergenceCoefficients 1 c m =
      (if h : (m : ℕ) < 300 then 3 / 2 * c ⟨m, h⟩ else 0) +
        (if h : 0 < (m : ℕ) then (2 * ((m : ℕ) : ℝ) + 1) / 4 * c ⟨m - 1, by omega⟩ else 0) -
        (if h : (m : ℕ) + 1 < 300 then (2 * ((m : ℕ) : ℝ) + 3) / 4 * c ⟨m + 1, h⟩ else 0) := by
  classical
  unfold Eigenpair.divergenceCoefficients
  rw [Finset.sum_apply]
  simp only [Eigenpair.divergenceColumn, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_ite, mul_one,
    mul_zero]
  have h1 : ∑ k : Fin 300, (if m = k.castSucc then c k * (3 / 2) else 0) =
      if h : (m : ℕ) < 300 then 3 / 2 * c ⟨m, h⟩ else 0 := by
    by_cases h : (m : ℕ) < 300
    · rw [dite_eq_left h, sum_fin_ite_eq (fun k ↦ c k * (3 / 2)) _ ⟨m, h⟩ fun k ↦ by
        simp only [Fin.ext_iff, Fin.val_castSucc]; omega]
      ring
    · rw [dite_eq_right h]
      exact sum_fin_ite_none _ _ fun k e ↦ h (by
        have := congrArg Fin.val e; simp only [Fin.val_castSucc] at this; omega)
  have h2 : ∑ k : Fin 300, (if m = k.succ then c k * Eigenpair.upperCoefficient 1 k else 0) =
      if h : 0 < (m : ℕ) then (2 * ((m : ℕ) : ℝ) + 1) / 4 * c ⟨m - 1, by omega⟩ else 0 := by
    by_cases h : 0 < (m : ℕ)
    · rw [dite_eq_left h, sum_fin_ite_eq (fun k ↦ c k * Eigenpair.upperCoefficient 1 k) _
        ⟨m - 1, by omega⟩ fun k ↦ by simp only [Fin.ext_iff, Fin.val_succ]; omega]
      simp only [Eigenpair.upperCoefficient, one_ne_zero, ↓reduceIte]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    · rw [dite_eq_right h]
      exact sum_fin_ite_none _ _ fun k e ↦ h (by
        have := congrArg Fin.val e; simp only [Fin.val_succ] at this; omega)
  have h3 : ∑ k : Fin 300, (if m = lowerRadialIndex k then
        c k * Eigenpair.lowerCoefficient 1 k else 0) =
      if h : (m : ℕ) + 1 < 300 then (2 * ((m : ℕ) : ℝ) + 3) / 4 * c ⟨m + 1, h⟩ else 0 := by
    have hpt : ∀ k : Fin 300, (if m = lowerRadialIndex k then
        c k * Eigenpair.lowerCoefficient 1 k else 0) =
        if (k : ℕ) = m + 1 then c k * ((2 * ((m : ℕ) : ℝ) + 3) / 4) else 0 := by
      intro k
      by_cases hk0 : (k : ℕ) = 0
      · simp [Eigenpair.lowerCoefficient, hk0]
      · have e : m = lowerRadialIndex k ↔ (k : ℕ) = m + 1 := by
          simp only [Fin.ext_iff, lowerRadialIndex]; omega
        by_cases hk : (k : ℕ) = m + 1
        · rw [ite_eq_left (e.mpr hk), ite_eq_left hk]
          simp only [Eigenpair.lowerCoefficient, hk0, one_ne_zero, ↓reduceIte]
          rw [hk]
          push_cast
          ring
        · rw [ite_eq_right (mt e.mp hk), ite_eq_right hk]
    rw [sum_congr rfl fun k _ ↦ hpt k]
    by_cases h : (m : ℕ) + 1 < 300
    · rw [dite_eq_left h, sum_fin_ite_eq (fun k ↦ c k * ((2 * ((m : ℕ) : ℝ) + 3) / 4)) _
        ⟨m + 1, h⟩ fun k ↦ by simp only [Fin.ext_iff]]
      ring
    · rw [dite_eq_right h]
      exact sum_fin_ite_none _ _ fun k e ↦ h (by have := k.isLt; omega)
  rw [h1, h2, h3]


/-- The radial half-integer array is zero beyond its 300 stored radial modes, supplying the endpoint
convention for the divergence stencil. -/
theorem evRadialHalf_of_le {a l m : ℕ} (hm : 300 ≤ m) : evRadialHalf a l m = 0 := by
  unfold evRadialHalf
  rw [dite_eq_right (by omega)]

/-- Multiplying the overwritten polar coefficients by `-2*μ_l` gives twice the even-sine divergence
stencil of the radial coefficients, including its extra endpoint mode. -/
theorem overwrittenPolar_apply (B : DecayingCoefficients 300 150) (m : Fin 301) (l : Fin 150) :
    -2 * evenAngularEigenvalue l * B.overwrittenPolar m l =
      2 * Eigenpair.divergenceCoefficients 1 (fun k ↦ B.radial k l) m := by
  have hμ : evenAngularEigenvalue (l : ℕ) ≠ 0 := by unfold evenAngularEigenvalue; positivity
  simp only [DecayingCoefficients.overwrittenPolar, evenSinePolarCoefficients, Pi.smul_apply,
    smul_eq_mul, Eigenpair.evenSineBranch]
  field_simp

/-- **The polar data entries**: the doubled divergence stencil is `-2μ_l` times the overwritten
polar coefficients. -/
theorem evDataInt_polar {a : ℕ} (ha : a < 19) {l : ℕ} (hl : l < 150) {m : ℕ} (hm : m < 301) :
    (evDataInt a 1 l m : ℝ) = 2 ^ 37 * (-2 * evenAngularEigenvalue l *
      (paperEvenFieldN a).overwrittenPolar ⟨m, hm⟩ ⟨l, hl⟩) := by
  have hpol := overwrittenPolar_apply (paperEvenFieldN a) ⟨m, hm⟩ ⟨l, hl⟩
  simp only at hpol
  rw [hpol, divergenceCoefficients_evenSine_apply]
  change (evStencilAt a l m : ℝ) = _
  unfold evStencilAt
  simp only
  have h0 : (evRadialHalf a l m : ℝ) =
      if h : m < 300 then 2 ^ 36 * (paperEvenFieldN a).radial ⟨m, h⟩ ⟨l, hl⟩ else 0 := by
    split_ifs with h
    · exact evRadialHalf_eq ha hl h
    · rw [evRadialHalf_of_le (by omega)]; simp
  have h2 : (evRadialHalf a l (m + 1) : ℝ) =
      if h : m + 1 < 300 then 2 ^ 36 * (paperEvenFieldN a).radial ⟨m + 1, h⟩ ⟨l, hl⟩
      else 0 := by
    split_ifs with h
    · exact evRadialHalf_eq ha hl h
    · rw [evRadialHalf_of_le (by omega)]; simp
  push_cast
  rw [h0, h2]
  by_cases hm0 : 0 < m
  · rw [ite_eq_left hm0, dite_eq_left hm0, evRadialHalf_eq ha hl (show m - 1 < 300 by omega)]
    split_ifs <;> ring
  · rw [ite_eq_right hm0, dite_eq_right hm0]
    split_ifs <;> ring

/-- **The table data entries**: minus the coefficients of the intermediate table. -/
theorem evSrcInt_table {a : ℕ} (ha : a < 19) {l : ℕ} (hl : l < 150) {k : ℕ} (hk : k < 3)
    {m : ℕ} (hm : m < 301) :
    (evSrcInt (4 + k) a l m : ℝ) = -(2 ^ 37 * interCoeffsN a ⟨k, hk⟩ ⟨m, hm⟩ ⟨l, hl⟩) := by
  unfold evSrcInt interCoeffsN intermediateCoeffs intermediateCoeffNat
  rw [ite_eq_right (by omega), dite_eq_left ha, show 4 + k - 4 = k by omega,
    show (Fin.ofNat 3 k : Fin 3) = ⟨k, hk⟩ from Fin.ext (by simp [Nat.mod_eq_of_lt hk])]
  push_cast
  ring

/-! ### The real first stage -/

/-- Increasing the odd pressure frequency by two reverses every existing coefficient of its cosine
quotient expansion; the new highest coefficient is handled separately. -/
theorem cosQuotientCoeff_succ {m i : ℕ} (hi : i ≤ m) :
    (cosQuotientCoeff (m + 1) i : ℝ) = -(cosQuotientCoeff m i : ℝ) := by
  unfold cosQuotientCoeff
  rw [ite_eq_right (show ¬(m + 1 < i) by omega), ite_eq_right (show ¬(m < i) by omega)]
  by_cases h0 : i = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    push_cast
    ring
  · rw [ite_eq_right h0, ite_eq_right h0, show m + 1 - i = (m - i) + 1 by omega]
    push_cast
    ring

/-- The recursively evaluated kernel cosine quotient is the finite cosine representative of `cos
((2*m+1)*β) / cos β`, including at zeros of the denominator. -/
theorem evCosQuot_eq (β : ℝ) (m : ℕ) : evCosQuot β m = cosQuotMode m β := by
  induction m with
  | zero => simp [evCosQuot, cosQuotMode, cosQuotientCoeff]
  | succ m ih =>
    rw [evCosQuot, ih]
    unfold cosQuotMode
    have hc : ∀ i ∈ range (m + 1), (cosQuotientCoeff (m + 1) i : ℝ) * Real.cos (2 * i * β) =
        -((cosQuotientCoeff m i : ℝ) * Real.cos (2 * i * β)) := fun i hi ↦ by
      rw [cosQuotientCoeff_succ (by have := mem_range.mp hi; omega), neg_mul]
    have hlast : (cosQuotientCoeff (m + 1) (m + 1) : ℝ) = 2 := by
      unfold cosQuotientCoeff
      rw [ite_eq_right (show ¬(m + 1 < m + 1) by omega),
        ite_eq_right (show ¬(m + 1 = 0) by omega)]
      simp
    have e : (2 * ((m + 1 : ℕ) : ℝ) * β) = (2 * (m : ℝ) + 2) * β := by push_cast; ring
    rw [sum_range_succ _ (m + 1), sum_congr rfl hc, sum_neg_distrib, hlast, e]

section Stage

variable {a : ℕ} (ha : a < 19) {l : ℕ} (hl : l < 150) (β : ℝ)
include ha hl

/-- For `a < 19`, `l < 150` and transforms 0 through 3, the rescaled radial stage is the
corresponding analytic radial first-stage row. -/
theorem evStage_radial {tr : ℕ} (htr : tr < 4) :
    evStage a tr l β = fieldRow (paperEvenFieldN a) 0 (evTransform tr) ⟨l, hl⟩ β := by
  have hs : evVSrc tr = 0 := by unfold evVSrc; split_ifs <;> omega
  have ht : evVTr tr = tr := by unfold evVTr; split_ifs <;> omega
  unfold evStage evStageReal
  rw [hs, ht, show evNrows evenKernel 0 = 300 from rfl, fieldRow, ← Fin.sum_univ_eq_sum_range
    (fun m ↦ (evSrcInt 0 a l m : ℝ) * evTransform tr m β), sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [show evSrcInt 0 a l m = evDataInt a 0 l m from rfl, evDataInt_radial ha hl m.isLt]
  field_simp

/-- The four polar stage vectors represent `-2*μ_l` times the overwritten polar first-stage rows;
the angular families later cancel this normalization. -/
theorem evStage_polar {tr : ℕ} (htr : tr < 4) :
    evStage a (4 + tr) l β = -2 * evenAngularEigenvalue l *
      fieldRow (paperEvenFieldN a) 1 (evTransform tr) ⟨l, hl⟩ β := by
  have hs : evVSrc (4 + tr) = 1 := by unfold evVSrc; split_ifs <;> omega
  have ht : evVTr (4 + tr) = tr := by unfold evVTr; split_ifs <;> omega
  unfold evStage evStageReal
  rw [hs, ht, show evNrows evenKernel 1 = 301 from rfl, fieldRow, ← Fin.sum_univ_eq_sum_range
    (fun m ↦ (evSrcInt 1 a l m : ℝ) * evTransform tr m β), sum_div, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [show evSrcInt 1 a l m = evDataInt a 1 l m from rfl, evDataInt_polar ha hl m.isLt]
  field_simp

/-- The four swirl stage vectors represent the analytic swirl rows with the same velocity,
derivative and quotient transforms as the radial source. -/
theorem evStage_swirl {tr : ℕ} (htr : tr < 4) :
    evStage a (8 + tr) l β = fieldRow (paperEvenFieldN a) 2 (evTransform tr) ⟨l, hl⟩ β := by
  have hs : evVSrc (8 + tr) = 2 := by unfold evVSrc; split_ifs <;> omega
  have ht : evVTr (8 + tr) = tr := by unfold evVTr; split_ifs <;> omega
  unfold evStage evStageReal
  rw [hs, ht, show evNrows evenKernel 2 = 300 from rfl, show fieldRow (paperEvenFieldN a) 2
    (evTransform tr) ⟨l, hl⟩ β = ∑ m : Fin 300, (paperEvenFieldN a).swirl m ⟨l, hl⟩ *
      evTransform tr m β from rfl, ← Fin.sum_univ_eq_sum_range
    (fun m ↦ (evSrcInt 2 a l m : ℝ) * evTransform tr m β), sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [show evSrcInt 2 a l m = evDataInt a 2 l m from rfl, evDataInt_swirl ha hl m.isLt]
  field_simp

/-- Stage vector 12 represents the β derivative of the paper pressure row, with its odd radial
cosine frequencies differentiated exactly. -/
theorem evStage_pressDeriv :
    evStage a 12 l β = pressRow (paperEvenFieldN a) pressModeDeriv ⟨l, hl⟩ β := by
  unfold evStage evStageReal
  rw [show evVSrc 12 = 3 from rfl, show evVTr 12 = 4 from rfl,
    show evNrows evenKernel 3 = 300 from rfl, pressRow, ← Fin.sum_univ_eq_sum_range
    (fun m ↦ (evSrcInt 3 a l m : ℝ) * evTransform 4 m β), sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [show evSrcInt 3 a l m = evDataInt a 3 l m from rfl, evDataInt_pressure ha hl m.isLt]
  simp only [evTransform, pressModeDeriv]
  field_simp

/-- Stage vector 13 represents the regularized pressure quotient by `cos β`, using its finite cosine
expansion at every β. -/
theorem evStage_pressQuot :
    evStage a 13 l β = pressRow (paperEvenFieldN a) cosQuotMode ⟨l, hl⟩ β := by
  unfold evStage evStageReal
  rw [show evVSrc 13 = 3 from rfl, show evVTr 13 = 5 from rfl,
    show evNrows evenKernel 3 = 300 from rfl, pressRow, ← Fin.sum_univ_eq_sum_range
    (fun m ↦ (evSrcInt 3 a l m : ℝ) * evTransform 5 m β), sum_div]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [show evSrcInt 3 a l m = evDataInt a 3 l m from rfl, evDataInt_pressure ha hl m.isLt]
  simp only [evTransform, evCosQuot_eq]
  field_simp

/-- Stage vectors 14 through 16 are the negatives of the three intermediate-table cosine rows, so
the residual program subtracts the intended table. -/
theorem evStage_table {k : ℕ} (hk : k < 3) :
    evStage a (14 + k) l β = -∑ m : Fin 301, interCoeffsN a ⟨k, hk⟩ m ⟨l, hl⟩ *
      Real.cos (2 * m * β) := by
  have hs : evVSrc (14 + k) = 4 + k := by unfold evVSrc; split_ifs <;> omega
  have ht : evVTr (14 + k) = 6 := by unfold evVTr; split_ifs <;> omega
  have hn : evNrows evenKernel (4 + k) = 301 := by
    unfold evNrows
    rw [show Nat.ble 4 (4 + k) = true from Nat.ble_eq.mpr (by omega), Bool.or_true]
    rfl
  unfold evStage evStageReal
  rw [hs, ht, hn, ← Fin.sum_univ_eq_sum_range
    (fun m ↦ (evSrcInt (4 + k) a l m : ℝ) * evTransform 6 m β), sum_div, ← sum_neg_distrib]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [evSrcInt_table ha hl hk m.isLt]
  simp only [evTransform]
  field_simp

end Stage

end NavierStokes.Nonuniqueness.EvenResidual
