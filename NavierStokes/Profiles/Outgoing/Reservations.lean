/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Heat.HeatedOutgoing
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Four disjoint patch intervals in the outgoing wait

Lemma 4.8 (ii) provides four ordered disjoint intervals `I_j = X_R(α_j, β_j)` on which the outgoing
profile has `U = 0` and `E = c_patch f(η) X^{-1/2-λ}`; the heat compensation uses only `I₂`, and the
others stay free for later corrections (the intervals `I_pos` and `I_mean` of Theorem 4.6 (vi) among
them). They sit at the clock offsets `(-25, -20)`, `(-20, -15)`, `(-14, -9)` and `(-8, -3)` before
the pulse entrance, each of width five in the logarithmic clock. The first carries the five-row
repair after radial modulation, the second is the heat compensation patch, and the last two remain
pure powers after the heat correction. Each interval contains a closed support region with strict
margins, and the fields are restated in the similarity radius `R` with `X = R²/2`.

## Main definitions

* `Slot`: the four patch intervals, with endpoints `left`, `right` and support `window`.
* `closedPatch`: the closed support region inside each interval.
* `radialAmplitude`: the outgoing amplitude in the similarity radius.

## Main results

* `clean_fields`, `heated_fields`: the outgoing fields on the patches before and after the heat
  correction.
* `support_margins`, `closedPatch_subset`: the strict margins of the closed regions.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 4.8(ii) and Theorem 4.6(vi), with the four intervals reserved after equation (A.9) in
  Section A.2.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators
open NavierStokes.OutgoingProfile (Profile)

namespace NavierStokes.ReservedPatches

/-- The four patch intervals: the modulation repair, the heat compensation, and the positive-order
and mean corrections. -/
inductive Slot where
  | modulation
  | heat
  | positive
  | mean
  deriving DecidableEq

/-- Decoding a constructor index recovers the original reserved patch slot. -/
add_decl_doc NavierStokes.ReservedPatches.Slot.ofNat_ctorIdx

/-- The left end of each interval, as an offset of the logarithmic clock from the pulse entrance. -/
noncomputable def leftOffset : Slot → ℝ
  | .modulation => -25
  | .heat => -20
  | .positive => -14
  | .mean => -8

/-- The right end of each interval, as an offset of the logarithmic clock from the pulse
entrance. -/
noncomputable def rightOffset : Slot → ℝ
  | .modulation => -20
  | .heat => -15
  | .positive => -9
  | .mean => -3

/-- All offsets lie in `[-25, -3]`. -/
private theorem offset_bounds (s : Slot) :
    -25 ≤ leftOffset s ∧ leftOffset s < rightOffset s ∧ rightOffset s ≤ -3 := by
  cases s <;> norm_num [leftOffset, rightOffset]

/-- The clock value at the left end of an interval. -/
noncomputable def leftClock (F : Profile) (s : Slot) : ℝ :=
  F.data.core.pulseStart + leftOffset s

/-- The clock value at the right end of an interval. -/
noncomputable def rightClock (F : Profile) (s : Slot) : ℝ :=
  F.data.core.pulseStart + rightOffset s

/-- The left end of an interval in `X`. -/
noncomputable def left (F : Profile) (XR : ℝ) (s : Slot) : ℝ :=
  OutgoingDilation.radius XR (leftClock F s)

/-- The right end of an interval in `X`. -/
noncomputable def right (F : Profile) (XR : ℝ) (s : Slot) : ℝ :=
  OutgoingDilation.radius XR (rightClock F s)

/-- The open interval in `X`. -/
noncomputable def window (F : Profile) (XR : ℝ) (s : Slot) : Set ℝ :=
  Ioo (left F XR s) (right F XR s)

/-- The radius is strictly increasing in the clock. -/
theorem radius_strictMono (XR : ℝ) (hXR : 0 < XR) :
    StrictMono (OutgoingDilation.radius XR) := fun _ _ hab ↦
  mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hab) hXR

/-- The left end is positive. -/
theorem left_pos (F : Profile) (XR : ℝ) (hXR : 0 < XR) (s : Slot) :
    0 < left F XR s := OutgoingDilation.radius_pos XR _ hXR

/-- Each interval is nonempty. -/
theorem left_lt_right (F : Profile) (XR : ℝ) (hXR : 0 < XR) (s : Slot) :
    left F XR s < right F XR s :=
  radius_strictMono XR hXR (add_lt_add_right (offset_bounds s).2.1 _)

/-- The right end is positive. -/
theorem right_pos (F : Profile) (XR : ℝ) (hXR : 0 < XR) (s : Slot) :
    0 < right F XR s := (left_pos F XR hXR s).trans (left_lt_right F XR hXR s)

/-- Points of an interval are positive. -/
theorem mem_window_pos (F : Profile) (XR : ℝ) (hXR : 0 < XR)
    (s : Slot) {X : ℝ} (hX : X ∈ window F XR s) : 0 < X :=
  (left_pos F XR hXR s).trans hX.1

/-- Each interval lies in the wait, between the hold start and the pulse entrance. -/
theorem clock_inside_wait (F : Profile) (s : Slot) :
    F.data.core.holdStart < leftClock F s ∧ rightClock F s < F.data.core.pulseStart := by
  obtain ⟨hlo, _, hhi⟩ := offset_bounds s
  dsimp only [leftClock, rightClock, OutgoingSchedule.Parameters.pulseStart]
  constructor <;> linarith [F.data.core.wait_gt]

/-- Each interval ends before the switch radius. -/
theorem right_before_switch (F : Profile) (XR : ℝ) (hXR : 0 < XR) (s : Slot) :
    right F XR s < OutgoingDilation.switchRadius F XR := by
  refine radius_strictMono XR hXR ((clock_inside_wait F s).2.trans ?_)
  have hp := F.data.core.pulseLength_pos
  have hf := OutgoingTail.flattenEnd_gt_core F.data
  have hr := OutgoingTail.releaseStart_gt_flattenEnd F.data
  have ht := OutgoingTail.tailStart_gt_release F.data
  dsimp only [OutgoingSchedule.Parameters.endpoint] at hf
  dsimp only [HeatTailEdit.switchStart]
  linarith

/-- The heat interval starts at the patch radius of the heat compensation. -/
theorem heat_left (F : Profile) (XR : ℝ) :
    left F XR .heat = OutgoingDilation.patchRadius F XR := by rfl

/-- The right end is `e⁵` times the left end. -/
theorem right_eq_left_mul_exp (F : Profile) (XR : ℝ) (s : Slot) :
    right F XR s = left F XR s * Real.exp 5 := by
  unfold right left OutgoingDilation.radius rightClock leftClock
  rw [show rightOffset s = leftOffset s + 5 by cases s <;> norm_num [leftOffset, rightOffset],
    ← add_assoc, Real.exp_add]
  ring

/-- The heat interval ends at the patch radius times the right end of the compensation patch. -/
theorem heat_right (F : Profile) (XR : ℝ) :
    right F XR .heat = OutgoingDilation.patchRadius F XR *
      OutgoingDilation.compensationPatch.right := by
  rw [right_eq_left_mul_exp, heat_left]
  rfl

/-! ## Closed support regions with strict margins in the four windows -/

/-- The inner left end of the support region, relative to the left end: the first bump for the heat
interval and `e` otherwise. -/
noncomputable def innerLower : Slot → ℝ
  | .heat => SeparatedBumps.lower OutgoingDilation.compensationPatch (0 : Fin 3)
  | _ => Real.exp 1

/-- The inner right end of the support region, relative to the left end: the last bump for the heat
interval and `e⁴` otherwise. -/
noncomputable def innerUpper : Slot → ℝ
  | .heat => SeparatedBumps.upper OutgoingDilation.compensationPatch (2 : Fin 3)
  | _ => Real.exp 4

/-- The left end of the closed support region. -/
noncomputable def supportLeft (F : Profile) (XR : ℝ) (s : Slot) : ℝ :=
  left F XR s * innerLower s

/-- The right end of the closed support region. -/
noncomputable def supportRight (F : Profile) (XR : ℝ) (s : Slot) : ℝ :=
  left F XR s * innerUpper s

/-- The closed support region. -/
noncomputable def closedPatch (F : Profile) (XR : ℝ) (s : Slot) : Set ℝ :=
  Icc (supportLeft F XR s) (supportRight F XR s)

/-- The support region lies strictly inside the interval. -/
theorem support_margins (F : Profile) (XR : ℝ) (hXR : 0 < XR) (s : Slot) :
    left F XR s < supportLeft F XR s ∧
      supportLeft F XR s < supportRight F XR s ∧
      supportRight F XR s < right F XR s := by
  obtain ⟨hl, hm, hr⟩ : 1 < innerLower s ∧ innerLower s < innerUpper s ∧
      innerUpper s < Real.exp 5 := by
    cases s with
    | heat =>
      refine ⟨SeparatedBumps.lower_gt_left OutgoingDilation.compensationPatch (0 : Fin 3), ?_,
        SeparatedBumps.upper_lt_right OutgoingDilation.compensationPatch (2 : Fin 3)⟩
      have h := OutgoingDilation.compensationPatch.ordered
      norm_num [innerLower, innerUpper, SeparatedBumps.lower, SeparatedBumps.upper,
        FiveRowRank.cellLower, FiveRowRank.cellUpper, FiveRowRank.cellStep] at *
      linarith
    | modulation | positive | mean =>
      simp only [innerLower, innerUpper]
      exact ⟨by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 by norm_num),
        Real.exp_lt_exp.mpr (by norm_num), Real.exp_lt_exp.mpr (by norm_num)⟩
  have hp := left_pos F XR hXR s
  refine ⟨?_, mul_lt_mul_of_pos_left hm hp, ?_⟩
  · unfold supportLeft
    simpa only [mul_one] using mul_lt_mul_of_pos_left hl hp
  · rw [right_eq_left_mul_exp]
    exact mul_lt_mul_of_pos_left hr hp

/-- The support region lies in the open interval. -/
theorem closedPatch_subset (F : Profile) (XR : ℝ) (hXR : 0 < XR) (s : Slot) :
    closedPatch F XR s ⊆ window F XR s := fun _ hX ↦
  ⟨(support_margins F XR hXR s).1.trans_le hX.1, hX.2.trans_lt (support_margins F XR hXR s).2.2⟩

/-- The support region as a positive interval for the moment corrections. -/
noncomputable def momentPatch (F : Profile) (XR : ℝ) (hXR : 0 < XR)
    (s : Slot) : Core.PositiveInterval where
  left := supportLeft F XR s
  right := supportRight F XR s
  left_pos := (left_pos F XR hXR s).trans (support_margins F XR hXR s).1
  ordered := (support_margins F XR hXR s).2.1

/-! ## The fields on the four intervals -/

/-- The amplitude `A(η)` of the pure power `E = A(η) X^{-1/2-λ}` in the wait. -/
noncomputable def xAmplitude (F : Profile) (XR eta : ℝ) : ℝ :=
  OutgoingSchedule.radialAmplitude F.data.core.P F.data.core.dropLength F.data.core.lam
    F.data.core.holdStart * OutgoingSchedule.shape eta *
      Real.exp ((1 / 2 + F.data.core.lam) * (Real.log XR + F.data.core.holdStart))

/-- The amplitude is positive. -/
theorem xAmplitude_pos (F : Profile) (XR eta : ℝ) : 0 < xAmplitude F XR eta :=
  mul_pos (mul_pos (mul_pos F.data.core.P_pos (Real.exp_pos _)) (OutgoingSchedule.shape_pos eta))
    (Real.exp_pos _)

/-- The amplitude is smooth in `η`. -/
theorem xAmplitude_contDiff (F : Profile) (XR : ℝ) : ContDiff ℝ ∞ (xAmplitude F XR) :=
  (contDiff_const.mul OutgoingSchedule.shape_contDiff).mul contDiff_const

/-- On each interval, `U = 0` and `E = A(η) X^{-1/2-λ}`. -/
theorem clean_fields (F : Profile) (XR : ℝ) (hXR : 0 < XR) (s : Slot)
    (eta : ℝ) {X : ℝ} (hX : X ∈ window F XR s) :
    OutgoingDilation.U F XR (X, eta) = 0 ∧
      OutgoingDilation.E F XR (X, eta) =
        xAmplitude F XR eta * X ^ (-(1 / 2 + F.data.core.lam)) := by
  have hp := mem_window_pos F XR hXR s hX
  obtain ⟨hwl, hwr⟩ := clock_inside_wait F s
  have hlo := hwl.trans ((OutgoingDilation.radius_lt_iff XR X _ hXR hp).mp hX.1)
  have hhi : OutgoingDilation.clock XR X < F.data.core.pulseStart :=
    (lt_of_not_ge fun hn ↦ hX.2.not_ge
      ((OutgoingDilation.radius_le_iff XR X (rightClock F s) hXR hp).mpr hn)).trans hwr
  refine ⟨OutgoingSchedule.axial_shaped_wait F.data.core F.amp eta hlo.le hhi.le, ?_⟩
  have he : OutgoingDilation.clock XR X ≤ F.data.core.endpoint := by
    dsimp only [OutgoingSchedule.Parameters.endpoint]
    linarith [F.data.core.pulseLength_pos]
  change F.logE (OutgoingDilation.clock XR X, eta) = _
  rw [F.logE_before eta he, OutgoingSchedule.angular_shaped_wait F.data.core eta hlo.le]
  unfold xAmplitude
  rw [Real.rpow_def_of_pos hp]
  have hex :
      -(1 / 2 + F.data.core.lam) * (OutgoingDilation.clock XR X - F.data.core.holdStart) =
      (1 / 2 + F.data.core.lam) * (Real.log XR + F.data.core.holdStart) +
        Real.log X * -(1 / 2 + F.data.core.lam) := by
    rw [OutgoingDilation.clock, Real.log_div hp.ne' hXR.ne']
    ring
  rw [hex, Real.exp_add]
  ring

/-- Away from the heat interval, the heated profile has `U = 0` and
`E = A(η) X^{-1/2-λ}`. The heat interval is excluded because the heat correction acts there. -/
theorem heated_fields (F : Profile) (XR : ℝ) (hXR : 0 < XR)
    (c : ℝ → TerminalCompensation.Coeff) {s : Slot} (hs : s ≠ .heat)
    (eta : ℝ) {X : ℝ} (hX : X ∈ window F XR s) :
    HeatedOutgoing.U F XR (X, eta) = 0 ∧
      HeatedOutgoing.E F XR c (X, eta) =
        xAmplitude F XR eta * X ^ (-(1 / 2 + F.data.core.lam)) := by
  refine (clean_fields F XR hXR s eta hX).imp id fun h ↦ Eq.trans ?_ h
  have hp := mem_window_pos F XR hXR s hX
  have hst : rightOffset s ≤ leftOffset .heat ∨ rightOffset .heat ≤ leftOffset s := by
    cases s <;> simp_all [leftOffset, rightOffset] <;> norm_num
  rcases hst with h | h
  · apply HeatedOutgoing.E_before_patch F XR c eta X hXR hp
    rw [← heat_left]
    exact hX.2.le.trans ((radius_strictMono XR hXR).monotone (add_le_add_right h _))
  · apply HeatedOutgoing.E_between_patch_and_switch F XR c eta X hXR hp
    · rw [← heat_right]
      exact ((radius_strictMono XR hXR).monotone (add_le_add_right h _)).trans hX.1.le
    · exact hX.2.le.trans (right_before_switch F XR hXR s).le

/-! ## Conversion to the similarity radius R, where X = R squared / 2 -/

/-- The left end in `R = √(2X)`. -/
noncomputable def radialLeft (F : Profile) (XR : ℝ) (s : Slot) : ℝ :=
  Real.sqrt (2 * left F XR s)

/-- The right end in `R`. -/
noncomputable def radialRight (F : Profile) (XR : ℝ) (s : Slot) : ℝ :=
  Real.sqrt (2 * right F XR s)

/-- The left end of the support region in `R`. -/
noncomputable def radialSupportLeft (F : Profile) (XR : ℝ) (s : Slot) : ℝ :=
  Real.sqrt (2 * supportLeft F XR s)

/-- The right end of the support region in `R`. -/
noncomputable def radialSupportRight (F : Profile) (XR : ℝ) (s : Slot) : ℝ :=
  Real.sqrt (2 * supportRight F XR s)

/-- The open interval in `R`. -/
noncomputable def radialWindow (F : Profile) (XR : ℝ) (s : Slot) : Set ℝ :=
  Ioo (radialLeft F XR s) (radialRight F XR s)

/-- The closed support region in `R`. -/
noncomputable def radialClosedPatch (F : Profile) (XR : ℝ) (s : Slot) : Set ℝ :=
  Icc (radialSupportLeft F XR s) (radialSupportRight F XR s)

/-- The left end in `R` is positive. -/
theorem radialLeft_pos (F : Profile) (XR : ℝ) (hXR : 0 < XR) (s : Slot) :
    0 < radialLeft F XR s :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) (left_pos F XR hXR s))

/-- Each interval in `R` is nonempty. -/
theorem radial_left_lt_right (F : Profile) (XR : ℝ) (hXR : 0 < XR) (s : Slot) :
    radialLeft F XR s < radialRight F XR s :=
  Real.sqrt_lt_sqrt (mul_nonneg (by norm_num) (left_pos F XR hXR s).le)
    (mul_lt_mul_of_pos_left (left_lt_right F XR hXR s) (by norm_num))

/-- The support region in `R` lies strictly inside the interval. -/
theorem radial_support_margins (F : Profile) (XR : ℝ) (hXR : 0 < XR) (s : Slot) :
    radialLeft F XR s < radialSupportLeft F XR s ∧
      radialSupportLeft F XR s < radialSupportRight F XR s ∧
      radialSupportRight F XR s < radialRight F XR s := by
  obtain ⟨hl, hm, hr⟩ := support_margins F XR hXR s
  have ha := left_pos F XR hXR s
  have hb := ha.trans hl
  have hc := hb.trans hm
  exact ⟨Real.sqrt_lt_sqrt (by positivity) (by nlinarith),
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith),
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)⟩

/-- The support region in `R` lies in `R > 0`. -/
theorem radialSupportLeft_pos (F : Profile) (XR : ℝ) (hXR : 0 < XR) (s : Slot) :
    0 < radialSupportLeft F XR s :=
  (radialLeft_pos F XR hXR s).trans (radial_support_margins F XR hXR s).1

/-- Points of the interval in `R` map into the interval in `X`. -/
theorem radial_mem_window (F : Profile) (XR : ℝ) (hXR : 0 < XR) (s : Slot)
    {R : ℝ} (hR : R ∈ radialWindow F XR s) : R ^ 2 / 2 ∈ window F XR s := by
  have hRp : 0 < R := (radialLeft_pos F XR hXR s).trans hR.1
  have hl := (sq_lt_sq₀ (Real.sqrt_nonneg _) hRp.le).mpr hR.1
  have hr := (sq_lt_sq₀ hRp.le (Real.sqrt_nonneg _)).mpr hR.2
  rw [Real.sq_sqrt (by linarith [left_pos F XR hXR s])] at hl
  rw [Real.sq_sqrt (by linarith [right_pos F XR hXR s])] at hr
  constructor <;> nlinarith

/-- The support region in `R` lies in the open interval. -/
theorem radial_closedPatch_subset (F : Profile) (XR : ℝ) (hXR : 0 < XR) (s : Slot) :
    radialClosedPatch F XR s ⊆ radialWindow F XR s := fun _ hR ↦
  ⟨(radial_support_margins F XR hXR s).1.trans_le hR.1,
    hR.2.trans_lt (radial_support_margins F XR hXR s).2.2⟩

/-- The amplitude `A_R(η) = 2^{1/2+λ} A(η)` in the radius `R`. -/
noncomputable def radialAmplitude (F : Profile) (XR eta : ℝ) : ℝ :=
  xAmplitude F XR eta * (2 : ℝ) ^ (1 / 2 + F.data.core.lam)

/-- The radial amplitude is positive. -/
theorem radialAmplitude_pos (F : Profile) (XR eta : ℝ) :
    0 < radialAmplitude F XR eta :=
  mul_pos (xAmplitude_pos F XR eta) (Real.rpow_pos_of_pos (by norm_num) _)

/-- The radial amplitude is smooth. -/
theorem radialAmplitude_contDiff (F : Profile) (XR : ℝ) :
    ContDiff ℝ ∞ (radialAmplitude F XR) :=
  (xAmplitude_contDiff F XR).mul contDiff_const

/-- `A_R(η) = A_R(0)/(1 + η²)`. -/
theorem radialAmplitude_shape (F : Profile) (XR eta : ℝ) :
    radialAmplitude F XR eta = radialAmplitude F XR 0 / (1 + eta ^ 2) := by
  simp only [radialAmplitude, xAmplitude, OutgoingSchedule.shape, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, inv_one, mul_one, div_eq_mul_inv]
  ring

/-- `(R²/2)^{-1/2-λ} = 2^{1/2+λ} R^{-1-2λ}`. -/
theorem square_half_power (lam R : ℝ) (hR : 0 < R) :
    (R ^ 2 / 2) ^ (-(1 / 2 + lam)) =
      (2 : ℝ) ^ (1 / 2 + lam) * R ^ (-1 - 2 * lam) := by
  have hX : 0 < R ^ 2 / 2 := by positivity
  rw [Real.rpow_def_of_pos hX, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos hR, ← Real.exp_add,
    Real.log_div (pow_ne_zero 2 hR.ne') (by norm_num), Real.log_pow]
  congr 1
  ring

end NavierStokes.ReservedPatches
