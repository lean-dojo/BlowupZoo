/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.GrowthRates
public import AffineCore.Design.Statement.Schedule
import AffineCore.Framework.ODE.Along
import AffineCore.Skeleton.Framework.StageAux.HitsSigns
import AffineCore.Skeleton.Framework.StageAux.RecoverG
public import AffineCore.Skeleton.Framework.StageAux.GrowthReadings
import AffineCore.Skeleton.Framework.ReadoutDict
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Core estimates for the growth recovery of the older layers

Estimates along a run of a stage field that the recovery of the growth boxes of the older layers
uses. The amplitude ratio `ampRatio` changes by the factor `e^{Δ rho}` when `Pamp` is fixed
(`ampRatio_eq_mul_exp`, `ampRatio_window`). `Pamp` grows at most like `e^{R (t - a)}` when its log
rate is at most `R`, covectors stay upward while the tilt is below `π/2`, `rho` drifts at most
linearly under vorticity and angle bounds, and the feedback and the coefficient `acoef` are bounded
by the angles and the effective gradient `calGState`.
-/

public section

noncomputable section

open Set


namespace AffineCore.Skeleton.StageAux.RecoverGParentCore

open BoxesGrowth GrowthRates

/-- If `Pamp` of layer `i` is the same in two states, their amplitude ratios differ by the factor
`e^{rho y - rho x}`. -/
private theorem ampRatio_eq_mul_exp {m : ℕ} (P : Planting m) (sig : Fin m → ℝ) (x y : StageState m)
    (i : Fin m) (hx : Readings.zeta P x i ≠ 0) (hy : Readings.zeta P y i ≠ 0)
    (hP : Readings.Pamp y i = Readings.Pamp x i) :
    BoxesGrowth.ampRatio P sig y i =
      BoxesGrowth.ampRatio P sig x i * Real.exp (Readings.rho P y i - Readings.rho P x i) := by
  unfold BoxesGrowth.ampRatio Readings.Aamp
  rw [RecoverG.Readings.norm_zeta_eq_exp_rho P x i hx,
      RecoverG.Readings.norm_zeta_eq_exp_rho P y i hy, hP, Real.exp_sub]
  have hex : Real.exp (Readings.rho P x i) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- With equal `Pamp`, a ratio in `[alo, ahi]` at `x` and a `rho` drift in `[dlo, dhi]`, the ratio
at `y` lies in `[alo e^{dlo}, ahi e^{dhi}]`. -/
theorem ampRatio_window {m : ℕ} (P : Planting m) (sig : Fin m → ℝ) (x y : StageState m) (i : Fin m)
    {alo ahi dlo dhi : ℝ} (hx : Readings.zeta P x i ≠ 0) (hy : Readings.zeta P y i ≠ 0)
    (hP : Readings.Pamp y i = Readings.Pamp x i)
    (hanch : alo ≤ BoxesGrowth.ampRatio P sig x i ∧ BoxesGrowth.ampRatio P sig x i ≤ ahi)
    (halo : 0 ≤ alo)
    (hdrift : dlo ≤ Readings.rho P y i - Readings.rho P x i ∧
      Readings.rho P y i - Readings.rho P x i ≤ dhi) :
    alo * Real.exp dlo ≤ BoxesGrowth.ampRatio P sig y i ∧
      BoxesGrowth.ampRatio P sig y i ≤ ahi * Real.exp dhi := by
  rw [ampRatio_eq_mul_exp P sig x y i hx hy hP]
  have h0 : 0 ≤ BoxesGrowth.ampRatio P sig x i := halo.trans hanch.1
  constructor
  · exact mul_le_mul hanch.1 (Real.exp_le_exp.2 hdrift.1) (Real.exp_pos _).le h0
  · exact mul_le_mul hanch.2 (Real.exp_le_exp.2 hdrift.2) (Real.exp_pos _).le (h0.trans hanch.2)

/-- For an admissible design the step `eta` takes values in `[0, 1]`. -/
theorem eta_mem_unit {P : DesignParams} (hP : P.Admissible) (t : ℝ) :
    0 ≤ P.eta t ∧ P.eta t ≤ 1 := by
  constructor
  · rcases le_or_gt t 0 with h | h
    · rw [hP.eta_zero t h]
    · rw [← hP.eta_zero 0 le_rfl]; exact hP.eta_mono h.le
  · rcases le_or_gt 1 t with h | h
    · rw [hP.eta_one t h]
    · rw [← hP.eta_one 1 le_rfl]; exact hP.eta_mono h.le

/-- An older vorticity in its assumed band is at most `omOldAbs · σ` in absolute value. -/
theorem abs_Omega_old_le {c : GrowthBoxConsts} {σ Ω : ℝ} (hσ : 0 < σ)
    (h : c.box.OmOldLoA * σ ≤ Ω ∧ Ω ≤ c.box.OmOldHiA * σ) : |Ω| ≤ omOldAbs c * σ := by
  unfold omOldAbs
  rw [abs_le]
  constructor
  · have h1 : -(max |c.box.OmOldLoA| |c.box.OmOldHiA|) ≤ c.box.OmOldLoA := by grind
    calc -(max |c.box.OmOldLoA| |c.box.OmOldHiA| * σ)
          = -(max |c.box.OmOldLoA| |c.box.OmOldHiA|) * σ := by ring
      _ ≤ c.box.OmOldLoA * σ := mul_le_mul_of_nonneg_right h1 hσ.le
      _ ≤ Ω := h.1
  · have h2 : c.box.OmOldHiA ≤ max |c.box.OmOldLoA| |c.box.OmOldHiA| :=
      (le_abs_self _).trans (le_max_right _ _)
    exact h.2.trans (mul_le_mul_of_nonneg_right h2 hσ.le)

/-- A top relative tilt in its assumed band is at most `vthTopAbs · s` in absolute value. -/
theorem abs_relTilt_top_le {c : GrowthBoxConsts} {s ϑ : ℝ} (hs : 0 < s)
    (h : c.box.vthTopLoA * s ≤ ϑ ∧ ϑ ≤ c.box.vthTopHiA * s) : |ϑ| ≤ vthTopAbs c * s := by
  unfold vthTopAbs
  rw [abs_le]
  constructor
  · have h1 : -(max |c.box.vthTopLoA| |c.box.vthTopHiA|) ≤ c.box.vthTopLoA := by grind
    calc -(max |c.box.vthTopLoA| |c.box.vthTopHiA| * s)
          = -(max |c.box.vthTopLoA| |c.box.vthTopHiA|) * s := by ring
      _ ≤ c.box.vthTopLoA * s := mul_le_mul_of_nonneg_right h1 hs.le
      _ ≤ ϑ := h.1
  · exact h.2.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_right _ _)) hs.le)

/-- Along a solution with positive `Pamp` whose log rate `acoef · slope` is at most `R` in absolute
value, `Pamp t ≤ Pamp a · e^{R (t - a)}`. -/
theorem Pamp_le_mul_exp_of_abs_rate {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hP : ∀ t ∈ Icc a b, 0 < Readings.Pamp (x t) i) {R : ℝ}
    (hrate : ∀ t ∈ Ioo a b, |Readings.acoef eta P t (x t) i * Readings.slope (x t) i| ≤ R)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Readings.Pamp (x t) i ≤ Readings.Pamp (x a) i * Real.exp (R * (t - a)) :=
  Pamp_le_mul_exp_of_solvesOn hx i hP (fun s hs ↦ (abs_le.1 (hrate s hs)).2) ht

/-- Along a solution with nonzero covector and tilt below `π/2`, a covector that starts upward stays
upward. -/
theorem zeta2_persist_along {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hz : ∀ s ∈ Icc a b, Readings.zeta P (x s) i ≠ 0)
    (htilt : ∀ s ∈ Icc a b, |BoxesGrowth.tiltChart P (x s) i| < Real.pi / 2)
    (h0 : 0 < Readings.zeta P (x a) i 1) : ∀ s ∈ Icc a b, 0 < Readings.zeta P (x s) i 1 := by
  have hdet : ∀ s ∈ Icc a b, Mat2.det ((x s).M i) ≠ 0 :=
    fun s hs ↦ Readings.det_ne_zero_of_zeta_ne_zero P (x s) i (hz s hs)
  have hcont : ContinuousOn (fun s ↦ Readings.zeta P (x s) i 1) (Icc a b) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn
      (Along.continuousOn_zeta hx i hdet)
  exact OldStrainState.zeta2_pos_persist P i hcont hz htilt h0

/-- Along a solution with upward covectors and bounds on the ramps, vorticities and angles below
layer `i`, `rho` of layer `i` drifts by at most the sum of their products times `t - a`. -/
theorem rho_drift_abs_le_along {m : ℕ} {eta : ℝ → ℝ} {P : Planting m} {u : ℝ → StageState m → ℝ}
    {U : Set (StageState m)} {a b : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a b x) (i : Fin m)
    (hz : ∀ s ∈ Icc a b, Readings.zeta P (x s) i ≠ 0)
    (hci : ∀ s ∈ Ioo a b, 0 < Readings.zeta P (x s) i 1)
    (hck : ∀ s ∈ Ioo a b, ∀ k : Fin m, k < i → 0 < Readings.zeta P (x s) k 1)
    {Wb B Θ : Fin m → ℝ}
    (hw : ∀ s ∈ Ioo a b, ∀ k : Fin m, k < i → |Readings.ramp eta P s k| ≤ Wb k)
    (hΩ : ∀ s ∈ Ioo a b, ∀ k : Fin m, k < i → |(x s).Omega k| ≤ B k)
    (hθ : ∀ s ∈ Ioo a b, ∀ k : Fin m, k < i → |OldStrainState.thetaIdx P (x s) k i| ≤ Θ k)
    {t : ℝ} (ht : t ∈ Icc a b) :
    |Readings.rho P (x t) i - Readings.rho P (x a) i| ≤
      (∑ k : Fin m, if k < i then Wb k * B k * Θ k else 0) * (t - a) := by
  have hρc : ContinuousOn (fun s ↦ Readings.rho P (x s) i) (Icc a t) :=
    (Along.continuousOn_rho hx i hz).mono (Icc_subset_Icc le_rfl ht.2)
  have hρd : ∀ s ∈ Ioo a t, HasDerivAt (fun τ ↦ Readings.rho P (x τ) i) _ s :=
    fun s hs ↦ Along.hasDerivAt_rho_ehat hx ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩ i
      (hz s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
  have hrate : ∀ s ∈ Ioo a t, |-(∑ k : Fin m, if k < i then
      Readings.ramp eta P s k * (x s).Omega k *
        (inner ℝ (Readings.ehat P (x s) k) (Readings.ehat P (x s) i) *
          inner ℝ (Mat2.perp (Readings.ehat P (x s) k)) (Readings.ehat P (x s) i)) else 0)| ≤
      ∑ k : Fin m, if k < i then Wb k * B k * Θ k else 0 := by
    intro s hs
    have hs' : s ∈ Ioo a b := ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
    rw [abs_neg]
    exact OldStrainState.abs_rhoSum_le eta P s (x s) i (hci s hs') (hck s hs') (hw s hs') (hΩ s hs')
      (hθ s hs')
  exact RecoverG.Scalar.abs_sub_le_mul_of_abs_deriv_le hρc hρd hrate t ⟨ht.1, le_rfl⟩

/-- The feedback of layer `i` is at most the sum of the products of the ramp, vorticity and angle
bounds below it, times `‖ζ‖ / ζ_1`. -/
theorem abs_feedbackIdx_le_angles {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ)
    (x : StageState m) (i : Fin m) (h2 : 0 < Readings.zeta P x i 1)
    (hchart : ∀ k : Fin m, k < i → 0 < Readings.zeta P x k 1)
    {Wb B Φ Θ : Fin m → ℝ}
    (hw : ∀ k : Fin m, k < i → |Readings.ramp eta P t k| ≤ Wb k)
    (hΩ : ∀ k : Fin m, k < i → |x.Omega k| ≤ B k)
    (hφ : ∀ k : Fin m, k < i → |BoxesGrowth.tiltChart P x k| ≤ Φ k)
    (hθ : ∀ k : Fin m, k < i → |OldStrainState.thetaIdx P x k i| ≤ Θ k) :
    |Readings.feedbackIdx eta P t x i| ≤
      (∑ k : Fin m, if k < i then Wb k * B k * Φ k * Θ k else 0) *
        ‖Readings.zeta P x i‖ / Readings.zeta P x i 1 := by
  have hzi : Readings.zeta P x i ≠ 0 := fun h ↦ by rw [h] at h2; simp at h2
  unfold Readings.feedbackIdx
  rw [abs_div, abs_neg, abs_of_pos h2, div_le_div_iff_of_pos_right h2, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  by_cases hk : k < i
  · rw [ite_eq_left hk, ite_eq_left hk]
    have hek : Readings.ehat P x k 0 = Real.sin (BoxesGrowth.tiltChart P x k) := by
      rw [OldStrainState.ehat_eq_unitAt_tiltChart P x k (hchart k hk), (Mat2.unitAt_coord _).1]
    have hdecomp : Readings.zeta P x i = ‖Readings.zeta P x i‖ • Readings.ehat P x i := by
      unfold Readings.ehat; exact (ReadoutDict.norm_smul_unitVec _).symm
    have hin : inner ℝ (Mat2.perp (Readings.ehat P x k)) (Readings.zeta P x i) =
        -(‖Readings.zeta P x i‖ * Real.sin (OldStrainState.thetaIdx P x k i)) := by
      conv_lhs => rw [hdecomp]
      rw [inner_smul_right, OldStrainState.inner_perp_ehat_ehat P x k i (hchart k hk) h2]
      ring
    rw [hek, hin, abs_mul, abs_mul, abs_mul, abs_neg, abs_mul, abs_norm]
    have hW := hw k hk; have hB := hΩ k hk; have hP := hφ k hk; have hT := hθ k hk
    have h0W : 0 ≤ Wb k := (abs_nonneg _).trans hW
    have h0B : 0 ≤ B k := (abs_nonneg _).trans hB
    have h0P : 0 ≤ Φ k := (abs_nonneg _).trans hP
    have hs1 : |Real.sin (BoxesGrowth.tiltChart P x k)| ≤ Φ k := Real.abs_sin_le_abs.trans hP
    have hs2 : |Real.sin (OldStrainState.thetaIdx P x k i)| ≤ Θ k := Real.abs_sin_le_abs.trans hT
    calc |Readings.ramp eta P t k| * |x.Omega k| * |Real.sin (BoxesGrowth.tiltChart P x k)| *
          (‖Readings.zeta P x i‖ * |Real.sin (OldStrainState.thetaIdx P x k i)|)
        ≤ Wb k * B k * Φ k * (‖Readings.zeta P x i‖ * Θ k) := by
          apply mul_le_mul (mul_le_mul (mul_le_mul hW hB (abs_nonneg _) h0W) hs1 (abs_nonneg _)
            (mul_nonneg h0W h0B)) (mul_le_mul_of_nonneg_left hs2 (norm_nonneg _)) (by positivity)
          exact mul_nonneg (mul_nonneg h0W h0B) h0P
      _ = Wb k * B k * Φ k * Θ k * ‖Readings.zeta P x i‖ := by ring
  · rw [ite_eq_right hk, ite_eq_right hk, abs_zero, zero_mul]

/-- The effective gradient on layer `i` is at most `|A0|` times its angle to the base plus the sum
of the ramped older gradients times their angles. -/
theorem abs_calGState_le {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (y : StageState m)
    (i : Fin m) :
    |GrowthReadings.calGState eta P t y i| ≤
      |P.A0| * |BoxesGrowth.tiltChart P y i + y.psi| +
        ∑ k : Fin m, if k < i then |Readings.ramp eta P t k| * |Readings.Aamp P y k| *
          |OldStrainState.thetaIdx P y k i| else 0 := by
  unfold GrowthReadings.calGState OldStrainState.thetaIdx BoxesGrowth.tiltChart
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    split_ifs with hk
    · rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
    · rw [abs_zero]

/-- For upward covectors and positive frequency, `|acoef| = |calGState| / (N ‖ζ‖)`. -/
theorem abs_acoef_le_calG {m : ℕ} (eta : ℝ → ℝ) (P : Planting m) (t : ℝ) (y : StageState m)
    (i : Fin m) (hζ2 : 0 < Readings.zeta P y i 1)
    (hchart : ∀ k : Fin m, k < i → 0 < Readings.zeta P y k 1) (hN : 0 < P.Nlay i) :
    |Readings.acoef eta P t y i| =
      |GrowthReadings.calGState eta P t y i| / (P.Nlay i * ‖Readings.zeta P y i‖) := by
  have hζ : Readings.zeta P y i ≠ 0 := fun h ↦ by rw [h] at hζ2; simp at hζ2
  rw [GrowthReadings.acoef_eq_calGState_div eta P t y i hζ2 hchart, abs_div,
    abs_of_pos (mul_pos hN (norm_pos_iff.2 hζ))]

end AffineCore.Skeleton.StageAux.RecoverGParentCore
