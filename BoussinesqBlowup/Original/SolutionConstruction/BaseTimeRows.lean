/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.SolutionConstruction.Readout
public import BoussinesqBlowup.Original.Layer.TimeRates.Force.Corrector
import BoussinesqBlowup.Original.Kit.MixedBounds
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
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
# Time regularity of the base layer

The time derivatives of the base layer's fields, up to the blowup time. The base layer is the plane
wave of frequency `N0` turned by the stirrer angle and scaled by the base vorticity `Om0`, so each
time derivative is a sum of terms with at most as many derivatives of `ψ`. `base_time_rows` bounds
every mixed time and space derivative of the base temperature, vorticity and velocity by
`CB Ψ^j log N 1 ^ CB`, where `Ψ` bounds the derivatives of the stirrer.

The constants `CBAt`, `CHAt`, `RchiAt`, `CxAt` and `CbKinAt` collect what the time regularity of the
force needs, and `EregS7` is their combination, the regularity budget of chapter 10.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace SolutionConstruction

open Layer Tower PDE

variable {κ : ℝ} {Pr : Profiles}

/-- The base vorticity `Om0` is smooth when the stirrer is. -/
theorem base_time_rows_aux_Om0_smooth (T : TowerData κ Pr) (τ : ℝ) (hτ : 0 < τ)
    (hψ : ContDiffOn ℝ ∞ T.ψ (Icc 0 τ)) : ContDiffOn ℝ ∞ T.Om0 (Icc 0 τ) := by
  have hcont : ContinuousOn (fun s ↦ Real.sin (T.ψ s)) (Icc 0 τ) :=
    Real.continuous_sin.comp_continuousOn hψ.continuousOn
  have hsm : ContDiffOn ℝ ∞ (fun s ↦ κ * T.base.A0 * Real.sin (T.ψ s)) (Icc 0 τ) :=
    contDiffOn_const.mul (Real.contDiff_sin.comp_contDiffOn hψ)
  have hder : ∀ t ∈ Icc 0 τ,
      HasDerivWithinAt T.Om0 (κ * T.base.A0 * Real.sin (T.ψ t)) (Icc 0 τ) t := by
    intro t ht
    have : Fact (t ∈ Icc (0 : ℝ) τ) := ⟨ht⟩
    have hint : IntervalIntegrable (fun s ↦ Real.sin (T.ψ s)) volume 0 t :=
      (hcont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
    have h1 : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, Real.sin (T.ψ s))
        (Real.sin (T.ψ t)) (Icc 0 τ) t :=
      intervalIntegral.integral_hasDerivWithinAt_right hint
        (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
          (hcont.continuousWithinAt ht)
    have h2 := h1.const_mul (κ * T.base.A0)
    unfold TowerData.Om0
    exact h2
  have hU : UniqueDiffOn ℝ (Icc 0 τ) := uniqueDiffOn_Icc hτ
  have hdw : ∀ t ∈ Icc 0 τ, derivWithin T.Om0 (Icc 0 τ) t = κ * T.base.A0 * Real.sin (T.ψ t) :=
    fun t ht ↦ (hder t ht).derivWithin (hU t ht)
  rw [contDiffOn_infty_iff_derivWithin hU]
  exact ⟨fun t ht ↦ (hder t ht).differentiableWithinAt, hsm.congr hdw⟩

/-- The first coordinate of `u e_0 + v e_1` is `u`. -/
private theorem base_time_rows_aux_vec0 (u v : ℝ) : ((u • e 0 + v • e 1 : R2)) 0 = u := by simp [e]

/-- The second coordinate of `u e_0 + v e_1` is `v`. -/
private theorem base_time_rows_aux_vec1 (u v : ℝ) : ((u • e 0 + v • e 1 : R2)) 1 = v := by simp [e]

/-- A rotation preserves norms. -/
private theorem base_time_rows_aux_rot_norm (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (x : R2) :
    ‖((c * x 0 + s * x 1) • e 0 + (-s * x 0 + c * x 1) • e 1 : R2)‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two,
    base_time_rows_aux_vec0, base_time_rows_aux_vec1]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * h

/-- A cutoff supported in the ball of radius `ρ` vanishes at rotated points outside it. -/
theorem base_time_rows_aux_chi_van (χ : R2 → ℝ) {ρ : ℝ}
    (hρ : tsupport χ ⊆ Metric.closedBall (0 : R2) ρ)
    (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (x : R2) (hx : ρ < ‖x‖) :
    χ ((c * x 0 + s * x 1) • e 0 + (-s * x 0 + c * x 1) • e 1) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  have h1 := hρ hm
  rw [Metric.mem_closedBall, dist_zero_right, base_time_rows_aux_rot_norm c s hcs x] at h1
  linarith

/-- `⟨ξ_0, x⟩ = N0 (-sin ψ x_0 + cos ψ x_1)`. -/
theorem base_time_rows_aux_inner (T : TowerData κ Pr) (t : ℝ) (x : R2) :
    inner ℝ (T.xi 0 t) x = T.base.N0 * (-Real.sin (T.ψ t) * x 0 + Real.cos (T.ψ t) * x 1) := by
  simp [TowerData.xi, TowerData.xiN, TowerData.N, frameE2, e, inner_add_left, inner_smul_left,
      inner_neg_left,
    EuclideanSpace.inner_single_left]
  ring

/-- The rotation by `-ψ` in coordinates. -/
theorem base_time_rows_aux_rot (ψ : ℝ) (x : R2) :
    rot (-ψ) x = (Real.cos ψ * x 0 + Real.sin ψ * x 1) • e 0 +
      (-Real.sin ψ * x 0 + Real.cos ψ * x 1) • e 1 := by
  have h1 : Real.cos (-ψ) * x 0 - Real.sin (-ψ) * x 1 = Real.cos ψ * x 0 + Real.sin ψ * x 1 := by
    norm_num
  have h2 : Real.sin (-ψ) * x 0 + Real.cos (-ψ) * x 1 = -Real.sin ψ * x 0 + Real.cos ψ * x 1 := by
    norm_num
  simp only [rot, h1, h2]

/-- Space and time derivatives of a jointly smooth function commute. -/
theorem base_time_rows_aux_comm (a b : ℝ) (hab : a < b) (H : ℝ × R2 → ℝ)
    (hH : ContDiffOn ℝ ∞ H (Icc a b ×ˢ univ)) (w : List (Fin 2)) :
    ∀ (c : ℕ), ∀ t ∈ Icc a b, ∀ x : R2,
      iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin c (fun s ↦ H (s, y)) (Icc a b) t) x =
        iteratedDerivWithin c (fun s ↦ iteratedPartialDeriv w (fun y ↦ H (s, y)) x)
          (Icc a b) t := by
  intro c
  induction c with
  | zero => intro t _ x; simp only [iteratedDerivWithin_zero]
  | succ c ih =>
    intro t ht x
    have hHc := Kit.contDiffOn_iteratedDerivWithin_slice_fst a b hab H hH c
    have h1 : (fun y ↦ iteratedDerivWithin (c + 1) (fun s ↦ H (s, y)) (Icc a b) t) =
        fun y ↦ derivWithin (fun s ↦
          (fun z : ℝ × R2 ↦ iteratedDerivWithin c (fun s' ↦ H (s', z.2)) (Icc a b) z.1) (s, y))
          (Icc a b) t := by
      funext y; rw [iteratedDerivWithin_succ]
    rw [h1, Kit.iteratedFDerivWithin_eq_zero_of_flat_aux_comm a b hab w _ hHc t ht x,
        iteratedDerivWithin_succ]
    apply derivWithin_congr
    · intro s hs; exact ih s hs x
    · exact ih t ht x

/-- The time derivatives of `Om0` are `κ A0` times those of `sin ψ`. -/
theorem base_time_rows_aux_Om0 (T : TowerData κ Pr) (τ : ℝ) (hτ : 0 < τ)
    (hψ : ContDiffOn ℝ ∞ T.ψ (Icc 0 τ)) :
    ∀ i : ℕ, ∀ t ∈ Icc 0 τ, iteratedDerivWithin (i + 1) T.Om0 (Icc 0 τ) t =
      κ * T.base.A0 * iteratedDerivWithin i (fun s ↦ Real.sin (T.ψ s)) (Icc 0 τ) t := by
  have hU : UniqueDiffOn ℝ (Icc 0 τ) := uniqueDiffOn_Icc hτ
  have hcont : ContinuousOn (fun s ↦ Real.sin (T.ψ s)) (Icc 0 τ) :=
    Real.continuous_sin.comp_continuousOn hψ.continuousOn
  have hsin : ContDiffOn ℝ ∞ (fun s ↦ Real.sin (T.ψ s)) (Icc 0 τ) :=
    Real.contDiff_sin.comp_contDiffOn hψ
  have hder : ∀ t ∈ Icc 0 τ, derivWithin T.Om0 (Icc 0 τ) t = κ * T.base.A0 * Real.sin (T.ψ t) := by
    intro t ht
    have : Fact (t ∈ Icc (0 : ℝ) τ) := ⟨ht⟩
    have hint : IntervalIntegrable (fun s ↦ Real.sin (T.ψ s)) volume 0 t :=
      (hcont.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
    have h1 : HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, Real.sin (T.ψ s))
        (Real.sin (T.ψ t)) (Icc 0 τ) t :=
      intervalIntegral.integral_hasDerivWithinAt_right hint
        (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
          (hcont.continuousWithinAt ht)
    have h2 : HasDerivWithinAt T.Om0 (κ * T.base.A0 * Real.sin (T.ψ t)) (Icc 0 τ) t := by
      unfold TowerData.Om0; exact h1.const_mul (κ * T.base.A0)
    exact h2.derivWithin (hU t ht)
  intro i t ht
  rw [iteratedDerivWithin_succ']
  have hcongr := iteratedDerivWithin_congr (n := i) (s := Icc 0 τ)
    (f := derivWithin T.Om0 (Icc 0 τ))
      (g := fun s ↦ κ * T.base.A0 * Real.sin (T.ψ s)) (fun s hs ↦ hder s hs)
  rw [hcongr ht, iteratedDerivWithin_const_mul ht hU _
      ((hsin t ht).of_le (by exact_mod_cast le_top))]

/-- A chain rule bound: the `n`-th derivative of `g ∘ ψ` is at most `n! C D^n` when the derivatives
of `g` are at most `C` and those of `ψ` at most `D^i`. -/
theorem base_time_rows_aux_chain (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℕ) (C : ℝ)
    (hC : ∀ i ≤ n, ∀ (b : ℝ), |iteratedDeriv i g b| ≤ C) (ψ : ℝ → ℝ) (τ : ℝ) (hτ : 0 < τ)
    (hψ : ContDiffOn ℝ ∞ ψ (Icc 0 τ)) (D : ℝ) (t : ℝ) (ht : t ∈ Icc 0 τ)
    (hD : ∀ i, 1 ≤ i → i ≤ n → |iteratedDerivWithin i ψ (Icc 0 τ) t| ≤ D ^ i) :
    |iteratedDerivWithin n (fun s ↦ g (ψ s)) (Icc 0 τ) t| ≤ (n.factorial : ℝ) * C * D ^ n := by
  have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := g) (f := ψ) (n := n)
      (s := Icc 0 τ) (t := univ)
    (x := t) (N := ((⊤ : ℕ∞) : ℕ∞ω)) hg.contDiffOn hψ (by exact_mod_cast le_top) uniqueDiffOn_univ
      (uniqueDiffOn_Icc hτ)
    (fun _ _ ↦ mem_univ _) ht (C := C) (D := D) ?_ ?_
  · rw [← Real.norm_eq_abs, ← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]; exact h
  · intro i hi
    rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs];
        exact hC i hi _
  · intro i hi hin
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs]; exact hD i hi hin

/-- Every derivative of `sin` and `cos` is at most `1`. -/
theorem base_time_rows_aux_trig_bdd (n : ℕ) (b : ℝ) :
    |iteratedDeriv n Real.sin b| ≤ 1 ∧ |iteratedDeriv n Real.cos b| ≤ 1 :=
  ⟨Real.abs_iteratedDeriv_sin_le_one n b, Real.abs_iteratedDeriv_cos_le_one n b⟩

/-- The base profile `trig (N0 ⟨e₂'(b), x⟩) χ (rot (-b) x)` is smooth and vanishes outside the
support radius. -/
theorem base_time_rows_aux_shapes2 (χ : R2 → ℝ) (hχ : ContDiff ℝ ∞ χ) (ρ : ℝ)
    (hχρ : tsupport χ ⊆ Metric.closedBall (0 : R2) ρ) (N₀ : ℝ) :
    ∀ trig : ℝ → ℝ, (trig = Real.sin ∨ trig = Real.cos) →
    ContDiff ℝ ∞ (fun q : ℝ × R2 ↦
      trig (N₀ * (-Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1)) *
        χ ((Real.cos q.1 * q.2 0 + Real.sin q.1 * q.2 1) • e 0 +
          (-Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1) • e 1)) ∧
    (∀ (n : ℤ) (b : ℝ) (x : R2),
      (fun q : ℝ × R2 ↦ trig (N₀ * (-Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1)) *
        χ ((Real.cos q.1 * q.2 0 + Real.sin q.1 * q.2 1) • e 0 +
          (-Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1) • e 1))
        (b + n * (2 * π), x) =
      (fun q : ℝ × R2 ↦ trig (N₀ * (-Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1)) *
        χ ((Real.cos q.1 * q.2 0 + Real.sin q.1 * q.2 1) • e 0 +
          (-Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1) • e 1))
        (b, x)) ∧
    (∀ (b : ℝ) (x : R2), ρ < ‖x‖ →
      (fun q : ℝ × R2 ↦ trig (N₀ * (-Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1)) *
        χ ((Real.cos q.1 * q.2 0 + Real.sin q.1 * q.2 1) • e 0 +
          (-Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1) • e 1))
        (b, x) = 0) := by
  intro trig htrig
  have htrigs : ContDiff ℝ ∞ trig := by
    rcases htrig with h | h <;> rw [h]
    · exact Real.contDiff_sin
    · exact Real.contDiff_cos
  have hx0 : ContDiff ℝ ∞ (fun q : ℝ × R2 ↦ q.2 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hx1 : ContDiff ℝ ∞ (fun q : ℝ × R2 ↦ q.2 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hcos : ContDiff ℝ ∞ (fun q : ℝ × R2 ↦ Real.cos q.1) := Real.contDiff_cos.comp contDiff_fst
  have hsin : ContDiff ℝ ∞ (fun q : ℝ × R2 ↦ Real.sin q.1) := Real.contDiff_sin.comp contDiff_fst
  have hl1 : ContDiff ℝ ∞ (fun q : ℝ × R2 ↦ Real.cos q.1 * q.2 0 + Real.sin q.1 * q.2 1) :=
    (hcos.mul hx0).add (hsin.mul hx1)
  have hl2 : ContDiff ℝ ∞ (fun q : ℝ × R2 ↦ -Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1) :=
    (hsin.neg.mul hx0).add (hcos.mul hx1)
  have hrot : ContDiff ℝ ∞ (fun q : ℝ × R2 ↦
      (Real.cos q.1 * q.2 0 + Real.sin q.1 * q.2 1) • (e 0 : R2) +
        (-Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1) • (e 1 : R2)) :=
    (hl1.smul contDiff_const).add (hl2.smul contDiff_const)
  refine ⟨(htrigs.comp (contDiff_const.mul hl2)).mul (hχ.comp hrot),
      fun n b x ↦ ?_, fun b x hx ↦ ?_⟩
  · change trig (N₀ * (-Real.sin (b + n * (2 * π)) * x 0 + Real.cos (b + n * (2 * π)) * x 1)) * _ =
      trig (N₀ * (-Real.sin b * x 0 + Real.cos b * x 1)) * _
    rw [Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  · change trig (N₀ * (-Real.sin b * x 0 + Real.cos b * x 1)) *
      χ ((Real.cos b * x 0 + Real.sin b * x 1) • e 0 +
        (-Real.sin b * x 0 + Real.cos b * x 1) • e 1) = 0
    rw [base_time_rows_aux_chi_van χ hχρ (Real.cos b) (Real.sin b)
        (by rw [Real.cos_sq_add_sin_sq]) x hx, mul_zero]

/-- A spatial partial of `R (b, ·)` is a directional derivative of `R`. -/
theorem base_time_rows_aux_pd (R : ℝ × R2 → ℝ) (hR : ContDiff ℝ ∞ R) (b : ℝ) (x : R2) (j : Fin 2) :
    pd j (fun y ↦ R (b, y)) x = fderiv ℝ R (b, x) ((0 : ℝ), e j) := by
  unfold pd
  have hd : HasFDerivAt R (fderiv ℝ R (b, x)) (b, x) :=
    (hR.differentiable (by simp) (b, x)).hasFDerivAt
  have hι : HasFDerivAt (fun y : R2 ↦ ((b, y) : ℝ × R2)) (ContinuousLinearMap.inr ℝ ℝ R2) x :=
    hasFDerivAt_prodMk_right b x
  have hc : HasFDerivAt (fun y : R2 ↦ R (b, y))
      ((fderiv ℝ R (b, x)).comp (ContinuousLinearMap.inr ℝ ℝ R2)) x :=
    hd.comp x hι
  rw [hc.fderiv]
  simp

/-- Directional derivatives of a smooth function are smooth with one more derivative in the bound.
-/
private theorem base_time_rows_aux_dirB (Q : ℝ × R2 → ℝ) (hQ : ContDiff ℝ ∞ Q) (v : ℝ × R2) :
    ContDiff ℝ ∞ (fun q ↦ fderiv ℝ Q q v) ∧
    ∀ (n : ℕ) (q : ℝ × R2), ‖iteratedFDeriv ℝ n (fun q ↦ fderiv ℝ Q q v) q‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (n + 1) Q q‖ := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ Q) := (contDiff_infty_iff_fderiv.mp hQ).2
  refine ⟨(ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp h1, fun n q ↦ ?_⟩
  have h := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ) (f := fderiv ℝ Q) (c := v)
      (x := q) (n := n)
    (N := ((⊤ : ℕ∞) : ℕ∞ω)) h1.contDiffAt (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at h
  exact h

/-- Iterated spatial partials of a smooth function of `(b, x)` are smooth functions bounded by
higher derivatives. -/
private theorem base_time_rows_aux_xiterB : ∀ (w : List (Fin 2)) (Q : ℝ × R2 → ℝ), ContDiff ℝ ∞ Q →
    ∃ R : ℝ × R2 → ℝ, ContDiff ℝ ∞ R ∧
    (∀ (b : ℝ) (x : R2), iteratedPartialDeriv w (fun y ↦ Q (b, y)) x = R (b, x)) ∧
      ∀ (n : ℕ) (q : ℝ × R2), ‖iteratedFDeriv ℝ n R q‖ ≤ ‖iteratedFDeriv ℝ (n + w.length) Q q‖
  | [], Q, hQ => ⟨Q, hQ, fun _ _ ↦ rfl, fun n q ↦ by simp⟩
  | j :: w, Q, hQ => by
    obtain ⟨R', hR', hid', hb'⟩ := base_time_rows_aux_xiterB w Q hQ
    obtain ⟨hR, hbR⟩ := base_time_rows_aux_dirB R' hR' ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))
    refine ⟨fun q ↦ fderiv ℝ R' q ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)), hR,
        fun b x ↦ ?_, fun n q ↦ ?_⟩
    · change ∂[j] (iteratedPartialDeriv w (fun y ↦ Q (b, y))) x = _
      have hfun : iteratedPartialDeriv w (fun y ↦ Q (b, y)) = fun y ↦ R' (b, y) :=
        funext fun y ↦ hid' b y
      rw [hfun]
      unfold PDE.partialDeriv
      have hd : HasFDerivAt R' (fderiv ℝ R' (b, x)) (b, x) :=
        (hR'.differentiable (by simp) (b, x)).hasFDerivAt
      have hι : HasFDerivAt (fun y : R2 ↦ ((b, y) : ℝ × R2)) (ContinuousLinearMap.inr ℝ ℝ R2) x :=
        hasFDerivAt_prodMk_right b x
      have hc : HasFDerivAt (fun y : R2 ↦ R' (b, y))
          ((fderiv ℝ R' (b, x)).comp (ContinuousLinearMap.inr ℝ ℝ R2)) x :=
        hd.comp x hι
      rw [hc.fderiv]
      simp
    · have hv : ‖((0 : ℝ), EuclideanSpace.single j (1 : ℝ))‖ ≤ 1 := by norm_num
      have key : ‖iteratedFDeriv ℝ n (fun q ↦
          fderiv ℝ R' q ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))) q‖ ≤
          ‖iteratedFDeriv ℝ (n + 1 + w.length) Q q‖ :=
        calc ‖iteratedFDeriv ℝ n (fun q ↦
              fderiv ℝ R' q ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))) q‖
            ≤ ‖((0 : ℝ), EuclideanSpace.single j (1 : ℝ))‖ * ‖iteratedFDeriv ℝ (n + 1)
              R' q‖ := hbR n q
          _ ≤ 1 * ‖iteratedFDeriv ℝ (n + 1) R' q‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
          _ ≤ ‖iteratedFDeriv ℝ (n + 1 + w.length) Q q‖ := by rw [one_mul]; exact hb' (n + 1) q
      have hidx : n + 1 + w.length = n + (j :: w).length := by rw [List.length_cons]; omega
      rw [hidx] at key
      exact key

/-- Iterated derivatives in `b` of a smooth function of `(b, x)` are smooth functions bounded by
higher derivatives. -/
private theorem base_time_rows_aux_biterB : ∀ (i : ℕ) (Q : ℝ × R2 → ℝ), ContDiff ℝ ∞ Q →
    ∃ R : ℝ × R2 → ℝ, ContDiff ℝ ∞ R ∧
    (∀ (b : ℝ) (x : R2), iteratedDeriv i (fun b' ↦ Q (b', x)) b = R (b, x)) ∧
      ∀ (n : ℕ) (q : ℝ × R2), ‖iteratedFDeriv ℝ n R q‖ ≤ ‖iteratedFDeriv ℝ (n + i) Q q‖
  | 0, Q, hQ => ⟨Q, hQ, fun b x ↦ by simp [iteratedDeriv_zero], fun n q ↦ by simp⟩
  | i + 1, Q, hQ => by
    obtain ⟨R', hR', hid', hb'⟩ := base_time_rows_aux_biterB i Q hQ
    obtain ⟨hR, hbR⟩ := base_time_rows_aux_dirB R' hR' ((1 : ℝ), (0 : R2))
    refine ⟨fun q ↦ fderiv ℝ R' q ((1 : ℝ), (0 : R2)), hR, fun b x ↦ ?_, fun n q ↦ ?_⟩
    · rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv i (fun b' ↦ Q (b', x)) = fun b' ↦ R' (b', x) :=
        funext fun b' ↦ hid' b' x
      rw [hfun]
      have hd : HasFDerivAt R' (fderiv ℝ R' (b, x)) (b, x) :=
        (hR'.differentiable (by simp) (b, x)).hasFDerivAt
      have hι : HasDerivAt (fun b' : ℝ ↦ ((b', x) : ℝ × R2)) ((1 : ℝ), (0 : R2)) b :=
        (hasDerivAt_id b).prodMk (hasDerivAt_const b x)
      exact (hd.comp_hasDerivAt b hι).deriv
    · have hv : ‖((1 : ℝ), (0 : R2))‖ ≤ 1 := by norm_num
      calc ‖iteratedFDeriv ℝ n (fun q ↦ fderiv ℝ R' q ((1 : ℝ), (0 : R2))) q‖
          ≤ ‖((1 : ℝ), (0 : R2))‖ * ‖iteratedFDeriv ℝ (n + 1) R' q‖ := hbR n q
        _ ≤ 1 * ‖iteratedFDeriv ℝ (n + 1) R' q‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
        _ ≤ ‖iteratedFDeriv ℝ (n + 1 + i) Q q‖ := by rw [one_mul]; exact hb' (n + 1) q
        _ = ‖iteratedFDeriv ℝ (n + (i + 1)) Q q‖ := by rw [show n + 1 + i = n + (i + 1) by omega]

/-- Mixed derivatives in `b` and `x` are bounded by the full derivative of matching order. -/
private theorem base_time_rows_aux_mixB (Q : ℝ × R2 → ℝ) (hQ : ContDiff ℝ ∞ Q) (i : ℕ)
    (w : List (Fin 2)) :
    (∀ (b : ℝ) (x : R2), |iteratedDeriv i (fun b' ↦
      iteratedPartialDeriv w (fun y ↦ Q (b', y)) x) b| ≤
      ‖iteratedFDeriv ℝ (i + w.length) Q (b, x)‖) ∧
    ∀ x : R2, ContDiff ℝ ∞ (fun b' ↦ iteratedPartialDeriv w (fun y ↦ Q (b', y)) x) := by
  obtain ⟨R₁, hR₁, hid₁, hb₁⟩ := base_time_rows_aux_xiterB w Q hQ
  obtain ⟨R₂, _, hid₂, hb₂⟩ := base_time_rows_aux_biterB i R₁ hR₁
  have hfun : ∀ x : R2, (fun b' ↦ iteratedPartialDeriv w (fun y ↦ Q (b', y)) x) =
      fun b' ↦ R₁ (b', x) :=
    fun x ↦ funext fun b' ↦ hid₁ b' x
  refine ⟨fun b x ↦ ?_, fun x ↦ ?_⟩
  · rw [hfun x, hid₂ b x]
    calc |R₂ (b, x)| = ‖iteratedFDeriv ℝ 0 R₂ (b, x)‖ := by rw [norm_iteratedFDeriv_zero,
        Real.norm_eq_abs]
      _ ≤ ‖iteratedFDeriv ℝ (0 + i) R₁ (b, x)‖ := hb₂ 0 (b, x)
      _ ≤ ‖iteratedFDeriv ℝ (0 + i + w.length) Q (b, x)‖ := hb₁ (0 + i) (b, x)
      _ = ‖iteratedFDeriv ℝ (i + w.length) Q (b, x)‖ := by rw [Nat.zero_add]
  · rw [hfun x]; exact hR₁.comp (contDiff_id.prodMk contDiff_const)

/-- A combination `α R₁ + β R₂` with `|α|, |β| ≤ 1` has derivatives at most the sum. -/
private theorem base_time_rows_aux_combB (R₁ R₂ : ℝ × R2 → ℝ) (h₁ : ContDiff ℝ ∞ R₁)
    (h₂ : ContDiff ℝ ∞ R₂) (α β : ℝ)
    (hα : |α| ≤ 1) (hβ : |β| ≤ 1) :
    ContDiff ℝ ∞ (fun q ↦ α • R₁ q + β • R₂ q) ∧
    ∀ (m : ℕ) (q : ℝ × R2), ‖iteratedFDeriv ℝ m (fun q ↦ α • R₁ q + β • R₂ q) q‖ ≤
      ‖iteratedFDeriv ℝ m R₁ q‖ + ‖iteratedFDeriv ℝ m R₂ q‖ := by
  have hs₁ : ContDiff ℝ ∞ (fun q ↦ α • R₁ q) := h₁.const_smul α
  have hs₂ : ContDiff ℝ ∞ (fun q ↦ β • R₂ q) := h₂.const_smul β
  refine ⟨hs₁.add hs₂, fun m q ↦ ?_⟩
  have hm : (m : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast le_top
  rw [fun_iteratedFDeriv_add_apply (hs₁.contDiffAt.of_le hm) (hs₂.contDiffAt.of_le hm),
    iteratedFDeriv_const_smul_apply' (h₁.contDiffAt.of_le hm),
      iteratedFDeriv_const_smul_apply' (h₂.contDiffAt.of_le hm)]
  have hn₁ := norm_nonneg (iteratedFDeriv ℝ m R₁ q)
  have hn₂ := norm_nonneg (iteratedFDeriv ℝ m R₂ q)
  calc ‖α • iteratedFDeriv ℝ m R₁ q + β • iteratedFDeriv ℝ m R₂ q‖
      ≤ ‖α • iteratedFDeriv ℝ m R₁ q‖ + ‖β • iteratedFDeriv ℝ m R₂ q‖ := norm_add_le _ _
    _ = |α| * ‖iteratedFDeriv ℝ m R₁ q‖ + |β| * ‖iteratedFDeriv ℝ m R₂ q‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * ‖iteratedFDeriv ℝ m R₁ q‖ + 1 * ‖iteratedFDeriv ℝ m R₂ q‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hα hn₁) (mul_le_mul_of_nonneg_right hβ hn₂)
    _ = _ := by ring

/-- A smooth function that is `2π` periodic in `b` has bounded derivatives on bounded sets in `x`.
-/
private theorem base_time_rows_aux_supK (G : ℝ × R2 → ℝ) (hG : ContDiff ℝ ∞ G)
    (hper : ∀ (n : ℤ) (b : ℝ) (x : R2), G (b + n * (2 * π), x) = G (b, x)) (ρ : ℝ) (q : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i ≤ q, ∀ (b : ℝ) (x : R2), ‖x‖ ≤ ρ → ‖iteratedFDeriv ℝ i G (b, x)‖ ≤ K := by
  have hK : IsCompact (Icc (0 : ℝ) (2 * π) ×ˢ Metric.closedBall (0 : R2) ρ) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hone : ∀ i : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ (b : ℝ) (x : R2), ‖x‖ ≤ ρ →
      ‖iteratedFDeriv ℝ i G (b, x)‖ ≤ M := by
    intro i
    have hc : Continuous (fun p : ℝ × R2 ↦ iteratedFDeriv ℝ i G p) :=
      hG.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun b x hx ↦ ?_⟩
    have h2π : (0 : ℝ) < 2 * π := by positivity
    set b' : ℝ := toIcoMod h2π 0 b
    have hmem : b' ∈ Ico (0 : ℝ) (0 + 2 * π) := toIcoMod_mem_Ico h2π 0 b
    have hdecomp : b' + (toIcoDiv h2π 0 b : ℝ) * (2 * π) = b := by
      have := toIcoMod_add_toIcoDiv_zsmul h2π 0 b
      rw [zsmul_eq_mul] at this
      exact this
    have hGfun : G = fun p ↦ G (p + (((toIcoDiv h2π 0 b : ℝ) * (2 * π) : ℝ), (0 : R2))) := by
      funext p
      obtain ⟨b'', x''⟩ := p
      change G (b'', x'') = G (b'' + (toIcoDiv h2π 0 b : ℝ) * (2 * π), x'' + 0)
      rw [add_zero, hper]
    have heq : iteratedFDeriv ℝ i G (b, x) = iteratedFDeriv ℝ i G (b', x) := by
      conv_rhs => rw [hGfun, iteratedFDeriv_comp_add_right]
      congr 1
      change ((b, x) : ℝ × R2) = (b', x) + ((toIcoDiv h2π 0 b : ℝ) * (2 * π), (0 : R2))
      rw [Prod.mk_add_mk, add_zero, hdecomp]
    rw [heq]
    have hx' : x ∈ Metric.closedBall (0 : R2) ρ := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hx
    exact (hM (b', x) ⟨⟨hmem.1, by linarith [hmem.2]⟩, hx'⟩).trans (le_max_left _ _)
  choose M hM0 hM using hone
  refine ⟨∑ i ∈ Finset.range (q + 1), M i, Finset.sum_nonneg fun i _ ↦ hM0 i, fun i hi b x hx ↦ ?_⟩
  exact (hM i b x hx).trans
      (Finset.single_le_sum (fun j _ ↦ hM0 j) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))

/-- The derivatives of the base profile at frequency `a` are at most `c (1 + a)^q`. -/
private theorem base_time_rows_aux_expl (χ : R2 → ℝ) (hχ : ContDiff ℝ ∞ χ) (ρ : ℝ)
    (hχρ : tsupport χ ⊆ Metric.closedBall (0 : R2) ρ) (q : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (a : ℝ), 0 ≤ a → ∀ trig : ℝ → ℝ, (trig = Real.sin ∨ trig = Real.cos) →
      ∀ (b : ℝ) (x : R2), ‖iteratedFDeriv ℝ q (fun p : ℝ × R2 ↦
        trig (a * (-Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1)) *
          χ ((Real.cos p.1 * p.2 0 + Real.sin p.1 * p.2 1) • e 0 +
            (-Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1) • e 1))
        (b, x)‖ ≤ c * (1 + a) ^ q := by
  set h : ℝ × R2 → ℝ := fun p ↦ -Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1
  set G : ℝ × R2 → ℝ := fun p ↦ χ ((Real.cos p.1 * p.2 0 + Real.sin p.1 * p.2 1) • e 0 +
      (-Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1) • e 1)
  have hx0 : ContDiff ℝ ∞ (fun p : ℝ × R2 ↦ p.2 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hx1 : ContDiff ℝ ∞ (fun p : ℝ × R2 ↦ p.2 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hcos : ContDiff ℝ ∞ (fun p : ℝ × R2 ↦ Real.cos p.1) := Real.contDiff_cos.comp contDiff_fst
  have hsin : ContDiff ℝ ∞ (fun p : ℝ × R2 ↦ Real.sin p.1) := Real.contDiff_sin.comp contDiff_fst
  have hhs : ContDiff ℝ ∞ h := (hsin.neg.mul hx0).add (hcos.mul hx1)
  have hl1 : ContDiff ℝ ∞ (fun p : ℝ × R2 ↦ Real.cos p.1 * p.2 0 + Real.sin p.1 * p.2 1) :=
    (hcos.mul hx0).add (hsin.mul hx1)
  have hGs : ContDiff ℝ ∞ G := hχ.comp ((hl1.smul contDiff_const).add (hhs.smul contDiff_const))
  have hhper : ∀ (n : ℤ) (b : ℝ) (x : R2), h (b + n * (2 * π), x) = h (b, x) := by
    intro n b x
    change -Real.sin (b + n * (2 * π)) * x 0 + Real.cos (b + n * (2 * π)) * x 1 =
        -Real.sin b * x 0 +
        Real.cos b * x 1
    rw [Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  have hGper : ∀ (n : ℤ) (b : ℝ) (x : R2), G (b + n * (2 * π), x) = G (b, x) := by
    intro n b x
    change χ ((Real.cos (b + n * (2 * π)) * x 0 + Real.sin (b + n * (2 * π)) * x 1) • e 0 +
        (-Real.sin (b + n * (2 * π)) * x 0 + Real.cos (b + n * (2 * π)) * x 1) • e 1) =
      χ ((Real.cos b * x 0 + Real.sin b * x 1) • e 0 + (-Real.sin b * x 0 + Real.cos b * x 1) • e 1)
    rw [Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  obtain ⟨K₁, hK₁0, hK₁⟩ := base_time_rows_aux_supK h hhs hhper ρ q
  obtain ⟨K₂, hK₂0, hK₂⟩ := base_time_rows_aux_supK G hGs hGper ρ q
  refine ⟨2 ^ q * (q.factorial : ℝ) * (1 + K₁) ^ q * K₂, by positivity, ?_⟩
  intro a ha trig htrig b x
  have htrigs : ContDiff ℝ ∞ trig := by
    rcases htrig with h' | h' <;> rw [h']
    · exact Real.contDiff_sin
    · exact Real.contDiff_cos
  have htrigb : ∀ (i : ℕ) (y : ℝ), ‖iteratedFDeriv ℝ i trig y‖ ≤ 1 := by
    intro i y
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    rcases htrig with h' | h' <;> rw [h']
    · exact (base_time_rows_aux_trig_bdd i y).1
    · exact (base_time_rows_aux_trig_bdd i y).2
  set F : ℝ × R2 → ℝ := fun p ↦ trig (a * h p)
  have hah : ContDiff ℝ ∞ (fun p ↦ a * h p) := contDiff_const.mul hhs
  have hFs : ContDiff ℝ ∞ F := htrigs.comp hah
  have hprod : (fun p : ℝ × R2 ↦ trig (a * (-Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1)) *
      χ ((Real.cos p.1 * p.2 0 + Real.sin p.1 * p.2 1) • e 0 +
        (-Real.sin p.1 * p.2 0 + Real.cos p.1 * p.2 1) • e 1)) =
      fun p ↦ F p * G p := rfl
  rw [hprod]
  by_cases hx : ‖x‖ ≤ ρ
  · set D : ℝ := 1 + a * K₁ with hD
    have hD1 : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg ha hK₁0)
    have hFi : ∀ i ≤ q, ‖iteratedFDeriv ℝ i F (b, x)‖ ≤ (i.factorial : ℝ) * 1 * D ^ i := by
      intro i hi
      refine norm_iteratedFDeriv_comp_le (g := trig) (f := fun p ↦ a * h p) (n := i)
          (N := ((⊤ : ℕ∞) : ℕ∞ω))
        htrigs hah (by exact_mod_cast le_top) (b, x) (fun j _ ↦ htrigb j _) ?_
      intro j hj hji
      have hsm : iteratedFDeriv ℝ j (fun p ↦ a * h p) (b, x) = a • iteratedFDeriv ℝ j h (b, x) := by
        have hfn : (fun p ↦ a * h p) = fun p ↦ a • h p := rfl
        rw [hfn, iteratedFDeriv_const_smul_apply'
            ((hhs.of_le (by exact_mod_cast le_top)).contDiffAt)]
      rw [hsm, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
      calc a * ‖iteratedFDeriv ℝ j h (b, x)‖ ≤
            a * K₁ := mul_le_mul_of_nonneg_left (hK₁ j (by omega) b x hx) ha
        _ ≤ D := by rw [hD]; linarith
        _ ≤ D ^ j := le_self_pow₀ hD1 (by omega)
    have hL := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (A := ℝ) (n := q)
        (N := ((⊤ : ℕ∞) : ℕ∞ω)) hFs hGs (b, x)
      (by exact_mod_cast le_top)
    refine hL.trans ?_
    have hterm : ∀ i ∈ Finset.range (q + 1),
        (q.choose i : ℝ) * ‖iteratedFDeriv ℝ i F (b, x)‖ * ‖iteratedFDeriv ℝ (q - i) G (b, x)‖ ≤
          (q.choose i : ℝ) * ((q.factorial : ℝ) * D ^ q * K₂) := by
      intro i hi
      have hiq : i ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have h1 := hFi i hiq
      have h2 := hK₂ (q - i) (Nat.sub_le q i) b x hx
      have hfac : (i.factorial : ℝ) ≤ q.factorial := by exact_mod_cast Nat.factorial_le hiq
      have hpow : D ^ i ≤ D ^ q := pow_le_pow_right₀ hD1 hiq
      have h3 : (i.factorial : ℝ) * 1 * D ^ i ≤ (q.factorial : ℝ) * D ^ q := by
        rw [mul_one]; exact mul_le_mul hfac hpow (by positivity) (by positivity)
      calc (q.choose i : ℝ) * ‖iteratedFDeriv ℝ i F (b, x)‖ * ‖iteratedFDeriv ℝ (q - i) G (b, x)‖
          ≤ (q.choose i : ℝ) * ((q.factorial : ℝ) * D ^ q) * K₂ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)) h2 (norm_nonneg _)
              (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hsum : ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) = 2 ^ q := by
      exact_mod_cast Nat.sum_range_choose q
    rw [hsum]
    have hDle : D ≤ (1 + K₁) * (1 + a) := by linarith
    have hDq : D ^ q ≤ ((1 + K₁) * (1 + a)) ^ q := pow_le_pow_left₀ (zero_le_one.trans hD1) hDle q
    rw [mul_pow] at hDq
    have hq0 : (0 : ℝ) ≤ q.factorial := by positivity
    calc 2 ^ q * ((q.factorial : ℝ) * D ^ q * K₂) ≤
          2 ^ q * ((q.factorial : ℝ) * ((1 + K₁) ^ q * (1 + a) ^ q) * K₂) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDq hq0) hK₂0) (by positivity)
      _ = 2 ^ q * (q.factorial : ℝ) * (1 + K₁) ^ q * K₂ * (1 + a) ^ q := by ring
  · have hev : (fun p ↦ F p * G p) =ᶠ[nhds ((b, x) : ℝ × R2)] 0 := by
      have hopen : IsOpen {p : ℝ × R2 | ρ < ‖p.2‖} :=
        isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
      filter_upwards [hopen.mem_nhds (show ((b, x) : ℝ × R2) ∈
          {p : ℝ × R2 | ρ < ‖p.2‖} from not_le.1 hx)] with p hp
      obtain ⟨b', x'⟩ := p
      have hG0 : G (b', x') = 0 :=
        base_time_rows_aux_chi_van χ hχρ (Real.cos b') (Real.sin b')
          (by rw [Real.cos_sq_add_sin_sq]) x' hp
      change F (b', x') * G (b', x') = (0 : ℝ × R2 → ℝ) (b', x')
      rw [hG0, mul_zero]; rfl
    have hnot : ((b, x) : ℝ × R2) ∉ tsupport (fun p ↦ F p * G p) :=
      notMem_tsupport_iff_eventuallyEq.2 hev
    have hzero : iteratedFDeriv ℝ q (fun p ↦ F p * G p) (b, x) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm ↦ hnot (tsupport_iteratedFDeriv_subset q hm))
    rw [hzero, norm_zero]; positivity

/-- The template bound for `∂_t^n (f (s) Q (ψ s, y))`: at most `2^n Fb n! Cw D^n`. -/
private theorem base_time_rows_aux_templateG (Q : ℝ × R2 → ℝ) (hQ : ContDiff ℝ ∞ Q)
    (w : List (Fin 2)) (x : R2)
    (n : ℕ) (Cw : ℝ) (hCw0 : 0 ≤ Cw)
    (hCw : ∀ i ≤ n, ∀ b : ℝ, |iteratedDeriv i (fun b' ↦
      iteratedPartialDeriv w (fun y ↦ Q (b', y)) x) b| ≤ Cw)
    (hQs : ContDiff ℝ ∞ (fun b' ↦ iteratedPartialDeriv w (fun y ↦ Q (b', y)) x))
    (ψ f : ℝ → ℝ) (τ : ℝ) (hτ : 0 < τ) (hψ : ContDiffOn ℝ ∞ ψ (Icc 0 τ))
    (hf : ContDiffOn ℝ ∞ f (Icc 0 τ))
    (D Fb : ℝ) (hD1 : 1 ≤ D) (hFb0 : 0 ≤ Fb) (t : ℝ) (ht : t ∈ Icc 0 τ)
    (hD : ∀ i, 1 ≤ i → i ≤ n → |iteratedDerivWithin i ψ (Icc 0 τ) t| ≤ D ^ i)
    (hFb : ∀ i ≤ n, |iteratedDerivWithin i f (Icc 0 τ) t| ≤ Fb * D ^ i) :
    |iteratedPartialDeriv w (fun y ↦
        iteratedDerivWithin n (fun s ↦ f s * Q (ψ s, y)) (Icc 0 τ) t) x| ≤
      2 ^ n * Fb * ((n.factorial : ℝ) * Cw * D ^ n) := by
  have hU : UniqueDiffOn ℝ (Icc 0 τ) := uniqueDiffOn_Icc hτ
  set H : ℝ × R2 → ℝ := fun z ↦ f z.1 * Q (ψ z.1, z.2)
  have hHs : ContDiffOn ℝ ∞ H (Icc 0 τ ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1) (Icc 0 τ ×ˢ univ) :=
      hf.comp contDiffOn_fst (fun z hz ↦ hz.1)
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((ψ z.1, z.2) : ℝ × R2)) (Icc 0 τ ×ˢ univ) :=
      (hψ.comp contDiffOn_fst (fun _ ↦ And.left)).prodMk contDiffOn_snd
    exact h1.mul (hQ.comp_contDiffOn h2)
  have hcomm := base_time_rows_aux_comm 0 τ hτ H hHs w n t ht x
  have hinner : (fun s ↦ iteratedPartialDeriv w (fun y ↦ H (s, y)) x) =
      fun s ↦ f s * iteratedPartialDeriv w (fun y ↦ Q (ψ s, y)) x := by
    funext s
    change iteratedPartialDeriv w (fun y ↦ f s * Q (ψ s, y)) x = _
    rw [Analysis.iterPartial_const_mul]
  change |iteratedPartialDeriv w (fun y ↦
      iteratedDerivWithin n (fun s ↦ H (s, y)) (Icc 0 τ) t) x| ≤ _
  rw [hcomm, hinner]
  set g : ℝ → ℝ := fun s ↦ iteratedPartialDeriv w (fun y ↦ Q (ψ s, y)) x
  have hgs : ContDiffOn ℝ ∞ g (Icc 0 τ) := hQs.comp_contDiffOn hψ
  have hL := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (A := ℝ) (n := n)
      (N := ((⊤ : ℕ∞) : ℕ∞ω)) hf hgs hU ht
    (by exact_mod_cast le_top)
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs] at hL
  refine hL.trans ?_
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f (Icc 0 τ) t‖ * ‖iteratedFDerivWithin ℝ (n - i)
        g (Icc 0 τ) t‖ ≤
        (n.choose i : ℝ) * (Fb * ((n.factorial : ℝ) * Cw * D ^ n)) := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
        norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |iteratedDerivWithin i f (Icc 0 τ) t| ≤ Fb * D ^ i := hFb i hin
    have h2 : |iteratedDerivWithin (n - i) g (Icc 0 τ) t| ≤
        ((n - i).factorial : ℝ) * Cw * D ^ (n - i) :=
      base_time_rows_aux_chain _ hQs (n - i) Cw (fun l hl b ↦ hCw l (by omega) b) ψ τ hτ hψ D t ht
        (fun l hl hln ↦ hD l hl (by omega))
    have hDn : D ^ i * D ^ (n - i) = D ^ n := by rw [← pow_add, Nat.add_sub_cancel' hin]
    have h3 : (Fb * D ^ i) * (((n - i).factorial : ℝ) * Cw * D ^ (n - i)) ≤
        Fb * ((n.factorial : ℝ) * Cw * D ^ n) := by
      have hfac : ((n - i).factorial : ℝ) ≤ (n.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.sub_le n i)
      have hCw0 : 0 ≤ Cw := hCw0
      have hDi : 0 ≤ D ^ i := by positivity
      have hDni : 0 ≤ D ^ (n - i) := by positivity
      calc (Fb * D ^ i) * (((n - i).factorial : ℝ) * Cw * D ^ (n - i))
          = Fb * (((n - i).factorial : ℝ) * Cw * (D ^ i * D ^ (n - i))) := by ring
        _ ≤ Fb * ((n.factorial : ℝ) * Cw * (D ^ i * D ^ (n - i))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hCw0)
              (mul_nonneg hDi hDni)) hFb0
        _ = Fb * ((n.factorial : ℝ) * Cw * D ^ n) := by rw [hDn]
    have h0 : (0 : ℝ) ≤ n.choose i := by positivity
    calc (n.choose i : ℝ) * |iteratedDerivWithin i f (Icc 0 τ) t| * |iteratedDerivWithin
          (n - i) g (Icc 0 τ) t|
        = (n.choose i : ℝ) * (|iteratedDerivWithin i f (Icc 0 τ) t| * |iteratedDerivWithin
          (n - i) g (Icc 0 τ) t|) := by ring
      _ ≤ (n.choose i : ℝ) * ((Fb * D ^ i) * (((n - i).factorial : ℝ) * Cw * D ^ (n - i))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h0
      _ ≤ (n.choose i : ℝ) * (Fb * ((n.factorial : ℝ) * Cw * D ^ n)) :=
        mul_le_mul_of_nonneg_left h3 h0
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
    have := Nat.sum_range_choose n
    exact_mod_cast this
  rw [hsum]; ring_nf; exact le_rfl

/-- The time derivatives of the base stream amplitude `-Om0 / N0^2`. -/
private theorem base_time_rows_aux_FuG (T : TowerData κ Pr) (τ t : ℝ) (hτ : 0 < τ)
    (ht : t ∈ Icc 0 τ)
    (hψ : ContDiffOn ℝ ∞ T.ψ (Icc 0 τ)) (hOm : ContDiffOn ℝ ∞ T.Om0 (Icc 0 τ)) (n : ℕ)
    (D : ℝ) (hD1 : 1 ≤ D)
    (hDt : ∀ i, 1 ≤ i → i ≤ n → |iteratedDerivWithin i T.ψ (Icc 0 τ) t| ≤ D ^ i) (B : ℝ)
    (hBt : |T.Om0 t| ≤ B)
    (hκA : 0 ≤ κ * T.base.A0) :
    ∀ i ≤ n, |iteratedDerivWithin i (fun s ↦ -(1 / T.base.N0 ^ 2) * T.Om0 s) (Icc 0 τ) t| ≤
      |(-(1 / T.base.N0 ^ 2))| * (B + κ * T.base.A0 * (n.factorial : ℝ)) * D ^ i := by
  have hU : UniqueDiffOn ℝ (Icc 0 τ) := uniqueDiffOn_Icc hτ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hBt
  intro i hin
  rw [iteratedDerivWithin_const_mul ht hU _ ((hOm t ht).of_le (by exact_mod_cast le_top)),
      abs_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rcases i with _ | i
  · rw [iteratedDerivWithin_zero, pow_zero, mul_one]
    have : 0 ≤ κ * T.base.A0 * (n.factorial : ℝ) := by positivity
    linarith
  · rw [base_time_rows_aux_Om0 T τ hτ hψ i t ht, abs_mul, abs_of_nonneg hκA]
    have hch := base_time_rows_aux_chain Real.sin Real.contDiff_sin i 1
      (fun l _ b ↦ (base_time_rows_aux_trig_bdd l b).1) T.ψ τ hτ hψ D t ht
      (fun l hl hli ↦ hDt l hl (by omega))
    have hfac : ((i).factorial : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hDi : 0 ≤ D ^ i := by positivity
    have hpow : D ^ i ≤ D ^ (i + 1) := pow_le_pow_right₀ hD1 (by omega)
    have h2 : κ * T.base.A0 * |iteratedDerivWithin i (fun s ↦ Real.sin (T.ψ s)) (Icc 0 τ) t| ≤
        κ * T.base.A0 * (n.factorial : ℝ) * D ^ (i + 1) := by
      calc κ * T.base.A0 * |iteratedDerivWithin i (fun s ↦ Real.sin (T.ψ s)) (Icc 0 τ) t|
          ≤ κ * T.base.A0 * ((i.factorial : ℝ) * 1 * D ^ i) := mul_le_mul_of_nonneg_left hch hκA
        _ ≤ κ * T.base.A0 * ((n.factorial : ℝ) * 1 * D ^ (i + 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_right hfac zero_le_one) hpow hDi
              (by positivity)) hκA
        _ = κ * T.base.A0 * (n.factorial : ℝ) * D ^ (i + 1) := by ring
    have hBD : 0 ≤ B * D ^ (i + 1) := by positivity
    calc κ * T.base.A0 * |iteratedDerivWithin i (fun s ↦ Real.sin (T.ψ s)) (Icc 0 τ) t|
        ≤ κ * T.base.A0 * (n.factorial : ℝ) * D ^ (i + 1) := h2
      _ ≤ (B + κ * T.base.A0 * (n.factorial : ℝ)) * D ^ (i + 1) := by linarith

/-- Absorbing the constants of the template into one power of `L`. -/
private theorem base_time_rows_aux_absorb (n k : ℕ) (L Ψ F N₀ CC : ℝ) (hL : 1 ≤ L)
    (hΨ : 1 ≤ Ψ) (hF0 : 0 ≤ F)
    (hF : F ≤ (1 + 40 * (n.factorial : ℝ)) * L) (hN0 : 0 ≤ N₀) (hN0L : N₀ ≤ L) (hCC : 0 ≤ CC) :
    2 ^ n * F * ((n.factorial : ℝ) * (CC * (1 + N₀) ^ (n + k + 2)) * Ψ ^ n) ≤
      (2 ^ (n + k) * (1 + 40 * ((n + k).factorial : ℝ)) * ((n + k).factorial : ℝ) *
        CC * 2 ^ (n + k + 2)) *
        Ψ ^ n * L ^ (n + k + 3) := by
  have h1 : (1 + N₀) ^ (n + k + 2) ≤ (2 * L) ^ (n + k + 2) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 : (2 : ℝ) ^ n ≤ 2 ^ (n + k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (n.factorial : ℝ) ≤ (n + k).factorial := by exact_mod_cast Nat.factorial_le (by omega)
  have h4 : F ≤ (1 + 40 * ((n + k).factorial : ℝ)) * L :=
    hF.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hΨ0 : 0 ≤ Ψ ^ n := by positivity
  have hA : 2 ^ n * F ≤ 2 ^ (n + k) * ((1 + 40 * ((n + k).factorial : ℝ)) * L) :=
    mul_le_mul h2 h4 hF0 (by positivity)
  have hB : (n.factorial : ℝ) * (CC * (1 + N₀) ^ (n + k + 2)) ≤
      ((n + k).factorial : ℝ) * (CC * (2 * L) ^ (n + k + 2)) :=
    mul_le_mul h3 (mul_le_mul_of_nonneg_left h1 hCC) (by positivity) (by positivity)
  calc 2 ^ n * F * ((n.factorial : ℝ) * (CC * (1 + N₀) ^ (n + k + 2)) * Ψ ^ n)
      ≤ (2 ^ (n + k) * ((1 + 40 * ((n + k).factorial : ℝ)) * L)) *
          ((((n + k).factorial : ℝ) * (CC * (2 * L) ^ (n + k + 2))) * Ψ ^ n) :=
        mul_le_mul hA (mul_le_mul_of_nonneg_right hB hΨ0) (by positivity) (by positivity)
    _ = (2 ^ (n + k) * (1 + 40 * ((n + k).factorial : ℝ)) * ((n + k).factorial : ℝ) *
        CC * 2 ^ (n + k + 2)) *
        Ψ ^ n * L ^ (n + k + 3) := by rw [mul_pow]; ring

/-- `P X L^(q + 3) ≤ max P (q + 3) · X L^(max P (q + 3))` for `L ≥ 1`. -/
private theorem base_time_rows_aux_final (P X L : ℝ) (q : ℕ) (hP : 0 ≤ P)
    (hL : 1 ≤ L) (hX : 0 ≤ X) :
    P * X * L ^ (q + 3) ≤ max P ((q : ℝ) + 3) * X * L ^ (max P ((q : ℝ) + 3)) := by
  have h1 : P ≤ max P ((q : ℝ) + 3) := le_max_left _ _
  have h2 : L ^ (q + 3) ≤ L ^ (max P ((q : ℝ) + 3)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL (by push_cast; exact le_max_right _ _)
  have h0 : 0 ≤ L ^ (q + 3) := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hX) h2 h0 (mul_nonneg (hP.trans h1) hX)

/-- The `C^k` norm of the `n`-th time derivative of a base field of template form. -/
theorem base_time_rows_aux_rowG (T : TowerData κ Pr) (ht00 : T.tIn 0 = 0) (τ t : ℝ)
    (ht0 : 0 ≤ t) (htτ : t < τ) (hψ : ContDiffOn ℝ ∞ T.ψ (Icc 0 τ)) (n k : ℕ) (D : ℝ) (hD1 : 1 ≤ D)
    (hDt : ∀ i, 1 ≤ i → i ≤ n → |iteratedDerivWithin i T.ψ (Icc 0 τ) t| ≤ D ^ i)
    (F : ℝ → R2 → ℝ) (f : ℝ → ℝ) (Q : ℝ × R2 → ℝ) (hQ : ContDiff ℝ ∞ Q)
    (Cq : ℕ → List (Fin 2) → ℝ) (Ctot Fb : ℝ) (hCtot0 : 0 ≤ Ctot) (hFb0 : 0 ≤ Fb)
    (hCq : ∀ w : List (Fin 2), w.length ≤ k → ∀ i ≤ n, Cq i w ≤ Ctot)
    (hbd : ∀ (i : ℕ) (w : List (Fin 2)) (b : ℝ) (x : R2),
      |iteratedDeriv i (fun b' ↦ iteratedPartialDeriv w (fun y ↦ Q (b', y)) x) b| ≤ Cq i w)
    (hsm : ∀ (w : List (Fin 2)) (x : R2),
          ContDiff ℝ ∞ (fun b' ↦ iteratedPartialDeriv w (fun y ↦ Q (b', y)) x))
    (hf : ContDiffOn ℝ ∞ f (Icc 0 τ))
          (hFbt : ∀ i ≤ n, |iteratedDerivWithin i f (Icc 0 τ) t| ≤ Fb * D ^ i)
    (hid : ∀ s, 0 ≤ s → ∀ y, F s y = f s * Q (T.ψ s, y)) :
    Analysis.cnorm k (Designed.dtj n (fun τ' y ↦ if T.tIn 0 ≤ τ' then F τ' y else 0) t) ≤
      ENNReal.ofReal (2 ^ n * Fb * ((n.factorial : ℝ) * Ctot * D ^ n)) := by
  have hτ : 0 < τ := by linarith
  have htI : t ∈ Icc 0 τ := ⟨ht0, htτ.le⟩
  have hfun : Designed.dtj n (fun τ' y ↦ if T.tIn 0 ≤ τ' then F τ' y else 0) t =
      fun y ↦ iteratedDerivWithin n (fun s ↦ f s * Q (T.ψ s, y)) (Icc 0 τ) t := by
    funext y
    change iteratedDerivWithin n (fun τ' ↦ if T.tIn 0 ≤ τ' then F τ' y else 0) (Ici 0) t = _
    rw [Analysis.iteratedDerivWithin_Icc_eq_Ici (fun s ↦ f s * Q (T.ψ s, y)) τ t htτ n]
    apply iteratedDerivWithin_congr _ (mem_Ici.2 ht0)
    intro s hs
    have hs0 : 0 ≤ s := hs
    change (if T.tIn 0 ≤ s then F s y else 0) = f s * Q (T.ψ s, y)
    rw [ite_eq_left (by rw [ht00]; exact hs0), hid s hs0 y]
  rw [hfun]
  apply Analysis.cnorm_le_of_forall_le
  intro w hw x
  exact base_time_rows_aux_templateG Q hQ w x n Ctot hCtot0
    (fun i hi b ↦ (hbd i w b x).trans (hCq w hw i hi)) (hsm w x) T.ψ f τ hτ hψ hf D Fb hD1
      hFb0 t htI hDt hFbt

/-- The time rows of the base layer: there are constants `CB q ≥ 1` such that for every tower
satisfying `TowerSpec` and every bound `Ψ` on the stirrer's derivatives, the `C^k` norms of the
`j`-th time derivatives of the base temperature, vorticity and velocity are at most
`CB (j + k) Ψ^j log N 1 ^ CB (j + k)`. -/
theorem base_time_rows (Pr : Profiles) : ∃ CB : ℕ → ℝ, (∀ q, 1 ≤ CB q) ∧
    ∀ {κ : ℝ} (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr), TowerSpec NStar Cg T →
    ∀ (n : ℕ) (Ψ : ℝ), 1 ≤ Ψ →
    (∀ j' ≤ n, ∀ t ∈ Ico 0 T.Tstar, |iteratedDerivWithin j' T.ψ (Ici 0) t| ≤ Ψ) →
    ∀ j' ≤ n, ∀ k : ℕ, ∀ t ∈ Ico 0 T.Tstar,
      Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn 0 ≤ τ then T.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal (CB (j' + k) * Ψ ^ j' * Real.log (T.N 1) ^ CB (j' + k)) ∧
      Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn 0 ≤ τ then T.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal (CB (j' + k) * Ψ ^ j' * Real.log (T.N 1) ^ CB (j' + k)) ∧
      ∀ i : Fin 2,
        Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn 0 ≤ τ then T.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal (CB (j' + k) * Ψ ^ j' * Real.log (T.N 1) ^ CB (j' + k)) := by
  obtain ⟨r, hr⟩ := Pr.hχ.compact.isCompact.isBounded.subset_closedBall (0 : R2)
  have hχρ : tsupport Pr.χ0 ⊆ Metric.closedBall (0 : R2) (max r 0) :=
    hr.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  choose c hc0 hc using fun q ↦ base_time_rows_aux_expl Pr.χ0 Pr.hχ.smooth (max r 0) hχρ q
  have hcc0 : ∀ m, 0 ≤ 4 * (c m + c (m + 1) + c (m + 2)) := fun m ↦ by grind
  have hCC0 : ∀ q, 0 ≤ ∑ m ∈ Finset.range (q + 1), 4 * (c m + c (m + 1) + c (m + 2)) :=
    fun q ↦ Finset.sum_nonneg fun m _ ↦ hcc0 m
  refine ⟨fun q ↦ max (2 ^ q * (1 + 40 * (q.factorial : ℝ)) * (q.factorial : ℝ) *
      (∑ m ∈ Finset.range (q + 1), 4 * (c m + c (m + 1) + c (m + 2))) * 2 ^ (q + 2)) ((q : ℝ) + 3),
    fun q ↦ le_max_of_le_right (by have : (0 : ℝ) ≤ q := Nat.cast_nonneg q; linarith), ?_⟩
  intro κ NStar Cg T hT n Ψ hΨ1 hΨ j' hj' k t ht
  beta_reduce
  obtain ⟨hbdd, -, -, -⟩ := Tstar_le NStar Cg T hT
  have ht00 : T.tIn 0 = 0 := (hT.state 1 le_rfl).1.t_zero
  obtain ⟨hN0L, hA0L, hσL⟩ := hT.basesmall
  have hκA : (1e5 : ℝ) ≤ κ * T.base.A0 := (hT.state 1 le_rfl).1.S7_base
  have hκA0 : 0 ≤ κ * T.base.A0 := le_trans (by norm_num) hκA
  have hN0pos : 0 < T.base.N0 := T.base.N0_pos
  have hA01 : 1 ≤ T.base.A0 := T.base.A0_ge
  have h100 : (100 : ℝ) ≤ Real.sqrt (κ * T.base.A0) :=
    le_trans ((Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)) (Real.sqrt_le_sqrt hκA)
  have hN050 : (50 : ℝ) ≤ T.base.N0 := by have := hT.base.N0_ge; linarith
  have hL1 : 1 ≤ Real.log (T.N 1) := by linarith
  have hΘ : |T.base.Theta0| ≤ Real.log (T.N 1) := by
    change |-(T.base.A0 / T.base.N0)| ≤ _
    rw [abs_neg, abs_div, abs_of_pos (by linarith), abs_of_pos hN0pos, div_le_iff₀ hN0pos]
    nlinarith
  have hinvN : |(-(1 / T.base.N0 ^ 2))| ≤ 1 / 2500 := by
    rw [abs_neg, abs_of_pos (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨k₁, hk₁⟩ : ∃ k₁, t < T.t k₁ := by
    have := ht.2; unfold TowerData.Tstar at this; exact (lt_ciSup_iff hbdd).1 this
  have hk₁1 : 1 ≤ k₁ := by
    by_contra h0
    have hk0 : k₁ = 0 := by omega
    rw [hk0, (hT.state 1 le_rfl).1.t_zero] at hk₁
    exact absurd hk₁ (not_lt.2 ht.1)
  have hSR := (hT.state k₁ hk₁1).1
  set τ₁ : ℝ := T.t k₁
  have hτ0 : 0 < τ₁ := lt_of_le_of_lt ht.1 hk₁
  have htI : t ∈ Icc 0 τ₁ := ⟨ht.1, hk₁.le⟩
  have hψ : ContDiffOn ℝ ∞ T.ψ (Icc 0 τ₁) := hSR.S9_smooth
  have hOm := base_time_rows_aux_Om0_smooth T τ₁ hτ0 hψ
  have hBt : |T.Om0 t| ≤ 3.3 * Real.sqrt (κ * T.base.A0) := hSR.abs_Om0_le t htI
  have hDt : ∀ i, 1 ≤ i → i ≤ j' → |iteratedDerivWithin i T.ψ (Icc 0 τ₁) t| ≤ Ψ ^ i := by
    intro i hi hin
    rw [Analysis.iteratedDerivWithin_Icc_eq_Ici T.ψ τ₁ t hk₁ i]
    exact (hΨ i (by omega) t ht).trans (le_self_pow₀ hΨ1 (by omega))
  obtain ⟨hQθ, -, -⟩ := base_time_rows_aux_shapes2 Pr.χ0 Pr.hχ.smooth (max r 0) hχρ T.base.N0
      Real.sin (Or.inl rfl)
  obtain ⟨hQΨ, -, -⟩ := base_time_rows_aux_shapes2 Pr.χ0 Pr.hχ.smooth (max r 0) hχρ T.base.N0
      Real.cos (Or.inr rfl)
  set Qθ : ℝ × R2 → ℝ := fun q : ℝ × R2 ↦
    Real.sin (T.base.N0 * (-Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1)) *
      Pr.χ0 ((Real.cos q.1 * q.2 0 + Real.sin q.1 * q.2 1) • e 0 +
        (-Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1) • e 1)
  set QΨ : ℝ × R2 → ℝ := fun q : ℝ × R2 ↦
    Real.cos (T.base.N0 * (-Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1)) *
      Pr.χ0 ((Real.cos q.1 * q.2 0 + Real.sin q.1 * q.2 1) • e 0 +
        (-Real.sin q.1 * q.2 0 + Real.cos q.1 * q.2 1) • e 1)
  have hcθ : ∀ (m : ℕ) (b : ℝ) (x : R2), ‖iteratedFDeriv ℝ m Qθ (b, x)‖ ≤
      c m * (1 + T.base.N0) ^ m :=
    fun m b x ↦ hc m T.base.N0 hN0pos.le Real.sin (Or.inl rfl) b x
  have hcΨ : ∀ (m : ℕ) (b : ℝ) (x : R2), ‖iteratedFDeriv ℝ m QΨ (b, x)‖ ≤
      c m * (1 + T.base.N0) ^ m :=
    fun m b x ↦ hc m T.base.N0 hN0pos.le Real.cos (Or.inr rfl) b x
  obtain ⟨R₀, hR₀s, hR₀id, hR₀b⟩ := base_time_rows_aux_xiterB [0] QΨ hQΨ
  obtain ⟨R₁, hR₁s, hR₁id, hR₁b⟩ := base_time_rows_aux_xiterB [1] QΨ hQΨ
  have he : ∀ (j i : Fin 2), |(e j : R2) i| ≤ 1 ∧ |(-(e j : R2) i)| ≤ 1 := by
    intro j i; fin_cases j <;> fin_cases i <;> simp [e]
  have hQu := fun i : Fin 2 ↦
      base_time_rows_aux_combB R₁ R₀ hR₁s hR₀s (-(e 0 : R2) i) ((e 1 : R2) i) (he 0 i).2 (he 1 i).1
  set Qu : Fin 2 → ℝ × R2 → ℝ := fun i q ↦ (-(e 0 : R2) i) • R₁ q + ((e 1 : R2) i) • R₀ q
  obtain ⟨hSas, hSab⟩ := base_time_rows_aux_dirB (Qu 1) (hQu 1).1 ((0 : ℝ), e 0)
  obtain ⟨hSbs, hSbb⟩ := base_time_rows_aux_dirB (Qu 0) (hQu 0).1 ((0 : ℝ), e 1)
  obtain ⟨hQωs, hQωb⟩ := base_time_rows_aux_combB (fun q ↦ fderiv ℝ (Qu 1) q ((0 : ℝ), e 0))
    (fun q ↦ fderiv ℝ (Qu 0) q ((0 : ℝ), e 1)) hSas hSbs 1 (-1) (by norm_num) (by norm_num)
  set Qω : ℝ × R2 → ℝ := fun q ↦ (1 : ℝ) • fderiv ℝ (Qu 1) q ((0 : ℝ), e 0) +
      (-1 : ℝ) • fderiv ℝ (Qu 0) q ((0 : ℝ), e 1)
  have hθid : ∀ s, 0 ≤ s → ∀ y, T.θL 0 s y = T.base.Theta0 * Qθ (T.ψ s, y) := by
    intro s hs y
    rw [hT.base.theta0 s hs y, base_time_rows_aux_inner, base_time_rows_aux_rot]
    change _ = T.base.Theta0 * (Real.sin _ * Pr.χ0 _)
    ring
  have hΨid : ∀ s, 0 ≤ s → T.basePsi s = fun y ↦
      (-(1 / T.base.N0 ^ 2) * T.Om0 s) * QΨ (T.ψ s, y) := by
    intro s _; funext y
    change -(T.Om0 s / T.base.N0 ^ 2) * Real.cos (inner ℝ (T.xi 0 s) y) *
        Pr.χ0 (rot (-(T.ψ s)) y) = _
    rw [base_time_rows_aux_inner, base_time_rows_aux_rot]
    change _ = (-(1 / T.base.N0 ^ 2) * T.Om0 s) * (Real.cos _ * Pr.χ0 _)
    ring
  have hpdc : ∀ (c' : ℝ) (G : R2 → ℝ), Differentiable ℝ G → ∀ (jj : Fin 2) (y : R2),
      pd jj (fun y' ↦ c' * G y') y = c' * pd jj G y := by
    intro c' G hG jj y
    unfold pd
    rw [fderiv_const_mul (hG y)]
    rfl
  have hpdQ : ∀ (b : ℝ) (y : R2) (jj : Fin 2), pd jj (fun y' ↦ QΨ (b, y')) y =
      iteratedPartialDeriv [jj] (fun y' ↦ QΨ (b, y')) y :=
    fun b y jj ↦ rfl
  have huid : ∀ s, 0 ≤ s → ∀ y (i : Fin 2), T.uL 0 s y i =
      (-(1 / T.base.N0 ^ 2) * T.Om0 s) * Qu i (T.ψ s, y) := by
    intro s hs y i
    rw [hT.base.u0 s hs y, hΨid s hs]
    have hG : Differentiable ℝ (fun y' ↦ QΨ (T.ψ s, y')) :=
      (hQΨ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    simp only [perpGrad, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hpdc _ _ hG, hpdc _ _ hG, hpdQ, hpdQ, hR₀id, hR₁id]
    change _ = (-(1 / T.base.N0 ^ 2) * T.Om0 s) *
        ((-(e 0 : R2) i) * R₁ (T.ψ s, y) + ((e 1 : R2) i) * R₀ (T.ψ s, y))
    ring
  have hωid : ∀ s, 0 ≤ s → ∀ y, T.omL 0 s y = (-(1 / T.base.N0 ^ 2) * T.Om0 s) * Qω (T.ψ s, y) := by
    intro s hs y
    rw [hT.base.om0 s hs y]
    have hu : ∀ i : Fin 2, (fun y' ↦ T.uL 0 s y' i) = fun y' ↦
        (-(1 / T.base.N0 ^ 2) * T.Om0 s) * Qu i (T.ψ s, y') :=
      fun i ↦ funext fun y' ↦ huid s hs y' i
    have hG : ∀ i : Fin 2, Differentiable ℝ (fun y' ↦ Qu i (T.ψ s, y')) :=
      fun i ↦ ((hQu i).1.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    unfold curl2
    rw [hu 1, hu 0, hpdc _ _ (hG 1), hpdc _ _ (hG 0),
      base_time_rows_aux_pd (Qu 1) (hQu 1).1, base_time_rows_aux_pd (Qu 0) (hQu 0).1]
    change _ = (-(1 / T.base.N0 ^ 2) * T.Om0 s) * (1 * fderiv ℝ (Qu 1) (T.ψ s, y) ((0 : ℝ), e 0) +
      (-1) * fderiv ℝ (Qu 0) (T.ψ s, y) ((0 : ℝ), e 1))
    ring
  have hN1 : 1 ≤ 1 + T.base.N0 := by linarith
  have hccge : ∀ m, c m ≤ 4 * (c m + c (m + 1) + c (m + 2)) ∧
      2 * c (m + 1) ≤ 4 * (c m + c (m + 1) + c (m + 2)) ∧
      4 * c (m + 2) ≤ 4 * (c m + c (m + 1) + c (m + 2)) := fun m ↦ by
    have := hc0 m; have := hc0 (m + 1); have := hc0 (m + 2)
    exact ⟨by linarith, by linarith, by linarith⟩
  have hNpow : ∀ m l, m ≤ l → (1 + T.base.N0) ^ m ≤ (1 + T.base.N0) ^ l :=
    fun m l h ↦ pow_le_pow_right₀ hN1 h
  have hbθ : ∀ (i : ℕ) (w : List (Fin 2)) (b : ℝ) (x : R2),
      |iteratedDeriv i (fun b' ↦ iteratedPartialDeriv w (fun y ↦ Qθ (b', y)) x) b| ≤
        4 * (c (i + w.length) + c (i + w.length + 1) + c (i + w.length + 2)) * (1 + T.base.N0) ^
          (i + w.length + 2) := by
    intro i w b x
    refine ((base_time_rows_aux_mixB Qθ hQθ i w).1 b x).trans ((hcθ _ b x).trans ?_)
    exact mul_le_mul (hccge _).1 (hNpow _ _ (by omega)) (by positivity) (hcc0 _)
  have hbu : ∀ (ii : Fin 2) (i : ℕ) (w : List (Fin 2)) (b : ℝ) (x : R2),
      |iteratedDeriv i (fun b' ↦ iteratedPartialDeriv w (fun y ↦ Qu ii (b', y)) x) b| ≤
        4 * (c (i + w.length) + c (i + w.length + 1) + c (i + w.length + 2)) * (1 + T.base.N0) ^
          (i + w.length + 2) := by
    intro ii i w b x
    refine ((base_time_rows_aux_mixB (Qu ii) (hQu ii).1 i w).1 b x).trans ?_
    refine ((hQu ii).2 _ (b, x)).trans ?_
    have h1 := (hR₁b (i + w.length) (b, x)).trans (hcΨ _ b x)
    have h0 := (hR₀b (i + w.length) (b, x)).trans (hcΨ _ b x)
    simp only [List.length_singleton] at h1 h0
    calc ‖iteratedFDeriv ℝ (i + w.length) R₁ (b, x)‖ + ‖iteratedFDeriv ℝ (i + w.length) R₀ (b, x)‖
        ≤ 2 * (c (i + w.length + 1) * (1 + T.base.N0) ^ (i + w.length + 1)) := by linarith
      _ = (2 * c (i + w.length + 1)) * (1 + T.base.N0) ^ (i + w.length + 1) := by ring
      _ ≤ _ := mul_le_mul (hccge _).2.1 (hNpow _ _ (by omega)) (by positivity) (hcc0 _)
  have hQub : ∀ (ii : Fin 2) (m : ℕ) (q : ℝ × R2), ‖iteratedFDeriv ℝ m (Qu ii) q‖ ≤
      2 * (c (m + 1) * (1 + T.base.N0) ^ (m + 1)) := by
    intro ii m q
    obtain ⟨b, x⟩ := q
    refine ((hQu ii).2 m (b, x)).trans ?_
    have h1 := (hR₁b m (b, x)).trans (hcΨ _ b x)
    have h0 := (hR₀b m (b, x)).trans (hcΨ _ b x)
    simp only [List.length_singleton] at h1 h0
    linarith
  have hbω : ∀ (i : ℕ) (w : List (Fin 2)) (b : ℝ) (x : R2),
      |iteratedDeriv i (fun b' ↦ iteratedPartialDeriv w (fun y ↦ Qω (b', y)) x) b| ≤
        4 * (c (i + w.length) + c (i + w.length + 1) + c (i + w.length + 2)) * (1 + T.base.N0) ^
          (i + w.length + 2) := by
    intro i w b x
    refine ((base_time_rows_aux_mixB Qω hQωs i w).1 b x).trans ?_
    refine (hQωb _ (b, x)).trans ?_
    have hv0 : ‖((0 : ℝ), (e 0 : R2))‖ ≤ 1 := by
      rw [Prod.norm_mk, norm_zero, e, PiLp.norm_single, norm_one, max_eq_right zero_le_one]
    have hv1 : ‖((0 : ℝ), (e 1 : R2))‖ ≤ 1 := by
      rw [Prod.norm_mk, norm_zero, e, PiLp.norm_single, norm_one, max_eq_right zero_le_one]
    have ha := (hSab (i + w.length) (b, x)).trans
      (mul_le_mul hv0 (hQub 1 _ (b, x)) (norm_nonneg _) zero_le_one)
    have hb := (hSbb (i + w.length) (b, x)).trans
      (mul_le_mul hv1 (hQub 0 _ (b, x)) (norm_nonneg _) zero_le_one)
    calc ‖iteratedFDeriv ℝ (i + w.length) (fun q ↦ fderiv ℝ (Qu 1) q ((0 : ℝ), e 0)) (b, x)‖ +
          ‖iteratedFDeriv ℝ (i + w.length) (fun q ↦ fderiv ℝ (Qu 0) q ((0 : ℝ), e 1)) (b, x)‖
        ≤ (4 * c (i + w.length + 1 + 1)) * (1 + T.base.N0) ^ (i + w.length + 1 + 1) := by linarith
      _ ≤ _ :=
        mul_le_mul
            (by rw [show i + w.length + 1 + 1 = i + w.length + 2 by omega]; exact (hccge _).2.2)
          (hNpow _ _ (by omega)) (by positivity) (hcc0 _)
  have hCq : ∀ w : List (Fin 2), w.length ≤ k → ∀ i ≤ j',
      4 * (c (i + w.length) + c (i + w.length + 1) + c (i + w.length + 2)) * (1 + T.base.N0) ^
        (i + w.length + 2) ≤
        (∑ m ∈ Finset.range (j' + k + 1), 4 * (c m + c (m + 1) + c (m + 2))) * (1 + T.base.N0) ^
          (j' + k + 2) := by
    intro w hw i hi
    exact mul_le_mul (Finset.single_le_sum (f := fun m ↦ 4 * (c m + c (m + 1) + c (m + 2)))
        (fun m _ ↦ hcc0 m)
      (Finset.mem_range.2 (by omega))) (hNpow _ _ (by omega)) (by positivity) (hCC0 _)
  have hCtot0 : 0 ≤ (∑ m ∈ Finset.range (j' + k + 1), 4 * (c m + c (m + 1) + c (m + 2))) *
      (1 + T.base.N0) ^ (j' + k + 2) := by
    have := hCC0 (j' + k); positivity
  set Fθ : ℝ := |T.base.Theta0| with hFθ
  set Fu : ℝ := |(-(1 / T.base.N0 ^ 2))| *
      (3.3 * Real.sqrt (κ * T.base.A0) + κ * T.base.A0 * (j'.factorial : ℝ))
  have hFθ0 : 0 ≤ Fθ := abs_nonneg _
  have hFu0 : 0 ≤ Fu := by positivity
  have hFθL : Fθ ≤ (1 + 40 * (j'.factorial : ℝ)) * Real.log (T.N 1) := by
    have : (0 : ℝ) ≤ 40 * (j'.factorial : ℝ) * Real.log (T.N 1) := by positivity
    calc Fθ ≤ Real.log (T.N 1) := hΘ
      _ ≤ _ := by linarith
  have hFuL : Fu ≤ (1 + 40 * (j'.factorial : ℝ)) * Real.log (T.N 1) := by
    have hsum : 3.3 * Real.sqrt (κ * T.base.A0) + κ * T.base.A0 * (j'.factorial : ℝ) ≤
        2500 * ((1 + 40 * (j'.factorial : ℝ)) * Real.log (T.N 1)) := by
      have h5 : (1e5 : ℝ) = 100000 := by norm_num
      have hκAeq : κ * T.base.A0 = 100000 := by rw [← h5]; exact hT.base.normalisation
      have e1 : κ * T.base.A0 * (j'.factorial : ℝ) = 100000 * (j'.factorial : ℝ) := by rw [hκAeq]
      have e3 : (100000 : ℝ) * (j'.factorial : ℝ) ≤
          100000 * (j'.factorial : ℝ) * Real.log (T.N 1) := by
        have h0 : 0 ≤ (100000 : ℝ) * (j'.factorial : ℝ) := by positivity
        nlinarith
      linarith
    calc Fu ≤ (1 / 2500) * (3.3 * Real.sqrt (κ * T.base.A0) + κ * T.base.A0 * (j'.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hinvN (by positivity)
      _ ≤ (1 / 2500) * (2500 * ((1 + 40 * (j'.factorial : ℝ)) * Real.log (T.N 1))) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = _ := by ring
  have hfθ : ContDiffOn ℝ ∞ (fun _ : ℝ ↦ T.base.Theta0) (Icc 0 τ₁) := contDiffOn_const
  have hFθb : ∀ i ≤ j', |iteratedDerivWithin i (fun _ : ℝ ↦ T.base.Theta0) (Icc 0 τ₁) t| ≤
      Fθ * Ψ ^ i := by
    intro i _
    have hΨi : 1 ≤ Ψ ^ i := one_le_pow₀ hΨ1
    rcases i with _ | i
    · simp [iteratedDerivWithin_zero, hFθ]
    · rw [iteratedDerivWithin_succ']
      have h0 : derivWithin (fun _ : ℝ ↦ T.base.Theta0) (Icc 0 τ₁) = fun _ ↦ (0 : ℝ) :=
        derivWithin_const (Icc 0 τ₁) T.base.Theta0
      rw [h0]
      unfold iteratedDerivWithin
      rw [iteratedFDerivWithin_fun_zero]
      simp only [Pi.zero_apply, zero_apply, abs_zero]
      positivity
  have hfu : ContDiffOn ℝ ∞ (fun s ↦ -(1 / T.base.N0 ^ 2) * T.Om0 s) (Icc 0 τ₁) :=
    contDiffOn_const.mul hOm
  have hFub := base_time_rows_aux_FuG T τ₁ t hτ0 htI hψ hOm j' Ψ hΨ1 hDt _ hBt hκA0
  have hrow := base_time_rows_aux_rowG T ht00 τ₁ t ht.1 hk₁ hψ j' k Ψ hΨ1 hDt
  have habs : ∀ F : ℝ, 0 ≤ F → F ≤ (1 + 40 * (j'.factorial : ℝ)) * Real.log (T.N 1) →
      2 ^ j' * F * ((j'.factorial : ℝ) *
        ((∑ m ∈ Finset.range (j' + k + 1), 4 * (c m + c (m + 1) + c (m + 2))) *
          (1 + T.base.N0) ^ (j' + k + 2)) * Ψ ^ j') ≤
      max (2 ^ (j' + k) * (1 + 40 * ((j' + k).factorial : ℝ)) * ((j' + k).factorial : ℝ) *
          (∑ m ∈ Finset.range (j' + k + 1), 4 * (c m + c (m + 1) + c (m + 2))) * 2 ^
            (j' + k + 2)) (((j' + k : ℕ) : ℝ) + 3) *
        Ψ ^ j' * Real.log (T.N 1) ^
      max (2 ^ (j' + k) * (1 + 40 * ((j' + k).factorial : ℝ)) * ((j' + k).factorial : ℝ) *
          (∑ m ∈ Finset.range (j' + k + 1), 4 * (c m + c (m + 1) + c (m + 2))) * 2 ^
            (j' + k + 2)) (((j' + k : ℕ) : ℝ) + 3) := by
    intro F hF0 hFle
    refine (base_time_rows_aux_absorb j' k (Real.log (T.N 1)) Ψ F T.base.N0 _ hL1 hΨ1 hF0
        hFle hN0pos.le hN0L
      (hCC0 _)).trans ?_
    exact base_time_rows_aux_final _ (Ψ ^ j') (Real.log (T.N 1)) (j' + k)
        (by have := hCC0 (j' + k); positivity) hL1
      (by positivity)
  refine ⟨?_, ?_, fun ii ↦ ?_⟩
  · refine (hrow (fun s y ↦ T.θL 0 s y) (fun _ ↦ T.base.Theta0) Qθ hQθ
      (fun i w ↦ 4 * (c (i + w.length) + c (i + w.length + 1) + c (i + w.length + 2)) *
        (1 + T.base.N0) ^ (i + w.length + 2))
      _ Fθ hCtot0 hFθ0 hCq hbθ (fun w x ↦ (base_time_rows_aux_mixB Qθ hQθ 0 w).2 x) hfθ
          hFθb hθid).trans ?_
    exact ENNReal.ofReal_le_ofReal (habs Fθ hFθ0 hFθL)
  · refine (hrow (fun s y ↦ T.omL 0 s y) (fun s ↦ -(1 / T.base.N0 ^ 2) * T.Om0 s) Qω hQωs
      (fun i w ↦ 4 * (c (i + w.length) + c (i + w.length + 1) + c (i + w.length + 2)) *
        (1 + T.base.N0) ^ (i + w.length + 2))
      _ Fu hCtot0 hFu0 hCq hbω (fun w x ↦ (base_time_rows_aux_mixB Qω hQωs 0 w).2 x) hfu
          hFub hωid).trans ?_
    exact ENNReal.ofReal_le_ofReal (habs Fu hFu0 hFuL)
  · refine (hrow (fun s y ↦ T.uL 0 s y ii) (fun s ↦ -(1 / T.base.N0 ^ 2) * T.Om0 s)
        (Qu ii) (hQu ii).1
      (fun i w ↦ 4 * (c (i + w.length) + c (i + w.length + 1) + c (i + w.length + 2)) *
        (1 + T.base.N0) ^ (i + w.length + 2))
      _ Fu hCtot0 hFu0 hCq (hbu ii) (fun w x ↦
          (base_time_rows_aux_mixB (Qu ii) (hQu ii).1 0 w).2 x) hfu hFub
      (fun s hs y ↦ huid s hs y ii)).trans ?_
    exact ENNReal.ofReal_le_ofReal (habs Fu hFu0 hFuL)

/-- The base time row constants of `base_time_rows`. -/
@[expose] def CBAt (Pr : Profiles) : ℕ → ℝ := Classical.choose (base_time_rows Pr)

/-- The `C^k` norm of the stirrer profile `∇^⊥ H`. -/
@[expose] def CHAt (Pr : Profiles) (k : ℕ) : ℝ :=
  ∑ c : Fin 2, (Analysis.cnorm k (fun x ↦ perpGrad Pr.H x c)).toReal

/-- A radius containing the support of the correction bump. -/
@[expose] def RchiAt (Pr : Profiles) : ℝ := max 1 (sSup ((fun x : R2 ↦ ‖x‖) '' tsupport Pr.χc) + 1)

/-- The kinematic time rate constants of `nthrRates_kin`. -/
@[expose] def CxAt (Cg : ℝ → ℝ) (β : ℝ) : ℕ → ℝ := Classical.choose (Layer.nthrRates_kin β (Cg β))

/-- The second family of kinematic time rate constants of `nthrRates_kin`. -/
@[expose] def CbKinAt (Cg : ℝ → ℝ) (β : ℝ) : ℕ → ℝ :=
  Classical.choose (Classical.choose_spec (Layer.nthrRates_kin β (Cg β)))

/-- The regularity budget of order `n` at `β`: the layer budget `Ereg` plus the base, stirrer, bump
and kinematic constants along the halving chain of `β`. -/
@[expose] def EregS7 (Pr : Profiles) (Cg : ℝ → ℝ) (n : ℕ) (β : ℝ) : ℝ :=
  Layer.Ereg Pr Cg n β + ∑ i ∈ Finset.range (n + Layer.kmaxβ β + 2), 2 * CBAt Pr i +
    ∑ i ∈ Finset.range (n + Layer.kmaxβ β + 3), CHAt Pr i + RchiAt Pr +
    ∑ β' ∈ Layer.halvingChain β, ∑ i ∈ Finset.range (n + 3), 2 * (CxAt Cg β' i + CbKinAt Cg β' i)

end SolutionConstruction

end BoussinesqBlowup
