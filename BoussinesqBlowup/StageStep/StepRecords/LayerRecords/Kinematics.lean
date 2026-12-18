/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import BoussinesqBlowup.Layer.Regularity.KinematicsLip
import BoussinesqBlowup.Layer.TimeRates.Core.RecipeRows.Basic

public import BoussinesqBlowup.Evolution.StageLaws.LocalStepCore
public import BoussinesqBlowup.TowerData.Threshold
import BoussinesqBlowup.Layer.Propagator
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Real.Pi.Bounds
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Kinematic records of a layer and bounds on the child

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `child_kin_bounds_aux_unit`: The propagator of a bounded linear equation is invertible with
  inverse the reversed propagator.
* `childC_deriv_bound`: The child tilt `ψ0 ⟨ξ, η⟩ / ⟨ξ^⊥, η⟩` is differentiable with slope at most
  `ψ0 (Kξ + Kη) (‖ξ‖ ‖η‖ / λ)(1 + ‖ξ‖ ‖η‖ / λ)` when the cross component stays above `λ > 0` and
  each vector changes at relative rate at most `Kξ`, `Kη`.
* `child_Xt_bound_aux_op`: Truncated transport by a field whose jets up to order `M` are at most
  `KU` is a bounded operator on phase jets, with norm at most `2 (M + 1)^2 (M!)^2 KU`.
* `stepFacts_suppliers_aux_slope_core`: A bound on the initial slope `σv` of the over-tilt at the
  crossing from bounds on the child tilt and its derivative.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Tower

open Layer PDE

/-- The propagator of a bounded linear equation composed with its reverse is the identity. -/
private theorem child_kin_bounds_aux_inv (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 K : ℝ)
    (hAK : ∀ τ ∈ Icc t0 t1, ‖A τ‖ ≤ K)
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (hΦ : IsLinPropagator A (Icc t0 t1) Φ) :
    ∀ s ∈ Icc t0 t1, ∀ t ∈ Icc t0 t1, (Φ s t).comp (Φ t s) = ContinuousLinearMap.id ℝ R2 := by
  intro s hs t ht
  apply ContinuousLinearMap.ext
  intro y
  set D : ℝ → R2 := fun τ ↦ Φ τ s y - Φ τ t (Φ t s y) with hDdef
  have hDY : ∀ τ ∈ Icc t0 t1, HasDerivWithinAt D (A τ (D τ)) (Icc t0 t1) τ := by
    intro τ hτ
    have h1 := (ContinuousLinearMap.apply ℝ R2 y).hasFDerivAt.comp_hasDerivWithinAt τ
        (hΦ.eqn s hs τ hτ)
    have h2 := (ContinuousLinearMap.apply ℝ R2 (Φ t s y)).hasFDerivAt.comp_hasDerivWithinAt τ
        (hΦ.eqn t ht τ hτ)
    have h3 := h1.sub h2
    refine h3.congr_deriv ?_
    simp [hDdef, map_sub]
  have hDt : D t = 0 := by simp [hDdef, hΦ.init t ht]
  have hb := Evolution.linODE_norm_le_exp_mul_norm A t0 t1 K hAK D hDY t ht s hs
  rw [hDt, norm_zero, mul_zero] at hb
  have hDs : D s = 0 := norm_le_zero_iff.1 hb
  have : Φ s s y - Φ s t (Φ t s y) = 0 := hDs
  rw [hΦ.init s hs, sub_eq_zero] at this
  simpa using this.symm

/-- The propagator of a bounded linear equation is invertible with inverse the reversed propagator.
-/
theorem child_kin_bounds_aux_unit (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 K : ℝ)
    (hAK : ∀ τ ∈ Icc t0 t1, ‖A τ‖ ≤ K)
    (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (hΦ : IsLinPropagator A (Icc t0 t1) Φ) :
    ∀ t ∈ Icc t0 t1, ∀ s ∈ Icc t0 t1, IsUnit (Φ t s) ∧ Ring.inverse (Φ t s) = Φ s t := by
  intro t ht s hs
  have h1 : (Φ t s).comp (Φ s t) = ContinuousLinearMap.id ℝ R2 :=
    child_kin_bounds_aux_inv A t0 t1 K hAK Φ hΦ t ht s hs
  have h2 : (Φ s t).comp (Φ t s) = ContinuousLinearMap.id ℝ R2 :=
    child_kin_bounds_aux_inv A t0 t1 K hAK Φ hΦ s hs t ht
  have hu : IsUnit (Φ t s) :=
    isUnit_iff_exists.2 ⟨Φ s t, by rw [ContinuousLinearMap.mul_def, h1]; rfl,
      by rw [ContinuousLinearMap.mul_def, h2]; rfl⟩
  have hab : Φ t s * Φ s t = 1 := by rw [ContinuousLinearMap.mul_def, h1]; rfl
  refine ⟨hu, ?_⟩
  calc Ring.inverse (Φ t s) = Ring.inverse (Φ t s) * (Φ t s * Φ s t) := by rw [hab, mul_one]
    _ = Φ s t := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

/-- The perpendicular of a differentiable path has the perpendicular derivative. -/
private theorem childC_deriv_bound_aux_perp {s : Set ℝ} {t : ℝ} {ξ : ℝ → R2} {ξ' : R2}
    (hξ : HasDerivWithinAt ξ ξ' s t) :
    HasDerivWithinAt (fun u ↦ perp (ξ u)) (perp ξ') s t := by
  have h0 : HasDerivWithinAt (fun u ↦ ξ u 0) (ξ' 0) s t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.comp_hasDerivWithinAt t hξ
  have h1 : HasDerivWithinAt (fun u ↦ ξ u 1) (ξ' 1) s t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.comp_hasDerivWithinAt t hξ
  change HasDerivWithinAt (fun u ↦ (-(ξ u 1)) • e 0 + (ξ u 0) • e 1)
      ((-(ξ' 1)) • e 0 + (ξ' 0) • e 1) s t
  exact (h1.neg.smul_const (e 0)).add (h0.smul_const (e 1))

/-- The child tilt `ψ0 ⟨ξ, η⟩ / ⟨ξ^⊥, η⟩` is differentiable with slope at most
`ψ0 (Kξ + Kη) (‖ξ‖ ‖η‖ / λ)(1 + ‖ξ‖ ‖η‖ / λ)` when the cross component stays above `λ > 0` and each
vector changes at relative rate at most `Kξ`, `Kη`. -/
theorem childC_deriv_bound {s : Set ℝ} {t : ℝ} {ξ η : ℝ → R2} {ξ' η' : R2} (ψ₀ lam Kξ Kη : ℝ)
    (hξ : HasDerivWithinAt ξ ξ' s t) (hη : HasDerivWithinAt η η' s t)
    (hlev : lam ≤ inner ℝ (perp (ξ t)) (η t)) (hlam : 0 < lam)
    (hξ' : ‖ξ'‖ ≤ Kξ * ‖ξ t‖) (hη' : ‖η'‖ ≤ Kη * ‖η t‖) (hψ : 0 ≤ ψ₀) :
    ∃ C' : ℝ, HasDerivWithinAt (fun u ↦
      ψ₀ * inner ℝ (ξ u) (η u) / inner ℝ (perp (ξ u)) (η u)) C' s t ∧
      |C'| ≤ ψ₀ * (Kξ + Kη) * (‖ξ t‖ * ‖η t‖ / lam) * (1 + ‖ξ t‖ * ‖η t‖ / lam) := by
  set N : ℝ → ℝ := fun u ↦ inner ℝ (ξ u) (η u) with hN
  set Dn : ℝ → ℝ := fun u ↦ inner ℝ (perp (ξ u)) (η u)
  set N' : ℝ := inner ℝ ξ' (η t) + inner ℝ (ξ t) η' with hN'
  set Dn' : ℝ := inner ℝ (perp ξ') (η t) + inner ℝ (perp (ξ t)) η' with hDn'
  have hNd : HasDerivWithinAt N N' s t :=
    (hξ.inner ℝ hη).congr_deriv (by rw [hN', add_comm])
  have hDd : HasDerivWithinAt Dn Dn' s t :=
    ((childC_deriv_bound_aux_perp hξ).inner ℝ hη).congr_deriv (by rw [hDn', add_comm])
  have hDpos : 0 < Dn t := hlam.trans_le hlev
  have hDne : Dn t ≠ 0 := ne_of_gt hDpos
  have hquot : HasDerivWithinAt (fun u ↦ ψ₀ * N u / Dn u)
      (ψ₀ * ((N' * Dn t - N t * Dn') / Dn t ^ 2)) s t := by
    have h := (hNd.div hDd hDne).const_mul ψ₀
    refine h.congr (fun u _ ↦ ?_) ?_ <;> simp [mul_div_assoc]
  refine ⟨ψ₀ * ((N' * Dn t - N t * Dn') / Dn t ^ 2), hquot, ?_⟩
  set P : ℝ := ‖ξ t‖ * ‖η t‖ with hP
  set S : ℝ := (Kξ + Kη) * P with hS
  have hP0 : 0 ≤ P := by positivity
  have hJ : ∀ v : R2, ‖perp v‖ = ‖v‖ := fun v ↦ (Evolution.aFun_lipschitz_aux_perp v 0).1
  have hNabs : |N t| ≤ P := by
    simp only [hN]; exact (abs_real_inner_le_norm _ _)
  have hN'abs : |N'| ≤ S := by
    calc |N'| ≤ |inner ℝ ξ' (η t)| + |inner ℝ (ξ t) η'| := abs_add_le _ _
      _ ≤ ‖ξ'‖ * ‖η t‖ + ‖ξ t‖ * ‖η'‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ Kξ * ‖ξ t‖ * ‖η t‖ + ‖ξ t‖ * (Kη * ‖η t‖) := by gcongr
      _ = S := by simp only [hS, hP]; ring
  have hDn'abs : |Dn'| ≤ S := by
    calc |Dn'| ≤ |inner ℝ (perp ξ') (η t)| + |inner ℝ (perp (ξ t)) η'| := abs_add_le _ _
      _ ≤ ‖perp ξ'‖ * ‖η t‖ + ‖perp (ξ t)‖ * ‖η'‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ = ‖ξ'‖ * ‖η t‖ + ‖ξ t‖ * ‖η'‖ := by rw [hJ, hJ]
      _ ≤ Kξ * ‖ξ t‖ * ‖η t‖ + ‖ξ t‖ * (Kη * ‖η t‖) := by gcongr
      _ = S := by simp only [hS, hP]; ring
  have hS0 : 0 ≤ S := (abs_nonneg _).trans hN'abs
  have hnum : |N' * Dn t - N t * Dn'| ≤ S * Dn t + P * S := by
    calc |N' * Dn t - N t * Dn'| ≤ |N' * Dn t| + |N t * Dn'| := abs_sub _ _
      _ = |N'| * Dn t + |N t| * |Dn'| := by rw [abs_mul, abs_mul, abs_of_pos hDpos]
      _ ≤ S * Dn t + P * S := by gcongr
  have hD2 : 0 < Dn t ^ 2 := by positivity
  rw [abs_mul, abs_of_nonneg hψ, abs_div, abs_of_pos hD2]
  have hfrac : |N' * Dn t - N t * Dn'| / Dn t ^ 2 ≤ S / lam + P * S / lam ^ 2 := by
    rw [div_le_iff₀ hD2]
    have h1 : S * Dn t ≤ S / lam * Dn t ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
      calc S * Dn t * lam ≤ S * Dn t * Dn t := by gcongr
        _ = S * Dn t ^ 2 := by ring
    have h2 : P * S ≤ P * S / lam ^ 2 * Dn t ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : lam ^ 2 ≤ Dn t ^ 2 := pow_le_pow_left₀ hlam.le hlev 2
      exact mul_le_mul_of_nonneg_left this (by positivity)
    calc |N' * Dn t - N t * Dn'| ≤ S * Dn t + P * S := hnum
      _ ≤ S / lam * Dn t ^ 2 + P * S / lam ^ 2 * Dn t ^ 2 := add_le_add h1 h2
      _ = (S / lam + P * S / lam ^ 2) * Dn t ^ 2 := by ring
  calc ψ₀ * (|N' * Dn t - N t * Dn'| / Dn t ^ 2) ≤ ψ₀ * (S / lam + P * S / lam ^ 2) :=
        mul_le_mul_of_nonneg_left hfrac hψ
    _ = ψ₀ * (Kξ + Kη) * (P / lam) * (1 + P / lam) := by ring

/-- Truncated transport by a field whose jets up to order `M` are at most `KU` is a bounded operator
on phase jets, with norm at most `2 (M + 1)^2 (M!)^2 KU`. -/
theorem child_Xt_bound_aux_op (M : ℕ) (u : ℝ → R2 → R2) (t : ℝ) (KU : ℝ) (hKU0 : 0 ≤ KU)
    (hv : ∀ (q : Fin 2) (a b : ℕ), a + b ≤ M → |Analysis.mixedPartial a b (fun x ↦ u t x q) 0| ≤ KU)
    (G : Analysis.Poly M) :
    ‖Analysis.truncField M M u t G‖ ≤ 2 * ((M : ℝ) + 1) ^ 2 * (M.factorial : ℝ) ^ 2 * KU * ‖G‖ := by
  have hG0 : 0 ≤ ‖G‖ := norm_nonneg _
  have hcoeff : ∀ c d : ℕ, |G.coeff c d| ≤ ‖G‖ := by
    intro c d
    unfold Analysis.Poly.coeff
    split_ifs with h
    · exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm G _ :)
    · rw [abs_zero]; exact hG0
  have htj : ∀ (q : Fin 2) (a b : ℕ), |Analysis.truncJet M (u t) q a b| ≤ KU := by
    intro q a b
    unfold Analysis.truncJet Analysis.vjet
    split_ifs with h
    · exact hv q a b h
    · rw [abs_zero]; exact hKU0
  set CM : ℝ := (M.factorial : ℝ) ^ 2 * KU * ‖G‖ with hCM
  have hterm : ∀ (q : Fin 2) (i j a b : ℕ) (c d : ℕ), i ≤ M → j ≤ M →
      |Analysis.truncJet M (u t) q a b *
          ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
        G.coeff c d / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b))| ≤ CM := by
    intro q i j a b c d hi hj
    have hfa : (1 : ℝ) ≤ (Nat.factorial a : ℝ) * Nat.factorial b := by
      have h1 : 1 ≤ a.factorial * b.factorial := Nat.one_le_iff_ne_zero.2 (by positivity)
      exact_mod_cast h1
    have hfd : (1 : ℝ) ≤ (Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b) := by
      have h1 : 1 ≤ (i - a).factorial * (j - b).factorial :=
        Nat.one_le_iff_ne_zero.2 (by positivity)
      exact_mod_cast h1
    have hF : (Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b) ≤
        (Nat.factorial i : ℝ) * Nat.factorial j := div_le_self (by positivity) hfa
    have hF0 : 0 ≤ (Nat.factorial i : ℝ) * Nat.factorial j /
        (Nat.factorial a * Nat.factorial b) := by positivity
    have hij : (Nat.factorial i : ℝ) * Nat.factorial j ≤ (M.factorial : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast Nat.mul_le_mul (Nat.factorial_le hi) (Nat.factorial_le hj)
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hF0,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b))]
    calc |Analysis.truncJet M (u t) q a b| *
          ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
          |G.coeff c d| / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b))
        ≤ |Analysis.truncJet M (u t) q a b| *
              ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
          |G.coeff c d| := div_le_self (by positivity) hfd
      _ ≤ KU * (M.factorial : ℝ) ^ 2 * ‖G‖ := by
          apply mul_le_mul (mul_le_mul (htj q a b) (hF.trans hij) hF0 hKU0)
              (hcoeff c d) (abs_nonneg _)
            (by positivity)
      _ = CM := by simp only [hCM]; ring
  have hsum : ∀ (q : Fin 2) (i j : ℕ) (f : ℕ → ℕ → ℕ × ℕ), i ≤ M → j ≤ M →
      |∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        Analysis.truncJet M (u t) q a b *
          ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
          G.coeff (f a b).1 (f a b).2 / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b))| ≤
      ((M : ℝ) + 1) ^ 2 * CM := by
    intro q i j f hi hj
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a ∈ Finset.range (i + 1), |∑ b ∈ Finset.range (j + 1),
          Analysis.truncJet M (u t) q a b *
            ((Nat.factorial i : ℝ) * Nat.factorial j / (Nat.factorial a * Nat.factorial b)) *
            G.coeff (f a b).1 (f a b).2 / ((Nat.factorial (i - a) : ℝ) * Nat.factorial (j - b))|
        ≤ ∑ a ∈ Finset.range (i + 1), ∑ _ ∈ Finset.range (j + 1), CM := by
          refine Finset.sum_le_sum fun a _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
          exact hterm q i j a b _ _ hi hj
      _ = ((i : ℝ) + 1) * (((j : ℝ) + 1) * CM) := by norm_num
      _ ≤ ((M : ℝ) + 1) * (((M : ℝ) + 1) * CM) := by
          have hi' : (i : ℝ) ≤ M := by exact_mod_cast hi
          have hj' : (j : ℝ) ≤ M := by exact_mod_cast hj
          gcongr
      _ = ((M : ℝ) + 1) ^ 2 * CM := by ring
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ij ↦ ?_
  have hi : (ij.val.1 : ℕ) ≤ M := by have := ij.property; omega
  have hj : (ij.val.2 : ℕ) ≤ M := by have := ij.property; omega
  rw [Real.norm_eq_abs]
  change |(-(∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1), ∑ b ∈ Finset.range ((ij.val.2 : ℕ) + 1),
      Analysis.truncJet M (u t) 0 a b *
        ((Nat.factorial (ij.val.1 : ℕ) : ℝ) * Nat.factorial (ij.val.2 : ℕ) /
          (Nat.factorial a * Nat.factorial b)) *
        G.coeff ((ij.val.1 : ℕ) - a + 1) ((ij.val.2 : ℕ) - b) /
          ((Nat.factorial ((ij.val.1 : ℕ) - a) : ℝ) * Nat.factorial ((ij.val.2 : ℕ) - b))) -
    (∑ a ∈ Finset.range ((ij.val.1 : ℕ) + 1), ∑ b ∈ Finset.range ((ij.val.2 : ℕ) + 1),
      Analysis.truncJet M (u t) 1 a b *
        ((Nat.factorial (ij.val.1 : ℕ) : ℝ) * Nat.factorial (ij.val.2 : ℕ) /
          (Nat.factorial a * Nat.factorial b)) *
        G.coeff ((ij.val.1 : ℕ) - a) ((ij.val.2 : ℕ) - b + 1) /
          ((Nat.factorial ((ij.val.1 : ℕ) - a) : ℝ) * Nat.factorial ((ij.val.2 : ℕ) - b))))| ≤ _
  have h1 := hsum 0 (ij.val.1 : ℕ)
      (ij.val.2 : ℕ) (fun a b ↦ ((ij.val.1 : ℕ) - a + 1, (ij.val.2 : ℕ) - b)) hi hj
  have h2 := hsum 1 (ij.val.1 : ℕ)
      (ij.val.2 : ℕ) (fun a b ↦ ((ij.val.1 : ℕ) - a, (ij.val.2 : ℕ) - b + 1)) hi hj
  calc _ ≤ ((M : ℝ) + 1) ^ 2 * CM + ((M : ℝ) + 1) ^ 2 * CM := by
        refine (abs_sub _ _).trans (add_le_add ?_ h2)
        rw [abs_neg]; exact h1
    _ = 2 * ((M : ℝ) + 1) ^ 2 * (M.factorial : ℝ) ^ 2 * KU * ‖G‖ := by simp only [hCM]; ring

/-- A bound on the initial slope `σv` of the over-tilt at the crossing from bounds on the child tilt
and its derivative. -/
theorem stepFacts_suppliers_aux_slope_core {C : ℝ → ℝ} {t₀ ϖ ψ₀ sv σv C' KC Cmax : ℝ}
    (hϖ : 0 < ϖ) (hψ : 0 < ψ₀) (hψ' : ψ₀ ≤ 1 / 100) (hKC : 0 ≤ KC) (hCmax : 0 ≤ Cmax)
    (hC : HasDerivWithinAt C C' (Set.Iic (t₀ + sv / ϖ)) (t₀ + sv / ϖ)) (hC' : |C'| ≤ KC)
    (hCval : |C (t₀ + sv / ϖ)| ≤ Cmax)
    (hβ : HasDerivWithinAt (fun s ↦
      overTilt ψ₀ (flatControl s) (C (t₀ + s / ϖ))) σv (Set.Iic sv) sv) :
    |σv| ≤ KC / ϖ * (4 / 3) + Cmax * (Real.exp (-4) / flatZ) * 2 := by
  set p : ℝ := flatStep sv with hp
  set d : ℝ := deriv flatStep sv with hd
  have hp01 : 0 ≤ p ∧ p ≤ 1 := ReducedSystem.flatRealizedControl_smooth_step_aux sv
  have hd0 : 0 ≤ d := ReducedSystem.flatStep_monotone.2 sv
  have hd1 : d ≤ Real.exp (-4) / flatZ := ReducedSystem.flatStep_deriv_le sv
  have hu0 : 0 ≤ ψ₀ * p := mul_nonneg hψ.le hp01.1
  have hu1 : ψ₀ * p ≤ 1 / 100 := by nlinarith [hp01.2]
  have hcos : (3 / 4 : ℝ) ≤ Real.cos (ψ₀ * p) := by cas
  have hcos0 : 0 < Real.cos (ψ₀ * p) := by linarith
  have hsin0 : 0 ≤ Real.sin (ψ₀ * p) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_gt_three])
  have hsin1 : Real.sin (ψ₀ * p) ≤ ψ₀ * p := Real.sin_le hu0
  have htan : Real.tan (ψ₀ * p) = Real.sin (ψ₀ * p) / Real.cos (ψ₀ * p) := Real.tan_eq_sin_div_cos _
  have htan0 : 0 ≤ Real.tan (ψ₀ * p) := by rw [htan]; exact div_nonneg hsin0 hcos0.le
  have htan1 : Real.tan (ψ₀ * p) / ψ₀ ≤ 4 / 3 := by
    rw [div_le_iff₀ hψ, htan, div_le_iff₀ hcos0]
    nlinarith [hp01.2]
  have hsec : 1 / Real.cos (ψ₀ * p) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have ha : HasDerivWithinAt (fun s : ℝ ↦ t₀ + s / ϖ) (1 / ϖ) (Set.Iic sv) sv := by cas
  have hmaps : Set.MapsTo (fun s : ℝ ↦ t₀ + s / ϖ) (Set.Iic sv) (Set.Iic (t₀ + sv / ϖ)) := by
    intro s hs
    change t₀ + s / ϖ ≤ t₀ + sv / ϖ
    have := div_le_div_of_nonneg_right (show s ≤ sv from hs) hϖ.le
    linarith
  have hCa : HasDerivWithinAt (fun s : ℝ ↦ C (t₀ + s / ϖ)) (C' * (1 / ϖ)) (Set.Iic sv) sv :=
    hC.comp sv ha hmaps
  have hfs : HasDerivAt flatStep d sv := by
    rw [hd]; exact ((ReducedSystem.flatStep_contDiff.differentiable (by simp)) sv).hasDerivAt
  have htanD : HasDerivAt (fun s : ℝ ↦ Real.tan (ψ₀ * flatStep s))
      (1 / Real.cos (ψ₀ * p) ^ 2 * (ψ₀ * d)) sv := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ψ₀ * flatStep s) (ψ₀ * d) sv := hfs.const_mul ψ₀
    exact (Real.hasDerivAt_tan hcos0.ne').comp sv h1
  have hmine : HasDerivWithinAt (fun s ↦ overTilt ψ₀ (flatControl s) (C (t₀ + s / ϖ)))
      ((C' * (1 / ϖ) * Real.tan (ψ₀ * flatStep sv) +
        C (t₀ + sv / ϖ) * (1 / Real.cos (ψ₀ * p) ^ 2 * (ψ₀ * d))) / ψ₀) (Set.Iic sv) sv := by
    have hfun : (fun s ↦ overTilt ψ₀ (flatControl s) (C (t₀ + s / ϖ))) =
        fun s ↦ C (t₀ + s / ϖ) * Real.tan (ψ₀ * flatStep s) / ψ₀ := by rfl
    rw [hfun]
    exact (hCa.mul htanD.hasDerivWithinAt).div_const ψ₀
  have huniq : σv = (C' * (1 / ϖ) * Real.tan (ψ₀ * flatStep sv) +
      C (t₀ + sv / ϖ) * (1 / Real.cos (ψ₀ * p) ^ 2 * (ψ₀ * d))) / ψ₀ :=
    (uniqueDiffOn_Iic sv sv Set.self_mem_Iic).eq_deriv _ hβ hmine
  rw [huniq, ← hp]
  have e1 :
      (C' * (1 / ϖ) * Real.tan (ψ₀ * p) +
        C (t₀ + sv / ϖ) * (1 / Real.cos (ψ₀ * p) ^ 2 * (ψ₀ * d))) / ψ₀ =
      C' / ϖ * (Real.tan (ψ₀ * p) / ψ₀) + C (t₀ + sv / ϖ) * d * (1 / Real.cos (ψ₀ * p) ^ 2) := by
    grind
  rw [e1]
  have hA : |C' / ϖ * (Real.tan (ψ₀ * p) / ψ₀)| ≤ KC / ϖ * (4 / 3) := by
    rw [abs_mul, abs_div, abs_of_pos hϖ, abs_of_nonneg (div_nonneg htan0 hψ.le)]
    exact mul_le_mul (div_le_div_of_nonneg_right hC' hϖ.le) htan1 (div_nonneg htan0 hψ.le)
        (div_nonneg hKC hϖ.le)
  have hB : |C (t₀ + sv / ϖ) * d * (1 / Real.cos (ψ₀ * p) ^ 2)| ≤
      Cmax * (Real.exp (-4) / flatZ) * 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hd0,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.cos (ψ₀ * p) ^ 2)]
    exact mul_le_mul (mul_le_mul hCval hd1 hd0 hCmax) hsec (by positivity)
      (mul_nonneg hCmax (div_nonneg (Real.exp_pos _).le ReducedSystem.flatZ_pos.le))
  exact (abs_add_le _ _).trans (add_le_add hA hB)

end Tower
end BoussinesqBlowup
