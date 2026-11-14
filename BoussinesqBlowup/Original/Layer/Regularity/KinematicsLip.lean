/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.PolynomialTransport.Bounds.MovingFrame

import BoussinesqBlowup.Analysis.Kit
public import BoussinesqBlowup.Original.Layer.Objects
import BoussinesqBlowup.Original.Layer.Propagator
import PDE.Analysis.Normed.PiLp.CompareExp
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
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
# Lipschitz bounds for the kinematics

Elementary bounds used to show that the tower field is Lipschitz in the state. Propagators of
`Y' = A Y` grow at most like `exp (K |t - s|)` (`linPropagator_opNorm_le`). The truncated transport
field `truncField` is Lipschitz in the velocity jets and the polynomial (`truncField_sub_le`), and
continuous (`truncField_continuousOn`). The amplitude generator `ampGen`, the coefficient `aFun`,
products and inverses of linear maps are Lipschitz on the relevant sets.
-/

public section

noncomputable section
open Real Set Filter Topology Metric
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Evolution

open Layer

/-- A solution of `Y' = A Y` with `‖A‖ ≤ K` changes norm by at most the factor `exp (K * |t - s|)`
between any two times. -/
theorem linODE_norm_le_exp_mul_norm (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 K : ℝ)
    (hAK : ∀ τ ∈ Icc t0 t1, ‖A τ‖ ≤ K) (Y : ℝ → R2)
    (hY : ∀ τ ∈ Icc t0 t1, HasDerivWithinAt Y (A τ (Y τ)) (Icc t0 t1) τ) :
    ∀ s ∈ Icc t0 t1, ∀ t ∈ Icc t0 t1, ‖Y t‖ ≤ Real.exp (K * |t - s|) * ‖Y s‖ := by
  intro s hs t ht
  rcases le_total s t with hst | hts
  · have h := linProp_gronwall A t0 t1 Y hY (fun _ ↦ K) continuousOn_const hAK s hs t ht hst
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    rw [abs_of_nonneg (sub_nonneg.mpr hst), show K * (t - s) = (t - s) * K by ring]
    exact h
  · set Z : ℝ → R2 := fun u ↦ Y (-u) with hZdef
    set A' : ℝ → (R2 →L[ℝ] R2) := fun u ↦ -A (-u) with hA'def
    have hZ : ∀ u ∈ Icc (-t1) (-t0), HasDerivWithinAt Z (A' u (Z u)) (Icc (-t1) (-t0)) u := by
      intro u hu
      have hnu : -u ∈ Icc t0 t1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have h2 : HasDerivWithinAt (fun v : ℝ ↦ -v) (-1) (Icc (-t1) (-t0)) u :=
        (hasDerivAt_neg u).hasDerivWithinAt
      have hmaps : MapsTo (fun v : ℝ ↦ -v) (Icc (-t1) (-t0)) (Icc t0 t1) := fun v hv ↦
        ⟨by linarith [hv.2], by linarith [hv.1]⟩
      have h3 := (hY (-u) hnu).scomp u h2 hmaps
      refine h3.congr_deriv ?_
      simp only [hA'def, hZdef, neg_smul, one_smul, neg_apply]
    have hA'K : ∀ u ∈ Icc (-t1) (-t0), ‖A' u‖ ≤ K := fun u hu ↦ by
      simp only [hA'def, norm_neg]; exact hAK (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h := linProp_gronwall A' (-t1) (-t0) Z hZ (fun _ ↦ K) continuousOn_const hA'K (-s)
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ (-t)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    have e1 : Z (-t) = Y t := by simp [hZdef]
    have e2 : Z (-s) = Y s := by simp [hZdef]
    rw [e1, e2] at h
    rw [abs_of_nonpos (sub_nonpos.mpr hts), show K * -(t - s) = (-t - -s) * K by ring]
    exact h

/-- A propagator of `A` on `[t0, t1]` with `‖A‖ ≤ K` there satisfies `‖Φ(t, s)‖ ≤ exp (K |t - s|)`.
-/
theorem linPropagator_opNorm_le (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 K : ℝ)
    (hAK : ∀ τ ∈ Icc t0 t1, ‖A τ‖ ≤ K) (Φ : ℝ → ℝ → (R2 →L[ℝ] R2))
    (hΦ : IsLinPropagator A (Icc t0 t1) Φ) :
    ∀ s ∈ Icc t0 t1, ∀ t ∈ Icc t0 t1, ‖Φ t s‖ ≤ Real.exp (K * |t - s|) := by
  intro s hs t ht
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun y ↦ ?_
  have h := linODE_norm_le_exp_mul_norm A t0 t1 K hAK (fun τ ↦ Φ τ s y)
    (fun τ hτ ↦ (ContinuousLinearMap.apply ℝ R2 y).hasFDerivAt.comp_hasDerivWithinAt
      τ (hΦ.eqn s hs τ hτ))
    s hs t ht
  simpa [hΦ.init s hs] using h

/-- `|T w g / f| ≤ J M B` from `|T| ≤ J`, `|g| ≤ M` and `w / f ≤ B` with `w ≥ 0`, `f > 0`. -/
private theorem truncField_sub_le_aux_term (T g w f J M B : ℝ) (hT : |T| ≤ J) (hg : |g| ≤ M)
    (hw : 0 ≤ w) (hf : 0 < f) (hwf : w / f ≤ B) : |T * w * g / f| ≤ J * M * B := by
  have hJ : 0 ≤ J := (abs_nonneg _).trans hT
  have h1 : |T * w * g / f| = |T| * |g| * (w / f) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hw, abs_of_pos hf]; ring
  rw [h1]
  exact mul_le_mul (mul_le_mul hT hg (abs_nonneg _) hJ) hwf (div_nonneg hw hf.le)
    (mul_nonneg hJ ((abs_nonneg _).trans hg))

/-- A bound `2 (i + 1)(j + 1) J M B` on the double sums that make up one coefficient of
`truncField`. -/
private theorem truncField_sub_le_aux_shape (i j : ℕ) (T0 T1 g0 g1 w f : ℕ → ℕ → ℝ) (J M B : ℝ)
    (hT : ∀ a b, |T0 a b| ≤ J ∧ |T1 a b| ≤ J) (hg : ∀ a b, |g0 a b| ≤ M ∧ |g1 a b| ≤ M)
    (hw : ∀ a b, 0 ≤ w a b) (hf : ∀ a b, 0 < f a b) (hwf : ∀ a b, w a b / f a b ≤ B) :
    |-(∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), T0 a b * w a b * g0 a b / f a b)
      -(∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), T1 a b * w a b * g1 a b / f a b)|
      ≤ 2 * (((i : ℝ) + 1) * ((j : ℝ) + 1)) * (J * M * B) := by
  have h0 := Analysis.abs_sum_range_sum_range_le i j (fun a b ↦
      T0 a b * w a b * g0 a b / f a b) (J * M * B)
    (fun a _ b _ ↦ truncField_sub_le_aux_term _ _ _ _ _ _ _ (hT a b).1 (hg a b).1 (hw a b) (hf a b)
      (hwf a b))
  have h1 := Analysis.abs_sum_range_sum_range_le i j (fun a b ↦
      T1 a b * w a b * g1 a b / f a b) (J * M * B)
    (fun a _ b _ ↦ truncField_sub_le_aux_term _ _ _ _ _ _ _ (hT a b).2 (hg a b).2 (hw a b) (hf a b)
      (hwf a b))
  rw [show ∀ x y : ℝ, -x - y = -(x + y) from fun x y ↦ by ring, abs_neg]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- The difference form of `truncField_sub_le_aux_shape`, with bound
`2 (i + 1)(j + 1) (J dM + dT M) B`. -/
private theorem truncField_sub_le_aux_shape2 (i j : ℕ) (T0 T1 g0 g1 T0' T1' g0' g1' w f : ℕ → ℕ → ℝ)
    (J dM dT M B : ℝ)
    (hT : ∀ a b, |T0 a b| ≤ J ∧ |T1 a b| ≤ J)
    (hdg : ∀ a b, |g0 a b - g0' a b| ≤ dM ∧ |g1 a b - g1' a b| ≤ dM)
    (hdT : ∀ a b, |T0 a b - T0' a b| ≤ dT ∧ |T1 a b - T1' a b| ≤ dT)
    (hg' : ∀ a b, |g0' a b| ≤ M ∧ |g1' a b| ≤ M)
    (hw : ∀ a b, 0 ≤ w a b) (hf : ∀ a b, 0 < f a b) (hwf : ∀ a b, w a b / f a b ≤ B) :
    |(-(∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), T0 a b * w a b * g0 a b / f a b)
       -(∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), T1 a b * w a b * g1 a b / f a b))
     - (-(∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), T0' a b * w a b * g0' a b / f a b)
       -(∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
         T1' a b * w a b * g1' a b / f a b))|
      ≤ 2 * (((i : ℝ) + 1) * ((j : ℝ) + 1)) * ((J * dM + dT * M) * B) := by
  have key : ∀ (T g T' g' : ℕ → ℕ → ℝ), (∀ a b, |T a b| ≤ J) → (∀ a b, |g a b - g' a b| ≤ dM) →
      (∀ a b, |T a b - T' a b| ≤ dT) → (∀ a b, |g' a b| ≤ M) →
      |(∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), T a b * w a b * g a b / f a b)
        - ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), T' a b * w a b * g' a b / f a b|
        ≤ (((i : ℝ) + 1) * ((j : ℝ) + 1)) * (J * dM * B + dT * M * B) := by
    intro T g T' g' h1 h2 h3 h4
    have e : (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), T a b * w a b * g a b / f a b)
        - ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), T' a b * w a b * g' a b / f a b
        = ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
            (T a b * w a b * g a b / f a b - T' a b * w a b * g' a b / f a b) := by norm_num
    rw [e]
    refine Analysis.abs_sum_range_sum_range_le i j _ _ fun a _ b _ ↦ ?_
    have e2 : T a b * w a b * g a b / f a b - T' a b * w a b * g' a b / f a b
        = T a b * w a b * (g a b - g' a b) / f a b + (T a b - T' a b) * w a b * g' a b /
          f a b := by ring
    rw [e2]
    exact (abs_add_le _ _).trans (add_le_add
      (truncField_sub_le_aux_term _ _ _ _ _ _ _ (h1 a b) (h2 a b) (hw a b) (hf a b) (hwf a b))
      (truncField_sub_le_aux_term _ _ _ _ _ _ _ (h3 a b) (h4 a b) (hw a b) (hf a b) (hwf a b)))
  have k0 := key T0 g0 T0' g0' (fun a b ↦ (hT a b).1) (fun a b ↦ (hdg a b).1)
      (fun a b ↦ (hdT a b).1)
    (fun a b ↦ (hg' a b).1)
  have k1 := key T1 g1 T1' g1' (fun a b ↦ (hT a b).2) (fun a b ↦ (hdg a b).2)
      (fun a b ↦ (hdT a b).2)
    (fun a b ↦ (hg' a b).2)
  rw [show ∀ x y x' y' : ℝ, (-x - y) - (-x' - y') =
      -((x - x') + (y - y')) from fun _ _ _ _ ↦ by ring,
    abs_neg]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- The binomial weights in `truncField` are at most `l!^2` for indices up to `l`. -/
private theorem truncField_sub_le_aux_w (l i j a b : ℕ) (hi : i ≤ l) (hj : j ≤ l) :
    ((i.factorial : ℝ) * j.factorial / (a.factorial * b.factorial))
        / ((i - a).factorial * (j - b).factorial) ≤ (l.factorial : ℝ) * l.factorial := by
  have h1 : (1 : ℝ) ≤ a.factorial * b.factorial := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos b))
  have h2 : (1 : ℝ) ≤ (i - a).factorial * (j - b).factorial := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have h3 : (i.factorial : ℝ) ≤ l.factorial := by exact_mod_cast Nat.factorial_le hi
  have h4 : (j.factorial : ℝ) ≤ l.factorial := by exact_mod_cast Nat.factorial_le hj
  rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  calc (i.factorial : ℝ) * j.factorial ≤ l.factorial * l.factorial :=
        mul_le_mul h3 h4 (by positivity) (by positivity)
    _ = (l.factorial * l.factorial) * 1 * 1 := by ring
    _ ≤ (l.factorial * l.factorial) * ((i - a).factorial * (j - b).factorial)
          * (a.factorial * b.factorial) := by gcongr

/-- Bounds on the truncated jets up to order `k` hold for all orders, since the higher jets vanish.
-/
private theorem truncField_sub_le_aux_jet (k : ℕ) (v₁ v₂ : R2 → R2) (J dJ : ℝ)
    (h1 : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ k → |Analysis.truncJet k v₁ m p q| ≤ J)
    (h12 : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ k →
      |Analysis.truncJet k v₁ m p q - Analysis.truncJet k v₂ m p q| ≤ dJ) :
    (∀ (m : Fin 2) (p q : ℕ), |Analysis.truncJet k v₁ m p q| ≤ J) ∧
    (∀ (m : Fin 2) (p q : ℕ), |Analysis.truncJet k v₁ m p q -
          Analysis.truncJet k v₂ m p q| ≤ dJ) := by
  have hJ : 0 ≤ J := (abs_nonneg _).trans (h1 0 0 0 (by simp))
  have hdJ : 0 ≤ dJ := (abs_nonneg _).trans (h12 0 0 0 (by simp))
  constructor
  · intro m p q
    by_cases hpq : p + q ≤ k
    · exact h1 m p q hpq
    · simp [Analysis.truncJet, hpq, hJ]
  · intro m p q
    by_cases hpq : p + q ≤ k
    · exact h12 m p q hpq
    · simp [Analysis.truncJet, hpq, hdJ]

/-- Each coefficient of a polynomial is bounded by its norm, and so is each coefficient of a
difference. -/
private theorem truncField_sub_le_aux_coeff {l : ℕ} (G G' : Analysis.Poly l) (p q : ℕ) :
    |G.coeff p q| ≤ ‖G‖ ∧ |G.coeff p q - G'.coeff p q| ≤ ‖G - G'‖ := by
  constructor
  · unfold Analysis.Poly.coeff
    split_ifs with h
    · rw [← Real.norm_eq_abs]; exact norm_le_pi_norm G _
    · simp
  · unfold Analysis.Poly.coeff
    split_ifs with h
    · rw [← Real.norm_eq_abs, ← Pi.sub_apply]; exact norm_le_pi_norm (G - G') _
    · simp

/-- `truncField` is Lipschitz. For velocities with jets bounded by `J` that differ by `dJ`,
`‖truncField u₁ G₁ - truncField u₂ G₂‖ ≤ C (J ‖G₁ - G₂‖ + ‖G₂‖ dJ)`, and
`‖truncField u₁ G₁‖ ≤ C J ‖G₁‖`. -/
theorem truncField_sub_le (k l : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u₁ u₂ : ℝ → R2 → R2) (t : ℝ) (G₁ G₂ : Analysis.Poly l) (J dJ : ℝ),
      (∀ (m : Fin 2) (p q : ℕ), p + q ≤ k → |Analysis.truncJet k (u₁ t) m p q| ≤ J) →
      (∀ (m : Fin 2) (p q : ℕ), p + q ≤ k → |Analysis.truncJet k (u₂ t) m p q| ≤ J) →
      (∀ (m : Fin 2) (p q : ℕ), p + q ≤ k →
        |Analysis.truncJet k (u₁ t) m p q - Analysis.truncJet k (u₂ t) m p q| ≤ dJ) →
      ‖Analysis.truncField k l u₁ t G₁ - Analysis.truncField k l u₂ t G₂‖ ≤
            C * (J * ‖G₁ - G₂‖ + ‖G₂‖ * dJ) ∧
        ‖Analysis.truncField k l u₁ t G₁‖ ≤ C * J * ‖G₁‖ := by
  refine ⟨2 * (((l : ℝ) + 1) * ((l : ℝ) + 1)) *
      ((l.factorial : ℝ) * l.factorial), by positivity, ?_⟩
  intro u₁ u₂ t G₁ G₂ J dJ h1 h2 h12
  have hJ : 0 ≤ J := (abs_nonneg _).trans (h1 0 0 0 (by simp))
  have hdJ : 0 ≤ dJ := (abs_nonneg _).trans (h12 0 0 0 (by simp))
  obtain ⟨hT1, hT12⟩ := truncField_sub_le_aux_jet k (u₁ t) (u₂ t) J dJ h1 h12
  obtain ⟨_, -⟩ := truncField_sub_le_aux_jet k (u₂ t) (u₂ t) J dJ h2 (fun m p q _ ↦ by simp [hdJ])
  have hfin : ∀ i' : Fin (l + 1), ((i' : ℕ) : ℝ) + 1 ≤ (l : ℝ) + 1 := fun i' ↦ by
    have := i'.is_lt; exact_mod_cast this
  have hle : ∀ i' : Fin (l + 1), (i' : ℕ) ≤ l := fun i' ↦ Nat.lt_succ_iff.mp i'.is_lt
  have hC0 : 0 ≤ 2 * (((l : ℝ) + 1) * ((l : ℝ) + 1)) * ((l.factorial : ℝ) * l.factorial) := by
    positivity
  have hY : 0 ≤ J * ‖G₁ - G₂‖ + ‖G₂‖ * dJ :=
    add_nonneg (mul_nonneg hJ (norm_nonneg _)) (mul_nonneg (norm_nonneg _) hdJ)
  constructor
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC0 hY)]
    rintro ⟨⟨i', j'⟩, hij⟩
    rw [Pi.sub_apply, Real.norm_eq_abs]
    simp only [Analysis.truncField, Analysis.Poly.ofFn]
    refine (truncField_sub_le_aux_shape2 i' j' _ _ _ _ _ _ _ _ _ _ J ‖G₁ - G₂‖ dJ ‖G₂‖
      ((l.factorial : ℝ) * l.factorial)
      (fun a b ↦ ⟨hT1 0 a b, hT1 1 a b⟩)
      (fun a b ↦ ⟨(truncField_sub_le_aux_coeff G₁ G₂ _ _).2,
        (truncField_sub_le_aux_coeff G₁ G₂ _ _).2⟩)
      (fun a b ↦ ⟨hT12 0 a b, hT12 1 a b⟩)
      (fun a b ↦ ⟨(truncField_sub_le_aux_coeff G₂ G₂ _ _).1,
        (truncField_sub_le_aux_coeff G₂ G₂ _ _).1⟩)
      (fun a b ↦ by positivity) (fun a b ↦ by positivity)
      (fun a b ↦ truncField_sub_le_aux_w l _ _ a b (hle i') (hle j'))).trans ?_
    have hX : 0 ≤ (J * ‖G₁ - G₂‖ + dJ * ‖G₂‖) * ((l.factorial : ℝ) * l.factorial) :=
      mul_nonneg (add_nonneg (mul_nonneg hJ (norm_nonneg _)) (mul_nonneg hdJ (norm_nonneg _)))
        (by positivity)
    have hP : (((i' : ℕ) : ℝ) + 1) * (((j' : ℕ) : ℝ) + 1) ≤ ((l : ℝ) + 1) * ((l : ℝ) + 1) :=
      mul_le_mul (hfin i') (hfin j') (by positivity) (by positivity)
    calc 2 * ((((i' : ℕ) : ℝ) + 1) * (((j' : ℕ) : ℝ) + 1)) * ((J * ‖G₁ - G₂‖ + dJ * ‖G₂‖)
            * ((l.factorial : ℝ) * l.factorial))
        ≤ 2 * (((l : ℝ) + 1) * ((l : ℝ) + 1)) * ((J * ‖G₁ - G₂‖ + dJ * ‖G₂‖)
            * ((l.factorial : ℝ) * l.factorial)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by norm_num)) hX
      _ = 2 * (((l : ℝ) + 1) * ((l : ℝ) + 1)) * ((l.factorial : ℝ) * l.factorial)
            * (J * ‖G₁ - G₂‖ + ‖G₂‖ * dJ) := by ring
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hC0 hJ) (norm_nonneg _))]
    rintro ⟨⟨i', j'⟩, hij⟩
    rw [Real.norm_eq_abs]
    simp only [Analysis.truncField, Analysis.Poly.ofFn]
    refine (truncField_sub_le_aux_shape i' j' _ _ _ _ _ _ J ‖G₁‖ ((l.factorial : ℝ) * l.factorial)
      (fun a b ↦ ⟨hT1 0 a b, hT1 1 a b⟩)
      (fun a b ↦ ⟨(truncField_sub_le_aux_coeff G₁ G₁ _ _).1,
        (truncField_sub_le_aux_coeff G₁ G₁ _ _).1⟩)
      (fun a b ↦ by positivity) (fun a b ↦ by positivity)
      (fun a b ↦ truncField_sub_le_aux_w l _ _ a b (hle i') (hle j'))).trans ?_
    have hX : 0 ≤ J * ‖G₁‖ * ((l.factorial : ℝ) * l.factorial) :=
      mul_nonneg (mul_nonneg hJ (norm_nonneg _)) (by positivity)
    have hP : (((i' : ℕ) : ℝ) + 1) * (((j' : ℕ) : ℝ) + 1) ≤ ((l : ℝ) + 1) * ((l : ℝ) + 1) :=
      mul_le_mul (hfin i') (hfin j') (by positivity) (by positivity)
    calc 2 * ((((i' : ℕ) : ℝ) + 1) * (((j' : ℕ) : ℝ) + 1)) * (J * ‖G₁‖ *
        ((l.factorial : ℝ) * l.factorial))
        ≤ 2 * (((l : ℝ) + 1) * ((l : ℝ) + 1)) * (J * ‖G₁‖ * ((l.factorial : ℝ) * l.factorial)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP (by norm_num)) hX
      _ = 2 * (((l : ℝ) + 1) * ((l : ℝ) + 1)) * ((l.factorial : ℝ) * l.factorial) * J *
          ‖G₁‖ := by ring

/-- `(t, G) ↦ truncField u t G` is continuous when the velocity jets are continuous in time. -/
theorem truncField_continuousOn (k l : ℕ) (u : ℝ → R2 → R2) (I : Set ℝ)
    (hu : ∀ (m : Fin 2) (p q : ℕ), p + q ≤ k →
      ContinuousOn (fun t ↦ Analysis.truncJet k (u t) m p q) I) :
    ContinuousOn (fun z : ℝ × Analysis.Poly l ↦ Analysis.truncField k l u z.1 z.2) (I ×ˢ univ) := by
  have hT : ∀ (m : Fin 2) (a b : ℕ),
      ContinuousOn (fun z : ℝ × Analysis.Poly l ↦ Analysis.truncJet k (u z.1) m a b)
        (I ×ˢ univ) := by
    intro m a b
    by_cases hab : a + b ≤ k
    · exact (hu m a b hab).comp continuousOn_fst fun z hz ↦ (mem_prod.mp hz).1
    · simp only [Analysis.truncJet, ite_eq_right hab]; exact continuousOn_const
  have hC : ∀ p q : ℕ, Continuous (fun G : Analysis.Poly l ↦ G.coeff p q) := by
    intro p q
    by_cases h : p + q ≤ l
    · simp only [Analysis.Poly.coeff, dite_eq_left h]; exact continuous_apply _
    · simp only [Analysis.Poly.coeff, dite_eq_right h]; exact continuous_const
  have hG : ∀ p q : ℕ, ContinuousOn (fun z : ℝ × Analysis.Poly l ↦ (z.2).coeff p q) (I ×ˢ univ) :=
    fun p q ↦ ((hC p q).comp continuous_snd).continuousOn
  rw [continuousOn_pi]
  rintro ⟨⟨i', j'⟩, hij⟩
  simp only [Analysis.truncField, Analysis.Poly.ofFn]
  refine ContinuousOn.sub (ContinuousOn.neg ?_) ?_
  · refine continuousOn_finsetSum _ fun a _ ↦ continuousOn_finsetSum _ fun b _ ↦ ?_
    exact (((hT 0 a b).mul continuousOn_const).mul (hG _ _)).div_const _
  · refine continuousOn_finsetSum _ fun a _ ↦ continuousOn_finsetSum _ fun b _ ↦ ?_
    exact (((hT 1 a b).mul continuousOn_const).mul (hG _ _)).div_const _

/-- The linear part of a polynomial is `2`-Lipschitz and bounded by twice the norm. -/
theorem linVec_sub_le {l : ℕ} (G G' : Analysis.Poly l) :
    ‖Analysis.Poly.linVec G - Analysis.Poly.linVec G'‖ ≤ 2 * ‖G - G'‖ ∧
    ‖Analysis.Poly.linVec G‖ ≤ 2 * ‖G‖ := by
  have hR2 : ∀ v : R2, ‖v‖ ≤ |v 0| + |v 1| := fun v ↦
    (PiLp.norm_le_sum_norm v).trans_eq (Fin.sum_univ_two _)
  have hco : ∀ (H : Analysis.Poly l) (i j : ℕ), |H.coeff i j| ≤ ‖H‖ := fun H i j ↦ by
    unfold Analysis.Poly.coeff
    split_ifs with h
    · exact le_trans (le_of_eq (Real.norm_eq_abs _).symm) (norm_le_pi_norm H _)
    · simp
  have hsub : ∀ i j : ℕ, (G - G').coeff i j = G.coeff i j - G'.coeff i j := fun i j ↦ by
    unfold Analysis.Poly.coeff; split_ifs <;> simp
  have h0 : ∀ H : Analysis.Poly l, (Analysis.Poly.linVec H) 0 = H.coeff 1 0 := fun H ↦ by rfl
  have h1 : ∀ H : Analysis.Poly l, (Analysis.Poly.linVec H) 1 = H.coeff 0 1 := fun H ↦ by rfl
  constructor
  · calc ‖Analysis.Poly.linVec G - Analysis.Poly.linVec G'‖
          ≤ |(Analysis.Poly.linVec G - Analysis.Poly.linVec G') 0| +
            |(Analysis.Poly.linVec G - Analysis.Poly.linVec G') 1| :=
            hR2 _
      _ = |(G - G').coeff 1 0| + |(G - G').coeff 0 1| := by cas
      _ ≤ ‖G - G'‖ + ‖G - G'‖ := add_le_add (hco _ _ _) (hco _ _ _)
      _ = 2 * ‖G - G'‖ := by ring
  · calc ‖Analysis.Poly.linVec G‖ ≤ |Analysis.Poly.linVec G 0| + |Analysis.Poly.linVec G 1| := hR2 _
      _ = |G.coeff 1 0| + |G.coeff 0 1| := by rw [h0, h1]
      _ ≤ ‖G‖ + ‖G‖ := add_le_add (hco _ _ _) (hco _ _ _)
      _ = 2 * ‖G‖ := by ring

/-- `ampGen` is linear: `ampGen a b - ampGen a' b' = ampGen (a - a') (b - b')`. -/
private theorem ampGen_sub (a b a' b' : ℝ) :
    ampGen a b - ampGen a' b' = ampGen (a - a') (b - b') := by
  ext v i
  simp [ampGen]
  ring

/-- `‖ampGen a b - ampGen a' b'‖ ≤ |a - a'| + |b - b'|` and `‖ampGen a b‖ ≤ |a| + |b|`. -/
theorem ampGen_sub_opNorm_le (a b a' b' : ℝ) :
    ‖ampGen a b - ampGen a' b'‖ ≤ |a - a'| + |b - b'| ∧ ‖ampGen a b‖ ≤ |a| + |b| := by
  rw [ampGen_sub, ampGen_opNorm, ampGen_opNorm]
  exact ⟨max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)),
    max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))⟩

/-- `ampGen` is continuous in its two coefficients. -/
theorem ampGen_continuous : Continuous (fun p : ℝ × ℝ ↦ ampGen p.1 p.2) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [dist_eq_norm, ampGen_sub, ampGen_opNorm, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp

/-- The amplitude coefficient `a = -(ξ^⊥ · G) / (|ξ|^2 A_flat)` as a function of the wave vector and
the background gradient. -/
@[expose] def aFun (Aflat : ℝ) (ξ G : R2) : ℝ := -(inner ℝ (perp ξ) G) / (‖ξ‖ ^ 2 * Aflat)

/-- `aCoef` is `aFun` at the wave vector `xiN` and the gradient `G`, `bCoef` is the first component
of `xiN`, and `xiN` is the linear part of the phase. -/
theorem aCoef_eq_aFun {M : ℕ} (B : Background) (Xt : ℝ → Analysis.Poly M) (t : ℝ) :
    aCoef B Xt t = aFun B.Aflat (xiN Xt t) (B.G t) ∧ bCoef Xt t = (xiN Xt t) 0 ∧
      xiN Xt t = Analysis.Poly.linVec (Xt t) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Each coordinate of a planar vector is bounded by its norm, and so is each coordinate of a
difference. -/
theorem coord_sub_le (v w : R2) (i : Fin 2) : |v i - w i| ≤ ‖v - w‖ ∧ |v i| ≤ ‖v‖ := by
  have key : ∀ u : R2, |u i| ≤ ‖u‖ := fun u ↦ by
    rw [EuclideanSpace.norm_eq]
    calc |u i| = Real.sqrt (‖u i‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs]
      _ ≤ Real.sqrt (∑ j, ‖u j‖ ^ 2) :=
          Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖u j‖)) (Finset.mem_univ i))
  refine ⟨?_, key v⟩
  have h := key (v - w)
  simpa using h

/-- `aFun` is continuous where the wave vector is nonzero. -/
theorem aFun_continuousOn (Aflat : ℝ) (hA : Aflat ≠ 0) :
    ContinuousOn (fun p : R2 × R2 ↦ aFun Aflat p.1 p.2) {p | p.1 ≠ 0} := by
  have hp0 : Continuous (fun v : R2 ↦ v 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hp1 : Continuous (fun v : R2 ↦ v 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous
  have hperp : Continuous (fun v : R2 ↦ perp v) := by
    change Continuous fun v : R2 ↦ (-(v 1)) • e 0 + (v 0) • e 1
    exact ((hp1.neg).smul continuous_const).add (hp0.smul continuous_const)
  change ContinuousOn (fun p : R2 × R2 ↦
      -(inner ℝ (perp p.1) p.2) / (‖p.1‖ ^ 2 * Aflat)) {p | p.1 ≠ 0}
  apply ContinuousOn.div
  · exact (((hperp.comp continuous_fst).inner continuous_snd).neg).continuousOn
  · exact (((continuous_norm.comp continuous_fst).pow 2).mul continuous_const).continuousOn
  · intro p hp
    exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 hp)) hA

/-- Rotation by a right angle keeps the norm and is linear. -/
theorem aFun_lipschitz_aux_perp (v w : R2) : ‖perp v‖ = ‖v‖ ∧ perp v - perp w = perp (v - w) := by
  have hsq : ∀ u : R2, ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := fun u ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two, sq_abs]
  have h0 : perp v 0 = -(v 1) := by simp [perp, e]
  have h1 : perp v 1 = v 0 := by simp [perp, e]
  constructor
  · have h : ‖perp v‖ ^ 2 = ‖v‖ ^ 2 := by rw [hsq, hsq, h0, h1]; ring
    rw [← Real.sqrt_sq (norm_nonneg (perp v)), h, Real.sqrt_sq (norm_nonneg v)]
  · ext i
    fin_cases i <;> simp [perp, e]; ring

/-- On `c ≤ |ξ| ≤ R`, `|G| ≤ R` and `A_flat ≥ 1`, `aFun` is bounded by `L` and `L`-Lipschitz in
`(ξ, G)`. -/
theorem aFun_lipschitz (c R : ℝ) (hc : 0 < c) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ (Aflat : ℝ), 1 ≤ Aflat → ∀ (ξ ξ' G G' : R2),
      c ≤ ‖ξ‖ → ‖ξ‖ ≤ R → c ≤ ‖ξ'‖ → ‖ξ'‖ ≤ R → ‖G‖ ≤ R → ‖G'‖ ≤ R →
      |aFun Aflat ξ G| ≤ L ∧ |aFun Aflat ξ G - aFun Aflat ξ' G'| ≤ L * (‖ξ - ξ'‖ + ‖G - G'‖) := by
  refine ⟨R ^ 2 / c ^ 2 + (|R| / c ^ 2 + |R| / c ^ 2 + 2 * |R| ^ 3 / c ^ 4), by positivity, ?_⟩
  intro Aflat hA ξ ξ' G G' hξc hξR hξ'c hξ'R hG hG'
  have hR : 0 ≤ R := (hc.le.trans hξc).trans hξR
  rw [abs_of_nonneg hR]
  have hA0 : 0 < Aflat := by linarith
  obtain ⟨hnp, hlin⟩ := aFun_lipschitz_aux_perp ξ ξ'
  obtain ⟨hnp', -⟩ := aFun_lipschitz_aux_perp ξ' ξ
  set x := -(inner ℝ (perp ξ) G) with hx
  set x' := -(inner ℝ (perp ξ') G') with hx'
  set y := ‖ξ‖ ^ 2 * Aflat with hy
  set y' := ‖ξ'‖ ^ 2 * Aflat with hy'
  have hc2 : 0 < c ^ 2 := by positivity
  have hyA : c ^ 2 * Aflat ≤ y :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hξc 2) hA0.le
  have hyc : c ^ 2 ≤ y := by
    calc c ^ 2 = c ^ 2 * 1 := by ring
      _ ≤ c ^ 2 * Aflat := mul_le_mul_of_nonneg_left hA hc2.le
      _ ≤ y := hyA
  have hy'c : c ^ 2 ≤ y' := by
    calc c ^ 2 = c ^ 2 * 1 := by ring
      _ ≤ ‖ξ'‖ ^ 2 * Aflat := mul_le_mul (pow_le_pow_left₀ hc.le hξ'c 2) hA
          zero_le_one (sq_nonneg _)
  have hy0 : 0 < y := hc2.trans_le hyc
  have hy'0 : 0 < y' := hc2.trans_le hy'c
  have hxb : |x| ≤ R * R := by
    rw [hx, abs_neg]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hnp]; exact mul_le_mul hξR hG (norm_nonneg _) hR
  have hx'b : |x'| ≤ R * R := by
    rw [hx', abs_neg]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hnp']; exact mul_le_mul hξ'R hG' (norm_nonneg _) hR
  have haf : aFun Aflat ξ G = x / y := rfl
  have haf' : aFun Aflat ξ' G' = x' / y' := rfl
  have hp0 : 0 ≤ R / c ^ 2 := div_nonneg hR hc2.le
  have hq0 : 0 ≤ 2 * R ^ 3 / c ^ 4 := by positivity
  have hr0 : 0 ≤ R ^ 2 / c ^ 2 := by positivity
  constructor
  · rw [haf, abs_div, abs_of_pos hy0]
    have : |x| / y ≤ R ^ 2 / c ^ 2 := by
      refine div_le_div₀ (sq_nonneg R) (by rw [sq]; exact hxb) hc2 hyc
    linarith
  · have hdiff : x / y - x' / y' = (x - x') / y + x' * (y' - y) / (y * y') := by
      field_simp; ring
    have h1 : |x - x'| ≤ R * ‖ξ - ξ'‖ + R * ‖G - G'‖ := by
      have e1 : x - x' = -(inner ℝ (perp ξ - perp ξ') G + inner ℝ (perp ξ') (G - G')) := by
        rw [hx, hx', inner_sub_left, inner_sub_right]; ring
      rw [e1, abs_neg]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [hlin]
        calc |inner ℝ (perp (ξ - ξ')) G| ≤ ‖perp (ξ - ξ')‖ * ‖G‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖ξ - ξ'‖ * R := by
              rw [(aFun_lipschitz_aux_perp (ξ - ξ') ξ).1]
              exact mul_le_mul_of_nonneg_left hG (norm_nonneg _)
          _ = R * ‖ξ - ξ'‖ := mul_comm _ _
      · calc |inner ℝ (perp ξ') (G - G')| ≤ ‖perp ξ'‖ * ‖G - G'‖ := abs_real_inner_le_norm _ _
          _ ≤ R * ‖G - G'‖ := by rw [hnp']; exact mul_le_mul_of_nonneg_right hξ'R (norm_nonneg _)
    have h2 : |y' - y| ≤ Aflat * (2 * R) * ‖ξ - ξ'‖ := by
      have e2 : y' - y = Aflat * ((‖ξ'‖ - ‖ξ‖) * (‖ξ'‖ + ‖ξ‖)) := by rw [hy, hy']; ring
      calc |y' - y| = Aflat * (|‖ξ'‖ - ‖ξ‖| * |‖ξ'‖ + ‖ξ‖|) := by
            rw [e2, abs_mul, abs_mul, abs_of_pos hA0]
        _ ≤ Aflat * (‖ξ - ξ'‖ * (2 * R)) := by
            refine mul_le_mul_of_nonneg_left
                (mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)) hA0.le
            · exact (abs_norm_sub_norm_le ξ' ξ).trans_eq (norm_sub_rev ξ' ξ)
            · rw [abs_of_nonneg (by positivity)]; linarith
        _ = Aflat * (2 * R) * ‖ξ - ξ'‖ := by ring
    have hT1 : |x - x'| / y ≤ (R * ‖ξ - ξ'‖ + R * ‖G - G'‖) / c ^ 2 :=
      div_le_div₀ (by positivity) h1 hc2 hyc
    have hT2 : |x'| * |y' - y| / (y * y') ≤ (R * R) * (Aflat * (2 * R) * ‖ξ - ξ'‖) /
        (c ^ 2 * Aflat * c ^ 2) :=
      div_le_div₀ (by positivity) (mul_le_mul hx'b h2 (abs_nonneg _) (mul_nonneg hR hR))
        (by positivity)
        (by rw [show c ^ 2 * Aflat * c ^ 2 = (c ^ 2 * Aflat) * c ^ 2 by ring]
            exact mul_le_mul hyA hy'c hc2.le hy0.le)
    have hT2' : (R * R) * (Aflat * (2 * R) * ‖ξ - ξ'‖) / (c ^ 2 * Aflat * c ^ 2)
        = 2 * R ^ 3 / c ^ 4 * ‖ξ - ξ'‖ := by
      field_simp
    have hT1' : (R * ‖ξ - ξ'‖ + R * ‖G - G'‖) / c ^ 2 = R / c ^ 2 * ‖ξ - ξ'‖ +
        R / c ^ 2 * ‖G - G'‖ := by
      field_simp
    rw [haf, haf', hdiff]
    have hdξ := norm_nonneg (ξ - ξ')
    have hdG := norm_nonneg (G - G')
    calc |(x - x') / y + x' * (y' - y) / (y * y')|
        ≤ |(x - x') / y| + |x' * (y' - y) / (y * y')| := abs_add_le _ _
      _ = |x - x'| / y + |x'| * |y' - y| / (y * y') := by
          simp only [abs_div, abs_mul, abs_of_pos hy0, abs_of_pos hy'0]
      _ ≤ R / c ^ 2 * ‖ξ - ξ'‖ + R / c ^ 2 * ‖G - G'‖ + 2 * R ^ 3 / c ^ 4 * ‖ξ - ξ'‖ := by
          rw [← hT1', ← hT2']; exact add_le_add hT1 hT2
      _ ≤ (R ^ 2 / c ^ 2 + (R / c ^ 2 + R / c ^ 2 + 2 * R ^ 3 / c ^ 4)) *
          (‖ξ - ξ'‖ + ‖G - G'‖) := by
          nlinarith [mul_nonneg hr0 hdξ, mul_nonneg hr0 hdG, mul_nonneg hp0 hdG, mul_nonneg hp0 hdξ,
            mul_nonneg hq0 hdG]

/-- `‖Y₁ Z₁ - Y₂ Z₂‖ ≤ ‖Y₁‖ ‖Z₁ - Z₂‖ + ‖Y₁ - Y₂‖ ‖Z₂‖`. -/
theorem comp_sub_comp_le (Y₁ Y₂ Z₁ Z₂ : R2 →L[ℝ] R2) :
    ‖Y₁ * Z₁ - Y₂ * Z₂‖ ≤ ‖Y₁‖ * ‖Z₁ - Z₂‖ + ‖Y₁ - Y₂‖ * ‖Z₂‖ := by
  calc ‖Y₁ * Z₁ - Y₂ * Z₂‖ = ‖Y₁ * (Z₁ - Z₂) + (Y₁ - Y₂) * Z₂‖ := by
        congr 1; simp only [mul_sub, sub_mul]; abel
    _ ≤ ‖Y₁ * (Z₁ - Z₂)‖ + ‖(Y₁ - Y₂) * Z₂‖ := norm_add_le _ _
    _ ≤ ‖Y₁‖ * ‖Z₁ - Z₂‖ + ‖Y₁ - Y₂‖ * ‖Z₂‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)

/-- For invertible maps with inverses bounded by `γ`, `‖Y₁⁻¹ - Y₂⁻¹‖ ≤ γ^2 ‖Y₁ - Y₂‖`. -/
theorem inverse_sub_le (Y₁ Y₂ : R2 →L[ℝ] R2) (γ : ℝ) (hY₁ : IsUnit Y₁) (hY₂ : IsUnit Y₂)
    (h₁ : ‖Ring.inverse Y₁‖ ≤ γ) (h₂ : ‖Ring.inverse Y₂‖ ≤ γ) :
    ‖Ring.inverse Y₁ - Ring.inverse Y₂‖ ≤ γ ^ 2 * ‖Y₁ - Y₂‖ := by
  have hγ : 0 ≤ γ := (norm_nonneg _).trans h₁
  obtain ⟨u₁, rfl⟩ := hY₁
  obtain ⟨u₂, rfl⟩ := hY₂
  rw [Ring.inverse_unit] at h₁ h₂
  rw [Ring.inverse_unit, Ring.inverse_unit]
  have hid : ((↑u₁⁻¹ : R2 →L[ℝ] R2) - ↑u₂⁻¹) = ↑u₁⁻¹ * ((↑u₂ : R2 →L[ℝ] R2) - ↑u₁) * ↑u₂⁻¹ := by
    rw [mul_sub, sub_mul, Units.mul_inv_cancel_right, Units.inv_mul, one_mul]
  calc ‖(↑u₁⁻¹ : R2 →L[ℝ] R2) - ↑u₂⁻¹‖ =
        ‖(↑u₁⁻¹ : R2 →L[ℝ] R2) * ((↑u₂ : R2 →L[ℝ] R2) - ↑u₁) * ↑u₂⁻¹‖ := by
        rw [hid]
    _ ≤ ‖(↑u₁⁻¹ : R2 →L[ℝ] R2)‖ * ‖(↑u₂ : R2 →L[ℝ] R2) - ↑u₁‖ * ‖(↑u₂⁻¹ : R2 →L[ℝ] R2)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ γ * ‖(↑u₂ : R2 →L[ℝ] R2) - ↑u₁‖ * γ := by gcongr
    _ = γ ^ 2 * ‖(↑u₁ : R2 →L[ℝ] R2) - ↑u₂‖ := by rw [norm_sub_rev]; ring

/-- Inversion is continuous on the invertible linear maps of the plane. -/
theorem inverse_continuousOn :
    ContinuousOn (Ring.inverse : (R2 →L[ℝ] R2) → (R2 →L[ℝ] R2)) {Y | IsUnit Y} := by
  intro Y hY
  obtain ⟨u, rfl⟩ := hY
  exact (NormedRing.inverse_continuousAt u).continuousWithinAt

/-- A map within `1 / (2γ)` of an invertible `Y₀` with `‖Y₀⁻¹‖ ≤ γ` is invertible with inverse
bounded by `2γ`. -/
theorem inverse_of_near (Y₀ Y : R2 →L[ℝ] R2) (γ : ℝ) (hγ : 0 < γ) (hY₀ : IsUnit Y₀)
    (h₀ : ‖Ring.inverse Y₀‖ ≤ γ) (hnear : ‖Y - Y₀‖ ≤ 1 / (2 * γ)) :
    IsUnit Y ∧ ‖Ring.inverse Y‖ ≤ 2 * γ := by
  obtain ⟨u₀, rfl⟩ := hY₀
  rw [Ring.inverse_unit] at h₀
  have hpos : 0 < ‖((u₀⁻¹ : (R2 →L[ℝ] R2)ˣ) : R2 →L[ℝ] R2)‖ := Units.norm_pos u₀⁻¹
  have hlt : ‖Y - ↑u₀‖ < ‖((u₀⁻¹ : (R2 →L[ℝ] R2)ˣ) : R2 →L[ℝ] R2)‖⁻¹ := by
    calc ‖Y - ↑u₀‖ ≤ 1 / (2 * γ) := hnear
      _ < 1 / γ := one_div_lt_one_div_of_lt hγ (by linarith)
      _ ≤ ‖((u₀⁻¹ : (R2 →L[ℝ] R2)ˣ) : R2 →L[ℝ] R2)‖⁻¹ := by rw [one_div]; exact inv_anti₀ hpos h₀
  set u := u₀.ofNearby Y hlt
  have huY : (u : R2 →L[ℝ] R2) = Y := rfl
  refine ⟨huY ▸ u.isUnit, ?_⟩
  rw [← huY, Ring.inverse_unit]
  have hid : ((u⁻¹ : (R2 →L[ℝ] R2)ˣ) : R2 →L[ℝ] R2)
      = ↑u₀⁻¹ + ↑u⁻¹ * ((↑u₀ : R2 →L[ℝ] R2) - ↑u) * ↑u₀⁻¹ := by
    rw [mul_sub, sub_mul, Units.mul_inv_cancel_right, Units.inv_mul, one_mul]; abel
  have h1 : ‖(↑u₀ : R2 →L[ℝ] R2) - ↑u‖ ≤ 1 / (2 * γ) := by rw [huY, norm_sub_rev]; exact hnear
  have hn : ‖((u⁻¹ : (R2 →L[ℝ] R2)ˣ) : R2 →L[ℝ] R2)‖
      ≤ γ + ‖((u⁻¹ : (R2 →L[ℝ] R2)ˣ) : R2 →L[ℝ] R2)‖ * (1 / (2 * γ)) * γ := by
    calc ‖((u⁻¹ : (R2 →L[ℝ] R2)ˣ) : R2 →L[ℝ] R2)‖
        = ‖(↑u₀⁻¹ : R2 →L[ℝ] R2) + ↑u⁻¹ * ((↑u₀ : R2 →L[ℝ] R2) - ↑u) * ↑u₀⁻¹‖ := congrArg _ hid
      _ ≤ ‖(↑u₀⁻¹ : R2 →L[ℝ] R2)‖ + ‖(↑u⁻¹ : R2 →L[ℝ] R2) * ((↑u₀ : R2 →L[ℝ] R2) - ↑u) * ↑u₀⁻¹‖ :=
          norm_add_le _ _
      _ ≤ ‖(↑u₀⁻¹ : R2 →L[ℝ] R2)‖
            + ‖(↑u⁻¹ : R2 →L[ℝ] R2)‖ * ‖(↑u₀ : R2 →L[ℝ] R2) - ↑u‖ * ‖(↑u₀⁻¹ : R2 →L[ℝ] R2)‖ :=
          add_le_add le_rfl ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
      _ ≤ γ + ‖((u⁻¹ : (R2 →L[ℝ] R2)ˣ) : R2 →L[ℝ] R2)‖ * (1 / (2 * γ)) * γ :=
          add_le_add h₀ (mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h₀
            (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (div_nonneg zero_le_one (by linarith))))
  have he : ‖((u⁻¹ : (R2 →L[ℝ] R2)ˣ) : R2 →L[ℝ] R2)‖ * (1 / (2 * γ)) * γ
      = ‖((u⁻¹ : (R2 →L[ℝ] R2)ˣ) : R2 →L[ℝ] R2)‖ / 2 := by
    field_simp
  rw [he] at hn
  linarith

end Evolution
end BoussinesqBlowup
