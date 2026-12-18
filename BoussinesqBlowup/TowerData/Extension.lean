/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic

public import BoussinesqBlowup.TowerData.State
public import BoussinesqBlowup.TowerData.Increments
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Rat.Cast.OfScientific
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
# Jacobian bounds from the strain

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `entry`: The entry `(i, j)` of a linear map of the plane.
* `infNorm2`: The maximal row sum of a `2 × 2` matrix.
* `opNorm_le_entries`: The operator norm of a `2 × 2` matrix is at most the sum of the absolute
  values of its entries, and at most twice its maximal row sum.
* `parent_covector_transport_dev_aux`: The covector `ζ` transported by `D` from `ξ (t₀)` stays
  within `0.0022 Z` of the parent's wave vector `ξ` whenever `‖ζ‖ ≤ Z`, provided the parent's own
  gradient is a single shear up to an error `Eown` with small integral and the parent's wave vector
  changes length little.
* `parent_covector_transport_close_aux`: A covector within `0.0022` of a wave vector whose length
  changes by the factors `cW ≤ 1.1312` and `cM ≤ 1.000002` changes length by at most `1.16`, in two
  forms.
-/

public section

noncomputable section
open Real Set MeasureTheory

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- The entry `(i, j)` of a linear map of the plane. -/
@[expose] def entry (A : R2 →L[ℝ] R2) (i j : Fin 2) : ℝ := A (e j) i

/-- The maximal row sum of a `2 × 2` matrix. -/
@[expose] def infNorm2 (A : R2 →L[ℝ] R2) : ℝ :=
  max (|entry A 0 0| + |entry A 0 1|) (|entry A 1 0| + |entry A 1 1|)

/-- The operator norm of a `2 × 2` matrix is at most the sum of the absolute values of its entries,
and at most twice its maximal row sum. -/
theorem opNorm_le_entries (A : R2 →L[ℝ] R2) :
    ‖A‖ ≤ |entry A 0 0| + |entry A 0 1| + |entry A 1 0| + |entry A 1 1| ∧ ‖A‖ ≤ 2 * infNorm2 A := by
  have h1 : ‖A‖ ≤ |entry A 0 0| + |entry A 0 1| + |entry A 1 0| + |entry A 1 1| := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    have hx0 := abs_apply_le_norm x 0
    have hx1 := abs_apply_le_norm x 1
    have hc : ∀ i : Fin 2, |A x i| ≤ (|entry A i 0| + |entry A i 1|) * ‖x‖ := by
      intro i
      rw [clm_apply_eq_coord A x i]
      unfold entry
      calc |x 0 * A (e 0) i + x 1 * A (e 1) i|
          ≤ |x 0 * A (e 0) i| + |x 1 * A (e 1) i| := abs_add_le _ _
        _ = |A (e 0) i| * |x 0| + |A (e 1) i| * |x 1| := by rw [abs_mul, abs_mul]; ring
        _ ≤ |A (e 0) i| * ‖x‖ + |A (e 1) i| * ‖x‖ := by gcongr
        _ = (|A (e 0) i| + |A (e 1) i|) * ‖x‖ := by ring
    calc ‖A x‖ ≤ |A x 0| + |A x 1| := norm_le_abs_add_abs _
      _ ≤ (|entry A 0 0| + |entry A 0 1|) * ‖x‖ + (|entry A 1 0| + |entry A 1 1|) * ‖x‖ :=
          add_le_add (hc 0) (hc 1)
      _ = (|entry A 0 0| + |entry A 0 1| + |entry A 1 0| + |entry A 1 1|) * ‖x‖ := by ring
  refine ⟨h1, le_trans h1 ?_⟩
  unfold infNorm2
  have ha := le_max_left (|entry A 0 0| + |entry A 0 1|) (|entry A 1 0| + |entry A 1 1|)
  have hb := le_max_right (|entry A 0 0| + |entry A 0 1|) (|entry A 1 0| + |entry A 1 1|)
  linarith

namespace TowerData

variable {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)

/-- The numerical step of `parent_covector_transport_dev_aux`: if `IE (2 + 3 (ΛD + ΛΩ)) ≤ 2e-3` and
the window constants are at most `1.1312` and `1.000002`, the accumulated deviation is at most
`0.0022`. -/
private theorem parent_covector_transport_kappa_aux (IE ΛD ΛΩ e1 e2 : ℝ) (hIE0 : 0 ≤ IE)
    (hΛD0 : 0 ≤ ΛD)
    (hΛΩ0 : 0 ≤ ΛΩ) (he1l : 1 ≤ e1) (he1 : e1 ≤ 1.1312) (he2 : e2 ≤ 1.000002)
    (hEint : IE * (2 + 3 * (ΛD + ΛΩ)) ≤ 2e-3) :
    IE * (e1 * e2 * ΛΩ + e1 + 2 * (e2 * e1) * (ΛD + (1 / 2) * ΛΩ + IE) + e2) ≤ 0.0022 := by
  have he12 : e1 * e2 ≤ 1.1313 := by nlinarith
  have hm1 : 0 ≤ IE * ΛD := mul_nonneg hIE0 hΛD0
  have hm2 : 0 ≤ IE * ΛΩ := mul_nonneg hIE0 hΛΩ0
  have t1 : (IE * ΛΩ) * (e1 * e2) ≤ (IE * ΛΩ) * 1.1313 := mul_le_mul_of_nonneg_left he12 hm2
  have t2 : IE * e1 ≤ IE * 1.1312 := mul_le_mul_of_nonneg_left he1 hIE0
  have t3 : (IE * (ΛD + (1 / 2) * ΛΩ + IE)) * (e2 * e1) ≤
      (IE * (ΛD + (1 / 2) * ΛΩ + IE)) * 1.1313 := by
    have h0 : 0 ≤ IE * (ΛD + (1 / 2) * ΛΩ + IE) := by positivity
    have : e2 * e1 ≤ 1.1313 := by linarith [mul_comm e1 e2]
    exact mul_le_mul_of_nonneg_left this h0
  have t4 : IE * e2 ≤ IE * 1.000002 := mul_le_mul_of_nonneg_left he2 hIE0
  have esplit : IE * (e1 * e2 * ΛΩ + e1 + 2 * (e2 * e1) * (ΛD + (1 / 2) * ΛΩ + IE) + e2) =
      (IE * ΛΩ) * (e1 * e2) + IE * e1 +
        2 * ((IE * (ΛD + (1 / 2) * ΛΩ + IE)) * (e2 * e1)) + IE * e2 := by
    linarith
  rw [esplit]
  have hm4 : IE * IE ≤ 1e-3 * IE := by nlinarith
  nlinarith

/-- A nonnegative continuous function integrates to less over a subinterval of `[t₀, τ']`. -/
private theorem integral_le_of_subinterval_aux (t₀ τ' : ℝ) (hτ : t₀ ≤ τ') (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc t₀ τ')) (hf0 : ∀ u ∈ Icc t₀ τ', 0 ≤ f u) :
    ∀ a ∈ Icc t₀ τ', ∀ b ∈ Icc t₀ τ', a ≤ b → (∫ u in a..b, f u) ≤ ∫ u in t₀..τ', f u := by
  intro a ha b hb hab
  exact intervalIntegral.integral_mono_interval ha.1 hab hb.2
    ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono (fun u hu ↦ hf0 u ⟨hu.1.le, hu.2⟩))
    (hf.intervalIntegrable_of_Icc hτ)

/-- In a strain setting, `τ ↦ Φ' τ u c` is continuous on the window for every `u` and `c`. -/
private theorem flow_apply_continuousOn_aux (B : ℝ → (R2 →L[ℝ] R2))
    (Φ' : ℝ → ℝ → (R2 →L[ℝ] R2)) (ξ : ℝ → R2) (t₀ τ' : ℝ)
    (hsetξ : Tower.StrainSetting B Φ' ξ t₀ τ') :
    ∀ u ∈ Icc t₀ τ', ∀ c : R2, ContinuousOn (fun τ ↦ Φ' τ u c) (Icc t₀ τ') := by
  intro u hu c τ hτ
  exact ((hsetξ.flow.eqn u hu τ hτ).clm_apply
    (hasDerivWithinAt_const τ (Icc t₀ τ') c)).continuousWithinAt

/-- The strain of `B` along a unit vector `v` is at most `‖B‖`. -/
private theorem symPart_perp_abs_le_opNorm_aux (B : R2 →L[ℝ] R2) (v : R2) (hv : ‖v‖ = 1) :
    |Tower.symPart B v (Layer.perp v)| ≤ ‖B‖ := by
  have hp : ‖Layer.perp v‖ = 1 := by rw [Tower.frame2D_facts_aux_norm_perp, hv]
  unfold Tower.symPart
  have e1 : |inner ℝ (B v) (Layer.perp v)| ≤ ‖B‖ := by
    calc |inner ℝ (B v) (Layer.perp v)| ≤ ‖B v‖ * ‖Layer.perp v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖B‖ * ‖v‖ * ‖Layer.perp v‖ := mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg _)
      _ = ‖B‖ := by rw [hv, hp, mul_one, mul_one]
  have e2 : |inner ℝ v (B (Layer.perp v))| ≤ ‖B‖ := by
    calc |inner ℝ v (B (Layer.perp v))| ≤ ‖v‖ * ‖B (Layer.perp v)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖B‖ * ‖Layer.perp v‖) :=
        mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
      _ = ‖B‖ := by rw [hv, hp, one_mul, mul_one]
  rw [abs_div, abs_two]
  have := abs_add_le (inner ℝ (B v) (Layer.perp v)) (inner ℝ v (B (Layer.perp v)))
  linarith

/-- If `N` is the shear `Ω v ⊗ v^⊥` up to an error of norm at most `E` and `‖v‖ = 1`, the strain of
`D - N` along `v` is at most `‖D‖ + |Ω| / 2 + E`. -/
private theorem symPart_sub_shear_abs_le_aux (D N : R2 →L[ℝ] R2) (Ω E : ℝ) (v : R2)
    (hv : ‖v‖ = 1)
    (hE : ‖N - Ω • ContinuousLinearMap.smulRight (innerSL ℝ v) (Layer.perp v)‖ ≤ E) :
    |Tower.symPart (D - N) v (Layer.perp v)| ≤ ‖D‖ + (1 / 2) * |Ω| + E := by
  set P := ContinuousLinearMap.smulRight (innerSL ℝ v) (Layer.perp v)
  have hdec : D - N = D + ((-Ω) • P + (-(N - Ω • P))) := by
    rw [neg_smul]
    abel
  rw [hdec, Tower.strain_rate_sym_add_aux, Tower.strain_rate_sym_add_aux,
    Tower.strain_rate_sym_smul_aux]
  have h1 := symPart_perp_abs_le_opNorm_aux D v hv
  have h2 := Tower.strain_rate_sym_term_aux v v hv hv
  have h3 := symPart_perp_abs_le_opNorm_aux (-(N - Ω • P)) v hv
  rw [norm_neg] at h3
  have h4 : |(-Ω) * Tower.symPart P v (Layer.perp v)| ≤ (1 / 2) * |Ω| := by
    rw [abs_mul, abs_neg]
    exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq (by ring)
  have h5 := abs_add_le (Tower.symPart D v (Layer.perp v))
    ((-Ω) * Tower.symPart P v (Layer.perp v) + Tower.symPart (-(N - Ω • P)) v (Layer.perp v))
  have h6 := abs_add_le ((-Ω) * Tower.symPart P v (Layer.perp v))
    (Tower.symPart (-(N - Ω • P)) v (Layer.perp v))
  linarith

/-- The integrated shear `K` between `τ ≤ u` in the window is at most `2 cM cW ∫ b` when the strain
of `B` along `ξ` is at most `b ≥ 0`, and `ξ` grows by at most `cW` and shrinks by at most `cM`. -/
private theorem strainK_abs_le_aux (t₀ τ' : ℝ) (hτ : t₀ ≤ τ') (B : ℝ → (R2 →L[ℝ] R2))
    (ξ : ℝ → R2) (b : ℝ → ℝ) (cW cM : ℝ) (hE1pos : 0 < cW) (hE2pos : 0 < cM)
    (hB : ContinuousOn B (Icc t₀ τ')) (hξc : ContinuousOn ξ (Icc t₀ τ'))
    (hxi : ∀ u ∈ Icc t₀ τ', ξ u ≠ 0)
    (hwin : ∀ s ∈ Icc t₀ τ', ∀ u ∈ Icc t₀ τ', ‖ξ u‖ ≤ cW * ‖ξ s‖)
    (hmono : ∀ s ∈ Icc t₀ τ', ∀ u ∈ Icc t₀ τ', s ≤ u → ‖ξ s‖ ≤ cM * ‖ξ u‖)
    (hbndc : ContinuousOn b (Icc t₀ τ')) (hbnd0 : ∀ σ ∈ Icc t₀ τ', 0 ≤ b σ)
    (hSD' : ∀ σ ∈ Icc t₀ τ', |Tower.symPart (B σ) (Tower.unitVec (ξ σ))
      (Layer.perp (Tower.unitVec (ξ σ)))| ≤ b σ) :
    ∀ τ ∈ Icc t₀ τ', ∀ u ∈ Icc t₀ τ', τ ≤ u →
      |Tower.strainK B ξ τ u| ≤ 2 * (cM * cW) * ∫ σ in t₀..τ', b σ := by
  set J : Set ℝ := Icc t₀ τ'
  intro τ hτJ u hu hτu
  have hsub : Icc τ u ⊆ J := Icc_subset_Icc hτJ.1 hu.2
  have hFc := Tower.continuousOn_strainK_integrand B ξ J hB hξc hxi
  have hFi : IntervalIntegrable
      (fun σ ↦ Tower.symPart (B σ) (Tower.unitVec (ξ σ))
        (Layer.perp (Tower.unitVec (ξ σ))) / ‖ξ σ‖ ^ 2)
      MeasureTheory.volume τ u := (hFc.mono hsub).intervalIntegrable_of_Icc hτu
  have hbi : IntervalIntegrable (fun σ ↦ 2 * (cM * cW) * b σ) MeasureTheory.volume τ u :=
    ((continuousOn_const.mul hbndc).mono hsub).intervalIntegrable_of_Icc hτu
  have hpt : ∀ σ ∈ Icc τ u,
      2 * ‖ξ τ‖ * ‖ξ u‖ * |Tower.symPart (B σ) (Tower.unitVec (ξ σ))
        (Layer.perp (Tower.unitVec (ξ σ))) / ‖ξ σ‖ ^ 2| ≤ 2 * (cM * cW) * b σ := by
    intro σ hσ
    have hσJ : σ ∈ J := hsub hσ
    have hξσ : 0 < ‖ξ σ‖ := norm_pos_iff.mpr (hxi σ hσJ)
    have hw1 : ‖ξ τ‖ ≤ cM * ‖ξ σ‖ := hmono τ hτJ σ hσJ hσ.1
    have hw2 : ‖ξ u‖ ≤ cW * ‖ξ σ‖ := hwin σ hσJ u hu
    have hwt : ‖ξ τ‖ * ‖ξ u‖ / ‖ξ σ‖ ^ 2 ≤ cM * cW := by
      rw [div_le_iff₀ (by positivity)]
      calc ‖ξ τ‖ * ‖ξ u‖ ≤ (cM * ‖ξ σ‖) * (cW * ‖ξ σ‖) :=
            mul_le_mul hw1 hw2 (norm_nonneg _) (by positivity)
        _ = cM * cW * ‖ξ σ‖ ^ 2 := by ring
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖ξ σ‖ ^ 2)]
    calc 2 * ‖ξ τ‖ * ‖ξ u‖ * (|Tower.symPart (B σ) (Tower.unitVec (ξ σ))
        (Layer.perp (Tower.unitVec (ξ σ)))| / ‖ξ σ‖ ^ 2)
        = 2 * (‖ξ τ‖ * ‖ξ u‖ / ‖ξ σ‖ ^ 2) * |Tower.symPart (B σ) (Tower.unitVec (ξ σ))
          (Layer.perp (Tower.unitVec (ξ σ)))| := by
          ring
      _ ≤ 2 * (cM * cW) * b σ := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hwt (by norm_num))
              (hSD' σ hσJ) (abs_nonneg _)
          positivity
  unfold Tower.strainK
  calc |(-2) * ‖ξ τ‖ * ‖ξ u‖ *
        ∫ σ in τ..u, Tower.symPart (B σ) (Tower.unitVec (ξ σ))
          (Layer.perp (Tower.unitVec (ξ σ))) / ‖ξ σ‖ ^ 2|
      = 2 * ‖ξ τ‖ * ‖ξ u‖ *
        |∫ σ in τ..u, Tower.symPart (B σ) (Tower.unitVec (ξ σ))
          (Layer.perp (Tower.unitVec (ξ σ))) /
          ‖ξ σ‖ ^ 2| := by
        norm_num
    _ ≤ 2 * ‖ξ τ‖ * ‖ξ u‖ *
        ∫ σ in τ..u, |Tower.symPart (B σ) (Tower.unitVec (ξ σ))
          (Layer.perp (Tower.unitVec (ξ σ))) / ‖ξ σ‖ ^ 2| :=
        mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hτu)
          (by positivity)
    _ = ∫ σ in τ..u, 2 * ‖ξ τ‖ * ‖ξ u‖ *
        |Tower.symPart (B σ) (Tower.unitVec (ξ σ)) (Layer.perp (Tower.unitVec (ξ σ))) /
            ‖ξ σ‖ ^ 2| := by
        norm_num
    _ ≤ ∫ σ in τ..u, 2 * (cM * cW) * b σ :=
        intervalIntegral.integral_mono_on hτu (hFi.abs.const_mul _) hbi hpt
    _ = 2 * (cM * cW) * ∫ σ in τ..u, b σ := by norm_num
    _ ≤ 2 * (cM * cW) * ∫ σ in t₀..τ', b σ :=
        mul_le_mul_of_nonneg_left
          (integral_le_of_subinterval_aux t₀ τ' hτ b hbndc hbnd0 τ hτJ u hu hτu) (by positivity)

/-- In the strain setting the flow from `u` back to `τ ≤ u` maps `ξ̂^⊥ (u)` to `G⁻¹ ξ̂^⊥ (τ)` and
`ξ̂ (u)` to `G ξ̂ (τ) + K ξ̂^⊥ (τ)`, with `G = stretchG ξ τ u` and `K = strainK B ξ τ u`. -/
private theorem flow_apply_unitVec_frame_back_aux (B : ℝ → (R2 →L[ℝ] R2))
    (Φ' : ℝ → ℝ → (R2 →L[ℝ] R2)) (ξ : ℝ → R2) (t₀ τ' : ℝ)
    (hsetξ : Tower.StrainSetting B Φ' ξ t₀ τ') :
    ∀ τ ∈ Icc t₀ τ', ∀ u ∈ Icc t₀ τ', τ ≤ u →
      Φ' τ u (Layer.perp (Tower.unitVec (ξ u))) =
        (Tower.stretchG ξ τ u)⁻¹ • Layer.perp (Tower.unitVec (ξ τ)) ∧
      Φ' τ u (Tower.unitVec (ξ u)) = Tower.stretchG ξ τ u • Tower.unitVec (ξ τ) +
        Tower.strainK B ξ τ u • Layer.perp (Tower.unitVec (ξ τ)) := by
  intro τ hτJ u hu hτu
  obtain ⟨hi, hii⟩ := Tower.flow_apply_unitVec_frame B Φ' ξ t₀ τ' hsetξ τ hτJ u hu hτu
  have hG : 0 < Tower.stretchG ξ τ u := by
    unfold Tower.stretchG
    exact div_pos (norm_pos_iff.mpr (hsetξ.ne u hu)) (norm_pos_iff.mpr (hsetξ.ne τ hτJ))
  have hG0 : Tower.stretchG ξ τ u ≠ 0 := hG.ne'
  have hinv := Layer.linPropagator_inv B t₀ τ' hsetξ.cont Φ' hsetξ.flow u hu τ hτJ
  have e1 : Φ' τ u (Φ' u τ (Layer.perp (Tower.unitVec (ξ τ)))) =
      Layer.perp (Tower.unitVec (ξ τ)) := by
    rw [← ContinuousLinearMap.comp_apply, hinv, ContinuousLinearMap.id_apply]
  have e2 : Φ' τ u (Φ' u τ (Tower.unitVec (ξ τ))) = Tower.unitVec (ξ τ) := by
    rw [← ContinuousLinearMap.comp_apply, hinv, ContinuousLinearMap.id_apply]
  rw [hi, map_smul] at e1
  have hTp : Φ' τ u (Layer.perp (Tower.unitVec (ξ u))) =
      (Tower.stretchG ξ τ u)⁻¹ • Layer.perp (Tower.unitVec (ξ τ)) := by
    calc Φ' τ u (Layer.perp (Tower.unitVec (ξ u)))
        = (Tower.stretchG ξ τ u)⁻¹ •
          (Tower.stretchG ξ τ u • Φ' τ u (Layer.perp (Tower.unitVec (ξ u)))) := by
          rw [smul_smul, inv_mul_cancel₀ hG0, one_smul]
      _ = (Tower.stretchG ξ τ u)⁻¹ • Layer.perp (Tower.unitVec (ξ τ)) := by rw [e1]
  rw [hii, map_sub, map_smul, map_smul, hTp] at e2
  have e3 : (Tower.stretchG ξ τ u)⁻¹ • Φ' τ u (Tower.unitVec (ξ u)) =
      Tower.unitVec (ξ τ) + Tower.strainK B ξ τ u •
        ((Tower.stretchG ξ τ u)⁻¹ • Layer.perp (Tower.unitVec (ξ τ))) :=
    sub_eq_iff_eq_add.mp e2
  refine ⟨hTp, ?_⟩
  have h4 : Φ' τ u (Tower.unitVec (ξ u)) =
      Tower.stretchG ξ τ u • ((Tower.stretchG ξ τ u)⁻¹ • Φ' τ u (Tower.unitVec (ξ u))) := by
    rw [smul_smul, mul_inv_cancel₀ hG0, one_smul]
  rw [h4, e3, smul_add, smul_smul, smul_smul,
    show Tower.stretchG ξ τ u * Tower.strainK B ξ τ u * (Tower.stretchG ξ τ u)⁻¹ =
      Tower.strainK B ξ τ u from by field_simp]

/-- A covector `ζ` dual-transported by `D` from `ξ (t₀)`, with `ξ` dual-transported by `D - Nf`,
satisfies `⟪c, ζ u⟫ = ⟪ξ u, c⟫ - ∫_{t₀}^u ⟪Nf τ (Φ' τ u c), ζ τ⟫`. -/
private theorem dual_transport_inner_aux (t₀ τ' : ℝ) (D Nf : ℝ → (R2 →L[ℝ] R2))
    (Φ' : ℝ → ℝ → (R2 →L[ℝ] R2)) (ξ ζ : ℝ → R2) (hDu : ContinuousOn Nf (Icc t₀ τ'))
    (hsetξ : Tower.StrainSetting (fun u ↦ D u - Nf u) Φ' ξ t₀ τ')
    (hζdual : Tower.IsDualTransported D (Icc t₀ τ') ζ) (hζ0 : ζ t₀ = ξ t₀) :
    ∀ u ∈ Icc t₀ τ', ∀ c : R2,
      inner ℝ c (ζ u) = inner ℝ (ξ u) c - ∫ τ in t₀..u, inner ℝ (Nf τ (Φ' τ u c)) (ζ τ) := by
  set J : Set ℝ := Icc t₀ τ'
  intro u hu c
  have ht₀J : t₀ ∈ J := left_mem_Icc.mpr (hu.1.trans hu.2)
  have hζc : ContinuousOn ζ J := fun u hu ↦ (hζdual u hu).continuousWithinAt
  have hderiv : ∀ τ ∈ J, HasDerivWithinAt (fun τ ↦ inner ℝ (Φ' τ u c) (ζ τ))
      (-(inner ℝ (Nf τ (Φ' τ u c)) (ζ τ))) J τ := by
    intro τ hτ
    have h1 : HasDerivWithinAt (fun τ ↦ Φ' τ u c) ((D τ - Nf τ) (Φ' τ u c)) J τ := by
      have := (hsetξ.flow.eqn u hu τ hτ).clm_apply (hasDerivWithinAt_const τ J c)
      simpa using this
    have h2 := h1.inner ℝ (hζdual τ hτ)
    refine h2.congr_deriv ?_
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
    change -(inner ℝ (D τ ((Φ' τ u) c)) (ζ τ)) + inner ℝ ((D τ - Nf τ) ((Φ' τ u) c)) (ζ τ) =
      -(inner ℝ (Nf τ ((Φ' τ u) c)) (ζ τ))
    rw [sub_apply, inner_sub_left]
    ring
  have hsub : Icc t₀ u ⊆ J := Icc_subset_Icc le_rfl hu.2
  have hcont_h : ContinuousOn (fun τ ↦ inner ℝ (Φ' τ u c) (ζ τ)) (Icc t₀ u) :=
    fun τ hτ ↦ ((hderiv τ (hsub hτ)).continuousWithinAt).mono hsub
  have hIc : ContinuousOn (fun τ ↦ inner ℝ (Nf τ (Φ' τ u c)) (ζ τ)) J :=
    (hDu.clm_apply (flow_apply_continuousOn_aux _ Φ' ξ t₀ τ' hsetξ u hu c)).inner hζc
  have hint : IntervalIntegrable (fun τ ↦ -(inner ℝ (Nf τ (Φ' τ u c)) (ζ τ)))
      MeasureTheory.volume t₀ u := (hIc.neg.mono hsub).intervalIntegrable_of_Icc hu.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 hcont_h
    (fun τ hτ ↦ (hderiv τ (hsub (Ioo_subset_Icc_self hτ))).hasDerivAt
      (Icc_mem_nhds hτ.1 (lt_of_lt_of_le hτ.2 hu.2))) hint
  rw [intervalIntegral.integral_neg] at hftc
  have hu0 : inner ℝ (Φ' u u c) (ζ u) = inner ℝ c (ζ u) := by
    rw [hsetξ.flow.init u hu, ContinuousLinearMap.id_apply]
  have ht0 : inner ℝ (Φ' t₀ u c) (ζ t₀) = inner ℝ (ξ u) c := by
    rw [hζ0, real_inner_comm, Tower.inner_flow_eq _ Φ' ξ t₀ τ' hsetξ u hu t₀ ht₀J c]
  rw [hu0, ht0] at hftc
  linarith

/-- `|⟪A v, z⟫| ≤ a Z` for a unit vector `v`, `‖A‖ ≤ a` and `‖z‖ ≤ Z`. -/
private theorem abs_inner_apply_unit_le_aux (A : R2 →L[ℝ] R2) (v z : R2) (a Z : ℝ)
    (hv : ‖v‖ = 1) (hA : ‖A‖ ≤ a) (hz : ‖z‖ ≤ Z) (ha : 0 ≤ a) : |inner ℝ (A v) z| ≤ a * Z := by
  calc |inner ℝ (A v) z| ≤ ‖A v‖ * ‖z‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖A‖ * ‖v‖) * ‖z‖ := mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
    _ ≤ a * Z := by
        rw [hv, mul_one]
        exact mul_le_mul hA hz (norm_nonneg _) ha

/-- `|G (Ω p + q) + K r| ≤ cW (|Ω| A + B) + Kst B` when `0 < G ≤ cW`, `|K| ≤ Kst`, `|p| ≤ A`,
`|q| ≤ B` and `|r| ≤ B`. -/
private theorem abs_frame_combo_le_aux (G K Ω p q r cW Kst A B : ℝ) (hG : 0 < G) (hGle : G ≤ cW)
    (hK : |K| ≤ Kst) (hp : |p| ≤ A) (hq : |q| ≤ B) (hr : |r| ≤ B) :
    |G * (Ω * p + q) + K * r| ≤ cW * (|Ω| * A + B) + Kst * B := by
  have hsum : |Ω * p + q| ≤ |Ω| * A + B := by
    calc |Ω * p + q| ≤ |Ω * p| + |q| := abs_add_le _ _
      _ ≤ |Ω| * A + B := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hp (abs_nonneg _)) hq
  calc |G * (Ω * p + q) + K * r| ≤ |G * (Ω * p + q)| + |K * r| := abs_add_le _ _
    _ = G * |Ω * p + q| + |K| * |r| := by rw [abs_mul, abs_mul, abs_of_pos hG]
    _ ≤ cW * (|Ω| * A + B) + Kst * B :=
        add_le_add (mul_le_mul hGle hsum (abs_nonneg _) (hG.le.trans hGle))
          (mul_le_mul hK hr (abs_nonneg _) ((abs_nonneg K).trans hK))

/-- Splitting `ζ - ξ` along the frame `ξ̂, ξ̂^⊥`: `‖ζ - ξ‖ ≤ |⟪ξ̂, ζ⟫ - ‖ξ‖| + |⟪ξ̂^⊥, ζ⟫|`. -/
private theorem norm_sub_le_frame_aux (ξ ζ : R2) (hξ : ξ ≠ 0) :
    ‖ζ - ξ‖ ≤ |inner ℝ (Tower.unitVec ξ) ζ - ‖ξ‖| +
      |inner ℝ (Layer.perp (Tower.unitVec ξ)) ζ| := by
  have hunit := Tower.frame2D_facts_aux_unit_norm _ hξ
  have hexp := Tower.frame2D_facts_aux_expand (Tower.unitVec ξ) ζ hunit
  have hξu : ξ = ‖ξ‖ • Tower.unitVec ξ := by
    unfold Tower.unitVec
    rw [smul_smul, mul_one_div_cancel (norm_pos_iff.mpr hξ).ne', one_smul]
  have step : ζ - ξ = (inner ℝ (Tower.unitVec ξ) ζ • Tower.unitVec ξ +
      inner ℝ (Layer.perp (Tower.unitVec ξ)) ζ • Layer.perp (Tower.unitVec ξ)) -
        ‖ξ‖ • Tower.unitVec ξ := by
    conv_rhs => rw [← hξu, ← hexp]
  have e1 : ζ - ξ = (inner ℝ (Tower.unitVec ξ) ζ - ‖ξ‖) • Tower.unitVec ξ +
      inner ℝ (Layer.perp (Tower.unitVec ξ)) ζ • Layer.perp (Tower.unitVec ξ) := by
    rw [step, sub_smul]
    abel
  rw [e1]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    Tower.frame2D_facts_aux_norm_perp, hunit, mul_one, mul_one]

/-- The covector `ζ` transported by `D` from `ξ (t₀)` stays within `0.0022 Z` of the parent's wave
vector `ξ` whenever `‖ζ‖ ≤ Z`, provided the parent's own gradient is a single shear up to an error
`Eown` with small integral and the parent's wave vector changes length little. -/
theorem parent_covector_transport_dev_aux (t₀ τ' : ℝ) (hτ : t₀ ≤ τ') (D Nf : ℝ → (R2 →L[ℝ] R2))
    (Φ' : ℝ → ℝ → (R2 →L[ℝ] R2)) (ξ ζ : ℝ → R2) (Ω Eown : ℝ → ℝ) (cW cM : ℝ)
    (hcW : 1 ≤ cW ∧ cW ≤ 1.1312) (hcM : 1 ≤ cM ∧ cM ≤ 1.000002)
    (hcont : ContinuousOn D (Icc t₀ τ')) (hDu : ContinuousOn Nf (Icc t₀ τ'))
    (hΩc : ContinuousOn Ω (Icc t₀ τ')) (hEc : ContinuousOn Eown (Icc t₀ τ'))
    (hE : ∀ u ∈ Icc t₀ τ', ‖Nf u -
        (Ω u) • ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (ξ u)))
          (Layer.perp (Tower.unitVec (ξ u)))‖ ≤ Eown u)
    (hEint : (∫ u in t₀..τ', Eown u) * (2 + 3 * ∫ u in t₀..τ', (‖D u‖ + |Ω u|)) ≤ 2e-3)
    (hxi : ∀ u ∈ Icc t₀ τ', ξ u ≠ 0)
    (hwin : ∀ s ∈ Icc t₀ τ', ∀ u ∈ Icc t₀ τ', ‖ξ u‖ ≤ cW * ‖ξ s‖)
    (hmono : ∀ s ∈ Icc t₀ τ', ∀ u ∈ Icc t₀ τ', s ≤ u → ‖ξ s‖ ≤ cM * ‖ξ u‖)
    (hsetξ : Tower.StrainSetting (fun u ↦ D u - Nf u) Φ' ξ t₀ τ')
    (hζdual : Tower.IsDualTransported D (Icc t₀ τ') ζ) (hζ0 : ζ t₀ = ξ t₀)
    (Z : ℝ) (hZ : ∀ u ∈ Icc t₀ τ', ‖ζ u‖ ≤ Z) (hZ0 : 0 ≤ Z) :
    ∀ u ∈ Icc t₀ τ', ‖ζ u - ξ u‖ ≤ 0.0022 * Z := by
  set J : Set ℝ := Icc t₀ τ'
  set D' : ℝ → (R2 →L[ℝ] R2) := fun u ↦ D u - Nf u
  set Pf : ℝ → (R2 →L[ℝ] R2) := fun u ↦
    ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (ξ u)))
      (Layer.perp (Tower.unitVec (ξ u)))
  set Ef : ℝ → (R2 →L[ℝ] R2) := fun u ↦ Nf u - (Ω u) • Pf u
  have ht₀J : t₀ ∈ J := left_mem_Icc.mpr hτ
  have hξpos : ∀ u ∈ J, 0 < ‖ξ u‖ := fun u hu ↦ norm_pos_iff.mpr (hxi u hu)
  have hunit : ∀ u ∈ J, ‖Tower.unitVec (ξ u)‖ = 1 :=
    fun u hu ↦ Tower.frame2D_facts_aux_unit_norm _ (hxi u hu)
  have hE1 : cW ≤ 1.1312 := hcW.2
  have hE2 : cM ≤ 1.000002 := hcM.2
  have hE1pos : 0 < cW := by linarith [hcW.1]
  have hE2pos : 0 < cM := by linarith [hcM.1]
  have hζc : ContinuousOn ζ J := fun u hu ↦ (hζdual u hu).continuousWithinAt
  have hξc : ContinuousOn ξ J := fun u hu ↦ (hsetξ.dual u hu).continuousWithinAt
  have hΦ'c := flow_apply_continuousOn_aux D' Φ' ξ t₀ τ' hsetξ
  set IE := ∫ u in t₀..τ', Eown u
  set ΛD := ∫ u in t₀..τ', ‖D u‖ with hΛD
  set ΛΩ := ∫ u in t₀..τ', |Ω u| with hΛΩ
  have hEown0 : ∀ u ∈ J, 0 ≤ Eown u := fun u hu ↦ le_trans (norm_nonneg _) (hE u hu)
  have hEi : IntervalIntegrable Eown MeasureTheory.volume t₀ τ' := hEc.intervalIntegrable_of_Icc hτ
  have hDn : ContinuousOn (fun u ↦ ‖D u‖) J := hcont.norm
  have hΩa : ContinuousOn (fun u ↦ |Ω u|) J := continuous_abs.comp_continuousOn hΩc
  have hDi : IntervalIntegrable (fun u ↦ ‖D u‖) MeasureTheory.volume t₀ τ' :=
    hDn.intervalIntegrable_of_Icc hτ
  have hΩi : IntervalIntegrable (fun u ↦ |Ω u|) MeasureTheory.volume t₀ τ' :=
    hΩa.intervalIntegrable_of_Icc hτ
  have hIE0 : 0 ≤ IE := intervalIntegral.integral_nonneg hτ hEown0
  have hΛD0 : 0 ≤ ΛD := intervalIntegral.integral_nonneg hτ (fun u _ ↦ norm_nonneg _)
  have hΛΩ0 : 0 ≤ ΛΩ := intervalIntegral.integral_nonneg hτ (fun u _ ↦ abs_nonneg _)
  have hsplit : (∫ u in t₀..τ', (‖D u‖ + |Ω u|)) = ΛD + ΛΩ := by cas
  have hEint' : IE * (2 + 3 * (ΛD + ΛΩ)) ≤ 2e-3 := by rw [← hsplit]; exact hEint
  have hsubint := integral_le_of_subinterval_aux t₀ τ' hτ
  have hPapply : ∀ u (x : R2), Pf u x =
      inner ℝ (Tower.unitVec (ξ u)) x • Layer.perp (Tower.unitVec (ξ u)) := by
    intro u x
    change (ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (ξ u)))
        (Layer.perp (Tower.unitVec (ξ u)))) x = _
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hPu : ∀ u ∈ J, Pf u (Tower.unitVec (ξ u)) = Layer.perp (Tower.unitVec (ξ u)) := by
    intro u hu
    rw [hPapply, real_inner_self_eq_norm_sq, hunit u hu, one_pow, one_smul]
  have hPp : ∀ u, Pf u (Layer.perp (Tower.unitVec (ξ u))) = 0 := by
    intro u
    rw [hPapply, Tower.frame2D_facts_aux_inner_self_perp, zero_smul]
  have hNf_dec : ∀ u, Nf u = (Ω u) • Pf u + Ef u := by
    intro u
    change Nf u = (Ω u) • Pf u + (Nf u - (Ω u) • Pf u)
    abel
  have hEfle : ∀ u ∈ J, ‖Ef u‖ ≤ Eown u := fun u hu ↦ hE u hu
  have hSD' : ∀ σ ∈ J, |Tower.symPart (D' σ) (Tower.unitVec (ξ σ))
      (Layer.perp (Tower.unitVec (ξ σ)))| ≤ ‖D σ‖ + (1 / 2) * |Ω σ| + Eown σ :=
    fun σ hσ ↦ symPart_sub_shear_abs_le_aux (D σ) (Nf σ) (Ω σ) (Eown σ) _ (hunit σ hσ) (hE σ hσ)
  have hbndc : ContinuousOn (fun σ ↦ ‖D σ‖ + (1 / 2) * |Ω σ| + Eown σ) J :=
    (hDn.add (continuousOn_const.mul hΩa)).add hEc
  have hbnd0 : ∀ σ ∈ J, 0 ≤ ‖D σ‖ + (1 / 2) * |Ω σ| + Eown σ := by
    intro σ hσ
    have := hEown0 σ hσ
    positivity
  have hKbound : ∀ τ ∈ J, ∀ u ∈ J, τ ≤ u →
      |Tower.strainK D' ξ τ u| ≤ 2 * (cM * cW) * (ΛD + (1 / 2) * ΛΩ + IE) := by
    intro τ hτJ u hu hτu
    have hbint : (∫ σ in t₀..τ', (‖D σ‖ + (1 / 2) * |Ω σ| + Eown σ)) = ΛD + (1 / 2) * ΛΩ + IE := by
      rw [intervalIntegral.integral_add (hDi.add (hΩi.const_mul _)) hEi,
        intervalIntegral.integral_add hDi (hΩi.const_mul _), intervalIntegral.integral_const_mul]
    have h := strainK_abs_le_aux t₀ τ' hτ D' ξ _ cW cM hE1pos hE2pos hsetξ.cont hξc hxi hwin
      hmono hbndc hbnd0 hSD' τ hτJ u hu hτu
    rwa [hbint] at h
  set Kst := 2 * (cM * cW) * (ΛD + (1 / 2) * ΛΩ + IE)
  have hKst0 : 0 ≤ Kst := by positivity
  have hframe := flow_apply_unitVec_frame_back_aux D' Φ' ξ t₀ τ' hsetξ
  have htransport := dual_transport_inner_aux t₀ τ' D Nf Φ' ξ ζ hDu hsetξ hζdual hζ0
  have hIi : ∀ u ∈ J, ∀ c : R2, IntervalIntegrable (fun τ ↦ inner ℝ (Nf τ (Φ' τ u c)) (ζ τ))
      MeasureTheory.volume t₀ u := by
    intro u hu c
    exact (((hDu.clm_apply (hΦ'c u hu c)).inner hζc).mono
        (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
  have hδ : ∀ u ∈ J, |inner ℝ (Layer.perp (Tower.unitVec (ξ u))) (ζ u)| ≤ cM * Z * IE := by
    intro u hu
    rw [htransport u hu]
    have h0 : inner ℝ (ξ u) (Layer.perp (Tower.unitVec (ξ u))) = 0 := by
      rw [Tower.frame2D_facts_aux_perp_unitVec, real_inner_smul_right,
        Tower.frame2D_facts_aux_inner_self_perp, mul_zero]
    rw [h0, zero_sub, abs_neg]
    have hpt : ∀ τ ∈ Icc t₀ u,
        |inner ℝ (Nf τ (Φ' τ u (Layer.perp (Tower.unitVec (ξ u))))) (ζ τ)| ≤ cM * Z * Eown τ := by
      intro τ hτ
      have hτJ : τ ∈ J := ⟨hτ.1, le_trans hτ.2 hu.2⟩
      rw [(hframe τ hτJ u hu hτ.2).1, map_smul, hNf_dec τ]
      simp only [add_apply, smul_apply, hPp τ, smul_zero, zero_add,
        real_inner_smul_left]
      have hGinv : |(Tower.stretchG ξ τ u)⁻¹| ≤ cM := by
        unfold Tower.stretchG
        rw [inv_div, abs_of_pos (div_pos (hξpos τ hτJ) (hξpos u hu)), div_le_iff₀ (hξpos u hu)]
        exact hmono τ hτJ u hu hτ.2
      rw [abs_mul]
      have hin := abs_inner_apply_unit_le_aux (Ef τ) _ (ζ τ) _ Z
        (by rw [Tower.frame2D_facts_aux_norm_perp, hunit τ hτJ]) (hEfle τ hτJ) (hZ τ hτJ)
        (hEown0 τ hτJ)
      calc |(Tower.stretchG ξ τ u)⁻¹| * |inner ℝ (Ef τ (Layer.perp (Tower.unitVec (ξ τ)))) (ζ τ)|
          ≤ cM * (Eown τ * Z) := mul_le_mul hGinv hin (abs_nonneg _) hE2pos.le
        _ = cM * Z * Eown τ := by ring
    have hbi : IntervalIntegrable (fun τ ↦ cM * Z * Eown τ) MeasureTheory.volume t₀ u :=
      ((continuousOn_const.mul hEc).mono (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc
        hu.1
    calc |∫ τ in t₀..u, inner ℝ (Nf τ (Φ' τ u (Layer.perp (Tower.unitVec (ξ u))))) (ζ τ)|
        ≤ ∫ τ in t₀..u, |inner ℝ (Nf τ (Φ' τ u (Layer.perp (Tower.unitVec (ξ u))))) (ζ τ)| :=
          intervalIntegral.abs_integral_le_integral_abs hu.1
      _ ≤ ∫ τ in t₀..u, cM * Z * Eown τ :=
          intervalIntegral.integral_mono_on hu.1 (hIi u hu _).abs hbi hpt
      _ = cM * Z * ∫ τ in t₀..u, Eown τ := by rw [intervalIntegral.integral_const_mul]
      _ ≤ cM * Z * IE :=
          mul_le_mul_of_nonneg_left (hsubint Eown hEc hEown0 t₀ ht₀J u hu hu.1) (by positivity)
  have hα : ∀ u ∈ J, |inner ℝ (Tower.unitVec (ξ u)) (ζ u) - ‖ξ u‖| ≤
      Z * IE * (cW * cM * ΛΩ + cW + Kst) := by
    intro u hu
    rw [htransport u hu]
    have h0 : inner ℝ (ξ u) (Tower.unitVec (ξ u)) = ‖ξ u‖ := by
      unfold Tower.unitVec
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [(hξpos u hu).ne']
    rw [h0]
    have e0 : ‖ξ u‖ - (∫ τ in t₀..u, inner ℝ (Nf τ (Φ' τ u (Tower.unitVec (ξ u)))) (ζ τ)) - ‖ξ u‖ =
        -(∫ τ in t₀..u, inner ℝ (Nf τ (Φ' τ u (Tower.unitVec (ξ u)))) (ζ τ)) := by ring
    rw [e0, abs_neg]
    have hpt : ∀ τ ∈ Icc t₀ u, |inner ℝ (Nf τ (Φ' τ u (Tower.unitVec (ξ u)))) (ζ τ)| ≤
        Z * IE * (cW * cM) * |Ω τ| + Z * (cW + Kst) * Eown τ := by
      intro τ hτ
      have hτJ : τ ∈ J := ⟨hτ.1, le_trans hτ.2 hu.2⟩
      rw [(hframe τ hτJ u hu hτ.2).2, map_add, map_smul, map_smul, hNf_dec τ]
      simp only [add_apply, smul_apply, hPp τ, hPu τ hτJ, smul_zero,
        zero_add, inner_add_left, real_inner_smul_left]
      have hG : 0 < Tower.stretchG ξ τ u := by
        unfold Tower.stretchG
        exact div_pos (hξpos u hu) (hξpos τ hτJ)
      have hGle : Tower.stretchG ξ τ u ≤ cW := by
        unfold Tower.stretchG
        rw [div_le_iff₀ (hξpos τ hτJ)]
        exact hwin τ hτJ u hu
      have hin1 := abs_inner_apply_unit_le_aux (Ef τ) _ (ζ τ) _ Z (hunit τ hτJ) (hEfle τ hτJ)
        (hZ τ hτJ) (hEown0 τ hτJ)
      have hin2 := abs_inner_apply_unit_le_aux (Ef τ) _ (ζ τ) _ Z
        (by rw [Tower.frame2D_facts_aux_norm_perp, hunit τ hτJ]) (hEfle τ hτJ) (hZ τ hτJ)
        (hEown0 τ hτJ)
      exact (abs_frame_combo_le_aux _ _ _ _ _ _ cW Kst _ _ hG hGle (hKbound τ hτJ u hu hτ.2)
        (hδ τ hτJ) hin1 hin2).trans_eq (by ring)
    have hsubu : Icc t₀ u ⊆ J := Icc_subset_Icc le_rfl hu.2
    have hbi : IntervalIntegrable (fun τ ↦ Z * IE * (cW * cM) * |Ω τ| +
        Z * (cW + Kst) * Eown τ) MeasureTheory.volume t₀ u :=
      (((continuousOn_const.mul hΩa).add (continuousOn_const.mul hEc)).mono
        hsubu).intervalIntegrable_of_Icc hu.1
    have hΩiu : IntervalIntegrable (fun τ ↦ |Ω τ|) MeasureTheory.volume t₀ u :=
      (hΩa.mono hsubu).intervalIntegrable_of_Icc hu.1
    have hEiu : IntervalIntegrable Eown MeasureTheory.volume t₀ u :=
      (hEc.mono hsubu).intervalIntegrable_of_Icc hu.1
    calc |∫ τ in t₀..u, inner ℝ (Nf τ (Φ' τ u (Tower.unitVec (ξ u)))) (ζ τ)|
        ≤ ∫ τ in t₀..u, |inner ℝ (Nf τ (Φ' τ u (Tower.unitVec (ξ u)))) (ζ τ)| :=
          intervalIntegral.abs_integral_le_integral_abs hu.1
      _ ≤ ∫ τ in t₀..u, (Z * IE * (cW * cM) * |Ω τ| +
            Z * (cW + Kst) * Eown τ) :=
          intervalIntegral.integral_mono_on hu.1 (hIi u hu _).abs hbi hpt
      _ = Z * IE * (cW * cM) * (∫ τ in t₀..u, |Ω τ|) +
            Z * (cW + Kst) * ∫ τ in t₀..u, Eown τ := by cas
      _ ≤ Z * IE * (cW * cM) * ΛΩ + Z * (cW + Kst) * IE := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (hsubint (fun u ↦ |Ω u|) hΩa
              (fun u _ ↦ abs_nonneg _) t₀ ht₀J u hu hu.1) (by positivity)
          · exact mul_le_mul_of_nonneg_left (hsubint Eown hEc hEown0 t₀ ht₀J u hu hu.1)
              (by positivity)
      _ = Z * IE * (cW * cM * ΛΩ + cW + Kst) := by ring
  set κ' := IE * (cW * cM * ΛΩ + cW + Kst + cM) with hκ'
  have hdev : ∀ u ∈ J, ‖ζ u - ξ u‖ ≤ κ' * Z := fun u hu ↦
    ((norm_sub_le_frame_aux _ _ (hxi u hu)).trans (add_le_add (hα u hu) (hδ u hu))).trans_eq
      (by rw [hκ']; ring)
  have hκ : κ' ≤ 0.0022 :=
    parent_covector_transport_kappa_aux IE ΛD ΛΩ (cW) (cM) hIE0 hΛD0 hΛΩ0
      hcW.1 hE1 hE2 hEint'
  intro u hu
  exact le_trans (hdev u hu) (mul_le_mul_of_nonneg_right hκ hZ0)

/-- A covector within `0.0022` of a wave vector whose length changes by the factors `cW ≤ 1.1312`
and `cM ≤ 1.000002` changes length by at most `1.16`, in two forms. -/
theorem parent_covector_transport_close_aux (t₀ τ' : ℝ) (hτ : t₀ ≤ τ') (ξ ζ : ℝ → R2) (cW cM : ℝ)
    (hcW : 1 ≤ cW ∧ cW ≤ 1.1312) (hcM : 1 ≤ cM ∧ cM ≤ 1.000002)
    (hξc : ContinuousOn ξ (Icc t₀ τ')) (hζc : ContinuousOn ζ (Icc t₀ τ'))
    (hxi : ∀ u ∈ Icc t₀ τ', ξ u ≠ 0)
    (hwin : ∀ s ∈ Icc t₀ τ', ∀ u ∈ Icc t₀ τ', ‖ξ u‖ ≤ cW * ‖ξ s‖)
    (hmono : ∀ s ∈ Icc t₀ τ', ∀ u ∈ Icc t₀ τ', s ≤ u → ‖ξ s‖ ≤ cM * ‖ξ u‖)
    (hdev : ∀ Z : ℝ, 0 ≤ Z → (∀ u ∈ Icc t₀ τ', ‖ζ u‖ ≤ Z) →
      ∀ u ∈ Icc t₀ τ', ‖ζ u - ξ u‖ ≤ 0.0022 * Z) :
    (∀ s ∈ Icc t₀ τ', ∀ u ∈ Icc t₀ τ', ‖ζ u‖ ≤ 1.16 * ‖ζ s‖) ∧
      ∀ s ∈ Icc t₀ τ', ∀ u ∈ Icc t₀ τ', ∀ τ ∈ Icc s u, ‖ζ s‖ * ‖ζ u‖ ≤ 1.16 * ‖ζ τ‖ ^ 2 := by
  set J : Set ℝ := Icc t₀ τ'
  have ht₀J : t₀ ∈ J := left_mem_Icc.mpr hτ
  have hξpos : ∀ u ∈ J, 0 < ‖ξ u‖ := fun u hu ↦ norm_pos_iff.mpr (hxi u hu)
  have hE1 : cW ≤ 1.1312 := hcW.2
  have he12 : cM * cW ≤ 1.1313 := by nlinarith [hcW.1, hcM.1, hcW.2, hcM.2]
  have hE2pos : 0 < cM := by linarith [hcM.1]
  have hJc : IsCompact J := isCompact_Icc
  have hJne : J.Nonempty := ⟨t₀, ht₀J⟩
  obtain ⟨uZ, huZ, hZmax⟩ := hJc.exists_isMaxOn hJne hζc.norm
  obtain ⟨uX, huX, hXmax⟩ := hJc.exists_isMaxOn hJne hξc.norm
  set Z := ‖ζ uZ‖
  set X := ‖ξ uX‖
  have hZ : ∀ u ∈ J, ‖ζ u‖ ≤ Z := fun u hu ↦ (isMaxOn_iff.mp hZmax) u hu
  have hX : ∀ u ∈ J, ‖ξ u‖ ≤ X := fun u hu ↦ (isMaxOn_iff.mp hXmax) u hu
  have hZ0 : 0 ≤ Z := norm_nonneg _
  have hdev' := hdev Z hZ0 hZ
  have hZX : Z ≤ X + 0.0022 * Z := by
    calc Z = ‖ζ uZ‖ := rfl
      _ ≤ ‖ξ uZ‖ + ‖ζ uZ - ξ uZ‖ := by
          have := norm_add_le (ξ uZ) (ζ uZ - ξ uZ)
          rwa [add_sub_cancel] at this
      _ ≤ X + 0.0022 * Z := add_le_add (hX uZ huZ) (hdev' uZ huZ)
  have hZle : Z ≤ X / 0.9978 := by grind
  have hrel : ∀ u ∈ J, ‖ζ u - ξ u‖ ≤ 0.0025 * ‖ξ u‖ := by
    intro u hu
    have h1 := hdev' u hu
    have h2 : X ≤ cW * ‖ξ u‖ := hwin u hu uX huX
    have h3 : X ≤ 1.1312 * ‖ξ u‖ := le_trans h2 (mul_le_mul_of_nonneg_right hE1 (norm_nonneg _))
    have h4 : 0.0022 * Z ≤ 0.0022 * (X / 0.9978) := mul_le_mul_of_nonneg_left hZle (by norm_num)
    have h5 : 0.0022 * (X / 0.9978) ≤ 0.0025 * ‖ξ u‖ := by
      rw [mul_div_assoc', div_le_iff₀ (by norm_num)]
      linarith only [h3, norm_nonneg (ξ u)]
    linarith
  have hlow : ∀ u ∈ J, (1 - 0.0025) * ‖ξ u‖ ≤ ‖ζ u‖ := by
    intro u hu
    have := norm_sub_norm_le (ξ u) (ζ u)
    rw [norm_sub_rev] at this
    linarith [hrel u hu]
  have hupp : ∀ u ∈ J, ‖ζ u‖ ≤ (1 + 0.0025) * ‖ξ u‖ := by
    intro u hu
    have := norm_sub_norm_le (ζ u) (ξ u)
    linarith [hrel u hu]
  constructor
  · intro s hs u hu
    have h1 := hupp u hu
    have h2 := hwin s hs u hu
    have h3 := hlow s hs
    have h4 := hξpos s hs
    calc ‖ζ u‖ ≤ (1 + 0.0025) * (cW * ‖ξ s‖) := le_trans h1 (by nlinarith)
      _ ≤ (1 + 0.0025) * (1.1312 * ‖ξ s‖) := by nlinarith
      _ ≤ 1.16 * ((1 - 0.0025) * ‖ξ s‖) := by nlinarith
      _ ≤ 1.16 * ‖ζ s‖ := by nlinarith
  · intro s hs u hu τ hτ
    have hτJ : τ ∈ J := ⟨le_trans hs.1 hτ.1, le_trans hτ.2 hu.2⟩
    have h1 := hupp u hu
    have h2 := hupp s hs
    have h3 := hmono s hs τ hτJ hτ.1
    have h4 := hwin τ hτJ u hu
    have h5 := hlow τ hτJ
    have h6 := hξpos τ hτJ
    have h8 : 0 ≤ ‖ζ u‖ := norm_nonneg _
    calc ‖ζ s‖ * ‖ζ u‖ ≤ ((1 + 0.0025) * ‖ξ s‖) * ((1 + 0.0025) * ‖ξ u‖) :=
          mul_le_mul h2 h1 h8 (by positivity)
      _ ≤ ((1 + 0.0025) * (cM * ‖ξ τ‖)) * ((1 + 0.0025) * (cW * ‖ξ τ‖)) := by
          apply mul_le_mul _ _ (by positivity) (by positivity)
          · nlinarith
          · nlinarith
      _ = ((1 + 0.0025) ^ 2 * (cM * cW)) * ‖ξ τ‖ ^ 2 := by ring
      _ ≤ ((1 + 0.0025) ^ 2 * 1.1313) * ‖ξ τ‖ ^ 2 := by nlinarith
      _ ≤ 1.16 * ((1 - 0.0025) * ‖ξ τ‖) ^ 2 := by nlinarith [sq_nonneg ‖ξ τ‖]
      _ ≤ 1.16 * ‖ζ τ‖ ^ 2 := by nlinarith

end TowerData

end Tower
end BoussinesqBlowup
