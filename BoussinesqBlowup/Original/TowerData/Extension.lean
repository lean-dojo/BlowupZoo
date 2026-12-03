/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic

public import BoussinesqBlowup.Original.TowerData.State
public import BoussinesqBlowup.Original.TowerData.Increments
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

Bounds on the transport Jacobian `Phi m` of a layer from the strain it feels.
`H2_additive_evaluation` bounds `‖Phi m u s‖` and `‖Phi m s u‖` by the stretch of a transported
covector plus the integrated strain of the model gradient `classMGradient`.
`parent_covector_transport` builds that covector for layer `m` from the parent's wave vector and
shows that it stretches by at most `1.16`. Together they give the bound `‖Phi‖ ≤ 10 / psi0` of
`H2m`.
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

/-- Let `ζ` be a covector transported by `Dlt m` whose length changes by at most the factor `γ` and
satisfies `‖ζ s‖ ‖ζ u‖ ≤ w ‖ζ τ‖^2` in between. If `Dlt m` is within `η` of the class M gradient of
the older layers, then `‖Phi m u s‖` and `‖Phi m s u‖` are at most
`γ + w (strain m s u + 2 ∫_s^u η)`. -/
theorem H2_additive_evaluation (m : ℕ) (τ' : ℝ) (ζ : ℝ → R2)
    (hset : StrainSetting (fun u ↦ T.Dlt m u) (T.Phi m) ζ (T.tIn m) τ')
    (γ w : ℝ)
    (hG : ∀ s ∈ Icc (T.tIn m) τ', ∀ u ∈ Icc (T.tIn m) τ', ‖ζ u‖ ≤ γ * ‖ζ s‖)
    (hW : ∀ s ∈ Icc (T.tIn m) τ', ∀ u ∈ Icc (T.tIn m) τ', ∀ τ ∈ Icc s u,
      ‖ζ s‖ * ‖ζ u‖ ≤ w * ‖ζ τ‖ ^ 2)
    (η : ℝ → ℝ) (hηc : ContinuousOn η (Icc (T.tIn m) τ'))
    (hDM : ∀ u ∈ Icc (T.tIn m) τ',
      ‖T.Dlt m u - classMGradient (deriv T.ψ u) (fun i ↦ T.Omega i u)
        (fun i ↦ unitVec (T.xi i u)) m‖ ≤ η u)
    (hxi : ∀ i < m, ∀ u ∈ Icc (T.tIn m) τ', T.xi i u ≠ 0)
    (hΩc : ∀ i < m, ContinuousOn (T.Omega i) (Icc (T.tIn m) τ')) :
    ∀ s ∈ Icc (T.tIn m) τ', ∀ u ∈ Icc (T.tIn m) τ', s ≤ u →
      ‖T.Phi m u s‖ ≤ γ + w * (T.strain m s u + 2 * ∫ τ in s..u, η τ) ∧
      ‖T.Phi m s u‖ ≤ γ + w * (T.strain m s u + 2 * ∫ τ in s..u, η τ) := by
  intro s hs u hu hsu
  set J := Icc (T.tIn m) τ'
  have hζs : 0 < ‖ζ s‖ := norm_pos_iff.mpr (hset.ne s hs)
  have hζu : 0 < ‖ζ u‖ := norm_pos_iff.mpr (hset.ne u hu)
  have hw0 : 0 ≤ w := by
    have h1 := hW s hs u hu s ⟨le_rfl, hsu⟩
    have h2 : 0 < ‖ζ s‖ * ‖ζ u‖ := mul_pos hζs hζu
    nlinarith [sq_nonneg ‖ζ s‖]
  obtain ⟨h1, h2⟩ := norm_flow_le (fun u ↦ T.Dlt m u) (T.Phi m) ζ (T.tIn m) τ' hset s hs u hu hsu
  have hGle : max (stretchG ζ s u) (stretchG ζ s u)⁻¹ ≤ γ := by
    unfold stretchG
    rw [inv_div]
    exact max_le ((div_le_iff₀ hζs).mpr (hG s hs u hu)) ((div_le_iff₀ hζu).mpr (hG u hu s hs))
  have hsub : Icc s u ⊆ J := Icc_subset_Icc hs.1 hu.2
  have hζc : ContinuousOn ζ J := fun τ hτ ↦ (hset.dual τ hτ).continuousWithinAt
  have hS : ∀ τ ∈ J, |symPart (T.Dlt m τ) (unitVec (ζ τ)) (perp (unitVec (ζ τ)))| ≤
      (1 / 2) * (∑ i ∈ Finset.range m, |T.Omega i τ|) + η τ := by
    intro τ hτ
    set C := classMGradient (deriv T.ψ τ) (fun i ↦ T.Omega i τ) (fun i ↦ unitVec (T.xi i τ)) m
      with hC
    have hw1 : ‖unitVec (ζ τ)‖ = 1 := frame2D_facts_aux_unit_norm _ (hset.ne τ hτ)
    have hdec : T.Dlt m τ = C + (T.Dlt m τ - C) := by abel
    have hCb := strain_rate_sym (deriv T.ψ τ) (fun i ↦ T.Omega i τ) (fun i ↦ unitVec (T.xi i τ)) m
      (fun i hi ↦ frame2D_facts_aux_unit_norm _ (hxi i hi τ hτ)) (unitVec (ζ τ)) hw1
    have hEb : |symPart (T.Dlt m τ - C) (unitVec (ζ τ)) (perp (unitVec (ζ τ)))| ≤ η τ := by
      have hn := hDM τ hτ
      rw [← hC] at hn
      unfold symPart
      have hp : ‖perp (unitVec (ζ τ))‖ = 1 := by rw [frame2D_facts_aux_norm_perp, hw1]
      have e1 : |inner ℝ ((T.Dlt m τ - C) (unitVec (ζ τ))) (perp (unitVec (ζ τ)))| ≤ η τ := by
        calc |inner ℝ ((T.Dlt m τ - C) (unitVec (ζ τ))) (perp (unitVec (ζ τ)))|
            ≤ ‖(T.Dlt m τ - C) (unitVec (ζ τ))‖ * ‖perp (unitVec (ζ τ))‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (‖T.Dlt m τ - C‖ * ‖unitVec (ζ τ)‖) * ‖perp (unitVec (ζ τ))‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ η τ := by rw [hw1, hp, mul_one, mul_one]; exact hn
      have e2 : |inner ℝ (unitVec (ζ τ)) ((T.Dlt m τ - C) (perp (unitVec (ζ τ))))| ≤ η τ := by
        calc |inner ℝ (unitVec (ζ τ)) ((T.Dlt m τ - C) (perp (unitVec (ζ τ))))|
            ≤ ‖unitVec (ζ τ)‖ * ‖(T.Dlt m τ - C) (perp (unitVec (ζ τ)))‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖unitVec (ζ τ)‖ * (‖T.Dlt m τ - C‖ * ‖perp (unitVec (ζ τ))‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ η τ := by rw [hw1, hp, one_mul, mul_one]; exact hn
      rw [abs_div, abs_two]
      have := abs_add_le (inner ℝ ((T.Dlt m τ - C) (unitVec (ζ τ))) (perp (unitVec (ζ τ))))
        (inner ℝ (unitVec (ζ τ)) ((T.Dlt m τ - C) (perp (unitVec (ζ τ)))))
      linarith
    calc |symPart (T.Dlt m τ) (unitVec (ζ τ)) (perp (unitVec (ζ τ)))|
        = |symPart C (unitVec (ζ τ)) (perp (unitVec (ζ τ))) +
            symPart (T.Dlt m τ - C) (unitVec (ζ τ)) (perp (unitVec (ζ τ)))| := by
          conv_lhs => rw [hdec]
          rw [strain_rate_sym_add_aux]
      _ ≤ |symPart C (unitVec (ζ τ)) (perp (unitVec (ζ τ)))| +
            |symPart (T.Dlt m τ - C) (unitVec (ζ τ)) (perp (unitVec (ζ τ)))| := abs_add_le _ _
      _ ≤ (1 / 2) * (∑ i ∈ Finset.range m, |T.Omega i τ|) + η τ := add_le_add hCb hEb
  have hFc := continuousOn_strainK_integrand (fun u ↦ T.Dlt m u) ζ J hset.cont hζc hset.ne
  have hFi : IntervalIntegrable
      (fun τ ↦ symPart (T.Dlt m τ) (unitVec (ζ τ)) (perp (unitVec (ζ τ))) / ‖ζ τ‖ ^ 2)
      MeasureTheory.volume s u := by
    apply (hFc.mono _).intervalIntegrable
    rw [uIcc_of_le hsu]
    exact hsub
  have hBc : ContinuousOn (fun τ ↦
      2 * w * ((1 / 2) * (∑ i ∈ Finset.range m, |T.Omega i τ|) + η τ)) J := by
    apply continuousOn_const.mul
    apply ContinuousOn.add _ hηc
    apply continuousOn_const.mul
    exact continuousOn_finsetSum (Finset.range m)
      (fun i hi ↦ continuous_abs.comp_continuousOn (hΩc i (Finset.mem_range.mp hi)))
  have hBi : IntervalIntegrable
      (fun τ ↦ 2 * w * ((1 / 2) * (∑ i ∈ Finset.range m, |T.Omega i τ|) + η τ))
      MeasureTheory.volume s u := by
    apply (hBc.mono _).intervalIntegrable
    rw [uIcc_of_le hsu]
    exact hsub
  have hpt : ∀ τ ∈ Icc s u,
      2 * ‖ζ s‖ * ‖ζ u‖ * |symPart (T.Dlt m τ) (unitVec (ζ τ)) (perp (unitVec (ζ τ))) / ‖ζ τ‖ ^ 2| ≤
        2 * w * ((1 / 2) * (∑ i ∈ Finset.range m, |T.Omega i τ|) + η τ) := by
    intro τ hτ
    have hτJ : τ ∈ J := hsub hτ
    have hζτ : 0 < ‖ζ τ‖ := norm_pos_iff.mpr (hset.ne τ hτJ)
    have hwt : ‖ζ s‖ * ‖ζ u‖ / ‖ζ τ‖ ^ 2 ≤ w := by
      rw [div_le_iff₀ (by positivity)]
      exact hW s hs u hu τ hτ
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖ζ τ‖ ^ 2)]
    calc 2 * ‖ζ s‖ * ‖ζ u‖ * (|symPart (T.Dlt m τ) (unitVec (ζ τ))
        (perp (unitVec (ζ τ)))| / ‖ζ τ‖ ^ 2)
        = 2 * (‖ζ s‖ * ‖ζ u‖ / ‖ζ τ‖ ^ 2) *
            |symPart (T.Dlt m τ) (unitVec (ζ τ)) (perp (unitVec (ζ τ)))| := by ring
      _ ≤ 2 * w * ((1 / 2) * (∑ i ∈ Finset.range m, |T.Omega i τ|) + η τ) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hwt (by norm_num)) (hS τ hτJ) (abs_nonneg _)
          positivity
  have hK : |strainK (fun u ↦ T.Dlt m u) ζ s u| ≤ w * (T.strain m s u + 2 * ∫ τ in s..u, η τ) := by
    unfold strainK
    have hsum_i : IntervalIntegrable (fun τ ↦ ∑ i ∈ Finset.range m, |T.Omega i τ|)
        MeasureTheory.volume s u := by
      apply ((continuousOn_finsetSum (Finset.range m)
        (fun i hi ↦ continuous_abs.comp_continuousOn (hΩc i (Finset.mem_range.mp hi)))).mono
          _).intervalIntegrable
      rw [uIcc_of_le hsu]
      exact hsub
    have hη_i : IntervalIntegrable η MeasureTheory.volume s u := by
      apply (hηc.mono _).intervalIntegrable
      rw [uIcc_of_le hsu]
      exact hsub
    calc |(-2) * ‖ζ s‖ * ‖ζ u‖ *
          ∫ τ in s..u, symPart (T.Dlt m τ) (unitVec (ζ τ)) (perp (unitVec (ζ τ))) / ‖ζ τ‖ ^ 2|
        = 2 * ‖ζ s‖ * ‖ζ u‖ *
          |∫ τ in s..u, symPart (T.Dlt m τ) (unitVec (ζ τ)) (perp (unitVec (ζ τ))) /
            ‖ζ τ‖ ^ 2| := by
          norm_num
      _ ≤ 2 * ‖ζ s‖ * ‖ζ u‖ *
          ∫ τ in s..u, |symPart (T.Dlt m τ) (unitVec (ζ τ)) (perp (unitVec (ζ τ))) / ‖ζ τ‖ ^ 2| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hsu)
            (by positivity)
      _ = ∫ τ in s..u, 2 * ‖ζ s‖ * ‖ζ u‖ *
          |symPart (T.Dlt m τ) (unitVec (ζ τ)) (perp (unitVec (ζ τ))) / ‖ζ τ‖ ^ 2| := by norm_num
      _ ≤ ∫ τ in s..u, 2 * w * ((1 / 2) * (∑ i ∈ Finset.range m, |T.Omega i τ|) + η τ) :=
          intervalIntegral.integral_mono_on hsu (hFi.abs.const_mul _) hBi hpt
      _ = w * (T.strain m s u + 2 * ∫ τ in s..u, η τ) := by
          unfold TowerData.strain
          rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add (hsum_i.const_mul _) hη_i,
            intervalIntegral.integral_const_mul]
          ring
  constructor
  · linarith
  · linarith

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
  have hΦ'c : ∀ u ∈ J, ∀ c : R2, ContinuousOn (fun τ ↦ Φ' τ u c) J := by
    intro u hu c τ hτ
    exact ((hsetξ.flow.eqn u hu τ hτ).clm_apply (hasDerivWithinAt_const τ J c)).continuousWithinAt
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
  have hsubint : ∀ (f : ℝ → ℝ), ContinuousOn f J → (∀ u ∈ J, 0 ≤ f u) →
      ∀ a ∈ J, ∀ b ∈ J, a ≤ b → (∫ u in a..b, f u) ≤ ∫ u in t₀..τ', f u := by
    intro f hf hf0 a ha b hb hab
    exact intervalIntegral.integral_mono_interval ha.1 hab hb.2
      ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono (fun u hu ↦ hf0 u ⟨hu.1.le, hu.2⟩))
      (hf.intervalIntegrable_of_Icc hτ)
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
  have hsym_le : ∀ (B : R2 →L[ℝ] R2) (v : R2), ‖v‖ = 1 →
      |Tower.symPart B v (Layer.perp v)| ≤ ‖B‖ := by
    intro B v hv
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
  have hSD' : ∀ σ ∈ J, |Tower.symPart (D' σ) (Tower.unitVec (ξ σ))
      (Layer.perp (Tower.unitVec (ξ σ)))| ≤
      ‖D σ‖ + (1 / 2) * |Ω σ| + Eown σ := by
    intro σ hσ
    have hdec : D' σ = D σ + ((-(Ω σ)) • Pf σ + (-(Ef σ))) := by
      rw [show D' σ = D σ - Nf σ from rfl, hNf_dec σ]
      refine ContinuousLinearMap.ext (fun x ↦ ?_)
      simp only [sub_apply, add_apply, neg_apply,
        smul_apply, neg_smul]
      abel
    rw [hdec, Tower.strain_rate_sym_add_aux, Tower.strain_rate_sym_add_aux,
        Tower.strain_rate_sym_smul_aux]
    have h1 := hsym_le (D σ) _ (hunit σ hσ)
    have h2 := Tower.strain_rate_sym_term_aux (Tower.unitVec (ξ σ)) (Tower.unitVec (ξ σ))
        (hunit σ hσ) (hunit σ hσ)
    have h3 := hsym_le (-(Ef σ)) _ (hunit σ hσ)
    rw [norm_neg] at h3
    have h4 := hEfle σ hσ
    calc |Tower.symPart (D σ) (Tower.unitVec (ξ σ)) (Layer.perp (Tower.unitVec (ξ σ))) +
          ((-(Ω σ)) * Tower.symPart (Pf σ) (Tower.unitVec (ξ σ))
            (Layer.perp (Tower.unitVec (ξ σ))) +
            Tower.symPart (-(Ef σ)) (Tower.unitVec (ξ σ)) (Layer.perp (Tower.unitVec (ξ σ))))|
        ≤ |Tower.symPart (D σ) (Tower.unitVec (ξ σ)) (Layer.perp (Tower.unitVec (ξ σ)))| +
          (|(-(Ω σ)) * Tower.symPart (Pf σ) (Tower.unitVec (ξ σ))
            (Layer.perp (Tower.unitVec (ξ σ)))| +
            |Tower.symPart (-(Ef σ)) (Tower.unitVec (ξ σ)) (Layer.perp (Tower.unitVec (ξ σ)))|) :=
          le_trans (abs_add_le _ _) (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ ‖D σ‖ + ((1 / 2) * |Ω σ| + Eown σ) := by
          apply add_le_add h1 (add_le_add _ (le_trans h3 h4))
          rw [abs_mul, abs_neg]
          calc |Ω σ| * |Tower.symPart (Pf σ) (Tower.unitVec (ξ σ))
                (Layer.perp (Tower.unitVec (ξ σ)))| ≤
                |Ω σ| * (1 / 2) :=
                mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
            _ = (1 / 2) * |Ω σ| := by ring
      _ = ‖D σ‖ + (1 / 2) * |Ω σ| + Eown σ := by ring
  have hbndc : ContinuousOn (fun σ ↦ ‖D σ‖ + (1 / 2) * |Ω σ| + Eown σ) J :=
    (hDn.add (continuousOn_const.mul hΩa)).add hEc
  have hbnd0 : ∀ σ ∈ J, 0 ≤ ‖D σ‖ + (1 / 2) * |Ω σ| + Eown σ := by
    intro σ hσ
    have := hEown0 σ hσ
    positivity
  have hKbound : ∀ τ ∈ J, ∀ u ∈ J, τ ≤ u →
      |Tower.strainK D' ξ τ u| ≤ 2 * (cM * cW) * (ΛD + (1 / 2) * ΛΩ + IE) := by
    intro τ hτJ u hu hτu
    have hsub : Icc τ u ⊆ J := Icc_subset_Icc hτJ.1 hu.2
    have hFc := Tower.continuousOn_strainK_integrand D' ξ J hsetξ.cont hξc hxi
    have hFi : IntervalIntegrable
        (fun σ ↦ Tower.symPart (D' σ) (Tower.unitVec (ξ σ))
          (Layer.perp (Tower.unitVec (ξ σ))) / ‖ξ σ‖ ^ 2)
        MeasureTheory.volume τ u := by
      apply (hFc.mono _).intervalIntegrable
      rw [uIcc_of_le hτu]
      exact hsub
    have hbi : IntervalIntegrable
        (fun σ ↦ 2 * (cM * cW) * (‖D σ‖ + (1 / 2) * |Ω σ| + Eown σ))
        MeasureTheory.volume τ u := by
      apply ((continuousOn_const.mul hbndc).mono _).intervalIntegrable
      rw [uIcc_of_le hτu]
      exact hsub
    have hpt : ∀ σ ∈ Icc τ u,
        2 * ‖ξ τ‖ * ‖ξ u‖ * |Tower.symPart (D' σ) (Tower.unitVec (ξ σ))
          (Layer.perp (Tower.unitVec (ξ σ))) / ‖ξ σ‖ ^ 2| ≤
          2 * (cM * cW) * (‖D σ‖ + (1 / 2) * |Ω σ| + Eown σ) := by
      intro σ hσ
      have hσJ : σ ∈ J := hsub hσ
      have hξσ := hξpos σ hσJ
      have hw1 : ‖ξ τ‖ ≤ cM * ‖ξ σ‖ := hmono τ hτJ σ hσJ hσ.1
      have hw2 : ‖ξ u‖ ≤ cW * ‖ξ σ‖ := hwin σ hσJ u hu
      have hwt : ‖ξ τ‖ * ‖ξ u‖ / ‖ξ σ‖ ^ 2 ≤ cM * cW := by
        rw [div_le_iff₀ (by positivity)]
        calc ‖ξ τ‖ * ‖ξ u‖ ≤ (cM * ‖ξ σ‖) * (cW * ‖ξ σ‖) :=
              mul_le_mul hw1 hw2 (norm_nonneg _) (by positivity)
          _ = cM * cW * ‖ξ σ‖ ^ 2 := by ring
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖ξ σ‖ ^ 2)]
      calc 2 * ‖ξ τ‖ * ‖ξ u‖ * (|Tower.symPart (D' σ) (Tower.unitVec (ξ σ))
          (Layer.perp (Tower.unitVec (ξ σ)))| / ‖ξ σ‖ ^ 2)
          = 2 * (‖ξ τ‖ * ‖ξ u‖ / ‖ξ σ‖ ^ 2) * |Tower.symPart (D' σ) (Tower.unitVec (ξ σ))
            (Layer.perp (Tower.unitVec (ξ σ)))| := by
            ring
        _ ≤ 2 * (cM * cW) * (‖D σ‖ + (1 / 2) * |Ω σ| + Eown σ) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hwt (by norm_num))
                (hSD' σ hσJ) (abs_nonneg _)
            positivity
    unfold Tower.strainK
    calc |(-2) * ‖ξ τ‖ * ‖ξ u‖ *
          ∫ σ in τ..u, Tower.symPart (D' σ) (Tower.unitVec (ξ σ))
            (Layer.perp (Tower.unitVec (ξ σ))) / ‖ξ σ‖ ^ 2|
        = 2 * ‖ξ τ‖ * ‖ξ u‖ *
          |∫ σ in τ..u, Tower.symPart (D' σ) (Tower.unitVec (ξ σ))
            (Layer.perp (Tower.unitVec (ξ σ))) /
            ‖ξ σ‖ ^ 2| := by
          norm_num
      _ ≤ 2 * ‖ξ τ‖ * ‖ξ u‖ *
          ∫ σ in τ..u, |Tower.symPart (D' σ) (Tower.unitVec (ξ σ))
            (Layer.perp (Tower.unitVec (ξ σ))) / ‖ξ σ‖ ^ 2| :=
          mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hτu)
            (by positivity)
      _ = ∫ σ in τ..u, 2 * ‖ξ τ‖ * ‖ξ u‖ *
          |Tower.symPart (D' σ) (Tower.unitVec (ξ σ)) (Layer.perp (Tower.unitVec (ξ σ))) /
              ‖ξ σ‖ ^ 2| := by
          norm_num
      _ ≤ ∫ σ in τ..u, 2 * (cM * cW) * (‖D σ‖ + (1 / 2) * |Ω σ| + Eown σ) :=
          intervalIntegral.integral_mono_on hτu (hFi.abs.const_mul _) hbi hpt
      _ = 2 * (cM * cW) * ∫ σ in τ..u, (‖D σ‖ + (1 / 2) * |Ω σ| + Eown σ) := by norm_num
      _ ≤ 2 * (cM * cW) * (ΛD + (1 / 2) * ΛΩ + IE) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (∫ σ in τ..u, (‖D σ‖ + (1 / 2) * |Ω σ| + Eown σ))
              ≤ ∫ σ in t₀..τ', (‖D σ‖ + (1 / 2) * |Ω σ| + Eown σ) :=
                hsubint _ hbndc hbnd0 τ hτJ u hu hτu
            _ = ΛD + (1 / 2) * ΛΩ + IE := by
                rw [intervalIntegral.integral_add (hDi.add (hΩi.const_mul _)) hEi,
                  intervalIntegral.integral_add hDi (hΩi.const_mul _),
                    intervalIntegral.integral_const_mul]
  set Kst := 2 * (cM * cW) * (ΛD + (1 / 2) * ΛΩ + IE)
  have hKst0 : 0 ≤ Kst := by positivity
  have hframe : ∀ τ ∈ J, ∀ u ∈ J, τ ≤ u →
      Φ' τ u (Layer.perp (Tower.unitVec (ξ u))) =
        (Tower.stretchG ξ τ u)⁻¹ • Layer.perp (Tower.unitVec (ξ τ)) ∧
      Φ' τ u (Tower.unitVec (ξ u)) = Tower.stretchG ξ τ u • Tower.unitVec (ξ τ) +
        Tower.strainK D' ξ τ u •
        Layer.perp (Tower.unitVec (ξ τ)) := by
    intro τ hτJ u hu hτu
    obtain ⟨hi, hii⟩ := Tower.flow_apply_unitVec_frame D' Φ' ξ t₀ τ' hsetξ τ hτJ u hu hτu
    have hG : 0 < Tower.stretchG ξ τ u := by
      unfold Tower.stretchG
      exact div_pos (hξpos u hu) (hξpos τ hτJ)
    have hG0 : Tower.stretchG ξ τ u ≠ 0 := hG.ne'
    have hinv := Layer.linPropagator_inv D' t₀ τ' hsetξ.cont Φ' hsetξ.flow u hu τ hτJ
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
        Tower.unitVec (ξ τ) + Tower.strainK D' ξ τ u •
          ((Tower.stretchG ξ τ u)⁻¹ • Layer.perp (Tower.unitVec (ξ τ))) :=
      sub_eq_iff_eq_add.mp e2
    refine ⟨hTp, ?_⟩
    have h4 : Φ' τ u (Tower.unitVec (ξ u)) =
        Tower.stretchG ξ τ u • ((Tower.stretchG ξ τ u)⁻¹ • Φ' τ u (Tower.unitVec (ξ u))) := by
      rw [smul_smul, mul_inv_cancel₀ hG0, one_smul]
    rw [h4, e3, smul_add, smul_smul, smul_smul,
      show Tower.stretchG ξ τ u * Tower.strainK D' ξ τ u * (Tower.stretchG ξ τ u)⁻¹ =
        Tower.strainK D' ξ τ u from by field_simp]
  have htransport : ∀ u ∈ J, ∀ c : R2,
      inner ℝ c (ζ u) = inner ℝ (ξ u) c - ∫ τ in t₀..u, inner ℝ (Nf τ (Φ' τ u c)) (ζ τ) := by
    intro u hu c
    have hderiv : ∀ τ ∈ J, HasDerivWithinAt (fun τ ↦ inner ℝ (Φ' τ u c) (ζ τ))
        (-(inner ℝ (Nf τ (Φ' τ u c)) (ζ τ))) J τ := by
      intro τ hτ
      have h1 : HasDerivWithinAt (fun τ ↦ Φ' τ u c) (D' τ (Φ' τ u c)) J τ := by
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
      (hDu.clm_apply (hΦ'c u hu c)).inner hζc
    have hint : IntervalIntegrable (fun τ ↦ -(inner ℝ (Nf τ (Φ' τ u c)) (ζ τ)))
        MeasureTheory.volume t₀ u := by
      apply (hIc.neg.mono _).intervalIntegrable
      rw [uIcc_of_le hu.1]
      exact hsub
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 hcont_h
      (fun τ hτ ↦ (hderiv τ (hsub (Ioo_subset_Icc_self hτ))).hasDerivAt
        (Icc_mem_nhds hτ.1 (lt_of_lt_of_le hτ.2 hu.2))) hint
    rw [intervalIntegral.integral_neg] at hftc
    have hu0 : inner ℝ (Φ' u u c) (ζ u) = inner ℝ c (ζ u) := by
      rw [hsetξ.flow.init u hu, ContinuousLinearMap.id_apply]
    have ht0 : inner ℝ (Φ' t₀ u c) (ζ t₀) = inner ℝ (ξ u) c := by
      rw [hζ0, real_inner_comm, Tower.inner_flow_eq D' Φ' ξ t₀ τ' hsetξ u hu t₀ ht₀J c]
    rw [hu0, ht0] at hftc
    linarith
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
          Tower.frame2D_facts_aux_inner_self_perp,
        mul_zero]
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
      have hin : |inner ℝ (Ef τ (Layer.perp (Tower.unitVec (ξ τ)))) (ζ τ)| ≤ Eown τ * Z := by
        calc |inner ℝ (Ef τ (Layer.perp (Tower.unitVec (ξ τ)))) (ζ τ)|
            ≤ ‖Ef τ (Layer.perp (Tower.unitVec (ξ τ)))‖ * ‖ζ τ‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖Ef τ‖ * ‖Layer.perp (Tower.unitVec (ξ τ))‖) * ‖ζ τ‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ Eown τ * Z := by
              rw [Tower.frame2D_facts_aux_norm_perp, hunit τ hτJ, mul_one]
              exact mul_le_mul (hEfle τ hτJ) (hZ τ hτJ) (norm_nonneg _) (hEown0 τ hτJ)
      calc |(Tower.stretchG ξ τ u)⁻¹| * |inner ℝ (Ef τ (Layer.perp (Tower.unitVec (ξ τ)))) (ζ τ)|
          ≤ cM * (Eown τ * Z) := mul_le_mul hGinv hin (abs_nonneg _) hE2pos.le
        _ = cM * Z * Eown τ := by ring
    have hbi : IntervalIntegrable (fun τ ↦ cM * Z * Eown τ) MeasureTheory.volume t₀ u := by
      apply ((continuousOn_const.mul hEc).mono _).intervalIntegrable
      rw [uIcc_of_le hu.1]
      exact Icc_subset_Icc le_rfl hu.2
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
      have hKle := hKbound τ hτJ u hu hτ.2
      have hδτ := hδ τ hτJ
      have hin1 : |inner ℝ (Ef τ (Tower.unitVec (ξ τ))) (ζ τ)| ≤ Eown τ * Z := by
        calc |inner ℝ (Ef τ (Tower.unitVec (ξ τ))) (ζ τ)|
            ≤ ‖Ef τ (Tower.unitVec (ξ τ))‖ * ‖ζ τ‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖Ef τ‖ * ‖Tower.unitVec (ξ τ)‖) * ‖ζ τ‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ Eown τ * Z := by
              rw [hunit τ hτJ, mul_one]
              exact mul_le_mul (hEfle τ hτJ) (hZ τ hτJ) (norm_nonneg _) (hEown0 τ hτJ)
      have hin2 : |inner ℝ (Ef τ (Layer.perp (Tower.unitVec (ξ τ)))) (ζ τ)| ≤ Eown τ * Z := by
        calc |inner ℝ (Ef τ (Layer.perp (Tower.unitVec (ξ τ)))) (ζ τ)|
            ≤ ‖Ef τ (Layer.perp (Tower.unitVec (ξ τ)))‖ * ‖ζ τ‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖Ef τ‖ * ‖Layer.perp (Tower.unitVec (ξ τ))‖) * ‖ζ τ‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ Eown τ * Z := by
              rw [Tower.frame2D_facts_aux_norm_perp, hunit τ hτJ, mul_one]
              exact mul_le_mul (hEfle τ hτJ) (hZ τ hτJ) (norm_nonneg _) (hEown0 τ hτJ)
      have hsum : |Ω τ * inner ℝ (Layer.perp (Tower.unitVec (ξ τ))) (ζ τ) +
          inner ℝ (Ef τ (Tower.unitVec (ξ τ))) (ζ τ)| ≤
          |Ω τ| * (cM * Z * IE) + Eown τ * Z := by
        calc |Ω τ * inner ℝ (Layer.perp (Tower.unitVec (ξ τ))) (ζ τ) +
              inner ℝ (Ef τ (Tower.unitVec (ξ τ))) (ζ τ)|
            ≤ |Ω τ * inner ℝ (Layer.perp (Tower.unitVec (ξ τ))) (ζ τ)| +
              |inner ℝ (Ef τ (Tower.unitVec (ξ τ))) (ζ τ)| :=
              abs_add_le _ _
          _ ≤ |Ω τ| * (cM * Z * IE) + Eown τ * Z := by
              rw [abs_mul]
              exact add_le_add (mul_le_mul_of_nonneg_left hδτ (abs_nonneg _)) hin1
      calc |Tower.stretchG ξ τ u * (Ω τ * inner ℝ (Layer.perp (Tower.unitVec (ξ τ))) (ζ τ) +
              inner ℝ (Ef τ (Tower.unitVec (ξ τ))) (ζ τ)) +
              Tower.strainK D' ξ τ u * inner ℝ (Ef τ (Layer.perp (Tower.unitVec (ξ τ)))) (ζ τ)|
          ≤ |Tower.stretchG ξ τ u * (Ω τ * inner ℝ (Layer.perp (Tower.unitVec (ξ τ))) (ζ τ) +
              inner ℝ (Ef τ (Tower.unitVec (ξ τ))) (ζ τ))| +
              |Tower.strainK D' ξ τ u * inner ℝ (Ef τ (Layer.perp (Tower.unitVec (ξ τ)))) (ζ τ)| :=
                abs_add_le _ _
        _ = Tower.stretchG ξ τ u * |Ω τ * inner ℝ (Layer.perp (Tower.unitVec (ξ τ))) (ζ τ) +
              inner ℝ (Ef τ (Tower.unitVec (ξ τ))) (ζ τ)| +
              |Tower.strainK D' ξ τ u| *
                  |inner ℝ (Ef τ (Layer.perp (Tower.unitVec (ξ τ)))) (ζ τ)| := by
            rw [abs_mul, abs_mul, abs_of_pos hG]
        _ ≤ cW * (|Ω τ| * (cM * Z * IE) + Eown τ * Z) + Kst * (Eown τ * Z) := by
            apply add_le_add
            · exact mul_le_mul hGle hsum (abs_nonneg _) hE1pos.le
            · exact mul_le_mul hKle hin2 (abs_nonneg _) hKst0
        _ = Z * IE * (cW * cM) * |Ω τ| + Z * (cW + Kst) * Eown τ := by linarith
    have hbc : ContinuousOn (fun τ ↦ Z * IE * (cW * cM) * |Ω τ| +
        Z * (cW + Kst) * Eown τ) J :=
      (continuousOn_const.mul hΩa).add (continuousOn_const.mul hEc)
    have hbi : IntervalIntegrable (fun τ ↦ Z * IE * (cW * cM) * |Ω τ| +
        Z * (cW + Kst) * Eown τ) MeasureTheory.volume t₀ u := by
      apply (hbc.mono _).intervalIntegrable
      rw [uIcc_of_le hu.1]
      exact Icc_subset_Icc le_rfl hu.2
    have hΩiu : IntervalIntegrable (fun τ ↦ |Ω τ|) MeasureTheory.volume t₀ u := by
      apply (hΩa.mono _).intervalIntegrable
      rw [uIcc_of_le hu.1]
      exact Icc_subset_Icc le_rfl hu.2
    have hEiu : IntervalIntegrable Eown MeasureTheory.volume t₀ u := by
      apply (hEc.mono _).intervalIntegrable
      rw [uIcc_of_le hu.1]
      exact Icc_subset_Icc le_rfl hu.2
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
          · have hh := hsubint (fun u ↦ |Ω u|) hΩa (fun u _ ↦ abs_nonneg _) t₀ ht₀J u hu hu.1
            have hnn : 0 ≤ Z * IE * (cW * cM) := by positivity
            exact mul_le_mul_of_nonneg_left hh hnn
          · have hh := hsubint Eown hEc hEown0 t₀ ht₀J u hu hu.1
            have hnn : 0 ≤ Z * (cW + Kst) := by positivity
            exact mul_le_mul_of_nonneg_left hh hnn
      _ = Z * IE * (cW * cM * ΛΩ + cW + Kst) := by ring
  set κ' := IE * (cW * cM * ΛΩ + cW + Kst + cM) with hκ'
  have hdev : ∀ u ∈ J, ‖ζ u - ξ u‖ ≤ κ' * Z := by
    intro u hu
    have hexp := Tower.frame2D_facts_aux_expand (Tower.unitVec (ξ u)) (ζ u) (hunit u hu)
    have hξu : ξ u = ‖ξ u‖ • Tower.unitVec (ξ u) := by
      unfold Tower.unitVec
      rw [smul_smul, mul_one_div_cancel (hξpos u hu).ne', one_smul]
    have step : ζ u - ξ u = (inner ℝ (Tower.unitVec (ξ u)) (ζ u) • Tower.unitVec (ξ u) +
        inner ℝ (Layer.perp (Tower.unitVec (ξ u))) (ζ u) • Layer.perp (Tower.unitVec (ξ u))) -
          ‖ξ u‖ • Tower.unitVec (ξ u) := by
      conv_rhs => rw [← hξu, ← hexp]
    have e1 : ζ u - ξ u = (inner ℝ (Tower.unitVec (ξ u)) (ζ u) - ‖ξ u‖) • Tower.unitVec (ξ u) +
        inner ℝ (Layer.perp (Tower.unitVec (ξ u))) (ζ u) • Layer.perp (Tower.unitVec (ξ u)) := by
      rw [step, sub_smul]
      abel
    rw [e1]
    calc ‖(inner ℝ (Tower.unitVec (ξ u)) (ζ u) - ‖ξ u‖) • Tower.unitVec (ξ u) +
          inner ℝ (Layer.perp (Tower.unitVec (ξ u))) (ζ u) • Layer.perp (Tower.unitVec (ξ u))‖
        ≤ ‖(inner ℝ (Tower.unitVec (ξ u)) (ζ u) - ‖ξ u‖) • Tower.unitVec (ξ u)‖ +
          ‖inner ℝ (Layer.perp (Tower.unitVec (ξ u))) (ζ u) • Layer.perp (Tower.unitVec (ξ u))‖ :=
            norm_add_le _ _
      _ = |inner ℝ (Tower.unitVec (ξ u)) (ζ u) - ‖ξ u‖| +
          |inner ℝ (Layer.perp (Tower.unitVec (ξ u))) (ζ u)| := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              Tower.frame2D_facts_aux_norm_perp,
            hunit u hu, mul_one, mul_one]
      _ ≤ Z * IE * (cW * cM * ΛΩ + cW + Kst) +
          cM * Z * IE := add_le_add (hα u hu) (hδ u hu)
      _ = κ' * Z := by rw [hκ']; ring
  have hκ : κ' ≤ 0.0022 :=
    parent_covector_transport_kappa_aux IE ΛD ΛΩ (cW) (cM) hIE0 hΛD0 hΛΩ0
      hcW.1 hE1 hE2 hEint'
  intro u hu
  exact le_trans (hdev u hu) (mul_le_mul_of_nonneg_right hκ hZ0)

/-- A covector within `0.0022` of a wave vector whose length changes by the factors `cW ≤ 1.1312`
and `cM ≤ 1.000002` changes length by at most `1.16`, in both forms used by
`H2_additive_evaluation`. -/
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

/-- For layer `m`, with the parent's gradient a single shear up to an error of small integral and
the parent's wave vector stretching by at most `exp 0.1231`, there is a covector transported by
`Dlt m` that starts at the parent's wave vector and changes length by at most `1.16`. -/
theorem parent_covector_transport (m : ℕ) (τ' : ℝ) (hτ : T.tIn m ≤ τ')
    (hflow : IsLinPropagator (fun u ↦ T.Dlt m u) (Icc (T.tIn m) τ') (T.Phi m))
    (hcont : ContinuousOn (fun u ↦ T.Dlt m u) (Icc (T.tIn m) τ'))
    (htr : ∀ u ∈ Icc (T.tIn m) τ', tr2 (T.Dlt m u) = 0)
    (hpar : IsDualTransported (fun u ↦ T.Dlt m u -
        (fderiv ℝ (T.uL (m - 1) u) 0)) (Icc (T.tIn m) τ') (T.xi (m - 1)))
    (hDu : ContinuousOn (fun u ↦ fderiv ℝ (T.uL (m - 1) u) 0) (Icc (T.tIn m) τ'))
    (htru : ∀ u ∈ Icc (T.tIn m) τ', tr2 (fderiv ℝ (T.uL (m - 1) u) 0) = 0)
    (hΩc : ContinuousOn (T.Omega (m - 1)) (Icc (T.tIn m) τ'))
    (Eown : ℝ → ℝ) (hEc : ContinuousOn Eown (Icc (T.tIn m) τ'))
    (hE : ∀ u ∈ Icc (T.tIn m) τ',
      ‖fderiv ℝ (T.uL (m - 1) u) 0 -
        (T.Omega (m - 1) u) • ContinuousLinearMap.smulRight (innerSL ℝ (unitVec (T.xi (m - 1) u)))
          (perp (unitVec (T.xi (m - 1) u)))‖ ≤ Eown u)
    (hEint : (∫ u in (T.tIn m)..τ', Eown u) *
      (2 + 3 * ∫ u in (T.tIn m)..τ', (‖T.Dlt m u‖ + |T.Omega (m - 1) u|)) ≤ 2e-3)
    (hxi : ∀ u ∈ Icc (T.tIn m) τ', T.xi (m - 1) u ≠ 0)
    (hwin : ∀ s ∈ Icc (T.tIn m) τ', ∀ u ∈ Icc (T.tIn m) τ',
      ‖T.xi (m - 1) u‖ ≤ Real.exp 0.1231 * ‖T.xi (m - 1) s‖)
    (hmono : ∀ s ∈ Icc (T.tIn m) τ', ∀ u ∈ Icc (T.tIn m) τ', s ≤ u →
      ‖T.xi (m - 1) s‖ ≤ Real.exp 1e-6 * ‖T.xi (m - 1) u‖) :
    ∃ ζ : ℝ → R2, StrainSetting (fun u ↦ T.Dlt m u) (T.Phi m) ζ (T.tIn m) τ' ∧
      ζ (T.tIn m) = T.xi (m - 1) (T.tIn m) ∧
      (∀ s ∈ Icc (T.tIn m) τ', ∀ u ∈ Icc (T.tIn m) τ', ‖ζ u‖ ≤ 1.16 * ‖ζ s‖) ∧
      ∀ s ∈ Icc (T.tIn m) τ', ∀ u ∈ Icc (T.tIn m) τ', ∀ τ ∈ Icc s u,
        ‖ζ s‖ * ‖ζ u‖ ≤ 1.16 * ‖ζ τ‖ ^ 2 := by
  set t₀ := T.tIn m
  set J : Set ℝ := Icc t₀ τ'
  set D : ℝ → (R2 →L[ℝ] R2) := fun u ↦ T.Dlt m u
  set Nf : ℝ → (R2 →L[ℝ] R2) := fun u ↦ fderiv ℝ (T.uL (m - 1) u) 0
  set D' : ℝ → (R2 →L[ℝ] R2) := fun u ↦ D u - Nf u
  set ξ : ℝ → R2 := T.xi (m - 1)
  set Ω : ℝ → ℝ := T.Omega (m - 1)
  set Pf : ℝ → (R2 →L[ℝ] R2) := fun u ↦
    ContinuousLinearMap.smulRight (innerSL ℝ (unitVec (ξ u))) (perp (unitVec (ξ u)))
  set Ef : ℝ → (R2 →L[ℝ] R2) := fun u ↦ Nf u - (Ω u) • Pf u
  have ht₀J : t₀ ∈ J := left_mem_Icc.mpr hτ
  have hAc : ContinuousOn (fun u ↦ -(ContinuousLinearMap.adjoint (D u))) J :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hcont).neg
  obtain ⟨Ψ, hΨ⟩ := linPropagator_exists (fun u ↦ -(ContinuousLinearMap.adjoint (D u))) t₀ τ' hAc
  set ζ : ℝ → R2 := fun u ↦ Ψ u t₀ (ξ t₀)
  have hζdual : IsDualTransported D J ζ := by
    intro u hu
    have h1 := (hΨ.eqn t₀ ht₀J u hu).clm_apply (hasDerivWithinAt_const u J (ξ t₀))
    simp only [ContinuousLinearMap.comp_apply, neg_apply, add_zero, map_zero] at h1
    convert h1 using 1
  have hζ0 : ζ t₀ = ξ t₀ := by
    change Ψ t₀ t₀ (ξ t₀) = ξ t₀
    rw [hΨ.init t₀ ht₀J, ContinuousLinearMap.id_apply]
  have hζne : ∀ u ∈ J, ζ u ≠ 0 := by
    intro u hu hzero
    have hinv := linPropagator_inv (fun u ↦ -(ContinuousLinearMap.adjoint (D u))) t₀ τ' hAc Ψ
        hΨ u hu t₀ ht₀J
    have : ξ t₀ = 0 := by
      have e := congrArg (fun L : R2 →L[ℝ] R2 ↦ L (ξ t₀)) hinv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e
      rw [← e]
      change (Ψ t₀ u) (Ψ u t₀ (ξ t₀)) = 0
      have hz : Ψ u t₀ (ξ t₀) = 0 := hzero
      rw [hz, map_zero]
    exact hxi t₀ ht₀J this
  have hsetζ : StrainSetting D (T.Phi m) ζ t₀ τ' :=
    ⟨hτ, hcont, htr, hflow, hζdual, hζne⟩
  have hD'c : ContinuousOn D' J := hcont.sub hDu
  have htr' : ∀ u ∈ J, tr2 (D' u) = 0 := by
    intro u hu
    change tr2 (T.Dlt m u - fderiv ℝ (T.uL (m - 1) u) 0) = 0
    unfold tr2
    rw [sub_apply, sub_apply, PiLp.sub_apply, PiLp.sub_apply]
    have h1 := htr u hu
    have h2 := htru u hu
    unfold tr2 at h1 h2
    linarith
  obtain ⟨Φ', hΦ'⟩ := linPropagator_exists D' t₀ τ' hD'c
  have hsetξ : StrainSetting D' Φ' ξ t₀ τ' := ⟨hτ, hD'c, htr', hΦ', hpar, hxi⟩
  have hζc : ContinuousOn ζ J := fun u hu ↦ (hζdual u hu).continuousWithinAt
  have hξc : ContinuousOn ξ J := fun u hu ↦ (hpar u hu).continuousWithinAt
  have hE1 : Real.exp 0.1231 ≤ 1.1312 := by cega
  have hE2 : Real.exp 1e-6 ≤ 1.000002 := by cega
  have hdevZ : ∀ Z : ℝ, 0 ≤ Z → (∀ u ∈ J, ‖ζ u‖ ≤ Z) → ∀ u ∈ J, ‖ζ u - ξ u‖ ≤ 0.0022 * Z :=
    fun Z hZ0 hZ ↦ parent_covector_transport_dev_aux t₀ τ' hτ D Nf Φ' ξ ζ Ω Eown (Real.exp 0.1231)
      (Real.exp 1e-6)
      ⟨Real.one_le_exp (by norm_num), hE1⟩ ⟨Real.one_le_exp (by norm_num), hE2⟩ hcont hDu hΩc hEc hE
      hEint hxi hwin hmono hsetξ hζdual hζ0 Z hZ hZ0
  obtain ⟨h3, h4⟩ := parent_covector_transport_close_aux t₀ τ' hτ ξ ζ (Real.exp 0.1231)
      (Real.exp 1e-6)
    ⟨Real.one_le_exp (by norm_num), hE1⟩ ⟨Real.one_le_exp (by norm_num), hE2⟩ hξc hζc hxi
      hwin hmono hdevZ
  exact ⟨ζ, hsetζ, hζ0, h3, h4⟩

end TowerData

end Tower
end BoussinesqBlowup
