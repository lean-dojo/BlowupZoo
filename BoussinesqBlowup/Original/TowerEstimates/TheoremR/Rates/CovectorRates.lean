/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic

public import BoussinesqBlowup.Original.TowerEstimates.Reduced
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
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
import Mathlib.Topology.Sheaves.Init

/-!
# Rates of angles and transported covectors

The angle of a complex path off the negative axis has derivative `Im (z' / z)`
(`argRate_hasDerivWithinAt`), and the relative angle `arg (z w̄)` the difference of two such rates
(`argRate_mul_conj_hasDerivWithinAt`). For a covector transported by `ξ' = -Bᵀ ξ` this gives the
rates of `log |ξ|` and of its angle (`covector_rates`), and `classM_rates` does the same for a unit
covector under a class `M` gradient. It also proves `increment_of_rate` and the polar facts
`tilt_geometry` and `lab_angle_of_tilt`.
-/

public section

noncomputable section
open Real Set MeasureTheory Finset

namespace BoussinesqBlowup
namespace TowerEstimates

open Layer Tower

/-- The angle of a complex path off the negative axis has derivative `Im (z' / z)`. -/
private theorem argRate_hasDerivWithinAt {z : ℝ → ℂ} {z' : ℂ} {S : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z z' S t) (hs : z t ∈ Complex.slitPlane) :
    HasDerivWithinAt (fun s ↦ Complex.arg (z s)) ((z' / z t).im) S t := by
  have h := hz.clog_real hs
  have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t h
  simpa [Function.comp_def, Complex.log_im] using h2

/-- The relative angle `arg (z w̄)` has derivative `Im (z' / z) - Im (w' / w)`. -/
theorem argRate_mul_conj_hasDerivWithinAt {z w : ℝ → ℂ} {z' w' : ℂ} {S : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z z' S t) (hw : HasDerivWithinAt w w' S t)
    (hs : z t * (starRingEnd ℂ) (w t) ∈ Complex.slitPlane) :
    HasDerivWithinAt (fun s ↦ Complex.arg (z s * (starRingEnd ℂ) (w s)))
      ((z' / z t).im - (w' / w t).im) S t := by
  have hw0 : w t ≠ 0 := by aesop
  have hz0 : z t ≠ 0 := by aesop
  have hw' : HasDerivWithinAt (fun s ↦ (starRingEnd ℂ) (w s)) ((starRingEnd ℂ) w') S t := by
    have h := hw.star
    simpa only [Complex.star_def] using h
  have hp : HasDerivWithinAt (fun s ↦ z s * (starRingEnd ℂ) (w s))
      (z' * (starRingEnd ℂ) (w t) + z t * (starRingEnd ℂ) w') S t := hz.mul hw'
  refine (argRate_hasDerivWithinAt hp hs).congr_deriv ?_
  have hcw : (starRingEnd ℂ) (w t) ≠ 0 := (map_ne_zero _).mpr hw0
  have hsplit : (z' * (starRingEnd ℂ) (w t) + z t * (starRingEnd ℂ) w') /
      (z t * (starRingEnd ℂ) (w t)) =
      z' / z t + (starRingEnd ℂ) w' / (starRingEnd ℂ) (w t) := by grind
  rw [hsplit, Complex.add_im, ← map_div₀, Complex.conj_im]
  ring

/-- A planar path seen as a complex path has the matching derivative. -/
theorem argRate_mk_hasDerivWithinAt {ξ : ℝ → R2} {v : R2} {S : Set ℝ} {t : ℝ}
    (hξ : HasDerivWithinAt ξ v S t) :
    HasDerivWithinAt (fun s ↦ (⟨ξ s 0, ξ s 1⟩ : ℂ)) ⟨v 0, v 1⟩ S t := by
  have hc : ∀ i : Fin 2, HasDerivWithinAt (fun s ↦ ξ s i) (v i) S t := fun i ↦ by
    have h := hξ.inner ℝ (hasDerivWithinAt_const t S (e i))
    have hcoord : ∀ w : R2, inner ℝ w (e i) = w i := fun w ↦ by
      rw [inner_coord]; fin_cases i <;> simp [e]
    simp only [inner_zero_right, zero_add, hcoord] at h
    exact h
  have h := (hc 0).ofReal_comp.add ((hc 1).ofReal_comp.mul_const Complex.I)
  have hfun : (fun s ↦ (⟨ξ s 0, ξ s 1⟩ : ℂ)) = fun s ↦
      ((ξ s 0 : ℝ) : ℂ) + ((ξ s 1 : ℝ) : ℂ) * Complex.I := by
    funext s; exact Complex.mk_eq_add_mul_I _ _
  rw [hfun, Complex.mk_eq_add_mul_I]
  exact h

/-- `Im (v / ξ) = det(ξ, v) / |ξ|^2` for planar vectors seen as complex numbers. -/
private theorem argRate_im_div (ξ v : R2) (hξ : ξ ≠ 0) :
    ((⟨v 0, v 1⟩ : ℂ) / ⟨ξ 0, ξ 1⟩).im = det2 ξ v / ‖ξ‖ ^ 2 := by
  have hn : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := normSq_coord ξ
  have hpos : 0 < ξ 0 ^ 2 + ξ 1 ^ 2 := by
    rw [← hn]; exact pow_pos (norm_pos_iff.mpr hξ) 2
  rw [Complex.div_im, hn]
  unfold det2
  simp only [Complex.normSq_mk]
  field_simp

/-- If `v = -Bᵀ ξ`, then `det(ξ, v) = -ξ · B ξ^⊥` and `ξ · v = -ξ · B ξ`. -/
private theorem argRate_transport (B : R2 →L[ℝ] R2) (ξ v : R2)
    (hv : ∀ y, inner ℝ v y = -inner ℝ ξ (B y)) :
    det2 ξ v = -inner ℝ ξ (B (perp ξ)) ∧ inner ℝ ξ v = -inner ℝ ξ (B ξ) := by
  constructor
  · rw [← frame2D_facts_aux_inner_perp_left, real_inner_comm, hv]
  · rw [real_inner_comm, hv]

/-- The rates `-ξ · B ξ^⊥ / |ξ|^2` and `-ξ · B ξ / |ξ|^2` depend only on the direction of `ξ`. -/
theorem argRate_unit (B : R2 →L[ℝ] R2) (ξ : R2) (hξ : ξ ≠ 0) :
    -inner ℝ ξ (B (perp ξ)) / ‖ξ‖ ^ 2 = -inner ℝ (unitVec ξ) (B (perp (unitVec ξ))) ∧
      -inner ℝ ξ (B ξ) / ‖ξ‖ ^ 2 = -inner ℝ (unitVec ξ) (B (unitVec ξ)) := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  rw [frame2D_facts_aux_perp_unitVec]
  unfold unitVec
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
  constructor <;> field_simp

/-- `|ξ|` has derivative `ξ · ξ' / |ξ|` where `ξ ≠ 0`. -/
private theorem argRate_norm_hasDerivWithinAt {ξ : ℝ → R2} {v : R2} {S : Set ℝ} {t : ℝ}
    (hξ : HasDerivWithinAt ξ v S t) (h0 : ξ t ≠ 0) :
    HasDerivWithinAt (fun s ↦ ‖ξ s‖) (inner ℝ (ξ t) v / ‖ξ t‖) S t := by
  have h2 := hξ.norm_sq
  have hpos : 0 < ‖ξ t‖ := norm_pos_iff.mpr h0
  have h3 := h2.sqrt (by positivity)
  have hfun : (fun s ↦ Real.sqrt ((‖ξ ·‖ ^ 2) s)) = fun s ↦ ‖ξ s‖ := by norm_num
  rw [hfun] at h3
  convert h3 using 1
  rw [Real.sqrt_sq hpos.le]
  field_simp

/-- `log |ξ|` has derivative `ξ · ξ' / |ξ|^2` where `ξ ≠ 0`. -/
private theorem argRate_logNorm_hasDerivWithinAt {ξ : ℝ → R2} {v : R2} {S : Set ℝ} {t : ℝ}
    (hξ : HasDerivWithinAt ξ v S t) (h0 : ξ t ≠ 0) :
    HasDerivWithinAt (fun s ↦ Real.log ‖ξ s‖) (inner ℝ (ξ t) v / ‖ξ t‖ ^ 2) S t := by
  have hpos : 0 < ‖ξ t‖ := norm_pos_iff.mpr h0
  have h := (argRate_norm_hasDerivWithinAt hξ h0).log hpos.ne'
  convert h using 1
  field_simp

/-- Polar form of a nonzero planar vector, and the angle of `v` rotated by `-π/2` is `arg v - π/2`
when `arg v > -π/2`. -/
theorem tilt_geometry (v : R2) (hv : v ≠ 0) :
    v 0 = ‖v‖ * Real.cos (Complex.arg ⟨v 0, v 1⟩) ∧ v 1 = ‖v‖ * Real.sin (Complex.arg ⟨v 0, v 1⟩) ∧
    (-(Real.pi / 2) < Complex.arg ⟨v 0, v 1⟩ →
      Complex.arg (⟨v 0, v 1⟩ * (starRingEnd ℂ) Complex.I) = Complex.arg ⟨v 0, v 1⟩ -
        Real.pi / 2) := by
  set z : ℂ := ⟨v 0, v 1⟩ with hz
  have hnorm : ‖z‖ = ‖v‖ := by
    have h1 : ‖z‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [Complex.sq_norm, hz, Complex.normSq_mk, normSq_coord]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hz0 : z ≠ 0 := by
    intro h; apply hn; rw [← hnorm, h, norm_zero]
  have hre : z.re = v 0 := rfl
  have him : z.im = v 1 := rfl
  refine ⟨?_, ?_, fun hφ ↦ ?_⟩
  · rw [Complex.cos_arg hz0, hnorm, hre, mul_div_cancel₀ _ hn]
  · rw [Complex.sin_arg, hnorm, him, mul_div_cancel₀ _ hn]
  · rw [Complex.conj_I]
    have h := (Complex.arg_mul_eq_add_arg_iff hz0 (neg_ne_zero.2 Complex.I_ne_zero)).2
    rw [Complex.arg_neg_I] at h
    have hle := Complex.arg_le_pi z
    rw [h ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]
    ring

/-- Rates of a covector transported by `ξ' = -Bᵀ ξ`: `log |ξ|` has derivative `-ξ̂ · B ξ̂`, and the
angle of `ξ` has derivative `-ξ̂ · B ξ̂^⊥`. -/
theorem covector_rates {ξ : ℝ → R2} {B : R2 →L[ℝ] R2} {S : Set ℝ} {t : ℝ}
    (hξ : HasDerivWithinAt ξ (-(ContinuousLinearMap.adjoint B (ξ t))) S t) (h0 : ξ t ≠ 0) :
    HasDerivWithinAt (fun s ↦ Real.log ‖ξ s‖) (-inner ℝ (unitVec (ξ t)) (B (unitVec (ξ t)))) S t ∧
    (((⟨(-(ContinuousLinearMap.adjoint B (ξ t))) 0,
      (-(ContinuousLinearMap.adjoint B (ξ t))) 1⟩ : ℂ) /
          ⟨ξ t 0, ξ t 1⟩).im = -inner ℝ (unitVec (ξ t)) (B (perp (unitVec (ξ t))))) ∧
    ((⟨ξ t 0, ξ t 1⟩ : ℂ) ∈ Complex.slitPlane →
      HasDerivWithinAt (fun s ↦ Complex.arg ⟨ξ s 0, ξ s 1⟩)
        (-inner ℝ (unitVec (ξ t)) (B (perp (unitVec (ξ t))))) S t) := by
  set v : R2 := -(ContinuousLinearMap.adjoint B (ξ t)) with hv
  have hdual : ∀ y, inner ℝ v y = -inner ℝ (ξ t) (B y) := fun y ↦ by
    rw [hv, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  obtain ⟨hdet, hinn⟩ := argRate_transport B (ξ t) v hdual
  obtain ⟨hu1, hu2⟩ := argRate_unit B (ξ t) h0
  have him : ((⟨v 0, v 1⟩ : ℂ) / ⟨ξ t 0, ξ t 1⟩).im =
      -inner ℝ (unitVec (ξ t)) (B (perp (unitVec (ξ t)))) := by
    rw [argRate_im_div (ξ t) v h0, hdet, hu1]
  refine ⟨?_, him, fun hs ↦ ?_⟩
  · have h := argRate_logNorm_hasDerivWithinAt hξ h0
    rw [hinn, hu2] at h
    exact h
  · have h := argRate_hasDerivWithinAt (argRate_mk_hasDerivWithinAt hξ) hs
    rw [him] at h
    exact h

/-- The operator `Jop` is rotation by a right angle. -/
theorem classM_rates_J_aux (x : R2) : Jop x = perp x := by
  ext i
  fin_cases i <;>
    simp [Jop, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_coord, e, perp]

/-- The two pairings of a shear `Ω (u · x) u^⊥` with a vector `w` and with `w^⊥`. -/
private theorem classM_rates_P_aux (Ω : ℝ) (u w : R2) :
    inner ℝ w ((Ω • ContinuousLinearMap.smulRight (innerSL ℝ u) (perp u)) w) =
      Ω * (inner ℝ u w * det2 u w) ∧
    inner ℝ w ((Ω • ContinuousLinearMap.smulRight (innerSL ℝ u) (perp u)) (perp w)) =
      -(Ω * det2 w u ^ 2) := by
  have h1 : inner ℝ w (perp u) = det2 u w := by
    rw [real_inner_comm, frame2D_facts_aux_inner_perp_left]
  have h2 : inner ℝ u (perp w) = det2 w u := by
    rw [real_inner_comm, frame2D_facts_aux_inner_perp_left]
  have h3 : det2 u w = -det2 w u := by unfold det2; ring
  constructor
  · simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_smul_right, h1]
  · simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_smul_right, h1, h2, h3]
    ring

/-- The rates of a unit covector `w` under a class `M` gradient with rate `a` and shears
`Ωᵢ (vᵢ · x) vᵢ^⊥`: the stretching rate is `∑ Ωᵢ (vᵢ · w) det(w, vᵢ)` and the turning rate is
`a + ∑ Ωᵢ det(w, vᵢ)^2`. -/
theorem classM_rates (a : ℝ) (Ωv : ℕ → ℝ) (v : ℕ → R2) (m : ℕ) (w : R2) (hw : ‖w‖ = 1) :
    -inner ℝ w (classMGradient a Ωv v m w) = ∑ i ∈ Finset.range m,
      Ωv i * (inner ℝ (v i) w * det2 w (v i)) ∧
    -inner ℝ w (classMGradient a Ωv v m (perp w)) = a + ∑ i ∈ Finset.range m,
      Ωv i * det2 w (v i) ^ 2 := by
  have hww : inner ℝ w w = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have hpp : perp (perp w) = -w := by
    ext i; fin_cases i <;> simp [(frame2D_facts_aux_perp_coord _).1,
        (frame2D_facts_aux_perp_coord _).2]
  constructor
  · unfold classMGradient
    rw [add_apply, _root_.sum_apply, inner_add_right, inner_sum,
      smul_apply, classM_rates_J_aux, inner_smul_right, frame2D_facts_aux_inner_self_perp,
      mul_zero, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(classM_rates_P_aux (Ωv i) (v i) w).1]
    have : det2 (v i) w = -det2 w (v i) := by unfold det2; ring
    rw [this]; ring
  · unfold classMGradient
    rw [add_apply, _root_.sum_apply, inner_add_right, inner_sum,
      smul_apply, classM_rates_J_aux, hpp, inner_smul_right, inner_neg_right, hww,
      neg_add, ← Finset.sum_neg_distrib]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(classM_rates_P_aux (Ωv i) (v i) w).2]; ring

/-- A continuous function whose derivative stays in `[lo, hi]` inside `[a, b]` changes by between
`lo (u - a)` and `hi (u - a)`. -/
theorem increment_of_rate (f : ℝ → ℝ) (a b lo hi : ℝ) (hcont : ContinuousOn f (Icc a b))
    (hd : ∀ u ∈ Ioo a b, ∃ r, HasDerivAt f r u ∧ lo ≤ r ∧ r ≤ hi) :
    ∀ u ∈ Icc a b, lo * (u - a) ≤ f u - f a ∧ f u - f a ≤ hi * (u - a) := by
  intro u hu
  have hcu : ContinuousOn f (Icc a u) := hcont.mono (Icc_subset_Icc_right hu.2)
  have hdu : ∀ x ∈ Ioo a u, DifferentiableAt ℝ f x := fun x hx ↦
    (hd x ⟨hx.1, hx.2.trans_le hu.2⟩).choose_spec.1.differentiableAt
  have hder : ∀ x ∈ Ioo a u, lo ≤ deriv f x ∧ deriv f x ≤ hi := fun x hx ↦ by
    obtain ⟨r, hr, h1, h2⟩ := hd x ⟨hx.1, hx.2.trans_le hu.2⟩
    rw [hr.deriv]; exact ⟨h1, h2⟩
  rcases eq_or_lt_of_le hu.1 with hau | _
  · subst hau; simp
  constructor
  · have h := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc a u) hcu
      (fun x hx ↦ (hdu x (by simpa [interior_Icc] using hx)).differentiableWithinAt)
      (fun x hx ↦ (hder x (by simpa [interior_Icc] using hx)).1) a (left_mem_Icc.2 hu.1) u
        (right_mem_Icc.2 hu.1) hu.1
    linarith
  · have h := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc a u) hcu
      (fun x hx ↦ (hdu x (by simpa [interior_Icc] using hx)).differentiableWithinAt)
      (fun x hx ↦ (hder x (by simpa [interior_Icc] using hx)).2) a (left_mem_Icc.2 hu.1) u
        (right_mem_Icc.2 hu.1) hu.1
    linarith

/-- A nonzero planar vector is a nonzero complex number. -/
theorem lab_angle_of_tilt_aux_ne (v : R2) (hv : v ≠ 0) : (⟨v 0, v 1⟩ : ℂ) ≠ 0 := by
  intro hz
  apply hv
  have h := Complex.ext_iff.1 hz
  simp only [Complex.zero_re, Complex.zero_im] at h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2

/-- If the tilt `τ = arg (v e^{-iπ/2})` satisfies `|τ| < π/2`, then `arg v = τ + π/2` and
`v̂ = -sin τ e₀ + cos τ e₁`. -/
theorem lab_angle_of_tilt (v : R2) (hv : v ≠ 0)
    (hτ : |Complex.arg (⟨v 0, v 1⟩ * (starRingEnd ℂ) Complex.I)| < Real.pi / 2) :
    Complex.arg ⟨v 0, v 1⟩ = Complex.arg (⟨v 0, v 1⟩ * (starRingEnd ℂ) Complex.I) + Real.pi / 2 ∧
    unitVec v = (-Real.sin (Complex.arg (⟨v 0, v 1⟩ * (starRingEnd ℂ) Complex.I))) • e 0 +
      Real.cos (Complex.arg (⟨v 0, v 1⟩ * (starRingEnd ℂ) Complex.I)) • e 1 := by
  obtain ⟨h0, h1, -⟩ := tilt_geometry v hv
  have hz0 := lab_angle_of_tilt_aux_ne v hv
  set z : ℂ := ⟨v 0, v 1⟩
  set τ : ℝ := Complex.arg (z * (starRingEnd ℂ) Complex.I) with hτdef
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hw0 : z * (starRingEnd ℂ) Complex.I ≠ 0 :=
    mul_ne_zero hz0 (by rw [Complex.conj_I]; exact neg_ne_zero.2 Complex.I_ne_zero)
  have hzI : z * (starRingEnd ℂ) Complex.I * Complex.I = z := by
    rw [Complex.conj_I, mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, mul_one]
  have harg : Complex.arg z = τ + Real.pi / 2 := by
    have hτ' := abs_lt.1 hτ
    have h := (Complex.arg_mul_eq_add_arg_iff hw0 Complex.I_ne_zero).2
      ⟨by rw [Complex.arg_I]; linarith [Real.pi_pos], by rw [Complex.arg_I]; linarith [Real.pi_pos]⟩
    rw [Complex.arg_I, hzI] at h
    exact h
  refine ⟨harg, ?_⟩
  have hc : Real.cos (Complex.arg z) = -Real.sin τ := by rw [harg, Real.cos_add_pi_div_two]
  have hs : Real.sin (Complex.arg z) = Real.cos τ := by rw [harg, Real.sin_add_pi_div_two]
  rw [hc] at h0
  rw [hs] at h1
  unfold unitVec
  ext i
  fin_cases i
  · simp [e, h0]; field_simp
  · simp [e, h1]; field_simp

/-- The unit vector of `v` is `(cos arg v, sin arg v)`. -/
theorem relAngle_eq_sub_aux_unit (v : R2) (hv : v ≠ 0) :
    unitVec v 0 = Real.cos (Complex.arg ⟨v 0, v 1⟩) ∧
    unitVec v 1 = Real.sin (Complex.arg ⟨v 0, v 1⟩) := by
  obtain ⟨h0, h1, -⟩ := tilt_geometry v hv
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have key : ∀ a c : ℝ, a = ‖v‖ * c → 1 / ‖v‖ * a = c := fun a c h ↦ by rw [h]; field_simp
  unfold unitVec
  constructor
  · rw [PiLp.smul_apply, smul_eq_mul]; exact key _ _ h0
  · rw [PiLp.smul_apply, smul_eq_mul]; exact key _ _ h1

end TowerEstimates
end BoussinesqBlowup
