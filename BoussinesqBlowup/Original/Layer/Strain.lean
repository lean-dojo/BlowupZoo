/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic

public import BoussinesqBlowup.Original.Layer.Objects
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Order.Archimedean.Real.Hom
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
# Strain and the transport Jacobian in the plane

Plane geometry for a traceless velocity gradient `B` with linear flow `Φ` and a covector `ξ`
transported by `-Bᵀ`. In this `StrainSetting` the flow has determinant one and preserves the pairing
with `ξ` (`inner_flow_eq`, `det2_flow_eq_one`). In the frame of `ξ̂` and `ξ̂^⊥`, `Φ` stretches
the cross direction by `stretchG` and shears by `strainK`, the integrated strain rate
(`flow_apply_unitVec_frame`), so `‖Φ‖ ≤ max (G, 1/G) + |K|` (`norm_flow_le`). Extension.lean turns
this into the Jacobian bounds of the tower layers.
-/

public section

noncomputable section
open Real Set MeasureTheory

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- The determinant `v_0 w_1 - v_1 w_0` of two vectors of the plane. -/
@[expose] def det2 (v w : R2) : ℝ := v 0 * w 1 - v 1 * w 0

/-- The trace of a linear map of the plane. -/
@[expose] def tr2 (A : R2 →L[ℝ] R2) : ℝ := A (e 0) 0 + A (e 1) 1

/-- The unit vector `v / ‖v‖`. -/
@[expose] def unitVec (v : R2) : R2 := (1 / ‖v‖) • v

/-- The symmetric part `(⟨B u, v⟩ + ⟨u, B v⟩) / 2` of a linear map, as a bilinear form. -/
@[expose] def symPart (B : R2 →L[ℝ] R2) (u v : R2) : ℝ := (inner ℝ (B u) v + inner ℝ u (B v)) / 2

/-- `ξ` is transported by the dual flow of `B` on `J`, that is `ξ' = -Bᵀ ξ`. -/
@[expose] def IsDualTransported (B : ℝ → (R2 →L[ℝ] R2)) (J : Set ℝ) (ξ : ℝ → R2) : Prop :=
  ∀ t ∈ J, HasDerivWithinAt ξ (-(ContinuousLinearMap.adjoint (B t)) (ξ t)) J t

/-- A linear map of the plane applied to `v` in coordinates. -/
theorem clm_apply_eq_coord (N : R2 →L[ℝ] R2) (v : R2) (i : Fin 2) :
    N v i = v 0 * N (e 0) i + v 1 * N (e 1) i := by
  conv_lhs => rw [eq_smul_e_add_smul_e v]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- The identity `det (N ξ, η) + det (ξ, N η) = tr N · det (ξ, η)`. -/
theorem det2_apply_add_det2_apply (N : R2 →L[ℝ] R2) (ξ η : R2) :
    det2 (N ξ) η + det2 ξ (N η) = tr2 N * det2 ξ η := by
  unfold det2 tr2
  simp only [clm_apply_eq_coord N ξ, clm_apply_eq_coord N η]
  ring

/-- A function with zero derivative within `[a, b]` is constant there. -/
private theorem eq_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) t) : ∀ t ∈ Icc a b, f t = f a :=
  constant_of_has_deriv_right_zero (fun t ht ↦ (hf t ht).continuousWithinAt) fun t ht ↦
    (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- A coordinate of a differentiable path of the plane has the coordinate of the derivative as its
derivative. -/
theorem hasDerivWithinAt_apply_coord {u : ℝ → R2} {u' : R2} {s : Set ℝ} {x : ℝ}
    (hu : HasDerivWithinAt u u' s x) (i : Fin 2) :
    HasDerivWithinAt (fun τ ↦ u τ i) (u' i) s x := by
  exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt).comp_hasDerivWithinAt x hu

/-- The product rule for the determinant of two paths of the plane. -/
theorem hasDerivWithinAt_det2 {u v : ℝ → R2} {u' v' : R2} {s : Set ℝ} {x : ℝ}
    (hu : HasDerivWithinAt u u' s x) (hv : HasDerivWithinAt v v' s x) :
    HasDerivWithinAt (fun τ ↦ det2 (u τ) (v τ)) (det2 u' (v x) + det2 (u x) v') s x := by
  unfold det2
  have h := ((hasDerivWithinAt_apply_coord hu 0).mul (hasDerivWithinAt_apply_coord hv 1)).sub
    ((hasDerivWithinAt_apply_coord hu 1).mul (hasDerivWithinAt_apply_coord hv 0))
  exact h.congr_deriv (by ring)

/-- The adjoint of a linear map of the plane has the same trace. -/
theorem tr2_adjoint (M : R2 →L[ℝ] R2) :
    tr2 (ContinuousLinearMap.adjoint M) = tr2 M := by
  unfold tr2
  have h : ∀ (i : Fin 2) (w : R2), w i = inner ℝ w (e i) := by
    intro i w
    unfold e
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [h 0 ((ContinuousLinearMap.adjoint M) (e 0)), h 1 ((ContinuousLinearMap.adjoint M) (e 1)),
    h 0 (M (e 0)), h 1 (M (e 1)), ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm (e 0), real_inner_comm (e 1)]

/-- The stretch factor `‖ξ t‖ / ‖ξ s‖` of the covector between `s` and `t`. -/
@[expose] def stretchG (ξ : ℝ → R2) (s t : ℝ) : ℝ := ‖ξ t‖ / ‖ξ s‖

/-- The integrated shear between `s` and `t`: `-2 ‖ξ s‖ ‖ξ t‖ ∫ symPart B (ξ̂, ξ̂^⊥) / ‖ξ‖^2`. -/
@[expose] def strainK (B : ℝ → (R2 →L[ℝ] R2)) (ξ : ℝ → R2) (s t : ℝ) : ℝ :=
  -2 * ‖ξ s‖ * ‖ξ t‖ *
    ∫ τ in s..t, symPart (B τ) (unitVec (ξ τ)) (perp (unitVec (ξ τ))) / ‖ξ τ‖ ^ 2

/-- The setting of the strain lemmas on `[s₀, s₁]`: a continuous traceless gradient `B`, its linear
flow `Φ`, and a nonvanishing covector `ξ` transported by the dual flow. -/
structure StrainSetting (B : ℝ → (R2 →L[ℝ] R2)) (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (ξ : ℝ → R2)
    (s₀ s₁ : ℝ) : Prop where
  /-- The interval is ordered. -/
  le : s₀ ≤ s₁
  /-- The velocity gradient is continuous. -/
  cont : ContinuousOn B (Icc s₀ s₁)
  /-- The velocity gradient has trace zero. -/
  traceless : ∀ t ∈ Icc s₀ s₁, tr2 (B t) = 0
  /-- `Φ` is the propagator of `B`. -/
  flow : IsLinPropagator B (Icc s₀ s₁) Φ
  /-- `ξ` is dual transported by `B`. -/
  dual : IsDualTransported B (Icc s₀ s₁) ξ
  /-- `ξ` does not vanish. -/
  ne : ∀ t ∈ Icc s₀ s₁, ξ t ≠ 0

/-- The flow preserves the pairing with the transported covector: `⟨ξ t, Φ t s x⟩ = ⟨ξ s, x⟩`. -/
theorem inner_flow_eq (B : ℝ → (R2 →L[ℝ] R2)) (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (ξ : ℝ → R2)
    (s₀ s₁ : ℝ) (h : StrainSetting B Φ ξ s₀ s₁) :
    ∀ s ∈ Icc s₀ s₁, ∀ t ∈ Icc s₀ s₁, ∀ x : R2, inner ℝ (ξ t) (Φ t s x) = inner ℝ (ξ s) x := by
  intro s hs t ht x
  set J := Icc s₀ s₁
  have hΦx : ∀ τ ∈ J, HasDerivWithinAt (fun τ ↦ Φ τ s x) ((B τ) (Φ τ s x)) J τ := by
    intro τ hτ
    have h1 := (h.flow.eqn s hs τ hτ).clm_apply (hasDerivWithinAt_const τ J x)
    simpa using h1
  have hf : ∀ τ ∈ J, HasDerivWithinAt (fun τ ↦ inner ℝ (ξ τ) (Φ τ s x)) 0 J τ := by
    intro τ hτ
    have h1 := (h.dual τ hτ).inner ℝ (hΦx τ hτ)
    refine h1.congr_deriv ?_
    rw [inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
    ring
  have hc := eq_of_hasDerivWithinAt_zero hf
  rw [hc t ht, ← hc s hs, h.flow.init s hs]
  rfl

/-- The flow of a traceless gradient has determinant one. -/
private theorem det2_flow_eq_one (B : ℝ → (R2 →L[ℝ] R2)) (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (ξ : ℝ → R2)
    (s₀ s₁ : ℝ) (h : StrainSetting B Φ ξ s₀ s₁) :
    ∀ s ∈ Icc s₀ s₁, ∀ t ∈ Icc s₀ s₁, det2 (Φ t s (e 0)) (Φ t s (e 1)) = 1 := by
  intro s hs t ht
  set J := Icc s₀ s₁
  have hΦx : ∀ x : R2, ∀ τ ∈ J, HasDerivWithinAt (fun τ ↦ Φ τ s x) ((B τ) (Φ τ s x)) J τ := by
    intro x τ hτ
    have h1 := (h.flow.eqn s hs τ hτ).clm_apply (hasDerivWithinAt_const τ J x)
    simpa using h1
  have hf : ∀ τ ∈ J, HasDerivWithinAt (fun τ ↦ det2 (Φ τ s (e 0)) (Φ τ s (e 1))) 0 J τ := by
    intro τ hτ
    have h1 := hasDerivWithinAt_det2 (hΦx (e 0) τ hτ) (hΦx (e 1) τ hτ)
    refine h1.congr_deriv ?_
    rw [det2_apply_add_det2_apply, h.traceless τ hτ, zero_mul]
  have hc := eq_of_hasDerivWithinAt_zero hf
  rw [hc t ht, ← hc s hs, h.flow.init s hs]
  unfold det2
  simp [e]

/-- The coordinates of `v^⊥ = (-v_1, v_0)`. -/
theorem frame2D_facts_aux_perp_coord (v : R2) : perp v 0 = -(v 1) ∧ perp v 1 = v 0 := by
  unfold perp
  simp [e]

/-- `⟨v^⊥, w⟩ = det (v, w)`. -/
theorem frame2D_facts_aux_inner_perp_left (v w : R2) : inner ℝ (perp v) w = det2 v w := by
  rw [inner_coord, (frame2D_facts_aux_perp_coord v).1,
    (frame2D_facts_aux_perp_coord v).2]
  unfold det2
  ring

/-- A vector is orthogonal to its perpendicular. -/
theorem frame2D_facts_aux_inner_self_perp (v : R2) : inner ℝ v (perp v) = 0 := by
  rw [inner_coord, (frame2D_facts_aux_perp_coord v).1,
    (frame2D_facts_aux_perp_coord v).2]
  ring

/-- The perpendicular of a vector is orthogonal to it. -/
theorem frame2D_facts_aux_inner_perp_self (v : R2) : inner ℝ (perp v) v = 0 := by
  rw [real_inner_comm, frame2D_facts_aux_inner_self_perp]

/-- `det (v, v^⊥) = ‖v‖^2`. -/
private theorem frame2D_facts_aux_det_self_perp (v : R2) : det2 v (perp v) = ‖v‖ ^ 2 := by
  rw [normSq_coord]
  unfold det2
  rw [(frame2D_facts_aux_perp_coord v).1, (frame2D_facts_aux_perp_coord v).2]
  ring

/-- The perpendicular has the same norm. -/
theorem frame2D_facts_aux_norm_perp (v : R2) : ‖perp v‖ = ‖v‖ := by
  have h : ‖perp v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [normSq_coord, normSq_coord, (frame2D_facts_aux_perp_coord v).1,
      (frame2D_facts_aux_perp_coord v).2]
    ring
  rw [← Real.sqrt_sq (norm_nonneg (perp v)), h, Real.sqrt_sq (norm_nonneg v)]

/-- The perpendicular commutes with scalar multiplication. -/
theorem frame2D_facts_aux_perp_smul (c : ℝ) (v : R2) : perp (c • v) = c • perp v := by
  ext j
  fin_cases j <;>
    simp [PiLp.smul_apply, (frame2D_facts_aux_perp_coord _).1, (frame2D_facts_aux_perp_coord _).2]

/-- The perpendicular is additive. -/
theorem frame2D_facts_aux_perp_add (v w : R2) : perp (v + w) = perp v + perp w := by
  ext j
  fin_cases j
  · simp [PiLp.add_apply, (frame2D_facts_aux_perp_coord _).1]
    ring
  · simp [PiLp.add_apply, (frame2D_facts_aux_perp_coord _).2]

/-- `unitVec v` has norm one when `v ≠ 0`. -/
theorem frame2D_facts_aux_unit_norm (v : R2) (hv : v ≠ 0) : ‖unitVec v‖ = 1 := by
  unfold unitVec
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    one_div_mul_cancel (norm_ne_zero_iff.mpr hv)]

/-- The perpendicular of `unitVec v` is `v^⊥ / ‖v‖`. -/
theorem frame2D_facts_aux_perp_unitVec (v : R2) : perp (unitVec v) = (1 / ‖v‖) • perp v := by
  unfold unitVec
  exact frame2D_facts_aux_perp_smul _ _

/-- Any vector expands in the orthonormal frame `u`, `u^⊥` of a unit vector `u`. -/
theorem frame2D_facts_aux_expand (u w : R2) (hu : ‖u‖ = 1) :
    w = inner ℝ u w • u + inner ℝ (perp u) w • perp u := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← normSq_coord, hu]; norm_num
  ext j
  fin_cases j
  · simp [PiLp.add_apply, PiLp.smul_apply, inner_coord,
      (frame2D_facts_aux_perp_coord u).1, (frame2D_facts_aux_perp_coord u).2]
    linear_combination (-(w 0)) * hu2
  · simp [PiLp.add_apply, PiLp.smul_apply, inner_coord,
      (frame2D_facts_aux_perp_coord u).1, (frame2D_facts_aux_perp_coord u).2]
    linear_combination (-(w 1)) * hu2

/-- Pythagoras in the frame `u`, `u^⊥`: `‖a u + b u^⊥‖^2 = a^2 + b^2`. -/
theorem frame2D_facts_aux_normsq_expand (u : R2) (hu : ‖u‖ = 1) (a b : ℝ) :
    ‖a • u + b • perp u‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← normSq_coord, hu]; norm_num
  rw [normSq_coord]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (frame2D_facts_aux_perp_coord u).1,
    (frame2D_facts_aux_perp_coord u).2]
  linear_combination (a ^ 2 + b ^ 2) * hu2

/-- The adjoint of a linear map of the plane applied to `v`, in coordinates. -/
theorem frame2D_facts_aux_adjoint_coord (N : R2 →L[ℝ] R2) (v : R2) (i : Fin 2) :
    (ContinuousLinearMap.adjoint N) v i = v 0 * N (e i) 0 + v 1 * N (e i) 1 := by
  have h : ∀ (w : R2), w i = inner ℝ w (e i) := by
    intro w
    unfold e
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [h, ContinuousLinearMap.adjoint_inner_left, inner_coord]

/-- The determinant is homogeneous in its first argument. -/
theorem frame2D_facts_aux_det2_smul_left (c : ℝ) (x w : R2) : det2 (c • x) w = c * det2 x w := by
  cas

/-- The determinant is homogeneous in its second argument. -/
theorem frame2D_facts_aux_det2_smul_right (c : ℝ) (x w : R2) : det2 x (c • w) = c * det2 x w := by
  cas

/-- The determinant is additive in its first argument. -/
private theorem frame2D_facts_aux_det2_add_left (x y w : R2) :
    det2 (x + y) w = det2 x w + det2 y w := by
  cas

/-- The determinant of a vector with itself vanishes. -/
private theorem frame2D_facts_aux_det2_self (x : R2) : det2 x x = 0 := by cas

/-- `det (N a, N b) = det (a, b) · det N`. -/
private theorem frame2D_facts_aux_det2_map (N : R2 →L[ℝ] R2) (a b : R2) :
    det2 (N a) (N b) = det2 a b * det2 (N (e 0)) (N (e 1)) := by
  unfold det2
  rw [clm_apply_eq_coord N a 0, clm_apply_eq_coord N a 1,
    clm_apply_eq_coord N b 0, clm_apply_eq_coord N b 1]
  ring

/-- The perpendicular of a differentiable path has the perpendicular of the derivative as its
derivative. -/
theorem frame2D_facts_aux_perp_hasDerivWithinAt {u : ℝ → R2} {u' : R2} {s : Set ℝ} {x : ℝ}
    (hu : HasDerivWithinAt u u' s x) :
    HasDerivWithinAt (fun τ ↦ perp (u τ)) (perp u') s x := by
  unfold perp
  exact ((hasDerivWithinAt_apply_coord hu 1).neg.smul_const (e 0)).add
    ((hasDerivWithinAt_apply_coord hu 0).smul_const (e 1))

/-- The perpendicular map of the plane is continuous. -/
theorem frame2D_facts_aux_perp_continuous : Continuous (perp : R2 → R2) := by
  unfold perp
  exact ((PiLp.continuous_apply 2 _ 1).neg.smul continuous_const).add
    ((PiLp.continuous_apply 2 _ 0).smul continuous_const)

/-- The integrand of `strainK` is continuous where `B` and `ξ` are and `ξ` does not vanish. -/
theorem continuousOn_strainK_integrand (B : ℝ → (R2 →L[ℝ] R2)) (ξ : ℝ → R2) (J : Set ℝ)
    (hcont : ContinuousOn B J) (hξ : ContinuousOn ξ J) (hne : ∀ t ∈ J, ξ t ≠ 0) :
    ContinuousOn (fun τ ↦ symPart (B τ) (unitVec (ξ τ)) (perp (unitVec (ξ τ))) / ‖ξ τ‖ ^ 2) J := by
  have hn : ContinuousOn (fun τ ↦ ‖ξ τ‖) J := hξ.norm
  have hn0 : ∀ τ ∈ J, ‖ξ τ‖ ≠ 0 := fun τ hτ ↦ norm_ne_zero_iff.mpr (hne τ hτ)
  have hu : ContinuousOn (fun τ ↦ unitVec (ξ τ)) J := by
    unfold unitVec
    exact (continuousOn_const.div hn hn0).smul hξ
  have hp : ContinuousOn (fun τ ↦ perp (unitVec (ξ τ))) J :=
    frame2D_facts_aux_perp_continuous.comp_continuousOn hu
  have hBu : ContinuousOn (fun τ ↦ (B τ) (unitVec (ξ τ))) J := hcont.clm_apply hu
  have hBp : ContinuousOn (fun τ ↦ (B τ) (perp (unitVec (ξ τ)))) J := hcont.clm_apply hp
  have hsym : ContinuousOn (fun τ ↦ symPart (B τ) (unitVec (ξ τ)) (perp (unitVec (ξ τ)))) J := by
    unfold symPart
    exact ((hBu.inner hp).add (hu.inner hBp)).div_const 2
  exact hsym.div (hn.pow 2) (fun τ hτ ↦ pow_ne_zero 2 (hn0 τ hτ))

/-- `symPart A (ξ̂, ξ̂^⊥) = symPart A (ξ, ξ^⊥) / ‖ξ‖^2`. -/
private theorem symPart_unitVec_perp (A : R2 →L[ℝ] R2) (v : R2) (hv : v ≠ 0) :
    symPart A (unitVec v) (perp (unitVec v)) = symPart A v (perp v) / ‖v‖ ^ 2 := by
  have hg : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [frame2D_facts_aux_perp_unitVec]
  unfold unitVec symPart
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
  field_simp

/-- The algebraic identity behind the derivative of the shear coefficient in
`flow_apply_unitVec_frame`, valid for a traceless `A`. -/
private theorem perp_coord_deriv_eq_symPart (A : R2 →L[ℝ] R2) (X Y : R2) (htr : tr2 A = 0) :
    (inner ℝ (perp X) (A Y) + inner ℝ (perp (-(ContinuousLinearMap.adjoint A) X)) Y) *
        inner ℝ X X -
      inner ℝ (perp X) Y *
        (inner ℝ X (-(ContinuousLinearMap.adjoint A) X) +
          inner ℝ (-(ContinuousLinearMap.adjoint A) X) X) =
      2 * inner ℝ X Y * symPart A X (perp X) := by
  unfold tr2 at htr
  unfold symPart
  simp only [inner_coord, frame2D_facts_aux_perp_coord, PiLp.neg_apply]
  rw [clm_apply_eq_coord A Y 0, clm_apply_eq_coord A Y 1,
    clm_apply_eq_coord A (perp X) 0, clm_apply_eq_coord A (perp X) 1,
    clm_apply_eq_coord A X 0, clm_apply_eq_coord A X 1,
    frame2D_facts_aux_adjoint_coord A X 0, frame2D_facts_aux_adjoint_coord A X 1]
  simp only [frame2D_facts_aux_perp_coord]
  have hc : A (e 1) 1 = -(A (e 0) 0) := by linarith
  rw [hc]
  ring

/-- In the strain setting the flow from `s` to `t ≥ s` maps `ξ̂^⊥ (s)` to `G ξ̂^⊥ (t)` and `ξ̂ (s)`
to `G⁻¹ ξ̂ (t) - K ξ̂^⊥ (t)`, with `G = stretchG ξ s t` and `K = strainK B ξ s t`. -/
theorem flow_apply_unitVec_frame (B : ℝ → (R2 →L[ℝ] R2)) (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (ξ : ℝ → R2)
    (s₀ s₁ : ℝ) (h : StrainSetting B Φ ξ s₀ s₁) :
    ∀ s ∈ Icc s₀ s₁, ∀ t ∈ Icc s₀ s₁, s ≤ t →
      Φ t s (perp (unitVec (ξ s))) = stretchG ξ s t • perp (unitVec (ξ t)) ∧
      Φ t s (unitVec (ξ s)) =
        (stretchG ξ s t)⁻¹ • unitVec (ξ t) - strainK B ξ s t • perp (unitVec (ξ t)) := by
  intro s hs t ht hst
  have hgs : ‖ξ s‖ ≠ 0 := norm_ne_zero_iff.mpr (h.ne s hs)
  have hgt : ‖ξ t‖ ≠ 0 := norm_ne_zero_iff.mpr (h.ne t ht)
  have hut : ‖unitVec (ξ t)‖ = 1 := frame2D_facts_aux_unit_norm _ (h.ne t ht)
  have hus : ‖unitVec (ξ s)‖ = 1 := frame2D_facts_aux_unit_norm _ (h.ne s hs)
  have hsub : Icc s t ⊆ Icc s₀ s₁ := Icc_subset_Icc hs.1 ht.2
  have hpair := inner_flow_eq B Φ ξ s₀ s₁ h s hs
  have hηd : ∀ τ ∈ Icc s₀ s₁, HasDerivWithinAt (fun τ ↦ Φ τ s (unitVec (ξ s)))
      ((B τ) (Φ τ s (unitVec (ξ s)))) (Icc s₀ s₁) τ := by
    intro τ hτ
    have h1 := (h.flow.eqn s hs τ hτ).clm_apply (hasDerivWithinAt_const τ _ (unitVec (ξ s)))
    simpa using h1
  have hq : ∀ τ ∈ Icc s₀ s₁, inner ℝ (ξ τ) (Φ τ s (unitVec (ξ s))) = ‖ξ s‖ := by
    intro τ hτ
    rw [hpair τ hτ]
    unfold unitVec
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hderiv : ∀ τ ∈ Icc s₀ s₁, HasDerivWithinAt
      (fun τ ↦ inner ℝ (perp (ξ τ)) (Φ τ s (unitVec (ξ s))) / inner ℝ (ξ τ) (ξ τ))
      (2 * ‖ξ s‖ * (symPart (B τ) (unitVec (ξ τ)) (perp (unitVec (ξ τ))) / ‖ξ τ‖ ^ 2))
      (Icc s₀ s₁) τ := by
    intro τ hτ
    have hξ' := h.dual τ hτ
    have hp' := (frame2D_facts_aux_perp_hasDerivWithinAt hξ').inner ℝ (hηd τ hτ)
    have hn' := hξ'.inner ℝ hξ'
    have hnz : inner ℝ (ξ τ) (ξ τ) ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (h.ne τ hτ))
    have hr' := hp'.div hn' hnz
    refine hr'.congr_deriv ?_
    rw [symPart_unitVec_perp (B τ) (ξ τ) (h.ne τ hτ), ← hq τ hτ,
      ← real_inner_self_eq_norm_sq (ξ τ),
      perp_coord_deriv_eq_symPart (B τ) (ξ τ) (Φ τ s (unitVec (ξ s))) (h.traceless τ hτ)]
    field_simp
  have hcont_r : ContinuousOn
      (fun τ ↦ inner ℝ (perp (ξ τ)) (Φ τ s (unitVec (ξ s))) / inner ℝ (ξ τ) (ξ τ)) (Icc s t) :=
    fun τ hτ ↦ ((hderiv τ (hsub hτ)).continuousWithinAt).mono hsub
  have hderiv_at : ∀ τ ∈ Ioo s t, HasDerivAt
      (fun τ ↦ inner ℝ (perp (ξ τ)) (Φ τ s (unitVec (ξ s))) / inner ℝ (ξ τ) (ξ τ))
      (2 * ‖ξ s‖ * (symPart (B τ) (unitVec (ξ τ)) (perp (unitVec (ξ τ))) / ‖ξ τ‖ ^ 2)) τ :=
    fun τ hτ ↦ (hderiv τ (hsub (Ioo_subset_Icc_self hτ))).hasDerivAt
      (Icc_mem_nhds (lt_of_le_of_lt hs.1 hτ.1) (lt_of_lt_of_le hτ.2 ht.2))
  have hFcont := continuousOn_strainK_integrand B ξ (Icc s₀ s₁) h.cont
    (fun τ hτ ↦ (h.dual τ hτ).continuousWithinAt) h.ne
  have hFint : IntervalIntegrable
      (fun τ ↦ symPart (B τ) (unitVec (ξ τ)) (perp (unitVec (ξ τ))) / ‖ξ τ‖ ^ 2)
      MeasureTheory.volume s t := by
    apply (hFcont.mono _).intervalIntegrable
    rw [uIcc_of_le hst]
    exact hsub
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hcont_r hderiv_at
    (hFint.const_mul (2 * ‖ξ s‖))
  have hrs : inner ℝ (perp (ξ s)) (Φ s s (unitVec (ξ s))) / inner ℝ (ξ s) (ξ s) = 0 := by
    rw [h.flow.init s hs, ContinuousLinearMap.id_apply]
    unfold unitVec
    rw [real_inner_smul_right, frame2D_facts_aux_inner_perp_self, mul_zero, zero_div]
  rw [hrs, sub_zero, intervalIntegral.integral_const_mul] at hftc
  have hpt : inner ℝ (perp (ξ t)) (Φ t s (unitVec (ξ s))) =
      ‖ξ t‖ ^ 2 * (2 * ‖ξ s‖ * ∫ τ in s..t,
        symPart (B τ) (unitVec (ξ τ)) (perp (unitVec (ξ τ))) / ‖ξ τ‖ ^ 2) := by
    have hnt : inner ℝ (ξ t) (ξ t) = ‖ξ t‖ ^ 2 := real_inner_self_eq_norm_sq _
    rw [hftc, hnt]
    field_simp
  have hcoef1 : inner ℝ (unitVec (ξ t)) (Φ t s (unitVec (ξ s))) = (stretchG ξ s t)⁻¹ := by
    unfold stretchG
    rw [inv_div]
    unfold unitVec
    rw [real_inner_smul_left]
    have := hq t ht
    unfold unitVec at this
    rw [this]
    field_simp
  have hcoef2 : inner ℝ (perp (unitVec (ξ t))) (Φ t s (unitVec (ξ s))) = -strainK B ξ s t := by
    rw [frame2D_facts_aux_perp_unitVec, real_inner_smul_left, hpt]
    unfold strainK
    field_simp
  have hii : Φ t s (unitVec (ξ s)) =
      (stretchG ξ s t)⁻¹ • unitVec (ξ t) - strainK B ξ s t • perp (unitVec (ξ t)) := by
    have hexp := frame2D_facts_aux_expand (unitVec (ξ t)) (Φ t s (unitVec (ξ s))) hut
    rw [hcoef1, hcoef2, neg_smul, ← sub_eq_add_neg] at hexp
    exact hexp
  refine ⟨?_, hii⟩
  have hG : stretchG ξ s t ≠ 0 := by cas
  have hw1 : inner ℝ (unitVec (ξ t)) (Φ t s (perp (unitVec (ξ s)))) = 0 := by
    unfold unitVec
    rw [real_inner_smul_left, hpair t ht, frame2D_facts_aux_perp_smul, real_inner_smul_right,
      frame2D_facts_aux_inner_self_perp]
    ring
  have hexpw := frame2D_facts_aux_expand (unitVec (ξ t)) (Φ t s (perp (unitVec (ξ s)))) hut
  rw [hw1, zero_smul, zero_add] at hexpw
  have hdet : det2 (Φ t s (unitVec (ξ s))) (Φ t s (perp (unitVec (ξ s)))) = 1 := by
    rw [frame2D_facts_aux_det2_map, det2_flow_eq_one B Φ ξ s₀ s₁ h s hs t ht, mul_one,
      frame2D_facts_aux_det_self_perp, hus, one_pow]
  rw [hii, hexpw, frame2D_facts_aux_det2_smul_right, sub_eq_add_neg, ← neg_smul,
    frame2D_facts_aux_det2_add_left, frame2D_facts_aux_det2_smul_left,
    frame2D_facts_aux_det2_smul_left, frame2D_facts_aux_det2_self,
    frame2D_facts_aux_det_self_perp, hut] at hdet
  have hc : inner ℝ (perp (unitVec (ξ t))) (Φ t s (perp (unitVec (ξ s)))) = stretchG ξ s t := by
    grind
  rw [hc] at hexpw
  exact hexpw

/-- A linear map sending an orthonormal frame `u`, `u^⊥` to `G⁻¹ w + k w^⊥` and `G w^⊥` has norm at
most `max (G, 1/G) + |k|`. -/
private theorem norm_le_max_add_abs_of_frame (T : R2 →L[ℝ] R2) (u w : R2) (hu : ‖u‖ = 1)
    (hw : ‖w‖ = 1) (G k : ℝ) (hG : 0 < G) (hTu : T u = G⁻¹ • w + k • perp w)
    (hTp : T (perp u) = G • perp w) :
    ‖T‖ ≤ max G G⁻¹ + |k| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  set a := inner ℝ u x
  set b := inner ℝ (perp u) x
  have hx : x = a • u + b • perp u := frame2D_facts_aux_expand u x hu
  have hab : a ^ 2 + b ^ 2 = ‖x‖ ^ 2 := by
    have h1 := frame2D_facts_aux_normsq_expand u hu a b
    rw [← hx] at h1
    exact h1.symm
  have hTx : T x = ((a * G⁻¹) • w + (b * G) • perp w) + (a * k) • perp w := by
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul, hTu, hTp, smul_add, smul_smul, smul_smul, smul_smul]
    rw [add_assoc, add_assoc]
    congr 1
    rw [add_comm]
  set M := max G G⁻¹
  have hM1 : G⁻¹ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (inv_pos.mpr hG).le (le_max_right _ _) 2
  have hM2 : G ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hG.le (le_max_left _ _) 2
  have h1 : ‖(a * G⁻¹) • w + (b * G) • perp w‖ ≤ M * ‖x‖ := by
    have hsq : ‖(a * G⁻¹) • w + (b * G) • perp w‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      have hx2 : (M * ‖x‖) ^ 2 = M ^ 2 * a ^ 2 + M ^ 2 * b ^ 2 := by rw [mul_pow, ← hab]; ring
      rw [frame2D_facts_aux_normsq_expand w hw, hx2]
      nlinarith [mul_le_mul_of_nonneg_left hM1 (sq_nonneg a),
        mul_le_mul_of_nonneg_left hM2 (sq_nonneg b)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  have h2 : ‖(a * k) • perp w‖ ≤ |k| * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, frame2D_facts_aux_norm_perp, hw, mul_one]
    have : |a| ≤ ‖x‖ := by
      have h3 := abs_real_inner_le_norm u x
      rwa [hu, one_mul] at h3
    nlinarith [abs_nonneg k, abs_nonneg a]
  calc ‖T x‖ = ‖((a * G⁻¹) • w + (b * G) • perp w) + (a * k) • perp w‖ := by rw [hTx]
    _ ≤ ‖(a * G⁻¹) • w + (b * G) • perp w‖ + ‖(a * k) • perp w‖ := norm_add_le _ _
    _ ≤ M * ‖x‖ + |k| * ‖x‖ := add_le_add h1 h2
    _ = (M + |k|) * ‖x‖ := by ring

/-- In the strain setting both `‖Φ t s‖` and `‖Φ s t‖` are at most `max (G, 1/G) + |K|`, with the
stretch `G` and the integrated shear `K` between `s` and `t`. -/
theorem norm_flow_le (B : ℝ → (R2 →L[ℝ] R2)) (Φ : ℝ → ℝ → (R2 →L[ℝ] R2)) (ξ : ℝ → R2)
    (s₀ s₁ : ℝ) (h : StrainSetting B Φ ξ s₀ s₁) :
    ∀ s ∈ Icc s₀ s₁, ∀ t ∈ Icc s₀ s₁, s ≤ t →
      ‖Φ t s‖ ≤ max (stretchG ξ s t) (stretchG ξ s t)⁻¹ + |strainK B ξ s t| ∧
      ‖Φ s t‖ ≤ max (stretchG ξ s t) (stretchG ξ s t)⁻¹ + |strainK B ξ s t| := by
  intro s hs t ht hst
  obtain ⟨hi, hii⟩ := flow_apply_unitVec_frame B Φ ξ s₀ s₁ h s hs t ht hst
  have hG : 0 < stretchG ξ s t := by
    unfold stretchG
    exact div_pos (norm_pos_iff.mpr (h.ne t ht)) (norm_pos_iff.mpr (h.ne s hs))
  have hG0 : stretchG ξ s t ≠ 0 := hG.ne'
  have hus : ‖unitVec (ξ s)‖ = 1 := frame2D_facts_aux_unit_norm _ (h.ne s hs)
  have hut : ‖unitVec (ξ t)‖ = 1 := frame2D_facts_aux_unit_norm _ (h.ne t ht)
  constructor
  · have hTu : Φ t s (unitVec (ξ s)) = (stretchG ξ s t)⁻¹ • unitVec (ξ t) +
        (-strainK B ξ s t) • perp (unitVec (ξ t)) := by
      rw [hii, sub_eq_add_neg, neg_smul]
    have := norm_le_max_add_abs_of_frame (Φ t s) (unitVec (ξ s)) (unitVec (ξ t)) hus hut
      (stretchG ξ s t) (-strainK B ξ s t) hG hTu hi
    rwa [abs_neg] at this
  · have hinv := linPropagator_inv B s₀ s₁ h.cont Φ h.flow t ht s hs
    have e1 : Φ s t (Φ t s (perp (unitVec (ξ s)))) = perp (unitVec (ξ s)) := by
      rw [← ContinuousLinearMap.comp_apply, hinv, ContinuousLinearMap.id_apply]
    have e2 : Φ s t (Φ t s (unitVec (ξ s))) = unitVec (ξ s) := by
      rw [← ContinuousLinearMap.comp_apply, hinv, ContinuousLinearMap.id_apply]
    rw [hi, map_smul] at e1
    have hTp : Φ s t (perp (unitVec (ξ t))) = (stretchG ξ s t)⁻¹ • perp (unitVec (ξ s)) := by
      calc Φ s t (perp (unitVec (ξ t)))
          = (stretchG ξ s t)⁻¹ • (stretchG ξ s t • Φ s t (perp (unitVec (ξ t)))) := by
            rw [smul_smul, inv_mul_cancel₀ hG0, one_smul]
        _ = (stretchG ξ s t)⁻¹ • perp (unitVec (ξ s)) := by rw [e1]
    rw [hii, map_sub, map_smul, map_smul, hTp] at e2
    have e3 : (stretchG ξ s t)⁻¹ • Φ s t (unitVec (ξ t)) =
        unitVec (ξ s) + strainK B ξ s t • ((stretchG ξ s t)⁻¹ • perp (unitVec (ξ s))) :=
      sub_eq_iff_eq_add.mp e2
    have hTu : Φ s t (unitVec (ξ t)) = ((stretchG ξ s t)⁻¹)⁻¹ • unitVec (ξ s) +
        strainK B ξ s t • perp (unitVec (ξ s)) := by
      have h4 : Φ s t (unitVec (ξ t)) =
          stretchG ξ s t • ((stretchG ξ s t)⁻¹ • Φ s t (unitVec (ξ t))) := by
        rw [smul_smul, mul_inv_cancel₀ hG0, one_smul]
      rw [inv_inv, h4, e3, smul_add, smul_smul, smul_smul,
        show stretchG ξ s t * strainK B ξ s t * (stretchG ξ s t)⁻¹ = strainK B ξ s t from by grind]
    have := norm_le_max_add_abs_of_frame (Φ s t) (unitVec (ξ t)) (unitVec (ξ s)) hut hus
      (stretchG ξ s t)⁻¹ (strainK B ξ s t) (inv_pos.mpr hG) hTu hTp
    rwa [inv_inv, max_comm] at this

/-- If `F u = F s + σ ∫_s^u c w` on `[s, t]` with `|w| ≤ M`, then `|F u - F s| ≤ σ M ∫_s^t |c|`. -/
theorem volterra_sup_diff_aux (F w c : ℝ → ℝ) (σ s t M : ℝ) (hst : s ≤ t) (hσ : 0 ≤ σ)
    (hw : ContinuousOn w (Icc s t)) (hc : ContinuousOn c (Icc s t))
    (hM : ∀ u ∈ Icc s t, |w u| ≤ M)
    (hV : ∀ u ∈ Icc s t, F u = F s + σ * ∫ τ in s..u, c τ * w τ) :
    ∀ u ∈ Icc s t, |F u - F s| ≤ (σ * ∫ τ in s..t, |c τ|) * M := by
  intro u hu
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM s (left_mem_Icc.mpr hst))
  have hsub : Icc s u ⊆ Icc s t := Icc_subset_Icc le_rfl hu.2
  have hca : ContinuousOn (fun τ ↦ |c τ|) (Icc s t) := continuous_abs.comp_continuousOn hc
  have hcw : IntervalIntegrable (fun τ ↦ c τ * w τ) MeasureTheory.volume s u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu.1]
    exact (hc.mul hw).mono hsub
  have hci : IntervalIntegrable (fun τ ↦ |c τ| * M) MeasureTheory.volume s u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu.1]
    exact (hca.mul continuousOn_const).mono hsub
  have hcit : IntervalIntegrable (fun τ ↦ |c τ|) MeasureTheory.volume s t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hst]
    exact hca
  have h1 : |∫ τ in s..u, c τ * w τ| ≤ ∫ τ in s..u, |c τ| * M := by
    calc |∫ τ in s..u, c τ * w τ| ≤ ∫ τ in s..u, |c τ * w τ| :=
          intervalIntegral.abs_integral_le_integral_abs hu.1
      _ ≤ ∫ τ in s..u, |c τ| * M := by
          apply intervalIntegral.integral_mono_on hu.1 hcw.abs hci
          intro τ hτ
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hM τ (hsub hτ)) (abs_nonneg _)
  have h2 : ∫ τ in s..u, |c τ| * M ≤ (∫ τ in s..t, |c τ|) * M := by
    rw [intervalIntegral.integral_mul_const]
    apply mul_le_mul_of_nonneg_right _ hM0
    exact intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
      ((MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono (fun τ _ ↦ abs_nonneg (c τ))) hcit
  rw [hV u hu, add_sub_cancel_left, abs_mul, abs_of_nonneg hσ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_trans h1 h2) hσ

/-- `|det(v, w)| ≤ |v| |w|`. -/
theorem abs_det2_le (v w : R2) : |det2 v w| ≤ ‖v‖ * ‖w‖ := by
  rw [← frame2D_facts_aux_inner_perp_left]
  calc |inner ℝ (perp v) w| ≤ ‖perp v‖ * ‖w‖ := abs_real_inner_le_norm _ _
    _ = ‖v‖ * ‖w‖ := by rw [frame2D_facts_aux_norm_perp]

end Tower
end BoussinesqBlowup
