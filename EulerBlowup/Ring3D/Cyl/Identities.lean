/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

public import EulerBlowup.Ring3D.Cyl.Calculus
public import EulerBlowup.Geometry.Merid

/-!
# Identities of the lift to space

Off the axis `eR`, `ePhi`, `eZ` is an orthonormal frame (`frame_orthonormal`), rotation about the
axis preserves it (`rotZ_frame`) and all lifts are axisymmetric (`axisymmetric_lifts`). The lifts
of fields supported in a disc are supported in the solid torus and smooth (`lift_support`,
`lift_contDiff`, `lift_contDiffOn_param`). The exact identities of the lift are `curl3_lift`,
`div3_lift`, `advect3_lift`, `pdt3_lift`, `angMom_lift` and `gradNorm_lift`: the curl of a lifted
pair is `-(∂_z Γ / r) e_r + ω e_φ + (∂_r Γ / r) e_z`, its divergence is `div v + v_r / r`, and its
angular momentum is `Γ ∘ merid`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring3D

open PDE

/-- The coordinates of `eR`, `ePhi` and `eZ`. -/
private lemma s_cyl_1_aux_fo_comp (x : R3) :
    eR x 0 = x 0 / cylR x ∧ eR x 1 = x 1 / cylR x ∧ eR x 2 = 0 ∧
    ePhi x 0 = -(x 1 / cylR x) ∧ ePhi x 1 = x 0 / cylR x ∧ ePhi x 2 = 0 ∧
    eZ 0 = 0 ∧ eZ 1 = 0 ∧ eZ 2 = 1 := by
  simp [eR, ePhi, eZ, e3]

/-- `‖v‖² = v 0² + v 1² + v 2²` in `R^3`. -/
private lemma s_cyl_1_aux_fo_normsq (v : R3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- The inner product on `R^3` as a coordinate sum. -/
lemma s_cyl_1_aux_fo_inner (v w : R3) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

/-- `r² = x 0² + x 1²`. -/
private lemma s_cyl_1_aux_fo_cylsq (x : R3) : cylR x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  unfold cylR
  exact Real.sq_sqrt (by positivity)

/-- Off the axis `eR`, `ePhi`, `eZ` is an orthonormal frame with `x · eR = r`, `x · ePhi = 0` and
`|a eR + b ePhi + c eZ|² = a² + b² + c²`. On the axis `eR` and `ePhi` are zero. -/
theorem frame_orthonormal (x : R3) :
    (x ∈ offAxis → ‖eR x‖ = 1 ∧ ‖ePhi x‖ = 1 ∧ ‖eZ‖ = 1 ∧ inner ℝ (eR x) (ePhi x) = 0 ∧
      inner ℝ (eR x) eZ = 0 ∧
      inner ℝ (ePhi x) eZ = 0 ∧ eR x 2 = 0 ∧ ePhi x 2 = 0 ∧ x 0 * eR x 0 + x 1 * eR x 1 = cylR x ∧
      x 0 * ePhi x 0 + x 1 * ePhi x 1 = 0 ∧
      (∀ a b c : ℝ, ‖a • eR x + b • ePhi x + c • eZ‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2)) ∧
    (x ∉ offAxis → x 0 = 0 ∧ x 1 = 0 ∧ eR x = 0 ∧ ePhi x = 0) ∧ eZ = e3 2 := by
  obtain ⟨hr0, hr1, hr2, hp0, hp1, hp2, hz0, hz1, hz2⟩ := s_cyl_1_aux_fo_comp x
  have hs := s_cyl_1_aux_fo_cylsq x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, rfl⟩
  · have hr : 0 < cylR x := hx
    have hne : cylR x ≠ 0 := ne_of_gt hr
    have key : ∀ a b c : ℝ, ‖a • eR x + b • ePhi x + c • eZ‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
      intro a b c
      rw [s_cyl_1_aux_fo_normsq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hr0, hr1, hr2, hp0,
          hp1, hp2, hz0, hz1,
        hz2]
      field_simp
      linear_combination (-(a ^ 2 + b ^ 2)) * hs
    have n1 : ‖eR x‖ = 1 := by
      have h := key 1 0 0
      simp only [one_smul, zero_smul, add_zero] at h
      nlinarith [norm_nonneg (eR x)]
    have n2 : ‖ePhi x‖ = 1 := by
      have h := key 0 1 0
      simp only [one_smul, zero_smul, add_zero, zero_add] at h
      nlinarith [norm_nonneg (ePhi x)]
    have n3 : ‖eZ‖ = 1 := by
      have h := key 0 0 1
      simp only [one_smul, zero_smul, zero_add] at h
      nlinarith [norm_nonneg eZ]
    refine ⟨n1, n2, n3, ?_, ?_, ?_, hr2, hp2, ?_, ?_, key⟩
    · rw [s_cyl_1_aux_fo_inner, hr0, hr1, hr2, hp0, hp1, hp2]; ring
    · rw [s_cyl_1_aux_fo_inner, hr0, hr1, hr2, hz0, hz1, hz2]; ring
    · rw [s_cyl_1_aux_fo_inner, hp0, hp1, hp2, hz0, hz1, hz2]; ring
    · rw [hr0, hr1]
      field_simp
      linear_combination -hs
    · rw [hp0, hp1]; ring
  · have hle : cylR x ≤ 0 := not_lt.mp hx
    have hge : 0 ≤ cylR x := Real.sqrt_nonneg _
    have h0 : cylR x = 0 := le_antisymm hle hge
    rw [h0] at hs
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    refine ⟨hx0, hx1, ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [hr0, hr1, hr2, hx0, hx1]
    · ext i
      fin_cases i <;> simp [hp0, hp1, hp2, hx0, hx1]

/-- The derivative of the affine map `embed0`. -/
private theorem s_cyl_3_aux_embed0_hasFDerivAt (r₀ z₀ : ℝ) (x : R2) :
    HasFDerivAt (embed0 r₀ z₀)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).smulRight (e3 0) +
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0).smulRight (e3 2)) x := by
  have h1 : HasFDerivAt (fun y : R2 ↦ r₀ + y 1) (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) x :=
    (PiLp.hasFDerivAt_apply 2 x 1).const_add r₀
  have h0 : HasFDerivAt (fun y : R2 ↦ z₀ + y 0) (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) x :=
    (PiLp.hasFDerivAt_apply 2 x 0).const_add z₀
  exact (h1.smul_const (e3 0)).add (h0.smul_const (e3 2))

/-- `embed0` sends the height direction to `e3 2` and the radial direction to `e3 0`. -/
private theorem s_cyl_3_aux_fderiv_embed0 (r₀ z₀ : ℝ) (x : R2) (i : Fin 2) :
    fderiv ℝ (embed0 r₀ z₀) x (e i) = e3 (if i = 0 then (2 : Fin 3) else 0) := by
  rw [(s_cyl_3_aux_embed0_hasFDerivAt r₀ z₀ x).fderiv]
  fin_cases i <;> simp [e]

/-- A partial derivative of `h ∘ embed0` is the matching partial derivative of `h` in space. -/
private theorem s_cyl_3_aux_pd_comp (r₀ z₀ : ℝ) (h : R3 → ℝ) (hh : ContDiff ℝ ∞ h)
    (i : Fin 2) (x : R2) :
    pd i (fun y ↦ h (embed0 r₀ z₀ y)) x =
      pd3 (if i = 0 then (2 : Fin 3) else 0) h (embed0 r₀ z₀ x) := by
  unfold pd pd3
  have hE : DifferentiableAt ℝ (embed0 r₀ z₀) x :=
    (s_cyl_3_aux_embed0_hasFDerivAt r₀ z₀ x).differentiableAt
  have hd : DifferentiableAt ℝ h (embed0 r₀ z₀ x) := (hh.differentiable (by simp)).differentiableAt
  rw [show (fun y ↦ h (embed0 r₀ z₀ y)) = h ∘ embed0 r₀ z₀ from rfl, fderiv_comp x hd hE,
    ContinuousLinearMap.comp_apply, s_cyl_3_aux_fderiv_embed0]

/-- Iterated partials of `g ∘ embed0` along a word are iterated partials of `g` along the translated
word. -/
private theorem s_cyl_3_aux_trace (r₀ z₀ : ℝ) (g : R3 → ℝ) (hg : ContDiff ℝ ∞ g) :
    ∀ (w : List (Fin 2)) (x : R2), iteratedPartialDeriv w (fun y ↦ g (embed0 r₀ z₀ y)) x
        = iteratedPartialDeriv (w.map (fun i ↦ if i = 0 then (2 : Fin 3) else 0)) g
          (embed0 r₀ z₀ x) := by
  intro w
  induction w with
  | nil => intro x; rfl
  | cons i w ih =>
    intro x
    have hfun : iteratedPartialDeriv w (fun y ↦ g (embed0 r₀ z₀ y))
        = fun y ↦ iteratedPartialDeriv (w.map (fun i ↦ if i = 0 then (2 : Fin 3) else 0)) g
          (embed0 r₀ z₀ y) :=
      funext ih
    change pd i (iteratedPartialDeriv w (fun y ↦ g (embed0 r₀ z₀ y))) x = _
    rw [hfun, s_cyl_3_aux_pd_comp r₀ z₀ _ ((contDiff_top_iteratedPartialDeriv hg) _) i x]
    rfl

/-- The coordinates of `embed0 r₀ z₀ x`. -/
private theorem s_cyl_3_aux_coords (r₀ z₀ : ℝ) (x : R2) :
    embed0 r₀ z₀ x 0 = r₀ + x 1 ∧ embed0 r₀ z₀ x 1 = 0 ∧ embed0 r₀ z₀ x 2 = z₀ + x 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [embed0, e3]

/-- On the half-plane, the distance to the axis of `embed0 x` is `rr r₀ x`. -/
private theorem s_cyl_3_aux_cylR (r₀ z₀ : ℝ) (x : R2) (hx : x ∈ halfPlane r₀) :
    cylR (embed0 r₀ z₀ x) = rr r₀ x := by
  obtain ⟨h0, h1, -⟩ := s_cyl_3_aux_coords r₀ z₀ x
  have hpos : 0 < r₀ + x 1 := by
    have := hx; simp only [halfPlane, Set.mem_ofPred_eq] at this; linarith
  unfold cylR rr
  rw [h0, h1]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact Real.sqrt_sq hpos.le

/-- `embed0` is smooth and affine, inverts `merid` on the half-plane where the frame is
`(e3 0, e3 1)`, turns partials on the half-plane into partials in space, and does not increase `C^j`
norms. -/
theorem embed0_facts (r₀ z₀ : ℝ) :
    ContDiff ℝ ∞ (embed0 r₀ z₀) ∧
    (∀ a b : R2, embed0 r₀ z₀ (a + b) = embed0 r₀ z₀ a + embed0 0 0 b) ∧
    (∀ x ∈ halfPlane r₀, cylR (embed0 r₀ z₀ x) = rr r₀ x ∧ embed0 r₀ z₀ x ∈ offAxis ∧
      merid r₀ z₀ (embed0 r₀ z₀ x) = x ∧
      eR (embed0 r₀ z₀ x) = e3 0 ∧ ePhi (embed0 r₀ z₀ x) = e3 1) ∧
    (∀ (g : R3 → ℝ) (w : List (Fin 2)) (x : R2), ContDiff ℝ ∞ g →
      iteratedPartialDeriv w (fun y ↦ g (embed0 r₀ z₀ y)) x
        = iteratedPartialDeriv (w.map (fun i ↦ if i = 0 then (2 : Fin 3) else 0)) g
          (embed0 r₀ z₀ x)) ∧
    (∀ (g : R3 → ℝ) (S : Set R2) (j : ℕ), ContDiff ℝ ∞ g →
      Analysis.cnormOn S j (fun y ↦ g (embed0 r₀ z₀ y)) ≤ cnorm3 j g) := by
  have hσ := s_cyl_3_aux_trace r₀ z₀
  refine ⟨?_, ?_, ?_, fun g w x hg ↦ hσ g hg w x, ?_⟩
  · unfold embed0; fun_prop
  · intro a b
    ext j
    fin_cases j <;> simp [embed0, e3] <;> ring
  · intro x hx
    have hc := s_cyl_3_aux_cylR r₀ z₀ x hx
    obtain ⟨h0, h1, h2⟩ := s_cyl_3_aux_coords r₀ z₀ x
    have hpos : 0 < rr r₀ x := by
      have := hx; simp only [halfPlane, Set.mem_ofPred_eq] at this; simp only [rr]; linarith
    have hne : r₀ + x 1 ≠ 0 := hpos.ne'
    refine ⟨hc, ?_, ?_, ?_, ?_⟩
    · change 0 < cylR (embed0 r₀ z₀ x)
      rw [hc]; exact hpos
    · ext j
      fin_cases j <;> simp [merid, hc, h2, rr, e]
    · simp only [eR, hc, h0, h1, rr, div_self hne, zero_div, zero_smul, add_zero, one_smul]
    · simp only [ePhi, hc, h0, h1, rr, div_self hne, zero_div, neg_zero,
          zero_smul, zero_add, one_smul]
  · intro g S j hg
    unfold Analysis.cnormOn cnorm3 Analysis.cnormOn
    refine iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun x ↦ iSup_le fun hx ↦ ?_
    rw [hσ g hg w x]
    refine le_iSup_of_le (w.map (fun i ↦ if i = 0 then (2 : Fin 3) else 0)) ?_
    refine le_iSup_of_le (by simpa using hw) ?_
    exact le_iSup_of_le (embed0 r₀ z₀ x) (le_iSup_of_le (Set.mem_univ _) le_rfl)

/-- The coordinates of the rotation `rotZ φ v` about the axis. -/
lemma s_cyl_1_aux_rz_comp (φ : ℝ) (v : R3) :
    rotZ φ v 0 = Real.cos φ * v 0 - Real.sin φ * v 1 ∧
    rotZ φ v 1 = Real.sin φ * v 0 + Real.cos φ * v 1 ∧ rotZ φ v 2 = v 2 := by
  simp [rotZ, e3]

/-- Rotation about the axis preserves the distance to the axis. -/
private lemma s_cyl_1_aux_rz_cyl (φ : ℝ) (x : R3) : cylR (rotZ φ x) = cylR x := by
  obtain ⟨h0, h1, -⟩ := s_cyl_1_aux_rz_comp φ x
  unfold cylR
  rw [h0, h1]
  congr 1
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq φ

/-- Rotation about the axis preserves `cylR` and `merid`, rotates `eR` and `ePhi` into the frame at
the rotated point, fixes `eZ`, and is linear. -/
theorem rotZ_frame (r₀ z₀ φ : ℝ) (x : R3) :
    cylR (rotZ φ x) = cylR x ∧ merid r₀ z₀ (rotZ φ x) = merid r₀ z₀ x ∧
    rotZ φ (eR x) = eR (rotZ φ x) ∧ rotZ φ (ePhi x) = ePhi (rotZ φ x) ∧ rotZ φ eZ = eZ ∧
    (∀ a b : ℝ, ∀ v w : R3, rotZ φ (a • v + b • w) = a • rotZ φ v + b • rotZ φ w) := by
  have hc0 : ∀ v : R3, rotZ φ v 0 = Real.cos φ * v 0 - Real.sin φ * v 1 :=
    fun v ↦ (s_cyl_1_aux_rz_comp φ v).1
  have hc1 : ∀ v : R3, rotZ φ v 1 = Real.sin φ * v 0 + Real.cos φ * v 1 :=
    fun v ↦ (s_cyl_1_aux_rz_comp φ v).2.1
  have hc2 : ∀ v : R3, rotZ φ v 2 = v 2 := fun v ↦ (s_cyl_1_aux_rz_comp φ v).2.2
  have hr0 : ∀ v : R3, eR v 0 = v 0 / cylR v := fun v ↦ (s_cyl_1_aux_fo_comp v).1
  have hr1 : ∀ v : R3, eR v 1 = v 1 / cylR v := fun v ↦ (s_cyl_1_aux_fo_comp v).2.1
  have hr2 : ∀ v : R3, eR v 2 = 0 := fun v ↦ (s_cyl_1_aux_fo_comp v).2.2.1
  have hp0 : ∀ v : R3, ePhi v 0 = -(v 1 / cylR v) := fun v ↦ (s_cyl_1_aux_fo_comp v).2.2.2.1
  have hp1 : ∀ v : R3, ePhi v 1 = v 0 / cylR v := fun v ↦ (s_cyl_1_aux_fo_comp v).2.2.2.2.1
  have hp2 : ∀ v : R3, ePhi v 2 = 0 := fun v ↦ (s_cyl_1_aux_fo_comp v).2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, hz0, hz1, hz2⟩ := s_cyl_1_aux_fo_comp x
  have hcyl : cylR (rotZ φ x) = cylR x := s_cyl_1_aux_rz_cyl φ x
  refine ⟨hcyl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [merid, hcyl, hc2]
  · ext i
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Fin.mk_one, hc0, hc1,
        hc2, hr0, hr1, hr2, hcyl] <;> ring
  · ext i
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Fin.mk_one, hc0, hc1,
        hc2, hp0, hp1, hp2, hcyl] <;> ring
  · ext i
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Fin.mk_one, hc0,
        hc1, hc2, hz0, hz1, hz2] <;> ring
  · intro a b v w
    ext i
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Fin.mk_one, hc0, hc1,
        hc2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- All lifts, and the sum of a poloidal and a swirl lift, are axisymmetric. -/
theorem axisymmetric_lifts (r₀ z₀ : ℝ) (f Γ : R2 → ℝ) (v : R2 → R2) :
    Axisymmetric (liftAzim r₀ z₀ f) ∧ Axisymmetric (liftSwirl r₀ z₀ Γ) ∧
    Axisymmetric (liftPol r₀ z₀ v) ∧
    Axisymmetric (fun x ↦ liftPol r₀ z₀ v x + liftSwirl r₀ z₀ Γ x) := by
  have hsmul : ∀ (φ : ℝ) (a : ℝ) (w : R3), rotZ φ (a • w) = a • rotZ φ w := by
    intro φ a w
    have h := (rotZ_frame r₀ z₀ φ w).2.2.2.2.2 a 0 w 0
    simpa using h
  have hadd : ∀ (φ : ℝ) (w w' : R3), rotZ φ (w + w') = rotZ φ w + rotZ φ w' := by
    intro φ w w'
    have h := (rotZ_frame r₀ z₀ φ w).2.2.2.2.2 1 1 w w'
    simpa using h
  have hA : Axisymmetric (liftAzim r₀ z₀ f) := by
    intro φ x
    obtain ⟨_, hmer, _, hP, _, _⟩ := rotZ_frame r₀ z₀ φ x
    change f (merid r₀ z₀ (rotZ φ x)) • ePhi (rotZ φ x) = rotZ φ (f (merid r₀ z₀ x) • ePhi x)
    rw [hmer, hsmul, hP]
  have hS : Axisymmetric (liftSwirl r₀ z₀ Γ) := by
    intro φ x
    obtain ⟨hcyl, hmer, _, hP, _, _⟩ := rotZ_frame r₀ z₀ φ x
    change (Γ (merid r₀ z₀ (rotZ φ x)) / cylR (rotZ φ x)) • ePhi (rotZ φ x)
      = rotZ φ ((Γ (merid r₀ z₀ x) / cylR x) • ePhi x)
    rw [hmer, hcyl, hsmul, hP]
  have hPo : Axisymmetric (liftPol r₀ z₀ v) := by
    intro φ x
    obtain ⟨_, hmer, hR, _, hZ, hlin⟩ := rotZ_frame r₀ z₀ φ x
    change (v (merid r₀ z₀ (rotZ φ x)) 1) • eR (rotZ φ x) + (v (merid r₀ z₀ (rotZ φ x)) 0) • eZ
      = rotZ φ ((v (merid r₀ z₀ x) 1) • eR x + (v (merid r₀ z₀ x) 0) • eZ)
    rw [hmer, hlin, hR, hZ]
  refine ⟨hA, hS, hPo, fun φ x ↦ ?_⟩
  change liftPol r₀ z₀ v (rotZ φ x) + liftSwirl r₀ z₀ Γ (rotZ φ x)
    = rotZ φ (liftPol r₀ z₀ v x + liftSwirl r₀ z₀ Γ x)
  rw [hadd, hPo φ x, hS φ x]

/-- For `G` supported in the disc of radius `R₀ < r₀`, its lifts vanish where `r < r₀ - R₀` and are
supported in the solid torus, which is compact, off the axis and inside an explicit ball. -/
theorem lift_support (r₀ z₀ R₀ : ℝ) (hR : R₀ < r₀) (G : R2 → ℝ)
    (hG : tsupport G ⊆ closedBall (0 : R2) R₀) :
    (∀ x, cylR x < r₀ - R₀ → liftFun r₀ z₀ G x = 0 ∧ liftAzim r₀ z₀ G x = 0 ∧
      liftSwirl r₀ z₀ G x = 0) ∧
    tsupport (liftFun r₀ z₀ G) ⊆ solidTorus r₀ z₀ R₀ ∧ tsupport (liftAzim r₀ z₀ G) ⊆
      solidTorus r₀ z₀ R₀ ∧
    tsupport (liftSwirl r₀ z₀ G) ⊆ solidTorus r₀ z₀ R₀ ∧ solidTorus r₀ z₀ R₀ ⊆ offAxis ∧
    IsCompact (solidTorus r₀ z₀ R₀) ∧ solidTorus r₀ z₀ R₀ ⊆
      closedBall (0 : R3) (|z₀| + r₀ + 2 * R₀) := by
  have hm0 : ∀ x : R3, merid r₀ z₀ x 0 = x 2 - z₀ := by
    intro x; simp [merid, e]
  have hm1 : ∀ x : R3, merid r₀ z₀ x 1 = cylR x - r₀ := by
    intro x; simp [merid, e]
  have hle1 : ∀ x : R3, |cylR x - r₀| ≤ ‖merid r₀ z₀ x‖ := by
    intro x
    have h := PiLp.norm_apply_le (merid r₀ z₀ x) 1
    rw [hm1] at h; simpa using h
  have hle0 : ∀ x : R3, |x 2 - z₀| ≤ ‖merid r₀ z₀ x‖ := by
    intro x
    have h := PiLp.norm_apply_le (merid r₀ z₀ x) 0
    rw [hm0] at h; simpa using h
  have hcyl_nn : ∀ x : R3, 0 ≤ cylR x := fun x ↦ Real.sqrt_nonneg _
  have hG0 : ∀ y : R2, R₀ < ‖y‖ → G y = 0 := by
    intro y hy
    by_contra h
    have h1 : y ∈ tsupport G := subset_tsupport _ (Function.mem_support.mpr h)
    have h2 := hG h1
    rw [mem_closedBall_zero_iff] at h2
    linarith
  have hcylc : Continuous cylR := by
    unfold cylR; fun_prop
  have hmc : Continuous (merid r₀ z₀) := by
    unfold merid; fun_prop
  have hclosed : IsClosed (solidTorus r₀ z₀ R₀) := by
    have : solidTorus r₀ z₀ R₀ = merid r₀ z₀ ⁻¹' closedBall (0 : R2) R₀ := rfl
    rw [this]; exact isClosed_closedBall.preimage hmc
  have hsuppF : Function.support (liftFun r₀ z₀ G) ⊆ solidTorus r₀ z₀ R₀ := by
    intro x hx
    have hx' : G (merid r₀ z₀ x) ≠ 0 := hx
    exact hG (subset_tsupport _ (Function.mem_support.mpr hx'))
  have hsuppA : Function.support (liftAzim r₀ z₀ G) ⊆ solidTorus r₀ z₀ R₀ := by
    intro x hx
    apply hsuppF
    intro h0
    apply hx
    have h0' : G (merid r₀ z₀ x) = 0 := h0
    simp [liftAzim, h0']
  have hsuppS : Function.support (liftSwirl r₀ z₀ G) ⊆ solidTorus r₀ z₀ R₀ := by
    intro x hx
    apply hsuppF
    intro h0
    apply hx
    have h0' : G (merid r₀ z₀ x) = 0 := h0
    simp [liftSwirl, h0']
  have hball : solidTorus r₀ z₀ R₀ ⊆ closedBall (0 : R3) (|z₀| + r₀ + 2 * R₀) := by
    intro x hx
    have hx' : ‖merid r₀ z₀ x‖ ≤ R₀ := by
      have : merid r₀ z₀ x ∈ closedBall (0 : R2) R₀ := hx
      rwa [mem_closedBall_zero_iff] at this
    rw [mem_closedBall_zero_iff]
    have h1 := hle1 x
    have h0 := hle0 x
    have hc : cylR x ≤ r₀ + R₀ := by grind
    have h2 : |x 2| ≤ |z₀| + R₀ := by grind
    have hn : ‖x‖ ≤ cylR x + |x 2| := by
      have hsq : ‖x‖ ^ 2 = cylR x ^ 2 + (x 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, cylR,
          Real.sq_sqrt (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))]
      have hx2 : (x 2) ^ 2 = |x 2| ^ 2 := (sq_abs _).symm
      have hnn : 0 ≤ cylR x + |x 2| := add_nonneg (hcyl_nn x) (abs_nonneg _)
      nlinarith [norm_nonneg x, hcyl_nn x, abs_nonneg (x 2)]
    linarith
  refine ⟨?_, closure_minimal hsuppF hclosed, closure_minimal hsuppA hclosed,
    closure_minimal hsuppS hclosed, ?_, ?_, hball⟩
  · intro x hx
    have hGx : G (merid r₀ z₀ x) = 0 := by grind
    refine ⟨hGx, ?_, ?_⟩
    · simp [liftAzim, hGx]
    · simp [liftSwirl, hGx]
  · intro x hx
    have hx' : ‖merid r₀ z₀ x‖ ≤ R₀ := by
      have : merid r₀ z₀ x ∈ closedBall (0 : R2) R₀ := hx
      rwa [mem_closedBall_zero_iff] at this
    have h1 := hle1 x
    change 0 < cylR x
    have := (abs_le.mp (h1.trans hx')).1
    linarith
  · exact (isCompact_closedBall (0 : R3) _).of_isClosed_subset hclosed hball

/-- A field smooth off the axis and zero near the axis is smooth everywhere. -/
private lemma s_cyl_2_aux_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : R3 → E) (δ : ℝ) (hδ : 0 < δ)
    (hU : ContDiffOn ℝ ∞ f offAxis) (hV : ∀ x, cylR x < δ → f x = 0) : ContDiff ℝ ∞ f := by
  have hopen : IsOpen offAxis := cylR_contDiffOn.1
  have hcont : Continuous cylR := by unfold cylR; fun_prop
  have hVopen : IsOpen {y : R3 | cylR y < δ} := isOpen_lt hcont continuous_const
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ offAxis
  · exact hU.contDiffAt (hopen.mem_nhds hx)
  · have hx' : cylR x < δ := by
      have : ¬ (0 < cylR x) := hx
      linarith
    have hev : f =ᶠ[𝓝 x] (fun _ ↦ 0) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hVopen.mem_nhds hx', fun y hy ↦ hV y hy⟩
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- For a smooth `G` supported in the disc of radius `R₀ < r₀`, the scalar, azimuthal and swirl
lifts are smooth and compactly supported. -/
theorem lift_contDiff (r₀ z₀ R₀ : ℝ) (hR : R₀ < r₀) (G : R2 → ℝ)
    (hG : IsSmoothSupportedIn (closedBall (0 : R2) R₀) G) :
    ContDiff ℝ ∞ (liftFun r₀ z₀ G) ∧ HasCompactSupport (liftFun r₀ z₀ G) ∧
    ContDiff ℝ ∞ (liftAzim r₀ z₀ G) ∧ HasCompactSupport (liftAzim r₀ z₀ G) ∧
    ContDiff ℝ ∞ (liftSwirl r₀ z₀ G) ∧ HasCompactSupport (liftSwirl r₀ z₀ G) := by
  obtain ⟨hGs, _, hGt⟩ := hG
  obtain ⟨hzero, htF, htA, htS, _, hK, _⟩ := lift_support r₀ z₀ R₀ hR G hGt
  have hδ : 0 < r₀ - R₀ := by linarith
  obtain ⟨_, hcyl⟩ := cylR_contDiffOn
  obtain ⟨_, hePhi, hmer⟩ := frame_contDiffOn r₀ z₀
  have hF : ContDiffOn ℝ ∞ (liftFun r₀ z₀ G) offAxis := hGs.comp_contDiffOn hmer
  have hA : ContDiffOn ℝ ∞ (liftAzim r₀ z₀ G) offAxis := hF.smul hePhi
  have hne : ∀ x ∈ offAxis, cylR x ≠ 0 := fun x hx ↦ ne_of_gt hx
  have hS : ContDiffOn ℝ ∞ (liftSwirl r₀ z₀ G) offAxis := (hF.div hcyl hne).smul hePhi
  exact ⟨s_cyl_2_aux_glue _ _ hδ hF (fun x hx ↦ (hzero x hx).1),
    hK.of_isClosed_subset (isClosed_tsupport _) htF,
    s_cyl_2_aux_glue _ _ hδ hA (fun x hx ↦ (hzero x hx).2.1),
    hK.of_isClosed_subset (isClosed_tsupport _) htA,
    s_cyl_2_aux_glue _ _ hδ hS (fun x hx ↦ (hzero x hx).2.2),
    hK.of_isClosed_subset (isClosed_tsupport _) htS⟩

/-- The radial slot of `merid` is `r - r₀`. -/
private lemma s_cyl_2_aux_b_merid1 (r₀ z₀ : ℝ) (x : R3) : merid r₀ z₀ x 1 = cylR x - r₀ := by
  simp [merid, e]

/-- The height slot of `merid` is `x 2 - z₀`. -/
private lemma s_cyl_2_aux_b_merid0 (r₀ z₀ : ℝ) (x : R3) : merid r₀ z₀ x 0 = x 2 - z₀ := by
  simp [merid, e]

/-- The solid torus is closed and compact. -/
private lemma s_cyl_2_aux_b_torus (r₀ z₀ M : ℝ) :
    IsClosed (solidTorus r₀ z₀ M) ∧ IsCompact (solidTorus r₀ z₀ M) := by
  have hcylc : Continuous cylR := by unfold cylR; fun_prop
  have hmc : Continuous (merid r₀ z₀) := by unfold merid; fun_prop
  have hclosed : IsClosed (solidTorus r₀ z₀ M) := by
    have : solidTorus r₀ z₀ M = merid r₀ z₀ ⁻¹' closedBall (0 : R2) M := rfl
    rw [this]; exact isClosed_closedBall.preimage hmc
  have hball : solidTorus r₀ z₀ M ⊆ closedBall (0 : R3) (|z₀| + r₀ + 2 * M) := by
    intro x hx
    have hx' : ‖merid r₀ z₀ x‖ ≤ M := by
      have : merid r₀ z₀ x ∈ closedBall (0 : R2) M := hx
      rwa [mem_closedBall_zero_iff] at this
    rw [mem_closedBall_zero_iff]
    have h1 : |cylR x - r₀| ≤ ‖merid r₀ z₀ x‖ := by
      have h := PiLp.norm_apply_le (merid r₀ z₀ x) 1
      rw [s_cyl_2_aux_b_merid1] at h; simpa using h
    have h0 : |x 2 - z₀| ≤ ‖merid r₀ z₀ x‖ := by
      have h := PiLp.norm_apply_le (merid r₀ z₀ x) 0
      rw [s_cyl_2_aux_b_merid0] at h; simpa using h
    have hcyl_nn : 0 ≤ cylR x := Real.sqrt_nonneg _
    have hc : cylR x ≤ r₀ + M := by grind
    have h2 : |x 2| ≤ |z₀| + M := by grind
    have hn : ‖x‖ ≤ cylR x + |x 2| := by
      have hsq : ‖x‖ ^ 2 = cylR x ^ 2 + (x 2) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, cylR,
          Real.sq_sqrt (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))]
      have hx2 : (x 2) ^ 2 = |x 2| ^ 2 := (sq_abs _).symm
      have hnn : 0 ≤ cylR x + |x 2| := add_nonneg hcyl_nn (abs_nonneg _)
      nlinarith [norm_nonneg x, hcyl_nn, abs_nonneg (x 2)]
    linarith
  exact ⟨hclosed, (isCompact_closedBall (0 : R3) _).of_isClosed_subset hclosed hball⟩

/-- An admissible source stays a positive distance `δ` from the axis in the half-plane. -/
private lemma s_cyl_2_aux_b_delta (r₀ : ℝ) (hr₀ : 0 < r₀) (G : R2 → ℝ) (hG : AdmSrc r₀ G) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ tsupport G, δ - r₀ ≤ y 1 := by
  obtain ⟨_, hGc, hGt⟩ := hG
  by_cases hne : (tsupport G).Nonempty
  · have hcont : ContinuousOn (fun y : R2 ↦ y 1) (tsupport G) := by fun_prop
    obtain ⟨y₀, hy₀, hmin⟩ := hGc.exists_isMinOn hne hcont
    refine ⟨r₀ + y₀ 1, ?_, ?_⟩
    · have : -r₀ < y₀ 1 := hGt hy₀
      linarith
    · intro y hy
      have : y₀ 1 ≤ y 1 := isMinOn_iff.mp hmin y hy
      linarith
  · refine ⟨r₀, hr₀, ?_⟩
    intro y hy
    exact absurd ⟨y, hy⟩ hne

/-- The rotation by angle 0 is the identity. -/
private lemma s_cyl_2_aux_b_rotZ_zero (x : R3) : rotZ 0 x = x := by
  ext i
  fin_cases i <;> simp [rotZ, e3]

/-- An azimuthal lift is divergence-free off the axis. -/
private lemma s_cyl_2_aux_b_div (r₀ z₀ : ℝ) (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f) (x : R3)
    (hx : x ∈ offAxis) : div3 (liftAzim r₀ z₀ f) x = 0 := by
  obtain ⟨hopen, hcyl⟩ := cylR_contDiffOn
  obtain ⟨-, -, hmer⟩ := frame_contDiffOn r₀ z₀
  have hFon : ContDiffOn ℝ ∞ (fun y ↦ f (merid r₀ z₀ y) / cylR y) offAxis :=
    (hf.comp_contDiffOn hmer).div hcyl (fun y hy ↦ ne_of_gt hy)
  have hFd : DifferentiableAt ℝ (fun y ↦ f (merid r₀ z₀ y) / cylR y) x :=
    (hFon.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)
  set F : R3 → ℝ := fun y ↦ f (merid r₀ z₀ y) / cylR y
  have hu0 : (fun y ↦ liftAzim r₀ z₀ f y 0) = fun y ↦ -(F y * y 1) := by
    funext y; simp [liftAzim, ePhi, e3, F]; ring
  have hu1 : (fun y ↦ liftAzim r₀ z₀ f y 1) = fun y ↦ F y * y 0 := by
    funext y; simp [liftAzim, ePhi, e3, F]; ring
  have hu2 : (fun y ↦ liftAzim r₀ z₀ f y 2) = fun _ ↦ (0 : ℝ) := by
    funext y; simp [liftAzim, ePhi, e3]
  have hc0 : HasFDerivAt (fun y : R3 ↦ y 0) (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0) x :=
    PiLp.hasFDerivAt_apply 2 x 0
  have hc1 : HasFDerivAt (fun y : R3 ↦ y 1) (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1) x :=
    PiLp.hasFDerivAt_apply 2 x 1
  have hd0 : fderiv ℝ (fun y ↦ -(F y * y 1)) x (e3 0) = -(x 1 * fderiv ℝ F x (e3 0)) := by
    have h : HasFDerivAt (fun y : R3 ↦ -(F y * y 1))
        (-(F x • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1 + x 1 • fderiv ℝ F x)) x :=
      (hFd.hasFDerivAt.mul hc1).neg
    rw [h.fderiv]
    simp [e3]
  have hd1 : fderiv ℝ (fun y ↦ F y * y 0) x (e3 1) = x 0 * fderiv ℝ F x (e3 1) := by
    have h : HasFDerivAt (fun y : R3 ↦ F y * y 0)
        (F x • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0 + x 0 • fderiv ℝ F x) x :=
      hFd.hasFDerivAt.mul hc0
    rw [h.fderiv]
    simp [e3]
  have hrot : ∀ φ, F (rotZ φ x) = F x := by
    intro φ
    obtain ⟨h1, h2, -⟩ := rotZ_frame r₀ z₀ φ x
    simp [F, h1, h2]
  have horb : HasDerivAt (fun φ ↦ rotZ φ x) (-(x 1) • e3 0 + (x 0) • e3 1) 0 := by
    have h : HasDerivAt (fun φ ↦ (Real.cos φ * x 0 - Real.sin φ * x 1) • e3 0 +
        (Real.sin φ * x 0 + Real.cos φ * x 1) • e3 1 + (x 2) • e3 2)
        (((-Real.sin 0) * x 0 - Real.cos 0 * x 1) • e3 0 +
          (Real.cos 0 * x 0 + (-Real.sin 0) * x 1) • e3 1 + 0) 0 :=
      (((((Real.hasDerivAt_cos 0).mul_const (x 0)).sub
        ((Real.hasDerivAt_sin 0).mul_const (x 1))).smul_const (e3 0)).add
        ((((Real.hasDerivAt_sin 0).mul_const (x 0)).add
        ((Real.hasDerivAt_cos 0).mul_const (x 1))).smul_const (e3 1))).add
        (hasDerivAt_const (0 : ℝ) ((x 2) • e3 2))
    have hfun : (fun φ ↦ rotZ φ x) = (fun φ ↦ (Real.cos φ * x 0 - Real.sin φ * x 1) • e3 0 +
        (Real.sin φ * x 0 + Real.cos φ * x 1) • e3 1 + (x 2) • e3 2) := by rfl
    rw [hfun]
    convert h using 1
    simp
  have hcomp : HasDerivAt (fun φ ↦ F (rotZ φ x))
      (fderiv ℝ F x (-(x 1) • e3 0 + (x 0) • e3 1)) 0 := by
    have hFd' : HasFDerivAt F (fderiv ℝ F x) (rotZ 0 x) := by
      rw [s_cyl_2_aux_b_rotZ_zero]; exact hFd.hasFDerivAt
    exact hFd'.comp_hasDerivAt 0 horb
  have hconst : HasDerivAt (fun φ ↦ F (rotZ φ x)) 0 0 := by
    have : (fun φ ↦ F (rotZ φ x)) = fun _ ↦ F x := funext hrot
    rw [this]; exact hasDerivAt_const 0 (F x)
  have hkey : fderiv ℝ F x (-(x 1) • e3 0 + (x 0) • e3 1) = 0 := hcomp.unique hconst
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hkey
  unfold div3 pd3
  rw [Fin.sum_univ_three, hu0, hu1, hu2, hd0, hd1, fderiv_const_apply]
  simp only [zero_apply]
  linarith

/-- For an admissible source the lifts are smooth, compactly supported, zero near the axis, and the
azimuthal lift is supported off the axis and divergence-free. -/
theorem lift_contDiff_adm (r₀ z₀ : ℝ) (hr₀ : 0 < r₀) (G : R2 → ℝ) (hG : AdmSrc r₀ G) :
    ContDiff ℝ ∞ (liftFun r₀ z₀ G) ∧ HasCompactSupport (liftFun r₀ z₀ G) ∧
    ContDiff ℝ ∞ (liftAzim r₀ z₀ G) ∧ HasCompactSupport (liftAzim r₀ z₀ G) ∧
    ContDiff ℝ ∞ (liftSwirl r₀ z₀ G) ∧ HasCompactSupport (liftSwirl r₀ z₀ G) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ x, cylR x < δ → liftFun r₀ z₀ G x = 0 ∧ liftAzim r₀ z₀ G x = 0 ∧
      liftSwirl r₀ z₀ G x = 0) ∧
    tsupport (liftAzim r₀ z₀ G) ⊆ offAxis ∧ (∀ x, div3 (liftAzim r₀ z₀ G) x = 0) := by
  obtain ⟨hGs, hGc, hGt⟩ := hG
  obtain ⟨δ, hδ, hδsupp⟩ := s_cyl_2_aux_b_delta r₀ hr₀ G ⟨hGs, hGc, hGt⟩
  obtain ⟨_, hcyl⟩ := cylR_contDiffOn
  obtain ⟨_, hePhi, hmer⟩ := frame_contDiffOn r₀ z₀
  have hcylc : Continuous cylR := by unfold cylR; fun_prop
  have hmc : Continuous (merid r₀ z₀) := by unfold merid; fun_prop
  have hzeroG : ∀ x, cylR x < δ → G (merid r₀ z₀ x) = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 := hδsupp _ hmem
    rw [s_cyl_2_aux_b_merid1] at h1
    linarith
  have hzero : ∀ x, cylR x < δ →
      liftFun r₀ z₀ G x = 0 ∧ liftAzim r₀ z₀ G x = 0 ∧ liftSwirl r₀ z₀ G x = 0 := by
    intro x hx
    have h := hzeroG x hx
    exact ⟨h, by simp [liftAzim, h], by simp [liftSwirl, h]⟩
  have hF : ContDiffOn ℝ ∞ (liftFun r₀ z₀ G) offAxis := hGs.comp_contDiffOn hmer
  have hA : ContDiffOn ℝ ∞ (liftAzim r₀ z₀ G) offAxis := hF.smul hePhi
  have hne : ∀ x ∈ offAxis, cylR x ≠ 0 := fun x hx ↦ ne_of_gt hx
  have hS : ContDiffOn ℝ ∞ (liftSwirl r₀ z₀ G) offAxis := (hF.div hcyl hne).smul hePhi
  obtain ⟨M, hM⟩ := hGc.isBounded.subset_closedBall (0 : R2)
  obtain ⟨hTclosed, hTcpt⟩ := s_cyl_2_aux_b_torus r₀ z₀ M
  have hsuppF : Function.support (liftFun r₀ z₀ G) ⊆ solidTorus r₀ z₀ M := by
    intro x hx
    have hx' : G (merid r₀ z₀ x) ≠ 0 := hx
    exact hM (subset_tsupport _ (Function.mem_support.mpr hx'))
  have hsuppA : Function.support (liftAzim r₀ z₀ G) ⊆ Function.support (liftFun r₀ z₀ G) := by
    intro x hx h0
    apply hx
    have h0' : G (merid r₀ z₀ x) = 0 := h0
    simp [liftAzim, h0']
  have hsuppS : Function.support (liftSwirl r₀ z₀ G) ⊆ Function.support (liftFun r₀ z₀ G) := by
    intro x hx h0
    apply hx
    have h0' : G (merid r₀ z₀ x) = 0 := h0
    simp [liftSwirl, h0']
  have hcF : HasCompactSupport (liftFun r₀ z₀ G) :=
    hTcpt.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hsuppF hTclosed)
  have hcA : HasCompactSupport (liftAzim r₀ z₀ G) :=
    hTcpt.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (hsuppA.trans hsuppF) hTclosed)
  have hcS : HasCompactSupport (liftSwirl r₀ z₀ G) :=
    hTcpt.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (hsuppS.trans hsuppF) hTclosed)
  have hToff : tsupport (liftAzim r₀ z₀ G) ⊆ offAxis := by
    have hclosed : IsClosed (merid r₀ z₀ ⁻¹' tsupport G) := (isClosed_tsupport G).preimage hmc
    have hsub : Function.support (liftAzim r₀ z₀ G) ⊆ merid r₀ z₀ ⁻¹' tsupport G := by
      intro x hx
      have hx' : G (merid r₀ z₀ x) ≠ 0 := hsuppA hx
      exact subset_tsupport _ (Function.mem_support.mpr hx')
    refine (closure_minimal hsub hclosed).trans ?_
    intro x hx
    have h1 : -r₀ < merid r₀ z₀ x 1 := hGt hx
    rw [s_cyl_2_aux_b_merid1] at h1
    change 0 < cylR x
    linarith
  have hdiv : ∀ x, div3 (liftAzim r₀ z₀ G) x = 0 := by
    intro x
    by_cases hx : x ∈ offAxis
    · exact s_cyl_2_aux_b_div r₀ z₀ G hGs x hx
    · have hx' : cylR x < δ := by
        have : ¬ (0 < cylR x) := hx
        linarith
      have hVopen : IsOpen {y : R3 | cylR y < δ} := isOpen_lt hcylc continuous_const
      have hev : ∀ i : Fin 3, (fun y ↦ liftAzim r₀ z₀ G y i) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
        intro i
        exact Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨_, hVopen.mem_nhds hx', fun y hy ↦ by simp [(hzero y hy).2.1]⟩
      unfold div3 pd3
      simp [(hev _).fderiv_eq]
  exact ⟨s_cyl_2_aux_glue _ _ hδ hF (fun x hx ↦ (hzero x hx).1), hcF,
    s_cyl_2_aux_glue _ _ hδ hA (fun x hx ↦ (hzero x hx).2.1), hcA,
    s_cyl_2_aux_glue _ _ hδ hS (fun x hx ↦ (hzero x hx).2.2), hcS,
    ⟨δ, hδ, hzero⟩, hToff, hdiv⟩

/-- The components of the velocity of an admissible stream function are admissible. -/
private theorem s_pot_8_auxC3 (r₀ : ℝ) (Ψ : R2 → ℝ) (hΨ : AdmSrc r₀ Ψ) (i : Fin 2) :
    AdmSrc r₀ (fun y ↦ streamVel r₀ Ψ y i) := by
  obtain ⟨hs, hc, hsub⟩ := hΨ
  have hsv : (fun y ↦ streamVel r₀ Ψ y i) = fun y ↦ -(rr r₀ y)⁻¹ * perpGrad Ψ y i := by rfl
  have hzero : ∀ y, y ∉ tsupport Ψ → -(rr r₀ y)⁻¹ * perpGrad Ψ y i = 0 := by
    intro y hy
    simp [perpGrad_eq_zero_of_notMem_tsupport Ψ hy]
  have hrr : ContDiff ℝ ∞ (rr r₀) := by
    change ContDiff ℝ ∞ (fun y : R2 ↦ r₀ + y 1)
    exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  have hpg : ContDiff ℝ ∞ (fun y ↦ perpGrad Ψ y i) :=
    contDiff_euclidean.1 (contDiff_perpGrad hs) i
  rw [hsv]
  refine ⟨?_, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
    by_cases hy : y ∈ tsupport Ψ
    · have hpos : 0 < rr r₀ y := by
        have : y ∈ halfPlane r₀ := hsub hy
        simp only [halfPlane, Set.mem_ofPred_eq] at this
        change 0 < r₀ + y 1
        linarith
      exact ((hrr.contDiffAt.inv hpos.ne').neg).mul hpg.contDiffAt
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      exact Filter.eventuallyEq_of_mem ((isClosed_tsupport Ψ).isOpen_compl.mem_nhds hy)
        (fun z hz ↦ hzero z hz)
  · exact HasCompactSupport.intro hc hzero
  · refine (closure_minimal (fun z hz ↦ ?_) (isClosed_tsupport Ψ)).trans hsub
    by_contra h
    exact hz (hzero z h)

/-- A meridional velocity with admissible components has a smooth, compactly supported poloidal lift
that vanishes near the axis. -/
theorem liftPol_contDiff_adm (r₀ z₀ : ℝ) (hr₀ : 0 < r₀) (v : R2 → R2)
    (hv : ∀ i : Fin 2, AdmSrc r₀ (fun y ↦ v y i)) :
    ContDiff ℝ ∞ (liftPol r₀ z₀ v) ∧ HasCompactSupport (liftPol r₀ z₀ v) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ x, cylR x < δ → liftPol r₀ z₀ v x = 0) ∧
    (∀ Ψ : R2 → ℝ, AdmSrc r₀ Ψ → ∀ i : Fin 2, AdmSrc r₀ (fun y ↦ streamVel r₀ Ψ y i)) := by
  obtain ⟨hF1, hF1c, -, -, -, -, ⟨δ₁, hδ₁, hz₁⟩, -, -⟩ := lift_contDiff_adm r₀ z₀ hr₀ _ (hv 1)
  obtain ⟨hF0, hF0c, -, -, -, -, ⟨δ₀, hδ₀, hz₀⟩, -, -⟩ := lift_contDiff_adm r₀ z₀ hr₀ _ (hv 0)
  have hrepr : liftPol r₀ z₀ v = fun x ↦
      liftFun r₀ z₀ (fun y ↦ v y 1) x • eR x + liftFun r₀ z₀ (fun y ↦ v y 0) x • eZ := rfl
  have hcylc : Continuous cylR := by
    unfold cylR; fun_prop
  have hopen : IsOpen offAxis := cylR_contDiffOn.1
  refine ⟨?_, ?_, ?_, fun Ψ hΨ i ↦ s_pot_8_auxC3 r₀ Ψ hΨ i⟩
  · rw [hrepr]
    refine (contDiff_iff_contDiffAt.2 fun x ↦ ?_).add (hF0.smul contDiff_const)
    by_cases hx : x ∈ offAxis
    · exact hF1.contDiffAt.smul ((frame_contDiffOn r₀ z₀).1.contDiffAt (hopen.mem_nhds hx))
    · have hle : cylR x < δ₁ := lt_of_le_of_lt (not_lt.1 hx) hδ₁
      have hU : IsOpen {y : R3 | cylR y < δ₁} := isOpen_lt hcylc continuous_const
      refine (contDiffAt_const (c := (0 : R3))).congr_of_eventuallyEq ?_
      exact Filter.eventuallyEq_of_mem (hU.mem_nhds hle) (fun y hy ↦ by
        have h0 : liftFun r₀ z₀ (fun y ↦ v y 1) y = 0 := (hz₁ y hy).1
        simp [h0])
  · rw [hrepr]
    refine HasCompactSupport.intro (hF1c.union hF0c) fun x hx ↦ ?_
    have h1 : liftFun r₀ z₀ (fun y ↦ v y 1) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inl h)
    have h0 : liftFun r₀ z₀ (fun y ↦ v y 0) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (Or.inr h)
    simp [h1, h0]
  · refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun x hx ↦ ?_⟩
    have h1 : liftFun r₀ z₀ (fun y ↦ v y 1) x = 0 :=
      (hz₁ x (lt_of_lt_of_le hx (min_le_right _ _))).1
    have h0 : liftFun r₀ z₀ (fun y ↦ v y 0) x = 0 := (hz₀ x (lt_of_lt_of_le hx (min_le_left _ _))).1
    rw [hrepr]
    simp [h1, h0]

/-- The distance to the axis is continuous. -/
theorem s_cyl_3_aux_cylR_cont : Continuous cylR := by
  unfold cylR; fun_prop

/-- A function supported in the disc of radius `R₀` vanishes at the meridional point of every `y`
with `cylR y < r₀ - R₀`. -/
private theorem s_cyl_3_aux_vanish (r₀ z₀ R₀ : ℝ) (g : R2 → ℝ)
    (hg : tsupport g ⊆ closedBall (0 : R2) R₀) (y : R3) (hy : cylR y < r₀ - R₀) :
    g (merid r₀ z₀ y) = 0 := by
  have hnot : merid r₀ z₀ y ∉ tsupport g := by
    intro hmem
    have h1 := hg hmem
    rw [mem_closedBall, dist_zero_right] at h1
    have h2 := abs_apply_le_norm (merid r₀ z₀ y) 1
    rw [s_cyl_2_aux_b_merid1] at h2
    have h3 : r₀ - cylR y ≤ |cylR y - r₀| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  exact image_eq_zero_of_notMem_tsupport hnot

/-- A function smooth on `[0, T) × offAxis` and zero for `r < r₀ - R₀` is smooth on
`[0, T) × R^3`. -/
private theorem s_cyl_3_aux_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r₀ R₀ T : ℝ) (hR : R₀ < r₀) (F : ℝ × R3 → E)
    (hF : ContDiffOn ℝ ∞ F (Ico 0 T ×ˢ offAxis))
    (hz : ∀ z ∈ Ico 0 T ×ˢ (univ : Set R3), cylR z.2 < r₀ - R₀ → F z = 0) :
    ContDiffOn ℝ ∞ F (Ico 0 T ×ˢ univ) := by
  refine contDiffOn_of_locally_contDiffOn fun z _ ↦ ?_
  by_cases h : cylR z.2 < r₀ - R₀
  · refine ⟨univ ×ˢ (cylR ⁻¹' Iio (r₀ - R₀)),
      isOpen_univ.prod (s_cyl_3_aux_cylR_cont.isOpen_preimage _ isOpen_Iio), ⟨mem_univ _, h⟩, ?_⟩
    exact contDiffOn_const.congr fun w hw ↦ hz w hw.1 hw.2.2
  · refine ⟨univ ×ˢ offAxis, isOpen_univ.prod cylR_contDiffOn.1, ⟨mem_univ _, ?_⟩, ?_⟩
    · change 0 < cylR z.2
      push Not at h; linarith
    · exact hF.mono fun w hw ↦ ⟨hw.1.1, hw.2.2⟩

/-- Lifts of a family smooth on `[0, T) × R2` and supported in a fixed disc of radius `R₀ < r₀` are
smooth on `[0, T) × R^3`. -/
theorem lift_contDiffOn_param (r₀ z₀ R₀ T : ℝ) (hR : R₀ < r₀) (G : ℝ → R2 → ℝ)
    (hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (Ico 0 T ×ˢ univ))
    (hsupp : ∀ t ∈ Ico 0 T, tsupport (G t) ⊆ closedBall (0 : R2) R₀) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ liftFun r₀ z₀ (G z.1) z.2) (Ico 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ liftAzim r₀ z₀ (G z.1) z.2) (Ico 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ liftSwirl r₀ z₀ (G z.1) z.2) (Ico 0 T ×ˢ univ) := by
  obtain ⟨_, hcyl⟩ := cylR_contDiffOn
  obtain ⟨_, hePhi, hmer⟩ := frame_contDiffOn r₀ z₀
  have hΛ : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ (z.1, merid r₀ z₀ z.2)) (Ico 0 T ×ˢ offAxis) :=
    contDiffOn_fst.prodMk (hmer.comp contDiffOn_snd fun w hw ↦ hw.2)
  have hmaps : MapsTo (fun z : ℝ × R3 ↦ (z.1, merid r₀ z₀ z.2)) (Ico 0 T ×ˢ offAxis)
      (Ico 0 T ×ˢ (univ : Set R2)) := fun w hw ↦ ⟨hw.1, mem_univ _⟩
  have hcomp : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ G z.1 (merid r₀ z₀ z.2)) (Ico 0 T ×ˢ offAxis) :=
    hG.comp hΛ hmaps
  have hePhi' : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ ePhi z.2) (Ico 0 T ×ˢ offAxis) :=
    hePhi.comp contDiffOn_snd fun w hw ↦ hw.2
  have hcyl' : ContDiffOn ℝ ∞ (fun z : ℝ × R3 ↦ cylR z.2) (Ico 0 T ×ˢ offAxis) :=
    hcyl.comp contDiffOn_snd fun w hw ↦ hw.2
  have hne : ∀ z ∈ Ico 0 T ×ˢ offAxis, cylR z.2 ≠ 0 :=
    fun z hz ↦ ne_of_gt (show 0 < cylR z.2 from hz.2)
  have hv : ∀ z ∈ Ico 0 T ×ˢ (univ : Set R3), cylR z.2 < r₀ - R₀ → G z.1 (merid r₀ z₀ z.2) = 0 :=
    fun z hz h ↦ s_cyl_3_aux_vanish r₀ z₀ R₀ (G z.1) (hsupp z.1 hz.1) z.2 h
  refine ⟨?_, ?_, ?_⟩
  · exact s_cyl_3_aux_glue r₀ R₀ T hR _ hcomp hv
  · refine s_cyl_3_aux_glue r₀ R₀ T hR _ (hcomp.smul hePhi') fun z hz h ↦ ?_
    change G z.1 (merid r₀ z₀ z.2) • ePhi z.2 = 0
    rw [hv z hz h, zero_smul]
  · refine s_cyl_3_aux_glue r₀ R₀ T hR _ ((hcomp.div hcyl' hne).smul hePhi') fun z hz h ↦ ?_
    change (G z.1 (merid r₀ z₀ z.2) / cylR z.2) • ePhi z.2 = 0
    rw [hv z hz h, zero_div, zero_smul]

/-- The lifts of zero are zero. -/
theorem lift_zero (r₀ z₀ : ℝ) :
    liftPol r₀ z₀ 0 = 0 ∧ liftSwirl r₀ z₀ 0 = 0 ∧ liftAzim r₀ z₀ 0 = 0 ∧ liftFun r₀ z₀ 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext x; simp [liftPol]
  · funext x; simp [liftSwirl]
  · funext x; simp [liftAzim]
  · funext _; simp [liftFun]

/-- Off the axis, the angular momentum of `liftPol v + liftSwirl Γ` and of `liftSwirl Γ` is
`Γ ∘ merid`: the swirl of the half-plane is the angular momentum of the flow. -/
theorem angMom_lift (r₀ z₀ : ℝ) (v : R2 → R2) (Γ : R2 → ℝ) (x : R3) (hx : x ∈ offAxis) :
    angMom (fun y ↦ liftPol r₀ z₀ v y + liftSwirl r₀ z₀ Γ y) x = Γ (merid r₀ z₀ x) ∧
    angMom (liftSwirl r₀ z₀ Γ) x = Γ (merid r₀ z₀ x) := by
  have hr : 0 < cylR x := hx
  have hr2 : cylR x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    unfold cylR; rw [Real.sq_sqrt (by positivity)]
  have hne : cylR x ≠ 0 := ne_of_gt hr
  constructor
  · simp only [angMom, liftPol, liftSwirl, eR, ePhi, eZ, e3, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul]
    simp
    field_simp
    rw [hr2]; ring
  · simp only [angMom, liftSwirl, ePhi, e3, PiLp.add_apply, PiLp.smul_apply,
      PiLp.single_apply, smul_eq_mul]
    simp
    field_simp
    rw [hr2]

/-- The derivative of `cylR` off the axis is `w ↦ (x 0 w 0 + x 1 w 1) / r`. -/
private theorem s_cyl_4_aux_dl_r (x : R3) (hx : x ∈ offAxis) :
    ∃ L : R3 →L[ℝ] ℝ, HasFDerivAt cylR L x ∧ ∀ w : R3, L w = (x 0 * w 0 + x 1 * w 1) / cylR x := by
  have h0 : HasFDerivAt (fun y : R3 ↦ y 0) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : R3 ↦ y 1) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt
  have hq := (h0.pow 2).add (h1.pow 2)
  have hr : 0 < cylR x := hx
  have hqpos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    have := hr; unfold cylR at this; exact Real.sqrt_pos.mp this
  have hs := hq.sqrt (ne_of_gt hqpos)
  refine ⟨_, hs, fun w ↦ ?_⟩
  have hc : cylR x = √(x 0 ^ 2 + x 1 ^ 2) := rfl
  simp only [smul_apply, FunLike.coe_add, Pi.add_apply, smul_eq_mul,
    EuclideanSpace.coe_proj, Pi.add_apply]
  rw [← hc]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
  field_simp

/-- The derivative of `merid` off the axis. -/
private theorem s_cyl_4_aux_dl_m (r₀ z₀ : ℝ) (x : R3) (hx : x ∈ offAxis) :
    ∃ L : R3 →L[ℝ] R2, HasFDerivAt (merid r₀ z₀) L x ∧
      ∀ w : R3, L w = (w 2) • e 0 + ((x 0 * w 0 + x 1 * w 1) / cylR x) • e 1 := by
  obtain ⟨Lr, hLr, hLrv⟩ := s_cyl_4_aux_dl_r x hx
  have h2 : HasFDerivAt (fun y : R3 ↦ y 2) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt
  have hm := ((h2.sub_const z₀).smul_const (e 0)).add ((hLr.sub_const r₀).smul_const (e 1))
  refine ⟨_, hm, fun w ↦ ?_⟩
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.coe_proj, hLrv]

/-- The divergence of a lifted pair off the axis is `div v + v_r / r` at the meridional point. -/
private theorem s_cyl_4_aux_dl_div (r₀ z₀ : ℝ) (v : R2 → R2) (Γ : R2 → ℝ) (x : R3)
    (hx : x ∈ offAxis)
    (hv : DifferentiableAt ℝ v (merid r₀ z₀ x)) (hΓ : DifferentiableAt ℝ Γ (merid r₀ z₀ x)) :
    div3 (fun y ↦ liftPol r₀ z₀ v y + liftSwirl r₀ z₀ Γ y) x
      = div2 v (merid r₀ z₀ x) + v (merid r₀ z₀ x) 1 / cylR x := by
  obtain ⟨Lr, hR, hLr⟩ := s_cyl_4_aux_dl_r x hx
  obtain ⟨Lm, hM, hLm⟩ := s_cyl_4_aux_dl_m r₀ z₀ x hx
  have hr : 0 < cylR x := hx
  have hne : cylR x ≠ 0 := hr.ne'
  have hr2 : cylR x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by unfold cylR; rw [Real.sq_sqrt (by positivity)]
  have hP : ∀ i : Fin 3, HasFDerivAt (fun y : R3 ↦ y i)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i) x :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt
  have hRinv : HasFDerivAt (fun y : R3 ↦ (cylR y)⁻¹) ((-(cylR x ^ 2)⁻¹) • Lr) x :=
    (hasDerivAt_inv hne).comp_hasFDerivAt x hR
  have hA : HasFDerivAt (fun y : R3 ↦ v (merid r₀ z₀ y) 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).comp
        ((fderiv ℝ v (merid r₀ z₀ x)).comp Lm)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.comp x (hv.hasFDerivAt.comp x hM)
  have hB : HasFDerivAt (fun y : R3 ↦ v (merid r₀ z₀ y) 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).comp
        ((fderiv ℝ v (merid r₀ z₀ x)).comp Lm)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.comp x (hv.hasFDerivAt.comp x hM)
  have hG : HasFDerivAt (fun y : R3 ↦ Γ (merid r₀ z₀ y)) ((fderiv ℝ Γ (merid r₀ z₀ x)).comp Lm) x :=
    hΓ.hasFDerivAt.comp x hM
  have hu0 : (fun y ↦ (liftPol r₀ z₀ v y + liftSwirl r₀ z₀ Γ y) 0)
      = fun y ↦ v (merid r₀ z₀ y) 1 * y 0 * (cylR y)⁻¹
          - Γ (merid r₀ z₀ y) * y 1 * (cylR y)⁻¹ * (cylR y)⁻¹ := by
    funext y
    simp only [liftPol, liftSwirl, eR, ePhi, eZ, e3, PiLp.add_apply, PiLp.smul_apply,
        PiLp.single_apply,
      smul_eq_mul]
    simp [div_eq_mul_inv]
    ring
  have hu1 : (fun y ↦ (liftPol r₀ z₀ v y + liftSwirl r₀ z₀ Γ y) 1)
      = fun y ↦ v (merid r₀ z₀ y) 1 * y 1 * (cylR y)⁻¹
          + Γ (merid r₀ z₀ y) * y 0 * (cylR y)⁻¹ * (cylR y)⁻¹ := by
    funext y
    simp only [liftPol, liftSwirl, eR, ePhi, eZ, e3, PiLp.add_apply, PiLp.smul_apply,
        PiLp.single_apply,
      smul_eq_mul]
    simp [div_eq_mul_inv]
    ring
  have hu2 : (fun y ↦ (liftPol r₀ z₀ v y + liftSwirl r₀ z₀ Γ y) 2) = fun y ↦
      v (merid r₀ z₀ y) 0 := by
    funext y
    simp only [liftPol, liftSwirl, eR, ePhi, eZ, e3, PiLp.add_apply, PiLp.smul_apply,
        PiLp.single_apply,
      smul_eq_mul]
    simp
  have hD0 := ((hA.fun_mul (hP 0)).fun_mul hRinv).fun_sub
      (((hG.fun_mul (hP 1)).fun_mul hRinv).fun_mul hRinv)
  have hD1 := ((hA.fun_mul (hP 1)).fun_mul hRinv).fun_add
      (((hG.fun_mul (hP 0)).fun_mul hRinv).fun_mul hRinv)
  have e0 : pd3 0 (fun y ↦ (liftPol r₀ z₀ v y + liftSwirl r₀ z₀ Γ y) 0) x
      = (fderiv ℝ v (merid r₀ z₀ x) (e 1)) 1 * (x 0 / cylR x) * x 0 / cylR x
        + v (merid r₀ z₀ x) 1 * (1 / cylR x - x 0 * (x 0 / cylR x) / cylR x ^ 2)
        - fderiv ℝ Γ (merid r₀ z₀ x) (e 1) * (x 0 / cylR x) * x 1 / cylR x ^ 2
        + Γ (merid r₀ z₀ x) * x 1 * (2 * (x 0 / cylR x) / cylR x ^ 3) := by
    rw [hu0]
    unfold pd3
    rw [hD0.fderiv]
    simp only [sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, EuclideanSpace.coe_proj, hLr, hLm,
        map_add, map_smul,
      e3, PiLp.single_apply]
    simp
    field_simp
    ring
  have e1 : pd3 1 (fun y ↦ (liftPol r₀ z₀ v y + liftSwirl r₀ z₀ Γ y) 1) x
      = (fderiv ℝ v (merid r₀ z₀ x) (e 1)) 1 * (x 1 / cylR x) * x 1 / cylR x
        + v (merid r₀ z₀ x) 1 * (1 / cylR x - x 1 * (x 1 / cylR x) / cylR x ^ 2)
        + fderiv ℝ Γ (merid r₀ z₀ x) (e 1) * (x 1 / cylR x) * x 0 / cylR x ^ 2
        - Γ (merid r₀ z₀ x) * x 0 * (2 * (x 1 / cylR x) / cylR x ^ 3) := by
    rw [hu1]
    unfold pd3
    rw [hD1.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, EuclideanSpace.coe_proj, hLr, hLm,
        map_add, map_smul,
      e3, PiLp.single_apply]
    simp
    field_simp
    ring
  have e2 : pd3 2 (fun y ↦ (liftPol r₀ z₀ v y + liftSwirl r₀ z₀ Γ y) 2) x
      = (fderiv ℝ v (merid r₀ z₀ x) (e 0)) 0 := by
    rw [hu2]
    unfold pd3
    rw [hB.fderiv]
    simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj, hLm, map_add, map_smul,
      e3, PiLp.single_apply]
    simp
  have hpdv : ∀ j k : Fin 2, pd j (fun z ↦ v z k) (merid r₀ z₀ x) =
      (fderiv ℝ v (merid r₀ z₀ x) (e j)) k := by
    intro j k
    have h : HasFDerivAt (fun z ↦ v z k)
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).comp (fderiv ℝ v (merid r₀ z₀ x)))
          (merid r₀ z₀ x) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).hasFDerivAt.comp (merid r₀ z₀ x) hv.hasFDerivAt
    unfold pd
    rw [h.fderiv]
    simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj]
  have hkey : x 0 * (x 0 / cylR x) + x 1 * (x 1 / cylR x) = cylR x := by grind
  unfold div3 div2
  rw [Fin.sum_univ_three, e0, e1, e2, hpdv, hpdv]
  have hsplit : (fderiv ℝ v (merid r₀ z₀ x) (e 1)) 1 * (x 0 / cylR x) * x 0 / cylR x
        + v (merid r₀ z₀ x) 1 * (1 / cylR x - x 0 * (x 0 / cylR x) / cylR x ^ 2)
        - fderiv ℝ Γ (merid r₀ z₀ x) (e 1) * (x 0 / cylR x) * x 1 / cylR x ^ 2
        + Γ (merid r₀ z₀ x) * x 1 * (2 * (x 0 / cylR x) / cylR x ^ 3)
      + ((fderiv ℝ v (merid r₀ z₀ x) (e 1)) 1 * (x 1 / cylR x) * x 1 / cylR x
        + v (merid r₀ z₀ x) 1 * (1 / cylR x - x 1 * (x 1 / cylR x) / cylR x ^ 2)
        + fderiv ℝ Γ (merid r₀ z₀ x) (e 1) * (x 1 / cylR x) * x 0 / cylR x ^ 2
        - Γ (merid r₀ z₀ x) * x 0 * (2 * (x 1 / cylR x) / cylR x ^ 3))
      = (fderiv ℝ v (merid r₀ z₀ x) (e 1)) 1 *
        ((x 0 * (x 0 / cylR x) + x 1 * (x 1 / cylR x)) / cylR x)
        + v (merid r₀ z₀ x) 1 * (2 / cylR x -
          (x 0 * (x 0 / cylR x) + x 1 * (x 1 / cylR x)) / cylR x ^ 2) := by
    ring
  rw [hsplit, hkey]
  field_simp
  ring

/-- Off the axis, the divergence of `liftPol v + liftSwirl Γ` is `div v + v_r / r` at the meridional
point, and the swirl lift is divergence-free. -/
theorem div3_lift (r₀ z₀ : ℝ) (v : R2 → R2) (Γ : R2 → ℝ) (x : R3) (hx : x ∈ offAxis)
    (hv : DifferentiableAt ℝ v (merid r₀ z₀ x)) (hΓ : DifferentiableAt ℝ Γ (merid r₀ z₀ x)) :
    div3 (fun y ↦ liftPol r₀ z₀ v y + liftSwirl r₀ z₀ Γ y) x
      = div2 v (merid r₀ z₀ x) + v (merid r₀ z₀ x) 1 / cylR x ∧
    div3 (liftSwirl r₀ z₀ Γ) x = 0 := by
  refine ⟨s_cyl_4_aux_dl_div r₀ z₀ v Γ x hx hv hΓ, ?_⟩
  have h0 := s_cyl_4_aux_dl_div r₀ z₀ 0 Γ x hx (differentiableAt_const _) hΓ
  have hz : (fun y ↦ liftPol r₀ z₀ 0 y + liftSwirl r₀ z₀ Γ y) = liftSwirl r₀ z₀ Γ := by
    funext y; simp [liftPol]
  have hd : div2 (0 : R2 → R2) (merid r₀ z₀ x) = 0 := by
    simp [div2, pd]
  rw [hz, hd] at h0
  simpa using h0

/-- The derivatives of `cylR` and `merid` off the axis, packaged together. -/
private theorem s_for_4_aux_c2 (r₀ z₀ : ℝ) (x : R3) (hx : x ∈ offAxis) :
    ∃ Lr : R3 →L[ℝ] ℝ, ∃ L : R3 →L[ℝ] R2, HasFDerivAt cylR Lr x ∧ HasFDerivAt (merid r₀ z₀) L x ∧
      (∀ v : R3, Lr v = (x 0 * v 0 + x 1 * v 1) / cylR x) ∧
      ∀ v : R3, L v = (v 2) • e 0 + ((x 0 * v 0 + x 1 * v 1) / cylR x) • e 1 := by
  obtain ⟨Lr, hLr, hLrv⟩ := s_cyl_4_aux_dl_r x hx
  have h2 : HasFDerivAt (fun y : R3 ↦ y 2) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt
  have hm := ((h2.sub_const z₀).smul_const (e 0)).add ((hLr.sub_const r₀).smul_const (e 1))
  refine ⟨Lr, _, hLr, hm, hLrv, fun v ↦ ?_⟩
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.coe_proj, hLrv]

/-- The curl of a lifted pair off the axis is `-(∂_z Γ / r) e_r + ω e_φ + (∂_r Γ / r) e_z`, with
`ω = curl2 v` and all derivatives taken at the meridional point. -/
theorem curl3_lift (r₀ z₀ : ℝ) (v : R2 → R2) (Γ : R2 → ℝ) (x : R3) (hx : x ∈ offAxis)
    (hv : DifferentiableAt ℝ v (merid r₀ z₀ x)) (hΓ : DifferentiableAt ℝ Γ (merid r₀ z₀ x)) :
    curl3 (fun y ↦ liftPol r₀ z₀ v y + liftSwirl r₀ z₀ Γ y) x
      = (-(pd 0 Γ (merid r₀ z₀ x) / cylR x)) • eR x + (curl2 v (merid r₀ z₀ x)) • ePhi x
        + (pd 1 Γ (merid r₀ z₀ x) / cylR x) • eZ := by
  obtain ⟨Lr, L, hLr, hL, hLrv, hLv⟩ := s_for_4_aux_c2 r₀ z₀ x hx
  have hr : 0 < cylR x := hx
  have hrne : cylR x ≠ 0 := ne_of_gt hr
  have hr2 : cylR x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    unfold cylR; exact Real.sq_sqrt (by positivity)
  obtain ⟨D0, hD0⟩ : ∃ D : R2 →L[ℝ] ℝ, HasFDerivAt (fun z ↦ v z 0) D (merid r₀ z₀ x) :=
    ⟨_, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.comp _ hv.hasFDerivAt⟩
  obtain ⟨D1, hD1⟩ : ∃ D : R2 →L[ℝ] ℝ, HasFDerivAt (fun z ↦ v z 1) D (merid r₀ z₀ x) :=
    ⟨_, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.comp _ hv.hasFDerivAt⟩
  obtain ⟨DG, hDG⟩ : ∃ D : R2 →L[ℝ] ℝ, HasFDerivAt Γ D (merid r₀ z₀ x) := ⟨_, hΓ.hasFDerivAt⟩
  have hy0 : HasFDerivAt (fun y : R3 ↦ y 0) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt
  have hy1 : HasFDerivAt (fun y : R3 ↦ y 1) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt
  have hinv : HasFDerivAt (fun y : R3 ↦ (cylR y)⁻¹) ((-(cylR x ^ 2)⁻¹) • Lr) x :=
    (hasDerivAt_inv hrne).comp_hasFDerivAt x hLr
  have hA : HasFDerivAt (fun y ↦ v (merid r₀ z₀ y) 1) (D1.comp L) x := hD1.comp x hL
  have hC : HasFDerivAt (fun y ↦ v (merid r₀ z₀ y) 0) (D0.comp L) x := hD0.comp x hL
  have hG : HasFDerivAt (fun y ↦ Γ (merid r₀ z₀ y)) (DG.comp L) x := hDG.comp x hL
  have hU0 : ∀ y, (liftPol r₀ z₀ v y + liftSwirl r₀ z₀ Γ y) 0 =
      v (merid r₀ z₀ y) 1 * (y 0 * (cylR y)⁻¹) +
        -(Γ (merid r₀ z₀ y) * (cylR y)⁻¹ * (y 1 * (cylR y)⁻¹)) := by
    intro y
    simp [liftPol, liftSwirl, eR, ePhi, eZ, e3, div_eq_mul_inv]
  have hU1 : ∀ y, (liftPol r₀ z₀ v y + liftSwirl r₀ z₀ Γ y) 1 =
      v (merid r₀ z₀ y) 1 * (y 1 * (cylR y)⁻¹) + Γ (merid r₀ z₀ y) * (cylR y)⁻¹ *
        (y 0 * (cylR y)⁻¹) := by
    intro y
    simp [liftPol, liftSwirl, eR, ePhi, eZ, e3, div_eq_mul_inv]
  have hU2 : ∀ y, (liftPol r₀ z₀ v y + liftSwirl r₀ z₀ Γ y) 2 = v (merid r₀ z₀ y) 0 := by
    intro y
    simp [liftPol, liftSwirl, eR, ePhi, eZ, e3]
  have hF0 := (hA.fun_mul (hy0.fun_mul hinv)).fun_add
      (((hG.fun_mul hinv).fun_mul (hy1.fun_mul hinv)).fun_neg)
  have hF1 := (hA.fun_mul (hy1.fun_mul hinv)).fun_add ((hG.fun_mul hinv).fun_mul (hy0.fun_mul hinv))
  simp only [curl3, hU0, hU1, hU2]
  unfold pd3
  rw [hF0.fderiv, hF1.fderiv, hC.fderiv]
  unfold curl2 pd
  rw [hD1.fderiv, hD0.fderiv, hDG.fderiv]
  ext k
  fin_cases k
  · simp [eR, ePhi, eZ, e3, e, hLv, hLrv]
    field_simp
    ring
  · simp [eR, ePhi, eZ, e3, e, hLv, hLrv]
    field_simp
    ring
  · simp [eR, ePhi, eZ, e3, hLv, hLrv]
    field_simp
    linear_combination (2 * Γ (merid r₀ z₀ x) - cylR x * DG (e 1)) * hr2

/-- The derivative of a coordinate function of `R^3`. -/
private lemma s_cyl_5_aux_proj (i : Fin 3) (x : R3) :
    HasFDerivAt (fun y : R3 ↦ y i) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt

/-- Off the axis `r ≠ 0` and `r² = x 0² + x 1²`. -/
private lemma s_cyl_5_aux_sq (x : R3) (hx : x ∈ offAxis) :
    cylR x ≠ 0 ∧ cylR x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  refine ⟨ne_of_gt hx, ?_⟩
  unfold cylR
  exact Real.sq_sqrt (by positivity)

/-- The derivative of `cylR` off the axis as a linear combination of coordinate projections. -/
private lemma s_cyl_5_aux_cylR (x : R3) (hx : x ∈ offAxis) :
    HasFDerivAt cylR ((cylR x)⁻¹ • ((x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
      + (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1)) x := by
  have hne : cylR x ≠ 0 := ne_of_gt hx
  have h0 := s_cyl_5_aux_proj 0 x
  have h1 := s_cyl_5_aux_proj 1 x
  have hq : HasFDerivAt (fun y : R3 ↦ y 0 ^ 2 + y 1 ^ 2) _ x := (h0.pow 2).add (h1.pow 2)
  have hqne : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
    intro h
    apply hne
    unfold cylR
    rw [h]
    exact Real.sqrt_zero
  have hs : HasFDerivAt cylR _ x := hq.sqrt hqne
  refine hs.congr_fderiv ?_
  have hr : √(x 0 ^ 2 + x 1 ^ 2) = cylR x := rfl
  rw [hr]
  ext w
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  ring

/-- The derivative of `merid` off the axis in terms of coordinate projections. -/
private lemma s_cyl_5_aux_merid (r₀ z₀ : ℝ) (x : R3) (hx : x ∈ offAxis) :
    HasFDerivAt (merid r₀ z₀)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).smulRight (e 0)
        + ((cylR x)⁻¹ • ((x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
            + (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1)).smulRight (e 1)) x :=
  (((s_cyl_5_aux_proj 2 x).sub_const z₀).smul_const (e 0)).add
    (((s_cyl_5_aux_cylR x hx).sub_const r₀).smul_const (e 1))

/-- The derivative of `eR` off the axis. -/
private lemma s_cyl_5_aux_eR (x : R3) (hx : x ∈ offAxis) :
    HasFDerivAt eR ((cylR x)⁻¹ •
      (((cylR x)⁻¹ • (-(x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
      + (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1)).smulRight (ePhi x))) x := by
  obtain ⟨hne, hsq⟩ := s_cyl_5_aux_sq x hx
  have h0 := s_cyl_5_aux_proj 0 x
  have h1 := s_cyl_5_aux_proj 1 x
  have hR := s_cyl_5_aux_cylR x hx
  have hinv : HasFDerivAt (fun y ↦ (cylR y)⁻¹) _ x := (hasDerivAt_inv hne).comp_hasFDerivAt x hR
  have h : HasFDerivAt (fun y : R3 ↦ (y 0 * (cylR y)⁻¹) • e3 0 + (y 1 * (cylR y)⁻¹) • e3 1) _ x :=
    ((h0.mul hinv).smul_const (e3 0)).add ((h1.mul hinv).smul_const (e3 1))
  have hfun : eR = fun y : R3 ↦ (y 0 * (cylR y)⁻¹) • e3 0 + (y 1 * (cylR y)⁻¹) • e3 1 := by rfl
  rw [hfun]
  refine h.congr_fderiv ?_
  ext w k
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, ContinuousLinearMap.smulRight_apply,
    PiLp.add_apply, PiLp.smul_apply, ePhi, e3, PiLp.single_apply]
  fin_cases k <;> simp <;> field_simp <;> (rw [hsq]; ring)

/-- The derivative of `ePhi` off the axis. -/
private lemma s_cyl_5_aux_ePhi (x : R3) (hx : x ∈ offAxis) :
    HasFDerivAt ePhi (-(cylR x)⁻¹ •
      (((cylR x)⁻¹ • (-(x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
      + (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1)).smulRight (eR x))) x := by
  obtain ⟨hne, hsq⟩ := s_cyl_5_aux_sq x hx
  have h0 := s_cyl_5_aux_proj 0 x
  have h1 := s_cyl_5_aux_proj 1 x
  have hR := s_cyl_5_aux_cylR x hx
  have hinv : HasFDerivAt (fun y ↦ (cylR y)⁻¹) _ x := (hasDerivAt_inv hne).comp_hasFDerivAt x hR
  have h : HasFDerivAt (fun y : R3 ↦
      -((y 1 * (cylR y)⁻¹) • e3 0) + (y 0 * (cylR y)⁻¹) • e3 1) _ x :=
    ((h1.mul hinv).smul_const (e3 0)).neg.add ((h0.mul hinv).smul_const (e3 1))
  have hfun : ePhi = fun y : R3 ↦ -((y 1 * (cylR y)⁻¹) • e3 0) + (y 0 * (cylR y)⁻¹) • e3 1 := by
    funext y; simp only [ePhi, div_eq_mul_inv, neg_smul]
  rw [hfun]
  refine h.congr_fderiv ?_
  ext w k
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, ContinuousLinearMap.smulRight_apply, FunLike.coe_neg, Pi.neg_apply,
    PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, eR, e3, PiLp.single_apply]
  fin_cases k <;> simp <;> field_simp <;> (rw [hsq]; ring)

/-- The advection term `u · ∇g` is the derivative of `g` in the direction `u`. -/
private lemma s_cyl_5_aux_adv (u : R3 → R3) (g : R3 → ℝ) (x : R3) :
    advect3 u g x = fderiv ℝ g x (u x) := by
  have hx : u x = (u x 0) • e3 0 + (u x 1) • e3 1 + (u x 2) • e3 2 := by
    ext k
    fin_cases k <;> simp [e3]
  conv_rhs => rw [hx]
  simp only [map_add, map_smul, smul_eq_mul, advect3, pd3, Fin.sum_univ_three]

/-- The derivative of a component is the component of the derivative. -/
private lemma s_cyl_5_aux_comp (U : R3 → R3) (x w : R3) (hU : DifferentiableAt ℝ U x) (j : Fin 3) :
    fderiv ℝ (fun y ↦ U y j) x w = (fderiv ℝ U x w) j := by
  have h1 : HasFDerivAt (⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) ∘ U)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).comp (fderiv ℝ U x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).hasFDerivAt.comp x hU.hasFDerivAt
  have h2 : (fun y ↦ U y j) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) ∘ U := rfl
  rw [h2, h1.fderiv]; rfl

/-- The derivative of `cylR` evaluated on a combination of frame vectors. -/
private lemma s_cyl_5_aux_pair (x : R3) (hx : x ∈ offAxis) (a b c : ℝ) :
    ((cylR x)⁻¹ • ((x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
        + (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1)) (a • eR x + c • eZ +
          b • ePhi x) = a ∧
    ((cylR x)⁻¹ • (-(x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
        + (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1)) (a • eR x + c • eZ +
          b • ePhi x) = b ∧
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) (a • eR x + c • eZ + b • ePhi x) = c := by
  obtain ⟨hne, hsq⟩ := s_cyl_5_aux_sq x hx
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, eR, ePhi, eZ, e3, PiLp.single_apply,
    EuclideanSpace.coe_proj]
  refine ⟨?_, ?_, ?_⟩
  · simp; field_simp; rw [hsq]; ring
  · simp; field_simp; rw [hsq]; ring
  · simp

/-- The acceleration term of a lifted pair off the axis in the frame: radial part
`v · ∇v_r - Γ² / r³`, azimuthal part `(v · ∇Γ) / r`, axial part `v · ∇v_z`. -/
theorem advect3_lift (r₀ z₀ : ℝ) (v : R2 → R2) (Γ : R2 → ℝ) (x : R3) (hx : x ∈ offAxis)
    (hv : DifferentiableAt ℝ v (merid r₀ z₀ x))
    (hΓ : DifferentiableAt ℝ Γ (merid r₀ z₀ x)) (j : Fin 3) :
    let u : R3 → R3 := fun y ↦ liftPol r₀ z₀ v y + liftSwirl r₀ z₀ Γ y
    let m : R2 := merid r₀ z₀ x
    advect3 u (fun y ↦ u y j) x
      = ((advect v (fun y ↦ v y 1) m - (Γ m) ^ 2 / (cylR x) ^ 3) • eR x
          + (advect v Γ m / cylR x) • ePhi x + (advect v (fun y ↦ v y 0) m) • eZ) j := by
  dsimp only
  obtain ⟨hne, _⟩ := s_cyl_5_aux_sq x hx
  have hR := s_cyl_5_aux_cylR x hx
  have hM := s_cyl_5_aux_merid r₀ z₀ x hx
  have hER := s_cyl_5_aux_eR x hx
  have hEP := s_cyl_5_aux_ePhi x hx
  have hpair := s_cyl_5_aux_pair x hx
  set Dr : R3 →L[ℝ] ℝ := (cylR x)⁻¹ • ((x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
      + (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1)
  set Dφ : R3 →L[ℝ] ℝ := (cylR x)⁻¹ • (-(x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
      + (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1)
  set P2 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
  set m : R2 := merid r₀ z₀ x with hm
  have hv1 : DifferentiableAt ℝ (fun p ↦ v p 1) m :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).differentiableAt.comp m hv
  have hv0 : DifferentiableAt ℝ (fun p ↦ v p 0) m :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).differentiableAt.comp m hv
  have hA : HasFDerivAt ((fun p ↦ v p 1) ∘ merid r₀ z₀)
      ((fderiv ℝ (fun p ↦ v p 1) m).comp (P2.smulRight (e 0) + Dr.smulRight (e 1))) x :=
    hv1.hasFDerivAt.comp x hM
  have hC : HasFDerivAt ((fun p ↦ v p 0) ∘ merid r₀ z₀)
      ((fderiv ℝ (fun p ↦ v p 0) m).comp (P2.smulRight (e 0) + Dr.smulRight (e 1))) x :=
    hv0.hasFDerivAt.comp x hM
  have hG : HasFDerivAt (Γ ∘ merid r₀ z₀)
      ((fderiv ℝ Γ m).comp (P2.smulRight (e 0) + Dr.smulRight (e 1))) x :=
    hΓ.hasFDerivAt.comp x hM
  have hinv : HasFDerivAt (fun y ↦ (cylR y)⁻¹) _ x := (hasDerivAt_inv hne).comp_hasFDerivAt x hR
  have hB : HasFDerivAt (fun y ↦ Γ (merid r₀ z₀ y) / cylR y) _ x :=
    (hG.mul hinv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by rfl)
  have hU : HasFDerivAt (fun y ↦ liftPol r₀ z₀ v y + liftSwirl r₀ z₀ Γ y) _ x :=
    ((hA.smul hER).add (hC.smul_const eZ)).add (hB.smul hEP)
  rw [s_cyl_5_aux_adv, s_cyl_5_aux_comp _ x _ hU.differentiableAt j, hU.fderiv]
  set w : R3 := liftPol r₀ z₀ v x + liftSwirl r₀ z₀ Γ x
  have h1 : Dr w = v m 1 := (hpair (v m 1) (Γ m / cylR x) (v m 0)).1
  have h2 : Dφ w = Γ m / cylR x := (hpair (v m 1) (Γ m / cylR x) (v m 0)).2.1
  have h3 : P2 w = v m 0 := (hpair (v m 1) (Γ m / cylR x) (v m 0)).2.2
  simp only [add_apply, smul_apply, FunLike.coe_add,
    Pi.add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp,
      Function.comp_apply, h1, h2, h3]
  rw [← hm]
  simp only [map_add, map_smul, smul_eq_mul, advect, pd, PiLp.add_apply, PiLp.smul_apply]
  field_simp
  ring

/-- `|a e₀ + b e₁|² = a² + b²` in the plane. -/
private theorem s_cyl_6_aux_gn3 (a b : ℝ) : ‖a • e 0 + b • e 1‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [e]

/-- `|a e3 0 + b e3 1 + c e3 2|² = a² + b² + c²`. -/
private theorem s_cyl_6_aux_gn4 (a b c : ℝ) : ‖a • e3 0 + b • e3 1 + c • e3 2‖ ^ 2 =
    a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [e3]

/-- Off the axis, the gradient of a lifted scalar has the length of the gradient on the
half-plane. -/
theorem gradNorm_lift (r₀ z₀ : ℝ) (Γ : R2 → ℝ) (x : R3) (hx : x ∈ offAxis)
    (hΓ : DifferentiableAt ℝ Γ (merid r₀ z₀ x)) :
    ‖fderiv ℝ (liftFun r₀ z₀ Γ) x‖ = ‖fderiv ℝ Γ (merid r₀ z₀ x)‖ := by
  obtain ⟨L, hL, hLv⟩ := s_cyl_4_aux_dl_m r₀ z₀ x hx
  have hr : 0 < cylR x := hx
  have hr2 : cylR x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    unfold cylR; exact Real.sq_sqrt (by positivity)
  have hcomp : HasFDerivAt (liftFun r₀ z₀ Γ) ((fderiv ℝ Γ (merid r₀ z₀ x)).comp L) x :=
    hΓ.hasFDerivAt.comp x hL
  rw [hcomp.fderiv]
  set A := fderiv ℝ Γ (merid r₀ z₀ x)
  have hLle : ∀ v : R3, ‖L v‖ ≤ ‖v‖ := by
    intro v
    have h1 : ‖L v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [hLv, s_cyl_6_aux_gn3, s_cyl_1_aux_fo_normsq, div_pow, hr2]
      have hcs : (x 0 * v 0 + x 1 * v 1) ^ 2 ≤ (x 0 ^ 2 + x 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
        nlinarith [sq_nonneg (x 0 * v 1 - x 1 * v 0)]
      have hq : 0 < x 0 ^ 2 + x 1 ^ 2 := by rw [← hr2]; positivity
      have :=
        (div_le_iff₀ hq).mpr
            (by linarith [hcs] : (x 0 * v 0 + x 1 * v 1) ^ 2 ≤
                 (v 0 ^ 2 + v 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2))
      nlinarith [this, sq_nonneg (v 2)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num : (2 : ℕ) ≠ 0)).mp h1
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply]
    exact (A.le_opNorm (L v)).trans (mul_le_mul_of_nonneg_left (hLle v) (norm_nonneg A))
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    set v : R3 := (w 1 * x 0 / cylR x) • e3 0 + (w 1 * x 1 / cylR x) • e3 1 + (w 0) • e3 2 with hv
    have hv0 : v 0 = w 1 * x 0 / cylR x := by simp [hv, e3]
    have hv1 : v 1 = w 1 * x 1 / cylR x := by simp [hv, e3]
    have hv2 : v 2 = w 0 := by simp [hv, e3]
    have hLvw : L v = w := by
      rw [hLv, hv0, hv1, hv2]
      have : (x 0 * (w 1 * x 0 / cylR x) + x 1 * (w 1 * x 1 / cylR x)) / cylR x = w 1 := by grind
      rw [this]
      exact (eq_smul_e_add_smul_e w).symm
    have hnv : ‖v‖ = ‖w‖ := by
      have h1 : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [hv, s_cyl_6_aux_gn4, eq_smul_e_add_smul_e w, s_cyl_6_aux_gn3]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e]
        simp
        field_simp
        rw [hr2]; ring
      exact (pow_left_inj₀ (norm_nonneg v) (norm_nonneg w) (by norm_num : (2 : ℕ) ≠ 0)).mp h1
    calc ‖A w‖ = ‖(A.comp L) v‖ := by rw [ContinuousLinearMap.comp_apply, hLvw]
      _ ≤ ‖A.comp L‖ * ‖v‖ := (A.comp L).le_opNorm v
      _ = ‖A.comp L‖ * ‖w‖ := by rw [hnv]

/-- Time derivatives of lifts are the lifts of time derivatives, for the scalar, swirl and poloidal
lifts. -/
theorem pdt3_lift (r₀ z₀ : ℝ) (G : ℝ → R2 → ℝ) (v : ℝ → R2 → R2) (t : ℝ) (x : R3) :
    pdt3 (fun τ y ↦ liftFun r₀ z₀ (G τ) y) t x = pdt G t (merid r₀ z₀ x) ∧
    (∀ j : Fin 3, pdt3 (fun τ y ↦ liftSwirl r₀ z₀ (G τ) y j) t x
        = pdt G t (merid r₀ z₀ x) / cylR x * ePhi x j) ∧
    (∀ j : Fin 3, pdt3 (fun τ y ↦ liftPol r₀ z₀ (v τ) y j) t x
        = pdt (fun τ m ↦ v τ m 1) t (merid r₀ z₀ x) * eR x j
          + pdt (fun τ m ↦ v τ m 0) t (merid r₀ z₀ x) * eZ j) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [pdt3, pdt, liftFun]
  · intro j
    simp only [pdt3, pdt, liftSwirl, PiLp.smul_apply, smul_eq_mul]
    rw [derivWithin_mul_const_field, derivWithin_div_const]
  · intro j
    have hZ : ∀ i : Fin 3, eZ i = if i = 2 then 1 else 0 := by
      intro i; simp [eZ, e3]
    have hR2 : eR x 2 = 0 := by simp [eR, e3]
    fin_cases j
    · simp only [pdt3, pdt, liftPol, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hZ]
      simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ite_false, mul_zero, add_zero]
      rw [derivWithin_mul_const_field]
    · simp only [pdt3, pdt, liftPol, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hZ]
      simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ite_false, mul_zero, add_zero]
      rw [derivWithin_mul_const_field]
    · simp only [pdt3, pdt, liftPol, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hZ]
      simp only [Fin.reduceFinMk, Fin.isValue, ite_true, mul_one, hR2, mul_zero, zero_add]

end Ring3D
end EulerBlowup
