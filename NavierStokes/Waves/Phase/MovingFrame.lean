/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

public import NavierStokes.Profiles.Axis.Natural.GrowingMode
import NavierStokes.Profiles.Heat.ViscousPropagator
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import CAS.ExactTactic
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The moving tangent frame

Lemma 7.1 builds a frame orthogonal to the phase gradient, and Proposition 7.2 solves the amplitude
equation (7.5) in it. The ambient coordinates are radial, angular and axial. A normal is written
`n = β (ρ e_r + K)` with `K, N` an orthonormal frame of the angular-axial plane, and tangent vectors
are `x (e_r - ρ K) + y N`. `projectedRhs_radial` and `projectedRhs_N` write the projected equation
with the operator `A_Φ` of (7.6) in the coordinates `x, y`, keeping normal motion, frame rotation,
viscosity and the projected forcing. `normalFrame` recovers `β, ρ, K` from a smooth normal, and the
perturbation lemmas compare the coefficients with their reference values up to `O(1/S)`. The last
section passes to the moving eigenbasis `x = p + q`, `y = h (p - q)` of Lemma 7.4 and bounds the
four modal errors.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 7.1: the frame (7.8) for the operator (7.6) and the modal error `E` of (7.10), with the
  eigenbasis coordinates of the proof of Lemma 7.4.
-/

public section

namespace NavierStokes.MovingFrameODE

open scoped InnerProductSpace ContDiff

/-- An orthonormal frame `K, N` of the angular-axial plane. -/
abbrev Frame := OrthonormalBasis (Fin 2) ℝ ℝ^2

/-- The ambient vector with radial part `r` and angular-axial part `w`. -/
@[expose] noncomputable def pack (r : ℝ) (w : ℝ^2) : ℝ^3 := !₂[r, w 0, w 1]
/-- The angular-axial part of an ambient vector. -/
@[expose] noncomputable def tail (w : ℝ^3) : ℝ^2 := !₂[w 1, w 2]
/-- The angular unit vector in the angular-axial plane. -/
@[expose] noncomputable def unitTheta : ℝ^2 := !₂[1, 0]

/-- The radial coordinate of `pack r w`. -/
@[simp] theorem pack_zero (r : ℝ) (w : ℝ^2) : pack r w 0 = r := by rfl
/-- The angular coordinate of `pack r w`. -/
@[simp] theorem pack_one (r : ℝ) (w : ℝ^2) : pack r w 1 = w 0 := by rfl
/-- The axial coordinate of `pack r w`. -/
@[simp] theorem pack_two (r : ℝ) (w : ℝ^2) : pack r w 2 = w 1 := by rfl
/-- Taking the angular-axial part recovers the packed plane vector. -/
@[simp] theorem tail_pack (r : ℝ) (w : ℝ^2) : tail (pack r w) = w := by
  ext i
  fin_cases i <;> rfl
/-- `tail` is additive. -/
@[simp] theorem tail_add (u v : ℝ^3) : tail (u + v) = tail u + tail v := by
  ext i
  fin_cases i <;> rfl
/-- `tail` commutes with subtraction. -/
@[simp] theorem tail_sub (u v : ℝ^3) : tail (u - v) = tail u - tail v := by
  ext i
  fin_cases i <;> rfl
/-- `tail` commutes with negation. -/
@[simp] private theorem tail_neg (u : ℝ^3) : tail (-u) = -tail u := by
  ext i
  fin_cases i <;> rfl
/-- `tail` commutes with scalar multiplication. -/
@[simp] theorem tail_smul (c : ℝ) (u : ℝ^3) : tail (c • u) = c • tail u := by
  ext i
  fin_cases i <;> rfl

/-- Inner product of two packed vectors. -/
private theorem inner_pack (a b : ℝ) (u v : ℝ^2) :
    ⟪pack a u, pack b v⟫_ℝ = a * b + ⟪u, v⟫_ℝ := by
  simp [pack, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

/-- Pairing with `e_θ` reads the angular coordinate. -/
@[simp] private theorem inner_unitTheta (w : ℝ^2) : ⟪w, unitTheta⟫_ℝ = w 0 := by
  simp [unitTheta, PiLp.inner_apply, Fin.sum_univ_two]

/-- Orthonormality of a frame. -/
@[simp] private theorem frame_inner (B : Frame) (i j : Fin 2) :
    ⟪B i, B j⟫_ℝ = if i = j then 1 else 0 := (orthonormal_iff_ite.mp B.orthonormal) i j

/-- `K · K = 1`. -/
private theorem inner_frame_zero_zero (B : Frame) : ⟪B 0, B 0⟫_ℝ = 1 := by norm_num
/-- `N · N = 1`. -/
private theorem inner_frame_one_one (B : Frame) : ⟪B 1, B 1⟫_ℝ = 1 := by norm_num
/-- `K · N = 0`. -/
private theorem inner_frame_zero_one (B : Frame) : ⟪B 0, B 1⟫_ℝ = 0 :=
  B.inner_eq_zero (by decide)
/-- `N · K = 0`. -/
private theorem inner_frame_one_zero (B : Frame) : ⟪B 1, B 0⟫_ℝ = 0 :=
  B.inner_eq_zero (by decide)

/-- A plane vector is the sum of its frame components. -/
private theorem frame_expand (B : Frame) (w : ℝ^2) :
    ⟪B 0, w⟫_ℝ • B 0 + ⟪B 1, w⟫_ℝ • B 1 = w := by
  simpa only [Fin.sum_univ_two] using B.sum_repr' w

/-- The normal `β (ρ e_r + K)` built from a scale `β`, a slope `ρ` and a frame. -/
@[expose] noncomputable def normal (β ρ : ℝ) (B : Frame) : ℝ^3 :=
  pack (β * ρ) (β • B 0)

/-- The tangent vector `x (e_r - ρ K) + y N` with frame coordinates `x, y`. -/
@[expose] noncomputable def tangent (ρ : ℝ) (B : Frame) (x y : ℝ) : ℝ^3 :=
  pack x ((-ρ * x) • B 0 + y • B 1)

/-- The time derivative of `normal` when `β, ρ` move and the frame rotates at rate `rot`. -/
@[expose] noncomputable def normalMotion (β β' ρ ρ' rot : ℝ) (B : Frame) : ℝ^3 :=
  pack (β' * ρ + β * ρ') (β' • B 0 + (β * rot) • B 1)

/-- The time derivative of `tangent` when `ρ`, the coordinates and the frame move. -/
noncomputable def tangentMotion (ρ ρ' rot : ℝ) (B : Frame)
    (x y x' y' : ℝ) : ℝ^3 :=
  pack x' (-(ρ' * x + ρ * x' + rot * y) • B 0 +
    (y' - ρ * rot * x) • B 1)

/-- The exact zeroth-order ambient matrix from the pulse equation. -/
@[expose] noncomputable def baseAction (F : ℝ) (g : ℝ^2) (t : ℝ^3) : ℝ^3 :=
  pack (-2 * F * (tail t) 0) ((t 0) • ((2 * F) • unitTheta + g))

/-- The normal is nonzero when `β ≠ 0`. -/
theorem normal_ne_zero {β ρ : ℝ} (B : Frame) (hβ : β ≠ 0) : normal β ρ B ≠ 0 := by
  intro hz
  have ht := congrArg tail hz
  have hi := congrArg (fun w : ℝ^2 ↦ ⟪B 0, w⟫_ℝ) ht
  simp only [normal, tail_pack, show tail (0 : ℝ^3) = 0 by ext i; fin_cases i <;> rfl,
    inner_smul_right, frame_inner, ite_true, mul_one, inner_zero_right] at hi
  exact hβ hi

/-- The normal is orthogonal to every tangent vector. -/
@[simp] theorem normal_tangent (β ρ : ℝ) (B : Frame) (x y : ℝ) :
    ⟪normal β ρ B, tangent ρ B x y⟫_ℝ = 0 := by
  simp only [normal, tangent, inner_pack, real_inner_smul_left, inner_smul_right, inner_add_right,
    inner_frame_zero_zero, inner_frame_zero_one, mul_one, mul_zero, add_zero]
  ring

/-- The pairing `n' · t` in frame coordinates. -/
private theorem normalMotion_tangent (β β' ρ ρ' rot : ℝ) (B : Frame) (x y : ℝ) :
    ⟪normalMotion β β' ρ ρ' rot B, tangent ρ B x y⟫_ℝ =
      β * (ρ' * x + rot * y) := by
  simp only [normalMotion, tangent, inner_pack, inner_add_left, inner_add_right,
    real_inner_smul_left, inner_smul_right, inner_frame_zero_zero, inner_frame_zero_one,
    inner_frame_one_zero, inner_frame_one_one, mul_one, mul_zero, add_zero, zero_add]
  ring

/-- The pairing of the normal with an ambient vector. -/
private theorem normal_inner (β ρ : ℝ) (B : Frame) (v : ℝ^3) :
    ⟪normal β ρ B, v⟫_ℝ = β * ρ * v 0 + β * ⟪B 0, tail v⟫_ℝ := by
  have inner_pack_left (a : ℝ) (u : ℝ^2) (v : ℝ^3) :
      ⟪pack a u, v⟫_ℝ = a * v 0 + ⟪u, tail v⟫_ℝ := by
    simp [pack, tail, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    ring
  rw [normal, inner_pack_left, real_inner_smul_left]

/-- Coefficients before subtracting the scalar viscous damping. -/
@[expose] noncomputable def coeff11 (ρ ρ' gK : ℝ) : ℝ := ρ * (gK - ρ') / (1 + ρ ^ 2)
/-- The `(x, y)` coefficient of the projected equation before damping. -/
@[expose] noncomputable def coeff12 (F Nθ ρ rot : ℝ) : ℝ := (2 * F * Nθ - ρ * rot) / (1 + ρ ^ 2)
/-- The `(y, x)` coefficient of the projected equation before damping. -/
@[expose] noncomputable def coeff21 (F Nθ gN ρ rot : ℝ) : ℝ := -(2 * F * Nθ + gN) + ρ * rot

/-- The `x` component of the projected right side in frame coordinates. -/
@[expose] noncomputable def rhsX (F d ρ ρ' rot : ℝ) (B : Frame) (g : ℝ^2)
    (f : ℝ^3) (x y : ℝ) : ℝ :=
  (coeff11 ρ ρ' ⟪B 0, g⟫_ℝ - d) * x + coeff12 F ((B 1) 0) ρ rot * y -
    (f 0 - ρ * ⟪B 0, tail f⟫_ℝ) / (1 + ρ ^ 2)

/-- The `y` component of the projected right side in frame coordinates. -/
@[expose] noncomputable def rhsY (F d ρ rot : ℝ) (B : Frame) (g : ℝ^2)
    (f : ℝ^3) (x y : ℝ) : ℝ :=
  coeff21 F ((B 1) 0) ⟪B 1, g⟫_ℝ ρ rot * x - d * y - ⟪B 1, tail f⟫_ℝ

/-- The radial component of the projected right side is `rhsX`. -/
private theorem projectedRhs_radial {β : ℝ} (hβ : β ≠ 0)
    (β' ρ ρ' rot F d : ℝ) (B : Frame) (g : ℝ^2) (f : ℝ^3) (x y : ℝ) :
    TangentProjection.projectedRhs (normal β ρ B) (normalMotion β β' ρ ρ' rot B)
      (tangent ρ B x y) (baseAction F g (tangent ρ B x y)) f d 0 =
        rhsX F d ρ ρ' rot B g f x y := by
  have normal_baseAction (β ρ F : ℝ) (B : Frame) (g : ℝ^2) (x y : ℝ) :
      ⟪normal β ρ B, baseAction F g (tangent ρ B x y)⟫_ℝ =
        β * ((2 * F * (1 + ρ ^ 2) * (B 0) 0 + ⟪B 0, g⟫_ℝ) * x -
          2 * F * ρ * (B 1) 0 * y) := by
    simp only [normal, baseAction, tangent, inner_pack, inner_add_right,
      real_inner_smul_left, inner_smul_right, inner_unitTheta, tail_pack, pack_zero, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have normal_self (β ρ : ℝ) (B : Frame) :
      ⟪normal β ρ B, normal β ρ B⟫_ℝ = β ^ 2 * (1 + ρ ^ 2) := by
    simp only [normal, inner_pack, real_inner_smul_left, inner_smul_right,
      inner_frame_zero_zero, mul_one]
    ring
  rw [TangentProjection.projectedRhs, TangentProjection.tangentProj,
    normal_self, normalMotion_tangent, normal_baseAction, normal_inner]
  simp only [normal, tangent, baseAction, rhsX, coeff11, coeff12, pack_zero, tail_pack,
    PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  cas

/-- The `N` component of the projected right side is `rhsY - ρ rot x`. -/
private theorem projectedRhs_N (β β' ρ ρ' rot F d : ℝ) (B : Frame) (g : ℝ^2)
    (f : ℝ^3) (x y : ℝ) :
    ⟪B 1, tail (TangentProjection.projectedRhs (normal β ρ B)
      (normalMotion β β' ρ ρ' rot B) (tangent ρ B x y)
      (baseAction F g (tangent ρ B x y)) f d)⟫_ℝ =
        rhsY F d ρ rot B g f x y - ρ * rot * x := by
  simp only [TangentProjection.projectedRhs, TangentProjection.tangentProj,
    tail_sub, tail_add, tail_neg, tail_smul, normal, tangent, baseAction, tail_pack,
    pack_zero, rhsY, coeff21, inner_sub_right, inner_add_right, inner_neg_right,
    inner_smul_right, inner_unitTheta, inner_frame_one_zero,
    inner_frame_one_one, mul_one, mul_zero, add_zero, zero_add, sub_zero]
  ring

/-- Exact moving-frame reduction of the ambient projected equation. -/
private theorem projectedRhs_eq_tangentMotion {β : ℝ} (hβ : β ≠ 0)
    (β' ρ ρ' rot F d : ℝ) (B : Frame) (g : ℝ^2) (f : ℝ^3) (x y : ℝ) :
    TangentProjection.projectedRhs (normal β ρ B) (normalMotion β β' ρ ρ' rot B)
      (tangent ρ B x y) (baseAction F g (tangent ρ B x y)) f d =
    tangentMotion ρ ρ' rot B x y
      (rhsX F d ρ ρ' rot B g f x y) (rhsY F d ρ rot B g f x y) := by
  have normal_tangentMotion (β ρ ρ' rot : ℝ) (B : Frame) (x y x' y' : ℝ) :
      ⟪normal β ρ B, tangentMotion ρ ρ' rot B x y x' y'⟫_ℝ =
        -β * (ρ' * x + rot * y) := by
    simp only [normal, tangentMotion, inner_pack, inner_add_right,
      real_inner_smul_left, inner_smul_right, inner_frame_zero_zero, inner_frame_zero_one,
      mul_one, mul_zero, add_zero]
    ring
  have frame_ext (B : Frame) {u v : ℝ^3} (hr : u 0 = v 0)
      (hK : ⟪B 0, tail u⟫_ℝ = ⟪B 0, tail v⟫_ℝ)
      (hN : ⟪B 1, tail u⟫_ℝ = ⟪B 1, tail v⟫_ℝ) : u = v := by
    have ht : tail u = tail v := by
      rw [← frame_expand B (tail u), ← frame_expand B (tail v), hK, hN]
    ext i
    fin_cases i
    · exact hr
    · exact congrArg (fun w : ℝ^2 ↦ w 0) ht
    · exact congrArg (fun w : ℝ^2 ↦ w 1) ht
  apply frame_ext B
  · exact projectedRhs_radial hβ β' ρ ρ' rot F d B g f x y
  · have hn := TangentProjection.normal_projectedRhs_of_tangent
      (normal_ne_zero B hβ) (normalMotion β β' ρ ρ' rot B) (tangent ρ B x y)
      (baseAction F g (tangent ρ B x y)) f d (normal_tangent β ρ B x y)
    rw [normalMotion_tangent] at hn
    have hm := normal_tangentMotion β ρ ρ' rot B x y
      (rhsX F d ρ ρ' rot B g f x y) (rhsY F d ρ rot B g f x y)
    have heq : ⟪normal β ρ B,
        TangentProjection.projectedRhs (normal β ρ B) (normalMotion β β' ρ ρ' rot B)
          (tangent ρ B x y) (baseAction F g (tangent ρ B x y)) f d⟫_ℝ =
      ⟪normal β ρ B, tangentMotion ρ ρ' rot B x y
        (rhsX F d ρ ρ' rot B g f x y) (rhsY F d ρ rot B g f x y)⟫_ℝ := by linarith
    rw [normal_inner, normal_inner] at heq
    rw [projectedRhs_radial hβ] at heq
    change β * ρ * _ + β * _ = β * ρ * rhsX F d ρ ρ' rot B g f x y + β * _ at heq
    exact (mul_left_cancel₀ hβ) (by linarith [heq])
  · rw [projectedRhs_N]
    simp only [tangentMotion, tail_pack, inner_add_right, inner_smul_right,
      inner_frame_one_zero, inner_frame_one_one, mul_zero, mul_one, zero_add]

/-- The moving-coordinate equation has exactly two scalar equations. -/
private theorem tangentMotion_eq_projectedRhs_iff {β : ℝ} (hβ : β ≠ 0)
    (β' ρ ρ' rot F d : ℝ) (B : Frame) (g : ℝ^2) (f : ℝ^3) (x y x' y' : ℝ) :
    tangentMotion ρ ρ' rot B x y x' y' =
      TangentProjection.projectedRhs (normal β ρ B) (normalMotion β β' ρ ρ' rot B)
        (tangent ρ B x y) (baseAction F g (tangent ρ B x y)) f d ↔
    x' = rhsX F d ρ ρ' rot B g f x y ∧ y' = rhsY F d ρ rot B g f x y := by
  rw [projectedRhs_eq_tangentMotion hβ]
  constructor
  · intro h
    constructor
    · exact congrArg (fun v : ℝ^3 ↦ v 0) h
    · have hn := congrArg (fun v : ℝ^3 ↦ ⟪B 1, tail v⟫_ℝ) h
      simp only [tangentMotion, tail_pack, inner_add_right, inner_smul_right,
      inner_frame_one_zero, inner_frame_one_one, mul_zero, mul_one, zero_add] at hn
      linarith
  · rintro ⟨rfl, rfl⟩
    rfl

/-- `pack` as a continuous linear map. -/
@[expose] noncomputable def packCLM : (ℝ × ℝ^2) →L[ℝ] ℝ^3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p ↦ pack p.1 p.2
    map_add' := by
      intro u v
      ext i
      fin_cases i <;> simp [pack]
    map_smul' := by
      intro c u
      ext i
      fin_cases i <;> simp [pack] }

/-- `tail` as a continuous linear map. -/
@[expose] noncomputable def tailCLM : ℝ^3 →L[ℝ] ℝ^2 :=
  LinearMap.toContinuousLinearMap {
    toFun := tail
    map_add' := tail_add
    map_smul' := tail_smul }

/-- Derivative of a packed curve. -/
private theorem hasDerivAt_pack {r : ℝ → ℝ} {w : ℝ → ℝ^2} {r' v : ℝ} {w' : ℝ^2}
    (hr : HasDerivAt r r' v) (hw : HasDerivAt w w' v) :
    HasDerivAt (fun s ↦ pack (r s) (w s)) (pack r' w') v :=
  packCLM.hasFDerivAt.comp_hasDerivAt v (hr.prodMk hw)

/-- Differentiation of the normal. The frame derivative is measured in
the same moving orthonormal basis. -/
theorem hasDerivAt_normal {β ρ : ℝ → ℝ} {B : ℝ → Frame}
    {v β' ρ' rot : ℝ} (hβ : HasDerivAt β β' v) (hρ : HasDerivAt ρ ρ' v)
    (hK : HasDerivAt (fun s ↦ B s 0) (rot • B v 1) v) :
    HasDerivAt (fun s ↦ normal (β s) (ρ s) (B s))
      (normalMotion (β v) β' (ρ v) ρ' rot (B v)) v := by
  convert! hasDerivAt_pack (hβ.mul hρ) (hβ.smul hK) using 1
  ext i
  fin_cases i <;> simp [normalMotion, pack] <;> ring

/-- The ambient ODE is equivalent to the two explicit coordinate ODEs, using
derivatives of the curve and the moving frame. -/
theorem hasDerivAt_projected_iff {β ρ x y : ℝ → ℝ} {B : ℝ → Frame}
    {v β' ρ' rot x' y' F d : ℝ} {g : ℝ^2} {f : ℝ^3}
    (hβ0 : β v ≠ 0) (hρ : HasDerivAt ρ ρ' v)
    (hx : HasDerivAt x x' v) (hy : HasDerivAt y y' v)
    (hK : HasDerivAt (fun s ↦ B s 0) (rot • B v 1) v)
    (hN : HasDerivAt (fun s ↦ B s 1) (-rot • B v 0) v) :
    HasDerivAt (fun s ↦ tangent (ρ s) (B s) (x s) (y s))
      (TangentProjection.projectedRhs (normal (β v) (ρ v) (B v))
        (normalMotion (β v) β' (ρ v) ρ' rot (B v))
        (tangent (ρ v) (B v) (x v) (y v))
        (baseAction F g (tangent (ρ v) (B v) (x v) (y v))) f d) v ↔
    x' = rhsX F d (ρ v) ρ' rot (B v) g f (x v) (y v) ∧
      y' = rhsY F d (ρ v) rot (B v) g f (x v) (y v) := by
  have hasDerivAt_tangent {ρ x y : ℝ → ℝ} {B : ℝ → Frame}
      {v ρ' rot x' y' : ℝ} (hρ : HasDerivAt ρ ρ' v)
      (hx : HasDerivAt x x' v) (hy : HasDerivAt y y' v)
      (hK : HasDerivAt (fun s ↦ B s 0) (rot • B v 1) v)
      (hN : HasDerivAt (fun s ↦ B s 1) (-rot • B v 0) v) :
      HasDerivAt (fun s ↦ tangent (ρ s) (B s) (x s) (y s))
        (tangentMotion (ρ v) ρ' rot (B v) (x v) (y v) x' y') v := by
    convert! hasDerivAt_pack hx (((hρ.neg.mul hx).smul hK).add (hy.smul hN)) using 1
    ext i
    fin_cases i <;> simp [tangentMotion, pack] <;> ring
  have ht := hasDerivAt_tangent hρ hx hy hK hN
  rw [← tangentMotion_eq_projectedRhs_iff hβ0]
  constructor
  · intro h
    exact ht.unique h
  · intro h
    exact h ▸ ht

/-- Counterclockwise quarter-turn in the angular-axial plane. -/
@[expose] noncomputable def quarterTurn : ℝ^2 →L[ℝ] ℝ^2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w ↦ !₂[-w 1, w 0]
    map_add' := by
      intro u v
      ext i
      fin_cases i <;> simp
      ring
    map_smul' := by
      intro c u
      ext i
      fin_cases i <;> simp }

/-- Two quarter-turns give `-1`. -/
theorem quarterTurn_square (w : ℝ^2) : quarterTurn (quarterTurn w) = -w := by
  ext i
  fin_cases i <;> simp [quarterTurn]

/-- A vector is orthogonal to its quarter-turn. -/
theorem inner_quarterTurn_self (w : ℝ^2) : ⟪w, quarterTurn w⟫_ℝ = 0 := by
  simp [quarterTurn, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The quarter-turn is an isometry. -/
theorem quarterTurn_inner (u v : ℝ^2) :
    ⟪quarterTurn u, quarterTurn v⟫_ℝ = ⟪u, v⟫_ℝ := by
  simp [quarterTurn, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- A unit vector and its quarter-turn are orthonormal. -/
theorem unit_pair_orthonormal (K : ℝ^2) (hK : ‖K‖ = 1) :
    Orthonormal ℝ ![K, quarterTurn K] := by
  apply orthonormal_iff_ite.mpr
  intro i j
  fin_cases i <;> fin_cases j
  · change ⟪K, K⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, hK]
    norm_num
  · change ⟪K, quarterTurn K⟫_ℝ = 0
    exact inner_quarterTurn_self K
  · change ⟪quarterTurn K, K⟫_ℝ = 0
    rw [real_inner_comm, inner_quarterTurn_self]
  · change ⟪quarterTurn K, quarterTurn K⟫_ℝ = 1
    rw [quarterTurn_inner, real_inner_self_eq_norm_sq, hK]
    norm_num

/-- The frame `K, JK` generated by a unit vector `K`. -/
@[expose] noncomputable def frameOfUnit (K : ℝ^2) (hK : ‖K‖ = 1) : Frame :=
  (basisOfOrthonormalOfCardEqFinrank (unit_pair_orthonormal K hK)
      (by simp)).toOrthonormalBasis
    (by simpa using unit_pair_orthonormal K hK)

/-- The first vector of `frameOfUnit K` is `K`. -/
@[simp] theorem frameOfUnit_zero (K : ℝ^2) (hK : ‖K‖ = 1) : frameOfUnit K hK 0 = K := by
  simp [frameOfUnit]

/-- The second vector of `frameOfUnit K` is the quarter-turn of `K`. -/
@[simp] theorem frameOfUnit_one (K : ℝ^2) (hK : ‖K‖ = 1) :
    frameOfUnit K hK 1 = quarterTurn K := by
  simp [frameOfUnit]

/-- The scale `β = |tail n|` of an ambient normal. -/
@[expose] noncomputable def normalScale (n : ℝ^3) : ℝ := ‖tail n‖
/-- The slope `ρ = n_r / β` of an ambient normal. -/
@[expose] noncomputable def radialSlope (n : ℝ^3) : ℝ := n 0 / normalScale n
/-- The unit direction `K = tail n / β` of an ambient normal. -/
@[expose] noncomputable def normalDirection (n : ℝ^3) : ℝ^2 := (normalScale n)⁻¹ • tail n

/-- The scale is positive when the tangential part is nonzero. -/
theorem normalScale_pos {n : ℝ^3} (hn : tail n ≠ 0) : 0 < normalScale n :=
  norm_pos_iff.mpr hn

/-- The direction is a unit vector. -/
theorem normalDirection_unit {n : ℝ^3} (hn : tail n ≠ 0) : ‖normalDirection n‖ = 1 := by
  simp only [normalDirection, normalScale, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)

/-- The frame generated by the direction of an ambient normal. -/
@[expose] noncomputable def normalFrame (n : ℝ^3) (hn : tail n ≠ 0) : Frame :=
  frameOfUnit (normalDirection n) (normalDirection_unit hn)

/-- The first vector of the normal frame is the normal direction. -/
@[simp] theorem normalFrame_zero (n : ℝ^3) (hn : tail n ≠ 0) :
    normalFrame n hn 0 = normalDirection n := frameOfUnit_zero _ _

/-- The second vector of the normal frame is the quarter-turn of the direction. -/
@[simp] theorem normalFrame_one (n : ℝ^3) (hn : tail n ≠ 0) :
    normalFrame n hn 1 = quarterTurn (normalDirection n) := frameOfUnit_one _ _

/-- An ambient normal with nonzero tangential part is `normal β ρ B` for its own scale, slope and
frame. -/
theorem normal_reconstructed {n : ℝ^3} (hn : tail n ≠ 0) :
    normal (normalScale n) (radialSlope n) (normalFrame n hn) = n := by
  have hscale : normalScale n ≠ 0 := (normalScale_pos hn).ne'
  simp only [normal, radialSlope, normalFrame_zero, normalDirection,
    smul_smul, mul_inv_cancel₀ hscale, one_smul]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, pack_zero]
    field_simp
  · rfl
  · rfl

section SmoothFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m : WithTop ℕ∞} {n : E → ℝ^3} {q : E}

/-- The scale of a smooth normal is smooth where its tangential part is nonzero. -/
theorem contDiffAt_normalScale (hn : ContDiffAt ℝ m n q) (hne : tail (n q) ≠ 0) :
    ContDiffAt ℝ m (fun p ↦ normalScale (n p)) q :=
  (tailCLM.contDiff.contDiffAt.comp q hn).norm ℝ hne

/-- The slope of a smooth normal is smooth where its tangential part is nonzero. -/
theorem contDiffAt_radialSlope (hn : ContDiffAt ℝ m n q) (hne : tail (n q) ≠ 0) :
    ContDiffAt ℝ m (fun p ↦ radialSlope (n p)) q := by
  exact ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0).contDiff.contDiffAt.comp q hn).div
    (contDiffAt_normalScale hn hne) (normalScale_pos hne).ne'

/-- The direction of a smooth normal is smooth where its tangential part is nonzero. -/
theorem contDiffAt_normalDirection (hn : ContDiffAt ℝ m n q) (hne : tail (n q) ≠ 0) :
    ContDiffAt ℝ m (fun p ↦ normalDirection (n p)) q :=
  ((contDiffAt_normalScale hn hne).inv (normalScale_pos hne).ne').smul
    (tailCLM.contDiff.contDiffAt.comp q hn)

end SmoothFrame

/-- A differentiable unit vector has purely rotational derivative in its
orthonormal frame. The angular speed is computed from the derivative. -/
theorem unit_curve_rotation {K : ℝ → ℝ^2} {K' : ℝ^2} {v : ℝ}
    (hK : HasDerivAt K K' v) (hunit : ∀ᶠ s in nhds v, ‖K s‖ = 1) :
    K' = ⟪quarterTurn (K v), K'⟫_ℝ • quarterTurn (K v) := by
  have hnorm : ‖K v‖ = 1 := Filter.EventuallyEq.eq_of_nhds hunit
  have heq : (fun s ↦ ⟪K s, K s⟫_ℝ) =ᶠ[nhds v] (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [hunit] with s hs
    rw [real_inner_self_eq_norm_sq, hs, one_pow]
  have hd := (hasDerivAt_const v (1 : ℝ)).congr_of_eventuallyEq heq
  have hh := (hK.inner ℝ hK).unique hd
  have horth : ⟪K v, K'⟫_ℝ = 0 := by
    rw [real_inner_comm (K v) K'] at hh
    linarith
  have hb := frame_expand (frameOfUnit (K v) hnorm) K'
  simpa only [frameOfUnit_zero, frameOfUnit_one, horth, zero_smul, zero_add] using hb.symm

/-- Rotation of the second direction is derived, rather than assumed
independently of the first direction. -/
theorem hasDerivAt_quarterTurn_of_rotation {K : ℝ → ℝ^2} {v rot : ℝ}
    (hK : HasDerivAt K (rot • quarterTurn (K v)) v) :
    HasDerivAt (fun s ↦ quarterTurn (K s)) (-rot • K v) v := by
  have h := quarterTurn.hasFDerivAt.comp_hasDerivAt v hK
  simpa only [Function.comp_def, map_smul, quarterTurn_square, smul_neg, neg_smul] using h

/-! ## Quantitative coefficient comparison -/

/-- Division by a number at least one does not increase absolute value. -/
private theorem abs_div_le_of_one_le (a d : ℝ) (hd : 1 ≤ d) : |a / d| ≤ |a| := by
  rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hd)]
  exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd)).2
    (by nlinarith [abs_nonneg a])

/-- Explicit bounds in geometric coordinates. The four small quantities are
the normal slope error, rotation, radial slope derivative and projected shear.
No coefficient or propagator estimate is included among the assumptions. -/
private theorem scalar_coefficients_close
    {F F0 N N0 ρ s ρ' rot gK gN g0 M η : ℝ}
    (hM : 1 ≤ M) (hη : 0 ≤ η) (hρ : |ρ| ≤ M) (hs : |s| ≤ M)
    (hN : |N| ≤ 1) (hN0 : |N0| ≤ 1) (hF0 : |F0| ≤ M)
    (hF : |F - F0| ≤ η) (hNd : |N - N0| ≤ η) (hρd : |ρ - s| ≤ η)
    (hρ' : |ρ'| ≤ η) (hrot : |rot| ≤ η) (hgK : |gK| ≤ η)
    (hgN : |gN - g0| ≤ η) :
    |coeff11 ρ ρ' gK| ≤ 16 * M ^ 2 * η ∧
    |coeff12 F N ρ rot - 2 * F0 * N0 / (1 + s ^ 2)| ≤ 16 * M ^ 2 * η ∧
    |coeff21 F N gN ρ rot - (-(2 * F0 * N0 + g0))| ≤ 16 * M ^ 2 * η := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hprod : |F * N - F0 * N0| ≤ (1 + M) * η := by
    calc
      |F * N - F0 * N0| = |(F - F0) * N + F0 * (N - N0)| := by congr 1; ring
      _ ≤ |F - F0| * |N| + |F0| * |N - N0| := by rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ η * 1 + M * η := add_le_add (mul_le_mul hF hN (abs_nonneg _) hη)
        (mul_le_mul hF0 hNd (abs_nonneg _) hM0)
      _ = (1 + M) * η := by ring
  have hrotation : |ρ * rot| ≤ M * η := by
    rw [abs_mul]
    exact mul_le_mul hρ hrot (abs_nonneg _) hM0
  have htwoprod : |2 * F * N - 2 * F0 * N0| ≤ 2 * (1 + M) * η := by grind
  have hnum : |2 * F * N - ρ * rot - 2 * F0 * N0| ≤ (2 + 3 * M) * η := by grind
  have hinv : |1 / (1 + ρ ^ 2) - 1 / (1 + s ^ 2)| ≤ 2 * M * η := by
    rw [show 1 / (1 + ρ ^ 2) - 1 / (1 + s ^ 2) = (s - ρ) * (s + ρ) / ((1 + ρ ^ 2) * (1 + s ^ 2)) by
      cas]
    have h1 : 1 ≤ (1 + ρ ^ 2) * (1 + s ^ 2) := by nlinarith
    refine (abs_div_le_of_one_le _ _ h1).trans ?_
    rw [abs_mul, abs_sub_comm s ρ]
    calc
      _ ≤ |ρ - s| * (|ρ| + |s|) := mul_le_mul_of_nonneg_left (by linarith [abs_add_le s ρ])
        (abs_nonneg _)
      _ ≤ η * (M + M) := mul_le_mul hρd (add_le_add hρ hs)
        (add_nonneg (abs_nonneg _) (abs_nonneg _)) hη
      _ = _ := by ring
  have hreference : |2 * F0 * N0| ≤ 2 * M := by
    rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    calc
      2 * |F0| * |N0| ≤ (2 * M) * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left hF0 (by norm_num)) hN0 (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  constructor
  · calc
      |coeff11 ρ ρ' gK| ≤ |ρ * (gK - ρ')| :=
          abs_div_le_of_one_le _ _ (by nlinarith only [sq_nonneg ρ])
      _ = |ρ| * |gK - ρ'| := abs_mul _ _
      _ ≤ M * (η + η) := mul_le_mul hρ ((abs_sub _ _).trans (add_le_add hgK hρ'))
        (abs_nonneg _) hM0
      _ ≤ 16 * M ^ 2 * η := by
        have h :=
            mul_le_mul_of_nonneg_right
              (show 2 * M ≤ 16 * M ^ 2 by nlinarith only [hM, sq_nonneg (M - 1)]) hη
        nlinarith only [h]
  constructor
  · have heq : coeff12 F N ρ rot - 2 * F0 * N0 / (1 + s ^ 2) =
        (2 * F * N - ρ * rot - 2 * F0 * N0) / (1 + ρ ^ 2) +
        (2 * F0 * N0) * (1 / (1 + ρ ^ 2) - 1 / (1 + s ^ 2)) := by cas
    rw [heq]
    calc
      _ ≤ |(2 * F * N - ρ * rot - 2 * F0 * N0) / (1 + ρ ^ 2)| +
          |(2 * F0 * N0) * (1 / (1 + ρ ^ 2) - 1 / (1 + s ^ 2))| := abs_add_le _ _
      _ ≤ (2 + 3 * M) * η + (2 * M) * (2 * M * η) := add_le_add
        ((abs_div_le_of_one_le _ _ (by nlinarith only [sq_nonneg ρ])).trans hnum)
        (by rw [abs_mul]; exact mul_le_mul hreference hinv (abs_nonneg _) (by positivity))
      _ ≤ 16 * M ^ 2 * η := by
        have h := mul_le_mul_of_nonneg_right
          (show 2 + 3 * M + 4 * M ^ 2 ≤ 16 * M ^ 2 by nlinarith only [hM, sq_nonneg (M - 1)]) hη
        nlinarith only [h]
  · calc
      |coeff21 F N gN ρ rot - (-(2 * F0 * N0 + g0))| =
          |-(2 * F * N - 2 * F0 * N0) - (gN - g0) + ρ * rot| := by
        unfold coeff21
        congr 1
        ring
      _ ≤ |-(2 * F * N - 2 * F0 * N0) - (gN - g0)| + |ρ * rot| := abs_add_le _ _
      _ ≤ (|2 * F * N - 2 * F0 * N0| + |gN - g0|) + |ρ * rot| :=
        add_le_add_left (by
          simpa only [abs_neg] using abs_sub (-(2 * F * N - 2 * F0 * N0)) (gN - g0)) _
      _ ≤ (2 * (1 + M) * η + η) + M * η := add_le_add (add_le_add htwoprod hgN) hrotation
      _ ≤ 16 * M ^ 2 * η := by
        have h :=
            mul_le_mul_of_nonneg_right
              (show 3 + 3 * M ≤ 16 * M ^ 2 by nlinarith only [hM, sq_nonneg (M - 1)]) hη
        nlinarith only [h]

/-- Norm bounds on geometric data imply the matrix comparison.
Taking `η = C / S` gives the required `O(1/S)` with the displayed constant.
The reference shear is perpendicular to the reference normal direction. -/
theorem frame_coefficients_close {B B0 : Frame} {g g0 : ℝ^2}
    {F F0 ρ s ρ' rot M η : ℝ}
    (hM : 1 ≤ M) (hη : 0 ≤ η) (hρ : |ρ| ≤ M) (hs : |s| ≤ M)
    (hF0 : |F0| ≤ M) (hg0 : ‖g0‖ ≤ M) (horth : ⟪B0 0, g0⟫_ℝ = 0)
    (hF : |F - F0| ≤ η) (hg : ‖g - g0‖ ≤ η)
    (hK : ‖B 0 - B0 0‖ ≤ η) (hN : ‖B 1 - B0 1‖ ≤ η)
    (hρd : |ρ - s| ≤ η) (hρ' : |ρ'| ≤ η) (hrot : |rot| ≤ η) :
    |coeff11 ρ ρ' ⟪B 0, g⟫_ℝ| ≤ (16 * M ^ 2 * (1 + M)) * η ∧
    |coeff12 F ((B 1) 0) ρ rot - 2 * F0 * ((B0 1) 0) / (1 + s ^ 2)| ≤
      (16 * M ^ 2 * (1 + M)) * η ∧
    |coeff21 F ((B 1) 0) ⟪B 1, g⟫_ℝ ρ rot - (-(2 * F0 * ((B0 1) 0) + ⟪B0 1, g0⟫_ℝ))| ≤
      (16 * M ^ 2 * (1 + M)) * η := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have henlarge : η ≤ (1 + M) * η := by nlinarith only [mul_nonneg hM0 hη]
  have hip {K K0 : ℝ^2} (hK : ‖K‖ ≤ 1) (hKd : ‖K - K0‖ ≤ η) :
      |⟪K, g⟫_ℝ - ⟪K0, g0⟫_ℝ| ≤ (1 + M) * η := by
    rw [show ⟪K, g⟫_ℝ - ⟪K0, g0⟫_ℝ = ⟪K, g - g0⟫_ℝ + ⟪K - K0, g0⟫_ℝ by
      rw [inner_sub_left, inner_sub_right]; ring]
    refine (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _)
      (abs_real_inner_le_norm _ _)).trans ?_)
    nlinarith [mul_le_mul hK hg (norm_nonneg _) zero_le_one, mul_le_mul hKd hg0 (norm_nonneg _) hη]
  have hgK := hip (le_of_eq (B.norm_eq_one 0)) hK
  rw [horth, sub_zero] at hgK
  have hgN := hip (le_of_eq (B.norm_eq_one 1)) hN
  have hc (B : Frame) : |B 1 0| ≤ 1 := by
    simpa only [Real.norm_eq_abs, B.norm_eq_one] using PiLp.norm_apply_le (B 1) 0
  have hNd : |B 1 0 - B0 1 0| ≤ η := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using (PiLp.norm_apply_le (B 1 - B0 1) 0).trans hN
  have h := scalar_coefficients_close hM (hη.trans henlarge) hρ hs (hc B) (hc B0) hF0
    (hF.trans henlarge) (hNd.trans henlarge)
    (hρd.trans henlarge) (hρ'.trans henlarge) (hrot.trans henlarge) hgK hgN
  simpa only [mul_assoc] using h

/-! ## The moving eigenbasis, including its derivative -/

/-- The `(p, p)` error coefficient in the moving eigenbasis. -/
@[expose] noncomputable def modal11 (a b c h rate : ℝ) : ℝ := (a + h * b + c / h - rate) / 2
/-- The `(p, q)` error coefficient in the moving eigenbasis. -/
@[expose] noncomputable def modal12 (a b c h rate : ℝ) : ℝ := (a - h * b + c / h + rate) / 2
/-- The `(q, p)` error coefficient in the moving eigenbasis. -/
@[expose] noncomputable def modal21 (a b c h rate : ℝ) : ℝ := (a + h * b - c / h + rate) / 2
/-- The `(q, q)` error coefficient in the moving eigenbasis. -/
@[expose] noncomputable def modal22 (a b c h rate : ℝ) : ℝ := (a - h * b - c / h - rate) / 2

/-- Exact change to `x = p + q`, `y = h (p - q)`, with `h' = rate * h`.
Here the reference off-diagonal entries are `λ/h` and `λ*h`, and `a,b,c`
are the three errors already estimated by `frame_coefficients_close`. -/
theorem modal_equations_iff {h : ℝ} (hh : h ≠ 0)
    (p q p' q' lam damping a b c rate fx fy : ℝ) :
    (p' + q' = (a - damping) * (p + q) + (lam / h + b) * (h * (p - q)) + fx ∧
      rate * h * (p - q) + h * (p' - q') =
        (lam * h + c) * (p + q) - damping * (h * (p - q)) + fy) ↔
    (p' = (lam - damping + modal11 a b c h rate) * p + modal12 a b c h rate * q +
      (fx + fy / h) / 2 ∧
     q' = modal21 a b c h rate * p + (-lam - damping + modal22 a b c h rate) * q +
      (fx - fy / h) / 2) := by
  unfold modal11 modal12 modal21 modal22
  constructor
  · rintro ⟨hx, hy⟩
    constructor <;> cas using [hx, hy]
  · rintro ⟨rfl, rfl⟩
    constructor <;> cas

/-- The map `(p, q) ↦ (p, q)` into the plane, as a continuous linear map. -/
@[expose] noncomputable def pairCLM : (ℝ × ℝ) →L[ℝ] ℝ^2 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z ↦ !₂[z.1, z.2]
    map_add' := by intro u v; ext i; fin_cases i <;> simp
    map_smul' := by intro c u; ext i; fin_cases i <;> simp }

/-- All four modal errors are bounded explicitly. `rate = h'/h` is the
extra error arising from the time-dependent eigenbasis. -/
theorem modal_errors_le {a b c h rate H δ κ : ℝ}
    (hH : 0 ≤ H)
    (ha : |a| ≤ δ) (hb : |b| ≤ δ) (hc : |c| ≤ δ)
    (hh : |h| ≤ H) (hhi : |1 / h| ≤ H) (hrate : |rate| ≤ κ) :
    |modal11 a b c h rate| ≤ (1 + 2 * H) * δ + κ ∧
    |modal12 a b c h rate| ≤ (1 + 2 * H) * δ + κ ∧
    |modal21 a b c h rate| ≤ (1 + 2 * H) * δ + κ ∧
    |modal22 a b c h rate| ≤ (1 + 2 * H) * δ + κ := by
  have hhb : |h * b| ≤ H * δ := by rw [abs_mul]; exact mul_le_mul hh hb (abs_nonneg _) hH
  have hch : |c / h| ≤ H * δ := by
    calc
      |c / h| = |1 / h| * |c| := by rw [abs_div, abs_div, abs_one]; ring
      _ ≤ H * δ := mul_le_mul hhi hc (abs_nonneg _) hH
  have hsum : δ + H * δ + H * δ + κ = (1 + 2 * H) * δ + κ := by ring
  have abs_four_sum_div_two_le {a b c d A B C D : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C)
      (hd : |d| ≤ D) : |(a + b + c + d) / 2| ≤ A + B + C + D := by
    rw [abs_div, abs_two]
    linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b,
      abs_nonneg (a + b + c + d)]
  have hneg (x A : ℝ) (h : |x| ≤ A) : |-x| ≤ A := by simpa only [abs_neg] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [modal11, sub_eq_add_neg, hsum] using abs_four_sum_div_two_le ha hhb hch
      (hneg _ _ hrate)
  · simpa only [modal12, sub_eq_add_neg, hsum] using abs_four_sum_div_two_le ha (hneg _ _ hhb) hch
      hrate
  · simpa only [modal21, sub_eq_add_neg, hsum] using abs_four_sum_div_two_le ha hhb (hneg _ _ hch)
      hrate
  · simpa only [modal22, sub_eq_add_neg, hsum] using
      abs_four_sum_div_two_le ha (hneg _ _ hhb) (hneg _ _ hch) (hneg _ _ hrate)

/-- This is the exact quadratic-form hypothesis accepted by the weighted
propagator and parameter-jet estimates. Scalar viscosity keeps its sign. -/
theorem modal_energy_le {lam e11 e12 e21 e22 ε : ℝ} (hlam : 0 ≤ lam) (damping : ℝ)
    (he11 : |e11| ≤ ε) (he12 : |e12| ≤ ε) (he21 : |e21| ≤ ε) (he22 : |e22| ≤ ε)
    (z : ℝ^2) :
    ⟪z, GrowingMode.modalOperator lam damping e11 e12 e21 e22 z⟫_ℝ ≤
      (lam - damping + 4 * ε) * ‖z‖ ^ 2 := by
  have hop : ‖GrowingMode.modalOperator 0 0 e11 e12 e21 e22‖ ≤ 4 * ε := by
    have hε : 0 ≤ ε := (abs_nonneg _).trans he11
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hε)
    intro z
    have hz (i : Fin 2) : |z i| ≤ ‖z‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i
    have hrow {a b : ℝ} (ha : |a| ≤ ε) (hb : |b| ≤ ε) :
        |a * z 0 + b * z 1| ≤ 2 * ε * ‖z‖ := by
      calc
        _ ≤ |a * z 0| + |b * z 1| := abs_add_le _ _
        _ = |a| * |z 0| + |b| * |z 1| := by rw [abs_mul, abs_mul]
        _ ≤ ε * ‖z‖ + ε * ‖z‖ := add_le_add
          (mul_le_mul ha (hz 0) (abs_nonneg _) hε)
          (mul_le_mul hb (hz 1) (abs_nonneg _) hε)
        _ = _ := by ring
    calc
      _ ≤ |(GrowingMode.modalOperator 0 0 e11 e12 e21 e22 z) 0| +
          |(GrowingMode.modalOperator 0 0 e11 e12 e21 e22 z) 1| :=
        EuclideanSpace.norm_le_abs_add_abs_fin_two _
      _ = |e11 * z 0 + e12 * z 1| + |e21 * z 0 + e22 * z 1| := by simp
      _ ≤ 2 * ε * ‖z‖ + 2 * ε * ‖z‖ := add_le_add (hrow he11 he12) (hrow he21 he22)
      _ = _ := by ring
  have hco : GrowingMode.modalOperator lam damping e11 e12 e21 e22 =
      ViscousPropagator.coefficient lam damping
          (GrowingMode.modalOperator 0 0 e11 e12 e21 e22) := by
    ext z i
    fin_cases i <;> simp [GrowingMode.modalOperator, ViscousPropagator.coefficient,
      ViscousPropagator.diagonal, ViscousPropagator.reflection] <;> ring
  rw [hco]
  exact (ViscousPropagator.coefficient_energy_le hlam damping _ z).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right hop _) (sq_nonneg _))

end NavierStokes.MovingFrameODE
