/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrame
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core

/-!
# Rotations about the axis: four algebraic facts on frame matrices

The frame matrix of a linear map `A` at the angle `φ` has the entries `(ρ_{-φ} A ρ_φ e_b)_a`, with
`ρ_φ` the rotation about the axis. One of four facts is
`Breakdown.CertCell.Assembly.Internal.rotatedBound`: the frame matrix of `A` applied to a complex
vector `u` has square norm at most `‖A‖² |u|²`. With
`Breakdown.CertCell.Assembly.Internal.strainFrame`,
`Breakdown.CertCell.Assembly.Internal.vorticityGradFrame` and
`Breakdown.CertCell.Assembly.Internal.orbitSolid` it fills four fields of
`Breakdown.CertCell.Assembly.Internal.frameFacts`.

## Motivation

The model stage writes matrices in the frame rotated by an angle about the axis. This module
proves the four facts of the structure `FrameFacts` that are linear algebra and geometry of
this rotation. It serves the cell layer (question `unforced`), in the potential stage of the
assembly.

## The idea

The rotation `ρ_φ` about the axis is an orthogonal map, and the frame matrix of `A` has the
entries `(ρ_{-φ} A ρ_φ e_b)_a`. Conjugation by an orthogonal map commutes with the adjoint,
so the frame matrix of the symmetric part of `A` is the symmetric part of the frame matrix.
The vorticity gradient is built from a symmetric second derivative with the alternating
symbol, which is invariant under rotations, so it commutes with the change of frame. The
frame matrix has the same operator norm as `A`. A point of the rectangle of a box keeps its
radius and its height under the rotation, so it stays in the solid of revolution of the box.

## Main results

* **general lemma** `Breakdown.CertCell.Assembly.Internal.strainFrame`: the proposition
  `StrainFrameStatement`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.vorticityGradFrame`: the proposition
  `VorticityGradFrameStatement`, for a symmetric bilinear map `B`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.rotatedBound`: the proposition
  `RotatedBoundStatement`: the frame matrix of `A` applied to a complex vector `u` has square
  norm at most `‖A‖² |u|²`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.orbitSolid`: the proposition
  `OrbitSolidStatement`: for a valid box and a point `p` of its rectangle, every rotation of
  the point of the half plane over `p` lies in the solid of the box.

The 4 private declarations are coordinate formulas for the rotation.

## Relations

The four propositions are stated in
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrame`.
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrameFacts` collects the proofs.
`NavierStokes.Unforced.CertCell.AssemblyExteriorStretch` uses
`Breakdown.CertCell.Assembly.Internal.vorticityGradFrame` directly, and
`NavierStokes.Unforced.CertCell.OwnSolidOrbit` imports the module.

## What stays open

Nothing: the four statements are proved in general.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

open CellCert.CellAnalysis Bridge.Internal.MeanStretch Coercive.Internal.ModeRotation
  Coercive.StretchInternal Coercive.RotationInternal


private theorem rot_coord_inner (φ : ℝ) (z : Space) (a : Fin 3) :
    axialRot (-φ) z a = inner ℝ (axialRot φ (unitVector a)) z := by
  rw [rotNeg_apply, col_expand, sum_inner]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [real_inner_smul_left, unitVector, EuclideanSpace.inner_single_left]
  simp

/-- The proposition `StrainFrameStatement`. For every linear map `A` on `ℝ³` and angle `φ`, the
entry `(a, b)` of the symmetric part `(A + Aᵀ)/2` in the frame rotated by `φ` about the axis is the
mean of the entries `(a, b)` and `(b, a)` of `A` in that frame. The entry `(a, b)` of `A` in the
frame is `axialRot (-φ) (A (axialRot φ (unitVector b))) a`. -/
theorem strainFrame : StrainFrameStatement := by
  intro A φ a b
  simp only [rot_coord_inner]
  rw [smul_apply, add_apply, inner_smul_right, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm (axialRot φ (unitVector b)) (A (axialRot φ (unitVector a)))]
  ring

private theorem rm_orth (φ : ℝ) (j k : Fin 3) :
    ∑ a : Fin 3, rm φ a j * rm φ a k = if j = k then 1 else 0 := by
  have h := Real.sin_sq_add_cos_sq φ
  fin_cases j <;> fin_cases k <;> simp [rm_eq, Fin.sum_univ_three] <;> nlinarith

/-- The proposition `VorticityGradFrameStatement`. For a symmetric bilinear map `B` on `ℝ³` and an
angle `φ`, the entry `(j, l)` of `CoerciveWeak.vortGradMap B` in the frame rotated by `φ` about the
axis is `curlGradReal` of the entries of `B` in that frame, at `(j, l)`. The entries of `B` in the
frame are `axialRot (-φ) (B (axialRot φ (unitVector j')) (axialRot φ (unitVector l'))) i`. -/
theorem vorticityGradFrame : VorticityGradFrameStatement := by
  intro B _ φ j l
  set C := curlGradReal (fun a b c =>
    axialRot (-φ) (B (axialRot φ (unitVector b)) (axialRot φ (unitVector c))) a) with hC
  have hv : ∀ a : Fin 3, CoerciveWeak.vortGradMap B (axialRot φ (unitVector l)) a
      = ∑ m : Fin 3, rm φ m l * conjM φ C a m := by
    intro a
    simp only [CoerciveWeak.vortGradMap, sum_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, coord_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e1 : inner ℝ (unitVector m) (axialRot φ (unitVector l)) = rm φ m l := by
      rw [unitVector, EuclideanSpace.inner_single_left]
      simp [rm]
    rw [e1]
    congr 1
    simp only [vortGrad_conj φ B, ← hC]
    rw [Fin.sum_univ_three]
    fin_cases a <;> simp [unitVector]
  have hexp : axialRot (-φ) (CoerciveWeak.vortGradMap B (axialRot φ (unitVector l))) j = ∑ a' : Fin 3, ∑ c : Fin 3,
      (∑ a : Fin 3, rm φ a j * rm φ a a') * (∑ m : Fin 3, rm φ m l * rm φ m c) * C a' c := by
    simp only [rotNeg_apply, hv, conjM, Fin.sum_univ_three]
    ring
  rw [hexp]
  simp only [rm_orth, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

private theorem rotated_real (A : Space →L[ℝ] Space) (φ : ℝ) (x : Fin 3 → ℝ) :
    ∑ a : Fin 3, (∑ b : Fin 3, axialRot (-φ) (A (axialRot φ (unitVector b))) a * x b) ^ 2
      ≤ ‖A‖ ^ 2 * ∑ b : Fin 3, x b ^ 2 := by
  set X : Space := ∑ b : Fin 3, x b • unitVector b with hX
  have hXc : ∀ b, X b = x b := by
    intro b
    rw [hX, coord_sum]
    fin_cases b <;> simp [unitVector]
  have hV : ∀ a, ∑ b : Fin 3, axialRot (-φ) (A (axialRot φ (unitVector b))) a * x b
      = axialRot (-φ) (A (axialRot φ X)) a := by
    intro a
    rw [hX, rot_sum, map_sum]
    simp only [map_smul, rot_sum, coord_sum]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hn : ∀ v : Space, ‖v‖ ^ 2 = ∑ a : Fin 3, v a ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  simp only [hV]
  rw [← hn, ← funext hXc, ← hn, rot_norm]
  have h1 : ‖A (axialRot φ X)‖ ≤ ‖A‖ * ‖X‖ := by
    refine (A.le_opNorm _).trans ?_
    rw [rot_norm]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- The proposition `RotatedBoundStatement`. For a linear map `A` on `ℝ³` and an angle `φ`, the
matrix of `A` in the frame rotated by `φ` about the axis, applied to a complex vector `u`, has
square norm `cnormSq` at most `‖A‖² |u|²`. -/
theorem rotatedBound : RotatedBoundStatement := by
  intro A φ u
  set M : Fin 3 → Fin 3 → ℝ := fun a b => axialRot (-φ) (A (axialRot φ (unitVector b))) a with hM
  have hre := rotated_real A φ (fun b => (u b).re)
  have him := rotated_real A φ (fun b => (u b).im)
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    intro z
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hl : cnormSq (fun a => ∑ b : Fin 3, ((M a b : ℝ) : ℂ) * u b)
      = ∑ a : Fin 3, (∑ b : Fin 3, M a b * (u b).re) ^ 2 + ∑ a : Fin 3, (∑ b : Fin 3, M a b * (u b).im) ^ 2 := by
    simp only [cnormSq, hsq, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    rw [Finset.sum_add_distrib]
  have hr : cnormSq u = ∑ b : Fin 3, (u b).re ^ 2 + ∑ b : Fin 3, (u b).im ^ 2 := by
    simp only [cnormSq, hsq]
    rw [Finset.sum_add_distrib]
  show cnormSq (fun a => ∑ b : Fin 3, ((M a b : ℝ) : ℂ) * u b) ≤ ‖A‖ ^ 2 * cnormSq u
  rw [hl, hr, mul_add]
  exact add_le_add hre him

/-- The proposition `OrbitSolidStatement`. For a valid box `K` and a point `p` of its rectangle,
every rotation `axialRot φ (planePoint p)` about the axis of the point of the half plane over `p`
lies in the solid of the box. -/
theorem orbitSolid : OrbitSolidStatement := by
  intro K p φ hK hp
  obtain ⟨c0, c1, c2⟩ := orbit_coords φ p
  obtain ⟨⟨hr1, hr2⟩, hz1, hz2⟩ := hp
  have hp1 : 0 ≤ p.1 := hK.r_order.1.trans hr1
  have hp2 : 0 ≤ p.2 := hK.z_order.1.trans hz1
  have hrad : Real.sqrt (axialRot φ (planePoint p) 0 ^ 2 + axialRot φ (planePoint p) 1 ^ 2) = p.1 := by
    rw [c0, c1, show (Real.cos φ * p.1) ^ 2 + (Real.sin φ * p.1) ^ 2 = p.1 ^ 2 by
      nlinarith [Real.sin_sq_add_cos_sq φ], Real.sqrt_sq hp1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show K.r₁ ≤ Real.sqrt _
    rw [hrad]; exact hr1
  · show Real.sqrt _ ≤ K.r₂
    rw [hrad]; exact hr2
  · show K.z₁ ≤ |axialRot φ (planePoint p) 2|
    rw [c2, abs_of_nonneg hp2]; exact hz1
  · show |axialRot φ (planePoint p) 2| ≤ K.z₂
    rw [c2, abs_of_nonneg hp2]; exact hz2

end Internal
end Assembly
end CertCell
end Breakdown
