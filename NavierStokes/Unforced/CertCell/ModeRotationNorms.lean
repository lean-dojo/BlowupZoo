/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoerciveModeRotation
public import NavierStokes.Unforced.Cert.CoerciveFrequencySeminormTransportModes
public import PDE.Analysis.LinearAlgebra.Matrix

/-!
# Rotation and time shift of the modes of a second derivative, and norms that do not change

A rotation of the base point by `ψ` multiplies the mode `ι` of a second derivative by `e^{i ι₂ ψ}`
and turns its three indices, and a shift of the base time by `σ` multiplies it by `e^{2πi ι₁ σ}`.
The rotation rule is
`Breakdown.CertCell.TailBand.Internal.AngularPlane.modeSecondDeriv_rotation_of`, given
`AxialRotationHolds` and `H` integrable on the orbit box of the point. Neither rule changes the sum
of squares of the entries, for vectors, matrices and tensors (`cnormSq_rotC`, `cnormSq_rotCMat`,
`cnormSq_rotTensor`, `cnormSq_phase`). `NavierStokes.Unforced.CertCell.ModeDensityBridgeLinksParts`
and `NavierStokes.Unforced.CertCell.TailAngularPlane` use these lemmas.

## Motivation

The mode terms of the densities depend on the modes only through the norms of the modes and
of their curls. To see that a mode term is the same at all points of a circle about the axis
and at all base times, one needs the rule for the modes under a rotation and a time shift,
and the fact that the rule does not change these norms. This module supplies both for the
second derivative, and the norm identities for all three orders. It serves the passage from
space-time integrals to forms on the half plane in the cell layer (question `unforced`).

## The idea

A mode is an average over time and over the angle of the components of the field in the
rotated frame. Moving the base point by a rotation `R_ψ` shifts the angular variable by `ψ`
and turns the frame by `ψ`. By periodicity in the angle the shift produces the phase
`e^{i ι₂ ψ}`, and the frame turns the three indices of the mode by the rotation matrix
(`rotTensor`). A shift of the base time by `σ` produces the phase `e^{2πi ι₁ σ}` for a field
of period one. The rotation matrix is orthogonal, so the sum of squares of the entries is
unchanged, for vectors, matrices and tensors with three indices. The curl commutes with the
rotation of the indices.

## Main results

* **all** `Breakdown.CertCell.TailBand.Internal.AngularPlane.modeSecondDeriv_rotation_of`: if
  `H` is integrable on the orbit box of `z`, then `modeSecondDeriv ι H` at the rotated point
  is `e^{i ι₂ ψ}` times `rotTensor ψ` of the mode at the point. The rotation rules
  `AxialRotationHolds` are a hypothesis.
* **all** `Breakdown.CertCell.TailBand.Internal.AngularPlane.modeSecondDeriv_shift`: for `H`
  of period one in time, `modeSecondDeriv ι H σ y` is `e^{2πi ι₁ σ}` times the mode at the
  base time `0`.
* **definition** `Breakdown.CertCell.TailBand.Internal.AngularPlane.rotTensor`: the action of
  the rotation by `ψ` on the three indices of a tensor.
* **general lemma** `Breakdown.CertCell.TailBand.Internal.AngularPlane.modeAverage_rotate`: if
  `I τ φ b = ∑ b', M b b' · J τ (φ + ψ) b'` with `J` periodic in the angle and integrable on
  the box, then `modeAverage ι I b = e^{i ι₂ ψ} ∑ b', M b b' · modeAverage ι J b'`.
* **general lemma** `Breakdown.CertCell.TailBand.Internal.AngularPlane.cnormSq_rotC`,
  `Breakdown.CertCell.TailBand.Internal.AngularPlane.cnormSq_rotCMat` and
  `Breakdown.CertCell.TailBand.Internal.AngularPlane.cnormSq_rotTensor`: the sum of squares
  is invariant under the rotation of one, two or three indices.
* **general lemma** `Breakdown.CertCell.TailBand.Internal.AngularPlane.cnormSq_phase`: it is
  invariant under multiplication by a complex number of modulus one.
* **general lemma** `Breakdown.CertCell.TailBand.Internal.AngularPlane.curlOfGrad_rotCMat` and
  `Breakdown.CertCell.TailBand.Internal.AngularPlane.curlGradOfSecondDeriv_rotTensor`: the
  curl of a rotated matrix is the rotated curl, and the same one order higher.
* **general lemma** `Breakdown.CertCell.TailBand.Internal.AngularPlane.curlOfGrad_phase` and
  `Breakdown.CertCell.TailBand.Internal.AngularPlane.curlGradOfSecondDeriv_phase`: the two
  curls are linear under multiplication by a complex number.

There are 9 further lemmas on the entries of the rotation matrix and on orthogonal
matrices.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveModeRotation` and
`NavierStokes.Unforced.Cert.CoerciveFrequencySeminormTransportModes`, which have the rules
for the modes of the velocity and of the gradient. The results are used in
`NavierStokes.Unforced.CertCell.ModeDensityBridgeLinksParts`,
`NavierStokes.Unforced.CertCell.TailAngularPlane`,
`NavierStokes.Unforced.CertCell.TailSquareModes` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpandLattice`.

## What stays open

Nothing: the lemmas are proved as stated. The rotation rule needs integrability on the orbit
box of the point, which holds for almost every point when the field is locally integrable.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace CertCell

namespace TailBand

namespace Internal.AngularPlane

open Coercive Coercive.Internal.ModeRotation

theorem rot_entry (ψ : ℝ) (i j : Fin 3) :
    axialRot ψ (unitVector j) i =
      ![![Real.cos ψ, -Real.sin ψ, 0], ![Real.sin ψ, Real.cos ψ, 0], ![0, 0, 1]] i j := by
  fin_cases i <;> fin_cases j <;> simp [axialRot, unitVector]

theorem rot_row_orth (ψ : ℝ) (j k : Fin 3) :
    ∑ i : Fin 3, axialRot ψ (unitVector i) j * axialRot ψ (unitVector i) k = if j = k then 1 else 0 := by
  simp only [rot_entry, Fin.sum_univ_three]
  fin_cases j <;> fin_cases k <;> simp <;> nlinarith [Real.sin_sq_add_cos_sq ψ]

theorem alt_rot (ψ : ℝ) (i c a : Fin 3) :
    ∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol i j l * axialRot (-ψ) (unitVector j) c
        * axialRot ψ (unitVector a) l =
      ∑ k : Fin 3, axialRot ψ (unitVector k) i * alternatingSymbol k c a := by
  fin_cases i <;> fin_cases c <;> fin_cases a <;>
    simp [axialRot, unitVector, Fin.sum_univ_three, alternatingSymbol] <;> norm_num <;>
    first | ring1 | linear_combination Real.sin_sq_add_cos_sq ψ | linear_combination -Real.sin_sq_add_cos_sq ψ

theorem cnormSq_orth {β : Type*} [Fintype β] [DecidableEq β] (M : β → β → ℝ)
    (hM : ∀ b b', ∑ a, M a b * M a b' = if b = b' then 1 else 0) (x : β → ℂ) :
    cnormSq (fun a => ∑ b, (M a b : ℂ) * x b) = cnormSq x := by
  have hn : ∀ y : ℂ, ‖y‖ ^ 2 = (y * (starRingEnd ℂ) y).re := fun y => by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  unfold cnormSq
  simp_rw [hn, ← Complex.re_sum]
  congr 1
  simp_rw [map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  have e : ∀ b', ∑ a, (M a b : ℂ) * x b * ((M a b' : ℂ) * (starRingEnd ℂ) (x b')) =
      ((∑ a, M a b * M a b' : ℝ) : ℂ) * (x b * (starRingEnd ℂ) (x b')) := by
    intro b'
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  simp_rw [e, hM]
  rw [Finset.sum_eq_single b (fun b' _ hb' => by rw [ite_eq_right (Ne.symm hb')]; simp) (by simp)]
  simp

/-- The action of the rotation by `ψ` on the three indices of a tensor. -/
def rotTensor (ψ : ℝ) (h : Fin 3 × Fin 3 × Fin 3 → ℂ) : Fin 3 × Fin 3 × Fin 3 → ℂ :=
  fun ijl => ∑ abc : Fin 3 × Fin 3 × Fin 3, ((axialRot ψ (unitVector abc.1) ijl.1
    * axialRot (-ψ) (unitVector ijl.2.1) abc.2.1 * axialRot (-ψ) (unitVector ijl.2.2) abc.2.2 : ℝ) : ℂ) * h abc

/-- A rotation of the angle by `ψ` multiplies a mode average by `e^{i ι₂ ψ}`: `modeAverage ι I b =
e^{i ι₂ ψ} ∑ b', M b b' * modeAverage ι J b'`. The hypotheses are
`I τ φ b = ∑ b', M b b' * J τ (φ + ψ) b'` for all `τ`, `φ`, `b`, with `J` of period `2π` in the
angle and each component of `J` integrable for `boxMeasure`. -/
theorem modeAverage_rotate {β : Type*} [Fintype β] (ι : ℤ × ℤ) (ψ : ℝ) (I J : ℝ → ℝ → β → ℝ)
    (M : β → β → ℝ) (hJp : ∀ τ φ b, J τ (φ + 2 * Real.pi) b = J τ φ b)
    (hJi : ∀ b, Integrable (fun p : ℝ × ℝ => J p.1 p.2 b) boxMeasure)
    (hIJ : ∀ τ φ b, I τ φ b = ∑ b', M b b' * J τ (φ + ψ) b') (b : β) :
    modeAverage ι I b =
      Complex.exp (((ι.2 * ψ : ℝ) : ℂ) * Complex.I) * ∑ b', (M b b' : ℂ) * modeAverage ι J b' := by
  have hq : ∀ τ, Function.Periodic (fun φ => ((∑ b', M b b' * J τ φ b' : ℝ) : ℂ)) (2 * Real.pi) := by
    intro τ φ
    simp only [hJp]
  have e := modeAverage_sum ι (M b) (fun b' τ φ => J τ φ b') hJi
  calc modeAverage ι I b
      = (1 / (2 * Real.pi) : ℂ) * ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          expFactor ι τ φ * (fun φ => ((∑ b', M b b' * J τ φ b' : ℝ) : ℂ)) (φ + ψ) := by
        rw [modeAverage_eq]
        simp only [hIJ]
    _ = (1 / (2 * Real.pi) : ℂ) * ∫ τ in (0 : ℝ)..1, Complex.exp (((ι.2 * ψ : ℝ) : ℂ) * Complex.I) *
          ∫ φ in (0 : ℝ)..(2 * Real.pi), expFactor ι τ φ * ((∑ b', M b b' * J τ φ b' : ℝ) : ℂ) := by
        congr 1
        refine intervalIntegral.integral_congr fun τ _ => ?_
        exact integral_shift ι τ ψ _ (hq τ)
    _ = _ := by
        rw [intervalIntegral.integral_const_mul, e]
        simp only [modeAverage_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b' _ => ?_
        ring

theorem integrable_secondDerivComponent (hRot : AxialRotationHolds)
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {z : ℝ × Space}
    (hz : Integrable (fun p : ℝ × ℝ => H (z.1 + p.1) (axialRot p.2 z.2)) boxMeasure)
    (abc : Fin 3 × Fin 3 × Fin 3) :
    Integrable (fun p : ℝ × ℝ => axialRot (-p.2) (H (z.1 + p.1) (axialRot p.2 z.2)
      (axialRot p.2 (unitVector abc.2.1)) (axialRot p.2 (unitVector abc.2.2))) abc.1) boxMeasure := by
  refine hz.norm.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · have hc : Continuous (fun q : (ℝ × ℝ) × (Space →L[ℝ] Space →L[ℝ] Space) =>
        axialRot (-q.1.2) (q.2 (axialRot q.1.2 (unitVector abc.2.1)) (axialRot q.1.2 (unitVector abc.2.2)))
          abc.1) := by
      unfold axialRot
      fun_prop
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => (p, H (z.1 + p.1) (axialRot p.2 z.2))) boxMeasure :=
      aestronglyMeasurable_id.prodMk hz.1
    have h2 := hc.comp_aestronglyMeasurable hm
    exact h2
  · refine (PiLp.norm_apply_le _ abc.1).trans ?_
    rw [Coercive.norm_axialRot hRot]
    have hu : ∀ (m : Fin 3) (φ : ℝ), ‖axialRot φ (unitVector m)‖ = 1 := by
      intro m φ
      rw [Coercive.norm_axialRot hRot, unitVector, PiLp.norm_single, norm_one]
    calc _ ≤ ‖H (z.1 + p.1) (axialRot p.2 z.2) (axialRot p.2 (unitVector abc.2.1))‖
          * ‖axialRot p.2 (unitVector abc.2.2)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖H (z.1 + p.1) (axialRot p.2 z.2)‖ * ‖axialRot p.2 (unitVector abc.2.1)‖
          * ‖axialRot p.2 (unitVector abc.2.2)‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = _ := by rw [hu, hu, mul_one, mul_one]

theorem coord_sum3 (r : Fin 3 → Fin 3 → ℝ) (Y : Fin 3 → Fin 3 → Space) (a : Fin 3) :
    (∑ b, ∑ c, r b c • Y b c) a = ∑ b, ∑ c, r b c * Y b c a := by
  simp

/-- If `AxialRotationHolds` holds, a rotation of the point by `ψ` multiplies the mode
`modeSecondDeriv ι H` by `e^{i ι₂ ψ}` and turns its three indices. Precisely, if
`(τ, φ) ↦ H (z.1 + τ) (axialRot φ z.2)` is integrable for `boxMeasure`, then
`modeSecondDeriv ι H z.1 (axialRot ψ z.2)` is `e^{i ι₂ ψ}` times
`rotTensor ψ (modeSecondDeriv ι H z.1 z.2)`. -/
theorem modeSecondDeriv_rotation_of (hRot : AxialRotationHolds)
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} (ι : ℤ × ℤ) (ψ : ℝ) {z : ℝ × Space}
    (hz : Integrable (fun p : ℝ × ℝ => H (z.1 + p.1) (axialRot p.2 z.2)) boxMeasure) :
    modeSecondDeriv ι H z.1 (axialRot ψ z.2) =
      fun ijl => Complex.exp (((ι.2 * ψ : ℝ) : ℂ) * Complex.I) * rotTensor ψ (modeSecondDeriv ι H z.1 z.2) ijl := by
  funext ijl
  have key := modeAverage_rotate ι ψ
    (fun τ φ (ijl : Fin 3 × Fin 3 × Fin 3) => axialRot (-φ) (H (z.1 + τ) (axialRot φ (axialRot ψ z.2)) (axialRot φ (unitVector ijl.2.1))
      (axialRot φ (unitVector ijl.2.2))) ijl.1)
    (fun τ φ (abc : Fin 3 × Fin 3 × Fin 3) => axialRot (-φ) (H (z.1 + τ) (axialRot φ z.2) (axialRot φ (unitVector abc.2.1))
      (axialRot φ (unitVector abc.2.2))) abc.1)
    (fun (ijl abc : Fin 3 × Fin 3 × Fin 3) => axialRot ψ (unitVector abc.1) ijl.1
      * axialRot (-ψ) (unitVector ijl.2.1) abc.2.1 * axialRot (-ψ) (unitVector ijl.2.2) abc.2.2) ?_
    (integrable_secondDerivComponent hRot hz) ?_ ijl
  · unfold modeSecondDeriv rotTensor
    beta_reduce at key ⊢
    exact key
  · intro τ φ abc
    simp only [show -(φ + 2 * Real.pi) = -φ - 2 * Real.pi by ring, axialRot_sub_period hRot,
      hRot.2.2.2.1]
  · intro τ φ ijl
    obtain ⟨R, hR⟩ := hRot.1 (-(φ + ψ))
    have hu : ∀ m : Fin 3, axialRot φ (unitVector m) =
        ∑ b : Fin 3, axialRot (-ψ) (unitVector m) b • axialRot (φ + ψ) (unitVector b) := by
      intro m
      rw [← axialRot_eq_sum, ← hRot.2.1]
      congr 1
      ring
    simp only
    rw [← hRot.2.1, axialRot_neg_comp hRot φ ψ, axialRot_apply ψ _ ijl.1, hu, hu, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ← hR]
    simp only [hR, Finset.smul_sum, smul_smul]
    rw [coord_sum3]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    ring

/-- The sum of squares `cnormSq x` does not change when `x` is multiplied by a complex number `c`
with `‖c‖ = 1`. -/
theorem cnormSq_phase {β : Type*} [Fintype β] (c : ℂ) (hc : ‖c‖ = 1) (x : β → ℂ) :
    cnormSq (fun b => c * x b) = cnormSq x := by
  unfold cnormSq
  simp [hc]

theorem cnormSq_rotC (ψ : ℝ) (x : Fin 3 → ℂ) : cnormSq (rotC ψ x) = cnormSq x :=
  cnormSq_orth (fun i j => axialRot ψ (unitVector j) i) (rot_orth ψ) x

theorem cnormSq_rotCMat (ψ : ℝ) (g : Fin 3 × Fin 3 → ℂ) : cnormSq (rotCMat ψ g) = cnormSq g := by
  have e : rotCMat ψ g = fun ij => ∑ ac : Fin 3 × Fin 3,
      ((axialRot ψ (unitVector ac.1) ij.1 * axialRot (-ψ) (unitVector ij.2) ac.2 : ℝ) : ℂ) * g ac := by
    funext ij
    unfold rotCMat
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    push_cast
    ring
  rw [e]
  exact cnormSq_orth _ (sum_kronecker_mul_kronecker_eq_ite (fun i a => axialRot ψ (unitVector a) i)
    (fun j c => axialRot (-ψ) (unitVector j) c) (rot_orth ψ) (rot_row_orth (-ψ))) g

theorem cnormSq_rotTensor (ψ : ℝ) (h : Fin 3 × Fin 3 × Fin 3 → ℂ) : cnormSq (rotTensor ψ h) = cnormSq h := by
  have e : rotTensor ψ h = fun ijl => ∑ abc : Fin 3 × Fin 3 × Fin 3,
      ((axialRot ψ (unitVector abc.1) ijl.1 * (axialRot (-ψ) (unitVector ijl.2.1) abc.2.1
        * axialRot (-ψ) (unitVector ijl.2.2) abc.2.2) : ℝ) : ℂ) * h abc := by
    funext ijl
    unfold rotTensor
    simp only [mul_assoc]
  rw [e]
  have hB : ∀ p q : Fin 3 × Fin 3, ∑ r : Fin 3 × Fin 3,
      axialRot (-ψ) (unitVector r.1) p.1 * axialRot (-ψ) (unitVector r.2) p.2
        * (axialRot (-ψ) (unitVector r.1) q.1 * axialRot (-ψ) (unitVector r.2) q.2) = if p = q then 1 else 0 :=
    sum_kronecker_mul_kronecker_eq_ite (fun j b => axialRot (-ψ) (unitVector j) b) (fun j b => axialRot (-ψ) (unitVector j) b)
      (rot_row_orth (-ψ)) (rot_row_orth (-ψ))
  have hM := sum_kronecker_mul_kronecker_eq_ite (fun i a => axialRot ψ (unitVector a) i)
    (fun (jl bc : Fin 3 × Fin 3) => axialRot (-ψ) (unitVector jl.1) bc.1 * axialRot (-ψ) (unitVector jl.2) bc.2)
    (rot_orth ψ) hB
  exact cnormSq_orth (fun (ijl abc : Fin 3 × Fin 3 × Fin 3) => axialRot ψ (unitVector abc.1) ijl.1
    * (axialRot (-ψ) (unitVector ijl.2.1) abc.2.1 * axialRot (-ψ) (unitVector ijl.2.2) abc.2.2)) hM h

theorem curlOfGrad_phase (c : ℂ) (g : Fin 3 × Fin 3 → ℂ) :
    curlOfGrad (fun ij => c * g ij) = fun i => c * curlOfGrad g i := by
  funext i
  unfold curlOfGrad
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem curlGradOfSecondDeriv_phase (c : ℂ) (h : Fin 3 × Fin 3 × Fin 3 → ℂ) :
    curlGradOfSecondDeriv (fun ijl => c * h ijl) = fun il => c * curlGradOfSecondDeriv h il := by
  funext il
  unfold curlGradOfSecondDeriv
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem curlOfGrad_rotCMat (ψ : ℝ) (g : Fin 3 × Fin 3 → ℂ) :
    curlOfGrad (rotCMat ψ g) = rotC ψ (curlOfGrad g) := by
  funext i
  calc curlOfGrad (rotCMat ψ g) i
      = ∑ a : Fin 3, ∑ c : Fin 3, ((∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol i j l
          * axialRot (-ψ) (unitVector j) c * axialRot ψ (unitVector a) l : ℝ) : ℂ) * g (a, c) := by
        unfold curlOfGrad rotCMat
        push_cast
        simp only [Fin.sum_univ_three]
        ring
    _ = ∑ a : Fin 3, ∑ c : Fin 3, ((∑ k : Fin 3, axialRot ψ (unitVector k) i * alternatingSymbol k c a : ℝ) : ℂ)
          * g (a, c) := by
        simp only [alt_rot]
    _ = rotC ψ (curlOfGrad g) i := by
        unfold rotC curlOfGrad
        push_cast
        simp only [Fin.sum_univ_three]
        ring

theorem curlGradOfSecondDeriv_rotTensor (ψ : ℝ) (h : Fin 3 × Fin 3 × Fin 3 → ℂ) :
    curlGradOfSecondDeriv (rotTensor ψ h) = rotCMat ψ (curlGradOfSecondDeriv h) := by
  funext il
  obtain ⟨i, l⟩ := il
  calc curlGradOfSecondDeriv (rotTensor ψ h) (i, l)
      = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ((∑ j : Fin 3, ∑ m : Fin 3, alternatingSymbol i j m
          * axialRot (-ψ) (unitVector j) c * axialRot ψ (unitVector a) m : ℝ) : ℂ)
          * ((axialRot (-ψ) (unitVector l) b : ℝ) : ℂ) * h (a, b, c) := by
        unfold curlGradOfSecondDeriv rotTensor
        push_cast
        simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
        ring
    _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ((∑ k : Fin 3, axialRot ψ (unitVector k) i
          * alternatingSymbol k c a : ℝ) : ℂ) * ((axialRot (-ψ) (unitVector l) b : ℝ) : ℂ) * h (a, b, c) := by
        simp only [alt_rot]
    _ = rotCMat ψ (curlGradOfSecondDeriv h) (i, l) := by
        unfold rotCMat curlGradOfSecondDeriv
        push_cast
        simp only [Fin.sum_univ_three]
        ring

/-- For `H` of period one in time, `modeSecondDeriv ι H σ y` is `e^{2πi ι₁ σ}` times the mode at the
base time `0`. -/
theorem modeSecondDeriv_shift (ι : ℤ × ℤ) {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hH : IsTimePeriodic H)
    (σ : ℝ) (y : Space) :
    modeSecondDeriv ι H σ y = fun ijl =>
      Complex.exp (((2 * Real.pi * ι.1 * σ : ℝ) : ℂ) * Complex.I) * modeSecondDeriv ι H 0 y ijl := by
  funext ijl
  have h := Coercive.FrequencySeminorm.Internal.modeAverage_shift ι
    (fun t φ (ijl : Fin 3 × Fin 3 × Fin 3) => axialRot (-φ) (H t (axialRot φ y) (axialRot φ (unitVector ijl.2.1))
      (axialRot φ (unitVector ijl.2.2))) ijl.1) (fun t φ b => by simp only [hH t]) σ ijl
  unfold modeSecondDeriv
  simpa only [zero_add] using h

end Internal.AngularPlane

end TailBand

end CertCell

end Breakdown
