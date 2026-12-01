/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.Closing
public import EulerBlowup.Boundary.Blowup.Physical
public import EulerBlowup.Boundary.Blowup.InitialData
public import EulerBlowup.Boundary.Stability.SplitConstruction

/-!
# Finite-time blowup of 3D axisymmetric Euler with a solid wall

## Motivation

How does the blowup of the Euler equations in the cylinder (Part I, Theorem 2) follow from the
stability of the truncated profile (Part I, Theorem 5)? This module is the last link: one datum,
its global rescaled solution, and the return to physical time (step 6 of the Euler outline,
question `bb-steps`).

## The idea

Chen and Hou, Part I, Theorem 2, from Theorem 5 (Part I, Section 6.5): smooth data
`ω₀ = χ_ν ω₀'`, `θ₀ = a₀²` near the truncated profile (`exists_smooth_admissibleData`), with `ν`
beyond the point `x_*` of the profile where `|ω̄| > 200 E_*` (`NumericalBounds.profilePoint`), at
a small initial scale `C₀`, have a global normalized rescaled solution near the truncated profile
(`exists_closing_of_certificates`). Since `c_ω ≤ c̄_ω + 100 E_* < 0`, the physical clock
`t(τ) = ∫₀^τ C_ω` converges, and the vorticity at the dilated point `x_*` grows like
`C_ω(τ(t))⁻¹ (|ω̄(x_*)| - 200 E_*)`; the classical axisymmetric solution of the cylinder lifted
from the wall solution blows up at the finite time `T = ∫₀^∞ C_ω`
(`finiteTimeBlowup_of_isGlobalWallSolution`).

The inner energy estimate `BootstrapEstimates` at the exponent `γ₀ = farPairExponent = 10⁻⁸` is
assembled from the comparisons with the Boussinesq estimates (`exists_bootstrapEstimates`). The
split of the closing argument and the continuity of `E_{4,m}` hold for truncation radii above
thresholds that depend on the hypotheses (`exists_closingEstimates`,
`exists_continuousOn_energy`), and the estimates pass to the largest threshold.

## Main results

* `finiteTimeBlowup_of_certificates`: `FiniteTimeBlowup`, the statement of Part I, Theorem 2,
  for **all** profiles `P` with `P.Spec`, finite-rank data `D`, budgets `B` and numbers `bV`
  with the bundle `Certificates P D B` of the Boussinesq hypotheses and the cylinder bounds
  `CylinderCertificates P D bV` (the vorticity budgets of the modes and `c̄_l > 0`), every
  truncation cutoff `χ` and every `ν₂ > 0`. It is an existence statement: the proof produces
  one datum and one solution. No instance of the hypotheses is proved here.

## Relations

The proof puts together `exists_bootstrapEstimates` (`Stability/InnerInputs.lean`),
`exists_closingEstimates` (`Stability/SplitConstruction.lean`), `exists_closing_of_certificates`
(`Stability/Closing.lean`), `exists_smooth_admissibleData` (`InitialData.lean`) and
`finiteTimeBlowup_of_isGlobalWallSolution` (`Physical.lean`). From the hypotheses it takes
`NumericalBounds.profilePoint`, `ScalarInequalities.vorticityRate_add_lt`,
`CylinderCertificates.modeVorticity` and `CylinderCertificates.spatialRate_pos`. The classes
`CylinderCertificates` and `BootstrapEstimates` are defined in
`Stability/NonlinearStability.lean`, the statement `FiniteTimeBlowup` in
`Interfaces/Statements.lean`, and the continuity of the energy is in
`Stability/EnergyRegularity.lean`.

`Euler.BoundaryBlowup.blowupFromBounds` (`Outline.lean`) is this theorem for the cutoff
`stepCutoff` (`Interfaces/TruncationCutoff.lean`) and `ν₂ = 1`. The Boussinesq counterpart is
`Boussinesq.BoundaryBlowup.finiteTimeBlowup_of_certificates`.

## What stays open

The hypotheses are not proved for any profile: the numerical bounds of the Boussinesq theorem and
the two cylinder facts of `CylinderCertificates`. The truncation radius `ν`, the initial scale
`C₀` and the blowup time are not computed.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup PDE.Common
open scoped ENNReal NNReal ContDiff

set_option linter.missingDocs true

/-- **Finite-time blowup of 3D axisymmetric Euler with a solid wall** (Part I, Theorem 2),
conditional on the bundle `Certificates P D B` of the 2D Boussinesq hypotheses and on the
cylinder bounds `CylinderCertificates P D bV` (the vorticity budgets of the modes and
`c̄_l > 0`), for a profile with `P.Spec`, a truncation cutoff `χ` and `ν₂ > 0`: there are smooth
data supported near the wall and a classical axisymmetric solution of the cylinder whose angular
vorticity is unbounded at a finite time.

It is the theorem from which `Euler.BoundaryBlowup.blowupFromBounds` is read off. Proof: for a
truncation radius `ν` beyond the point where `|ω̄| > 200 E_*`, smooth data near the truncated
profile have a global rescaled solution at a small initial scale (the closing argument of
Theorem 5); the vorticity rate stays negative, so physical time is finite, and the solution near
the wall lifts to the cylinder. -/
theorem finiteTimeBlowup_of_certificates {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} (C : Certificates P D B) (hP : P.Spec)
    {bV : D.Mode → ℝ} (CC : CylinderCertificates P D bV)
    {χ : ℝ → ℝ} (hχ : IsTruncationCutoff χ) {ν₂ : ℝ} (hν₂ : 0 < ν₂) : FiniteTimeBlowup := by
  have hcl : 0 < P.spatialRate := CC.spatialRate_pos
  have hγ : farPairExponent ≤ 1 / 32 := by norm_num [farPairExponent, growExponent]
  -- the inner energy estimate and the closing estimates hold for truncation radii above two
  -- thresholds; both pass to the larger one
  obtain ⟨C₁, ν₁, hν₁, HB⟩ :=
    exists_bootstrapEstimates (χ := χ) (ν₂ := ν₂) hP C CC.modeVorticity farPairExponent_pos le_rfl
  obtain ⟨νs, hνs, E⟩ := exists_closingEstimates (χ := χ) (ν₂ := ν₂) hP C
  have hν₁pos : 0 < ν₁ := lt_of_lt_of_le one_pos hν₁
  have hνspos : 0 < νs := lt_of_lt_of_le one_pos hνs
  -- the closing argument: above a third threshold, admissible data at a small scale have global
  -- rescaled solutions near the truncated profile
  obtain ⟨ν₀, hν₀, hclose⟩ := exists_closing_of_certificates C hP CC hχ hν₂
    (hν₁.trans (le_max_left ν₁ νs)) farPairExponent_pos (hγ.trans (by norm_num))
    (HB.mono hν₁pos (le_max_left ν₁ νs)) (E.mono hνspos (le_max_right ν₁ νs))
  -- the truncation radius `ν` lies beyond the point `x` of the profile with `|ω̄(x)| > 200 E_*`
  obtain ⟨x, hx, hxp⟩ := C.profilePoint
  set ν := max ν₀ (‖x‖ + 1) with hνdef
  have hν1 : 1 ≤ ν := by linarith [le_max_left ν₀ (‖x‖ + 1)]
  have hxν : ‖x‖ < ν := by linarith [le_max_right ν₀ (‖x‖ + 1)]
  -- smooth admissible data near the truncated profile, with `θ₀ = a₀²`
  obtain ⟨ω₀, θ₀, a₀, hω₀s, -, ha₀s, hω₀odd, -, ha₀even, hsupp, hsq, hadm, hreach, hE⟩ :=
    exists_smooth_admissibleData hP hcl hχ hν1
  -- a small initial scale `C₀`, and the global solution near the wall of this datum
  obtain ⟨ε, hε, hε32, hε'⟩ := hclose ν (le_max_left _ _) (2 * ν) (by linarith)
  set C₀ := ε / 2 with hC₀def
  have hC₀ : 0 < C₀ := by positivity
  obtain ⟨Q, v, Tp, J, hg, hinitQ, hslices⟩ := hε' 9 (1 / 2) ω₀ θ₀ (by norm_num) (by norm_num)
    (by norm_num) (hadm 9 (1 / 2) (by norm_num)) hreach hE C₀ hC₀ (by linarith)
  have hC₀ν : 64 * C₀ * ν ≤ 1 / 2 := by nlinarith
  have hσ (y : ℝ^2) : C₀⁻¹ • coordinateReflection (0 : Fin 2) y =
      coordinateReflection (0 : Fin 2) (C₀⁻¹ • y) :=
    ((coordinateReflectionLinearIsometryEquiv (0 : Fin 2)).map_smul C₀⁻¹ y).symm
  have hfar {y : ℝ^2} (hy : 1 / 16 ≤ ‖y‖) : 2 * ν ≤ ‖C₀⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hC₀, ← div_eq_inv_mul,
      le_div_iff₀ hC₀]
    nlinarith
  -- back to physical variables: the physical data are the rescaled data dilated by `C₀`; they
  -- are smooth, have the symmetries, and vanish at distance at least `1/16` from the wall point
  refine finiteTimeBlowup_of_isGlobalWallSolution hg hχ hcl.le (by nlinarith)
    C.scalar.vorticityRate_add_lt hx hxν hxp le_rfl hslices
    (ωp := fun y ↦ ω₀ (C₀⁻¹ • y)) (ap := wallPhysicalSwirl C₀ a₀)
    (hω₀s.comp (contDiff_const_smul _))
    (contDiff_const.mul (ha₀s.comp (contDiff_const_smul _)))
    (fun y ↦ by simp only [hσ, hω₀odd])
    (fun y ↦ by simp only [wallPhysicalSwirl, hσ, ha₀even])
    (fun y hy ↦ ⟨(hsupp _ (hfar hy)).1, by
      simp only [wallPhysicalSwirl, (hsupp _ (hfar hy)).2.2, mul_zero]⟩)
    (fun y hy ↦ ⟨(hinitQ y hy).1, (hinitQ y hy).2.trans
      (sq_wallPhysicalSwirl hC₀.le (fun z _ ↦ hsq z) hy)⟩)

end Euler.BoundaryBlowup
