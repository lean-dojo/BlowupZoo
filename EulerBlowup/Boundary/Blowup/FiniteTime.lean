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
# Finite-time blowup in a periodic cylinder with a solid wall

## Motivation

For the inviscid, unforced 3D axisymmetric Euler equations with even swirl and odd angular
vorticity under axial reflection initially, how does finite-time blowup (Part I, Theorem 2) follow
from the stability of the truncated profile (Part I, Theorem 5)?
This module is the last link: the class of data of Theorem 5, the global rescaled solution of each
datum, and the return to physical time (step 6 of the Euler outline, question `bb-steps`).

## The idea

Chen and Hou, Part I, Theorem 2, from Theorem 5 (Part I, Section 6.5): smooth data
`(ω₀, θ₀ = a₀²)` of the class `IsCylinderBlowupData` (the data of Theorem 5 with a smooth `a₀`),
at an initial scale `C₀` below the threshold of the support
size, have a global normalized rescaled solution near the truncated profile
(`exists_closing_of_certificates`). Since `c_ω ≤ c̄_ω + 100 E_* < 0`, the physical clock
`t(τ) = ∫₀^τ C_ω` converges, and at one interior point the rescaled vorticity stays above a positive
amplitude in absolute value. The physical vorticity grows at least as fast as this amplitude
times `C_ω(τ(t))⁻¹`; the classical axisymmetric solution of the cylinder lifted
from the wall solution blows up at the finite time `T = ∫₀^∞ C_ω`
(`blowsUpInCylinder_of_isGlobalWallSolution`). The class is not empty: the smooth data near the
truncated profile of `exists_smooth_admissibleData` belong to it.

The inner energy estimate `BootstrapEstimates` at the exponent `γ₀ = farPairExponent = 10⁻⁸` is
assembled from the comparisons with the Boussinesq estimates (`exists_bootstrapEstimates`). The
split of the closing argument and the continuity of `E_{4,m}` hold for truncation radii above
thresholds that depend on the hypotheses (`exists_closingEstimates`,
`exists_continuousOn_energy`), and the estimates pass to the largest threshold.

## Main results

* `exists_blowupRadius_of_certificates`: for every truncation cutoff, one radius `ν > 1` at which
  the truncated profile is stable (`StabilityAt`), the class of data is not empty and every datum
  of it at a small initial scale blows up in the cylinder, under the hypotheses below.
* `stability_of_certificates`: `Stability P`, Part I, Theorem 5 as printed, with its last
  sentence: the blowing-up smooth data of the class at the radius of the stability.
* `stableCylinderBlowup_of_certificates`: `StableCylinderBlowup P`, Part I, Theorem 2 for the
  data of Theorem 5, for **all** profiles `P` with `P.Spec`, finite-rank data `D` and budgets
  `B` with the bundle `Certificates P D B` of the Boussinesq hypotheses and the cylinder bound
  `CylinderCertificates P` (`c̄_l > 0`), and every `ν₂ > 0`: for every cutoff the class of data is
  not empty and **every** datum of it at a small initial scale blows up in the cylinder. No instance
  of the hypotheses is proved here.
* `StableCylinderBlowup.finiteTimeBlowup`: `StableCylinderBlowup P` gives the one-datum form
  `FiniteTimeBlowup` for every truncation cutoff.
* `finiteTimeBlowup_of_certificates`: `FiniteTimeBlowup` (one blowup) under the same hypotheses
  and a truncation cutoff, read off from it.
* `IsCylinderBlowupData.isAdmissibleData`: the data of the class are admissible data of
  `StabilityAt`, of every Hölder class.
* `BlowsUpInCylinder.finiteTimeBlowup`: blowup in the cylinder gives `FiniteTimeBlowup`.

## Relations

The proof puts together `exists_bootstrapEstimates` (`Stability/InnerInputs.lean`),
`exists_closingEstimates` (`Stability/SplitConstruction.lean`), `exists_closing_of_certificates`
and `exists_stabilityAt_of_certificates` (`Stability/Closing.lean`),
`exists_smooth_admissibleData` (`InitialData.lean`) and
`blowsUpInCylinder_of_isGlobalWallSolution` (`Physical.lean`). From the hypotheses it takes
`ScalarInequalities.vorticityRate_add_lt` and
`CylinderCertificates.spatialRate_pos`. The classes
`CylinderCertificates` and `BootstrapEstimates` are defined in
`Stability/NonlinearStability.lean`, the statements `Stability`, `StableCylinderBlowup` and
`FiniteTimeBlowup` in `Interfaces/Statements.lean`, and the continuity of the energy is in
`Stability/EnergyRegularity.lean`.

`Euler.BoundaryBlowup.stabilityFromBounds` and `Euler.BoundaryBlowup.blowupFromBounds`
(`Outline.lean`) are `stability_of_certificates` and `stableCylinderBlowup_of_certificates` for
`ν₂ = 1`. The Boussinesq counterpart is
`Boussinesq.BoundaryBlowup.finiteTimeBlowup_of_certificates`.

## What stays open

The hypotheses are not proved for any profile: the numerical bounds of the Boussinesq theorem and
the cylinder fact `c̄_l > 0` of `CylinderCertificates`. The truncation radius `ν`, the initial scale
`C₀` and the blowup time are not computed.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup PDE.Common
open scoped ENNReal NNReal ContDiff

set_option linter.missingDocs true

/-- A datum of `IsCylinderBlowupData` is admissible data of `StabilityAt` with `θ₀ = a₀²`, of every
Hölder class `C^{k,α}`, `α ≤ 1`: smooth functions with compact support are of every class. -/
theorem IsCylinderBlowupData.isAdmissibleData {P : FrozenProfile} {χ : ℝ → ℝ} {ν S₀ : ℝ}
    {ω₀ a₀ : ℝ^2 → ℝ} (h : IsCylinderBlowupData P χ ν S₀ ω₀ a₀) (k : ℕ) {α : ℝ≥0}
    (hα : α ≤ 1) : IsAdmissibleData ν S₀ k α ω₀ (fun x ↦ a₀ x ^ 2) := by
  have hcpt : ∀ f : ℝ^2 → ℝ, (∀ x : ℝ^2, S₀ ≤ ‖x‖ → f x = 0) → HasCompactSupport f :=
    fun f hf ↦ HasCompactSupport.intro (isCompact_closedBall (0 : ℝ^2) S₀) fun x hx ↦
      hf x (le_of_lt (by simpa [mem_closedBall_zero_iff] using hx))
  exact
    { vorticity_holder := isHolderClass_of_hasCompactSupport h.vorticity_smooth
        (hcpt ω₀ fun x hx ↦ (h.support.2 x hx).1) k hα
      temperature_holder := isHolderClass_of_hasCompactSupport (h.momentum_smooth.pow 2)
        (hcpt _ fun x hx ↦ by simp [(h.support.2 x hx).2]) (k + 1) hα
      vorticity_odd := fun x _ ↦ h.vorticity_odd x
      temperature_even := fun x _ ↦ by simp only [h.momentum_even]
      support := ⟨h.support.1, fun x _ hx ↦
        ⟨(h.support.2 x hx).1, by simp [(h.support.2 x hx).2]⟩⟩
      temperature_axis := h.temperature_axis }

/-- Blowup in the cylinder gives `FiniteTimeBlowup`: forget the finite energy and the rescaled
description. -/
theorem BlowsUpInCylinder.finiteTimeBlowup {P : FrozenProfile} {χ : ℝ → ℝ} {ν C₀ : ℝ}
    {ω₀ a₀ : ℝ^2 → ℝ} (h : BlowsUpInCylinder P χ ν C₀ ω₀ a₀) : FiniteTimeBlowup := by
  obtain ⟨u₀, ω₀', hu, hω, he, ho, hp, hs, -, T, hT, F, hF, hi, -, ht, hcs, hao, hun, -⟩ := h
  exact ⟨u₀, ω₀', hu, hω, he, ho, hp, fun p hz hfar ↦ hs p hz (by linarith), T, hT, F, hF, hi, ht,
    hcs, hao, hun⟩

/-- **Part I, Theorems 5 and 2 at one truncation radius**, conditional on the bundle
`Certificates P D B` of the 2D Boussinesq hypotheses and on the cylinder bound
`CylinderCertificates P` (`c̄_l > 0`), for a profile with `P.Spec`, a truncation cutoff `χ` and
`ν₂ > 0`: there is `ν > 1` at which the truncated
profile is stable (`StabilityAt P χ ν`), the class `IsCylinderBlowupData` is not empty, and for
every support size `S₀ ≥ ν` every datum of the class at a small enough initial scale blows up in
the cylinder at a finite time, with finite energy, and stays near the truncated profile in the
rescaled variables.

Proof: `ν` lies beyond the threshold of `exists_stabilityAt_of_certificates`, and beyond the
thresholds of the closing argument; the class is
not empty by `exists_smooth_admissibleData` (support size `2ν`); for `S₀ ≥ ν` the threshold `ε`
is that of the closing argument (`exists_closing_of_certificates`), which gives a global rescaled
solution of every datum (`IsCylinderBlowupData.isAdmissibleData`) at every `C₀ < ε`;
`C₀ ν ≤ 1/16` since `32 ε S₀ ≤ 1`, and the physical data, the rescaled data dilated by `C₀`,
vanish at distance `1/16` from the wall point, so `blowsUpInCylinder_of_isGlobalWallSolution`
applies. -/
theorem exists_blowupRadius_of_certificates {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} (C : Certificates P D B) (hP : P.Spec)
    (CC : CylinderCertificates P) {χ : ℝ → ℝ} (hχ : IsTruncationCutoff χ)
    {ν₂ : ℝ} (hν₂ : 0 < ν₂) :
    ∃ ν : ℝ, 1 < ν ∧ StabilityAt P χ ν ∧
      (∃ (S₀ : ℝ) (ω₀ a₀ : ℝ^2 → ℝ), IsCylinderBlowupData P χ ν S₀ ω₀ a₀) ∧
      ∀ S₀ : ℝ, ν ≤ S₀ → ∃ ε : ℝ, 0 < ε ∧
        ∀ ω₀ a₀ : ℝ^2 → ℝ, IsCylinderBlowupData P χ ν S₀ ω₀ a₀ → ∀ C₀ : ℝ, 0 < C₀ → C₀ < ε →
          BlowsUpInCylinder P χ ν C₀ ω₀ a₀ := by
  have hcl : 0 < P.spatialRate := CC.spatialRate_pos
  have hγ : farPairExponent ≤ 1 / 32 := by norm_num [farPairExponent, growExponent]
  -- the inner energy estimate and the closing estimates hold for truncation radii above two
  -- thresholds; both pass to the larger one
  obtain ⟨C₁, ν₁, hν₁, HB⟩ :=
    exists_bootstrapEstimates (χ := χ) (ν₂ := ν₂) hP C farPairExponent_pos le_rfl
  obtain ⟨νs, hνs, E⟩ := exists_closingEstimates (χ := χ) (ν₂ := ν₂) hP C
  have hν₁pos : 0 < ν₁ := lt_of_lt_of_le one_pos hν₁
  have hνspos : 0 < νs := lt_of_lt_of_le one_pos hνs
  -- the closing argument: above a third threshold, admissible data at a small scale have global
  -- rescaled solutions near the truncated profile
  obtain ⟨ν₀, hν₀, hclose⟩ := exists_closing_of_certificates C hP CC hχ hν₂
    (hν₁.trans (le_max_left ν₁ νs)) farPairExponent_pos (hγ.trans (by norm_num))
    (HB.mono hν₁pos (le_max_left ν₁ νs)) (E.mono hνspos (le_max_right ν₁ νs))
  -- the stability of Theorem 5 above a fourth threshold
  obtain ⟨ν₃, -, hstab⟩ := exists_stabilityAt_of_certificates C hP CC hχ hν₂
  set ν := max ν₀ ν₃ with hνdef
  have hν₀ν : ν₀ ≤ ν := le_max_left _ _
  have hν₃ν : ν₃ ≤ ν := le_max_right _ _
  have hν1 : 1 < ν := by linarith
  refine ⟨ν, hν1, hstab ν hν₃ν, ?_, fun S₀ hS₀ ↦ ?_⟩
  · -- the class is not empty: smooth admissible data near the truncated profile, `θ₀ = a₀²`
    obtain ⟨ω₀, θ₀, a₀, hω₀s, -, ha₀s, hω₀odd, -, ha₀even, hsupp, hsq, hadm, hreach, hE⟩ :=
      exists_smooth_admissibleData hP hcl hχ hν1.le
    obtain rfl : θ₀ = fun x ↦ a₀ x ^ 2 := funext hsq
    exact ⟨2 * ν, ω₀, a₀,
      { vorticity_smooth := hω₀s
        momentum_smooth := ha₀s
        vorticity_odd := hω₀odd
        momentum_even := ha₀even
        support := ⟨by linarith, fun x hx ↦ ⟨(hsupp x hx).1, (hsupp x hx).2.2⟩⟩
        temperature_axis := (hadm 0 0 zero_le_one).temperature_axis
        reach := fun r hr hrν ↦ by
          obtain ⟨y, hy1, hyr, hy⟩ := hreach r hr hrν
          exact ⟨y, hy1, hyr, hy.imp_right fun h ha ↦ h (by simp [ha])⟩
        energy_lt := hE }⟩
  · -- the threshold of the initial scale for the support size `S₀`
    obtain ⟨ε, hε, hε32, hε'⟩ := hclose ν hν₀ν S₀ hS₀
    refine ⟨ε, hε, fun ω₀ a₀ hd C₀ hC₀ hC₀ε ↦ ?_⟩
    have hS₀pos : 0 < S₀ := by linarith
    -- the global solution near the wall of this datum
    obtain ⟨Q, v, Tp, J, hg, hinitQ, hslices, observation⟩ := hε' 9 (1 / 2) ω₀ (fun x ↦ a₀ x ^ 2)
      (by norm_num) (by norm_num) (by norm_num) (hd.isAdmissibleData 9 (by norm_num))
      (fun r hr hrν ↦ by
        obtain ⟨y, hy1, hyr, hy⟩ := hd.reach r hr hrν
        exact ⟨y, hy1, hyr, hy.imp_right fun h ↦ pow_ne_zero 2 h⟩)
      hd.energy_lt C₀ hC₀ hC₀ε
    obtain ⟨x, hx, hxν, κ, positive, floor⟩ := observation C
    have hCS : C₀ * S₀ ≤ 1 / 32 := by
      have := mul_le_mul_of_nonneg_right hC₀ε.le hS₀pos.le
      linarith
    have hC₀ν : C₀ * ν ≤ 1 / 16 := by
      have := mul_le_mul_of_nonneg_left hS₀ hC₀.le
      linarith
    have hσ (y : ℝ^2) : C₀⁻¹ • coordinateReflection (0 : Fin 2) y =
        coordinateReflection (0 : Fin 2) (C₀⁻¹ • y) :=
      ((coordinateReflectionLinearIsometryEquiv (0 : Fin 2)).map_smul C₀⁻¹ y).symm
    have hfar {y : ℝ^2} (hy : 1 / 16 ≤ ‖y‖) : S₀ ≤ ‖C₀⁻¹ • y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hC₀, ← div_eq_inv_mul,
        le_div_iff₀ hC₀, mul_comm]
      linarith
    -- back to physical variables: the physical data are the rescaled data dilated by `C₀`; they
    -- are smooth, have the symmetries, and vanish at distance at least `1/16` from the wall point
    exact blowsUpInCylinder_of_isGlobalWallSolution hg hP hχ hcl.le hC₀ν
      C.scalar.vorticityRate_add_lt hx hxν positive floor le_rfl hslices
      (ωp := fun y ↦ ω₀ (C₀⁻¹ • y)) (ap := wallPhysicalSwirl C₀ a₀)
      (hd.vorticity_smooth.comp (contDiff_const_smul _))
      (contDiff_const.mul (hd.momentum_smooth.comp (contDiff_const_smul _)))
      (fun y ↦ by simp only [hσ, hd.vorticity_odd])
      (fun y ↦ by simp only [wallPhysicalSwirl, hσ, hd.momentum_even])
      (fun y hy ↦ ⟨(hd.support.2 _ (hfar hy)).1, by
        simp only [wallPhysicalSwirl, (hd.support.2 _ (hfar hy)).2, mul_zero]⟩)
      (fun y hy ↦ ⟨(hinitQ y hy).1, (hinitQ y hy).2.trans
        (sq_wallPhysicalSwirl hC₀.le (fun z _ ↦ rfl) hy)⟩)
      (fun y ↦ by simp only [wallPhysicalSwirl, inv_smul_smul₀ hC₀.ne'])
      (fun y ↦ by simp only [inv_smul_smul₀ hC₀.ne'])

/-- **Part I, Theorem 5** (`Stability`), conditional on the bundle `Certificates P D B` of the 2D
Boussinesq hypotheses and the cylinder bound `CylinderCertificates P` (`c̄_l > 0`), for a
profile with `P.Spec` and every `ν₂ > 0`: for every truncation cutoff `χ` there
is `ν > 1` at which the truncated profile is nonlinearly stable for the rescaled Euler system near
the wall, and, the last sentence of the theorem, smooth data of the class that blow up in the
cylinder with finite energy at every small initial scale. `stabilityFromBounds` is this statement
at `ν₂ = 1`. Proof: `exists_blowupRadius_of_certificates`, with the support size of a datum of the
class. -/
theorem stability_of_certificates {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}
    (C : Certificates P D B) (hP : P.Spec) (CC : CylinderCertificates P) {ν₂ : ℝ}
    (hν₂ : 0 < ν₂) : Stability P := by
  intro χ hχ
  obtain ⟨ν, hν, hstab, ⟨S₀, ω₀, a₀, hd⟩, hall⟩ :=
    exists_blowupRadius_of_certificates C hP CC hχ hν₂
  obtain ⟨ε, hε, hε'⟩ := hall S₀ hd.support.1
  exact ⟨ν, hν, hstab, S₀, ω₀, a₀, hd, ε, hε, hε' ω₀ a₀ hd⟩

/-- **Nearly self-similar blowup in the periodic cylinder** (Part I, Theorem 2,
for the data of Theorem 5), conditional on the bundle `Certificates P D B` of the 2D Boussinesq
hypotheses and on the cylinder bound `CylinderCertificates P` (`c̄_l > 0`), for a profile with
`P.Spec` and `ν₂ > 0`: `StableCylinderBlowup P`. For
every truncation cutoff there is `ν > 1`, the class `IsCylinderBlowupData` is not empty, and for
every support bound `S₀ ≥ ν` every datum of the class at a small enough initial scale blows up in
the cylinder at a finite time, with finite energy, and stays near the truncated profile in the
rescaled variables. It is the theorem from which `Euler.BoundaryBlowup.blowupFromBounds` is read
off. Proof: `exists_blowupRadius_of_certificates`, without the stability. -/
theorem stableCylinderBlowup_of_certificates {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} (C : Certificates P D B) (hP : P.Spec)
    (CC : CylinderCertificates P) {ν₂ : ℝ} (hν₂ : 0 < ν₂) :
    StableCylinderBlowup P := fun _ hχ ↦
  (exists_blowupRadius_of_certificates C hP CC hχ hν₂).imp fun _ h ↦ ⟨h.1, h.2.2⟩

/-- Part I, Theorem 2 for the data of Theorem 5 gives its one-datum form: for a truncation
cutoff `χ`, a datum of the class exists, and at half the threshold of its support size it blows
up (`FiniteTimeBlowup`). -/
theorem StableCylinderBlowup.finiteTimeBlowup {P : FrozenProfile} (h : StableCylinderBlowup P)
    {χ : ℝ → ℝ} (hχ : IsTruncationCutoff χ) : FiniteTimeBlowup := by
  obtain ⟨ν, -, ⟨S₀, ω₀, a₀, hd⟩, hall⟩ := h χ hχ
  obtain ⟨ε, hε, hε'⟩ := hall S₀ hd.support.1
  exact (hε' ω₀ a₀ hd (ε / 2) (by positivity) (by linarith)).finiteTimeBlowup

/-- **Finite-time blowup in the periodic cylinder** (Part I, Theorem 2, the
existence of one blowup), conditional on `Certificates P D B` and `CylinderCertificates P`,
for a profile with `P.Spec`, a truncation cutoff `χ` and `ν₂ > 0`: there are smooth data
supported near the wall and a classical axisymmetric solution of the cylinder whose angular
vorticity is unbounded at a finite time. Proof: `stableCylinderBlowup_of_certificates` and
`StableCylinderBlowup.finiteTimeBlowup`. -/
theorem finiteTimeBlowup_of_certificates {P : FrozenProfile} {D : FiniteRankData}
    {B : Budgets D} (C : Certificates P D B) (hP : P.Spec) (CC : CylinderCertificates P)
    {χ : ℝ → ℝ} (hχ : IsTruncationCutoff χ) {ν₂ : ℝ} (hν₂ : 0 < ν₂) : FiniteTimeBlowup :=
  (stableCylinderBlowup_of_certificates C hP CC hν₂).finiteTimeBlowup hχ

end Euler.BoundaryBlowup
