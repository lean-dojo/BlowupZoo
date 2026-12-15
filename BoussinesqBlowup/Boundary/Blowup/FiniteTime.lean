/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.FiniteRankStability
public import BoussinesqBlowup.Boundary.Blowup.InteriorFloor
public import BoussinesqBlowup.Boundary.Blowup.SmoothData
public import BoussinesqBlowup.Boundary.Blowup.InitialEnergyNorm
public import BoussinesqBlowup.Boundary.Stream.FiniteEnergy

/-!
# Finite-time blowup from the certificates for the 2D Boussinesq equations in the upper half-plane

## Motivation

For the inviscid, unforced equations, the vorticity is odd and the temperature even under
horizontal reflection. Does the solution from every smooth, compactly supported datum near the
profile with this symmetry blow up in finite time, nearly
self-similarly, and are there such data, once the profile specification and the certificate
bundle hold? (step 6 of the outline, blowup; question `bb-steps`)

## The idea

Chen and Hou, Part I, Theorem 1 and the last sentence of Theorems 3 and 4: a family of smooth
data with the symmetry (Sym) near the profile develops a singularity in finite time, and the
blowup is stable within the symmetry class. The family of the proof is that of `IsBlowupData`:
smooth, compactly supported, with `E_in < E_*`. It is nonempty by `exists_isBlowupData`. For
every datum
of the family Theorem 4 (`finiteRankStability_of_certificates`) gives a global normalized
rescaled solution near the profile for every regularity order, since the datum is admissible for
every order (`IsBlowupData.isAdmissibleData`). By uniqueness its slices are smooth
(`contDiffOn_slices_of_forall_admissible`), its velocities are square integrable
(`IsHalfPlaneStream.memLp_planarStreamVelocity`), and its stream functions are the Green
potentials of its vorticity (`IsHalfPlaneStream.eqOn_halfSpaceGreenPotential`), so the physical
solution is the only one of the class of the half-plane uniqueness theorem. The sign of
`c̄_ω + 100 E_*`
(`ScalarInequalities.vorticityRate_add_lt`) makes physical time finite. The frozen vorticity
has a nonzero linear jet, whereas the perturbation stays uniformly quadratic on a quadrant
neighborhood. A fixed point there gives the positive rescaled vorticity floor needed for
`blowsUpNearProfile_of_floor`, independently of any prescribed profile amplitude. The printed
closeness in the weighted `C^{1/2}` norm is that of `IsNearProfileData`, `E₃ < δ`:
on smooth data `E₃ ≤ E_in ≤ C E₃`
(`Blowup/InitialEnergyNorm.lean`), so for `δ = E_* / C` these data are data of the family.

## Main results

* `stableBlowupInEnergy_of_certificates`: `StableBlowupInEnergy P`, Part I, Theorem 1 with the
  closeness `E_in < E_*` (all profiles `P` with `FrozenProfile.Spec`, all finite-rank data `D`
  and budgets `B` with `Certificates P D B`; for every datum of the family, and the family is
  nonempty).
* `exists_isNearProfileData`: for every `δ > 0` there are data within `δ` of the profile in `E₃`.
* `StableBlowupInEnergy.stableBlowup`: `StableBlowupInEnergy P` gives `StableBlowup P` (all
  profiles with `FrozenProfile.Spec`).
* `stableBlowup_of_certificates`: `StableBlowup P`, Part I, Theorem 1 as printed, with the
  closeness in the weighted `C^{1/2}` norm `E₃` (the same scope).
* `StableBlowup.finiteTimeBlowup`: `StableBlowup P` gives the existence-only corollary
  `FiniteTimeBlowup` (all profiles).
* `finiteTimeBlowup_of_certificates`: `FiniteTimeBlowup` from the bundle (the same scope as
  `stableBlowup_of_certificates`).

## Relations

The statements `StableBlowup`, `StableBlowupInEnergy` and `FiniteTimeBlowup` are defined in
`Interfaces/Statements.lean` and the bundle `Certificates` in `Interfaces/Bundle.lean`. The
theorem combines `exists_isBlowupData`, `exists_smooth_data` and `IsBlowupData.isAdmissibleData`
(`Blowup/SmoothData.lean`), `exists_energy₄_lt_of_energy₃_lt` and `energy₃_le_energy₄`
(`Blowup/InitialEnergyNorm.lean`),
`finiteRankStability_of_certificates` (`Stability/FiniteRankStability.lean`),
`contDiffOn_slices_of_forall_admissible` (`WellPosedness/Uniqueness.lean`),
`IsHalfPlaneStream.memLp_planarStreamVelocity` (`Stream/FiniteEnergy.lean`) and
`blowsUpNearProfile_of_floor` (`Blowup/Physical.lean`).

`Outline.lean` proves the headline theorem `blowupFromBounds` from it.

## What stays open

The profile specification `FrozenProfile.Spec` and the bundle `Certificates P D B` are hypotheses:
the velocity estimates and the numerical bounds are not proved here. The sign condition is
`ScalarInequalities.vorticityRate_add_lt`; the positive vorticity floor follows from the wall jet.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Theorems 1, 3, 4 and Section 5.10.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter
open HalfPlane (lifeSpan)
open scoped ENNReal NNReal ContDiff

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- **Part I, Theorem 1 from the certificate bundle, with the closeness in `E_in`**: for a profile
`P` with `FrozenProfile.Spec` and the certificate bundle, the solution from every smooth compactly
supported datum with the symmetry (Sym) and `E_in < E_*` blows up in finite time, nearly
self-similarly, and such data exist (`StableBlowupInEnergy P`). Proof: the family is nonempty by
`exists_isBlowupData`. For a datum of the family, Theorem 4 gives its global rescaled solution
near the profile for every order of regularity, so its slices are smooth by uniqueness; the
velocity is square integrable and the stream function is the Green potential of the vorticity;
`blowsUpNearProfile_of_floor` turns the bounds on the rescaled solution into blowup in
physical time near the profile, by the only solution of its class. -/
theorem stableBlowupInEnergy_of_certificates (hP : P.Spec) (C : Certificates P D B) :
    StableBlowupInEnergy P := by
  have hstab := finiteRankStability_of_certificates hP C
  have hlife : lifeSpan ⊤ = Ici 0 := HalfPlane.lifeSpan_top
  have hmem : ∀ t ∈ lifeSpan ⊤, 0 ≤ t := fun t ht ↦ ht.1
  refine ⟨exists_isBlowupData hP, fun ω₀ θ₀ hd ↦ ?_⟩
  obtain ⟨sol, cl, cω, cθ, hsol, hinit, -, hnear, part, split, -, energy⟩ :=
    hstab 5 (1 / 2) ω₀ θ₀ le_rfl (by norm_num) (by norm_num) (hd.isAdmissibleData 5 (by norm_num))
      hd.energy_lt
  have hsol' : IsNormalizedRescaledSolutionOn sol cl cω cθ (lifeSpan ⊤) := hlife ▸ hsol
  have hsmooth := contDiffOn_slices_of_forall_admissible (k₀ := 5) (α₀ := 1 / 2) (by norm_num)
    hsol' hinit (fun t ht ↦ (hnear t (hmem t ht)).1) fun n ↦ by
      obtain ⟨sol', cl', cω', cθ', hsol'', hinit', -, hnear', -⟩ :=
        hstab (max n 5) (1 / 2) ω₀ θ₀ (le_max_right _ _) (by norm_num) (by norm_num)
          (hd.isAdmissibleData _ (by norm_num)) hd.energy_lt
      exact ⟨max n 5, 1 / 2, ⊤, sol', cl', cω', cθ', le_max_left _ _, le_rfl, hlife ▸ hsol'',
        hinit', fun t ht ↦ (hnear' t (hmem t ht)).1⟩
  refine blowsUpNearProfile_of_floor hd.vorticity_smooth.continuous hd.vorticity_compact hsol
    hinit (fun t ht ↦ (hnear t ht).2.1) (fun t ht ↦ (hnear t ht).2.2)
    (fun t ht ↦ hsmooth t (by rw [hlife]; exact ht)) (fun t ht ↦ ?_) (fun t ht x hx ↦ ?_)
    C.scalar.vorticityRate_add_lt
    (split.hasVorticityFloor hP C (fun t ht ↦ (hnear t ht).2.2) energy)
  · have hadmt := (hnear t ht).1
    exact IsHalfPlaneStream.memLp_planarStreamVelocity
      (hadmt.vorticity_holder.1.of_le (by norm_num)) hadmt.vorticity_compact
      hadmt.symmetric.vorticity_odd (hsol.stream t ht)
  · have hadmt := (hnear t ht).1
    exact (hsol.stream t ht).eqOn_halfSpaceGreenPotential
      (hadmt.vorticity_holder.1.of_le (by norm_num)) hadmt.vorticity_compact
      hadmt.symmetric.vorticity_odd hx

/-- The data of Part I, Theorem 1 within `δ > 0` of the profile in the weighted `C^{1/2}` norm
`E₃` exist: `exists_smooth_data` with the budget `δ`, since `E₃ ≤ E_in` (`energy₃_le_energy₄`). -/
theorem exists_isNearProfileData (hP : P.Spec) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ω₀ θ₀ : ℝ^2 → ℝ, IsNearProfileData P δ ω₀ θ₀ := by
  obtain ⟨ω₀, θ₀, hω₀, hθ₀, hω₀c, hθ₀c, hsym, -, -, -, -, hE⟩ := exists_smooth_data hP hδ
  exact ⟨ω₀, θ₀, hω₀, hθ₀, hω₀c, hθ₀c, hsym, (energy₃_le_energy₄ _).trans_lt hE⟩

/-- **Theorem 1 in `E_in` gives Theorem 1 in the weighted `C^{1/2}` norm `E₃`**, for a profile
with `FrozenProfile.Spec`. Proof: there is `δ > 0` such that `E₃ < δ` gives `E_in < E_*` on
smooth data (`exists_energy₄_lt_of_energy₃_lt`), so every datum within `δ` of the profile in `E₃`
is a datum of `StableBlowupInEnergy`; the data within `δ` exist by `exists_isNearProfileData`. -/
theorem StableBlowupInEnergy.stableBlowup (hP : P.Spec) (h : StableBlowupInEnergy P) :
    StableBlowup P := by
  obtain ⟨δ, hδ, hlt⟩ := exists_energy₄_lt_of_energy₃_lt hP
  refine ⟨δ, hδ, exists_isNearProfileData hP hδ, fun ω₀ θ₀ hd ↦ h.2 ω₀ θ₀ ?_⟩
  exact ⟨hd.vorticity_smooth, hd.temperature_smooth, hd.vorticity_compact,
    hd.temperature_compact, hd.symmetric,
    hlt ω₀ θ₀ hd.vorticity_smooth hd.temperature_smooth hd.norm_lt⟩

/-- **Part I, Theorem 1 from the certificate bundle**: for a profile `P` with `FrozenProfile.Spec`
and the certificate bundle, there is `δ > 0` such that the solution from every smooth compactly
supported datum with the symmetry (Sym) within `δ` of the profile in the weighted `C^{1/2}` norm
`E₃` blows up in finite time, nearly self-similarly, and such data exist (`StableBlowup P`).
Proof: `stableBlowupInEnergy_of_certificates` and `StableBlowupInEnergy.stableBlowup`. -/
theorem stableBlowup_of_certificates (hP : P.Spec) (C : Certificates P D B) : StableBlowup P :=
  (stableBlowupInEnergy_of_certificates hP C).stableBlowup hP

/-- Part I, Theorem 1 gives its existence-only corollary: a datum of the family exists, and its
solution blows up (`FiniteTimeBlowup`). -/
theorem StableBlowup.finiteTimeBlowup (h : StableBlowup P) : FiniteTimeBlowup := by
  obtain ⟨_, -, ⟨ω₀, θ₀, hd⟩, hall⟩ := h
  obtain ⟨T, hT, sol, hsol, hinit, -, hfinite, htendsto, -⟩ := hall ω₀ θ₀ hd
  exact ⟨ω₀, θ₀, hd.vorticity_smooth, hd.temperature_smooth, hd.vorticity_compact,
    hd.temperature_compact, hd.symmetric, T, hT, sol, hsol.classical, hinit, hfinite, htendsto⟩

/-- **Finite-time blowup from one datum for the inviscid, unforced 2D Boussinesq equations in the
upper half-plane**: for a profile `P` with `FrozenProfile.Spec` and the certificate bundle, there
are smooth compactly supported data, with horizontally odd vorticity and even temperature,
whose classical finite-energy solution
blows up in finite time. Proof: `stableBlowup_of_certificates` and
`StableBlowup.finiteTimeBlowup`. -/
theorem finiteTimeBlowup_of_certificates (hP : P.Spec) (C : Certificates P D B) :
    FiniteTimeBlowup :=
  (stableBlowup_of_certificates hP C).finiteTimeBlowup

end Boussinesq.BoundaryBlowup
