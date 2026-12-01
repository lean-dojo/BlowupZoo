/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.FiniteRankStability
public import BoussinesqBlowup.Boundary.Blowup.Physical
public import BoussinesqBlowup.Boundary.Blowup.SmoothData
public import BoussinesqBlowup.Boundary.Stream.FiniteEnergy

/-!
# Finite-time blowup of 2D Boussinesq from the certificate bundle

## Motivation

Do smooth, compactly supported data of finite energy exist whose solution of the 2D Boussinesq
equations in the half-plane blows up in finite time, once the profile specification and the
certificate bundle hold? (step 6 of the outline, blowup; question `bb-steps`)

## The idea

Chen and Hou, Part I, Theorem 1 and the last sentence of Theorems 3 and 4: smooth compactly
supported data with the symmetry (Sym) near the profile develop a singularity in finite time.
The data come from `exists_smooth_data` with `E_in < E_*`. Theorem 4
(`finiteRankStability_of_certificates`) gives a global normalized rescaled solution near the
profile for every regularity order. By uniqueness its slices are smooth
(`contDiffOn_slices_of_forall_admissible`), and its velocities are square integrable
(`IsHalfPlaneStream.memLp_planarStreamVelocity`). The sign of `c̄_ω + 100 E_*`
(`ScalarInequalities.vorticityRate_add_lt`) and a point where the profile vorticity is above
`200 E_*` (`NumericalBounds.profilePoint`) make the physical time finite and the vorticity
unbounded (`finiteTimeBlowup_of_rescaled`).

## Main results

* `finiteTimeBlowup_of_certificates`: `FiniteTimeBlowup` holds (all profiles `P` with
  `FrozenProfile.Spec`, all finite-rank data `D` and budgets `B` with `Certificates P D B`; the
  data and the solution are a construction).

## Relations

The statement `FiniteTimeBlowup` is defined in `Interfaces/Statements.lean` and the bundle
`Certificates` in `Interfaces/Bundle.lean`. The theorem combines `exists_smooth_data`
(`Blowup/SmoothData.lean`), `finiteRankStability_of_certificates`
(`Stability/FiniteRankStability.lean`), `contDiffOn_slices_of_forall_admissible`
(`WellPosedness/Uniqueness.lean`), `IsHalfPlaneStream.memLp_planarStreamVelocity`
(`Stream/FiniteEnergy.lean`) and `finiteTimeBlowup_of_rescaled` (`Blowup/Physical.lean`).

`Outline.lean` proves the headline theorem `blowupFromBounds` from it.

## What stays open

The profile specification `FrozenProfile.Spec` and the bundle `Certificates P D B` are hypotheses:
the velocity estimates and the numerical bounds are not proved here. Of the bundle, this module uses
directly the fields `NumericalBounds.profilePoint` and `ScalarInequalities.vorticityRate_add_lt`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Theorems 1, 3, 4 and Section 5.10.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open MeasureTheory Set Filter
open HalfPlane (lifeSpan)
open scoped ENNReal NNReal ContDiff

set_option linter.missingDocs true

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- **Finite-time blowup of 2D Boussinesq on the half-plane from the certificate bundle**: for a
profile `P` with `FrozenProfile.Spec` and the certificate bundle, there are smooth compactly
supported symmetric data whose classical finite-energy solution of the physical system blows up
in finite time. This is Part I, Theorem 1 as a result conditional on the bundle. Proof: take the
smooth data of `exists_smooth_data`; Theorem 4 gives their global rescaled solution near the
profile for every order of regularity, so its slices are smooth by uniqueness; the velocity is
square integrable; `finiteTimeBlowup_of_rescaled` turns the bounds on the rescaled solution
into blowup in physical time. -/
theorem finiteTimeBlowup_of_certificates (hP : P.Spec) (C : Certificates P D B) :
    FiniteTimeBlowup := by
  have hstar : (0 : ℝ) < energyThreshold := by norm_num [energyThreshold]
  obtain ⟨ω₀, θ₀, hω₀, hθ₀, hω₀c, hθ₀c, hsym, hadm, -, -, -, hE⟩ :=
    exists_smooth_data hP hstar
  have hstab := finiteRankStability_of_certificates hP C
  have hlife : lifeSpan ⊤ = Ici 0 := HalfPlane.lifeSpan_top
  obtain ⟨sol, cl, cω, cθ, hsol, hinit, hnear, -⟩ :=
    hstab 5 (1 / 2) ω₀ θ₀ le_rfl (by norm_num) (by norm_num) (hadm 5 (1 / 2) (by norm_num)) hE
  have hsol' : IsNormalizedRescaledSolutionOn sol cl cω cθ (lifeSpan ⊤) := hlife ▸ hsol
  have hmem : ∀ t ∈ lifeSpan ⊤, 0 ≤ t := fun t ht ↦ ht.1
  have hsmooth := contDiffOn_slices_of_forall_admissible (k₀ := 5) (α₀ := 1 / 2) (by norm_num)
    hsol' hinit (fun t ht ↦ (hnear t (hmem t ht)).1) fun n ↦ by
      obtain ⟨sol', cl', cω', cθ', hsol'', hinit', hnear', -⟩ :=
        hstab (max n 5) (1 / 2) ω₀ θ₀ (le_max_right _ _) (by norm_num) (by norm_num)
          (hadm _ (1 / 2) (by norm_num)) hE
      exact ⟨max n 5, 1 / 2, ⊤, sol', cl', cω', cθ', le_max_left _ _, le_rfl, hlife ▸ hsol'',
        hinit', fun t ht ↦ (hnear' t (hmem t ht)).1⟩
  obtain ⟨x₀, hx₀, hlt⟩ := C.profilePoint
  have hprofile : ENNReal.ofReal (200 * energyThreshold) <
      supNormOn upperHalfPlane P.vorticity := by
    refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff
      ((mul_nonneg (by norm_num) hstar.le).trans_lt hlt)).2 hlt) ?_
    rw [← Real.eNorm_eq_ofReal_abs]
    exact le_iSup₂ (f := fun x (_ : x ∈ upperHalfPlane) ↦ ‖P.vorticity x‖ₑ) x₀ hx₀
  refine finiteTimeBlowup_of_rescaled hω₀ hθ₀ hω₀c hθ₀c hsym hsol hinit
    (fun t ht ↦ (hnear t ht).2.1) (fun t ht ↦ (hnear t ht).2.2)
    (fun t ht ↦ hsmooth t (by rw [hlife]; exact ht)) (fun t ht ↦ ?_)
    C.scalar.vorticityRate_add_lt hprofile
  have hadmt := (hnear t ht).1
  exact IsHalfPlaneStream.memLp_planarStreamVelocity
    (hadmt.vorticity_holder.1.of_le (by norm_num)) hadmt.vorticity_compact
    hadmt.symmetric.vorticity_odd (hsol.stream t ht)

end Boussinesq.BoundaryBlowup
