/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Unforced.Solution
import NavierStokes.Unforced.Clay
import Questions.NavierStokes

/-!
# The Navier–Stokes blowup without a force, conditional on a certificate: the proof in outline

## Motivation

Can the force of the level-7 blowup be removed (question `unforced` of the site, from Hou's second
question `force`)? Alpöge and Buckmaster claim that the Navier–Stokes equations without a force
blow up. Their Lean package proves that a certificate implies the breakdown of smooth solutions;
the certificate of the paper is not released, and Lean has none. This module says in one place
what Lean proves and from what: it states the implications between the hypotheses of the package,
from the weakest data to the conclusions, and names the theorem of each step.

## The idea

A blowup that is self-similar up to a period is described by a profile: a solution `W(s, y)` of
the Navier–Stokes equations in the variables `y = x / √(T - t)`, `s = -log (T - t)`, which
returns to itself after a time `P`, up to a fixed isometry of space. The hypotheses form a chain,
and every arrow of it is a theorem of Lean:

1. **Cell system.** Finitely many functions and numbers on a mesh of cells, with fifteen
   conditions (`Breakdown.CellLayerSystem.CellSystemCondition`). None of them is an estimate for
   all perturbations: in summary they are inequalities between numbers, comparisons of matrices,
   identities between polynomials, bounds at every point of a set, bounds for integrals of the
   given functions, and regularity and bookkeeping conditions. They give an
   extended certificate: the certificate data of the cell layer, with a suitable decay constant
   (`extendedCertificate_of_cellSystem`).
2. **Certificate.** An approximate profile for each parameter of a set of parameters (a box in
   the first form), with weights, auxiliary fields and constants, and the conditions that make a
   fixed point argument work: a coercive estimate for the equations linearized at the approximate
   profile (in the extended form, at a model profile near it), bounds on the amount by which the
   approximate profile fails to solve the equations, and smallness conditions
   (`Breakdown.CertificateHypothesis`, an earlier form, and
   `Breakdown.ExtendedCertificateHypothesis`, the form that the authors relate to the
   certificate of the paper; they compared the two by reading). A certificate gives a weak
   profile (`Breakdown.certificate_orbit`, `Breakdown.extended_certificate_orbit`). The proof
   finds it near the approximate profile; the statements do not record the distance.
3. **Weak profile.** A nonzero weak solution of the profile equations with the integrability of
   the energy class (`Breakdown.WeakPeriodicSimilarityProfileExists`). If a weak profile exists,
   then a profile exists (`profile_of_weakProfile`). The proof shows that the weak solution is
   smooth and decays, but the statement is an implication between two existence statements and
   does not say that the two fields are the same.
4. **Profile.** A nonzero smooth solution with decay
   (`Breakdown.PeriodicSimilarityProfileExists`). In a Hilbert space of divergence-free fields
   with square integrable gradient the profile is a periodic orbit of the flow in self-similar
   variables. Near it there is a solution from smooth, compactly supported data that converges to
   the orbit in self-similar variables as the time tends to one. It is smooth before time one,
   and a global smooth solution of bounded energy from the same data would agree with it there.
   Such a solution is bounded near the origin up to time one, which contradicts the convergence
   to a nonzero profile. So no global smooth solution of bounded energy starts from these data
   (`Breakdown.breakdown_on_space`). On the torus the proof builds another solution, in a space
   of periodic fields, whose norm is unbounded before a finite time, while a smooth solution with
   periodic velocity would be bounded (`Breakdown.breakdown_on_torus`).
5. **The Clay statements.** The two conclusions imply the alternatives (C) and (D) of the Clay
   problem in the form of level 7 with the force equal to zero (`ClayBreakdown`, by
   `breakdownR3_of_breakdownOnSpace` and `breakdownPeriodic_of_breakdownOnTorus` of
   `NavierStokes.Unforced.Clay`). The converse is not proved.

## Main results

Each theorem is an implication between existence statements: from the hypothesis the proof
builds the profile or the data of the conclusion. So the scope word of each is **construction**,
and none of them says that the Navier–Stokes equations blow up: no certificate, no profile and no
cell system is in the repository.

* **construction** `breakdown_of_profile`: a profile gives breakdown on `ℝ³` and on the torus.
* **construction** `profile_of_weakProfile`, `breakdown_of_weakProfile`: if a weak profile exists,
  a profile exists; a weak profile gives both conclusions.
* **construction** `breakdown_of_certificate`, `breakdown_of_extendedCertificate`: a certificate,
  in either form, gives both conclusions.
* **construction** `extendedCertificate_of_cellSystem`, `breakdown_of_cellSystem`: a cell system
  gives an extended certificate, and so both conclusions.
* **construction** `clay_of_breakdown`, `clay_of_certificate`, `clay_of_extendedCertificate`,
  `clay_of_cellSystem`: from both conclusions, and so from the same
  hypotheses, for every viscosity, `ClayBreakdown`: the alternatives (C) and (D) in the form of
  the level-7 theorems `NavierStokes.Comparator.navier_stokes_breakdown_R3` and
  `navier_stokes_breakdown_periodic`, with the force equal to zero. Level 7 proves its two
  theorems with a force that is not zero and does not prove `ClayBreakdown`.

## Relations

The theorems of this module are compositions of the theorems of the package:
`Breakdown.breakdown_on_space`, `Breakdown.breakdown_on_torus`,
`Breakdown.FarField.periodicLerayProfileExists_of_weak`, `Breakdown.certificate_orbit`,
`Breakdown.extended_certificate_orbit` and
`Breakdown.CellLayerSystem.extendedCertificate_of_cell_system_condition`. The package also proves
the statement on `ℝ³` directly from a weak profile (`Breakdown.breakdown_on_space_of_weak`), and
from a cell system (`Breakdown.CellLayerSystem.breakdownOnSpaceAndTorus_of_cell_system_condition`);
`NavierStokes.Unforced.Relations` proves these statements again from the chain above, so the
kernel checks that the two routes meet. Level 7
(`NavierStokes.Comparator.navier_stokes_breakdown_R3`) proves alternative (C) outright with a
nonzero force; here the force is zero and the theorem is conditional. The statements of level 7
ask for some force, so they do not give `ClayBreakdown`, which fixes the force to zero. The tags
`@[answers unforced ...]` name the theorems for `unforced`, each with its hypothesis (`assuming`).

## What stays open

The certificate. The paper gives the hash of a certificate that is not released, and says that
its conditions were checked by interval arithmetic outside Lean. Until Lean checks a certificate,
every theorem here is an implication whose hypothesis has no known instance in Lean, and the claim
is not checked. The conclusions exclude a global smooth solution of uniformly bounded energy on
`ℝ³` and a global smooth solution with periodic velocity on the torus, and no other solution. The
blowup time, the rate and the convergence to the profile are not part of the statements.
-/

noncomputable section

namespace NavierStokes.Unforced

open Breakdown NavierStokes.Comparator
open scoped Core

/-! ### From a profile -/

/-- **From a profile to both conclusions.** If the self-similar Navier–Stokes equations have a
nonzero smooth solution that is periodic in time up to an isometry and decays
(`Breakdown.PeriodicSimilarityProfileExists`), then for every viscosity there are smooth,
compactly supported, divergence-free data on `ℝ³` without a global smooth solution of bounded
energy, and smooth periodic data without a global smooth solution with periodic velocity. It
matters because it reduces the blowup to the existence of one profile. Proof: the two theorems of
the package, `Breakdown.breakdown_on_space` and `Breakdown.breakdown_on_torus`. -/
@[answers unforced force : construction assuming "a periodic self-similar profile"]
theorem breakdown_of_profile (h : PeriodicSimilarityProfileExists) :
    BreakdownOnSpace ∧ BreakdownOnTorus :=
  ⟨breakdown_on_space h, breakdown_on_torus h⟩

/-! ### From a weak profile -/

/-- **If a weak profile exists, a profile exists.** The statement is an implication between the
two existence statements; it does not say that the profile is the weak profile. It matters
because a fixed point argument produces a weak solution only. Proof:
`Breakdown.FarField.periodicLerayProfileExists_of_weak`, which shows that the weak solution is
smooth and has the decay of a profile. -/
@[answers unforced : construction assuming "a weak periodic self-similar profile"]
theorem profile_of_weakProfile (h : WeakPeriodicSimilarityProfileExists) :
    PeriodicSimilarityProfileExists :=
  FarField.periodicLerayProfileExists_of_weak h

/-- **From a weak profile to both conclusions.** Proof: a weak profile gives a profile
(`profile_of_weakProfile`), and a profile gives both conclusions (`breakdown_of_profile`). -/
@[answers unforced force : construction assuming "a weak periodic self-similar profile"]
theorem breakdown_of_weakProfile (h : WeakPeriodicSimilarityProfileExists) :
    BreakdownOnSpace ∧ BreakdownOnTorus :=
  breakdown_of_profile (profile_of_weakProfile h)

/-! ### From a certificate -/

/-- **From a certificate to both conclusions.** If a certificate in the sense of
`Breakdown.IsCertificate` exists, then both breakdown statements hold. The certificate is the only
hypothesis. `Breakdown.IsCertificate` is the earlier of the two forms of a certificate; the authors
relate the extended form to the paper (`breakdown_of_extendedCertificate`). Proof: a certificate
gives a weak profile (`Breakdown.certificate_orbit`), and a weak profile gives both conclusions
(`breakdown_of_weakProfile`). -/
@[answers unforced force : construction assuming "a certificate in the earlier form"]
theorem breakdown_of_certificate (h : CertificateHypothesis) :
    BreakdownOnSpace ∧ BreakdownOnTorus :=
  breakdown_of_weakProfile (certificate_orbit h)

/-- **From an extended certificate to both conclusions.** The same for the second form of a
certificate, `Breakdown.IsExtendedCertificate`, in which the approximate profile has a weak second
derivative only. Proof: `Breakdown.extended_certificate_orbit` and `breakdown_of_weakProfile`. -/
@[answers unforced force : construction assuming "an extended certificate"]
theorem breakdown_of_extendedCertificate (h : ExtendedCertificateHypothesis) :
    BreakdownOnSpace ∧ BreakdownOnTorus :=
  breakdown_of_weakProfile (extended_certificate_orbit h)

/-! ### From a cell system -/

section CellSystem

open Breakdown.CertCell Breakdown.CellLayerSystem

variable {k : ℕ} {C : Type} {nE nM : ℕ} (D : CellLayerData k C nE nM)
  (X : Instance.InstanceData k C nE nM) (R : CellCalculus.CellCalculusEntry D) (T : TreeEntry D R)
  (Y : CellLayerEntries D R T) (N : CoerciveNumbers) (B : ReductionEntries k)

/-- **A cell system gives an extended certificate.** Data of the seven kinds of
`Breakdown.CellLayerSystem.CellSystemCondition` that satisfy its fifteen conditions give an
extended certificate. The proof takes the certificate data of the cell layer with a suitable decay
constant; the statement keeps only that one exists. No condition of a cell system is an estimate
for all fields of a class, while an extended certificate has six such estimates (four for every
perturbation, two for every stationary field). Proof:
`Breakdown.CellLayerSystem.extendedCertificate_of_cell_system_condition`. -/
@[answers unforced : construction assuming "a cell system"]
theorem extendedCertificate_of_cellSystem (h : CellSystemCondition D X R T Y N B) :
    ExtendedCertificateHypothesis :=
  extendedCertificate_of_cell_system_condition D X R T Y N B h

/-- **From a cell system to both conclusions.** Proof: a cell system gives an extended
certificate (`extendedCertificate_of_cellSystem`), which gives both conclusions
(`breakdown_of_extendedCertificate`). -/
@[answers unforced force : construction assuming "a cell system"]
theorem breakdown_of_cellSystem (h : CellSystemCondition D X R T Y N B) :
    BreakdownOnSpace ∧ BreakdownOnTorus :=
  breakdown_of_extendedCertificate (extendedCertificate_of_cellSystem D X R T Y N B h)

end CellSystem

/-! ### The Clay alternatives of level 7, with the zero force -/

/-- The alternatives (C) and (D) of the Clay problem for one viscosity, with the force equal to
zero: there is an initial velocity on `ℝ³` with the decay of the Clay condition (4) from which the
Navier–Stokes equations without a force have no global smooth solution of bounded energy, and a
periodic initial velocity from which they have no global smooth solution with periodic velocity
and pressure. The definitions are those of level 7
(`NavierStokes.Comparator.navier_stokes_breakdown_R3`,
`NavierStokes.Comparator.navier_stokes_breakdown_periodic`), whose theorems ask for an initial
velocity and some force; here the force is the zero force, which meets the Clay conditions on the
force (`forceConditionDecay_zero`, `forceConditionPeriodic_zero`). Level 7 proves its theorems
with a force that is not zero, so it does not prove this proposition. No theorem of this
repository proves it: the theorems below derive it from hypotheses that Lean has not checked. -/
def ClayBreakdown (nu : ℝ) : Prop :=
  (∃ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ ∧
      ¬ ∃ v p, NavierStokesExistenceAndSmoothnessRn nu u₀ (fun _ _ ↦ 0) v p) ∧
    ∃ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ ∧
      ¬ ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ (fun _ _ ↦ 0) v p

/-- **Both conclusions give the Clay alternatives with zero force.** If both breakdown statements
of the package hold, then for every viscosity the alternatives (C) and (D) hold in the form of
level 7 with the force equal to zero. Proof: `breakdownR3_of_breakdownOnSpace`, which also gives
an initial velocity of compact support, and `breakdownPeriodic_of_breakdownOnTorus`. -/
@[answers unforced : construction assuming "breakdown on ℝ³ and on the torus"]
theorem clay_of_breakdown (h : BreakdownOnSpace ∧ BreakdownOnTorus) (nu : ℝ) (hnu : nu > 0) :
    ClayBreakdown nu :=
  ⟨let ⟨u₀, h₀, _, hno⟩ := breakdownR3_of_breakdownOnSpace h.1 nu hnu; ⟨u₀, h₀, hno⟩,
    breakdownPeriodic_of_breakdownOnTorus h.2 nu hnu⟩

/-- **From a certificate to the Clay alternatives with zero force.** If a certificate exists, then
for every viscosity the alternatives (C) and (D) of the Clay problem hold in the form of level 7
with the force equal to zero (`ClayBreakdown`). The certificate here is the earlier form
`Breakdown.IsCertificate`. Proof: `breakdown_of_certificate` and `clay_of_breakdown`. -/
@[answers unforced force : construction assuming "a certificate in the earlier form"]
theorem clay_of_certificate (h : CertificateHypothesis) (nu : ℝ) (hnu : nu > 0) :
    ClayBreakdown nu :=
  clay_of_breakdown (breakdown_of_certificate h) nu hnu

/-- **From an extended certificate to the Clay alternatives with zero force.** If a certificate in
the second form exists (`Breakdown.IsExtendedCertificate`, the form that the authors relate to
the certificate of the paper), then for every viscosity `ClayBreakdown` holds. Proof:
`breakdown_of_extendedCertificate` and `clay_of_breakdown`. -/
@[answers unforced force : construction assuming "an extended certificate"]
theorem clay_of_extendedCertificate (h : ExtendedCertificateHypothesis) (nu : ℝ) (hnu : nu > 0) :
    ClayBreakdown nu :=
  clay_of_breakdown (breakdown_of_extendedCertificate h) nu hnu

/-- **From a cell system to the Clay alternatives with zero force.** If data of the seven kinds
satisfy `Breakdown.CellLayerSystem.CellSystemCondition`, then for every viscosity the alternatives
(C) and (D) hold in the form of level 7 with the force equal to zero (`ClayBreakdown`). A cell
system is the form of the conditions that a check of a released certificate has to discharge:
applied to data that Lean has checked, this theorem would give `ClayBreakdown` with no hypothesis
left. No such data are in the repository. Proof: `breakdown_of_cellSystem` and
`clay_of_breakdown`. -/
@[answers unforced force : construction assuming "a cell system"]
theorem clay_of_cellSystem {k : ℕ} {C : Type} {nE nM : ℕ}
    (D : Breakdown.CertCell.CellLayerData k C nE nM)
    (X : Breakdown.CertCell.Instance.InstanceData k C nE nM)
    (R : Breakdown.CertCell.CellCalculus.CellCalculusEntry D) (T : Breakdown.CertCell.TreeEntry D R)
    (Y : Breakdown.CertCell.CellLayerEntries D R T) (N : Breakdown.CellLayerSystem.CoerciveNumbers)
    (B : Breakdown.CellLayerSystem.ReductionEntries k)
    (h : Breakdown.CellLayerSystem.CellSystemCondition D X R T Y N B) (nu : ℝ) (hnu : nu > 0) :
    ClayBreakdown nu :=
  clay_of_breakdown (breakdown_of_cellSystem D X R T Y N B h) nu hnu

end NavierStokes.Unforced
