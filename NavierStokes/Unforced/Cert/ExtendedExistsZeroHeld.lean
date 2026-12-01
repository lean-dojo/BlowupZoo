/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.ExtendedNodes
public import NavierStokes.Unforced.Held.Statements
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Sums

/-!
# A parameter at which the extra forces of an extended certificate cancel

The fixed point argument gives, for each parameter `q`, a solution with extra forces of multipliers
`κ`, and it is a weak profile only if `d.multiplier q + κ = 0`. The main result is
`Breakdown.Cert.extendedExistsZeroHeldHolds_of`: if five propositions hold, every normalized
extended certificate has `q` in its parameter set and a held solution `(f, κ)` at `q` for which this
holds. `NavierStokes.Unforced.Cert.ExtendedMain` uses it.

## Motivation

For each parameter the fixed point argument gives a solution of the profile equations with
extra forces, the actuators, whose multipliers `κ` are unknowns. The solution is a weak
profile only if the total multiplier `d.multiplier q + κ` vanishes. This module finds such a
parameter in the parameter set of an extended certificate. It serves the fixed point argument
that leads from an extended certificate to a weak profile (question `unforced`); the chains
certificate and cell reach it.

## The idea

The map `Φ(q) = d.multiplier q + κ(q)` is continuous on the parameter set. The parameter set
is a box in the coordinates of the set `J` and a ball in the others. Let `V` be the frame
matrix. For `j` in `J` the adjoint field gives an enclosure: the component `j` of `Vᵀ κ` plus
the pairing of the defect with the adjoint field plus the coupling term is small. The clause
`adjoint_offset` says that the adjusted multiplier is within `adjointOffset j` of
`scale j · qⱼ`. Adding the two and using `adjoint_inclusion` gives
`|(Vᵀ Φ(q))ⱼ - scale j · qⱼ| ≤ |scale j| radius j`. For the other coordinates the stiff
enclosure and the clauses `stiff_offset` and `stiff_inclusion` give the same in the form of a
sum of squares. An abstract statement on such maps, which rests on a fixed point theorem for
convex compact sets, then gives a zero of `Φ`.

## Main results

* **all** `Breakdown.Cert.extendedExistsZeroHeldHolds_of`: from
  `ExtendedHeldExistsUniqueHolds`, `ExtendedMultiplierContinuityHolds`,
  `ExtendedAdjointEnclosureHolds`, `ExtendedStiffEnclosureHolds` and
  `Held.TestSetZeroStatement`, the proposition `ExtendedExistsZeroHeldHolds`: for every
  normal extended certificate there are a parameter `q` in `d.params` and a held solution
  `(f, κ)` at `q` with `d.multiplier q + κ = 0`.
* **all** `Breakdown.Cert.Internal.ExtendedExistsZeroHeld.box_part`: for `q` in `d.params`
  and `j` in the adjoint set, `|(Vᵀ Φ(q))ⱼ - scale j · qⱼ| ≤ |scale j| radius j`.
* **all** `Breakdown.Cert.Internal.ExtendedExistsZeroHeld.stiff_part`: for `q` in `d.params`,
  the sum over the other `j` of `((Vᵀ Φ(q))ⱼ - scale j · qⱼ)²` is at most `stiffRadius²`.
* **all** `Breakdown.Cert.Internal.ExtendedExistsZeroHeld.exists_held` and
  `Breakdown.Cert.Internal.ExtendedExistsZeroHeld.multiplierOf_eq`: a held solution exists at
  every parameter of `d.params`, and `d.multiplierOf q` is `d.multiplier q` plus the `κ`
  chosen for `q`.

And 4 further lemmas of algebra.

## Relations

The four propositions on held solutions are stated in
`NavierStokes.Unforced.Cert.ExtendedNodes`, and `Breakdown.Held.TestSetZeroStatement` and
`Breakdown.Held.testSet` in `NavierStokes.Unforced.Held.Statements`; the statement is proved
by `Breakdown.Held.testSetZero`. The clauses used are fields of
`Breakdown.IsExtendedCertificate`. The theorem is a node of
`Breakdown.extended_certificate_orbit_proved`. The first form of a certificate finds its zero
in `NavierStokes.Unforced.Cert.ExistsZeroHeld`, with slope matrices and a fixed point on a
box.

The module uses the shared lemmas `PDE.Analysis.abs_sum_mul_add_sub_le` of
`PDE.Analysis.Scalar.Sums`.

## What stays open

The existence of the zero rests on the enclosure clauses of the certificate, which are
hypotheses. The parameter is not unique and no bound of its position inside the parameter
set is stated.
-/

open PDE.Analysis

@[expose] public section

open Matrix

noncomputable section

namespace Breakdown.Cert

namespace Internal.ExtendedExistsZeroHeld

theorem multiplierOf_eq {k : ℕ} (d : ExtendedCertificateData k) (p : Fin k → ℝ)
    (h : ∃ κ, ∃ f, d.IsHeldSolution p f κ) :
    d.multiplierOf p = fun i => d.multiplier p i + h.choose i := by
  unfold ExtendedCertificateData.multiplierOf
  rw [dite_eq_left h]
  rfl

theorem exists_held {k : ℕ} (d : ExtendedCertificateData k) (hd : IsNormalExtendedCertificate d)
    (h1 : ExtendedHeldExistsUniqueHolds) (p : Fin k → ℝ) (hp : p ∈ d.params) :
    ∃ κ, ∃ f, d.IsHeldSolution p f κ := by
  obtain ⟨f, κ, hs, -⟩ := h1 d hd p hp
  exact ⟨κ, f, hs⟩

/-- If `ExtendedHeldExistsUniqueHolds` and `ExtendedAdjointEnclosureHolds` hold, then
`|(Vᵀ Φ(p))ⱼ - d.scale j · pⱼ| ≤ |d.scale j| d.radius j`. This is for a normal extended certificate
`d`, `p` in `d.params` and `j` in `d.adjointSet`. Here `V` is the frame matrix `d.frame` and
`Φ(p) = d.multiplierOf p` is `d.multiplier p` plus the `κ` of the held solution chosen at `p`. -/
theorem box_part {k : ℕ} (d : ExtendedCertificateData k) (hd : IsNormalExtendedCertificate d)
    (h1 : ExtendedHeldExistsUniqueHolds) (h3 : ExtendedAdjointEnclosureHolds)
    (p : Fin k → ℝ) (hp : p ∈ d.params) (j : Fin k) (hj : j ∈ d.adjointSet) :
    |(d.frameᵀ *ᵥ d.multiplierOf p) j - d.scale j * p j| ≤ |d.scale j| * d.radius j := by
  have he := exists_held d hd h1 p hp
  obtain ⟨f, hf⟩ := he.choose_spec
  have hoff := hd.certificate.adjoint_offset j hj p hp
  have hen := h3 d hd p hp f he.choose hf j hj
  have hinc := hd.certificate.adjoint_inclusion j hj p hp
  unfold ExtendedCertificateData.adjustedMultiplier at hoff
  rewrite [Matrix.mulVec_apply_eq_sum d.frame.transpose (d.multiplierOf p) j, multiplierOf_eq d p he]
  exact abs_sum_mul_add_sub_le (fun i => d.frame i j) (d.multiplier p) he.choose _ _ _ _ _ _ hoff hen hinc

theorem stiff_term {k : ℕ} (d : ExtendedCertificateData k) (p : Fin k → ℝ)
    (he : ∃ κ, ∃ f, d.IsHeldSolution p f κ) (j : Fin k) :
    (d.frameᵀ *ᵥ d.multiplierOf p) j - d.scale j * p j =
      (∑ i, d.frame i j * d.multiplier p i - d.scale j * p j) + ∑ i, d.frame i j * he.choose i := by
  have hm : ∀ i, d.multiplierOf p i = d.multiplier p i + he.choose i := fun i =>
    congrFun (multiplierOf_eq d p he) i
  rewrite [Matrix.mulVec_apply_eq_sum d.frame.transpose (d.multiplierOf p) j]
  simp only [hm]
  exact sum_mul_add_sub_eq (fun i => d.frame i j) (d.multiplier p) he.choose _

/-- If `ExtendedHeldExistsUniqueHolds` and `ExtendedStiffEnclosureHolds` hold, then `∑ j ∈
d.adjointSetᶜ, ((Vᵀ Φ(p))ⱼ - d.scale j · pⱼ)² ≤ d.stiffRadius²`. This is for a normal extended
certificate `d` and `p` in `d.params`. Here `V` is the frame matrix `d.frame` and
`Φ(p) = d.multiplierOf p` is `d.multiplier p` plus the `κ` of the held solution chosen at `p`. -/
theorem stiff_part {k : ℕ} (d : ExtendedCertificateData k) (hd : IsNormalExtendedCertificate d)
    (h1 : ExtendedHeldExistsUniqueHolds) (h4 : ExtendedStiffEnclosureHolds)
    (p : Fin k → ℝ) (hp : p ∈ d.params) :
    ∑ j ∈ d.adjointSetᶜ, ((d.frameᵀ *ᵥ d.multiplierOf p) j - d.scale j * p j) ^ 2 ≤
      d.stiffRadius ^ 2 := by
  have he := exists_held d hd h1 p hp
  obtain ⟨f, hf⟩ := he.choose_spec
  rewrite [Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (stiff_term d p he j)]
  exact sum_add_sq_le_of_sqrt_le d.adjointSetᶜ (fun j => ∑ i, d.frame i j * d.multiplier p i - d.scale j * p j)
    (fun j => ∑ i, d.frame i j * he.choose i) (hd.certificate.stiff_offset p hp)
    (h4 d hd p hp f he.choose hf) (by rw [add_comm]; exact hd.certificate.stiff_inclusion)

end Internal.ExtendedExistsZeroHeld

open Internal.ExtendedExistsZeroHeld in
/-- A normalized extended certificate has a parameter at which the extra forces cancel. If
`ExtendedHeldExistsUniqueHolds`, `ExtendedMultiplierContinuityHolds`,
`ExtendedAdjointEnclosureHolds`, `ExtendedStiffEnclosureHolds` and `Held.TestSetZeroStatement` hold,
then `ExtendedExistsZeroHeldHolds`: there are `q` in the parameter set and a held solution `(f, κ)`
at `q` with `d.multiplier q + κ = 0`. The proof applies `Held.TestSetZeroStatement` to the map
`multiplierOf` of the certificate on the parameter set, with `box_part` for the coordinates of the
adjoint set and `stiff_part` for the others. -/
theorem extendedExistsZeroHeldHolds_of (h1 : ExtendedHeldExistsUniqueHolds)
    (h2 : ExtendedMultiplierContinuityHolds) (h3 : ExtendedAdjointEnclosureHolds)
    (h4 : ExtendedStiffEnclosureHolds) (h5 : Held.TestSetZeroStatement) :
    ExtendedExistsZeroHeldHolds := by
  intro k d hd
  have hset : Held.testSet d.adjointSet d.radius d.scale d.stiffRadius = d.params := rfl
  obtain ⟨p, hp, hz⟩ := h5 d.adjointSet d.radius d.scale d.stiffRadius d.frame d.multiplierOf
    hd.certificate.radius_nonneg hd.certificate.stiffRadius_nonneg hd.certificate.scale_ne_zero
    ((Matrix.isUnit_iff_isUnit_det d.frame).mp hd.certificate.frame_unit)
    (hset ▸ h2 d hd) (hset ▸ box_part d hd h1 h3) (hset ▸ stiff_part d hd h1 h4)
  rw [hset] at hp
  have he := exists_held d hd h1 p hp
  obtain ⟨f, hf⟩ := he.choose_spec
  refine ⟨p, hp, f, he.choose, hf, ?_⟩
  rw [multiplierOf_eq d p he] at hz
  funext i
  exact congrFun hz i

end Breakdown.Cert
