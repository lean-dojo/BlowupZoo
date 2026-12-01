/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.Nodes
public import NavierStokes.Unforced.Cert.BoxZero
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Inequalities.Basic

/-!
# A parameter of the box at which the extra force vanishes

## Motivation

For each parameter of the box the fixed point argument gives a solution of the profile
equations with an extra force, a combination of the forcing fields, and with the constraints
held at their target values (a held solution, `IsHeldSolution`). It is a weak profile only
if the coefficients of that force are zero. This module finds a parameter where they vanish.
It serves the fixed point argument that leads from a certificate to a weak profile (question
`unforced`), in the chain certificate; this is where the box of parameters is used.

## The idea

Let `Φ(p) = d.multiplier p + κ(p)`, where `κ(p)` are the coefficients of the unique held
solution at `p`. `Φ` is continuous on the box. Each `|κⱼ(p)|` is at most `2ε`, the bound of
the size of a held solution, and the certificate says that `d.multiplier p` is within
`oⱼ` of the linear map `A (p - c)`. So `|Φ(p) - A (p - c)|ⱼ ≤ 2ε + oⱼ`. With `B A = 1` and
the inclusion inequality `∑ⱼ |Bᵢⱼ| (2ε + oⱼ) ≤ ϱᵢ`, the map `p ↦ p - B Φ(p)` sends the box
to itself. By Brouwer's fixed point theorem for a box it has a fixed point, and there
`Φ(p) = 0`.

## Main results

* **all** `Breakdown.Cert.existsZeroHeldHolds_of`: from `HeldExistsUniqueHolds` and
  `MultiplierContinuityHolds`, the proposition `ExistsZeroHeldHolds`: for every certificate
  there are a parameter `p` of the box and a held solution `(f, κ)` at `p` with
  `d.multiplier p + κ = 0`.
* **general lemma** `Breakdown.Cert.Internal.ExistsZeroHeld.abs_le_sizeZ`: for a nonnegative weight,
  each `|κⱼ|` is at most `sizeZ w u κ`.
* **general lemma** `Breakdown.Cert.Internal.ExistsZeroHeld.multiplierOf_eq`: if a held solution
  exists at `p`, then `multiplierOf d p` is `d.multiplier p` plus the chosen `κ`.

And 2 further lemmas.

## Relations

The module uses `Breakdown.exists_zero_of_inclusion` of `NavierStokes.Unforced.Cert.BoxZero`,
which rests on `Breakdown.exists_fixedPoint_box`. The two hypotheses are proved in
`NavierStokes.Unforced.Cert.HeldExistsUnique` and
`NavierStokes.Unforced.Cert.MultiplierContinuity`. The theorem is a node of
`Breakdown.certificate_orbit_proved`. The extended certificate uses
`NavierStokes.Unforced.Cert.ExtendedExistsZeroHeld` instead.

## What stays open

The slope matrix with its inverse, the offsets and the inclusion inequality are clauses of
`Breakdown.IsCertificate`. The module uses them and does not prove them for any data.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.Cert

namespace Internal.ExistsZeroHeld

theorem abs_le_sizeZ {k : ℕ} {w : Space → ℝ} (hw : ∀ y, 0 ≤ w y) (u : XX) (κ : Fin k → ℝ)
    (j : Fin k) : |κ j| ≤ sizeZ w u κ := by
  rw [← Real.sqrt_sq_eq_abs]
  unfold sizeZ
  refine Real.sqrt_le_sqrt ?_
  have h1 : κ j ^ 2 ≤ ∑ i, κ i ^ 2 :=
    Finset.single_le_sum (f := fun i => κ i ^ 2) (fun i _ => sq_nonneg (κ i)) (Finset.mem_univ j)
  linarith [energyW_nonneg hw u]

theorem multiplierOf_eq {k : ℕ} (d : CertificateData k) (p : Fin k → ℝ)
    (h : ∃ κ, ∃ f, IsHeldSolution d p f κ) : multiplierOf d p = d.multiplier p + h.choose := by
  unfold multiplierOf
  rw [dite_eq_left h]

end Internal.ExistsZeroHeld

open Internal.ExistsZeroHeld in
theorem existsZeroHeldHolds_of (h1 : HeldExistsUniqueHolds) (h2 : MultiplierContinuityHolds) :
    ExistsZeroHeldHolds := by
  intro k d hd
  have hw : ∀ y, 0 ≤ d.weightFn y := fun y => le_trans hd.weight_pos.le (hd.weightFn_lower y)
  have hex : ∀ p ∈ d.box, ∃ κ, ∃ f, IsHeldSolution d p f κ := by
    intro p hp
    obtain ⟨f, κ, hs, -⟩ := h1 d hd p hp
    exact ⟨κ, f, hs⟩
  have hdev : ∀ p ∈ Set.Icc (d.center - d.radius) (d.center + d.radius), ∀ j,
      |multiplierOf d p j - (d.slope.mulVec (p - d.center)) j| ≤ 2 * d.sizeBound + d.slopeOffset j := by
    intro p hp j
    have he := hex p hp
    obtain ⟨f, hf⟩ := he.choose_spec
    have hκ : |he.choose j| ≤ 2 * d.sizeBound :=
      le_trans (abs_le_sizeZ hw _ _ j) hf.size
    have hm := hd.slope_offset p hp j
    rw [multiplierOf_eq d p he, Pi.add_apply]
    exact abs_add_sub_le hm hκ
  obtain ⟨p, hp, hz⟩ := exists_zero_of_inclusion d.center d.radius hd.radius_nonneg d.slope
    d.slopeInverse hd.slope_inverse (2 * d.sizeBound) d.slopeOffset (multiplierOf d)
    (h2 d hd) hdev hd.inclusion
  have he := hex p hp
  obtain ⟨f, hf⟩ := he.choose_spec
  refine ⟨p, hp, f, he.choose, hf, ?_⟩
  rw [← multiplierOf_eq d p he]
  exact hz

end Breakdown.Cert
