/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ExtendedNodes
public import PDE.Analysis.Complex.Definitions

/-!
# The enclosure of the multiplier in the coordinates without adjoint fields

To find a parameter where the extra forces vanish, the multiplier `κ` of the held solution is
enclosed, in the coordinates outside `adjointSet` by its size bound alone.
`Breakdown.Cert.extendedStiffEnclosureHolds` shows that, for a normal extended certificate and a
held solution `(f, κ)`, `(Σ_{j ∉ adjointSet} (Σᵢ frame i j * κᵢ)²)^(1/2) ≤ 2 * sizeBound * stiffNorm
/ multiplierWeight`. Besides the size bound, the proof rests on the clause `stiff_norm` of
`IsExtendedCertificate`. `Breakdown.extended_certificate_orbit_proved` passes it to the chain, where
`Breakdown.Cert.extendedExistsZeroHeldHolds_of` uses it.

## Motivation

To find a parameter at which the extra forces vanish, the proof encloses the multiplier `κ` of
the held solution. In the coordinates `j` of the set `J` this uses adjoint fields. In the other
coordinates, which the code calls stiff, only the size bound of the held solution is used. This
module proves that second enclosure. It serves the fixed point argument that leads from an
extended certificate to a weak profile (question `unforced`); the chains certificate and cell
reach it.

## The idea

The certificate has an invertible matrix `V` (`frame`), and the clause `stiff_norm` says that
`Σ_{j ∉ J} (V_j·x)² ≤ a_*² |x|²` for every `x` in `ℝᵏ`, where `V_j` is the column `j`. A held
solution has weighted size at most `2ε`, and the size dominates `|κ|`. Hence
`(Σ_{j ∉ J} (V_j·κ)²)^(1/2) ≤ a_* |κ| ≤ 2ε a_*`. For a normalized certificate the weight `ω`
of the multipliers is one, so this is the bound `2ε a_*/ω` of the statement.

## Main results

* **all** `Breakdown.Cert.extendedStiffEnclosureHolds`: the proposition
  `ExtendedStiffEnclosureHolds`. For every normalized extended certificate `d`, every `q` in
  `d.params` and every held solution `(f, κ)` at `q`,
  `(Σ_{j ∉ adjointSet} (Σᵢ frame i j * κᵢ)²)^(1/2) ≤ 2 * sizeBound * stiffNorm / multiplierWeight`.
  The theorem has no hypothesis besides the certificate.
* **general lemma** `Breakdown.Cert.Internal.ExtendedStiffEnclosure.sqrt_sum_sq_le_sizeZ`: for a
  nonnegative weight, `(Σ κᵢ²)^(1/2) ≤ sizeZ w u κ`.

## Relations

The proposition `Breakdown.Cert.ExtendedStiffEnclosureHolds` is stated in
`NavierStokes.Unforced.Cert.ExtendedNodes`. `Breakdown.extended_certificate_orbit_proved`
passes the proof to the assembly, where `Breakdown.Cert.extendedExistsZeroHeldHolds_of` uses it
with the clauses `stiff_offset` and `stiff_inclusion` and with the enclosure from the adjoint
fields, `Breakdown.Cert.extendedAdjointEnclosureHolds_of`.

The module uses the shared lemma `Breakdown.Cert.energyW_nonneg` of
`NavierStokes.Unforced.Cert.Basic`.

## What stays open

Nothing beyond the hypothesis on the data: the inequality `stiff_norm` is a clause of
`IsExtendedCertificate`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.Cert

namespace Internal.ExtendedStiffEnclosure

/-- For a nonnegative weight `w`, `(Σ κᵢ²)^(1/2) ≤ sizeZ w u κ`, where `sizeZ w u κ` is the square
root of `energyW w u + Σ κᵢ²`. -/
theorem sqrt_sum_sq_le_sizeZ {k : ℕ} {w : Space → ℝ} (hw : ∀ y, 0 ≤ w y) (u : XX)
    (κ : Fin k → ℝ) : Real.sqrt (∑ i, κ i ^ 2) ≤ sizeZ w u κ := by
  unfold sizeZ
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (energyW_nonneg hw u))

end Internal.ExtendedStiffEnclosure

open Internal.ExtendedStiffEnclosure in
/-- The proposition `ExtendedStiffEnclosureHolds`. For every normalized extended certificate `d`,
every `q` in `d.params` and every held solution `(f, κ)` at `q`,
`(Σ_{j ∉ adjointSet} (Σᵢ frame i j * κᵢ)²)^(1/2)` is at most
`2 * sizeBound * stiffNorm / multiplierWeight`. The theorem has no hypothesis besides the
certificate. -/
theorem extendedStiffEnclosureHolds : ExtendedStiffEnclosureHolds := by
  intro k d hd q _ f κ hs
  have hE := hd.certificate
  have hw : ∀ y, 0 ≤ d.weightFn y := fun y => le_trans hE.weight_pos.le (hE.weightFn_lower y)
  have hκ : Real.sqrt (∑ i, κ i ^ 2) ≤ 2 * d.sizeBound :=
    le_trans (sqrt_sum_sq_le_sizeZ hw _ κ) hs.size
  have h1 : Real.sqrt (∑ j ∈ d.adjointSetᶜ, (∑ i, d.frame i j * κ i) ^ 2) ≤
      Real.sqrt (d.stiffNorm ^ 2 * ∑ i, κ i ^ 2) :=
    Real.sqrt_le_sqrt (hE.stiff_norm κ)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hE.stiffNorm_nonneg] at h1
  rw [hd.unit_weight, div_one]
  calc Real.sqrt (∑ j ∈ d.adjointSetᶜ, (∑ i, d.frame i j * κ i) ^ 2)
      ≤ d.stiffNorm * Real.sqrt (∑ i, κ i ^ 2) := h1
    _ ≤ d.stiffNorm * (2 * d.sizeBound) := mul_le_mul_of_nonneg_left hκ hE.stiffNorm_nonneg
    _ = 2 * d.sizeBound * d.stiffNorm := by ring

end Breakdown.Cert
