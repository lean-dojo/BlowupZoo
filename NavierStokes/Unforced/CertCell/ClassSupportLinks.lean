/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeStatements

/-!
# The modes outside the lattice of the symmetry class vanish

A perturbation of the cell layer is invariant under the rotation by `π/m` about the axis combined
with the time shift `1/2`. `Breakdown.CertCell.Bridge.classSupport` shows: if `ModeOffLatticeHolds`
and `LabelArithmeticHolds` hold, then for a mode class the modes of `v`, `G`, `H` whose index is not
a lattice harmonic vanish almost everywhere (`ClassSupportHolds`). So the sums over all modes are
sums over the labels of `labelHarmonic m`. `Breakdown.CertCell.modeDensityBridge_closed` applies it
to `Breakdown.CertCell.Bridge.modeOffLattice` and `Breakdown.CertCell.Bridge.labelArithmetic`.

## Motivation

A perturbation of the cell layer is invariant under the rotation by `π/m` about the axis
combined with the time shift `1/2`. Which of its Fourier modes in time and angle can be
different from zero? This module proves that only the modes of the lattice `labelHarmonic m`
can, so that the sums over all modes are sums over labels. It serves the bridge from
integrals over space and time to the half plane in the cell layer (question `unforced`).

## The idea

Let a field be invariant under the rotation by the angle `α` with the time shift `s`. Its
mode of index `ξ = (a, b)` is then multiplied by the phase `exp(i(bα + 2πas))`, so it vanishes
unless the phase is one (`ModeOffLatticeHolds`, a hypothesis here). For `α = π/m` and `s = 1/2`
the phase is one exactly when `b/m + a` is an even integer, that is when `m` divides `b` and
`a + b/m` is even. By the arithmetic of labels (`LabelArithmeticHolds`, a hypothesis here) this
is the condition that `ξ = labelHarmonic m ι` for some label `ι`.

## Main results

* **all** `Breakdown.CertCell.Bridge.classSupport`: if `ModeOffLatticeHolds` and
  `LabelArithmeticHolds` hold, then `ClassSupportHolds` holds: for a mode class `(Γ, m)`, a
  perturbation `(v, G, H, g)` with the symmetries `Γ`, and an index `ξ` that is not a lattice
  harmonic, the modes of index `ξ` of `v`, `G` and `H` vanish almost everywhere.
* **general lemma** `Breakdown.CertCell.Bridge.Internal.latticeHarmonic_of_halfTurnPhase`: for
  `m ≥ 1`, if the lattice harmonics are the `ξ` with `m ∣ ξ₂` and `ξ₁ + ξ₂/m` even, and
  `exp(i(ξ₂ π/m + π ξ₁)) = 1`, then `ξ` is a lattice harmonic.

## Relations

The three propositions are defined in `NavierStokes.Unforced.CertCell.BridgeStatements`.
`Breakdown.CertCell.Bridge.modeOffLattice` and `Breakdown.CertCell.Bridge.labelArithmetic` prove
the two hypotheses. `Breakdown.CertCell.modeDensityBridge_closed`
(`NavierStokes.Unforced.CertCell.CellLayerJunctions`) uses `classSupport`, and so do
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpand` and
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowCoupling`.

## What stays open

Nothing beyond the two hypotheses, which are proved in their own modules. That the symmetry
set of the certificate is a mode class is a condition of the cell hypothesis.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Bridge

namespace Internal

/-- For `m ≥ 1`, if the lattice harmonics are the `ξ` with `m ∣ ξ₂` and `ξ₁ + ξ₂/m` even, and
`exp(i(ξ₂ π/m + π ξ₁)) = 1`, then `ξ` is a lattice harmonic. -/
theorem latticeHarmonic_of_halfTurnPhase (m : ℕ) (hm : 1 ≤ m) (ξ : ℤ × ℤ)
    (hL : IsLatticeHarmonic m ξ ↔ ((m : ℤ) ∣ ξ.2 ∧ Even (ξ.1 + ξ.2 / m)))
    (h : Complex.exp (((ξ.2 * (Real.pi / m) + 2 * Real.pi * ξ.1 * (1 / 2) : ℝ) : ℂ) * Complex.I) = 1) :
    IsLatticeHarmonic m ξ := by
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : (((ξ.2 * (Real.pi / m) + 2 * Real.pi * ξ.1 * (1 / 2) : ℝ) : ℂ))
      = (((n * (2 * Real.pi)) : ℝ) : ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hn]
    push_cast
    ring
  have hreal : (ξ.2 : ℝ) * (Real.pi / m) + 2 * Real.pi * ξ.1 * (1 / 2) = n * (2 * Real.pi) :=
    Complex.ofReal_injective hc
  have h3 : (ξ.2 : ℝ) / m + ξ.1 = 2 * n := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linear_combination hreal
  have h4 : (ξ.2 : ℝ) = m * (2 * n - ξ.1) := by
    have hsplit : (ξ.2 : ℝ) = ((ξ.2 : ℝ) / m) * m := (div_mul_cancel₀ _ hmR.ne').symm
    rw [hsplit, show (ξ.2 : ℝ) / m = 2 * n - ξ.1 by linarith]
    ring
  have h5 : ξ.2 = (m : ℤ) * (2 * n - ξ.1) := by exact_mod_cast h4
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hmR.ne'
  rw [hL]
  refine ⟨⟨_, h5⟩, ?_⟩
  rw [h5, Int.mul_ediv_cancel_left _ hm0]
  exact ⟨n, by ring⟩

end Internal

/-- If `ModeOffLatticeHolds` and `LabelArithmeticHolds` hold, then `ClassSupportHolds` holds. It
says that for a mode class `(Γ, m)`, a perturbation `(v, G, H, g)` with the symmetries `Γ`, and an
index `ξ` that is not a lattice harmonic, the modes of index `ξ` of `v`, `G` and `H` vanish almost
everywhere. `ModeOffLatticeHolds` says that a mode vanishes when its phase under a symmetry of the
perturbation is not one, and `LabelArithmeticHolds` includes that the lattice harmonics are the `ξ`
with `m ∣ ξ.2` and `ξ.1 + ξ.2 / m` even. -/
theorem classSupport (hO : ModeOffLatticeHolds) (hL : LabelArithmeticHolds) : ClassSupportHolds := by
  intro Γ m P v G H g hC hP ξ hξ
  obtain ⟨γ, hγΓ, hγ1, hγ2⟩ := hC.twisted
  have hinv : ∀ᵐ z : ℝ × Space, v (z.1 + 1 / 2) (axialRot (Real.pi / m) z.2)
      = axialRot (Real.pi / m) (v z.1 z.2) := by
    filter_upwards [hP.invariant γ hγΓ] with z hz
    simpa only [hγ1, hγ2] using hz
  refine hO Γ P v G H g hP (Real.pi / m) (1 / 2) hinv ξ ?_
  intro h1
  exact hξ (Internal.latticeHarmonic_of_halfTurnPhase m hC.order_pos ξ ((hL m hC.order_pos).2.2.2 ξ) h1)

end Bridge

end CertCell

end Breakdown
