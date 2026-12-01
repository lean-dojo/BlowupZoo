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
# Arithmetic of labels and of the harmonics they stand for

A label `ι = (ι₁, ι₂)` stands for the harmonic with time frequency `2ι₂ - ι₁` and angular wavenumber
`ι₁ m`, where `m` is the azimuthal order. The main result is
`Breakdown.CertCell.Bridge.labelArithmetic`: for `m ≥ 1` the map `labelHarmonic m` is injective,
sends flips to flips and negatives to negatives, and reaches `ξ` exactly if `m` divides `ξ.2` and
`ξ.1 + ξ.2/m` is even. `NavierStokes.Unforced.CertCell.InstancePairHalfPlane`,
`NavierStokes.Unforced.CertCell.CellLayerJunctions` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpand` are among the five modules that use it.

## Motivation

The cell layer indexes the modes of a perturbation by labels `ι = (ι₁, ι₂)` instead of
harmonics. For an azimuthal order `m`, the label `ι` stands for the harmonic with time
frequency `2ι₂ - ι₁` and angular wavenumber `ι₁ m`. Sums over harmonics are rewritten as
sums over labels, and symmetries act on both. The module proves the facts that make this
legitimate, the proposition `LabelArithmeticHolds`. It serves the bridge from space-time
integrals to the half plane in the cell layer (question `unforced`).

## The idea

The statement is elementary arithmetic of integers. From the harmonic `(2ι₂ - ι₁, ι₁ m)`
and `m ≥ 1` one recovers `ι₁` and then `ι₂`, so the map is injective. The flip of a label,
`(-ι₁, ι₂ - ι₁)`, has the harmonic `(2ι₂ - ι₁, -ι₁ m)`, which is the flip of the harmonic.
Negation of labels is negation of harmonics. A harmonic `ξ` comes from a label exactly if
`m` divides `ξ₂` and `ξ₁ + ξ₂/m` is even: then `ι₁ = ξ₂/m` and `ι₂ = (ξ₁ + ι₁)/2`.

## Main results

* **all** `Breakdown.CertCell.Bridge.labelArithmetic`: the proposition
  `LabelArithmeticHolds`. For every `m ≥ 1`: `labelHarmonic m` is injective;
  `labelHarmonic m (labelFlip ι) = flipLabel (labelHarmonic m ι)`;
  `labelHarmonic m (-ι) = -labelHarmonic m ι`; and `ξ` is a harmonic of a label
  (`IsLatticeHarmonic m ξ`) if and only if `m` divides `ξ.2` and `ξ.1 + ξ.2/m` is even.

## Relations

`Breakdown.CertCell.Bridge.LabelArithmeticHolds` is defined in
`NavierStokes.Unforced.CertCell.BridgeStatements`; the labels are defined in
`NavierStokes.Unforced.CertCell.StatementDefs`. The theorem is used in six modules, among
them `NavierStokes.Unforced.CertCell.InstancePairHalfPlane`,
`NavierStokes.Unforced.CertCell.CellLayerJunctions` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialExpand`.

## What stays open

Nothing: the proposition is proved for every `m ≥ 1`.
-/

@[expose] public section

namespace Breakdown

namespace CertCell

namespace Bridge

/-- For every `m ≥ 1`, the map `labelHarmonic m` from labels to harmonics is injective and commutes
with the flip and with negation. That is, `labelHarmonic m (labelFlip ι) = flipLabel (labelHarmonic
m ι)` and `labelHarmonic m (-ι) = -labelHarmonic m ι`. A pair `ξ` is the harmonic of a label
(`IsLatticeHarmonic m ξ`) if and only if `m` divides `ξ.2` and `ξ.1 + ξ.2 / m` is even, and the four
facts together are `LabelArithmeticHolds`. -/
theorem labelArithmetic : LabelArithmeticHolds := by
  intro m hm
  have hm' : (m : ℤ) ≠ 0 := by
    have : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    exact ne_of_gt this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [labelHarmonic, labelTime, labelAzimuth, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hac : a = c := mul_right_cancel₀ hm' h2
    subst hac
    simp only [Prod.mk.injEq, true_and]
    omega
  · rintro ⟨a, b⟩
    simp only [labelHarmonic, labelTime, labelAzimuth, labelFlip, flipLabel, Prod.mk.injEq]
    constructor <;> ring
  · rintro ⟨a, b⟩
    simp only [labelHarmonic, labelTime, labelAzimuth, Prod.neg_mk, Prod.mk.injEq]
    constructor <;> ring
  · rintro ⟨x, y⟩
    simp only [IsLatticeHarmonic]
    constructor
    · rintro ⟨⟨a, b⟩, h⟩
      simp only [labelHarmonic, labelTime, labelAzimuth, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1 h2
      refine ⟨⟨a, by ring⟩, ?_⟩
      rw [Int.mul_ediv_cancel _ hm']
      exact ⟨b, by ring⟩
    · rintro ⟨⟨n, hn⟩, ⟨k, hk⟩⟩
      subst hn
      rw [Int.mul_ediv_cancel_left _ hm'] at hk
      refine ⟨(n, k), ?_⟩
      simp only [labelHarmonic, labelTime, labelAzimuth, Prod.mk.injEq]
      constructor
      · omega
      · ring

end Bridge

end CertCell

end Breakdown
