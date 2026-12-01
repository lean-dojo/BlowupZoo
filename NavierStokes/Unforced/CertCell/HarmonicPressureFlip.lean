/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.BridgeTraceStatements
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core

/-!
# The time harmonics of a reflection symmetric pressure field are reflection symmetric

The cell calculus works with time harmonics of the pressure gradient field, and we check that they
keep its symmetry under `z ↦ −z`. `Breakdown.CertCell.SideTrace.harmonicPressureFlip` says: for a
periodic pressure `Pg` with `Pg τ (flipPoint y) = flipPoint (Pg τ y)` almost everywhere,
`harmonicCos ν Pg` and `harmonicSin ν Pg` satisfy the same identity for almost every `y`. This holds
for every `ν`, because the reflection is a linear map and commutes with the time integral.
`NavierStokes.Unforced.CertCell.CellLayerClosed` uses the result.

## Motivation

The pressure gradient field of the cell layer is compatible with the reflection `z ↦ −z`
almost everywhere in time and space. The cell calculus works with its time harmonics. This
module proves that the harmonics keep the symmetry. It serves the trace facts on the plane
`z = 0` in the cell layer (question `unforced`).

## The idea

If `f(τ, flip y) = flip f(τ, y)` for almost every `(τ, y)`, then for almost every `y` the
identity holds for almost every `τ`. For such `y`, integrate in `τ` against a weight `w(τ)`. The
reflection is a linear map of `ℝ³`, so it commutes with the integral:
`∫ w(τ) f(τ, flip y) dτ = flip ∫ w(τ) f(τ, y) dτ`. With `w = cos(2πντ)` and `w = sin(2πντ)` this is
the statement for the cosine and the sine harmonic; the sign of the sine harmonic passes
through the linear map.

## Main results

* **all** `Breakdown.CertCell.SideTrace.harmonicPressureFlip`: the proposition
  `HarmonicPressureFlipHolds`: for a periodic pressure `Pg` with
  `Pg τ (flipPoint y) = flipPoint (Pg τ y)` almost everywhere and every `ν`, the fields
  `harmonicCos ν Pg` and `harmonicSin ν Pg` satisfy the same identity for almost every `y`.
* **general lemma** `Breakdown.CertCell.SideTrace.Internal.HarmonicFlip.weighted_integral_flip`: for
  a field with the symmetry almost everywhere and any weight `w`,
  `∫₀¹ w(τ) f(τ, flipPoint y) dτ = flipPoint (∫₀¹ w(τ) f(τ, y) dτ)` for almost every `y`.
* **general lemma** `Breakdown.CertCell.SideTrace.Internal.HarmonicFlip.ae_slices_of_ae_prod`: the
  symmetry for almost every `(τ, y)` gives, for almost every `y`, the symmetry for almost
  every `τ`.
* **definition** `Breakdown.CertCell.SideTrace.Internal.HarmonicFlip.flipLinearEquiv`, with
  `Breakdown.CertCell.SideTrace.Internal.HarmonicFlip.flipLinearEquiv_apply`: the reflection as
  a continuous linear equivalence of `ℝ³`.

The module has 4 private lemmas on the coordinates of the reflected point.

## Relations

`Breakdown.CertCell.SideTrace.HarmonicPressureFlipHolds` is defined in
`NavierStokes.Unforced.CertCell.BridgeTraceStatements`.
`Breakdown.CertCell.planeTraceFacts_closed` (`NavierStokes.Unforced.CertCell.CellLayerClosed`)
uses `harmonicPressureFlip`.

## What stays open

Nothing: the statement is proved as stated. The periodic pressure hypothesis of the
proposition is not used in the proof.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace SideTrace

namespace Internal

namespace HarmonicFlip

private theorem flipPoint_coord (y : Space) (i : Fin 3) :
    flipPoint y i = if i = 0 then y i else -y i := by
  fin_cases i
  · simp [flip_coord_zero]
  · simp [flip_coord_one]
  · simp [flip_two]

def flipLinearEquiv : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := flipPoint
      invFun := flipPoint
      map_add' := fun x z => by
        ext i
        simp only [flipPoint_coord, PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun c x => by
        ext i
        simp only [flipPoint_coord, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> ring
      left_inv := fun x => by
        ext i
        simp only [flipPoint_coord]
        split_ifs <;> simp
      right_inv := fun x => by
        ext i
        simp only [flipPoint_coord]
        split_ifs <;> simp }

theorem flipLinearEquiv_apply (y : Space) : flipLinearEquiv y = flipPoint y := rfl

/-- If `f τ (flipPoint y) = flipPoint (f τ y)` for almost every `(τ, y)`, then for almost every `y`
the identity holds for almost every `τ`. -/
theorem ae_slices_of_ae_prod {f : ℝ → Space → Space}
    (h : ∀ᵐ z : ℝ × Space, f z.1 (flipPoint z.2) = flipPoint (f z.1 z.2)) :
    ∀ᵐ y : Space, ∀ᵐ τ : ℝ, f τ (flipPoint y) = flipPoint (f τ y) := by
  have hs : ∀ᵐ w : Space × ℝ, f w.2 (flipPoint w.1) = flipPoint (f w.2 w.1) :=
    (Measure.measurePreserving_swap (μ := (volume : Measure Space)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod hs

/-- Let `f τ (flipPoint y) = flipPoint (f τ y)` for almost every `(τ, y)`. Then for any weight `w`,
`∫₀¹ w(τ) f(τ, flipPoint y) dτ = flipPoint (∫₀¹ w(τ) f(τ, y) dτ)` for almost every `y`. -/
theorem weighted_integral_flip {f : ℝ → Space → Space} (w : ℝ → ℝ)
    (h : ∀ᵐ z : ℝ × Space, f z.1 (flipPoint z.2) = flipPoint (f z.1 z.2)) :
    ∀ᵐ y : Space, (∫ τ in Set.Icc (0 : ℝ) 1, w τ • f τ (flipPoint y))
      = flipPoint (∫ τ in Set.Icc (0 : ℝ) 1, w τ • f τ y) := by
  filter_upwards [ae_slices_of_ae_prod h] with y hy
  have hr : ∀ᵐ τ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      w τ • f τ (flipPoint y) = flipLinearEquiv (w τ • f τ y) := by
    filter_upwards [ae_restrict_of_ae hy] with τ hτ
    rw [map_smul, flipLinearEquiv_apply, hτ]
  rw [integral_congr_ae hr, ContinuousLinearEquiv.integral_comp_comm, flipLinearEquiv_apply]

end HarmonicFlip

end Internal

/-- The proposition `HarmonicPressureFlipHolds`. For a periodic pressure `Pg` with
`Pg τ (flipPoint y) = flipPoint (Pg τ y)` almost everywhere and every integer `ν`, the fields
`harmonicCos ν Pg` and `harmonicSin ν Pg` commute with `flipPoint` at almost every `y`. -/
theorem harmonicPressureFlip : HarmonicPressureFlipHolds := by
  intro Pg _ hflip ν
  refine ⟨?_, ?_⟩
  · filter_upwards [Internal.HarmonicFlip.weighted_integral_flip
      (fun τ => Real.cos (2 * Real.pi * ν * τ)) hflip] with y hy
    simpa only [CellCalculus.harmonicCos] using hy
  · filter_upwards [Internal.HarmonicFlip.weighted_integral_flip
      (fun τ => Real.sin (2 * Real.pi * ν * τ)) hflip] with y hy
    simp only [CellCalculus.harmonicSin]
    rw [hy, ← Internal.HarmonicFlip.flipLinearEquiv_apply, ← Internal.HarmonicFlip.flipLinearEquiv_apply,
      map_neg]

end SideTrace

end CertCell

end Breakdown
