/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.GaugePlaneOddZero

/-!
# Keys of angular index zero that are odd under the reflection vanish on the plane z = 0

A mode of angular index zero is mapped to itself by the reflection `z ↦ −z`, so its data on the
plane `z = 0` that are odd under the reflection must vanish. The main result is
`Breakdown.CertCell.TreeEntry.fieldPlaneOddZero_of`: if `StripDataFlipAxisHolds`,
`CornerDataFlipAxisHolds` and two more statements hold, then every tree entry `T` satisfies
`TreeEntry.FieldPlaneOddZero`. That is, for fields with `GaugeKey.fieldHyp`,
`keyHarmonic T.keyLayout (labelTime ι) v G H Pg key = 0` for a key with `PlaneOddOmitted ι key` in
the closed half plane. `Breakdown.CertCell.fieldGauge_closed` supplies the four statements.

## Motivation

A mode of angular index zero is mapped to itself by the reflection `z ↦ −z`. Its data on the
plane `z = 0` that are odd under the reflection must then vanish, and the tree has no
variable for them. This module proves that these key values are zero. It is one of the four
inputs of the gauge statement of the cell layer (question `unforced`).

## The idea

Let `ν` be even and the key have angular index zero, plane sign `−1`, and lie in the closed
half plane. Unfold the key: a velocity key or a gradient key on a segment of `z = 0` is a
strip moment, a corner key is a corner moment, and the stream key is a strip moment of the
axial velocity from the axis. Each is the cosine part plus `i` times the sine part of a
moment of the mode `(ν, 0)`. The reflected index of `(ν, 0)` is `(ν, 0)`, so the statements on
reflected strip and corner moments say that the moment equals minus itself. The three cases
are the lemmas of `NavierStokes.Unforced.CertCell.GaugePlaneOddZero`.

## Main results

* **all** `Breakdown.CertCell.TreeEntry.fieldPlaneOddZero_of`: if `StripDataFlipAxisHolds`,
  `CornerDataFlipAxisHolds`, `HarmonicLiftStatement` and `PeriodicSecondOrderHolds` hold, then
  every tree entry `T` satisfies `T.FieldPlaneOddZero`: for fields with `fieldHyp`, a label `ι`
  and a key with `PlaneOddOmitted ι key` and `KeyInHalfPlane key`,
  `keyHarmonic T.keyLayout (labelTime ι) v G H Pg key = 0`.
* **all** `Breakdown.CertCell.PlaneOdd.Internal.keyHarmonic_planeOdd`: under the four
  statements, for a perturbation with the reflection symmetry, an even `ν` and a key with
  angular index zero, plane sign `−1`, in the half plane, `keyHarmonic L ν v G H Pg key = 0`.
* **general lemma** `Breakdown.CertCell.PlaneOdd.Internal.keyHarmonic_velocity`,
  `Breakdown.CertCell.PlaneOdd.Internal.keyHarmonic_gradient`,
  `Breakdown.CertCell.PlaneOdd.Internal.keyHarmonic_corner`,
  `Breakdown.CertCell.PlaneOdd.Internal.keyHarmonic_stream`: the four kinds of key on the plane
  `z = 0`, for the angular index zero, written as the cosine part plus `i` times the sine part
  of a strip moment or a corner moment of the time harmonics.

## Relations

The propositions are defined in `NavierStokes.Unforced.CertCell.GaugePlaneFlipFacts` and
`NavierStokes.Unforced.CertCell.GaugeKeyStatements`. The vanishing of the moments is
`Breakdown.CertCell.PlaneOdd.Internal.strip_velocity_zero`,
`Breakdown.CertCell.PlaneOdd.Internal.strip_gradient_zero` and
`Breakdown.CertCell.PlaneOdd.Internal.corner_zero`. `Breakdown.CertCell.fieldGauge_closed`
(`NavierStokes.Unforced.CertCell.CellLayerClosed`) supplies the four statements.

## What stays open

The four statements are hypotheses here; `NavierStokes.Unforced.CertCell.CellLayerClosed`
proves them. The reflection symmetry of the perturbation is part of the mode class of the
cell hypothesis.
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown

namespace CertCell

namespace PlaneOdd.Internal

open SteadyCert CellCert CellCert.Assembly CellCert.CellAnalysis CellCert.CellFormula CellCert.CellEnergy
open CellCert.CellCoordinates CellCalculus LocalField PlaneFlipFacts

theorem keyHarmonic_velocity (L : CellLayout) (ν : ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (lo hi : ℝ) (t : ℕ → ℕ → ℝ)
    (a : Fin 3) (d : ℕ) :
    keyHarmonic L ν v G H Pg (SkeletonKey.velocity 0 false 0 lo hi t a d)
      = heightStripMoment 0 (0 + 1) lo hi (fun _ => 1) (fun p => modeVec L.order 0 (harmonicCos ν v) p.1 p.2 a)
          (gradMode L.order 0 (harmonicCos ν G) a 2) ((keySeg false 0 lo hi t).test d)
        + Complex.I * heightStripMoment 0 (0 + 1) lo hi (fun _ => 1)
          (fun p => modeVec L.order 0 (harmonicSin ν v) p.1 p.2 a)
          (gradMode L.order 0 (harmonicSin ν G) a 2) ((keySeg false 0 lo hi t).test d) := rfl

theorem keyHarmonic_gradient (L : CellLayout) (ν : ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (lo hi : ℝ) (t : ℕ → ℕ → ℝ)
    (a : Fin 3) (d : ℕ) :
    keyHarmonic L ν v G H Pg (SkeletonKey.gradient 0 false 0 lo hi t a d)
      = heightStripMoment 0 (0 + 1) lo hi (fun r => r) (gradMode L.order 0 (harmonicCos ν G) a 2)
          (modeThird L.order 0 (harmonicCos ν H) a 2 2) ((keySeg false 0 lo hi t).test d)
        + Complex.I * heightStripMoment 0 (0 + 1) lo hi (fun r => r) (gradMode L.order 0 (harmonicSin ν G) a 2)
          (modeThird L.order 0 (harmonicSin ν H) a 2 2) ((keySeg false 0 lo hi t).test d) := rfl

theorem keyHarmonic_corner (L : CellLayout) (ν : ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (r : ℝ) (a : Fin 3) :
    keyHarmonic L ν v G H Pg (SkeletonKey.corner 0 (r, 0) a)
      = cornerMoment r (r + 1) 0 (0 + 1) (fun p => modeVec L.order 0 (harmonicCos ν v) p.1 p.2 a)
          (gradMode L.order 0 (harmonicCos ν G) a 0) (gradMode L.order 0 (harmonicCos ν G) a 2)
          (modeThird L.order 0 (harmonicCos ν H) a 0 2)
        + Complex.I * cornerMoment r (r + 1) 0 (0 + 1) (fun p => modeVec L.order 0 (harmonicSin ν v) p.1 p.2 a)
          (gradMode L.order 0 (harmonicSin ν G) a 0) (gradMode L.order 0 (harmonicSin ν G) a 2)
          (modeThird L.order 0 (harmonicSin ν H) a 0 2) := rfl

theorem keyHarmonic_stream (L : CellLayout) (ν : ℤ) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (Pg : ℝ → Space → Space) (r : ℝ) :
    keyHarmonic L ν v G H Pg (SkeletonKey.stream (r, 0))
      = heightStripMoment 0 (0 + 1) 0 r (fun r => r) (fun p => modeVec L.order 0 (harmonicCos ν v) p.1 p.2 2)
          (gradMode L.order 0 (harmonicCos ν G) 2 2) (fun _ => 1)
        + Complex.I * heightStripMoment 0 (0 + 1) 0 r (fun r => r)
          (fun p => modeVec L.order 0 (harmonicSin ν v) p.1 p.2 2)
          (gradMode L.order 0 (harmonicSin ν G) 2 2) (fun _ => 1) := rfl

/-- If four statements of the cell layer hold, a key of angular index zero and plane sign `−1` in
the half plane has `keyHarmonic L ν v G H Pg key = 0`. The statements are `StripDataFlipAxisHolds`,
`CornerDataFlipAxisHolds`, `HarmonicLiftStatement` and `PeriodicSecondOrderHolds`. Here `ν` is even
and `(v, G, H, g)` is a perturbation whose symmetries contain the flip `flipPoint` with time shift
zero. -/
theorem keyHarmonic_planeOdd (hS : StripDataFlipAxisHolds) (hC : CornerDataFlipAxisHolds)
    (hL : HarmonicLiftStatement) (hP : PeriodicSecondOrderHolds) (L : CellLayout) {Γ : Set Symmetry} {P : ℝ}
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {g : ℝ → Space → Space}
    (hp : IsPerturbation Γ P v G H g) (hf : ∃ γ ∈ Γ, (∀ y, γ.1 y = flipPoint y) ∧ γ.2 = 0)
    (Pg : ℝ → Space → Space) {ν : ℤ} (hν : Even ν) (key : SkeletonKey)
    (hm : GaugeKey.keyMode key = some 0) (hs : GaugeKey.planeSign key = some (-1))
    (hg : GaugeKey.KeyInHalfPlane key) : keyHarmonic L ν v G H Pg key = 0 := by
  have h1 : (0 : ℝ) < 0 + 1 := by norm_num
  cases key with
  | velocity n rad lev lo hi t a d =>
    simp only [GaugeKey.keyMode, Option.some.injEq] at hm
    subst hm
    simp only [GaugeKey.planeSign] at hs
    by_cases hrl : rad = false ∧ lev = 0
    · rw [ite_eq_left hrl] at hs
      obtain ⟨rfl, rfl⟩ := hrl
      have ha : frameSign a = -1 := Option.some.inj hs
      have hlo : 0 ≤ lo := by simpa [GaugeKey.KeyInHalfPlane] using hg
      rw [keyHarmonic_velocity]
      exact strip_velocity_zero hS hL hP hp hf L.order hν a ha hlo h1 continuous_const (CellCert.CellFormula.test_continuous _ d)
    · rw [ite_eq_right hrl] at hs
      exact absurd hs (by simp)
  | gradient n rad lev lo hi t a d =>
    simp only [GaugeKey.keyMode, Option.some.injEq] at hm
    subst hm
    simp only [GaugeKey.planeSign] at hs
    by_cases hrl : rad = false ∧ lev = 0
    · rw [ite_eq_left hrl] at hs
      obtain ⟨rfl, rfl⟩ := hrl
      have ha : frameSign a = 1 := by
        have := Option.some.inj hs
        linarith
      have hlo : 0 ≤ lo := by simpa [GaugeKey.KeyInHalfPlane] using hg
      rw [keyHarmonic_gradient]
      exact strip_gradient_zero hS hL hP hp hf L.order hν a ha hlo h1 (CellCert.CellFormula.test_continuous _ d)
    · rw [ite_eq_right hrl] at hs
      exact absurd hs (by simp)
  | pressure n rad lev lo hi t d =>
    simp only [GaugeKey.planeSign] at hs
    by_cases hrl : rad = false ∧ lev = 0
    · rw [ite_eq_left hrl] at hs
      have := Option.some.inj hs
      norm_num at this
    · rw [ite_eq_right hrl] at hs
      exact absurd hs (by simp)
  | corner n p a =>
    simp only [GaugeKey.keyMode, Option.some.injEq] at hm
    subst hm
    obtain ⟨r, z⟩ := p
    simp only [GaugeKey.planeSign] at hs
    by_cases hz : z = 0
    · subst hz
      rw [ite_eq_left rfl] at hs
      have ha : frameSign a = -1 := Option.some.inj hs
      have hr : 0 < r := by simpa [GaugeKey.KeyInHalfPlane] using hg
      rw [keyHarmonic_corner]
      exact corner_zero hC hL hP hp hf L.order hν a ha hr h1
    · rw [ite_eq_right hz] at hs
      exact absurd hs (by simp)
  | stream p =>
    obtain ⟨r, z⟩ := p
    simp only [GaugeKey.planeSign] at hs
    by_cases hz : z = 0
    · subst hz
      have ha : frameSign (2 : Fin 3) = -1 := by simp [frameSign]
      rw [keyHarmonic_stream]
      exact strip_velocity_zero hS hL hP hp hf L.order hν 2 ha (hi := r) le_rfl h1 (wt := fun r => r)
        continuous_id continuous_const
    · rw [ite_eq_right hz] at hs
      exact absurd hs (by simp)
  | private_ =>
    simp [GaugeKey.keyMode] at hm

end PlaneOdd.Internal

namespace TreeEntry

open CellCalculus PlaneFlipFacts

/-- Keys of angular index zero that are odd under the reflection have the value zero on the plane
`z = 0`. If `StripDataFlipAxisHolds`, `CornerDataFlipAxisHolds`, `HarmonicLiftStatement` and
`PeriodicSecondOrderHolds` hold, then every tree entry `T` satisfies `TreeEntry.FieldPlaneOddZero`:
for fields with `fieldHyp`, a label `ι` and a key with `PlaneOddOmitted ι key` and
`KeyInHalfPlane key`, `keyHarmonic T.keyLayout (labelTime ι) v G H Pg key = 0`. The proof is
`keyHarmonic_planeOdd` applied to the perturbation and the reflection symmetry in `fieldHyp`, with
`labelTime ι` even because `ι.1 = 0`. -/
theorem fieldPlaneOddZero_of (hS : StripDataFlipAxisHolds) (hC : CornerDataFlipAxisHolds)
    (hL : HarmonicLiftStatement) (hP : PeriodicSecondOrderHolds) {k : ℕ} {C : Type} {nE nM : ℕ}
    {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} (T : TreeEntry D R) : T.FieldPlaneOddZero := by
  intro q v G H g Pg hyp ι key hodd hgeo
  obtain ⟨-, hmc, hpert, -, -⟩ := hyp
  obtain ⟨h1, hm, hs⟩ := hodd
  have hν : Even (labelTime ι) := ⟨ι.2, by simp only [labelTime, h1]; ring⟩
  exact PlaneOdd.Internal.keyHarmonic_planeOdd hS hC hL hP T.keyLayout hpert hmc.flip Pg hν key hm hs hgeo

end TreeEntry

end CertCell

end Breakdown
