/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowsMatchTracePairs
public import NavierStokes.Unforced.FracCell.SegmentIndependenceParts
public import NavierStokes.Unforced.FracCell.CornerIndependenceParts
public import NavierStokes.Unforced.FracCell.MeshStreamInd

/-!
# Traces of a field with weak derivatives do not depend on the strip used to compute them

A cell computes the trace of a mode on a side by an integral over a strip that reaches to the
opposite side, and cells that share the side use different strips.
`Breakdown.CertCell.Assembly.harmonicTraceIndependence_of_lift` shows that all strips give the same
moments: it deduces `HarmonicTraceIndependence D` from `PlaneFlipFacts.PeriodicSecondOrderHolds` and
`HarmonicLiftStatement`. The statement covers segments, corners and stream values of the cosine and
sine harmonics. `Breakdown.CertCell.cellLayerParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerClosed` uses the theorem.

## Motivation

A cell computes the trace of a mode on one of its sides by an integral over a strip that
reaches to the opposite side. Two cells that share the side use different strips, and the
key layout of the tree uses a third one. This module proves that all of them give the same
moments, for segments, corners and stream values (`HarmonicTraceIndependence`). It serves
the key rows in the proof that the rows match the fields, for the tree certificate
of the cell layer (question `unforced`).

## The idea

Let `(F, dF)` be a pair on the half plane with `dF` the weak `r`-derivative of `F`
(`IsRadialWeakPair`). For `l < m < u` the strip moments on `r = m` computed from the strip
`[l, m]` and from the strip `[m, u]` agree: their difference is the pairing of the weak
derivative identity with the tent function that rises from `0` at `l` to `1` at `m` and
falls to `0` at `u`. From this the moment is the same for any two opposite
levels on either side. The same holds in `z`, and for the mixed second
derivative at a corner, where the two directions are moved one after the other
(`corner_normal`). The stream moment is a height strip moment with the weight `r`. The
velocity, gradient and pressure modes of a local field of second order with a gradient
field as pressure gradient form such pairs. The independence lemmas are those of the
fractional folders; this module applies them to the modes.

## Main results

* **all** `Breakdown.CertCell.Assembly.harmonicTraceIndependence_of_lift`: from
  `PlaneFlipFacts.PeriodicSecondOrderHolds` and `HarmonicLiftStatement`, the statement
  `HarmonicTraceIndependence D` for all cell layer data `D`.
* **all** `Breakdown.CertCell.Assembly.Internal.TraceLocal.trace_local`: for a field tuple
  `x` that is a local field of second order with a gradient field as pressure gradient and
  any layout `L`, the three independence statements of `HarmonicTraceIndependence` hold: for
  segments, for corner moments, and for the stream moment.

The other public declarations are steps, among them the weak pairs of the head pressure.

## Relations

The statement `Breakdown.CertCell.Assembly.HarmonicTraceIndependence` is defined in
`NavierStokes.Unforced.CertCell.RowsMatchKeyData`. The weak pairs of the modes come from
`NavierStokes.Unforced.CertCell.RowsMatchTracePairs`. The independence for segments is
`Breakdown.CellCert.CellFormula.moment_other_indep` of
`NavierStokes.Unforced.FracCell.SegmentIndependence`, for corners
`Breakdown.CellCert.CellFormula.corner_normal` of
`NavierStokes.Unforced.FracCell.CornerIndependence`; the tent lemma for the stream value is
in `NavierStokes.Unforced.FracCell.MeshStreamInd`. The theorem is used by
`NavierStokes.Unforced.CertCell.CellLayerClosed`.

## What stays open

That every perturbation is a periodic field of second order and the harmonic lift are
hypotheses of the theorem; they are proved in
`NavierStokes.Unforced.CertCell.CellLayerPartProofs` and
`NavierStokes.Unforced.CertCell.HarmonicProfiles`.
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown.CertCell.Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus CellCert.CellCoordinates LocalField

variable {k : ℕ} {C : Type} {nE nM : ℕ}

namespace Internal.TraceLocal

theorem wt_true {F dF : ℝ × ℝ → ℂ} (h : IsHeightWeakPair (fun r => r) F dF) :
    IsHeightWeakPair (fun r => if true then r else 1) F dF := by
  simpa using h

theorem wt_false {F dF : ℝ × ℝ → ℂ} (h : IsHeightWeakPair (fun _ => 1) F dF) :
    IsHeightWeakPair (fun r => if false then r else 1) F dF := by
  simpa using h

theorem head_radial {j : ℕ} (x : CellCert.Assembly.FieldTuple j) (hQ : SteadyCert.IsGradientField x.2.2.2.2)
    (L : CellLayout) (n : ℤ) : IsRadialWeakPair (headPressure L n x) (L.pressureGradMode n x 0) :=
  pres_radial hQ L.order n _

theorem head_height {j : ℕ} (x : CellCert.Assembly.FieldTuple j) (hQ : SteadyCert.IsGradientField x.2.2.2.2)
    (L : CellLayout) (n : ℤ) :
    IsHeightWeakPair (fun r => if true then r else 1) (headPressure L n x) (L.pressureGradMode n x 2) :=
  wt_true (pres_height hQ L.order n _ : IsHeightWeakPair (fun r => r) (headPressure L n x) (L.pressureGradMode n x 2))

/-- The traces of one local field do not depend on the strip used to compute them. For a tuple `x`
that is a local field of second order with a gradient field as pressure gradient and any layout `L`,
two face segments that differ only in the opposite level have the same velocity, gradient and head
pressure moments, the corner moments do not depend on the two opposite levels, and the stream moment
does not depend on its opposite level. The proof applies
`Breakdown.CellCert.CellFormula.moment_other_indep`, `Breakdown.CellCert.CellFormula.corner_normal`
and the tent lemma `Breakdown.CellCert.CellFormula.strip_tent` to the weak pairs of the modes, for
example `Internal.TraceLocal.vel_radial` and `corner_quad`. -/
theorem trace_local {j : ℕ} (x : CellCert.Assembly.FieldTuple j) (hs : IsLocalSecondOrderField x.1 x.2.1 x.2.2.1)
    (hQ : SteadyCert.IsGradientField x.2.2.2.2) (L : CellLayout) :
    (∀ (n : ℤ) (S S' : FaceSegment), IsFaceSegment S → IsFaceSegment S' → S.radial = S'.radial →
        S.level = S'.level → S.lo = S'.lo → S.hi = S'.hi → S.testCoef = S'.testCoef → (S.radial → S.level ≠ 0) →
        (S.radial → 0 ≤ min S.level S.other ∧ 0 ≤ min S'.level S'.other) → ∀ (a : Fin 3) (d : ℕ),
          S.moment false (L.velMode n x a) (L.gradModeOf n x a 0) (L.gradModeOf n x a 2) d =
            S'.moment false (L.velMode n x a) (L.gradModeOf n x a 0) (L.gradModeOf n x a 2) d ∧
          (if S.radial then S.moment true (L.gradModeOf n x a 0) (L.secondModeOf n x a 0 0)
              (L.secondModeOf n x a 0 2) d
            else S.moment true (L.gradModeOf n x a 2) (L.secondModeOf n x a 2 0) (L.secondModeOf n x a 2 2) d) =
          (if S'.radial then S'.moment true (L.gradModeOf n x a 0) (L.secondModeOf n x a 0 0)
              (L.secondModeOf n x a 0 2) d
            else S'.moment true (L.gradModeOf n x a 2) (L.secondModeOf n x a 2 0) (L.secondModeOf n x a 2 2) d) ∧
          S.moment true (headPressure L n x) (L.pressureGradMode n x 0) (L.pressureGradMode n x 2) d =
            S'.moment true (headPressure L n x) (L.pressureGradMode n x 0) (L.pressureGradMode n x 2) d) ∧
    (∀ (n : ℤ) (cr cz orr oz orr' oz' : ℝ), cr ≠ 0 → orr ≠ cr → oz ≠ cz → orr' ≠ cr → oz' ≠ cz →
        0 ≤ min cr orr → 0 ≤ min cr orr' → ∀ a : Fin 3,
          cornerMoment cr orr cz oz (L.velMode n x a) (L.gradModeOf n x a 0) (L.gradModeOf n x a 2)
              (L.secondModeOf n x a 0 2) =
            cornerMoment cr orr' cz oz' (L.velMode n x a) (L.gradModeOf n x a 0) (L.gradModeOf n x a 2)
              (L.secondModeOf n x a 0 2)) ∧
    (∀ (cr cz oz oz' : ℝ), 0 < cr → oz ≠ cz → oz' ≠ cz →
        heightStripMoment cz oz 0 cr (fun r => r) (L.velMode 0 x 2) (L.gradModeOf 0 x 2 2) (fun _ => 1)
          = heightStripMoment cz oz' 0 cr (fun r => r) (L.velMode 0 x 2) (L.gradModeOf 0 x 2 2) (fun _ => 1)) := by
  refine ⟨fun n S S' hS hS' hr hl hlo hhi htc hne hpos a d => ?_,
    fun n cr cz orr oz orr' oz' hcr h1 h2 h3 h4 hm hm' a => ?_, fun cr cz oz oz' _ hoz hoz' => ?_⟩
  · have hpos' : S.radial → S.level ≠ 0 ∧ 0 ≤ min S.level S.other ∧ 0 ≤ min S'.level S'.other :=
      fun h => ⟨hne h, hpos h⟩
    have I := Breakdown.CellCert.CellFormula.moment_other_indep S S' hr hl hlo hhi htc hS.other_ne hS'.other_ne hpos'
    have vr : IsRadialWeakPair (L.velMode n x a) (L.gradModeOf n x a 0) := vel_radial hs L.order n a
    have vh : IsHeightWeakPair (fun r => if false then r else 1) (L.velMode n x a) (L.gradModeOf n x a 2) :=
      wt_false (vel_height hs L.order n a : IsHeightWeakPair (fun _ => 1) (L.velMode n x a) (L.gradModeOf n x a 2))
    have gr : IsRadialWeakPair (L.gradModeOf n x a 0) (L.secondModeOf n x a 0 0) := grad_radial hs L.order n a
    have gh : IsHeightWeakPair (fun r => if true then r else 1) (L.gradModeOf n x a 2) (L.secondModeOf n x a 2 2) :=
      wt_true (grad_height hs L.order n a :
        IsHeightWeakPair (fun r => r) (L.gradModeOf n x a 2) (L.secondModeOf n x a 2 2))
    refine ⟨I false _ _ _ d (fun _ => vr) (fun _ => vh), ?_,
      I true _ _ _ d (fun _ => head_radial x hQ L n) (fun _ => head_height x hQ L n)⟩
    rw [← hr]
    by_cases h : S.radial
    · simp only [h, ite_true]
      exact I true _ _ _ d (fun _ => gr) (fun h' => absurd h h')
    · simp only [h]
      exact I true _ _ _ d (fun h' => absurd h' h) (fun _ => gh)
  · have hq : IsMixedWeakQuad (L.velMode n x a) (L.gradModeOf n x a 0) (L.gradModeOf n x a 2)
        (L.secondModeOf n x a 0 2) := corner_quad hs L.order n a
    have hcr0 : 0 < cr := lt_of_le_of_ne (le_trans hm (min_le_left _ _)) (Ne.symm hcr)
    rw [Breakdown.CellCert.CellFormula.corner_normal hq hcr0 hm h1 h2, Breakdown.CellCert.CellFormula.corner_normal hq hcr0 hm' h3 h4]
  · have hw : IsHeightWeakPair (fun r => r) (L.velMode 0 x 2) (L.gradModeOf 0 x 2 2) :=
      CellCert.CellCoordinates.MeshStreamInd.weightedPair_of_unit (vel_height hs L.order 0 2)
    exact CellCert.CellCoordinates.MeshStreamInd.other_indep
      (M := fun o => heightStripMoment cz o 0 cr (fun r => r) (L.velMode 0 x 2) (L.gradModeOf 0 x 2 2) (fun _ => 1))
      (fun _ _ hl hu => CellCert.CellFormula.strip_tent hw continuous_id continuous_const hl hu)
      hoz hoz'

end Internal.TraceLocal

/-- The traces of the harmonics of a perturbation do not depend on the strip, given two inputs. The
conclusion is `HarmonicTraceIndependence D`, and the inputs are
`PlaneFlipFacts.PeriodicSecondOrderHolds` and the harmonic lift `HarmonicLiftStatement`. The proof
takes from them that the cosine and sine harmonics are local fields of second order and applies
`trace_local` to `cosTuple` and `sinTuple`, whose pressure gradients are gradient fields because
`Pg` is a periodic pressure. -/
theorem harmonicTraceIndependence_of_lift (hP : PlaneFlipFacts.PeriodicSecondOrderHolds) (hL : HarmonicLiftStatement)
    (D : CellLayerData k C nE nM) : HarmonicTraceIndependence D := by
  intro q v G H g Pg hfh ν x hx L _
  obtain ⟨hc, hs, -⟩ := hL 0 v G H (hP _ _ v G H g hfh.2.2.1) ν
  have hPg : CellCalculus.IsPeriodicPressure Pg := hfh.2.2.2.1
  have hgc : SteadyCert.IsGradientField (harmonicCos ν Pg) := (hPg.harmonic_gradient ν).1
  have hgs : SteadyCert.IsGradientField (harmonicSin ν Pg) := (hPg.harmonic_gradient ν).2
  rcases hx with rfl | rfl
  · exact Internal.TraceLocal.trace_local (cosTuple ν v G H Pg) hc hgc L
  · exact Internal.TraceLocal.trace_local (sinTuple ν v G H Pg) hs hgs L

end Breakdown.CertCell.Assembly
