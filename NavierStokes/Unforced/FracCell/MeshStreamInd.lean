/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.MeshDefs
public import NavierStokes.Unforced.FracCell.SegmentIndependenceParts

/-!
# The stream value does not depend on the strip used to define it

The stream value at `(r, z)` is a strip moment of the axisymmetric mode of the axial velocity,
between the height `z` and a second height. By
`Breakdown.CellCert.CellCoordinates.streamIndependence_holds` the second height does not matter: for
an admissible `x`, a layout of the same order, `cr > 0` and `oz, oz' ≠ cz`, the moment over
`[0, cr]` at the level `cz` is the same for `oz` and `oz'`.
`NavierStokes.Unforced.FracCell.MeshFluxHeight` and `NavierStokes.Unforced.FracCell.FinalChain` use
it.

## Motivation

The stream value at a point `(r, z)` is written as a strip moment: an integral over a strip
between the height `z` and a second height, which stands for the trace of the axial velocity
on the disc of radius `r`. Different cells use different strips. This module proves that the
value is the same for every second height. It serves the analogue with fractional
dissipation (question `unforced`), and the cell layer of the unforced chain reaches it too.

## The idea

For a function `F` with weak derivative `dF` in `z`, the height strip moment at the level `m`
with the opposite level `o` integrates `F/(m - o) + ((z - o)/(m - o)) dF` over the strip. Take
a level `l` below and a level `u` above `m`. The two integrands, extended by zero, glue to the
derivative in `z` of `F` times a tent function that is `1` at `m` and `0` at `l` and `u`, so
the weak derivative identity gives that the two moments agree. Two levels on the same side
are compared through a level on the other side. The pair of the axial velocity mode and its
`z` derivative is a weak pair for the weight `r`.

## Main results

* **all** `Breakdown.CellCert.CellCoordinates.streamIndependence_holds`:
  `StreamIndependenceStatement` holds: for an admissible `x`, a layout of the order of `c`,
  `cr > 0` and `oz, oz' ≠ cz`, the height strip moment of the axisymmetric axial velocity over
  `[0, cr]` at the level `cz` is the same with the opposite levels `oz` and `oz'`.
* **general lemma** `Breakdown.CellCert.CellCoordinates.MeshStreamInd.other_indep`: a function of
  the opposite level that takes equal values below and above `c` takes equal values at any two
  levels different from `c`.
* **general lemma** `Breakdown.CellCert.CellCoordinates.MeshStreamInd.weightedPair_of_unit`: a
  height weak pair for the weight `1` is a height weak pair for the weight `r`.

## Relations

`Breakdown.CellCert.CellCoordinates.StreamIndependenceStatement` is defined in
`NavierStokes.Unforced.FracCell.MeshDefs`. The weak pairs of the modes come from
`NavierStokes.Unforced.FracCell.SegmentIndependenceParts`. The result is used by
`NavierStokes.Unforced.FracCell.MeshFluxHeight`,
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` and
`NavierStokes.Unforced.FracCell.FinalChain`; the lemmas are used by
`NavierStokes.Unforced.CertCell.RowsMatchKeyFlux` and
`NavierStokes.Unforced.CertCell.RowsMatchTrace`.

The module uses the shared lemma `Breakdown.CellCert.CellFormula.strip_tent` of
`NavierStokes.Unforced.FracCell.SegmentIndependenceParts`.

## What stays open

Nothing: the statement is proved for every admissible field.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown.CellCert.CellCoordinates

open SteadyCert Assembly CellAnalysis CellFormula

namespace MeshStreamInd

/-- A height weak pair for the weight `1` is a height weak pair for the weight `r`. -/
theorem weightedPair_of_unit {F dF : ℝ × ℝ → ℂ} (h : IsHeightWeakPair (fun _ => 1) F dF) :
    IsHeightWeakPair (fun r => r) F dF := by
  refine ⟨fun R Z => ?_, h.2.1, h.2.2⟩
  have hK : IsCompact (Set.Icc (-R) R ×ˢ Set.Icc (-Z) Z) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨h1, h2⟩ := h.1 R Z
  simp only [Complex.ofReal_one, one_mul] at h1 h2
  refine ⟨?_, ?_⟩
  · have := h1.continuousOn_mul (g := fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)) (by fun_prop) hK
    exact this
  · have := h2.continuousOn_mul (g := fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)) (by fun_prop) hK
    exact this

/-- A function `M` of a level with `M l = M u` whenever `l < c < u` takes equal values at any two
levels `o`, `o'` different from `c`. -/
theorem other_indep {M : ℝ → ℂ} {c o o' : ℝ} (htent : ∀ l u, l < c → c < u → M l = M u)
    (ho : o ≠ c) (ho' : o' ≠ c) : M o = M o' := by
  rcases lt_or_gt_of_ne ho with h1 | h1 <;> rcases lt_or_gt_of_ne ho' with h2 | h2
  · rw [htent o (c + 1) h1 (by linarith), htent o' (c + 1) h2 (by linarith)]
  · exact htent o o' h1 h2
  · exact (htent o' o h2 h1).symm
  · rw [← htent (c - 1) o (by linarith) h1, htent (c - 1) o' (by linarith) h2]

end MeshStreamInd

open MeshStreamInd in
theorem streamIndependence_holds : StreamIndependenceStatement := by
  intro k N c x hx L hL cr cz oz oz' _ hoz hoz'
  have hw : IsHeightWeakPair (fun r => r) (L.velMode 0 x 2) (L.gradModeOf 0 x 2 2) :=
    weightedPair_of_unit (segment_modes_weak c x hx L hL 0 2).2.1
  refine other_indep (M := fun o => heightStripMoment cz o 0 cr (fun r => r) (L.velMode 0 x 2)
    (L.gradModeOf 0 x 2 2) (fun _ => 1)) ?_ hoz hoz'
  intro l u hl hu
  exact CellFormula.strip_tent hw continuous_id continuous_const hl hu

end Breakdown.CellCert.CellCoordinates
