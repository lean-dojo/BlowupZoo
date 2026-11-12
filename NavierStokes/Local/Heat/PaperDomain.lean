/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Local.Angular.Growth

/-!
# A common local domain for the paper's heat-exterior formula

The constants of Theorem 3.1 for the selected solution are the scale
bound `q∗`, the inner edge `Xa` of the active annulus, and an exterior edge
`Xext` beyond the annulus and the base exterior radius. As in Step 4 of
Proposition 9.9 (Section 9.5), every point with `q < q∗` and `X ≥ Xext`
lies in the exterior of all correction stages and in the Cartesian exterior
of the slow base, where (3.5) holds.

## Main definitions

* `qstar`, `innerEdge`, `outerEdge`: the constants `q∗`, `Xa` and `Xext`.
* `similarityRadius`: the similarity radius `X`.

## Main results

* `exterior_conditions`, `exterior_conditions_eventually`: points with
  `q < q∗` and `X ≥ Xext` lie in every exterior.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Theorem 3.1: the constants `q∗`, `Xa`, `Xext` and the exterior formula (3.5); the proof of
  Proposition 9.9, Step 4.
-/

noncomputable section

namespace NavierStokes.LocalPaperDomain

open Set Filter ProblemStatement CorrectionInitialization
open scoped Topology

/-- The dyadic band beyond which the selected correction stages carry no residual. -/
def residualBand : ℕ :=
  SelectedCandidateConstruction.residualBand SelectedCandidateConstruction.selectedBudget
    SelectedCandidateConstruction.selectedThreshold

/-- The scale bound `q∗`, small enough for the residual band and for the zeroth cutoff to be on its
plateau. -/
def qstar (a : ℕ → ℕ) : ℝ :=
  min (ChartScales.Q residualBand) ((1 / 2) / (|(a 0 : ℝ)| + 1))

/-- The inner edge `Xa`, the left edge of the active annulus. -/
def innerEdge : ℝ := NominalConeAssembly.activeLeft SelectedPrimary.nominal

/-- The exterior edge `Xext`, one beyond the annulus, its inner edge and the base exterior radius.
-/
def outerEdge : ℝ :=
  max innerEdge (max (NominalConeAssembly.activeRight SelectedPrimary.nominal)
    (BaseExterior.nominalExteriorRadius SelectedPrimary.nominal)) + 1

/-- The similarity radius `X = s / q` with `s = r² / 2`. -/
def similarityRadius (w : SpaceTime) : ℝ :=
  AxisymmetricFields.radialEnergy w.2 / PhysicalWaveSum.physicalQ SelectedPrimary.h w

/-- The scale bound `q∗` is positive. -/
theorem qstar_pos (a : ℕ → ℕ) : 0 < qstar a :=
  lt_min (ChartScales.Q_pos _) (div_pos (by norm_num) (by positivity))

/-- The inner edge is positive. -/
theorem innerEdge_pos : 0 < innerEdge := NominalConeAssembly.activeLeft_pos _

/-- The inner edge lies below the exterior edge. -/
theorem innerEdge_lt_outerEdge : innerEdge < outerEdge := by
  have := le_max_left innerEdge
    (max (NominalConeAssembly.activeRight SelectedPrimary.nominal)
      (BaseExterior.nominalExteriorRadius SelectedPrimary.nominal))
  dsimp only [outerEdge]
  linarith

/-- Points with `q < q∗` and `X ≥ Xext` lie in the stage exterior and the base exterior, and the
zeroth cutoff is on its plateau there. -/
theorem exterior_conditions {a : ℕ → ℕ} {w : SpaceTime} (ht : w.1 < 1)
    (hq : PhysicalWaveSum.physicalQ SelectedPrimary.h w < qstar a)
    (hX : outerEdge ≤ similarityRadius w) :
    w ∈ SelectedExteriorPrefix.exteriorDomain residualBand ∧
      w ∈ BaseExterior.cartesianExterior SelectedPrimary.h
        (BaseExterior.nominalExteriorRadius SelectedPrimary.nominal) ∧
      |(a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h w| < 1 / 2 := by
  have hright : NominalConeAssembly.activeRight SelectedPrimary.nominal < similarityRadius w := by
    have h1 := le_max_left (NominalConeAssembly.activeRight SelectedPrimary.nominal)
      (BaseExterior.nominalExteriorRadius SelectedPrimary.nominal)
    have h2 := le_max_right innerEdge
      (max (NominalConeAssembly.activeRight SelectedPrimary.nominal)
        (BaseExterior.nominalExteriorRadius SelectedPrimary.nominal))
    dsimp only [outerEdge] at hX
    linarith
  have hext : BaseExterior.nominalExteriorRadius SelectedPrimary.nominal < similarityRadius w := by
    have h1 := le_max_right (NominalConeAssembly.activeRight SelectedPrimary.nominal)
      (BaseExterior.nominalExteriorRadius SelectedPrimary.nominal)
    have h2 := le_max_right innerEdge
      (max (NominalConeAssembly.activeRight SelectedPrimary.nominal)
        (BaseExterior.nominalExteriorRadius SelectedPrimary.nominal))
    dsimp only [outerEdge] at hX
    linarith
  refine ⟨SelectedExteriorPrefix.mem_exteriorDomain.mpr ⟨ht,
    hq.trans_le (min_le_left _ _), ?_⟩, ⟨ht, hext⟩, ?_⟩
  · intro ha
    exact (not_le_of_gt hright) ha.2
  · have hpos := PhysicalWaveSum.physicalQ_pos SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half ht
    have hδ := (lt_div_iff₀ (show 0 < |(a 0 : ℝ)| + 1 by positivity)).mp
      (hq.trans_le (min_le_right _ _))
    rw [abs_mul, abs_of_pos hpos]
    nlinarith

/-- The three strict exterior conditions persist on a neighborhood. -/
theorem exterior_conditions_eventually {a : ℕ → ℕ} {w : SpaceTime}
    (hw : w ∈ SelectedExteriorPrefix.exteriorDomain residualBand)
    (he : w ∈ BaseExterior.cartesianExterior SelectedPrimary.h
      (BaseExterior.nominalExteriorRadius SelectedPrimary.nominal))
    (hc : |(a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h w| < 1 / 2) :
    ∀ᶠ z in 𝓝 w,
      z ∈ SelectedExteriorPrefix.exteriorDomain residualBand ∧
      z ∈ BaseExterior.cartesianExterior SelectedPrimary.h
        (BaseExterior.nominalExteriorRadius SelectedPrimary.nominal) ∧
      |(a 0 : ℝ) * PhysicalWaveSum.physicalQ SelectedPrimary.h z| < 1 / 2 := by
  have hq := (PhysicalWaveSum.physicalQ_smoothAt SelectedPrimary.outgoing.data.h_pos
    SelectedPrimary.outgoing.data.h_lt_half he.1).continuousAt
  filter_upwards [(SelectedExteriorPrefix.exteriorDomain_open residualBand).mem_nhds hw,
    (BaseExterior.cartesianExterior_isOpen SelectedPrimary.outgoing.data.h_pos
      SelectedPrimary.outgoing.data.h_lt_half _).mem_nhds he,
    ((hq.const_mul (a 0 : ℝ)).abs).eventually_lt_const hc] with z hz hez hcz
  exact ⟨hz, hez, hcz⟩

end NavierStokes.LocalPaperDomain
