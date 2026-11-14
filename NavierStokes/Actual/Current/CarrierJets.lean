/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Primary.PhaseJetBounds
import NavierStokes.Actual.Particular.PaddedBackground
import NavierStokes.Waves.Physical.LocalCopyBounds
import NavierStokes.Actual.Particular.Coherence.StageControls

/-!
# Uniform phase jets for the current-chart copies

The current-chart phase and its carrier-weighted version are the selected common phase
read in the free-angle native coordinates. The oscillatory factor of each harmonic copy
is the character of the weighted phase (`residualCarrier_character`). On every padded
control patch the weighted phase is smooth near each point
(`weightedPhase_smoothNear_controlPatch`), and its positive derivatives lose a fixed factor
`Q^(-2h)`, with constants chosen before the label and band
(`weightedPhase_positive_jets_controlPatch`). The phase value itself is unbounded and
no bound on it is claimed.
-/

open NavierStokes.CorrectionInitialization.SelectedPrimary (FullPoint)
open NavierStokes.SelectedParticularBackground (Native)

noncomputable section

namespace NavierStokes.SelectedCurrentCarrierJets

open Set Function Filter CorrectionInitialization
open scoped Topology ContDiff

/-- Signed labels. -/
abbrev Label (B N0 : ℕ) := SelectedPrimaryBounds.SignedLabel B N0

variable {B N0 : ℕ}

/-- The common phase in the current free-angle native coordinates. -/
noncomputable def phase (l : Label B N0) (n : ℕ) (z : Native) : ℝ :=
  (SelectedPrimary.chartCoefficients l.1 l.2).phase n
    (SelectedParticularBackground.nativeToFull z)

/-- The phase multiplied by the base carrier. -/
noncomputable def weightedPhase (l : Label B N0) (n : ℕ) (z : Native) : ℝ :=
  SelectedPhaseJetBounds.weightedPhase l n (SelectedParticularBackground.nativeToFull z)

/-- The weighted phase is the carrier times the phase. -/
theorem weightedPhase_eq (l : Label B N0) (n : ℕ) :
    weightedPhase l n = fun z ↦ (ChartScales.carrier SelectedPrimary.h n : ℝ) * phase l n z := rfl

/-- The oscillatory factor of the carrier block is the character of the weighted phase. -/
theorem residualCarrier_character
    (b : Label B N0 → CorrectionState.HarmonicBlock CorrectionStep.CyclePoint)
    (hb : ∀ l, LabelSumBounds.SameCarrier (b l) (SelectedParticularBackground.primaryBlock l))
    (j : ℤ) (l : Label B N0) (n : ℕ) :
    HarmonicCalculus.carrier ((SelectedParticularBackground.carrier b j l).frequency n)
      ((SelectedParticularBackground.carrier b j l).phase n) =
        PhysicalGraphBounds.character (j : ℝ) ∘ weightedPhase l n := by
  rw [congrFun (SelectedParticularBackground.carrier_phase b hb j l) n,
    SelectedParticularBackground.carrier_frequency b hb j l]
  funext z
  simp only [HarmonicCalculus.carrier, HarmonicCalculus.phaseFactor,
    PhysicalGraphBounds.character, PhysicalGraphBounds.phaseFactor, Function.comp_apply,
    weightedPhase_eq, phase, Complex.ofReal_mul]
  congr 1
  ring

/-- Padded cells are phase cells read through `nativeToFull`. -/
private theorem mem_cells_iff (n : ℕ) (i : SelectedPhaseJetBounds.CopyIndex B N0) (z : Native) :
    z ∈ ParticularPaddedBackground.cells n i ↔
      SelectedParticularBackground.nativeToFull z ∈ SelectedPhaseJetBounds.phaseCell n i := Iff.rfl

/-- On a control patch the weighted phase is smooth near each point. -/
theorem weightedPhase_smoothNear_controlPatch (l : Label B N0) (n : ℕ)
    (k : TorusInverse.Frequency) {z : Native}
    (hz : z ∈ SelectedParticularStageControls.controlPatch l n k) :
    LocalPhysicalCopyBounds.SmoothNear (weightedPhase l n) z := by
  let i : SelectedPhaseJetBounds.CopyIndex B N0 := (l,k)
  let x := SelectedParticularBackground.nativeToFull z
  have hx : x ∈ SelectedPhaseJetBounds.phaseCell n i :=
    (mem_cells_iff n i z).mp (SelectedParticularStageControls.controlPatch_subset_padded l n k hz)
  -- On the phase cell the weighted phase agrees near `x` with the carrier times the local
  -- phase, which is smooth on the analytic phase cell.
  have hfull :
      LocalPhysicalCopyBounds.SmoothNear (SelectedPhaseJetBounds.weightedPhase i.1 n) x := by
    let g : FullPoint → PhaseCalculus.Slow × ℝ := fun y ↦
      ((SelectedPrimaryBounds.fullCopy i.1 n i.2 y).1,
        (SelectedPrimaryBounds.fullCopy i.1 n i.2 y).2.2)
    have hg : ContDiff ℝ ∞ g := by
      have he : g = fun y ↦ SelectedPrimaryBounds.slotLinear i.1 n y +
          SelectedPrimaryBounds.slotOfNative (SelectedPrimaryBounds.copyPoint i.1 n i.2 0) :=
        funext (SelectedPrimaryBounds.slotCopy_affine i.1 n i.2)
      rw [he]
      exact (SelectedPrimaryBounds.slotLinear i.1 n).contDiff.add contDiff_const
    let U := g ⁻¹' SelectedPhaseJetBounds.jetDomain.carrier i.1
    have hU : IsOpen U := (SelectedPhaseJetBounds.jetDomain.isOpen i.1).preimage hg.continuous
    have hxU : x ∈ U := SelectedPhaseJetBounds.phaseCell_maps hx
    have hr : ContDiffOn ℝ ∞ (fun y ↦ SelectedPhaseJetBounds.nativeRemainder i.1 (g y)) U :=
      (SelectedPhaseJetBounds.nativeRemainder_polynomial.smooth i.1).comp
        hg.contDiffOn (fun _ hy ↦ hy)
    have hl : ContDiffOn ℝ ∞ (SelectedPhaseJetBounds.localPhase n i) U := by
      have hs := (((SelectedPhaseJetBounds.phaseLinear i.1 n).contDiff.add
        (contDiff_const (c := SelectedPhaseJetBounds.phaseOffset n i))).contDiffOn).add hr
      exact hs.congr (fun y _ ↦ SelectedPhaseJetBounds.localPhase_decomposition n i y)
    have hm : LocalPhysicalCopyBounds.SmoothNear
        (fun y ↦ (ChartScales.carrier SelectedPrimary.h (BaseChartJets.cellBand i.1.2) : ℝ) *
          SelectedPhaseJetBounds.localPhase n i y) x :=
      ⟨U, hU, hxU, contDiffOn_const.mul hl⟩
    obtain ⟨U, hU, hxU, hf⟩ := hm
    obtain ⟨V, hVe, hV, hxV⟩ := mem_nhds_iff.mp (SelectedPhaseJetBounds.weightedPhase_germ hx)
    exact ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩,
      (hf.mono inter_subset_left).congr (fun y hy ↦ hVe hy.2)⟩
  obtain ⟨U, hU, hx, hf⟩ := hfull
  exact ⟨SelectedParticularBackground.nativeToFull ⁻¹' U,
    hU.preimage SelectedParticularBackground.nativeToFull.continuous, hx,
    hf.comp SelectedParticularBackground.nativeToFull.toContinuousLinearEquiv.contDiff.contDiffOn
      (fun _ hy ↦ hy)⟩

/-- The positive jet bound on the retained control patches. The patch hypothesis already
gives activeness, so no interior or phase-jet assumption is added. -/
theorem weightedPhase_positive_jets_controlPatch (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ p : ℕ, ∀ (l : Label B N0) n k z,
      z ∈ SelectedParticularStageControls.controlPatch l n k → ∀ r, 1 ≤ r → r ≤ m →
      ‖iteratedFDeriv ℝ r (weightedPhase l n) z‖ ≤
        C * ChartScales.S n ^ p * ChartScales.Q n ^ (-(2 * SelectedPrimary.h)) := by
  obtain ⟨C,hC,p,hb⟩ := SelectedPhaseJetBounds.weightedPhase_positive_jets (B := B) (N0 := N0) m
  refine ⟨C,hC,p,fun l n k z hz r hr hrm ↦ ?_⟩
  -- Reindexing through `nativeToFull` is an isometry and adds no loss.
  change ‖iteratedFDeriv ℝ r (fun y ↦ SelectedPhaseJetBounds.weightedPhase l n
    (SelectedParticularBackground.nativeToFull y)) z‖ ≤ _
  rw [StateReindex.norm_iteratedFDeriv_pull]
  exact hb n (l,k) _ ((mem_cells_iff n (l,k) z).mp
    (SelectedParticularStageControls.controlPatch_subset_padded l n k hz)) r hr hrm

end NavierStokes.SelectedCurrentCarrierJets
