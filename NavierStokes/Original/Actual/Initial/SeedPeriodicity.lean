/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Initial.Initialization
import NavierStokes.Original.Actual.Waves.ParticularRegularity

/-!
# Torus periodicity of the seed coefficients

The stage-zero state of Proposition 9.5 starts from the curls of the primary potentials of
Section 7.4. Its harmonic coefficients live on the free lift of the auxiliary torus of
Section 6.3, and the next correction cycle needs them to be periodic there. When the common
cover of the band precedes the native cover of the physical label (the ordering hypothesis
`SelectedWaveRegularityData.Ordered`), every deck shift of the torus leaves the exact-curl
velocity and pressure coefficients and the retained Gaussian error coefficient unchanged; the
phase itself is periodic by `SelectedPrimaryCoherence.chart_phase_periodic`.

## Main results

* `primary_velocity_periodic`, `primary_pressure_periodic`: the exact-curl seed coefficients
  are deck invariant.
* `gaussian_velocity_periodic`: the retained Gaussian error coefficient is deck invariant.
-/

open NavierStokes.LocalSignedRequest (Point)

noncomputable section

namespace NavierStokes.SelectedSeedPeriodicity

open CorrectionInitialization HarmonicCalculus

variable {B N0 : ℕ}

/-- The deck shift on the full free lift, leaving radius and slow variables unchanged. It is the
first component of the chart deck `SelectedPrimaryCoherence.chartDeck k`, which is the shift used by
the seed continuation. -/
noncomputable def pointDeck (k : TorusInverse.Frequency) : Point :=
  (SelectedPrimaryCoherence.chartDeck k).1

/-- Shifting the point and then embedding it in the chart at slow time `0` equals embedding first
and applying the chart deck. -/
private theorem zeroSlice_add_deck (k : TorusInverse.Frequency) (x : Point) :
    (x + pointDeck k, (0 : ℝ)) = (x, 0) + SelectedPrimaryCoherence.chartDeck k := by
  simp [pointDeck, SelectedPrimaryCoherence.chartDeck]

/-- If `f (x + w) = f x` for all `x`, then every conjugate-pair harmonic built from `f` is invariant
under translation by `w`. -/
private theorem conjugatePair_periodic {E : Type} [AddGroup E]
    (f : E → ℂ) (w : E)
    (hf : ∀ x, f (x + w) = f x) (j : ℤ) (x : E) :
    ErrorHarmonics.conjugatePair 1 f j (x + w) =
      ErrorHarmonics.conjugatePair 1 f j x := by
  simp only [SignedWaveUpdate.conjugatePair_apply, hf]

/-- Every harmonic coefficient of the exact-curl seed velocity, including the conjugate mode, is
invariant under every deck shift. -/
theorem primary_velocity_periodic (l : SelectedInitialization.Index B N0) (n : ℕ)
    (hn : SelectedWaveRegularityData.Ordered l n) (i : Fin 3) (j : ℤ)
    (k : TorusInverse.Frequency) (x : Point) :
    (SelectedInitialization.primaryBlock l).velocity n i j (x + pointDeck k) =
      (SelectedInitialization.primaryBlock l).velocity n i j x := by
  change ErrorHarmonics.conjugatePair 1
    (fun y ↦ (SelectedInitialization.primaryPiece l).exactCoefficients.amplitude n (y, 0) i)
      j (x + pointDeck k) = _
  apply conjugatePair_periodic
  intro y
  simpa only [SelectedInitialization.primaryPiece, ← zeroSlice_add_deck] using
    congrFun (SelectedPrimaryCoherence.piece_exactAmplitude_periodic
      SelectedPrimary.standardRegion l.2 l.1 n hn k (y, 0)) i

/-- Every harmonic coefficient of the seed pressure is invariant under every deck shift. The
coefficient is the chart cutoff times the chart pressure, and both factors are periodic. -/
theorem primary_pressure_periodic (l : SelectedInitialization.Index B N0) (n : ℕ)
    (hn : SelectedWaveRegularityData.Ordered l n) (j : ℤ)
    (k : TorusInverse.Frequency) (x : Point) :
    (SelectedInitialization.primaryBlock l).pressure n j (x + pointDeck k) =
      (SelectedInitialization.primaryBlock l).pressure n j x := by
  change ErrorHarmonics.conjugatePair 1
    (fun y ↦ (SelectedInitialization.primaryPiece l).exactCoefficients.pressure n (y, 0))
      j (x + pointDeck k) = _
  apply conjugatePair_periodic
  intro y
  change (SelectedPrimary.chartCutoff l.2 l.1 n (y + pointDeck k, 0) : ℂ) *
      (SelectedPrimary.chartCoefficients l.2 l.1).pressure n (y + pointDeck k, 0) = _
  have hcut := SelectedPrimaryCoherence.chart_cutoff_periodic l.2 l.1 n hn k (y, 0)
  have hp := SelectedPrimaryCoherence.chart_pressure_periodic l.2 l.1 n hn k (y, 0)
  have he := congrArg₂ (fun (a : ℝ) (b : ℂ) ↦ (a : ℂ) * b) hcut hp
  simp only [← zeroSlice_add_deck] at he ⊢
  exact he

/-- The retained Gaussian error coefficient, the derivative of the cutoff along the fast field times
the amplitude, is invariant under every deck shift. The proof translates the derivative along the
fast field rather than discarding it. -/
theorem gaussian_velocity_periodic (l : SelectedInitialization.Index B N0) (n : ℕ)
    (hn : SelectedWaveRegularityData.Ordered l n) (i : Fin 3) (j : ℤ)
    (k : TorusInverse.Frequency) (x : Point) :
    (SelectedInitialization.gaussianBlock l).velocity n i j (x + pointDeck k) =
      (SelectedInitialization.gaussianBlock l).velocity n i j x := by
  change ErrorHarmonics.conjugatePair 1
    (fun y ↦ LinearWaveBounds.excludedSlotError
      (SelectedInitialization.primaryPiece l).directions
      (SelectedInitialization.primaryPiece l).cutoff
      (SelectedInitialization.primaryPiece l).coefficients.amplitude 0 n (y, 0) i)
      j (x + pointDeck k) = _
  apply conjugatePair_periodic
  intro y
  have hd := SelectedPrimaryCoherence.along_translate (SelectedPrimaryCoherence.chartDeck k)
    (SelectedPrimaryCoherence.chart_cutoff_periodic l.2 l.1 n hn k)
    (show ∀ z, (SelectedInitialization.primaryPiece l).directions.fastField n
        (z + SelectedPrimaryCoherence.chartDeck k) =
      (SelectedInitialization.primaryPiece l).directions.fastField n z from fun _ ↦ rfl) (y, 0)
  have ha := SelectedPrimaryCoherence.chart_amplitude_periodic l.2 l.1 n hn k (y, 0)
  simp only [← zeroSlice_add_deck] at hd ha
  change ((along ((SelectedInitialization.primaryPiece l).directions.fastField n)
      (SelectedPrimary.chartCutoff l.2 l.1 n) (y + pointDeck k, 0) •
      (SelectedPrimary.chartCoefficients l.2 l.1).amplitude n (y + pointDeck k, 0) +
        (1 - SelectedPrimary.chartCutoff l.2 l.1 n (y + pointDeck k, 0)) •
          (0 : ComplexVector)) i) = _
  rw [hd, ha]
  simp only [LinearWaveBounds.excludedSlotError, Pi.zero_apply, smul_zero, add_zero]
  rfl

end NavierStokes.SelectedSeedPeriodicity
