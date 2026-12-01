/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Torus.Harmonics.Interaction.WaveInteraction

/-!
# Structure preserved by harmonic block addition

The carrier-retaining sum `HarmonicWaveInteraction.addBlock` keeps the label, phase and angular
frequency of its first input. Its single-harmonic fields are the sums of those of the inputs, so
smoothness of the input coefficients makes the cylindrical divergence additive. Two blocks that
are divergence free harmonic by harmonic on a common carrier therefore add to such a block.
Vanishing zeroth harmonics of velocity and pressure are preserved coefficientwise. No output
divergence condition and no nonzero frequency is assumed.
-/

noncomputable section

namespace NavierStokes.HarmonicStructurePreservation

open Set
open HarmonicCalculus HarmonicFields WeightedClasses HarmonicWaveInteraction
open scoped Topology ContDiff

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Addition of two smooth solenoidal blocks on a common carrier preserves the same primitive
solenoidality condition on the same strip: the single-harmonic fields add, and so do their
divergences. -/
theorem modeSolenoidal_addBlock {s : StripData D}
    {c : CorrectionState.Context D} {a b : CorrectionState.HarmonicBlock D}
    (hfrequency : b.frequency = a.frequency) (hphase_eq : b.phase = a.phase)
    (hangular : b.angularFrequency = a.angularFrequency)
    (ha : ∀ n i, HarmonicResidual.SmoothCoefficients s.domain (a.velocity n i))
    (hb : ∀ n i, HarmonicResidual.SmoothCoefficients s.domain (b.velocity n i))
    (hphase : ∀ n, ContDiffOn ℝ ∞ (a.phase n) s.domain)
    (hda : ModeSolenoidal s c a) (hdb : ModeSolenoidal s c b) :
    ModeSolenoidal s c (addBlock a b) := by
  have hw : withCarrier a b = b := by
    cases a
    cases b
    simp only [withCarrier] at *
    cases hfrequency
    cases hphase_eq
    cases hangular
    rfl
  have hsum (j : ℤ) (n : ℕ) :
      singleMode (addBlock a b) j n = singleMode a j n + singleMode b j n := by
    have hA : amplitude (addBlock a b) j n = amplitude a j n + amplitude b j n := by
      funext x i
      simp only [amplitude, blockAmplitude_addBlock, Pi.add_apply,
        HarmonicMeanInteraction.coeff_add]
    have h : singleMode (addBlock a b) j n =
        singleMode a j n + singleMode (withCarrier a b) j n := by
      funext p i
      simp only [singleMode, HarmonicResidual.vectorField, field, evaluate_single, Pi.add_apply]
      rw [hA, show amplitude (withCarrier a b) j n = amplitude b j n from rfl]
      simp only [addBlock, withCarrier, Pi.add_apply, add_mul]
    rwa [hw] at h
  have hs {e : CorrectionState.HarmonicBlock D}
      (he : ∀ n i, HarmonicResidual.SmoothCoefficients s.domain (e.velocity n i))
      (hep : ∀ n, ContDiffOn ℝ ∞ (e.phase n) s.domain) (j : ℤ) (n : ℕ) (i : Fin 3) :
      ContDiffOn ℝ ∞ (fun p ↦ singleMode e j n p i) (HarmonicResidual.liftDomain s.domain) := by
    apply HarmonicResidual.field_smoothOn (Φ := e.phase n) _ (hep n)
    intro l
    change ContDiffOn ℝ ∞ ((Finsupp.single j (fun x ↦ amplitude e j n x i)) l) s.domain
    by_cases hlj : j = l
    · subst l
      simpa only [Finsupp.single_eq_same] using
        (show ContDiffOn ℝ ∞ (fun x ↦ amplitude e j n x i) s.domain from
          (he n i).realCoefficients j)
    · rw [Finsupp.single_eq_of_ne (Ne.symm hlj)]
      exact contDiffOn_const
  intro j hj n p hp
  have hnb := (HarmonicResidual.liftDomain_open s.isOpen_domain).mem_nhds
    (show p ∈ HarmonicResidual.liftDomain s.domain from ⟨hp, mem_univ _⟩)
  have hsa (i : Fin 3) := ((hs ha hphase j n i).contDiffAt hnb).differentiableAt (by simp)
  have hsb (i : Fin 3) := ((hs hb (fun n ↦ hphase_eq ▸ hphase n) j n i).contDiffAt
    hnb).differentiableAt (by simp)
  have hA := hda j hj n p hp
  have hB := hdb j hj n p hp
  simp only [cylindricalDivergence] at hA hB
  rw [hsum]
  simp only [cylindricalDivergence, Pi.add_apply,
    along_add _ (hsa 0) (hsb 0), along_add _ (hsa 1) (hsb 1), along_add _ (hsa 2) (hsb 2), smul_add]
  linear_combination hA + hB

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- The velocity zero-mode condition is preserved coefficientwise, as an
identity of coefficient functions. -/
theorem zeroMode_addBlock {a b : CorrectionState.HarmonicBlock D}
    (ha : ZeroMode a) (hb : ZeroMode b) : ZeroMode (addBlock a b) := by
  intro n i
  change (a.velocity n i + b.velocity n i) 0 = 0
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha n i, hb n i, add_zero]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- Pressure has the same algebraic preservation without any derivative
or regularity assumptions. -/
theorem zeroPressure_addBlock {a b : CorrectionState.HarmonicBlock D}
    (ha : ∀ n, a.pressure n 0 = 0) (hb : ∀ n, b.pressure n 0 = 0) :
    ∀ n, (addBlock a b).pressure n 0 = 0 := by
  intro n
  change (a.pressure n + b.pressure n) 0 = 0
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha n, hb n, add_zero]

end NavierStokes.HarmonicStructurePreservation
