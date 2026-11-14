/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Continuation.Maximal.Vorticity
import Euler.Analysis.Nonnegative.ImproperIntegral

/-!
# The vorticity integral over the maximal interval

The vorticity assertion of Theorem 1.1 is `∫₀^{T*} ‖curl u(t)‖_∞ dt = ∞`. Extended by zero outside
`[0, T*)`, `‖ω(t)‖_∞` is a nonnegative density on `ℝ`. Its interval integrals are the partial
vorticity integrals. So its extended integral over `[0, T*)` is infinite whenever these partial
integrals are unbounded, which is what the continuation argument of §6.3 provides.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3 and Theorem 1.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev.FiniteLifespan

open Set MeasureTheory EulerLpTranslation EulerLpTranslation.SmoothL2Field
open scoped ENNReal

variable {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)

/-- The vorticity supremum on the lifespan, extended by zero only
to make the ambient real-time integral available. -/
def maximalVorticityDensity (r : ℝ) : ℝ := by
  classical
  exact if hr : r ∈ Ico (0 : ℝ) L.duration then L.maximalVorticityNorm ⟨r, hr⟩ else 0

/-- The vorticity density is nonnegative. -/
theorem maximalVorticityDensity_nonneg (r : ℝ) : 0 ≤ L.maximalVorticityDensity r := by
  classical
  unfold maximalVorticityDensity
  split
  · exact L.maximalVorticityNorm_nonneg _
  · exact le_rfl

/-- On the maximal interval the density is the vorticity norm. -/
theorem maximalVorticityDensity_eq (t : L.Time) :
    L.maximalVorticityDensity t = L.maximalVorticityNorm t := by cas

/-- The density agrees with the vorticity norm of every partial evolution. -/
private theorem maximalVorticityDensity_eq_evolution (S : ℝ) (hS : 0 < S) (hSL : S < L.duration)
    (t : Icc (0 : ℝ) S) :
    L.maximalVorticityDensity t = (L.evolution S hS hSL).vorticityNormPath t := by
  classical
  have ht : (t : ℝ) ∈ Ico (0 : ℝ) L.duration := ⟨t.property.1, t.property.2.trans_lt hSL⟩
  rw [maximalVorticityDensity, dite_eq_left ht]
  exact L.maximalVorticityNorm_eq_evolution S hS hSL t

/-- The density is continuous on every closed interval below the lifespan. -/
theorem maximalVorticityDensity_continuousOn (S : ℝ) (hS : 0 < S) (hSL : S < L.duration) :
    ContinuousOn L.maximalVorticityDensity (Icc (0 : ℝ) S) := by
  have hc : Continuous (fun r : ℝ ↦
      (L.evolution S hS hSL).vorticityNormPath (projIcc 0 S hS.le r)) :=
    (L.evolution S hS hSL).vorticityNormPath.continuous.comp continuous_projIcc
  apply hc.continuousOn.congr
  intro r hr
  change L.maximalVorticityDensity r =
    (L.evolution S hS hSL).vorticityNormPath (projIcc 0 S hS.le r)
  rw [projIcc_of_mem hS.le hr]
  exact L.maximalVorticityDensity_eq_evolution S hS hSL ⟨r, hr⟩

/-- The density is integrable on every closed interval below the lifespan. -/
private theorem maximalVorticityDensity_intervalIntegrable (S : ℝ) (hS : 0 < S)
    (hSL : S < L.duration) : IntervalIntegrable L.maximalVorticityDensity volume 0 S :=
  (L.maximalVorticityDensity_continuousOn S hS hSL).intervalIntegrable_of_Icc hS.le

/-- The interval integrals of the density are the partial vorticity integrals. -/
private theorem maximalVorticityDensity_integral_eq_evolution (S : ℝ) (hS : 0 < S)
    (hSL : S < L.duration) (t : Icc (0 : ℝ) S) :
    (∫ r in (0 : ℝ)..(t : ℝ), L.maximalVorticityDensity r) =
      (L.evolution S hS hSL).vorticityIntegral t := by
  apply intervalIntegral.integral_congr
  intro r hr
  have hrt : r ∈ Icc (0 : ℝ) (t : ℝ) := by
    simpa only [uIcc_of_le t.property.1] using hr
  have hrS : r ∈ Icc (0 : ℝ) S := ⟨hrt.1, hrt.2.trans t.property.2⟩
  change L.maximalVorticityDensity r =
    (L.evolution S hS hSL).vorticityNormPath (projIcc 0 S hS.le r)
  rw [projIcc_of_mem hS.le hrS]
  exact L.maximalVorticityDensity_eq_evolution S hS hSL ⟨r, hrS⟩

/-- This is the improper integral as an extended nonnegative integral,
not the totalized real Bochner integral at the singular endpoint. -/
theorem maximalVorticity_lintegral_eq_top
    (hunbounded : ∀ G : ℝ, ∃ (S : ℝ) (hS : 0 < S) (hSL : S < L.duration)
      (t : Icc (0 : ℝ) S), G < (L.evolution S hS hSL).vorticityIntegral t) :
    (∫⁻ r in Ico (0 : ℝ) L.duration, ENNReal.ofReal (L.maximalVorticityDensity r))=⊤ := by
  apply Euler.NonnegativeImproperIntegral.lintegral_eq_top_of_unbounded_partials
    L.maximalVorticityDensity L.duration
    L.maximalVorticityDensity_intervalIntegrable
    (fun r _ ↦ L.maximalVorticityDensity_nonneg r)
  intro K
  obtain ⟨S, hS, hSL, t, hK⟩ := hunbounded K
  refine ⟨S, hS, hSL, ?_⟩
  rw [L.maximalVorticityDensity_integral_eq_evolution S hS hSL ⟨S, hS.le, le_rfl⟩]
  exact hK.trans_le ((L.evolution S hS hSL).vorticityIntegral_mono
    t ⟨S, hS.le, le_rfl⟩ t.property.2)

end EulerOrdinarySobolev.FiniteLifespan
