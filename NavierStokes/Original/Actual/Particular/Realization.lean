/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Correction.Construction
import NavierStokes.Original.Iteration.Cycle.PhysicalPrefixes

/-!
# Cartesian realization of the reference particular update

Coordinates for identifying the particular update of step (i) of Proposition 9.6 with explicit
cylindrical band fields. The cylindrical curl commutes with a linear isometric change of
coordinates (`curl_pull`), and the curl correction of Section 7.4 depends on the phase only
through its germ (`realizedCoefficient_phase_germ`). The common curl-corrected wave
coefficients of a harmonic (`corrected`) are read from the reference parameters, and
`TargetChart` records the matching of the primitive radius and differential directions with
the common graph of a band.
-/

open NavierStokes.HarmonicCalculus (ComplexVector)
open NavierStokes.PhysicalParticularWave (Parameter WaveSpace)

noncomputable section

open Set Filter Function
open scoped Topology ContDiff BigOperators

namespace NavierStokes.SelectedParticularRealization

open HarmonicCalculus ParticularWaveAssembly ParticularWaveBounds
open CurlClassBounds
open CorrectionState

/-- Associated coordinates: parameter and plane. -/
abbrev Associated := Parameter × Plane

section Reindex

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The cylindrical curl commutes with a linear isometric change of coordinates. -/
theorem curl_pull (e : E ≃ₗᵢ[ℝ] F) (R : F → ℝ) (Vr Vθ Vz : F → F)
    (a : F → ComplexVector) :
    cylindricalCurl (fun x ↦ R (e x)) (StateReindex.vector e Vr) (StateReindex.vector e Vθ)
      (StateReindex.vector e Vz) (fun x ↦ a (e x)) = fun x ↦
        cylindricalCurl R Vr Vθ Vz a (e x) := by
  funext x
  simp only [cylindricalCurl, StateReindex.along_pull_component]

/-- Phase agreement on a neighborhood suffices for the complete curl
correction; no global continuation of the phase identity is required. -/
theorem realizedCoefficient_phase_germ {Φ Ψ : E → ℝ} {x : E} (hΦ : Φ =ᶠ[𝓝 x] Ψ)
    (K : ℝ) (R : E → ℝ) (Vr Vθ Vz : E → E) (a : E → ComplexVector) :
    realizedCoefficient K R Vr Vθ Vz Φ a =ᶠ[𝓝 x] realizedCoefficient K R Vr Vθ Vz Ψ a := by
  have hc : coefficient R Vr Vθ Vz Φ a =ᶠ[𝓝 x] coefficient R Vr Vθ Vz Ψ a := by
    filter_upwards [hΦ.fderiv (𝕜 := ℝ)] with y hy
    simp only [coefficient, phaseNormal, along, hy]
  filter_upwards [ParticularWaveAssembly.curl_germ hc R Vr Vθ Vz] with y hy
  simp only [realizedCoefficient, curlRemainder_eq, hy]

end Reindex

/-- Curl-corrected common wave coefficients of harmonic `j`. -/
noncomputable def corrected (D : AssemblyData Parameter) (s : WeightedClasses.StripData Associated)
    (h : ℝ) (gap : ℕ → ℕ) (j : ℤ) : LinearWaveBounds.WaveCoefficients WaveSpace :=
  (CorrectionStep.ParticularParameters.fromReference D h gap).wave s
    D.context D.state D.carrierBlock D.gaussianInput D.aliasInput j

/-- Only the primitive radius and differential directions are matched.
No solved coefficient or output field occurs in this record. -/
structure TargetChart (D : AssemblyData Parameter) (s : WeightedClasses.StripData Associated)
    (h : ℝ) (n i : ℕ) : Prop where
  /-- The background radius becomes the scaled graph radius under the wave equivalence. -/
  radius : (fun x ↦ D.background.radius n (PhysicalParticularWave.waveEquiv x)) =
    PhysicalResidualBridge.ScaledGraph.radius
  /-- The reindexed radial vector field is the common graph radial direction. -/
  radial : StateReindex.vector PhysicalParticularWave.waveEquiv (D.directions.radialField n) =
    (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h i).radial
  /-- The reindexed angular vector field is the scaled graph angular direction. -/
  angular : StateReindex.vector PhysicalParticularWave.waveEquiv (fun _ ↦ D.directions.angular) =
    PhysicalResidualBridge.ScaledGraph.angular
  /-- The reindexed native-strip axial field is the common graph axial direction. -/
  axial : StateReindex.vector PhysicalParticularWave.waveEquiv
    (D.directions.axialField (UniformBlockBounds.nativeStrip s) n) =
      (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h i).axial

end NavierStokes.SelectedParticularRealization
