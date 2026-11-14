/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Localization.Bounds
import NavierStokes.Waves.Particular.CopyBounds

/-!
# Curl realization on native phase patches

The curl construction of Lemma 7.7, with the potential of (7.38), applies to cut-off wave copies.
The geometric and tangency hypotheses are imposed only where the raw wave is used, and the cutoff
coefficient has a zero germ elsewhere in its copy cell.

The common potential and the corrected wave inherit the local curl and divergence identities
through those germs, so the summed velocity is a curl and divergence free on the whole strip.

## Main results

* `geometry_restrict`: cylindrical geometry restricts to open subsets.
* `native_zero_germs`: the corrected field and its potential vanish where the cutoff amplitude does.
* `native_identities_of_zero_germ`: at such points the curl and divergence identities hold.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 7.7: the potential (7.38) and its divergence-free curl.
-/

noncomputable section

namespace NavierStokes.LocalizedCurlRealization

open Set Function Filter WeightedClasses HarmonicCalculus LinearWaveBounds
open PeriodizedWaveBounds CurlClassBounds
open scoped Topology ContDiff InnerProductSpace

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Cylindrical geometry restricts to open subsets. -/
theorem geometry_restrict {U V : Set D} {R : D → ℝ} {Vr Vθ Vz : D → D}
    (G : CylindricalGeometry U R Vr Vθ Vz) (hV : IsOpen V) (hVU : V ⊆ U) :
    CylindricalGeometry V R Vr Vθ Vz :=
  { isOpen := hV
    radius_smooth := G.radius_smooth.mono hVU
    radius_ne := fun x hx ↦ G.radius_ne x (hVU hx)
    radial_smooth := G.radial_smooth.mono hVU
    angular_smooth := G.angular_smooth.mono hVU
    axial_smooth := G.axial_smooth.mono hVU
    radial_radius := fun x hx ↦ G.radial_radius x (hVU hx)
    angular_radius := fun x hx ↦ G.angular_radius x (hVU hx)
    axial_radius := fun x hx ↦ G.axial_radius x (hVU hx)
    radial_angular := fun x hx ↦ G.radial_angular x (hVU hx)
    radial_axial := fun x hx ↦ G.radial_axial x (hVU hx)
    angular_axial := fun x hx ↦ G.angular_axial x (hVU hx) }

/-- The normal pairing is real linear in the amplitude. -/
theorem normalDot_real_smul (N : ℝ^3) (r : ℝ)
    (a : HarmonicCalculus.ComplexVector) :
    normalDot N (r • a) = (r : ℂ) * normalDot N a := by
  simp only [normalDot, Pi.smul_apply, Complex.real_smul]
  ring

/-- The whole native corrected field and its potential vanish as germs
whenever the cutoff amplitude does. No background regularity is needed. -/
theorem native_zero_germs (a : CopyData D I) (s : StripData D) (d : GraphDirections D)
    {n : ℕ} {i : I} {x : D}
    (ha : (a.localized i).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) :
    ((a.localized i).curlPotential s d n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
    ((a.corrected s d i).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
    (vectorMode (a.background.frequency n) (a.background.phase n)
      ((a.corrected s d i).amplitude n) =ᶠ[𝓝 x] fun _ ↦ 0) := by
  have hp := potential_germ ha (a.background.frequency n) (a.background.radius n)
    (a.background.phase n) (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n)
  have hpot : (a.localized i).curlPotential s d n =ᶠ[𝓝 x] fun _ ↦ 0 := by
    simp only [vectorPotential_zero] at hp
    exact hp
  have hc := ParticularWaveAssembly.realizedCoefficient_germ ha (a.background.frequency n)
    (a.background.radius n) (d.radialField n) (fun _ ↦ d.angular)
    (d.axialField s n) (a.background.phase n)
  have hcor : (a.corrected s d i).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0 := by
    simp only [realizedCoefficient_zero] at hc
    exact hc
  refine ⟨hpot, hcor, ?_⟩
  filter_upwards [hcor] with y hy
  ext j
  simp only [vectorMode, mode, hy, Pi.zero_apply, zero_mul]

/-- Where the localized amplitude has a zero germ, the curl and divergence identities hold
trivially. -/
theorem native_identities_of_zero_germ (a : CopyData D I) (s : StripData D)
    (d : GraphDirections D) {n : ℕ} {i : I} {x : D}
    (ha : (a.localized i).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) :
    (cylindricalCurl (a.background.radius n) (d.radialField n) (fun _ ↦ d.angular)
      (d.axialField s n) ((a.localized i).curlPotential s d n) x =
      vectorMode (a.background.frequency n) (a.background.phase n)
        ((a.corrected s d i).amplitude n) x) ∧
    cylindricalDivergence (a.background.radius n) (d.radialField n) (fun _ ↦ d.angular)
      (d.axialField s n) (vectorMode (a.background.frequency n) (a.background.phase n)
        ((a.corrected s d i).amplitude n)) x = 0 := by
  obtain ⟨hpot, _, hv⟩ := native_zero_germs a s d ha
  have hc := ParticularWaveAssembly.curl_germ hpot (a.background.radius n)
    (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n)
  have hd := divergence_germ hv (a.background.radius n)
    (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n)
  constructor
  · rw [hv.self_of_nhds]
    simpa only [cylindricalCurl_zero] using hc.self_of_nhds
  · simpa only [cylindricalDivergence_zero] using hd.self_of_nhds

end NavierStokes.LocalizedCurlRealization
