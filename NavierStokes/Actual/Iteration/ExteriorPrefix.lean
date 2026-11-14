/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Actual.Cycle.ResidualBounds
import NavierStokes.Iteration.Mixed.Diagonal.Residual
import NavierStokes.Mean.Gauge.Potential.Tail
import NavierStokes.Waves.Physical.CurlCovariance

/-!
# The finite prefixes outside the active annulus

`exteriorDomain Nr` is the open part of the preterminal region below the scale `Q Nr` and
outside the active polar annulus. On it the stage fields are trivial: stage zero of the
potential and pressure is the slow base, the later stages and all direct angular stages vanish
(`ExteriorStages`). Every finite prefix then equals the slow base there. Openness turns the
pointwise identity of the potential prefix into a germ, so the spatial curl of the prefix is the
slow base velocity (`ExteriorStages.prefix_exterior`).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.9, Step 1: the representatives vanish near the axis, and all slow and
  annular correction supports lie in one bounded interval in `X`.
-/

noncomputable section

namespace NavierStokes.SelectedExteriorPrefix

open Set Filter ProblemStatement PhysicalWaveSum CorrectionInitialization
open scoped Topology BigOperators

/-- The open physical exterior on which the raw stages are constructed. -/
noncomputable def exteriorDomain (Nr : ℕ) : Set SpaceTime :=
  {w | w ∈ preterminal ∧ w ∉ SelectedPolarCoverage.active} ∩
    CutStageEstimates.physicalSublevel SelectedPrimary.h (ChartScales.Q Nr)

/-- Membership in the exterior domain, unfolded. -/
theorem mem_exteriorDomain {Nr : ℕ} {w : SpaceTime} :
    w ∈ exteriorDomain Nr ↔ w ∈ preterminal ∧
      physicalQ SelectedPrimary.h w < ChartScales.Q Nr ∧ w ∉ SelectedPolarCoverage.active := by
  constructor
  · intro hw
    exact ⟨hw.1.1, hw.2.2, hw.1.2⟩
  · rintro ⟨ht, hq, hout⟩
    exact ⟨⟨ht, hout⟩, ht, hq⟩

/-- The exterior domain is open. -/
theorem exteriorDomain_open (Nr : ℕ) : IsOpen (exteriorDomain Nr) :=
  SelectedPolarCoverage.exterior_open.inter (CutStageEstimates.physicalSublevel_open
    SelectedPrimary.outgoing.data.h_pos SelectedPrimary.outgoing.data.h_lt_half _)

/-- Equality on the exterior domain gives equality of germs at each of its points. -/
theorem eqOn_exterior_germ {V : Type*} {Nr : ℕ} {f g : SpaceTime → V}
    (h : EqOn f g (exteriorDomain Nr)) {w : SpaceTime} (hw : w ∈ exteriorDomain Nr) :
    f =ᶠ[𝓝 w] g := by
  filter_upwards [(exteriorDomain_open Nr).mem_nhds hw] with y hy
  exact h hy

/-- The stage fields on the exterior domain: stage zero of the potential and the
pressure is the slow base, their later stages vanish, and every direct angular
stage vanishes, stage zero included. -/
structure ExteriorStages (B Nr : ℕ) (A D : ℕ → VelocityField) (P : ℕ → PressureField) : Prop where
  /-- Stage zero of the potential is the slow base potential. -/
  potential_zero : EqOn (A 0)
    (TailGaugePotential.entranceAlignedPotential SelectedPrimary.certificate
        SelectedPrimary.modulation
      SelectedPrimary.upper B)
    (exteriorDomain Nr)
  /-- The later potential stages vanish. -/
  potential_succ : ∀ k, EqOn (A (k + 1)) 0 (exteriorDomain Nr)
  /-- Every direct angular stage vanishes. -/
  direct_zero : ∀ k, EqOn (D k) 0 (exteriorDomain Nr)
  /-- Stage zero of the pressure is the slow base pressure. -/
  pressure_zero : EqOn (P 0)
    (AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
      SelectedPrimary.upper B)
    (exteriorDomain Nr)
  /-- The later pressure stages vanish. -/
  pressure_succ : ∀ k, EqOn (P (k + 1)) 0 (exteriorDomain Nr)

section PrefixAlgebra

variable {V : Type*} [NormedAddCommGroup V]

/-- If stage zero equals `f` and all later stages vanish on `U`, every nonempty
prefix equals `f` on `U`. -/
private theorem uncutPrefix_eqOn_first {A : ℕ → SpaceTime → V} {f : SpaceTime → V}
    {U : Set SpaceTime} (h0 : EqOn (A 0) f U) (h : ∀ k, EqOn (A (k + 1)) 0 U) (J : ℕ) :
    EqOn (DiagonalJetBounds.uncutPrefix A (J + 1)) f U := by
  classical
  intro w hw
  calc
    DiagonalJetBounds.uncutPrefix A (J + 1) w = A 0 w := by
      unfold DiagonalJetBounds.uncutPrefix
      apply Finset.sum_eq_single 0
      · intro k hk hk0
        obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        exact h l hw
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (Nat.zero_lt_succ J)))
    _ = f w := h0 hw

end PrefixAlgebra

namespace ExteriorStages

variable {B Nr : ℕ} {A D : ℕ → VelocityField} {P : ℕ → PressureField}
    (H : ExteriorStages B Nr A D P)

include H

/-- Outside the active annulus and below `Q Nr`, the velocity and pressure prefixes equal
the slow base. The spatial curl only sees the germ of the potential prefix, so no
differentiability of the stages is needed. -/
theorem prefix_exterior (J : ℕ) {w : SpaceTime} (ht : w ∈ preterminal)
    (hq : physicalQ SelectedPrimary.h w < ChartScales.Q Nr)
      (hout : w ∉ SelectedPolarCoverage.active) :
    MixedDiagonalResidual.uncutVelocity A D J w =
        AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B w ∧
      DiagonalJetBounds.uncutPrefix P (J + 1) w =
        AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B w := by
  have hw := mem_exteriorDomain.mpr ⟨ht, hq, hout⟩
  refine ⟨?_, uncutPrefix_eqOn_first H.pressure_zero H.pressure_succ J hw⟩
  change SpatialCurl.spatialCurl (DiagonalJetBounds.uncutPrefix A (J + 1)) w +
    DiagonalJetBounds.uncutPrefix D (J + 1) w = _
  have hD : DiagonalJetBounds.uncutPrefix D (J + 1) w = 0 := by
    unfold DiagonalJetBounds.uncutPrefix
    exact Finset.sum_eq_zero (fun k _ ↦ H.direct_zero k hw)
  rw [SpatialCurl.spatialCurl_eq_of_eventuallyEq
    (eqOn_exterior_germ (uncutPrefix_eqOn_first H.potential_zero H.potential_succ J) hw), hD]
  simpa only [add_zero] using
    TailGaugePotential.entranceAlignedPotential_sameCurl SelectedPrimary.certificate
      SelectedPrimary.modulation SelectedPrimary.upper B hw.1.1

end ExteriorStages

end NavierStokes.SelectedExteriorPrefix
