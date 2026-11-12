/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Iteration.Correction.Construction
import NavierStokes.Original.Torus.Residual.TZ
import NavierStokes.Original.Waves.Physical.CurlCovariance
import NavierStokes.Original.Iteration.Mixed.Diagonal.Residual

/-!
# Physical finite prefixes of the correction cycle

The finite partial sums `(u[j], p[j])` of Sections 9.4 and 9.5 are the physical fields of the states
produced by `CorrectionStep.CycleState.iterate`. At one fixed band and graph, the physical velocity
and pressure of the `J`-th state are the uncut prefix of a stage sequence: stage zero holds the base
and initialization, and each later stage is the physical field difference produced by one cycle
step. `velocityTZ` gives cylindrical components, and the Cartesian fields use the local polar charts
on their domains. The velocity stages are then split into potential-curl parts and direct angular
parts.

## Main definitions

* `cylindricalVelocity`, `cylindricalPressure`: the cylindrical fields of a state.
* `velocity`, `pressure`: the Cartesian fields in a polar chart.
* `velocityStages`, `pressureStages`: the stage sequences.
* `potentialParts`, `directStages`: the potential and direct parts of the velocity stages.

## Main results

* `pressure_prefix`: the uncut pressure prefixes are the pressures of the iterates.
* `mixedVelocity_prefix`: curl realizations of the potential parts give the iterate velocity.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 9.4: the finite partial sums `(u[J], p[J])` and the representatives
  `Z_j = (A_j, B_j, p_j)` of (9.15).
-/

open NavierStokes.PhysicalResidualBridge (Cylinder ScaledGraph)

noncomputable section

namespace NavierStokes.CyclePhysicalPrefixes

open Set Filter Function ProblemStatement CorrectionState CorrectionStep
open MeanIncrementBounds
open scoped ContDiff Topology BigOperators

/-- Three cylindrical components on the physical cylinder. -/
abbrev Components := Cylinder → Fin 3 → ℝ

/-- The cylindrical velocity `velocityTZ G`, as a linear map of the three components. -/
noncomputable def velocityMap (G : ScaledGraph) : Components →ₗ[ℝ] VelocityField where
  toFun := PhysicalResidualTZ.velocityTZ G
  map_add' a b := by
    funext z
    ext i
    simp [PhysicalResidualTZ.velocityTZ, PhysicalResidualBridge.ScaledGraph.velocity_apply,
      mul_add]
  map_smul' r a := by
    funext z
    ext i
    simp [PhysicalResidualTZ.velocityTZ, PhysicalResidualBridge.ScaledGraph.velocity_apply,
      mul_left_comm]

/-- The cylindrical pressure `pressureTZ G`, as a linear map. It carries the square of the
velocity scale of the graph. -/
noncomputable def pressureMap (G : ScaledGraph) : (Cylinder → ℝ) →ₗ[ℝ] PressureField where
  toFun := PhysicalResidualTZ.pressureTZ G
  map_add' a b := by
    funext z
    simp [PhysicalResidualTZ.pressureTZ, PhysicalResidualBridge.ScaledGraph.pressure, mul_add]
  map_smul' r a := by
    funext z
    simp [PhysicalResidualTZ.pressureTZ, PhysicalResidualBridge.ScaledGraph.pressure,
      mul_left_comm]

/-- The cylindrical components `(β, v, γ)` of a mean triple at band `n`. -/
noncomputable def meanComponents (m : Triple CyclePoint) (n : ℕ) : Components :=
  fun x ↦ ![m.radial n x.1, m.angular n x.1, m.axial n x.1]

/-- The increment components of a state are its mean components plus its oscillation. -/
private theorem incrementComponents_eq (u : State CyclePoint) (n : ℕ) :
    PhysicalResidualBridge.incrementComponents u n = meanComponents u.mean n + u.oscillation n := by
  funext x i
  fin_cases i <;> rfl

/-- Base plus the mean and oscillatory velocity, at one fixed band. -/
noncomputable def cylindricalVelocity (G : ScaledGraph) (n : ℕ)
    (c : Context CyclePoint) (u : State CyclePoint) : VelocityField :=
  velocityMap G (PhysicalResidualBridge.baseComponents c n +
    PhysicalResidualBridge.incrementComponents u n)

/-- The cylindrical pressure of a state: the base pressure `p₀` plus the total pressure
increment. -/
noncomputable def cylindricalPressure (G : ScaledGraph) (n : ℕ)
    (p₀ : Cylinder → ℝ) (u : State CyclePoint) : PressureField :=
  pressureMap G (p₀ + u.totalPressureIncrement n)

section OneStep

variable {ι : Type} (p : CycleParameters ι) (v : CycleCoefficients ι)
    (c : Context CyclePoint) (u : State CyclePoint)

/-- All four velocity increments, in their order of construction. -/
noncomputable def stepComponents (n : ℕ) : Components :=
  p.particularVelocity v c u n + p.signedVelocity v c u n +
    meanComponents (p.temporalIncrement v c u) n + meanComponents (p.rankIncrement v c u) n

/-- The four mean-pressure changes, and the two oscillatory pressures. -/
noncomputable def stepPressureComponents (n : ℕ) : Cylinder → ℝ :=
  fun x ↦
    ((p.afterParticular v c u).pressure n x.1 - u.pressure n x.1) +
    ((p.afterSigned v c u).pressure n x.1 - (p.afterParticular v c u).pressure n x.1) +
    ((p.afterTemporal v c u).pressure n x.1 - (p.afterSigned v c u).pressure n x.1) +
    ((p.afterRank v c u).pressure n x.1 - (p.afterTemporal v c u).pressure n x.1) +
    p.particularPressure v c u n x + p.signedPressure v c u n x

/-- The pressure after a cycle step is the pressure after the rank stage. -/
theorem next_pressure : (p.next v c u).pressure = (p.afterRank v c u).pressure := rfl

end OneStep

/-- A local Cartesian realization using the frozen inverse polar chart. -/
noncomputable def polarVelocityMap (a : ℝ) (j : PolarCharts.Index) :
    VelocityField →ₗ[ℝ] VelocityField where
  toFun v z := CylindricalResidual.frame (PhysicalCurlCovariance.polarInput a j z).2
    (v (PhysicalCurlCovariance.polarCoordinates a j z))
  map_add' v w := by
    funext z
    exact map_add _ _ _
  map_smul' r v := by
    funext z
    exact (CylindricalResidual.frame (PhysicalCurlCovariance.polarInput a j z).2).map_smul
      r (v (PhysicalCurlCovariance.polarCoordinates a j z))

/-- Composition of a pressure field with the local polar chart. -/
noncomputable def polarPressureMap (a : ℝ) (j : PolarCharts.Index) :
    PressureField →ₗ[ℝ] PressureField where
  toFun p z := p (PhysicalCurlCovariance.polarCoordinates a j z)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The state velocity in this local Cartesian chart. -/
noncomputable def velocity (a : ℝ) (j : PolarCharts.Index) (G : ScaledGraph) (n : ℕ)
    (c : Context CyclePoint) (u : State CyclePoint) : VelocityField :=
  polarVelocityMap a j (cylindricalVelocity G n c u)

/-- The Cartesian pressure of a state in the polar chart `j`. -/
noncomputable def pressure (a : ℝ) (j : PolarCharts.Index) (G : ScaledGraph) (n : ℕ)
    (p₀ : Cylinder → ℝ) (u : State CyclePoint) : PressureField :=
  polarPressureMap a j (cylindricalPressure G n p₀ u)

section CartesianStep

variable {ι : Type} (p : CycleParameters ι) (v : CycleCoefficients ι)
    (c : Context CyclePoint) (u : State CyclePoint)
    (a : ℝ) (j : PolarCharts.Index) (G : ScaledGraph) (n : ℕ)

/-- The Cartesian velocity added by one cycle step. -/
noncomputable def stepVelocity : VelocityField :=
  polarVelocityMap a j (velocityMap G (stepComponents p v c u n))

/-- The Cartesian pressure added by one cycle step. -/
noncomputable def stepPressure : PressureField :=
  polarPressureMap a j (pressureMap G (stepPressureComponents p v c u n))

/-- One cycle step adds its step velocity to the Cartesian velocity: the mean is updated by the
temporal and rank increments and the oscillation by the two waves. -/
private theorem velocity_next :
    velocity a j G n c (p.next v c u) = velocity a j G n c u + stepVelocity p v c u a j G n := by
  have hm (m h : Triple CyclePoint) :
      meanComponents (updated m h) n = meanComponents m n + meanComponents h n := by
    funext x i
    fin_cases i <;> rfl
  have hc : PhysicalResidualBridge.incrementComponents (p.next v c u) n =
      PhysicalResidualBridge.incrementComponents u n + stepComponents p v c u n := by
    rw [incrementComponents_eq, p.next_mean, p.next_oscillation, hm, hm, incrementComponents_eq]
    simp only [stepComponents, Pi.add_apply]
    abel
  simp only [velocity, stepVelocity, cylindricalVelocity, hc, ← add_assoc, map_add]

/-- One cycle step adds its step pressure to the Cartesian pressure. -/
private theorem pressure_next (p₀ : Cylinder → ℝ) :
    pressure a j G n p₀ (p.next v c u) = pressure a j G n p₀ u + stepPressure p v c u a j G n := by
  have hc : (p.next v c u).totalPressureIncrement n =
      u.totalPressureIncrement n + stepPressureComponents p v c u n := by
    funext x
    simp only [State.totalPressureIncrement, p.next_oscillatoryPressure,
      next_pressure, stepPressureComponents, Pi.add_apply]
    ring
  simp only [pressure, stepPressure, cylindricalPressure, hc, ← add_assoc, map_add]

end CartesianStep

/-! ## The finite prefixes, including initialization at index zero -/

section Prefixes

variable {ι : Type} (p : ℕ → CycleParameters ι) (c : Context CyclePoint)
    (seed : CycleState ι) (a : ℝ) (j : PolarCharts.Index) (G : ScaledGraph) (n : ℕ)

/-- Velocity stages: the seed velocity at stage zero, then the step velocities. -/
noncomputable def velocityStages (k : ℕ) : VelocityField :=
  Nat.casesOn k (velocity a j G n c seed.state)
    (fun k ↦ stepVelocity (p k) (CycleState.iterate p c seed k).coefficients c
      (CycleState.iterate p c seed k).state a j G n)

/-- Pressure stages: the seed pressure at stage zero, then the step pressures. -/
noncomputable def pressureStages (p₀ : Cylinder → ℝ) (k : ℕ) : PressureField :=
  Nat.casesOn k (pressure a j G n p₀ seed.state)
    (fun k ↦ stepPressure (p k) (CycleState.iterate p c seed k).coefficients c
      (CycleState.iterate p c seed k).state a j G n)

/-- If stage zero is `F 0` and stage `k + 1` is the increment from `F k` to `F (k + 1)`, the
uncut prefix of `J + 1` stages is `F J`. -/
private theorem uncutPrefix_telescope {V : Type*} [NormedAddCommGroup V] (S F : ℕ → SpaceTime → V)
    (h0 : S 0 = F 0) (hs : ∀ k, F (k + 1) = F k + S (k + 1)) (J : ℕ) :
    DiagonalJetBounds.uncutPrefix S (J + 1) = F J := by
  induction J with
  | zero =>
      funext z
      simp [DiagonalJetBounds.uncutPrefix, h0]
  | succ J ih =>
      funext z
      rw [hs, Pi.add_apply, ← congrFun ih z]
      exact Finset.sum_range_succ (fun k ↦ S k z) (J + 1)

/-- The uncut prefix of `J + 1` velocity stages is the velocity of the `J`-th iterate. -/
private theorem velocity_prefix (J : ℕ) :
    DiagonalJetBounds.uncutPrefix (velocityStages p c seed a j G n) (J + 1) =
      velocity a j G n c (CycleState.iterate p c seed J).state :=
  uncutPrefix_telescope (velocityStages p c seed a j G n)
    (fun k ↦ velocity a j G n c (CycleState.iterate p c seed k).state) rfl
    (fun k ↦ velocity_next (p k) (CycleState.iterate p c seed k).coefficients c
      (CycleState.iterate p c seed k).state a j G n) J

/-- The uncut prefix of `J + 1` pressure stages is the pressure of the `J`-th iterate. -/
theorem pressure_prefix (p₀ : Cylinder → ℝ) (J : ℕ) :
    DiagonalJetBounds.uncutPrefix (pressureStages p c seed a j G n p₀) (J + 1) =
      pressure a j G n p₀ (CycleState.iterate p c seed J).state :=
  uncutPrefix_telescope (pressureStages p c seed a j G n p₀)
    (fun k ↦ pressure a j G n p₀ (CycleState.iterate p c seed k).state) rfl
    (fun k ↦ pressure_next (p k) (CycleState.iterate p c seed k).coefficients c
      (CycleState.iterate p c seed k).state a j G n p₀) J

end Prefixes

/-! ## The split into potential and direct angular contributions -/

/-- The meridional components `(β, 0, γ)` of a mean triple. -/
noncomputable def meridionalComponents (m : Triple CyclePoint) (n : ℕ) : Components :=
  fun x ↦ ![m.radial n x.1, 0, m.axial n x.1]

/-- The angular component `(0, v, 0)` of a mean triple. -/
noncomputable def angularComponents (m : Triple CyclePoint) (n : ℕ) : Components :=
  fun x ↦ ![0, m.angular n x.1, 0]

/-- The mean components split into meridional and angular parts. -/
private theorem meanComponents_split (m : Triple CyclePoint) (n : ℕ) :
    meanComponents m n = meridionalComponents m n + angularComponents m n := by
  funext x i
  fin_cases i <;> simp [meanComponents, meridionalComponents, angularComponents]

/-- The potential part of the initial velocity: the base, the initialized wave and the
meridional mean. -/
noncomputable def initialPotentialPart (a : ℝ) (j : PolarCharts.Index) (G : ScaledGraph)
    (n : ℕ) (c : Context CyclePoint) (u : State CyclePoint) : VelocityField :=
  polarVelocityMap a j (velocityMap G (PhysicalResidualBridge.baseComponents c n +
    meridionalComponents u.mean n + u.oscillation n))

/-- The direct part of the initial velocity, carried by the angular mean. -/
noncomputable def initialDirectPart (a : ℝ) (j : PolarCharts.Index) (G : ScaledGraph)
    (n : ℕ) (u : State CyclePoint) : VelocityField :=
  polarVelocityMap a j (velocityMap G (angularComponents u.mean n))

section SplitStep

variable {ι : Type} (p : CycleParameters ι) (v : CycleCoefficients ι)
    (c : Context CyclePoint) (u : State CyclePoint)
    (a : ℝ) (j : PolarCharts.Index) (G : ScaledGraph) (n : ℕ)

/-- The sum of the wave increments and the two meridional mean increments, before any regrouping. -/
noncomputable def stepPotentialPart : VelocityField :=
  polarVelocityMap a j (velocityMap G (p.particularVelocity v c u n + p.signedVelocity v c u n +
    meridionalComponents (p.temporalIncrement v c u) n +
    meridionalComponents (p.rankIncrement v c u) n))

/-- The direct part of a step velocity, carried by the two angular mean increments. -/
noncomputable def stepDirectPart : VelocityField :=
  polarVelocityMap a j (velocityMap G (angularComponents (p.temporalIncrement v c u) n +
    angularComponents (p.rankIncrement v c u) n))

end SplitStep

section MixedPrefixes

variable {ι : Type} (p : ℕ → CycleParameters ι) (c : Context CyclePoint)
    (seed : CycleState ι) (a : ℝ) (j : PolarCharts.Index) (G : ScaledGraph) (n : ℕ)

/-- The potential parts of the velocity stages: the velocity whose curl potential stage `k` must
realize. -/
noncomputable def potentialParts (k : ℕ) : VelocityField :=
  Nat.casesOn k (initialPotentialPart a j G n c seed.state)
    (fun k ↦ stepPotentialPart (p k) (CycleState.iterate p c seed k).coefficients c
      (CycleState.iterate p c seed k).state a j G n)

/-- The direct parts of the velocity stages. -/
noncomputable def directStages (k : ℕ) : VelocityField :=
  Nat.casesOn k (initialDirectPart a j G n seed.state)
    (fun k ↦ stepDirectPart (p k) (CycleState.iterate p c seed k).coefficients c
      (CycleState.iterate p c seed k).state a j G n)

/-- Each velocity stage splits into a potential-curl part and a direct part. -/
private theorem velocityStages_split (k : ℕ) :
    velocityStages p c seed a j G n k = potentialParts p c seed a j G n k +
      directStages p c seed a j G n k := by
  cases k with
  | zero =>
      change velocity a j G n c seed.state =
        initialPotentialPart a j G n c seed.state + initialDirectPart a j G n seed.state
      simp only [velocity, cylindricalVelocity,
        initialPotentialPart, initialDirectPart, incrementComponents_eq, meanComponents_split,
        map_add]
      abel
  | succ k =>
      change stepVelocity (p k) _ c _ a j G n =
        stepPotentialPart (p k) _ c _ a j G n + stepDirectPart (p k) _ c _ a j G n
      simp only [stepVelocity, stepComponents,
        stepPotentialPart, stepDirectPart, meanComponents_split, map_add]
      abel

/-- If each `A k` has curl equal to the potential part of stage `k` on `U`, the uncut mixed
velocity of `J` stages is the velocity of the `J`-th iterate on `U`. -/
theorem mixedVelocity_prefix {U : Set SpaceTime} (hU : IsOpen U)
    (A : ℕ → VelocityField) (hA : ∀ k, DifferentiableOn ℝ (A k) U)
    (hcurl : ∀ k, EqOn (SpatialCurl.spatialCurl (A k))
      (potentialParts p c seed a j G n k) U) (J : ℕ) :
    EqOn (MixedDiagonalResidual.uncutVelocity A (directStages p c seed a j G n) J)
      (velocity a j G n c (CycleState.iterate p c seed J).state) U := by
  intro z hz
  change SpatialCurl.spatialCurl (fun w ↦ ∑ k ∈ Finset.range (J + 1), A k w) z +
    (∑ k ∈ Finset.range (J + 1), directStages p c seed a j G n k z) = _
  rw [PhysicalParticularWave.spatialCurl_finset_sum (Finset.range (J + 1)) A
    (fun k _ ↦ (hA k).differentiableAt (hU.mem_nhds hz)), ← Finset.sum_add_distrib]
  calc
    _ = DiagonalJetBounds.uncutPrefix (velocityStages p c seed a j G n) (J + 1) z := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hcurl k hz]
      exact (congrFun (velocityStages_split p c seed a j G n k) z).symm
    _ = _ := congrFun (velocity_prefix p c seed a j G n J) z

end MixedPrefixes

end NavierStokes.CyclePhysicalPrefixes
