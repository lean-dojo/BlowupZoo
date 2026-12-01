/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Torus.Residual.Bridge

/-!
# Physical residuals in the slow-coordinate order `(T, Z)`

`PhysicalResidualBridge` uses slow coordinates `(Z, T)`, while the correction states use
`(T, Z)`. The isometry `swapCylinder` exchanges the two slow coordinates and leaves the radius,
the fast variables, the angle and the vector components unchanged. Every residual operator
commutes with this linear change of coordinates, so the bridge theorem transfers to the order
`(T, Z)`.

## Main definitions

* `swapSlow`, `swapCylinder`: the isometries exchanging the slow coordinates.
* `swapContext`, `swapState`: correction contexts and states in the swapped order.
* `MatchesAtTZ`: operators in `(T, Z)` order that match a graph at one band.
* `physicalToChartTZ`, `absoluteLiftTZ`: the chart maps in `(T, Z)` order.

## Main results

* `linearResidual_reindex`, `graphResidual_reindex`, `fullResidual_swap`: the residual operators
  commute with the swap.
* `context_fullResidual_physicalTZ`: the full correction-state residual in `(T, Z)` order is the
  scaled Cartesian Navier–Stokes residual.
-/

open NavierStokes.PhysicalResidualBridge (Cylinder Lift)

noncomputable section

namespace NavierStokes.PhysicalResidualTZ

open Set Filter Function HarmonicCalculus
open scoped Topology ContDiff

/-- The fixed isometric involution `(R,(Z,T),Y) ↔ (R,(T,Z),Y)`. -/
noncomputable def swapSlow : Lift ≃ₗᵢ[ℝ] Lift where
  toFun x := (x.1, ((x.2.1.2, x.2.1.1), x.2.2))
  invFun x := (x.1, ((x.2.1.2, x.2.1.1), x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖(x.1, ((x.2.1.2, x.2.1.1), x.2.2))‖ = ‖x‖
    simp only [Prod.norm_def]
    rw [max_comm ‖x.2.1.2‖ ‖x.2.1.1‖]

/-- `swapSlow` exchanges the two slow coordinates. -/
@[simp] theorem swapSlow_apply (x : Lift) :
    swapSlow x = (x.1, ((x.2.1.2, x.2.1.1), x.2.2)) := rfl

/-- Extension to the angular cylinder; the angle is not permuted. -/
noncomputable def swapCylinder : Cylinder ≃ₗᵢ[ℝ] Cylinder where
  toLinearEquiv := swapSlow.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)
  norm_map' x := by
    change max ‖swapSlow x.1‖ ‖x.2‖ = max ‖x.1‖ ‖x.2‖
    rw [swapSlow.norm_map]

/-- `swapCylinder` swaps the slow coordinates and keeps the angle. -/
@[simp] theorem swapCylinder_apply (x : Cylinder) :
    swapCylinder x = (swapSlow x.1, x.2) := rfl

/-- Applying `swapCylinder` twice is the identity. -/
theorem swapCylinder_swapCylinder (x : Cylinder) :
    swapCylinder (swapCylinder x) = x := rfl

section Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pullback of a vector field under a fixed linear change of coordinates. -/
noncomputable def reindexVector (e : E ≃L[ℝ] E) (V : E → E) (x : E) : E :=
  e.symm (V (e x))

/-- The chain rule is valid even for the total derivative convention at a
nondifferentiable point, because the coordinate change is an equivalence. -/
theorem fderiv_reindex (e : E ≃L[ℝ] E) (f : E → F) (x v : E) :
    fderiv ℝ (fun y ↦ f (e y)) x v = fderiv ℝ f (e x) (e v) := by
  change fderiv ℝ (f ∘ e) x v = _
  rw [e.comp_right_fderiv]
  rfl

/-- The derivative along a reindexed vector field is the reindexed derivative. -/
theorem along_reindex (e : E ≃L[ℝ] E) (V : E → E) (f : E → F) :
    along (reindexVector e V) (fun x ↦ f (e x)) = fun x ↦ along V f (e x) := by
  funext x
  unfold along reindexVector
  rw [fderiv_reindex, e.apply_symm_apply]

/-- `along_reindex` for one component of a vector-valued function. -/
private theorem along_reindex_component {ι : Type*} (e : E ≃L[ℝ] E) (V : E → E)
    (f : E → ι → F) (i : ι) :
    along (reindexVector e V) (fun x ↦ f (e x) i) =
      fun x ↦ along V (fun y ↦ f y i) (e x) :=
  along_reindex e V (fun y ↦ f y i)

/-- The cylindrical Laplacian of one component commutes with a linear change of coordinates. -/
private theorem cylindricalLaplacian_reindex_component {ι : Type*}
    (e : E ≃L[ℝ] E) (R : E → ℝ) (Vr Vθ Vz : E → E)
    (f : E → ι → F) (i : ι) (x : E) :
    cylindricalLaplacian (fun y ↦ R (e y)) (reindexVector e Vr)
      (reindexVector e Vθ) (reindexVector e Vz) (fun y ↦ f (e y) i) x =
      cylindricalLaplacian R Vr Vθ Vz (fun y ↦ f y i) (e x) := by
  simp only [cylindricalLaplacian, along_reindex_component, along_reindex]

/-- The complex transport term commutes with a linear change of coordinates. -/
private theorem transport_reindex (e : E ≃L[ℝ] E) (R : E → ℝ)
    (Vr Vθ Vz : E → E) (u v : E → ComplexVector) (x : E) :
    LinearWaveResidual.transport (fun y ↦ R (e y)) (reindexVector e Vr)
      (reindexVector e Vθ) (reindexVector e Vz)
      (fun y ↦ u (e y)) (fun y ↦ v (e y)) x =
      LinearWaveResidual.transport R Vr Vθ Vz u v (e x) := by
  funext i
  simp only [LinearWaveResidual.transport, along_reindex_component]

/-- The linear wave residual commutes with a linear change of coordinates. -/
private theorem linearResidual_reindex (e : E ≃L[ℝ] E) (epsilon : ℝ) (R : E → ℝ)
    (Vr Vθ Vz Vt : E → E) (B a : E → ComplexVector) (p : E → ℂ) (x : E) :
    LinearWaveResidual.linearResidual epsilon (fun y ↦ R (e y))
      (reindexVector e Vr) (reindexVector e Vθ) (reindexVector e Vz) (reindexVector e Vt)
      (fun y ↦ B (e y)) (fun y ↦ a (e y)) (fun y ↦ p (e y)) x =
      LinearWaveResidual.linearResidual epsilon R Vr Vθ Vz Vt B a p (e x) := by
  funext i
  simp only [LinearWaveResidual.linearResidual, LinearWaveResidual.gradient,
    transport_reindex, cylindricalVectorLaplacian, cylindricalLaplacian_reindex_component,
    along_reindex, along_reindex_component]

/-- The graph residual commutes with a linear change of coordinates. -/
private theorem graphResidual_reindex (e : E ≃L[ℝ] E) (epsilon : ℝ) (R : E → ℝ)
    (Vr Vθ Vz Vt : E → E) (a : E → Fin 3 → ℝ) (p : E → ℝ) (x : E) :
    PhysicalResidualBridge.graphResidual epsilon (fun y ↦ R (e y))
      (reindexVector e Vr) (reindexVector e Vθ) (reindexVector e Vz) (reindexVector e Vt)
      (fun y ↦ a (e y)) (fun y ↦ p (e y)) x =
      PhysicalResidualBridge.graphResidual epsilon R Vr Vθ Vz Vt a p (e x) := by
  funext i
  simp only [PhysicalResidualBridge.graphResidual, LinearWaveResidual.realTransport,
    LinearWaveResidual.realFrameLaplacian, cylindricalLaplacian_reindex_component,
    along_reindex, along_reindex_component]

end Calculus

/-- A lifted field with its slow coordinates swapped. -/
noncomputable def swapField (f : MeanIncrementBounds.Field Lift) : MeanIncrementBounds.Field Lift :=
  fun n x ↦ f n (swapSlow x)

/-- A triple of lifted fields with their slow coordinates swapped. -/
noncomputable def swapTriple (m : MeanIncrementBounds.Triple Lift) :
    MeanIncrementBounds.Triple Lift :=
  ⟨swapField m.radial, swapField m.angular, swapField m.axial⟩

/-- Mean-increment operators with the slow coordinates swapped. -/
noncomputable def swapOperators (o : MeanIncrementBounds.Operators Lift) :
    MeanIncrementBounds.Operators Lift where
  epsilon := o.epsilon
  radialFrequency := o.radialFrequency
  fastCoefficient := o.fastCoefficient
  radius := fun x ↦ o.radius (swapSlow x)
  radialProfile := fun x ↦ o.radialProfile (swapSlow x)
  eR := swapSlow o.eR
  eZ := swapSlow o.eZ
  eT := swapSlow o.eT
  vR := swapSlow o.vR
  vT := swapSlow o.vT

/-- A correction context with the slow coordinates swapped. -/
noncomputable def swapContext (c : CorrectionState.Context Lift) :
    CorrectionState.Context Lift where
  operators := swapOperators c.operators
  base := swapTriple c.base
  virtualTheta := swapField c.virtualTheta
  virtualAxial := swapField c.virtualAxial

/-- An oscillation with the slow coordinates swapped. -/
noncomputable def swapOscillation (f : CorrectionState.Oscillation Lift) :
    CorrectionState.Oscillation Lift := fun n x ↦ f n (swapCylinder x)

/-- Excluded errors with the slow coordinates swapped. -/
noncomputable def swapErrors (e : CorrectionState.ExcludedErrors Lift) :
    CorrectionState.ExcludedErrors Lift where
  base := swapOscillation e.base
  gaussian := swapOscillation e.gaussian
  aliasError := swapOscillation e.aliasError

/-- A correction state with the slow coordinates swapped. -/
noncomputable def swapState (s : CorrectionState.State Lift) : CorrectionState.State Lift where
  mean := swapTriple s.mean
  pressure := swapField s.pressure
  oscillation := swapOscillation s.oscillation
  oscillatoryPressure := fun n x ↦ s.oscillatoryPressure n (swapCylinder x)
  errors := swapErrors s.errors

/-- The virtual divergence of a swapped context is the swapped virtual divergence. -/
theorem virtualDivergence_swap (c : CorrectionState.Context Lift) (n : ℕ) (x : Cylinder) :
    LiftedMeanResidual.virtualDivergence (swapContext c) n x =
      LiftedMeanResidual.virtualDivergence c n (swapCylinder x) := by
  have hdiv (k : ℝ) (f : MeanIncrementBounds.Field Lift) :
      (swapOperators c.operators).radialDiv k (swapField f) =
        swapField (c.operators.radialDiv k f) := by
    have hf (n : ℕ) (x v : Lift) :
        fderiv ℝ (swapField f n) x (swapSlow v) = fderiv ℝ (f n) (swapSlow x) v := by
      change fderiv ℝ (fun y ↦ f n (swapSlow.toContinuousLinearEquiv y)) x (swapSlow v) = _
      rw [fderiv_reindex]
      rfl
    have hdr : (swapOperators c.operators).dr (swapField f) = swapField (c.operators.dr f) := by
      funext n x
      simp only [MeanIncrementBounds.Operators.dr, WeightedClasses.graphDerivative,
        swapOperators, hf, swapField]
    unfold MeanIncrementBounds.Operators.radialDiv
    rw [hdr]
    rfl
  change ![0, -((swapOperators c.operators).radialDiv 2 (swapField c.virtualTheta) n x.1),
      -((swapOperators c.operators).radialDiv 1 (swapField c.virtualAxial) n x.1)] = _
  rw [hdiv, hdiv]
  rfl

/-- Exact covariance of the full nonlinear correction residual.  It includes
the fixed base error once, exactly as in the original state definition. -/
theorem fullResidual_swap (c : CorrectionState.Context Lift) (s : CorrectionState.State Lift)
    (n : ℕ) (x : Cylinder) (i : Fin 3) :
    LiftedMeanResidual.fullResidual (swapContext c) (swapState s) n x i =
      LiftedMeanResidual.fullResidual c s n (swapCylinder x) i := by
  have hlin : LinearWaveResidual.linearResidual ((swapContext c).operators.epsilon n)
      (fun y : Cylinder ↦ (swapContext c).operators.radius y.1)
      (LiftedMeanResidual.radialDirection (swapContext c) n) HarmonicResidual.angularDirection
      (LiftedMeanResidual.axialDirection (swapContext c) n)
      (LiftedMeanResidual.timeDirection (swapContext c) n)
      (LiftedMeanResidual.complexBase (swapContext c) n)
      (LiftedMeanResidual.complexPerturbation (swapState s) n)
      (LiftedMeanResidual.complexPressure (swapState s) n) x =
    LinearWaveResidual.linearResidual (c.operators.epsilon n)
      (fun y : Cylinder ↦ c.operators.radius y.1)
      (LiftedMeanResidual.radialDirection c n) HarmonicResidual.angularDirection
      (LiftedMeanResidual.axialDirection c n) (LiftedMeanResidual.timeDirection c n)
      (LiftedMeanResidual.complexBase c n) (LiftedMeanResidual.complexPerturbation s n)
      (LiftedMeanResidual.complexPressure s n) (swapCylinder x) :=
    linearResidual_reindex swapCylinder.toContinuousLinearEquiv
      (c.operators.epsilon n) (fun y : Cylinder ↦ c.operators.radius y.1)
      (LiftedMeanResidual.radialDirection c n) HarmonicResidual.angularDirection
      (LiftedMeanResidual.axialDirection c n) (LiftedMeanResidual.timeDirection c n)
      (LiftedMeanResidual.complexBase c n) (LiftedMeanResidual.complexPerturbation s n)
      (LiftedMeanResidual.complexPressure s n) x
  have hquad : LinearWaveResidual.transport
      (fun y : Cylinder ↦ (swapContext c).operators.radius y.1)
      (LiftedMeanResidual.radialDirection (swapContext c) n) HarmonicResidual.angularDirection
      (LiftedMeanResidual.axialDirection (swapContext c) n)
      (LiftedMeanResidual.complexPerturbation (swapState s) n)
      (LiftedMeanResidual.complexPerturbation (swapState s) n) x =
    LinearWaveResidual.transport (fun y : Cylinder ↦ c.operators.radius y.1)
      (LiftedMeanResidual.radialDirection c n) HarmonicResidual.angularDirection
      (LiftedMeanResidual.axialDirection c n)
      (LiftedMeanResidual.complexPerturbation s n) (LiftedMeanResidual.complexPerturbation s n)
      (swapCylinder x) :=
    transport_reindex swapCylinder.toContinuousLinearEquiv
      (fun y : Cylinder ↦ c.operators.radius y.1)
      (LiftedMeanResidual.radialDirection c n) HarmonicResidual.angularDirection
      (LiftedMeanResidual.axialDirection c n)
      (LiftedMeanResidual.complexPerturbation s n) (LiftedMeanResidual.complexPerturbation s n) x
  unfold LiftedMeanResidual.fullResidual HarmonicResidual.Pointwise.nonlinearResidual
  rw [hlin, hquad, virtualDivergence_swap]
  rfl

/-- Operator data in the order `(T,Z)`.  No derivative identity is
assumed: all derivative transport is supplied by the preceding theorems. -/
structure MatchesAtTZ (o : MeanIncrementBounds.Operators Lift)
    (G : PhysicalResidualBridge.ScaledGraph) (n : ℕ) : Prop where
  /-- The band epsilon equals the graph epsilon. -/
  epsilon : o.epsilon n = G.epsilon
  /-- The band radial frequency equals the graph frequency. -/
  frequency : o.radialFrequency n = G.frequency
  /-- The band fast coefficient equals the graph fast coefficient. -/
  fast : o.fastCoefficient n = G.fastCoefficient
  /-- The radius operator is projection onto the radial coordinate. -/
  radius : o.radius = Prod.fst
  /-- The radial profile is the graph radial speed evaluated at the radius. -/
  profile : o.radialProfile = fun x ↦ GraphCalculus.radialSpeed G.exponent x.1
  /-- The radial derivative direction is the unit radial coordinate vector. -/
  eR : o.eR = (1, (0, 0))
  /-- The axial derivative direction selects Z in the slow-coordinate order `(T, Z)`. -/
  eZ : o.eZ = (0, ((0, 1), 0))
  /-- The time derivative direction selects T in the slow-coordinate order `(T, Z)`. -/
  eT : o.eT = (0, ((1, 0), 0))
  /-- The radial physical direction occupies the final vector component of the lift. -/
  vR : o.vR = (0, (0, G.radialVector))
  /-- The temporal physical direction occupies the final vector component of the lift. -/
  vT : o.vT = (0, (0, G.temporalVector))

/-- Operator data matching in `(T,Z)` order match the graph after the swap. -/
theorem MatchesAtTZ.toMatchesAt {o : MeanIncrementBounds.Operators Lift}
    {G : PhysicalResidualBridge.ScaledGraph} {n : ℕ} (H : MatchesAtTZ o G n) :
    PhysicalResidualBridge.MatchesAt (swapOperators o) G n := by
  refine ⟨H.epsilon, H.frequency, H.fast, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [swapOperators, H.radius, H.profile, H.eR, H.eZ, H.eT, H.vR, H.vT] <;> rfl

/-- The scaled physical graph, with the slow coordinates in `(T,Z)` order. -/
noncomputable def graphMapTZ (G : PhysicalResidualBridge.ScaledGraph)
    (p : ProblemStatement.SpaceTime) : Cylinder := swapCylinder (G.map p)

/-- The positive-radius space-time points whose graph image lies in `U`. -/
noncomputable def graphSourceTZ (G : PhysicalResidualBridge.ScaledGraph) (U : Set Cylinder) :
    Set ProblemStatement.SpaceTime := {p | 0 < p.2 0 ∧ graphMapTZ G p ∈ U}

/-- The radial graph vector field in `(T,Z)` order. -/
noncomputable def graphRadialTZ (G : PhysicalResidualBridge.ScaledGraph) : Cylinder → Cylinder :=
  reindexVector swapCylinder.toContinuousLinearEquiv G.radial

/-- The angular graph vector field in `(T,Z)` order. -/
noncomputable def graphAngularTZ : Cylinder → Cylinder :=
  reindexVector swapCylinder.toContinuousLinearEquiv PhysicalResidualBridge.ScaledGraph.angular

/-- The axial graph vector field in `(T,Z)` order. -/
noncomputable def graphAxialTZ (G : PhysicalResidualBridge.ScaledGraph) : Cylinder → Cylinder :=
  reindexVector swapCylinder.toContinuousLinearEquiv G.axial

/-- The temporal graph vector field in `(T,Z)` order. -/
noncomputable def graphTemporalTZ (G : PhysicalResidualBridge.ScaledGraph) : Cylinder → Cylinder :=
  reindexVector swapCylinder.toContinuousLinearEquiv G.temporal

/-- The axial field in `(T,Z)` order is `ε` in the axial slot. -/
theorem graphAxialTZ_apply (G : PhysicalResidualBridge.ScaledGraph) (x : Cylinder) :
    graphAxialTZ G x = ((0, ((0, G.epsilon), 0)), 0) := rfl

/-- The temporal field in `(T,Z)` order is `-ε` in the time slot plus the fast temporal
vector. -/
theorem graphTemporalTZ_apply (G : PhysicalResidualBridge.ScaledGraph) (x : Cylinder) :
    graphTemporalTZ G x = ((0, ((-G.epsilon, 0), G.fastCoefficient • G.temporalVector)), 0) := rfl

/-- The radial field is unchanged by the swap. -/
theorem graphRadialTZ_eq (G : PhysicalResidualBridge.ScaledGraph) :
    graphRadialTZ G = G.radial := rfl

/-- The angular field is unchanged by the swap. -/
theorem graphAngularTZ_eq : graphAngularTZ = PhysicalResidualBridge.ScaledGraph.angular := rfl

/-- The physical velocity of a cylinder field given in `(T,Z)` order. -/
noncomputable def velocityTZ (G : PhysicalResidualBridge.ScaledGraph)
    (a : Cylinder → Fin 3 → ℝ) : ProblemStatement.VelocityField :=
  G.velocity (fun x ↦ a (swapCylinder x))

/-- The physical pressure of a cylinder pressure given in `(T,Z)` order. -/
noncomputable def pressureTZ (G : PhysicalResidualBridge.ScaledGraph)
    (p : Cylinder → ℝ) : ProblemStatement.PressureField :=
  G.pressure (fun x ↦ p (swapCylinder x))

/-- Exact covariance of the complete real graph equation in the two layouts. -/
theorem graphResidual_swap (G : PhysicalResidualBridge.ScaledGraph)
    (a : Cylinder → Fin 3 → ℝ) (p : Cylinder → ℝ) (x : Cylinder) :
    PhysicalResidualBridge.graphResidual G.epsilon PhysicalResidualBridge.ScaledGraph.radius
      G.radial PhysicalResidualBridge.ScaledGraph.angular G.axial G.temporal
      (fun y ↦ a (swapCylinder y)) (fun y ↦ p (swapCylinder y)) x =
    PhysicalResidualBridge.graphResidual G.epsilon PhysicalResidualBridge.ScaledGraph.radius
      (graphRadialTZ G) graphAngularTZ (graphAxialTZ G) (graphTemporalTZ G)
      a p (swapCylinder x) := by
  exact (graphResidual_reindex swapCylinder.toContinuousLinearEquiv G.epsilon
    PhysicalResidualBridge.ScaledGraph.radius G.radial PhysicalResidualBridge.ScaledGraph.angular
    G.axial G.temporal (fun y ↦ a (swapCylinder y)) (fun y ↦ p (swapCylinder y))
    (swapCylinder x)).symm

/-- The same fixed linear chart map used by the variable-gauge mean, in `(T,Z)` order. -/
noncomputable def physicalToChartTZ (h : ℝ) (n k : ℕ) : Lift →L[ℝ] Lift :=
  swapSlow.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((MeanChartCompatibility.physicalToChart h n k).comp
      swapSlow.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The absolute lift in `(T,Z)` order. -/
noncomputable def absoluteLiftTZ (h : ℝ) (p : ProblemStatement.SpaceTime) : Lift :=
  swapSlow (PhysicalResidualBridge.absoluteLift h p)

/-- At positive radius, the common graph in `(T,Z)` order is the chart map of the absolute
lift, with the angle. -/
theorem commonGraph_eq_physicalToChartTZ (h : ℝ) (n k : ℕ) {p : ProblemStatement.SpaceTime}
    (hr : 0 < p.2 0) :
    graphMapTZ (PhysicalResidualBridge.commonGraph (ChartScales.Q n) h k) p =
      (physicalToChartTZ h n k (absoluteLiftTZ h p), p.2 1) := by
  unfold graphMapTZ
  rw [PhysicalResidualBridge.commonGraph_eq_physicalToChart h n k hr]
  rfl

/-- The full correction-state residual in `(T,Z)` coordinates is the
scaled Cartesian Navier–Stokes residual. The fixed base-pressure equation
and the neighborhood representation of the physical fields remain explicit. -/
theorem context_fullResidual_physicalTZ {Q : ℝ} (hQ : 0 < Q) (h : ℝ) (k n : ℕ)
    (c : CorrectionState.Context Lift) (s : CorrectionState.State Lift)
    (H : MatchesAtTZ c.operators (PhysicalResidualBridge.commonGraph Q h k) n)
    {U : Set Cylinder} (hU : IsOpen U) (hR : ∀ x ∈ U, x.1.1 ≠ 0)
    {p₀ : Cylinder → ℝ}
    (hB : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ PhysicalResidualBridge.baseComponents c n x i) U)
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ PhysicalResidualBridge.incrementComponents s n x i) U)
    (hp₀ : ContDiffOn ℝ ∞ p₀ U) (hp : ContDiffOn ℝ ∞ (s.totalPressureIncrement n) U)
    {t : ℝ} {q : ℝ^3}
    (hz : (t, q) ∈ graphSourceTZ (PhysicalResidualBridge.commonGraph Q h k) U)
    (hbase : ∀ i, PhysicalResidualBridge.graphResidual (Q ^ h)
      PhysicalResidualBridge.ScaledGraph.radius
      (graphRadialTZ (PhysicalResidualBridge.commonGraph Q h k)) graphAngularTZ
      (graphAxialTZ (PhysicalResidualBridge.commonGraph Q h k))
      (graphTemporalTZ (PhysicalResidualBridge.commonGraph Q h k))
      (PhysicalResidualBridge.baseComponents c n) p₀
      (graphMapTZ (PhysicalResidualBridge.commonGraph Q h k) (t, q)) i =
        LiftedMeanResidual.virtualDivergence c n
          (graphMapTZ (PhysicalResidualBridge.commonGraph Q h k) (t, q)) i +
        s.errors.base n (graphMapTZ (PhysicalResidualBridge.commonGraph Q h k) (t, q)) i)
    {u : ProblemStatement.VelocityField} {P : ProblemStatement.PressureField}
    (hu : ContDiffAt ℝ 2 u (t, CylindricalResidual.chart q))
    (hP : DifferentiableAt ℝ P (t, CylindricalResidual.chart q))
    (hrep : (fun z : ProblemStatement.SpaceTime ↦ u
      (z.1, CylindricalResidual.chart z.2)) =ᶠ[𝓝 (t, q)]
      (fun z ↦ CylindricalResidual.frame (z.2 1)
        (velocityTZ (PhysicalResidualBridge.commonGraph Q h k)
          (fun y j ↦ PhysicalResidualBridge.baseComponents c n y j +
            PhysicalResidualBridge.incrementComponents s n y j) z)))
    (hpRep : CylindricalResidual.pressurePullback P =ᶠ[𝓝 (t, q)]
      pressureTZ (PhysicalResidualBridge.commonGraph Q h k)
        (fun y ↦ p₀ y + s.totalPressureIncrement n y)) (i : Fin 3) :
    LiftedMeanResidual.fullResidual c s n
      (graphMapTZ (PhysicalResidualBridge.commonGraph Q h k) (t, q)) i =
      Q ^ (2 * CoordinateAlgebra.A h + 1 / 2) *
        CylindricalResidual.frame (-(q 1))
          (ProblemStatement.navierStokesResidual u P t (CylindricalResidual.chart q)) i := by
  let V : Set Cylinder := swapCylinder ⁻¹' U
  have hV : IsOpen V := hU.preimage swapCylinder.continuous
  have hRV : ∀ x ∈ V, x.1.1 ≠ 0 := fun x hx ↦ hR (swapCylinder x) hx
  have hBV (j : Fin 3) : ContDiffOn ℝ ∞
      (fun x ↦ PhysicalResidualBridge.baseComponents (swapContext c) n x j) V :=
    (hB j).comp swapCylinder.contDiff.contDiffOn (fun _ hx ↦ hx)
  have haV (j : Fin 3) : ContDiffOn ℝ ∞
      (fun x ↦ PhysicalResidualBridge.incrementComponents (swapState s) n x j) V :=
    (ha j).comp swapCylinder.contDiff.contDiffOn (fun _ hx ↦ hx)
  have hpV : ContDiffOn ℝ ∞ ((swapState s).totalPressureIncrement n) V :=
    hp.comp swapCylinder.contDiff.contDiffOn (fun _ hx ↦ hx)
  have hp₀V : ContDiffOn ℝ ∞ (fun x ↦ p₀ (swapCylinder x)) V :=
    hp₀.comp swapCylinder.contDiff.contDiffOn (fun _ hx ↦ hx)
  have hbaseV : ∀ j, PhysicalResidualBridge.graphResidual (Q ^ h)
      PhysicalResidualBridge.ScaledGraph.radius
      (PhysicalResidualBridge.commonGraph Q h k).radial PhysicalResidualBridge.ScaledGraph.angular
      (PhysicalResidualBridge.commonGraph Q h k).axial
        (PhysicalResidualBridge.commonGraph Q h k).temporal
      (PhysicalResidualBridge.baseComponents (swapContext c) n)
      (fun x ↦ p₀ (swapCylinder x)) ((PhysicalResidualBridge.commonGraph Q h k).map (t, q)) j =
        LiftedMeanResidual.virtualDivergence (swapContext c) n
          ((PhysicalResidualBridge.commonGraph Q h k).map (t, q)) j +
        (swapState s).errors.base n ((PhysicalResidualBridge.commonGraph Q h k).map (t, q)) j := by
    intro j
    change PhysicalResidualBridge.graphResidual (PhysicalResidualBridge.commonGraph Q h k).epsilon
      PhysicalResidualBridge.ScaledGraph.radius
      (PhysicalResidualBridge.commonGraph Q h k).radial PhysicalResidualBridge.ScaledGraph.angular
      (PhysicalResidualBridge.commonGraph Q h k).axial
        (PhysicalResidualBridge.commonGraph Q h k).temporal
      (fun x ↦ PhysicalResidualBridge.baseComponents c n (swapCylinder x))
      (fun x ↦ p₀ (swapCylinder x)) ((PhysicalResidualBridge.commonGraph Q h k).map (t, q)) j = _
    rw [graphResidual_swap, virtualDivergence_swap]
    exact hbase j
  have he := PhysicalResidualBridge.context_fullResidual_physical hQ h k n
    (swapContext c) (swapState s) H.toMatchesAt hV hRV hBV haV hp₀V hpV hz hbaseV hu hP hrep hpRep i
  rw [fullResidual_swap] at he
  exact he

end NavierStokes.PhysicalResidualTZ
