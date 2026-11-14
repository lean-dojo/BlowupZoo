/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Mean.Local.LiftedResidual
import NavierStokes.Original.Mean.Stage.ChartCompatibility
import CAS.ExactTactic

/-!
# The physical residual of a scaled graph pullback

A scaled graph maps physical space-time to cylinder points: a lifted point with radius, slow
`(Z, T)` coordinates and fast variables, plus the cylindrical angle, which stays separate. Pulled
back along such a map, the real graph-coordinate residual is the cylindrical Navier–Stokes residual;
the identity specializes to the common graphs `commonGraph Q h i` of the charts (6.1). Matching a
correction context with a graph (`MatchesAt`) writes the correction-state residual as a scaled
Cartesian Navier–Stokes residual. Every differential operator is a Fréchet derivative.

The residual normalization follows (6.1): a physical residual has the chart representative obtained
by multiplication by `Q^(2A+1/2)`. SymLean supplies the `cas` tactic for the scale identities of the
common graph, and LeanPDE the rule for `partialDeriv` under a continuous linear map.

## Main definitions

* `graphResidual`: the real graph-coordinate residual.
* `PullbackData`: the differential data of a generic pullback.
* `ScaledGraph`: the numerical and directional data of one chart, with its map
  `ScaledGraph.map`, velocity `ScaledGraph.velocity` and pressure `ScaledGraph.pressure`.
* `commonGraph`: the scaled graph of an integer-cover chart.
* `MatchesAt`: operators of a correction context that match a graph at one band.

## Main results

* `graphResidual_scaled_pull`, `graphResidual_eq_cylindrical`: the pulled-back graph residual is
  the cylindrical residual.
* `ScaledGraph.physical_residual`, `commonGraph_physical_residual`: the physical residual of the
  pulled-back fields.
* `context_fullResidual_physical`: for operators matching `commonGraph Q h k`, the full
  correction residual at the graph point is `Q^(2A+1/2)` times the rotated Navier–Stokes
  residual of any physical fields represented by the graph fields near the source point.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.1: the charts (6.1) and the chart representative of a physical residual, with the
  factor `Q^(2A+1/2)`.
-/

namespace NavierStokes.PhysicalResidualBridge

open Set Filter Function
open scoped Topology ContDiff
open ProblemStatement HarmonicCalculus

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The complete real graph-coordinate residual, including the quadratic
transport term and the cylindrical connection terms. -/
noncomputable def graphResidual (ε : ℝ) (R : E → ℝ) (Vr Vθ Vz Vt : E → E)
    (a : E → Fin 3 → ℝ) (p : E → ℝ) (x : E) : Fin 3 → ℝ := fun i ↦
  along Vt (fun y ↦ a y i) x +
    LinearWaveResidual.realTransport R Vr Vθ Vz a a x i -
    ε * LinearWaveResidual.realFrameLaplacian R Vr Vθ Vz a x i +
    ![along Vr p x, (R x)⁻¹ * along Vθ p x, along Vz p x] i

/-- Chain rule for a directional derivative along a pulled-back field: if `DΓ` maps `V` to
`k • W`, then differentiating `c * f ∘ Γ` along `V` gives `c * k` times the derivative of
`f` along `W`. -/
theorem along_scaled_pull {Γ : E → F} {V : E → E} {W : F → F}
    {f : F → ℝ} {x : E} (c k : ℝ)
    (hΓ : DifferentiableAt ℝ Γ x) (hf : DifferentiableAt ℝ f (Γ x))
    (hV : fderiv ℝ Γ x (V x) = k • W (Γ x)) :
    along V (fun y ↦ c * f (Γ y)) x = c * k * along W f (Γ x) := by
  have hd := (hf.hasFDerivAt.comp x hΓ.hasFDerivAt).const_mul c
  dsimp only [Function.comp_def] at hd
  unfold along
  rw [hd.fderiv]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
    hV, map_smul, smul_eq_mul]
  ring

/-- Repeating the derivative differentiates the target direction
field as well.  In particular this includes the radial-profile derivative. -/
private theorem along_twice_scaled_pull {Ω : Set E} {U : Set F} {Γ : E → F}
    {V : E → E} {W : F → F} {f : F → ℝ} {x : E} (c k : ℝ)
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hΓ : ContDiffOn ℝ ∞ Γ Ω)
    (hmap : MapsTo Γ Ω U) (hW : ContDiffOn ℝ ∞ W U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hV : ∀ y ∈ Ω, fderiv ℝ Γ y (V y) = k • W (Γ y)) (hx : x ∈ Ω) :
    along V (along V (fun y ↦ c * f (Γ y))) x =
      c * k ^ 2 * along W (along W f) (Γ x) := by
  have he : EqOn (along V (fun y ↦ c * f (Γ y)))
      (fun y ↦ (c * k) * along W f (Γ y)) Ω := by
    intro y hy
    exact along_scaled_pull c k
      ((hΓ.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))
      ((hf.contDiffAt (hU.mem_nhds (hmap hy))).differentiableAt (by simp)) (hV y hy)
  rw [along_congr hΩ he hx]
  rw [along_scaled_pull (c * k) k
    ((hΓ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
    (((contDiffOn_along hU hW hf).contDiffAt (hU.mem_nhds (hmap hx))).differentiableAt
      (by simp)) (hV x hx)]
  ring

/-- Differential data for the generic pullback calculation `graphResidual_scaled_pull`. The
explicit physical graph supplies every field (`ScaledGraph.pullbackData`). -/
structure PullbackData (Ω : Set E) (U : Set F) (Γ : E → F)
    (l v : ℝ) (R : F → ℝ) (Vr Vθ Vz Vt : F → F)
    (Sr Sθ Sz St : E → E) (r : E → ℝ) : Prop where
  /-- The source domain of the pullback map is open. -/
  source_open : IsOpen Ω
  /-- The target domain of the pullback map is open. -/
  target_open : IsOpen U
  /-- The pullback map is smooth on the source domain. -/
  smooth : ContDiffOn ℝ ∞ Γ Ω
  /-- The pullback map sends the source domain into the target domain. -/
  mapsTo : MapsTo Γ Ω U
  /-- The target radial vector field is smooth on the target domain. -/
  radial_smooth : ContDiffOn ℝ ∞ Vr U
  /-- The target angular vector field is smooth on the target domain. -/
  angular_smooth : ContDiffOn ℝ ∞ Vθ U
  /-- The target axial vector field is smooth on the target domain. -/
  axial_smooth : ContDiffOn ℝ ∞ Vz U
  /-- The differential sends the source radial field to `l` times the target radial field. -/
  radial : ∀ x ∈ Ω, fderiv ℝ Γ x (Sr x) = l • Vr (Γ x)
  /-- The differential sends the source angular field to the target angular field. -/
  angular : ∀ x ∈ Ω, fderiv ℝ Γ x (Sθ x) = Vθ (Γ x)
  /-- The differential sends the source axial field to `l` times the target axial field. -/
  axial : ∀ x ∈ Ω, fderiv ℝ Γ x (Sz x) = l • Vz (Γ x)
  /-- The differential sends the source time field to `v * l` times the target time field. -/
  temporal : ∀ x ∈ Ω, fderiv ℝ Γ x (St x) = (v * l) • Vt (Γ x)
  /-- The target radius pulled back to the source is `l` times the source radius. -/
  radius : ∀ x ∈ Ω, R (Γ x) = l * r x

/-- Pulling the graph residual back along scaled coordinates multiplies it by `v² l`, with source
viscosity `μ = v ε / l` and a coordinate map that need not be injective. -/
theorem graphResidual_scaled_pull {Ω : Set E} {U : Set F} {Γ : E → F}
    {l v ε μ : ℝ} {R : F → ℝ} {Vr Vθ Vz Vt : F → F}
    {Sr Sθ Sz St : E → E} {r : E → ℝ}
    (G : PullbackData Ω U Γ l v R Vr Vθ Vz Vt Sr Sθ Sz St r)
    (hl : l ≠ 0) (hμ : μ = v * ε / l)
    {a : F → Fin 3 → ℝ} {p : F → ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ a y i) U)
    (hp : ContDiffOn ℝ ∞ p U) {x : E} (hx : x ∈ Ω) (hr : r x ≠ 0) (i : Fin 3) :
    graphResidual μ r Sr Sθ Sz St (fun y j ↦ v * a (Γ y) j)
      (fun y ↦ v ^ 2 * p (Γ y)) x i =
      v ^ 2 * l * graphResidual ε R Vr Vθ Vz Vt a p (Γ x) i := by
  have hdΓ := (G.smooth.contDiffAt (G.source_open.mem_nhds hx)).differentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hda j := ((ha j).contDiffAt (G.target_open.mem_nhds (G.mapsTo hx))).differentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hdp := (hp.contDiffAt (G.target_open.mem_nhds (G.mapsTo hx))).differentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hθ (y : E) (hy : y ∈ Ω) : fderiv ℝ Γ y (Sθ y) = (1 : ℝ) • Vθ (Γ y) := by
    simpa only [one_smul] using G.angular y hy
  have hAr j c := along_scaled_pull c l hdΓ (hda j) (G.radial x hx)
  have hAθ j c := along_scaled_pull c 1 hdΓ (hda j) (hθ x hx)
  have hAz j c := along_scaled_pull c l hdΓ (hda j) (G.axial x hx)
  have hAt j c := along_scaled_pull c (v * l) hdΓ (hda j) (G.temporal x hx)
  have hArr j c := along_twice_scaled_pull c l G.source_open G.target_open G.smooth
    G.mapsTo G.radial_smooth (ha j) G.radial hx
  have hAθθ j c := along_twice_scaled_pull c 1 G.source_open G.target_open G.smooth
    G.mapsTo G.angular_smooth (ha j) hθ hx
  have hAzz j c := along_twice_scaled_pull c l G.source_open G.target_open G.smooth
    G.mapsTo G.axial_smooth (ha j) G.axial hx
  have hPr := along_scaled_pull (v ^ 2) l hdΓ hdp (G.radial x hx)
  have hPθ := along_scaled_pull (v ^ 2) 1 hdΓ hdp (hθ x hx)
  have hPz := along_scaled_pull (v ^ 2) l hdΓ hdp (G.axial x hx)
  rw [hμ]
  fin_cases i <;>
    simp only [graphResidual, LinearWaveResidual.realTransport,
      LinearWaveResidual.realFrameLaplacian, LinearWaveResidual.realAngularGenerator,
      cylindricalLaplacian, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_zero,
      Matrix.cons_val_one, hAr, hAθ, hAz, hAt, hArr, hAθθ, hAzz, hPr, hPθ, hPz,
      smul_eq_mul, G.radius x hx] <;>
    field_simp [hl, hr] ; ring

/-- In Cartesian directions with the coordinate radius, the graph residual is the cylindrical
Navier–Stokes residual. -/
theorem graphResidual_eq_cylindrical {U : Set SpaceTime}
    {a : VelocityField} {p : PressureField} {t : ℝ} {q : ℝ^3}
    (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U)
    (hp : ContDiffOn ℝ ∞ p U) (hx : (t, q) ∈ U) :
    graphResidual 1 LinearWaveResidual.coordinateRadius
      (LinearWaveResidual.spaceDirection 0) (LinearWaveResidual.spaceDirection 1)
      (LinearWaveResidual.spaceDirection 2) LinearWaveResidual.physicalTimeDirection
      (fun z i ↦ a z i) p (t, q) =
      fun i ↦ CylindricalResidual.cylindricalResidual a p t q i := by
  have hAc (i : Fin 3) : ContDiffOn ℝ ∞ (fun z ↦ a z i) U :=
    (AxisymmetricFields.projection i).contDiff.comp_contDiffOn ha
  have had := (ha.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hpd := (hp.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have has : ContDiffAt ℝ 2 (fun y : ℝ^3 ↦ a (t, y)) q :=
    ((ha.contDiffAt (hU.mem_nhds hx)).comp q (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hasd := has.differentiableAt (by norm_num)
  have hfirst (i j : Fin 3) :
      along (LinearWaveResidual.spaceDirection i) (fun z ↦ a z j) (t, q) =
      ∂[i] (fun y ↦ a (t, y)) q j := by
    rw [LinearWaveResidual.along_space_slice
      (((hAc j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
    exact (AxisymmetricFields.projection j).partialDeriv_comp i hasd
  have hLap (j : Fin 3) : cylindricalLaplacian LinearWaveResidual.coordinateRadius
      (LinearWaveResidual.spaceDirection 0) (LinearWaveResidual.spaceDirection 1)
      (LinearWaveResidual.spaceDirection 2) (fun z ↦ a z j) (t, q) =
      PDE.CoordinateSystems.cylindricalLaplacian (fun y ↦ a (t, y)) q j := by
    rw [LinearWaveResidual.laplacian_space_slice hU (hAc j) hx]
    exact CylindricalResidual.cylindricalLaplacian_component has j
  have htime (j : Fin 3) :
      along LinearWaveResidual.physicalTimeDirection (fun z ↦ a z j) (t, q) =
      temporalDerivative a t q j := by
    calc
      _ = (along LinearWaveResidual.physicalTimeDirection a (t, q)) j :=
        LinearWaveResidual.along_map (AxisymmetricFields.projection j) _ had
      _ = _ := congrArg (fun v : ℝ^3 ↦ v j) (LinearWaveResidual.along_time_slice had)
  ext i
  fin_cases i <;>
    simp [graphResidual, LinearWaveResidual.realTransport,
      LinearWaveResidual.realFrameLaplacian, LinearWaveResidual.realAngularGenerator,
      hfirst, hLap, htime, LinearWaveResidual.along_space_slice hpd,
      LinearWaveResidual.coordinateRadius, CylindricalResidual.cylindricalResidual,
      CylindricalResidual.vectorAdvection, CylindricalResidual.vectorLaplacian,
      CylindricalResidual.scalarGradient, CylindricalResidual.connection_apply] <;> ring

/-- Lifted points: a radius, the slow plane and the fast plane. -/
abbrev Lift := ℝ × (Plane × Plane)
/-- Cylinder points: a lifted point and the angle. -/
abbrev Cylinder := Lift × ℝ

/-- Numerical and directional data of one fixed chart. -/
structure ScaledGraph where
  /-- The factor multiplying the physical radius. -/
  radialScale : ℝ
  /-- The velocity scale; it multiplies the slow time and the fast time. -/
  velocityScale : ℝ
  /-- The slow scale `ε` multiplying the axial and slow time coordinates. -/
  epsilon : ℝ
  /-- The exponent of the radius in the fast radial phase. -/
  exponent : ℝ
  /-- The frequency of the fast radial phase. -/
  frequency : ℝ
  /-- The coefficient of time in the fast temporal phase. -/
  fastCoefficient : ℝ
  /-- The fast direction of the radial phase. -/
  radialVector : Plane
  /-- The fast direction of the temporal phase. -/
  temporalVector : Plane

namespace ScaledGraph

/-- The graph map from physical space-time to cylinder points. -/
noncomputable def map (G : ScaledGraph) (p : SpaceTime) : Cylinder :=
  ((G.radialScale * p.2 0,
    ((G.radialScale * G.epsilon * p.2 2,
       G.velocityScale * G.radialScale * G.epsilon * (1 - p.1)),
     (G.frequency * (G.radialScale * p.2 0) ^ G.exponent) • G.radialVector +
       (G.velocityScale * G.radialScale * G.fastCoefficient * p.1) • G.temporalVector)),
    p.2 1)

/-- The radius of a cylinder point. -/
noncomputable def radius (x : Cylinder) : ℝ := x.1.1

/-- The radial graph vector field, including the fast radial phase speed. -/
noncomputable def radial (G : ScaledGraph) (x : Cylinder) : Cylinder :=
  ((1, ((0, 0), (G.frequency * GraphCalculus.radialSpeed G.exponent x.1.1) •
    G.radialVector)), 0)

/-- The angular graph vector field. -/
noncomputable def angular (_x : Cylinder) : Cylinder := (0, 1)

/-- The axial graph vector field: `ε` in the slow `Z` slot. -/
noncomputable def axial (G : ScaledGraph) (_x : Cylinder) : Cylinder :=
  ((0, ((G.epsilon, 0), 0)), 0)

/-- The temporal graph vector field: `-ε` in the slow `T` slot plus the fast temporal vector. -/
noncomputable def temporal (G : ScaledGraph) (_x : Cylinder) : Cylinder :=
  ((0, ((0, -G.epsilon), G.fastCoefficient • G.temporalVector)), 0)

/-- Away from the axis the graph map is smooth. -/
theorem map_smoothAt (G : ScaledGraph) {p : SpaceTime}
    (hr : G.radialScale * p.2 0 ≠ 0) : ContDiffAt ℝ ∞ G.map p := by
  have hP (j : Fin 3) : ContDiffAt ℝ ∞ (fun z : SpaceTime ↦ z.2 j) p :=
    (PhysicalGraphBounds.coordinateProjection j).contDiff.contDiffAt
  have hR : ContDiffAt ℝ ∞ (fun z : SpaceTime ↦ G.radialScale * z.2 0) p :=
    contDiffAt_const.mul (hP 0)
  have hY : ContDiffAt ℝ ∞ (fun z : SpaceTime ↦
      (G.frequency * (G.radialScale * z.2 0) ^ G.exponent) • G.radialVector) p :=
    (contDiffAt_const.mul (hR.rpow_const_of_ne hr)).smul contDiffAt_const
  have hT : ContDiffAt ℝ ∞ (fun z : SpaceTime ↦
      (G.velocityScale * G.radialScale * G.fastCoefficient * z.1) • G.temporalVector) p :=
    (contDiffAt_const.mul contDiffAt_fst).smul contDiffAt_const
  exact (hR.prodMk (((contDiffAt_const.mul (hP 2)).prodMk
    (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_fst))).prodMk
      (hY.add hT))).prodMk (hP 1)

/-- The derivative of the graph map applied to a tangent vector. -/
private theorem fderiv_map_apply (G : ScaledGraph) {p : SpaceTime}
    (hr : G.radialScale * p.2 0 ≠ 0) (w : SpaceTime) :
    fderiv ℝ G.map p w =
    ((G.radialScale * w.2 0,
      ((G.radialScale * G.epsilon * w.2 2,
        -(G.velocityScale * G.radialScale * G.epsilon) * w.1),
       (G.frequency * GraphCalculus.radialSpeed G.exponent
          (G.radialScale * p.2 0) * G.radialScale * w.2 0) • G.radialVector +
         (G.velocityScale * G.radialScale * G.fastCoefficient * w.1) • G.temporalVector)),
      w.2 1) := by
  have hP (j : Fin 3) : HasFDerivAt (fun z : SpaceTime ↦ z.2 j)
      (PhysicalGraphBounds.coordinateProjection j) p :=
    (PhysicalGraphBounds.coordinateProjection j).hasFDerivAt
  have htime : HasFDerivAt (fun z : SpaceTime ↦ z.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ^3) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ^3).hasFDerivAt
  have hR := (hP 0).const_mul G.radialScale
  have hY := ((hR.rpow_const (p := G.exponent) (Or.inl hr)).const_mul G.frequency).smul_const
    G.radialVector
  have hT := (htime.const_mul (G.velocityScale * G.radialScale * G.fastCoefficient)).smul_const
    G.temporalVector
  have hτ : HasFDerivAt (fun z : SpaceTime ↦
      (G.velocityScale * G.radialScale * G.epsilon) * (1 - z.1))
      ((G.velocityScale * G.radialScale * G.epsilon) •
        (0 - ContinuousLinearMap.fst ℝ ℝ ℝ^3)) p :=
    ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p).sub htime).const_mul _
  have hd := (hR.prodMk (((hP 2).const_mul (G.radialScale * G.epsilon)).prodMk hτ |>.prodMk
    (hY.add hT))).prodMk (hP 1)
  change HasFDerivAt G.map _ p at hd
  rw [hd.fderiv]
  ext <;> simp [ContinuousLinearMap.fst, GraphCalculus.radialSpeed,
    smul_eq_mul] <;> ring_nf <;> simp

/-- The graph map sends the physical radial direction to the scaled radial field. -/
theorem map_radial (G : ScaledGraph) {p : SpaceTime}
    (hr : G.radialScale * p.2 0 ≠ 0) :
    fderiv ℝ G.map p (LinearWaveResidual.spaceDirection 0 p) =
      G.radialScale • G.radial (G.map p) := by
  rw [G.fderiv_map_apply hr]
  ext <;> simp [radial, map, LinearWaveResidual.spaceDirection,
    coordinateVector, smul_eq_mul] <;> ring

/-- The graph map sends the physical angular direction to the angular field. -/
theorem map_angular (G : ScaledGraph) {p : SpaceTime}
    (hr : G.radialScale * p.2 0 ≠ 0) :
    fderiv ℝ G.map p (LinearWaveResidual.spaceDirection 1 p) = angular (G.map p) := by
  rw [G.fderiv_map_apply hr]
  ext <;> simp [angular, LinearWaveResidual.spaceDirection,
    coordinateVector]

/-- The graph map sends the physical axial direction to the scaled axial field. -/
theorem map_axial (G : ScaledGraph) {p : SpaceTime}
    (hr : G.radialScale * p.2 0 ≠ 0) :
    fderiv ℝ G.map p (LinearWaveResidual.spaceDirection 2 p) =
      G.radialScale • G.axial (G.map p) := by
  rw [G.fderiv_map_apply hr]
  ext <;> simp [axial, LinearWaveResidual.spaceDirection,
    coordinateVector, smul_eq_mul]

/-- Forward physical time produces minus the slow-time direction. -/
theorem map_temporal (G : ScaledGraph) {p : SpaceTime}
    (hr : G.radialScale * p.2 0 ≠ 0) :
    fderiv ℝ G.map p (LinearWaveResidual.physicalTimeDirection p) =
      (G.velocityScale * G.radialScale) • G.temporal (G.map p) := by
  rw [G.fderiv_map_apply hr]
  ext <;> simp [temporal, LinearWaveResidual.physicalTimeDirection, smul_eq_mul] <;> ring

/-- Away from zero radius the radial field is smooth. -/
theorem radial_smooth (G : ScaledGraph) {U : Set Cylinder}
    (hR : ∀ x ∈ U, x.1.1 ≠ 0) : ContDiffOn ℝ ∞ G.radial U := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  have hr : ContDiffAt ℝ ∞ (fun y : Cylinder ↦ y.1.1) x := contDiffAt_fst.fst
  have hc : ContDiffAt ℝ ∞ (fun y : Cylinder ↦
      (G.frequency * GraphCalculus.radialSpeed G.exponent y.1.1) • G.radialVector) x :=
    (contDiffAt_const.mul (contDiffAt_const.mul (hr.rpow_const_of_ne (hR x hx)))).smul
      contDiffAt_const
  exact (contDiffAt_const.prodMk (contDiffAt_const.prodMk hc)).prodMk contDiffAt_const

/-- The positive-radius space-time points whose graph image lies in `U`. -/
noncomputable def source (G : ScaledGraph) (U : Set Cylinder) : Set SpaceTime :=
  {p | 0 < p.2 0} ∩ G.map ⁻¹' U

/-- The source of an open set is open. -/
theorem source_open (G : ScaledGraph) (hl : 0 < G.radialScale)
    {U : Set Cylinder} (hU : IsOpen U) : IsOpen (G.source U) := by
  have hc : ContinuousOn G.map {p : SpaceTime | 0 < p.2 0} := by
    intro p hp
    exact (G.map_smoothAt (mul_pos hl hp).ne').continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage
    (isOpen_lt continuous_const (PhysicalGraphBounds.coordinateProjection 0).continuous) hU

/-- The graph map supplies pullback data for the graph vector fields. -/
private theorem pullbackData (G : ScaledGraph) (hl : 0 < G.radialScale)
    {U : Set Cylinder} (hU : IsOpen U) (hR : ∀ x ∈ U, x.1.1 ≠ 0) :
    PullbackData (G.source U) U G.map G.radialScale G.velocityScale radius
      G.radial angular G.axial G.temporal
      (LinearWaveResidual.spaceDirection 0) (LinearWaveResidual.spaceDirection 1)
      (LinearWaveResidual.spaceDirection 2) LinearWaveResidual.physicalTimeDirection
      LinearWaveResidual.coordinateRadius where
  source_open := G.source_open hl hU
  target_open := hU
  smooth := fun _ hp ↦ (G.map_smoothAt (mul_pos hl hp.1).ne').contDiffWithinAt
  mapsTo := fun _ hp ↦ hp.2
  radial_smooth := G.radial_smooth hR
  angular_smooth := contDiffOn_const
  axial_smooth := contDiffOn_const
  radial := fun _ hp ↦ G.map_radial (mul_pos hl hp.1).ne'
  angular := fun _ hp ↦ G.map_angular (mul_pos hl hp.1).ne'
  axial := fun _ hp ↦ G.map_axial (mul_pos hl hp.1).ne'
  temporal := fun _ hp ↦ G.map_temporal (mul_pos hl hp.1).ne'
  radius := fun _ _ ↦ rfl

/-- Physical cylindrical velocity obtained from the graph. -/
noncomputable def velocity (G : ScaledGraph) (a : Cylinder → Fin 3 → ℝ) : VelocityField :=
  fun p ↦ AxisymmetricResidual.pack (G.velocityScale * a (G.map p) 0)
    (G.velocityScale * a (G.map p) 1) (G.velocityScale * a (G.map p) 2)

/-- The graph velocity is the velocity scale times the field at the graph point. -/
@[simp] theorem velocity_apply (G : ScaledGraph) (a : Cylinder → Fin 3 → ℝ)
    (p : SpaceTime) (i : Fin 3) : G.velocity a p i = G.velocityScale * a (G.map p) i := by
  fin_cases i <;> simp [velocity]

/-- The physical pressure of a cylinder pressure: the squared velocity scale times its value
at the graph point. -/
noncomputable def pressure (G : ScaledGraph) (p : Cylinder → ℝ) : PressureField :=
  fun z ↦ G.velocityScale ^ 2 * p (G.map z)

/-- The graph velocity of a smooth field is smooth on the source. -/
theorem velocity_smooth (G : ScaledGraph) (hl : 0 < G.radialScale)
    {U : Set Cylinder} {a : Cylinder → Fin 3 → ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun z ↦ a z i) U) :
    ContDiffOn ℝ ∞ (G.velocity a) (G.source U) := by
  have hg : ContDiffOn ℝ ∞ G.map (G.source U) :=
    fun p hp ↦ (G.map_smoothAt (mul_pos hl hp.1).ne').contDiffWithinAt
  have hc (i : Fin 3) : ContDiffOn ℝ ∞
      (fun p ↦ G.velocityScale * a (G.map p) i) (G.source U) :=
    contDiffOn_const.mul ((ha i).comp hg (fun _ hp ↦ hp.2))
  exact (((hc 0).smul contDiffOn_const).add ((hc 1).smul contDiffOn_const)).add
    ((hc 2).smul contDiffOn_const)

/-- The graph pressure of a smooth pressure is smooth on the source. -/
theorem pressure_smooth (G : ScaledGraph) (hl : 0 < G.radialScale)
    {U : Set Cylinder} {p : Cylinder → ℝ} (hp : ContDiffOn ℝ ∞ p U) :
    ContDiffOn ℝ ∞ (G.pressure p) (G.source U) :=
  contDiffOn_const.mul (hp.comp
    (fun _ hz ↦ (G.map_smoothAt (mul_pos hl hz.1).ne').contDiffWithinAt)
    (fun _ hz ↦ hz.2))

/-- Identification with the viscosity-one Cartesian PDE: in the rotating frame, the
Navier–Stokes residual of fields represented near `(t, q)` by the graph fields is `v² l` times
the graph residual at the graph point. The representation premises concern only field values
on a neighborhood. -/
private theorem physical_residual (G : ScaledGraph) (hl : 0 < G.radialScale)
    (hε : G.radialScale = G.velocityScale * G.epsilon)
    {U : Set Cylinder} (hU : IsOpen U) (hR : ∀ x ∈ U, x.1.1 ≠ 0)
    {a : Cylinder → Fin 3 → ℝ} {p : Cylinder → ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ a y i) U)
    (hp : ContDiffOn ℝ ∞ p U) {t : ℝ} {q : ℝ^3} (hz : (t, q) ∈ G.source U)
    {u : VelocityField} {P : PressureField}
    (hu : ContDiffAt ℝ 2 u (t, CylindricalResidual.chart q))
    (hP : DifferentiableAt ℝ P (t, CylindricalResidual.chart q))
    (hrep : (fun z : SpaceTime ↦ u (z.1, CylindricalResidual.chart z.2)) =ᶠ[𝓝 (t, q)]
      (fun z ↦ CylindricalResidual.frame (z.2 1) (G.velocity a z)))
    (hpRep : CylindricalResidual.pressurePullback P =ᶠ[𝓝 (t, q)] G.pressure p)
    (i : Fin 3) :
    CylindricalResidual.frame (-(q 1))
      (navierStokesResidual u P t (CylindricalResidual.chart q)) i =
      G.velocityScale ^ 2 * G.radialScale *
        graphResidual G.epsilon radius G.radial angular G.axial G.temporal a
          p (G.map (t, q)) i := by
  rw [CylindricalResidual.navierStokesResidual_of_representation hu hP hz.1 hrep hpRep,
    CylindricalResidual.frame_inverse, ← congrFun (graphResidual_eq_cylindrical
      (G.source_open hl hU) (G.velocity_smooth hl ha) (G.pressure_smooth hl hp) hz) i]
  simp only [velocity_apply]
  exact graphResidual_scaled_pull (G.pullbackData hl hU hR) hl.ne'
    (by rw [← hε, div_self hl.ne']) ha hp hz hz.1.ne' i

end ScaledGraph

/-- One arbitrary integer-cover chart; the index is not constrained to the
native band index. -/
noncomputable def commonGraph (Q h : ℝ) (i : ℕ) : ScaledGraph where
  radialScale := Q ^ (-(1 / 2 : ℝ))
  velocityScale := Q ^ (-CoordinateAlgebra.A h)
  epsilon := Q ^ h
  exponent := ChartScales.radialExponent h
  frequency := ChartScales.Lambda ^ i * Q ^ (ChartScales.radialExponent h / 2)
  fastCoefficient := ChartScales.Tg ^ i * Q ^ (1 + h)
  radialVector := PhysicalGraphBounds.radialDirection
  temporalVector := PhysicalGraphBounds.timeDirection

/-- For the common graph the radial scale is the velocity scale times `ε`. -/
private theorem commonGraph_scale {Q : ℝ} (hQ : 0 < Q) (h : ℝ) (i : ℕ) :
    (commonGraph Q h i).radialScale =
      (commonGraph Q h i).velocityScale * (commonGraph Q h i).epsilon := by
  change Q ^ (-(1 / 2 : ℝ)) = Q ^ (-CoordinateAlgebra.A h) * Q ^ h
  rw [← Real.rpow_add hQ]
  congr 1
  unfold CoordinateAlgebra.A
  ring

/-- For the common graph the axial scale is `Q ^ (-D)`. -/
theorem commonGraph_axialScale {Q : ℝ} (hQ : 0 < Q) (h : ℝ) (i : ℕ) :
    (commonGraph Q h i).radialScale * (commonGraph Q h i).epsilon =
      Q ^ (-CoordinateAlgebra.D h) := by
  change Q ^ (-(1 / 2 : ℝ)) * Q ^ h = Q ^ (-CoordinateAlgebra.D h)
  rw [← Real.rpow_add hQ]
  congr 1
  unfold CoordinateAlgebra.D
  ring

/-- For the common graph `ε = Q ^ (-1)`. -/
theorem commonGraph_slowTimeScale {Q : ℝ} (hQ : 0 < Q) (h : ℝ) (i : ℕ) :
    (commonGraph Q h i).velocityScale * (commonGraph Q h i).radialScale *
      (commonGraph Q h i).epsilon = Q ^ (-1 : ℝ) := by
  change Q ^ (-CoordinateAlgebra.A h) * Q ^ (-(1 / 2 : ℝ)) * Q ^ h = Q ^ (-1 : ℝ)
  rw [← Real.rpow_add hQ, ← Real.rpow_add hQ]
  congr 1
  unfold CoordinateAlgebra.A
  ring

/-- The fast coefficient of the common graph is `Tg ^ i`. -/
private theorem commonGraph_fastTimeScale {Q : ℝ} (hQ : 0 < Q) (h : ℝ) (i : ℕ) :
    (commonGraph Q h i).velocityScale * (commonGraph Q h i).radialScale *
      (commonGraph Q h i).fastCoefficient = ChartScales.Tg ^ i := by
  change Q ^ (-CoordinateAlgebra.A h) * Q ^ (-(1 / 2 : ℝ)) *
    (ChartScales.Tg ^ i * Q ^ (1 + h)) = _
  rw [mul_left_comm, ← Real.rpow_add hQ, ← Real.rpow_add hQ,
    show -CoordinateAlgebra.A h + -(1 / 2 : ℝ) + (1 + h) = 0 by unfold CoordinateAlgebra.A; ring,
    Real.rpow_zero, mul_one]

/-- The radial phase of the common graph is `Λ ^ i r ^ radialExponent`. -/
private theorem commonGraph_radialScale {Q r : ℝ} (hQ : 0 < Q) (hr : 0 < r)
    (h : ℝ) (i : ℕ) :
    (commonGraph Q h i).frequency * ((commonGraph Q h i).radialScale * r) ^
      (commonGraph Q h i).exponent = ChartScales.Lambda ^ i * r ^ ChartScales.radialExponent h := by
  change (ChartScales.Lambda ^ i * Q ^ (ChartScales.radialExponent h / 2)) *
    (Q ^ (-(1 / 2 : ℝ)) * r) ^ ChartScales.radialExponent h = _
  cas

/-- The common graph map in explicit coordinates. -/
theorem commonGraph_map {Q : ℝ} (hQ : 0 < Q) (h : ℝ) (i : ℕ)
    {p : SpaceTime} (hr : 0 < p.2 0) :
    (commonGraph Q h i).map p =
      ((Q ^ (-(1 / 2 : ℝ)) * p.2 0,
        ((Q ^ (-CoordinateAlgebra.D h) * p.2 2, (1 - p.1) / Q),
          (SlotGeometry.cover ^ i)
            ((p.2 0) ^ ChartScales.radialExponent h • PhysicalGraphBounds.radialDirection +
              p.1 • PhysicalGraphBounds.timeDirection))), p.2 1) := by
  unfold ScaledGraph.map
  rw [commonGraph_axialScale hQ, commonGraph_slowTimeScale hQ,
    commonGraph_fastTimeScale hQ, commonGraph_radialScale hQ hr]
  simp only [map_add, map_smul, PhysicalGraphBounds.cover_pow_radialDirection,
    PhysicalGraphBounds.cover_pow_timeDirection, smul_smul, Real.rpow_neg_one]
  simp [commonGraph, div_eq_mul_inv, mul_comm]

/-- The residual scale of the common graph cancels against `Q ^ (2A + 1/2)`. -/
private theorem commonGraph_residualScale {Q : ℝ} (hQ : 0 < Q) (h : ℝ) (i : ℕ) :
    Q ^ (2 * CoordinateAlgebra.A h + 1 / 2) *
      ((commonGraph Q h i).velocityScale ^ 2 * (commonGraph Q h i).radialScale) = 1 := by
  change Q ^ (2 * CoordinateAlgebra.A h + 1 / 2) *
    ((Q ^ (-CoordinateAlgebra.A h)) ^ 2 * Q ^ (-(1 / 2 : ℝ))) = 1
  cas

/-- The exact power multiplying the physical viscosity-one residual. -/
private theorem commonGraph_physical_residual {Q : ℝ} (hQ : 0 < Q) (h : ℝ) (k : ℕ)
    {U : Set Cylinder} (hU : IsOpen U) (hR : ∀ x ∈ U, x.1.1 ≠ 0)
    {a : Cylinder → Fin 3 → ℝ} {p : Cylinder → ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ a y i) U)
    (hp : ContDiffOn ℝ ∞ p U) {t : ℝ} {q : ℝ^3}
    (hz : (t, q) ∈ (commonGraph Q h k).source U)
    {u : VelocityField} {P : PressureField}
    (hu : ContDiffAt ℝ 2 u (t, CylindricalResidual.chart q))
    (hP : DifferentiableAt ℝ P (t, CylindricalResidual.chart q))
    (hrep : (fun z : SpaceTime ↦ u (z.1, CylindricalResidual.chart z.2)) =ᶠ[𝓝 (t, q)]
      (fun z ↦ CylindricalResidual.frame (z.2 1) ((commonGraph Q h k).velocity a z)))
    (hpRep : CylindricalResidual.pressurePullback P =ᶠ[𝓝 (t, q)]
      (commonGraph Q h k).pressure p) (i : Fin 3) :
    graphResidual (Q ^ h) ScaledGraph.radius (commonGraph Q h k).radial
      ScaledGraph.angular (commonGraph Q h k).axial (commonGraph Q h k).temporal
      a p ((commonGraph Q h k).map (t, q)) i =
      Q ^ (2 * CoordinateAlgebra.A h + 1 / 2) *
        CylindricalResidual.frame (-(q 1))
          (navierStokesResidual u P t (CylindricalResidual.chart q)) i := by
  have he := (commonGraph Q h k).physical_residual (Real.rpow_pos_of_pos hQ _)
    (commonGraph_scale hQ h k) hU hR ha hp hz hu hP hrep hpRep i
  rw [he, ← mul_assoc, commonGraph_residualScale hQ, one_mul]
  rfl

/-! ## The linear-plus-quadratic correction expression -/

/-- The second derivative along a smooth field is additive. -/
private theorem twice_along_add {U : Set E} (hU : IsOpen U) {V : E → E}
    (hV : ContDiffOn ℝ ∞ V U) {f g : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {x : E} (hx : x ∈ U) :
    along V (along V (fun y ↦ f y + g y)) x =
      along V (along V f) x + along V (along V g) x := by
  have he : EqOn (along V (fun y ↦ f y + g y))
      (fun y ↦ along V f y + along V g y) U := by
    intro y hy
    exact along_add V ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
      ((hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
  rw [along_congr hU he hx]
  exact along_add V
    (((contDiffOn_along hU hV hf).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    (((contDiffOn_along hU hV hg).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))

/-- The cylindrical Laplacian is additive on smooth functions. -/
private theorem laplacian_add {U : Set E} (hU : IsOpen U) (R : E → ℝ) {Vr Vθ Vz : E → E}
    (hr : ContDiffOn ℝ ∞ Vr U) (hθ : ContDiffOn ℝ ∞ Vθ U) (hz : ContDiffOn ℝ ∞ Vz U)
    {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {x : E} (hx : x ∈ U) :
    cylindricalLaplacian R Vr Vθ Vz (fun y ↦ f y + g y) x =
      cylindricalLaplacian R Vr Vθ Vz f x + cylindricalLaplacian R Vr Vθ Vz g x := by
  simp only [cylindricalLaplacian, twice_along_add hU hr hf hg hx,
    twice_along_add hU hθ hf hg hx, twice_along_add hU hz hf hg hx,
    along_add Vr ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
      ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)), smul_eq_mul]
  ring

/-- The graph residual of a base plus an increment: the base residual, the linearized
increment residual and the quadratic transport term. -/
private theorem graphResidual_add {U : Set E} (hU : IsOpen U) (ε : ℝ) (R : E → ℝ)
    {Vr Vθ Vz : E → E} (Vt : E → E)
    (hr : ContDiffOn ℝ ∞ Vr U) (hθ : ContDiffOn ℝ ∞ Vθ U) (hz : ContDiffOn ℝ ∞ Vz U)
    {B a : E → Fin 3 → ℝ} {p₀ p : E → ℝ}
    (hB : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ B y i) U)
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ a y i) U)
    (hp₀ : ContDiffOn ℝ ∞ p₀ U) (hp : ContDiffOn ℝ ∞ p U) {x : E} (hx : x ∈ U)
    (i : Fin 3) :
    graphResidual ε R Vr Vθ Vz Vt (fun y j ↦ B y j + a y j) (fun y ↦ p₀ y + p y) x i =
      graphResidual ε R Vr Vθ Vz Vt B p₀ x i +
      LinearWaveResidual.realComponentLinearResidual ε R Vr Vθ Vz Vt B a p x i +
      LinearWaveResidual.realTransport R Vr Vθ Vz a a x i := by
  have hfirst (V : E → E) (j : Fin 3) := along_add V
    (((hB j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    (((ha j).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
  have hLap (j : Fin 3) := laplacian_add hU R hr hθ hz (hB j) (ha j) hx
  have hP (V : E → E) := along_add V
    ((hp₀.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    ((hp.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
  fin_cases i <;>
    simp [graphResidual, LinearWaveResidual.realComponentLinearResidual,
      LinearWaveResidual.realTransport, LinearWaveResidual.realFrameLaplacian,
      LinearWaveResidual.realAngularGenerator, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, hfirst, hLap, hP] <;> ring

/-- The increment residual computed through complex lifts: the real part of the linear
residual plus the transport term. -/
noncomputable def complexIncrement (ε : ℝ) (R : E → ℝ) (Vr Vθ Vz Vt : E → E)
    (B a : E → Fin 3 → ℝ) (p : E → ℝ) (x : E) (i : Fin 3) : ℝ :=
  (LinearWaveResidual.linearResidual ε R Vr Vθ Vz Vt (LinearWaveResidual.realLift B)
    (LinearWaveResidual.realLift a) (fun y ↦ (p y : ℂ)) x i +
    LinearWaveResidual.transport R Vr Vθ Vz (LinearWaveResidual.realLift a)
      (LinearWaveResidual.realLift a) x i).re

/-- The complex increment residual is the real linearized residual plus the real transport. -/
private theorem complexIncrement_eq {U : Set E} (hU : IsOpen U) (ε : ℝ) (R : E → ℝ)
    {Vr Vθ Vz : E → E} (Vt : E → E)
    (hr : ContDiffOn ℝ ∞ Vr U) (hθ : ContDiffOn ℝ ∞ Vθ U) (hz : ContDiffOn ℝ ∞ Vz U)
    {B a : E → Fin 3 → ℝ} {p : E → ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ a y i) U)
    (hp : ContDiffOn ℝ ∞ p U) {x : E} (hx : x ∈ U) (i : Fin 3) :
    complexIncrement ε R Vr Vθ Vz Vt B a p x i =
      LinearWaveResidual.realComponentLinearResidual ε R Vr Vθ Vz Vt B a p x i +
        LinearWaveResidual.realTransport R Vr Vθ Vz a a x i := by
  have haC j : ContDiffOn ℝ ∞ (fun y ↦ (a y j : ℂ)) U :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (ha j)
  have hpC : DifferentiableAt ℝ (fun y ↦ (p y : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x
      ((hp.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
  have hl := congrFun (LinearWaveResidual.realMap_linearResidual Complex.reCLM ε R Vt (B := B)
    hU hr hθ hz haC hpC hx) i
  have ht := WaveInteractionBounds.transport_realLift R Vr Vθ Vz a a x i
  simp only [complexIncrement, Complex.add_re, ht, Complex.ofReal_re, add_left_inj]
  exact hl

/-- The absolute graph before choosing a band or an integer covering. -/
noncomputable def absoluteLift (h : ℝ) (p : SpaceTime) : Lift :=
  (p.2 0, ((p.2 2, 1 - p.1),
    (p.2 0) ^ ChartScales.radialExponent h • PhysicalGraphBounds.radialDirection +
      p.1 • PhysicalGraphBounds.timeDirection))

/-- At positive radius, the common graph is the chart map of the absolute lift, with the
angle. -/
theorem commonGraph_eq_physicalToChart (h : ℝ) (n k : ℕ) {p : SpaceTime}
    (hr : 0 < p.2 0) :
    (commonGraph (ChartScales.Q n) h k).map p =
      (MeanChartCompatibility.physicalToChart h n k (absoluteLift h p), p.2 1) := by
  rw [commonGraph_map (ChartScales.Q_pos n) h k hr,
    MeanChartCompatibility.physicalToChart_apply,
    MeanChartCompatibility.coverMap_eq_coverPower, CommonCoverSolve.coverPower_apply]
  simp [absoluteLift, MeanChartCompatibility.chartScale, Real.rpow_neg_one,
    div_eq_mul_inv, mul_comm]

/-- Matching consists of the coefficient and direction data at one
band, with no assumption about a residual or a differential operator. -/
structure MatchesAt (o : MeanIncrementBounds.Operators Lift) (G : ScaledGraph) (n : ℕ) : Prop where
  /-- The mean and physical graph use the same band parameter. -/
  epsilon : o.epsilon n = G.epsilon
  /-- The mean and physical graph use the same radial frequency. -/
  frequency : o.radialFrequency n = G.frequency
  /-- The mean and physical graph use the same fast-time coefficient. -/
  fast : o.fastCoefficient n = G.fastCoefficient
  /-- The mean radius is the radial product coordinate. -/
  radius : o.radius = Prod.fst
  /-- The mean radial profile is the physical graph radial speed. -/
  profile : o.radialProfile = fun x ↦ GraphCalculus.radialSpeed G.exponent x.1
  /-- The slow radial direction is the unit radial coordinate vector. -/
  eR : o.eR = (1, (0, 0))
  /-- The slow axial direction is the unit first slow-coordinate vector. -/
  eZ : o.eZ = (0, ((1, 0), 0))
  /-- The slow time direction is the unit second slow-coordinate vector. -/
  eT : o.eT = (0, ((0, 1), 0))
  /-- The fast radial direction is the graph radial vector in the torus coordinates. -/
  vR : o.vR = (0, (0, G.radialVector))
  /-- The fast time direction is the graph temporal vector in the torus coordinates. -/
  vT : o.vT = (0, (0, G.temporalVector))

/-- Matched operators have the radial direction of the graph. -/
theorem MatchesAt.radialDirection {c : CorrectionState.Context Lift} {G : ScaledGraph} {n : ℕ}
    (H : MatchesAt c.operators G n) : LiftedMeanResidual.radialDirection c n = G.radial := by
  funext x
  simp [LiftedMeanResidual.radialDirection, HarmonicResidual.liftDirection,
    LiftedMeanResidual.radialVector, H.eR, H.frequency, H.profile, H.vR,
    ScaledGraph.radial]
  rfl

/-- Matched operators have the axial direction of the graph. -/
theorem MatchesAt.axialDirection {c : CorrectionState.Context Lift} {G : ScaledGraph} {n : ℕ}
    (H : MatchesAt c.operators G n) : LiftedMeanResidual.axialDirection c n = G.axial := by
  funext x
  simp [LiftedMeanResidual.axialDirection, HarmonicResidual.liftDirection,
    LiftedMeanResidual.axialVector, H.epsilon, H.eZ, ScaledGraph.axial]

/-- Matched operators have the time direction of the graph. -/
theorem MatchesAt.timeDirection {c : CorrectionState.Context Lift} {G : ScaledGraph} {n : ℕ}
    (H : MatchesAt c.operators G n) : LiftedMeanResidual.timeDirection c n = G.temporal := by
  funext x
  simp [LiftedMeanResidual.timeDirection, HarmonicResidual.liftDirection,
    LiftedMeanResidual.temporalVector, H.epsilon, H.fast, H.vT, H.eT, ScaledGraph.temporal]

/-- The base field of a correction context as three components. -/
noncomputable def baseComponents (c : CorrectionState.Context Lift) (n : ℕ)
    (x : Cylinder) : Fin 3 → ℝ :=
  ![c.base.radial n x.1, c.base.angular n x.1, c.base.axial n x.1]

/-- The mean and oscillating increment of a correction state as three components. -/
noncomputable def incrementComponents (s : CorrectionState.State Lift) (n : ℕ)
    (x : Cylinder) : Fin 3 → ℝ :=
  ![s.mean.radial n x.1 + s.oscillation n x 0,
    s.mean.angular n x.1 + s.oscillation n x 1,
    s.mean.axial n x.1 + s.oscillation n x 2]

/-- For matched operators, the full correction residual is the complex increment residual
plus the virtual divergence and the base error. -/
private theorem context_fullResidual_formula {c : CorrectionState.Context Lift}
    {G : ScaledGraph} {n : ℕ} (H : MatchesAt c.operators G n)
    (s : CorrectionState.State Lift) (x : Cylinder) (i : Fin 3) :
    LiftedMeanResidual.fullResidual c s n x i =
      complexIncrement G.epsilon ScaledGraph.radius G.radial ScaledGraph.angular G.axial G.temporal
        (baseComponents c n) (incrementComponents s n) (s.totalPressureIncrement n) x i +
        LiftedMeanResidual.virtualDivergence c n x i + s.errors.base n x i := by
  have hB : LiftedMeanResidual.complexBase c n =
      LinearWaveResidual.realLift (baseComponents c n) := by
    funext y j
    fin_cases j <;> rfl
  have ha : LiftedMeanResidual.complexPerturbation s n =
      LinearWaveResidual.realLift (incrementComponents s n) := by
    funext y j
    fin_cases j <;> rfl
  unfold LiftedMeanResidual.fullResidual HarmonicResidual.Pointwise.nonlinearResidual
  rw [H.epsilon, H.radialDirection, H.axialDirection, H.timeDirection, H.radius, hB, ha]
  rfl

/-- Exact total-field residual for the correction state. The only base premise is its fixed
pressure/virtual-stress equation, and the base error is included once. -/
theorem context_fullResidual_eq_graph {c : CorrectionState.Context Lift}
    {G : ScaledGraph} {n : ℕ} (H : MatchesAt c.operators G n)
    (s : CorrectionState.State Lift) {U : Set Cylinder}
    (hU : IsOpen U) (hR : ∀ x ∈ U, x.1.1 ≠ 0) {p₀ : Cylinder → ℝ}
    (hB : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ baseComponents c n x i) U)
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ incrementComponents s n x i) U)
    (hp₀ : ContDiffOn ℝ ∞ p₀ U) (hp : ContDiffOn ℝ ∞ (s.totalPressureIncrement n) U)
    {x : Cylinder} (hx : x ∈ U)
    (hbase : ∀ i, graphResidual G.epsilon ScaledGraph.radius G.radial ScaledGraph.angular
      G.axial G.temporal (baseComponents c n) p₀ x i =
        LiftedMeanResidual.virtualDivergence c n x i + s.errors.base n x i) (i : Fin 3) :
    LiftedMeanResidual.fullResidual c s n x i =
      graphResidual G.epsilon ScaledGraph.radius G.radial ScaledGraph.angular G.axial G.temporal
        (fun y j ↦ baseComponents c n y j + incrementComponents s n y j)
        (fun y ↦ p₀ y + s.totalPressureIncrement n y) x i := by
  rw [context_fullResidual_formula H, complexIncrement_eq (Vθ := ScaledGraph.angular)
    (Vz := G.axial) hU _ _ _ (G.radial_smooth hR) contDiffOn_const contDiffOn_const ha hp hx,
    graphResidual_add (Vθ := ScaledGraph.angular) (Vz := G.axial) hU _ _ _ (G.radial_smooth hR)
      contDiffOn_const contDiffOn_const hB ha hp₀ hp hx, hbase]
  ring

/-- The correction-state residual is the scaled Cartesian
Navier–Stokes residual on the physical graph.  The cover index `k` is free.
The base pressure is fixed separately because a correction state stores only
pressure increments. -/
theorem context_fullResidual_physical {Q : ℝ} (hQ : 0 < Q) (h : ℝ) (k n : ℕ)
    (c : CorrectionState.Context Lift) (s : CorrectionState.State Lift)
    (H : MatchesAt c.operators (commonGraph Q h k) n)
    {U : Set Cylinder} (hU : IsOpen U) (hR : ∀ x ∈ U, x.1.1 ≠ 0)
    {p₀ : Cylinder → ℝ}
    (hB : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ baseComponents c n x i) U)
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun x ↦ incrementComponents s n x i) U)
    (hp₀ : ContDiffOn ℝ ∞ p₀ U) (hp : ContDiffOn ℝ ∞ (s.totalPressureIncrement n) U)
    {t : ℝ} {q : ℝ^3} (hz : (t, q) ∈ (commonGraph Q h k).source U)
    (hbase : ∀ i, graphResidual (Q ^ h) ScaledGraph.radius (commonGraph Q h k).radial
      ScaledGraph.angular (commonGraph Q h k).axial (commonGraph Q h k).temporal
      (baseComponents c n) p₀ ((commonGraph Q h k).map (t, q)) i =
        LiftedMeanResidual.virtualDivergence c n ((commonGraph Q h k).map (t, q)) i +
          s.errors.base n ((commonGraph Q h k).map (t, q)) i)
    {u : VelocityField} {P : PressureField}
    (hu : ContDiffAt ℝ 2 u (t, CylindricalResidual.chart q))
    (hP : DifferentiableAt ℝ P (t, CylindricalResidual.chart q))
    (hrep : (fun z : SpaceTime ↦ u (z.1, CylindricalResidual.chart z.2)) =ᶠ[𝓝 (t, q)]
      (fun z ↦ CylindricalResidual.frame (z.2 1) ((commonGraph Q h k).velocity
        (fun y j ↦ baseComponents c n y j + incrementComponents s n y j) z)))
    (hpRep : CylindricalResidual.pressurePullback P =ᶠ[𝓝 (t, q)] (commonGraph Q h k).pressure
      (fun y ↦ p₀ y + s.totalPressureIncrement n y)) (i : Fin 3) :
    LiftedMeanResidual.fullResidual c s n ((commonGraph Q h k).map (t, q)) i =
      Q ^ (2 * CoordinateAlgebra.A h + 1 / 2) *
        CylindricalResidual.frame (-(q 1))
          (navierStokesResidual u P t (CylindricalResidual.chart q)) i := by
  rw [context_fullResidual_eq_graph H s hU hR hB ha hp₀ hp hz.2 hbase]
  exact commonGraph_physical_residual hQ h k hU hR (fun j ↦ (hB j).add (ha j))
    (hp₀.add hp) hz hu hP hrep hpRep i

end

end NavierStokes.PhysicalResidualBridge
