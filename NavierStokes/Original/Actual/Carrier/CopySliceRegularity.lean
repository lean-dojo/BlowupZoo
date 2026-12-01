/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Particular.Coherence.StageControls
import NavierStokes.Original.Actual.Initial.CoreSupport
import NavierStokes.Original.Actual.Carrier.Geometry

/-!
# Continuity of the tangent-copy slices

The tangent solver for a particular copy needs its projected operator and forcing
projection to be continuous along each finite clock interval. The projected operator is
built from the normal, normal motion, base action and damping of the selected frame, so
its continuity along a slice needs only that the slow point lies in the phase cell
(`frame_slices`). Rescaling time and the normal carries this to the transported copies
(`transported_slices`), hence to the canonical band parameters (`canonical_slices`). The
transverse coordinate plays no role. A nonempty refined source fiber supplies the phase cell
hypothesis (`copy_slices_of_refinedFiber`).
-/

open NavierStokes.PhysicalParticularWave (Parameter)

noncomputable section

namespace NavierStokes.SelectedCopySliceRegularity

open Set Function Filter
open CommonCoverSolve PhaseJetBounds PrimaryPulseBounds
open CorrectionInitialization
open scoped ContDiff Topology InnerProductSpace

/-- The negative tangent projection of a continuous nonvanishing normal is continuous. -/
private theorem negativeProjection_continuousOn {X : Type*} [TopologicalSpace X]
    {U : Set X} {N : X → ℝ^3} (hN : ContinuousOn N U)
    (hne : ∀ x ∈ U, N x ≠ 0) :
    ContinuousOn (fun x ↦ negativeTangentProjection (N x)) U := by
  have hv : ContinuousOn (fun x ↦ (⟪N x, N x⟫_ℝ)⁻¹ • N x) U :=
    ((hN.inner hN).inv₀ (fun x hx ↦ inner_self_ne_zero.mpr (hne x hx))).fun_smul hN
  have hi := (innerSL ℝ).continuous.comp_continuousOn hN
  exact (continuousOn_const.sub
    (isBoundedBilinearMap_smulRight.continuous.comp_continuousOn (hi.prodMk hv))).neg

section Frame

variable {ι : Type} {D : Domain ι PhaseCalculus.Slow}

/-- The projected operator and forcing projection of the selected frame are continuous on
the closed clock interval over a point of the phase cell. -/
private theorem frame_slices (F : PhaseConstruction D) (i : ι) (j : ℤ)
    (p : PhaseCalculus.Slow) (hp : p ∈ D.carrier i) :
    Continuous (fun s : Icc (0 : ℝ) (F.L i) ↦
      TangentODE.projectedOperator ((F.frame i).normal (p, s))
        ((F.frame i).normalMotion (p, s))
        (PrimaryCopyBridge.baseOperator ((F.frame i).F (p, s)) ((F.frame i).shear (p, s)))
        ((F.frame i).damping j (p, s))) ∧
    Continuous (fun s : Icc (0 : ℝ) (F.L i) ↦
      negativeTangentProjection ((F.frame i).normal (p, s))) := by
  have hd := (SelectedParticularControl.selected_frame_jets F).smoothOn i
  have hmap : MapsTo (fun s : ℝ ↦ (p, s)) (Icc 0 (F.L i)) ((D.slot F.V F.openV).carrier i) :=
    fun s hs ↦ ⟨hp, F.interval i hs⟩
  have hn := (PrimaryCopyBridge.frame_normal_continuousOn hd).comp
    (continuous_const.prodMk continuous_id).continuousOn hmap
  have hnd := (PrimaryCopyBridge.frame_normalMotion_continuousOn hd).comp
    (continuous_const.prodMk continuous_id).continuousOn hmap
  have hA := (PrimaryCopyBridge.frame_baseOperator_continuousOn hd).comp
    (continuous_const.prodMk continuous_id).continuousOn hmap
  have hδ : ContinuousOn (fun s : ℝ ↦ (F.frame i).damping j (p, s)) (Icc 0 (F.L i)) :=
    (continuousOn_const.mul hd.viscosity.continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn hmap
  have hne : ∀ s ∈ Icc 0 (F.L i), (F.frame i).normal (p, s) ≠ 0 := by
    intro s hs
    exact MovingFrameODE.normal_ne_zero _
      ((SelectedParticularControl.selected_kinematics F i hp).beta_ne_zero s hs)
  exact ⟨(PrimaryCopyBridge.projectedOperator_continuousOn hn hnd hA hδ hne).domRestrict,
    (negativeProjection_continuousOn hn hne).domRestrict⟩

end Frame

section Transport

variable {P Q : Type}

/-- Continuous slices on `[0, L]` give continuous transported slices on `[0, L / rate]`. -/
private theorem transported_slices (t : TangentData P ℝ^3) (φ : Q → P)
    (gap : ℕ) (rate amplitude normal L : ℝ) (hrate : 0 < rate) (hn : normal ≠ 0)
    (q : Q) (xi : ℝ)
    (hA : Continuous (fun s : Icc (0 : ℝ) L ↦ t.linearData.coefficient (φ q, (xi, s))))
    (hB : Continuous (fun s : Icc (0 : ℝ) L ↦ t.linearData.forcingMap (φ q, (xi, s)))) :
    Continuous (fun s : Icc (0 : ℝ) (L / rate) ↦
      (ScaledTangentTransport.transportTangent t φ gap 0 rate amplitude
        normal).linearData.coefficient (q, (xi, s))) ∧
    Continuous (fun s : Icc (0 : ℝ) (L / rate) ↦
      (ScaledTangentTransport.transportTangent t φ gap 0 rate amplitude
        normal).linearData.forcingMap (q, (xi, s))) := by
  let clock : Icc (0 : ℝ) (L / rate) → Icc (0 : ℝ) L := fun s ↦
    ⟨rate * s, mul_nonneg hrate.le s.property.1,
      by simpa only [mul_comm] using (le_div_iff₀ hrate).mp s.property.2⟩
  have hc : Continuous clock :=
    Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
  constructor
  · apply ((hA.comp hc).fun_const_smul rate).congr
    intro s
    have he : (ScaledTangentTransport.transportTangent t φ gap 0 rate amplitude
        normal).linearData.coefficient (q, (xi, s)) =
        rate • t.linearData.coefficient
          (φ q, CopySolveCompatibility.nativeTimeMap 0 rate (xi, s)) :=
      NormalScaling.projectedOperator_rescale _ _ _ rate _ hn
    simpa only [Function.comp_apply, clock, CopySolveCompatibility.nativeTimeMap, zero_add] using
      he.symm
  · apply (hB.comp hc).congr
    intro s
    have he : (ScaledTangentTransport.transportTangent t φ gap 0 rate amplitude
        normal).linearData.forcingMap (q, (xi, s)) =
        t.linearData.forcingMap
          (φ q, CopySolveCompatibility.nativeTimeMap 0 rate (xi, s)) :=
      NormalScaling.negativeTangentProjection_smul _ hn
    simpa only [Function.comp_apply, clock, CopySolveCompatibility.nativeTimeMap, zero_add] using
      he.symm

end Transport

section SourceFiber

open SelectedParticularStageControls

variable {B N0 : ℕ}

/-- The rescaled, swapped parameter is the native point of the band. -/
private theorem native_parameter_eq (l : Label B N0) (n : ℕ) (p : Parameter) (Y : Plane) :
    SelectedSignedGeometry.swapParameter
      (PhysicalParticularWave.parameterChange SelectedPrimary.h (ChartScales.Q n)
        (ChartScales.Q (reference l).band) p) =
      SelectedPrimaryCovariance.nativePoint n (p.1, (p.2, Y)) l.2 := by
  ext <;> simp [SelectedSignedGeometry.swapParameter, PhysicalParticularWave.parameterChange,
    PhysicalParticularWave.ratioPower, SelectedPrimaryCovariance.nativePoint,
    SelectedPrimary.nativeSlow, SelectedPrimary.toAbsolute, reference, Real.sqrt_eq_rpow,
    div_eq_mul_inv, mul_assoc, mul_comm]

/-- A point of the refined carrier gives a rescaled parameter in the phase cell. -/
private theorem native_cell_of_refinedCarrier (l : Label B N0) (n : ℕ) (p : Parameter)
    (hT : 0 < p.2.1) {Y : Plane}
    (hY : (p.1, (p.2, Y)) ∈ SelectedCoreSupport.refinedCarrier (l.2, l.1) n) :
    SelectedSignedGeometry.swapParameter
      (PhysicalParticularWave.parameterChange SelectedPrimary.h (ChartScales.Q n)
        (ChartScales.Q (reference l).band) p) ∈
      (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
          (SelectedPrimary.choice B N0).prepared.N).carrier l.2 := by
  rw [native_parameter_eq l n p Y]
  exact SelectedCarrierGeometry.labelCarrier_in_cell l n hT
    (SelectedCoreSupport.refinedCarrier_subset_broad (l.2, l.1) n hY)

/-- The slices of the reference tangent data are continuous over a point of the phase cell. -/
private theorem reference_slices (l : Label B N0) (j : ℤ) (p : Parameter)
    (hp : SelectedSignedGeometry.swapParameter p ∈
      (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
        (SelectedPrimary.choice B N0).prepared.N).carrier l.2)
    (xi : ℝ) :
    Continuous (fun s : Icc (0 : ℝ) (reference l).length ↦
      ((reference l).tangent j).linearData.coefficient (p, (xi, s))) ∧
    Continuous (fun s : Icc (0 : ℝ) (reference l).length ↦
      ((reference l).tangent j).linearData.forcingMap (p, (xi, s))) :=
  frame_slices (SelectedPrimary.phases B N0 l.1) l.2 j (SelectedSignedGeometry.swapParameter p) hp

/-- The slices of the canonical band parameters are continuous over every transverse
coordinate, given that the rescaled parameter lies in the phase cell. -/
private theorem canonical_slices (l : Label B N0) (j : ℤ) (hj : j ≠ 0) (n : ℕ) (p : Parameter)
    (hp : SelectedSignedGeometry.swapParameter
      (PhysicalParticularWave.parameterChange SelectedPrimary.h (ChartScales.Q n)
        (ChartScales.Q (reference l).band) p) ∈
      (PrimaryGeometryAssembly.domain SelectedPrimary.nominal
        (SelectedPrimary.choice B N0).prepared.N).carrier l.2)
    (xi : ℝ) :
    Continuous (fun s : Icc (0 : ℝ) ((canonicalParameters l).length n) ↦
      ((canonicalParameters l).tangent j n).linearData.coefficient (p, (xi, s))) ∧
    Continuous (fun s : Icc (0 : ℝ) ((canonicalParameters l).length n) ↦
      ((canonicalParameters l).tangent j n).linearData.forcingMap (p, (xi, s))) := by
  obtain ⟨hA, hB⟩ := reference_slices l j _ hp xi
  -- The normal weight of a nonzero harmonic is nonzero.
  have hw : PhysicalParticularWave.normalWeight (ChartScales.Q n) (ChartScales.Q (reference l).band)
      ((j : ℝ) * ChartScales.carrier SelectedPrimary.h n)
      ((j : ℝ) * ChartScales.carrier SelectedPrimary.h (reference l).band) ≠ 0 := by
    rw [ScaledParticularControl.normalWeight_harmonic _ _ _ _ j hj]
    apply mul_ne_zero
    · exact div_ne_zero (SelectedPrimary.chartCoefficients_frequency_pos l.1 l.2 _).ne'
        (SelectedPrimary.chartCoefficients_frequency_pos l.1 l.2 _).ne'
    · exact (PhysicalParticularWave.ratioPower_pos (ChartScales.Q_pos n)
        (ChartScales.Q_pos _) _).ne'
  exact transported_slices ((reference l).tangent j) _ _ _ _ _ _
    (PhysicalParticularWave.ratioPower_pos (ChartScales.Q_pos n) (ChartScales.Q_pos _) _)
    hw p xi hA hB

/-- If the refined source fiber over `p` is nonempty, then the slices of every copy and
every transverse coordinate are continuous, for a state whose frequencies are the
carrier frequencies. -/
theorem copy_slices_of_refinedFiber (x : CorrectionStep.CycleState (Label B N0)) (l : Label B N0)
    (hfrequency : ∀ n, (x.coefficients.blocks l).frequency n =
      ChartScales.carrier SelectedPrimary.h n)
    (j : ℤ) (hj : j ≠ 0) (n : ℕ) (p : Parameter) (hT : 0 < p.2.1)
    (hs : ∃ Z : Plane, (p.1, (p.2, Z)) ∈ SelectedCoreSupport.refinedCarrier (l.2, l.1) n)
    (Y : Plane) (k : TorusInverse.Frequency) :
    Continuous (fun s : Icc (0 : ℝ) ((parameters x l).length n) ↦
      ((parameters x l).tangent j n).linearData.coefficientAlong ((parameters x l).geometry n) k
        ((p, Y), s)) ∧
    Continuous (fun s : Icc (0 : ℝ) ((parameters x l).length n) ↦
      ((parameters x l).tangent j n).linearData.forcingMap
        (p, ((((parameters x l).geometry n).coordinates k Y).1, s))) := by
  obtain ⟨Z, hZ⟩ := hs
  rw [parameters_eq_canonical x l hfrequency]
  have hp := native_cell_of_refinedCarrier l n p hT hZ
  exact canonical_slices l j hj n p hp _

end SourceFiber

end NavierStokes.SelectedCopySliceRegularity
