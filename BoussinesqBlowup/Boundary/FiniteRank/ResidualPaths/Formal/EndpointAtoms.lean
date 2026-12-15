module

public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.RawStrain
public import BoussinesqBlowup.Boundary.FiniteRank.OrderZero.Formal.Corrections
public import BoussinesqBlowup.Boundary.FiniteRank.Amplitudes
public import BoussinesqBlowup.Boundary.FiniteRank.Corrections
import PDE.FDeriv.Reflection.Coordinate
import PDE.FDeriv.Laplacian.Regularity

/-!
# Signs of the two residual endpoint samples

## Motivation
Which signed corrected spline accounts for each endpoint in the stopped residual?

## The idea
At zero insert the initial amplitude. At the stop take the left limit before subtracting
it from the surviving tail. The stored stopping sample has the opposite sign to the jump.

## Main results
* `SpaceTimeCertificates.endpointAtom_components` (all): the two signed sample identities.
* `PerturbationState.originJet_firstCorrection` (all): both samples use the raw spline jet.

## Relations
Uses `FiniteRankData.tail_component_eq` and `SpaceTimeSpec.tendsto_amplitude_stoppingTime`.
The two fields enter `FiniteRankData.prefixEdgePrice`.

## What stays open
The stopping spline must tend to the value used by its endpoint reader.
-/

public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Filter Set Topology PDE PDE.Common
open scoped ContDiff

/-- The first correction preserves all three origin jets read by the endpoint sampler.
The first two subtract vertically even fields, whose normal derivatives vanish on the wall;
the third component is not corrected. -/
theorem PerturbationState.originJet_firstCorrection (state : PerturbationState)
    (hω : ContDiff ℝ 2 state.omega) (hη : ContDiff ℝ 2 state.eta) :
    state.firstCorrection.originJet = state.originJet := by
  have cut (x : ℝ^2) : modeErrorCutoff (coordinateReflection 1 x) = modeErrorCutoff x := by
    simp [modeErrorCutoff, coordinateReflection_apply_same, nearCutoff]
  have stream : (fun x ↦ streamCorrector (coordinateReflection 1 x)) = streamCorrector := by
    funext x
    simp [streamCorrector, cut, coordinateReflection_apply_same]
  have evenω : IsEvenUnderCoordinateReflection 1 (laplacian streamCorrector) := fun x ↦ by
    rw [← laplacian_comp_coordinateReflection 1 streamCorrector x
      (contDiff_streamCorrector.of_le (by simp)), stream]
  have evenη : IsEvenUnderCoordinateReflection 1 etaCorrector := fun x ↦ by
    simp [etaCorrector, cut]
  have same (f g : ℝ^2 → ℝ) (c : ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
      (he : IsEvenUnderCoordinateReflection 1 g) :
      mixedDerivAtOrigin (f - c • g) = mixedDerivAtOrigin f := by
    have z : iteratedPartialDeriv [0, 1] g 0 = 0 := by
      rw [← originLimit_partialDeriv_partialDeriv hg 0 1]
      exact mixedDerivAtOrigin_eq_zero_of_even hg he
    have hc : ContDiff ℝ 2 (c • g) := contDiff_const.smul hg
    have hd : ContDiff ℝ 2 (f - c • g) := hf.sub hc
    rw [mixedDerivAtOrigin, mixedDerivAtOrigin, originLimit_partialDeriv_partialDeriv hd 0 1,
      originLimit_partialDeriv_partialDeriv hf 0 1,
      congrFun (iteratedPartialDeriv_sub_of_contDiff [0, 1] hf hc) 0,
      congrFun (iteratedPartialDeriv_const_smul c [0, 1] g) 0]
    simp [z]
  funext j
  fin_cases j
  · exact same _ _ _ hω (contDiff_streamCorrector.coordinate_laplacian (by simp)) evenω
  · apply same _ _ _ hη _ evenη
    exact (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.mul
      (contDiff_modeErrorCutoff.of_le (by simp))
  · rfl

/-- At zero the corrected mismatch is the stored difference minus its jet correction.
At the stop the jump is the negative of the stored corrected sample, provided the raw
interpolant takes its left limit there. Neither identity requires a bound on an interval. -/
theorem SpaceTimeCertificates.endpointAtom_components {P : FrozenProfile} {D : FiniteRankData}
    {sd : ℝ} {b : SpaceTimeBudget D} (hs : SpaceTimeCertificates P D sd b)
    (m : D.Mode) (j : Fin 3) (x : ℝ^2) :
    let T := D.stoppingTime m
    let χ := (secondCorrection (fun _ ↦ 1)).component j x
    let field := fun t ↦ (D.raw m t).component j x
    let jet := fun t ↦ (D.raw m t).originJet j
    ((D.solution m 0 - D.range P m).component j x = field 0 - (D.range P m).component j x -
      (jet 0 - (D.range P m).originJet j) * χ) ∧
    (Tendsto field (𝓝[<] T) (𝓝 (field T)) → (D.jump m).component j x = -(field T - jet T * χ)) := by
  intro T χ field jet
  have before (t : ℝ) (ht : t < T) : (D.solution m t).component j x =
      field t + D.amplitude m t j * χ := by
    change t < D.stoppingTime m at ht
    simp only [FiniteRankData.solution, ite_eq_left ht, PerturbationState.add_component,
      Pi.add_apply, D.tail_component_eq, field, χ]
  constructor
  · rw [PerturbationState.sub_component, Pi.sub_apply, before 0 (hs.stoppingTime_pos m),
      hs.amplitude_zero m, Pi.sub_apply]
    dsimp only [jet]
    rw [FiniteRankData.raw]
    ring
  · intro hraw
    have ha := ((continuous_apply j).tendsto _).comp
      (hs.tendsto_amplitude_stoppingTime m (hs.stoppingTime_pos m))
    have hl : Tendsto (fun t ↦ (D.solution m t).component j x) (𝓝[<] T)
        (𝓝 (field T + (D.amplitude m T j - jet T) * χ)) := by
      apply (hraw.add (ha.mul_const χ)).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht using (before t ht).symm
    have he : (D.leftLimit m).component j x = field T + (D.amplitude m T j - jet T) * χ := by
      convert hl.limUnder_eq using 1
      fin_cases j <;> rfl
    rw [FiniteRankData.jump, PerturbationState.sub_component, Pi.sub_apply, he]
    have hsT : (D.solution m T).component j x = D.amplitude m T j * χ := by
      rw [FiniteRankData.solution, ite_eq_right (lt_irrefl T), zero_add, D.tail_component_eq]
    rw [hsT]
    ring

end Boussinesq.BoundaryBlowup
