/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Volterra.Regularity
public import NavierStokes.Analysis.Parametric.Extension.EvenDescent
public import NavierStokes.Base.Axis.System
public import NavierStokes.Analysis.Calculus.Holomorphic.Family

/-!
# Positive-order axis solutions

The existence part of Lemma 5.1 connects the sparse six-component Volterra construction to the
explicit system (5.7) of `PositiveAxisSystem`, and then to smooth profiles in the squared radius
`X = ξ²`. The coefficients and sources are built from eleven lower-order input jets, and all
existence assertions come from the convergent Picard series.

Real parts of the complex solution give real profiles `φₙ`, `Uₙ`, `Kₙ`, `Πₙ` that are even in
`ξ`, smooth in `X`, and solve the positive-order equations (5.3) to (5.5).

## Main definitions

* `LowerInputRegularity`: regularity of the eleven lower-order input jets.
* `positiveSolution`: the series solution for the positive-order matrices.
* `lowerHistoryData`: the eleven real inputs computed from a lower-order history.
* `newBeta`: the quotient `βₙ = Vₙ/X` of (5.2).

## Main results

* `positiveSolution_spec`, `positiveSolution_parity`, `positiveSolution_jointly_smooth`: the
  solution solves the integral equation, has the parity of (5.7), and is smooth.
* `positiveSolution_profiles_system`: the recovered profiles solve the positive-order
  equations.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 5.1: the positive-order solutions; its proof, Steps 2 and 3: the Picard series for (5.7),
  the parities and the smoothness in `X = ξ²`.
-/

public section

noncomputable section

namespace NavierStokes.PositiveAxisExistence

open Set Filter
open scoped Topology ContDiff
open VolterraAnalyticBounds VolterraParity VolterraRegularity
open NilpotentVolterra (equationRHS weightedMean regularPrimitive)

/-- The sup norm on `6 × 6` complex matrices, entrywise. -/
local instance matrixNormedAddCommGroup : NormedAddCommGroup (Matrix (Fin 6) (Fin 6) ℂ) :=
  inferInstanceAs (NormedAddCommGroup (Fin 6 → Fin 6 → ℂ))
/-- The real normed space structure for the entrywise sup norm. -/
local instance matrixNormedSpaceReal : NormedSpace ℝ (Matrix (Fin 6) (Fin 6) ℂ) :=
  inferInstanceAs (NormedSpace ℝ (Fin 6 → Fin 6 → ℂ))
/-- The complex normed space structure for the entrywise sup norm. -/
local instance matrixNormedSpaceComplex : NormedSpace ℂ (Matrix (Fin 6) (Fin 6) ℂ) :=
  inferInstanceAs (NormedSpace ℂ (Fin 6 → Fin 6 → ℂ))

section DifferentialEquation

variable {R : ℝ} (hR : 0 ≤ R) {U : Set ℂ} (hU : IsOpen U)
  {A₀ A₁ : Coeff} {f W : Field}
  (hW : IsSymmetricIntegralSolution R U A₀ A₁ f W)
  (hdata : SmoothCoefficientData R U A₀ A₁ f)

include hR hU hW hdata

/-- The right side of the integral equation is radially continuous;
the parameter derivative is supplied by the proved disk-space bootstrap. -/
private theorem equationRHS_radial_continuous {z : ℂ} (hz : z ∈ U) (i : Fin 6) :
    ContinuousOn (fun r ↦ equationRHS A₀ A₁ f W r z i) (radialDomain R) := by
  have hf : ContinuousOn (fun r ↦ f r z i) (radialDomain R) :=
    (hdata.forcing i).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun r hr ↦ ⟨hr, hz⟩)
  have ha₀ (j : Fin 6) : ContinuousOn (fun r ↦ A₀ r z i j) (radialDomain R) :=
    (hdata.zeroth i j).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun r hr ↦ ⟨hr, hz⟩)
  have ha₁ (j : Fin 6) : ContinuousOn (fun r ↦ A₁ r z i j) (radialDomain R) :=
    (hdata.first i j).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun r hr ↦ ⟨hr, hz⟩)
  have hw (j : Fin 6) : ContinuousOn (fun r ↦ W r z j) (radialDomain R) := by
    simpa only [iteratedDeriv_zero] using
      (symmetric_solution_parameterJets_radial_contDiffOn_local hR hU hW hdata hz 0 j).continuousOn
  have hd (j : Fin 6) : ContinuousOn (fun r ↦ deriv (fun v ↦ W r v j) z)
      (radialDomain R) := by
    simpa only [iteratedDeriv_one] using
      (symmetric_solution_parameterJets_radial_contDiffOn_local hR hU hW hdata hz 1 j).continuousOn
  exact hf.add ((continuousOn_finsetSum Finset.univ fun j _ ↦ (ha₀ j).mul (hw j)).add
    (continuousOn_finsetSum Finset.univ fun j _ ↦ (ha₁ j).mul (hd j)))

/-- The symmetric solution has the regular, nonsingular derivative
formula at every interior radius, including the axis. -/
private theorem solution_hasDerivAt {r : ℝ} (hr : r ∈ radialDomain R)
    {z : ℂ} (hz : z ∈ U) (i : Fin 6) :
    HasDerivAt (fun s ↦ W s z i)
      (equationRHS A₀ A₁ f W r z i - (exponent i : ℝ) •
        weightedMean (exponent i) (fun s ↦ equationRHS A₀ A₁ f W s z i) r) r := by
  have heq : (fun s ↦ W s z i) =ᶠ[𝓝 r]
      regularPrimitive (exponent i) (fun s ↦ equationRHS A₀ A₁ f W s z i) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hr] with s hs
    exact congrFun (hW.integral_equation s (radialDomain_subset_Icc R hs) z hz) i
  exact (regularPrimitive_hasDerivAt_on (exponent i)
    (equationRHS_radial_continuous hR hU hW hdata hz i) hr).congr_of_eventuallyEq heq

/-- The singular first-order equation holds with derivatives at
every nonzero interior radius. -/
private theorem solution_differential_equation {r : ℝ} (hr : r ∈ radialDomain R)
    (hr0 : r ≠ 0) {z : ℂ} (hz : z ∈ U) (i : Fin 6) :
    deriv (fun s ↦ W s z i) r + ((exponent i : ℝ) / r) • W r z i =
      equationRHS A₀ A₁ f W r z i := by
  rw [(solution_hasDerivAt hR hU hW hdata hr hz i).deriv]
  have heq := congrFun (hW.integral_equation r (radialDomain_subset_Icc R hr) z hz) i
  change W r z i = regularPrimitive (exponent i)
    (fun s ↦ equationRHS A₀ A₁ f W s z i) r at heq
  rw [heq, regularPrimitive, smul_smul, div_mul_cancel₀ _ hr0, sub_add_cancel]

end DifferentialEquation

section CoefficientPaths

/-- The standard matrix representation, as a bounded operator on the
six-component space. -/
noncomputable def matrixOperator : Matrix (Fin 6) (Fin 6) ℂ →L[ℂ] (Vec →L[ℂ] Vec) :=
  ((Matrix.toLin' : Matrix (Fin 6) (Fin 6) ℂ ≃ₗ[ℂ] Vec →ₗ[ℂ] Vec).trans
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv.toContinuousLinearMap

/-- `matrixOperator` acts by matrix-vector multiplication. -/
@[simp] theorem matrixOperator_apply (A : Matrix (Fin 6) (Fin 6) ℂ) (v : Vec) :
    matrixOperator A v = A.mulVec v := by rfl

/-- The matrix of `matrixOperator A` is `A`. -/
@[simp] private theorem matrixOperator_toMatrix (A : Matrix (Fin 6) (Fin 6) ℂ) :
    LinearMap.toMatrix' (matrixOperator A).toLinearMap = A :=
  Matrix.toMatrix'_mulVecLin A

/-- Packaging the radial matrix coefficient in the compact path space. -/
noncomputable def matrixPath (R : ℝ) (A : Coeff) : ℂ → SymmetricCoefficientPath R :=
  CompactSmoothFamily.family (Icc (-R) R) (fun p : ℂ × ℝ ↦ matrixOperator (A p.2 p.1))

/-- Packaging the forcing in the compact path space. -/
noncomputable def forcingPath (R : ℝ) (f : Field) : ℂ → SymmetricPath R Vec :=
  CompactSmoothFamily.family (Icc (-R) R) (fun p : ℂ × ℝ ↦ f p.2 p.1)

/-- The raw coefficient of the matrix path is the given coefficient on the radial interval. -/
private theorem raw_matrixPath {R : ℝ} (hR : 0 ≤ R) {A : Coeff} {z : ℂ}
    (hA : Continuous (fun r : Icc (-R) R ↦ A r z))
    {r : ℝ} (hr : r ∈ Icc (-R) R) :
    symmetricRawCoefficient hR (matrixPath R A) r z = A r z := by
  unfold symmetricRawCoefficient
  rw [matrixPath, CompactSmoothFamily.family_apply _ _ _ (matrixOperator.continuous.comp hA),
    matrixOperator_toMatrix, projIcc_of_mem (by linarith) hr]

/-- The raw field of the forcing path is the given forcing on the radial interval. -/
private theorem raw_forcingPath {R : ℝ} (hR : 0 ≤ R) {f : Field} {z : ℂ}
    (hf : Continuous (fun r : Icc (-R) R ↦ f r z))
    {r : ℝ} (hr : r ∈ Icc (-R) R) :
    symmetricRawField hR (forcingPath R f) r z = f r z := by
  unfold symmetricRawField
  rw [forcingPath, CompactSmoothFamily.family_apply _ _ _ hf, projIcc_of_mem (by linarith) hr]

/-- The raw coefficient of the matrix path keeps the sparse derivative shape. -/
private theorem matrixPath_shape {R : ℝ} (hR : 0 ≤ R) {A : Coeff}
    (hA : DerivativeShape A) : DerivativeShape (symmetricRawCoefficient hR (matrixPath R A)) := by
  intro r z i j hij
  classical
  by_cases hc : Continuous (fun x : Icc (-R) R ↦ matrixOperator (A x z))
  · simp only [symmetricRawCoefficient, matrixPath, CompactSmoothFamily.family,
      dite_eq_left hc, ContinuousMap.coe_mk, matrixOperator_toMatrix]
    exact hA _ z i j hij
  · simp [symmetricRawCoefficient, matrixPath, CompactSmoothFamily.family, hc]

/-- A symmetric integral solution stays a solution when the data are changed only off the radial
interval and parameter domain. -/
private theorem solution_change_data {R : ℝ} {U : Set ℂ}
    {A₀ A₁ B₀ B₁ : Coeff} {f g W : Field}
    (h : IsSymmetricIntegralSolution R U A₀ A₁ f W)
    (h₀ : ∀ r ∈ Icc (-R) R, ∀ z ∈ U, A₀ r z = B₀ r z)
    (h₁ : ∀ r ∈ Icc (-R) R, ∀ z ∈ U, A₁ r z = B₁ r z)
    (hf : ∀ r ∈ Icc (-R) R, ∀ z ∈ U, f r z = g r z) :
    IsSymmetricIntegralSolution R U B₀ B₁ g W := by
  refine { h with integral_equation := ?_ }
  intro r hr z hz
  rw [h.integral_equation r hr z hz]
  apply radialInverse_congr_at
  intro t ht
  have htr : t * r ∈ Icc (-R) R :=
    (convex_Icc _ _).smul_mem_of_zero_mem ⟨by linarith [hr.1, hr.2], by linarith [hr.1, hr.2]⟩ hr ht
  simp only [equationRHS, matrixAction, h₀ _ htr _ hz, h₁ _ htr _ hz, hf _ htr _ hz]

/-- Smoothness and parameter holomorphy of the given coefficients. These
are hypotheses only on input functions. -/
structure SmoothHolomorphicSystem (T : ℝ) (U : Set ℂ) (A₀ A₁ : Coeff) (f : Field) : Prop where
  /-- The two operator coefficients and forcing satisfy the joint smoothness conditions. -/
  smooth : SmoothCoefficientData T U A₀ A₁ f
  /-- The zeroth-order operator coefficient is holomorphic in the complex parameter. -/
  zeroth_holomorphic : ∀ r ∈ radialDomain T, DifferentiableOn ℂ (A₀ r) U
  /-- The first-order operator coefficient is holomorphic in the complex parameter. -/
  first_holomorphic : ∀ r ∈ radialDomain T, DifferentiableOn ℂ (A₁ r) U
  /-- The forcing is holomorphic in the complex parameter at each radial point. -/
  forcing_holomorphic : ∀ r ∈ radialDomain T, DifferentiableOn ℂ (f r) U

/-- A closed symmetric interval of radius `R < T` lies in the radial domain of radius `T`. -/
private theorem symmetricInterval_subset_radialDomain {R T : ℝ} (hRT : R < T) :
    Icc (-R) R ⊆ radialDomain T := by
  intro r hr
  simpa only [radialDomain, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
    (abs_le.mpr hr).trans_lt hRT

/-- Smooth holomorphic data on a larger radial domain restrict to a smaller one. -/
theorem SmoothHolomorphicSystem.restrict {R T : ℝ} {U : Set ℂ} {A₀ A₁ : Coeff} {f : Field}
    (h : SmoothHolomorphicSystem T U A₀ A₁ f) (hRT : R ≤ T) :
    SmoothHolomorphicSystem R U A₀ A₁ f := by
  let hs : radialDomain R ×ˢ U ⊆ radialDomain T ×ˢ U :=
    Set.prod_mono (Metric.ball_subset_ball hRT) Subset.rfl
  exact {
    smooth := {
      forcing := fun i ↦ (h.smooth.forcing i).mono hs
      zeroth := fun i j ↦ (h.smooth.zeroth i j).mono hs
      first := fun i j ↦ (h.smooth.first i j).mono hs }
    zeroth_holomorphic := fun r hr ↦ h.zeroth_holomorphic r (Metric.ball_subset_ball hRT hr)
    first_holomorphic := fun r hr ↦ h.first_holomorphic r (Metric.ball_subset_ball hRT hr)
    forcing_holomorphic := fun r hr ↦ h.forcing_holomorphic r (Metric.ball_subset_ball hRT hr) }

end CoefficientPaths

section AnalyticAssembly

/-- Smooth holomorphic matrix data give a holomorphic matrix path. -/
private theorem matrixPath_holomorphic {R T : ℝ} (hRT : R < T) {U : Set ℂ} (hU : IsOpen U)
    {A : Coeff}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ A p.1 p.2 i j)
      (radialDomain T ×ˢ U))
    (hhol : ∀ r ∈ radialDomain T, DifferentiableOn ℂ (A r) U) :
    DifferentiableOn ℂ (matrixPath R A) U := by
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ A p.1 p.2) (radialDomain T ×ˢ U) :=
    contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr (hA i)
  apply HolomorphicFamily.differentiableOn_family_of_joint (Icc (-R) R) U (radialDomain T)
    hU Metric.isOpen_ball (symmetricInterval_subset_radialDomain hRT)
  · exact (matrixOperator.restrictScalars ℝ).contDiff.comp_contDiffOn
      (hs.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun p hp ↦ ⟨hp.2, hp.1⟩))
  · intro r hr
    exact matrixOperator.differentiable.comp_differentiableOn
      (hhol r (symmetricInterval_subset_radialDomain hRT hr))

/-- Smooth holomorphic forcing data give a holomorphic forcing path. -/
private theorem forcingPath_holomorphic {R T : ℝ} (hRT : R < T) {U : Set ℂ} (hU : IsOpen U)
    {f : Field}
    (hf : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ f p.1 p.2 i) (radialDomain T ×ˢ U))
    (hhol : ∀ r ∈ radialDomain T, DifferentiableOn ℂ (f r) U) :
    DifferentiableOn ℂ (forcingPath R f) U := by
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ f p.1 p.2) (radialDomain T ×ˢ U) :=
    contDiffOn_pi.mpr hf
  apply HolomorphicFamily.differentiableOn_family_of_joint (Icc (-R) R) U (radialDomain T)
    hU Metric.isOpen_ball (symmetricInterval_subset_radialDomain hRT)
  · exact hs.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun p hp ↦ ⟨hp.2, hp.1⟩)
  · intro r hr
    exact hhol r (symmetricInterval_subset_radialDomain hRT hr)

/-- Each parameter slice of smooth matrix data is continuous in the radius. -/
private theorem matrix_slice_continuous {R T : ℝ} (hRT : R < T) {U : Set ℂ} {A : Coeff}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ A p.1 p.2 i j)
      (radialDomain T ×ˢ U)) {z : ℂ} (hz : z ∈ U) :
    Continuous (fun r : Icc (-R) R ↦ A r z) := by
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ A p.1 p.2) (radialDomain T ×ˢ U) :=
    contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr (hA i)
  exact hs.continuousOn.comp_continuous (continuous_subtypeVal.prodMk continuous_const)
    (fun r ↦ ⟨symmetricInterval_subset_radialDomain hRT r.property, hz⟩)

/-- Each parameter slice of smooth forcing data is continuous in the radius. -/
private theorem forcing_slice_continuous {R T : ℝ} (hRT : R < T) {U : Set ℂ} {f : Field}
    (hf : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ f p.1 p.2 i) (radialDomain T ×ˢ U))
    {z : ℂ} (hz : z ∈ U) : Continuous (fun r : Icc (-R) R ↦ f r z) := by
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ f p.1 p.2) (radialDomain T ×ˢ U) :=
    contDiffOn_pi.mpr hf
  exact hs.continuousOn.comp_continuous (continuous_subtypeVal.prodMk continuous_const)
    (fun r ↦ ⟨symmetricInterval_subset_radialDomain hRT r.property, hz⟩)

/-- The canonical solution for raw matrix coefficients. -/
noncomputable def assembledSolution {R : ℝ} (hR : 0 ≤ R) (A₀ A₁ : Coeff) (f : Field) : Field :=
  symmetricSolution hR (matrixPath R A₀) (matrixPath R A₁) (forcingPath R f)

/-- The assembled solution solves the symmetric integral equation. -/
private theorem assembledSolution_spec {R T : ℝ} (hR : 0 ≤ R) (hRT : R < T)
    {U : Set ℂ} (hU : IsOpen U) {A₀ A₁ : Coeff} {f : Field}
    (hdata : SmoothHolomorphicSystem T U A₀ A₁ f) (hshape : DerivativeShape A₁) :
    IsSymmetricIntegralSolution R U A₀ A₁ f (assembledSolution hR A₀ A₁ f) := by
  have h := symmetricSolution_spec hR hU
    (matrixPath_holomorphic hRT hU hdata.smooth.zeroth hdata.zeroth_holomorphic)
    (matrixPath_holomorphic hRT hU hdata.smooth.first hdata.first_holomorphic)
    (forcingPath_holomorphic hRT hU hdata.smooth.forcing hdata.forcing_holomorphic)
    (matrixPath_shape hR hshape)
  exact solution_change_data h
    (fun r hr z hz ↦ raw_matrixPath hR (matrix_slice_continuous hRT hdata.smooth.zeroth hz) hr)
    (fun r hr z hz ↦ raw_matrixPath hR (matrix_slice_continuous hRT hdata.smooth.first hz) hr)
    (fun r hr z hz ↦ raw_forcingPath hR (forcing_slice_continuous hRT hdata.smooth.forcing hz) hr)

/-- The assembled solution has the parity of its data. -/
private theorem assembledSolution_parity {R T : ℝ} (hR : 0 ≤ R) (hRT : R < T)
    {U : Set ℂ} (hU : IsOpen U) {A₀ A₁ : Coeff} {f : Field}
    (hdata : SmoothHolomorphicSystem T U A₀ A₁ f) (hshape : DerivativeShape A₁)
    (hp₀ : CoefficientParity A₀) (hp₁ : CoefficientParity A₁) (hpf : ForcingParity f)
    {r : ℝ} (hr : r ∈ Icc (-R) R) {z : ℂ} (hz : z ∈ U) :
    assembledSolution hR A₀ A₁ f (-r) z = parityVec (assembledSolution hR A₀ A₁ f r z) := by
  apply symmetricSolution_parity hR hU
    (matrixPath_holomorphic hRT hU hdata.smooth.zeroth hdata.zeroth_holomorphic)
    (matrixPath_holomorphic hRT hU hdata.smooth.first hdata.first_holomorphic)
    (forcingPath_holomorphic hRT hU hdata.smooth.forcing hdata.forcing_holomorphic)
    (matrixPath_shape hR hshape) _ _ _ hr hz
  all_goals
    intro s hs v hv
    have hn : -s ∈ Icc (-R) R := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hs' : s ∈ Icc (-R) R := ⟨by linarith [hs.1], hs.2⟩
  · intro i j
    rw [raw_matrixPath hR (matrix_slice_continuous hRT hdata.smooth.zeroth hv) hn,
      raw_matrixPath hR (matrix_slice_continuous hRT hdata.smooth.zeroth hv) hs']
    exact hp₀ s v i j
  · intro i j
    rw [raw_matrixPath hR (matrix_slice_continuous hRT hdata.smooth.first hv) hn,
      raw_matrixPath hR (matrix_slice_continuous hRT hdata.smooth.first hv) hs']
    exact hp₁ s v i j
  · intro i
    rw [raw_forcingPath hR (forcing_slice_continuous hRT hdata.smooth.forcing hv) hn,
      raw_forcingPath hR (forcing_slice_continuous hRT hdata.smooth.forcing hv) hs']
    exact hpf s v i

/-- The disk-valued radial bootstrap and the Cauchy integral combine to
give joint real smoothness, rather than merely separate smoothness. -/
private theorem solution_jointly_smooth {R : ℝ} (hR : 0 ≤ R) {U : Set ℂ} (hU : IsOpen U)
    {A₀ A₁ : Coeff} {f W : Field} (hW : IsSymmetricIntegralSolution R U A₀ A₁ f W)
    (hdata : SmoothCoefficientData R U A₀ A₁ f) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ W p.1 p.2) (radialDomain R ×ˢ U) := by
  apply contDiffOn_pi.mpr
  intro i p hp
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp.2)
  let ρ := interiorRadii δ
  have hρ := interiorRadii_increasing hδ
  have hDisk := interiorRadii_subset hδ p.2 hball
  let V := fun r ↦ fieldDiskCurve R hR W hW.jointly_continuous p.2 (ρ 0) (hDisk 0) r i
  have hV : ContDiffOn ℝ ∞ V (radialDomain R) :=
    symmetric_solution_disk_curves_of_smooth_coefficients hR hU hW hdata p.2 ρ hρ hDisk 0 i
  have hj := HolomorphicFamily.contDiffOn_of_disk_family p.2 (interiorRadii_pos hδ 0)
    V (fun r z ↦ W r z i) hV
    (fun r hr ↦ (hW.parameter_holomorphic r (radialDomain_subset_Icc R hr) i).mono
      (fun z hz ↦ hDisk 0 (Metric.ball_subset_closedBall hz)))
    (fun r hr z ↦ fieldDiskCurve_apply R hR W hW.jointly_continuous p.2 (ρ 0) (hDisk 0)
      (radialDomain_subset_Icc R hr) i z)
  exact (hj.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
    ⟨hp.1, Metric.mem_ball_self (interiorRadii_pos hδ 0)⟩)).contDiffWithinAt

end AnalyticAssembly

section ExplicitInputs

open PositiveAxisSystem

/-- Transparent regularity assumptions on the eleven finite lower-order
input functions. Smoothness is required of the signed square pullback, so
there is no artificial requirement on a negative-`X` extension. -/
structure LowerInputRegularity (T : ℝ) (U : Set ℂ) (h : ℂ)
    (F : CoefficientData) : Prop where
  /-- The lower coefficient data are jointly smooth after substituting squared radius. -/
  radial_smooth : ∀ i, ContDiffOn ℝ ∞
    (fun p : ℝ × ℂ ↦ F i (p.1 ^ 2, p.2)) (radialDomain T ×ˢ U)
  /-- At each radial point, the lower coefficient data are holomorphic in the parameter. -/
  holomorphic : ∀ r ∈ radialDomain T, ∀ i,
    DifferentiableOn ℂ (fun z ↦ F i (r ^ 2, z)) U
  /-- The axis denominator is nonzero on the complex parameter domain. -/
  denominator : ∀ z ∈ U, ell h z ≠ 0

/-- Regular lower-order inputs give smooth holomorphic data for the positive-order system. -/
private theorem LowerInputRegularity.system {T : ℝ} {U : Set ℂ} (hU : IsOpen U)
    {h : ℂ} (lam C : ℂ) {F : CoefficientData} (hF : LowerInputRegularity T U h F) :
    SmoothHolomorphicSystem T U (coefficient0 h lam C F) (coefficient1 h F)
      (sourceField h C F) := by
  have hs (w : ℝ × ℂ) (hw : w ∈ radialDomain T ×ˢ U) (i : Fin 11) :
      ContDiffAt ℝ ∞ (fun v : ℝ × ℂ ↦ F i (v.1 ^ 2, v.2)) w :=
    (hF.radial_smooth i).contDiffAt ((Metric.isOpen_ball.prod hU).mem_nhds hw)
  have ha r hr z (hz : z ∈ U) k : AnalyticAt ℂ (fun v ↦ F k (r ^ 2, v)) z :=
    (hF.holomorphic r hr k).analyticAt (hU.mem_nhds hz)
  refine {
    smooth := {
      forcing := fun i w hw ↦ (sourceField_contDiffAt_of_pullback (hs w hw)
        (hF.denominator w.2 hw.2) i).contDiffWithinAt
      zeroth := fun i j w hw ↦ (coefficient0_contDiffAt_of_pullback (hs w hw)
        (hF.denominator w.2 hw.2) i j).contDiffWithinAt
      first := fun i j w hw ↦ (coefficient1_contDiffAt_of_pullback (hs w hw)
        (hF.denominator w.2 hw.2) i j).contDiffWithinAt }
    zeroth_holomorphic := fun r hr ↦ differentiableOn_pi.mpr fun i ↦ differentiableOn_pi.mpr
      fun j z hz ↦ (coefficient0_analyticAt (ha r hr z hz) (hF.denominator z hz) i
        j).differentiableAt.differentiableWithinAt
    first_holomorphic := fun r hr ↦ differentiableOn_pi.mpr fun i ↦ differentiableOn_pi.mpr
      fun j z hz ↦ (coefficient1_analyticAt (ha r hr z hz) (hF.denominator z hz) i
        j).differentiableAt.differentiableWithinAt
    forcing_holomorphic := fun r hr ↦ differentiableOn_pi.mpr fun i z hz ↦
      (sourceField_analyticAt (ha r hr z hz) (hF.denominator z hz)
        i).differentiableAt.differentiableWithinAt }

/-- The concrete series solution for the explicit positive-order matrices. -/
@[expose] noncomputable def positiveSolution {R : ℝ} (hR : 0 ≤ R) (h lam C : ℂ)
    (F : CoefficientData) : Field :=
  symmetricSolution hR (matrixPath R (coefficient0 h lam C F))
    (matrixPath R (coefficient1 h F)) (forcingPath R (sourceField h C F))

/-- The positive-order solution solves the symmetric integral equation. -/
theorem positiveSolution_spec {R T : ℝ} (hR : 0 ≤ R) (hRT : R < T)
    {U : Set ℂ} (hU : IsOpen U) {h : ℂ} (lam C : ℂ) {F : CoefficientData}
    (hF : LowerInputRegularity T U h F) :
    IsSymmetricIntegralSolution R U (coefficient0 h lam C F) (coefficient1 h F)
      (sourceField h C F) (positiveSolution hR h lam C F) :=
  assembledSolution_spec hR hRT hU (hF.system hU lam C) (coefficient1_shape h F)

/-- The positive-order solution is jointly smooth in the radius and the parameter. -/
theorem positiveSolution_jointly_smooth {R T : ℝ} (hR : 0 ≤ R) (hRT : R < T)
    {U : Set ℂ} (hU : IsOpen U) {h : ℂ} (lam C : ℂ) {F : CoefficientData}
    (hF : LowerInputRegularity T U h F) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ positiveSolution hR h lam C F p.1 p.2)
      (radialDomain R ×ˢ U) :=
  solution_jointly_smooth hR hU (positiveSolution_spec hR hRT hU lam C hF)
    (((hF.system hU lam C).restrict hRT.le).smooth)

/-- The positive-order solution has the parity of (5.7). -/
theorem positiveSolution_parity {R T : ℝ} (hR : 0 ≤ R) (hRT : R < T)
    {U : Set ℂ} (hU : IsOpen U) {h : ℂ} (lam C : ℂ) {F : CoefficientData}
    (hF : LowerInputRegularity T U h F) {r : ℝ} (hr : r ∈ Icc (-R) R)
    {z : ℂ} (hz : z ∈ U) :
    positiveSolution hR h lam C F (-r) z = parityVec (positiveSolution hR h lam C F r z) :=
  assembledSolution_parity hR hRT hU (hF.system hU lam C) (coefficient1_shape h F)
    (coefficient0_parity h lam C F) (coefficient1_parity h F) (sourceField_parity h C F) hr hz

/-- Away from the axis, the positive-order solution solves the system (5.7). -/
private theorem positiveSolution_equation {R T : ℝ} (hR : 0 ≤ R) (hRT : R < T)
    {U : Set ℂ} (hU : IsOpen U) {h : ℂ} (lam C : ℂ) {F : CoefficientData}
    (hF : LowerInputRegularity T U h F) {r : ℝ} (hr : r ∈ radialDomain R)
    (hr0 : r ≠ 0) {z : ℂ} (hz : z ∈ U) (i : Fin 6) :
    deriv (fun s ↦ positiveSolution hR h lam C F s z i) r +
      ((exponent i : ℝ) / r) • positiveSolution hR h lam C F r z i =
      equationRHS (coefficient0 h lam C F) (coefficient1 h F) (sourceField h C F)
        (positiveSolution hR h lam C F) r z i :=
  solution_differential_equation hR hU (positiveSolution_spec hR hRT hU lam C hF)
    (((hF.system hU lam C).restrict hRT.le).smooth) hr hr0 hz i

end ExplicitInputs

section SquaredRadius

/-- The real parameters of a complex parameter domain. -/
@[expose] noncomputable def realParameterDomain (U : Set ℂ) : Set ℝ :=
  {eta | (eta : ℂ) ∈ U}

/-- The real parameter domain is open. -/
theorem realParameterDomain_isOpen {U : Set ℂ} (hU : IsOpen U) :
    IsOpen (realParameterDomain U) := hU.preimage Complex.continuous_ofReal

/-- The real part of a component of a complex solution, as a function of the parameter and the
radius. -/
@[expose] noncomputable def realRadialComponent (W : Field) (i : Fin 6) (p : ℝ × ℝ) : ℝ :=
  (W p.2 (p.1 : ℂ) i).re

/-- Profiles, with the physical coordinate order `(X,eta)`. -/
@[expose] noncomputable def xProfile (W : Field) (i : Fin 6) (p : ℝ × ℝ) : ℝ :=
  ParametricEvenDescent.descend (realRadialComponent W i) (p.2, p.1)

/-- `xProfile` evaluates the real part at `ξ = √X`. -/
@[simp] theorem xProfile_apply (W : Field) (i : Fin 6) (X eta : ℝ) :
    xProfile W i (X, eta) = (W (Real.sqrt X) (eta : ℂ) i).re := by rfl

/-- The first four real radial components are even in the radius. -/
private theorem realRadialComponent_even {R : ℝ} {U : Set ℂ} {W : Field}
    (hparity : ∀ r ∈ Icc (-R) R, ∀ z ∈ U, W (-r) z = parityVec (W r z))
    (i : Fin 6) (hi : i.val < 4) :
    ∀ eta ∈ realParameterDomain U, ∀ r ∈ Ioo (-R) R,
      realRadialComponent W i (eta, -r) = realRadialComponent W i (eta, r) := by
  intro eta heta r hr
  exact congrArg Complex.re (first_components_even hparity i hi heta r hr)

/-- The `X`-profile at `X = ξ²` is the real part at `ξ`. -/
private theorem xProfile_square {R : ℝ} {U : Set ℂ} {W : Field}
    (hparity : ∀ r ∈ Icc (-R) R, ∀ z ∈ U, W (-r) z = parityVec (W r z))
    (i : Fin 6) (hi : i.val < 4) {eta r : ℝ} (heta : eta ∈ realParameterDomain U)
    (hr : r ∈ Ioo (-R) R) : xProfile W i (r ^ 2, eta) = (W r (eta : ℂ) i).re :=
  ParametricEvenDescent.descend_square_local (realRadialComponent_even hparity i hi) heta hr

end SquaredRadius

section RealSystem

open PositiveAxisSystem

/-- Real lower-order input jets, as functions of `(X, η)`. -/
abbrev RealCoefficientData := Fin 11 → ℝ × ℝ → ℝ
/-- Real radial fields with six components. -/
abbrev RealField := ℝ → ℝ → Fin 6 → ℝ

/-- The base jets read from the real inputs. -/
@[expose] noncomputable def realBase (G : RealCoefficientData) (p : ℝ × ℝ) : BaseJet ℝ :=
  ⟨⟨G 0 p, G 1 p, 0, G 2 p⟩, ⟨G 3 p, G 4 p, 0, G 5 p⟩, G 6 p⟩

/-- The source jets read from the real inputs. -/
@[expose] noncomputable def realSource (G : RealCoefficientData) (p : ℝ × ℝ) : SourceJet ℝ :=
  ⟨G 7 p, G 8 p, G 9 p, G 10 p⟩

/-- The complex inputs restrict to the given real finite input jets on the
positive physical domain. Their smooth radial extension supplies the axis
limits, without referring to ordinary derivatives of a negative-`X` continuation. -/
@[expose]
def RealCompatible (R : ℝ) (U : Set ℂ) (F : CoefficientData) (G : RealCoefficientData) : Prop :=
  ∀ X ∈ Ioo (0 : ℝ) (R ^ 2), ∀ eta ∈ realParameterDomain U, ∀ i,
    F i (X, (eta : ℂ)) = (G i (X, eta) : ℂ)

/-- Compatible complex and real inputs give the same base jets. -/
theorem RealCompatible.base {R : ℝ} {U : Set ℂ} {F : CoefficientData} {G : RealCoefficientData}
    (h : RealCompatible R U F G) {X eta : ℝ} (hX : X ∈ Ioo (0 : ℝ) (R ^ 2))
    (heta : eta ∈ realParameterDomain U) :
    coefficientBase F X (eta : ℂ) = complexBase (realBase G (X, eta)) := by
  simp only [coefficientBase, complexBase, complexJet, realBase,
    h X hX eta heta 0, h X hX eta heta 1, h X hX eta heta 2,
    h X hX eta heta 3, h X hX eta heta 4, h X hX eta heta 5,
    h X hX eta heta 6, Complex.ofReal_zero]

/-- Compatible complex and real inputs give the same source jets. -/
theorem RealCompatible.source {R : ℝ} {U : Set ℂ} {F : CoefficientData} {G : RealCoefficientData}
    (h : RealCompatible R U F G) {X eta : ℝ} (hX : X ∈ Ioo (0 : ℝ) (R ^ 2))
    (heta : eta ∈ realParameterDomain U) :
    coefficientSource F X (eta : ℂ) = complexSource (realSource G (X, eta)) := by
  simp only [coefficientSource, complexSource, realSource,
    h X hX eta heta 7, h X hX eta heta 8, h X hX eta heta 9, h X hX eta heta 10]

/-- The real first-order system, with all six ordinary derivatives. -/
def RealSixSystem (R : ℝ) (J : Set ℝ) (h lam C : ℝ) (G : RealCoefficientData)
    (w : RealField) : Prop :=
  ∀ r ∈ Ioo (-R) R, r ≠ 0 → ∀ eta ∈ J, ∀ i,
    deriv (fun s ↦ w s eta i) r + (diagonal i : ℝ) / r * w r eta i =
      matrixRHS h lam C r eta (realBase G (r ^ 2, eta)) (realSource G (r ^ 2, eta))
        (w r eta) (fun j ↦ deriv (fun v ↦ w r v j) eta) i

/-- The real part of the positive-order solution solves the real six-component system. -/
private theorem positiveSolution_real_system {R T : ℝ} (hR : 0 < R) (hRT : R < T)
    {U : Set ℂ} (hU : IsOpen U) (h lam C : ℝ) {F : CoefficientData}
    (hF : LowerInputRegularity T U (h : ℂ) F) {G : RealCoefficientData}
    (hreal : RealCompatible R U F G) :
    RealSixSystem R (realParameterDomain U) h lam C G
      (realTrace (positiveSolution hR.le (h : ℂ) (lam : ℂ) (C : ℂ) F)) := by
  let W := positiveSolution hR.le (h : ℂ) (lam : ℂ) (C : ℂ) F
  have hW := positiveSolution_spec hR.le hRT hU (lam : ℂ) (C : ℂ) hF
  have hdata := ((hF.system hU (lam : ℂ) (C : ℂ)).restrict hRT.le).smooth
  intro r hr hr0 eta heta
  have hr' : r ∈ radialDomain R := by simpa [radialDomain, Real.ball_eq_Ioo] using hr
  apply realTrace_solves_system h lam C r eta (realBase G (r ^ 2, eta))
    (realSource G (r ^ 2, eta)) W
  · intro i
    exact (solution_hasDerivAt hR.le hU hW hdata hr' heta i).differentiableAt
  · intro i
    exact (hW.parameter_holomorphic r ⟨hr.1.le, hr.2.le⟩ i).differentiableAt (hU.mem_nhds heta)
  · intro i
    have he := positiveSolution_equation hR.le hRT hU (lam : ℂ) (C : ℂ) hF hr' hr0 heta i
    rw [diagonal_eq_exponent]
    simp only [W, equationRHS, matrixAction, coefficient0, coefficient1, sourceField,
      matrixRHS, hreal.base ⟨sq_pos_of_ne_zero hr0, sq_lt_sq' hr.1 hr.2⟩ heta,
      hreal.source ⟨sq_pos_of_ne_zero hr0, sq_lt_sq' hr.1 hr.2⟩ heta,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast, Pi.add_apply,
      add_comm, add_left_comm] at he ⊢
    exact he

/-- The first two components of a real solution differentiate to the fifth and sixth. -/
private theorem RealSixSystem.first_derivative {R : ℝ} {J : Set ℝ} {h lam C : ℝ}
    {G : RealCoefficientData} {w : RealField} (hw : RealSixSystem R J h lam C G w)
    {r eta : ℝ} (hr : r ∈ Ioo (-R) R) (hr0 : r ≠ 0) (heta : eta ∈ J) :
    deriv (fun s ↦ w s eta 0) r = w r eta 4 ∧
      deriv (fun s ↦ w s eta 1) r = w r eta 5 := by
  constructor
  · simpa [PositiveAxisSystem.diagonal, matrixRHS, A0, A1, forcing, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] using hw r hr hr0 eta heta 0
  · simpa [PositiveAxisSystem.diagonal, matrixRHS, A0, A1, forcing, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] using hw r hr hr0 eta heta 1

/-- Each of the first four `X`-profiles is smooth at points of the domain. -/
theorem xProfile_contDiffAt {R : ℝ} (hR : 0 < R) {U : Set ℂ} (hU : IsOpen U)
    {W : Field}
    (hW : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ W p.1 p.2) (radialDomain R ×ˢ U))
    (hparity : ∀ r ∈ Icc (-R) R, ∀ z ∈ U, W (-r) z = parityVec (W r z))
    (i : Fin 6) (hi : i.val < 4) {r eta : ℝ}
    (hr : r ∈ Ioo (-R) R) (hr0 : r ≠ 0) (heta : eta ∈ realParameterDomain U) :
    ContDiffAt ℝ ∞ (xProfile W i) (r ^ 2, eta) := by
  have hre : ContDiffOn ℝ ∞ (realRadialComponent W i)
      (realParameterDomain U ×ˢ Ioo (-R) R) := by
    refine Complex.reCLM.contDiff.comp_contDiffOn ((contDiffOn_pi.mp hW i).comp
      (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_fst)).contDiffOn ?_)
    intro p hp
    exact ⟨by simpa [radialDomain, Real.ball_eq_Ioo] using hp.2, hp.1⟩
  have hs : ContDiffOn ℝ ∞ (xProfile W i) (Ico (0 : ℝ) (R ^ 2) ×ˢ realParameterDomain U) :=
    (ParametricEvenDescent.contDiffOn_descend_local (realParameterDomain_isOpen hU) hR
      hre (realRadialComponent_even hparity i hi)).comp
        (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun p hp ↦ ⟨hp.2, hp.1⟩)
  exact (hs.mono
    (Set.prod_mono Ioo_subset_Ico_self (Subset.refl (realParameterDomain U)))).contDiffAt
    ((isOpen_Ioo.prod (realParameterDomain_isOpen hU)).mem_nhds
      ⟨⟨sq_pos_of_ne_zero hr0, sq_lt_sq' hr.1 hr.2⟩, heta⟩)

/-- The last two Volterra components are the radial derivatives of
the first two descended profiles; they are not independent jet variables. -/
private theorem xProfile_vector_eq {R : ℝ} (hR : 0 < R) {U : Set ℂ} (hU : IsOpen U)
    {W : Field}
    (hW : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ W p.1 p.2) (radialDomain R ×ˢ U))
    (hparity : ∀ r ∈ Icc (-R) R, ∀ z ∈ U, W (-r) z = parityVec (W r z))
    {h lam C : ℝ} {G : RealCoefficientData}
    (heq : RealSixSystem R (realParameterDomain U) h lam C G (realTrace W))
    {r eta : ℝ} (hr : r ∈ Ioo (-R) R) (hr0 : r ≠ 0)
    (heta : eta ∈ realParameterDomain U) :
    profileVector (xProfile W 0) (xProfile W 1) (xProfile W 2) (xProfile W 3) r eta =
      realTrace W r eta := by
  have hrecovery (i : Fin 6) (hi : i.val < 4) :
      (fun s ↦ xProfile W i (s ^ 2, eta)) =ᶠ[𝓝 r] (fun s ↦ realTrace W s eta i) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    exact xProfile_square hparity i hi heta hs
  have hfirst := heq.first_derivative hr hr0 heta
  have hfour : 2 * r * SimilarityProfile.partialX (xProfile W 0) (r ^ 2, eta) =
      realTrace W r eta 4 := by
    have hd := hasDerivAt_squareProfile
      ((xProfile_contDiffAt hR hU hW hparity 0
        (by norm_num) hr hr0 heta).differentiableAt (by simp))
    exact hd.deriv.symm.trans ((hrecovery 0 (by norm_num)).deriv_eq.trans hfirst.1)
  have hfive : 2 * r * SimilarityProfile.partialX (xProfile W 1) (r ^ 2, eta) =
      realTrace W r eta 5 := by
    have hd := hasDerivAt_squareProfile
      ((xProfile_contDiffAt hR hU hW hparity 1
        (by norm_num) hr hr0 heta).differentiableAt (by simp))
    exact hd.deriv.symm.trans ((hrecovery 1 (by norm_num)).deriv_eq.trans hfirst.2)
  funext i
  fin_cases i
  · exact xProfile_square hparity 0 (by decide) heta hr
  · exact xProfile_square hparity 1 (by decide) heta hr
  · exact xProfile_square hparity 2 (by decide) heta hr
  · exact xProfile_square hparity 3 (by decide) heta hr
  · exact hfour
  · exact hfive

/-- The recovered `X`-profiles solve the positive-order equations (5.3) to (5.5). -/
theorem positiveSolution_profiles_system {R T : ℝ} (hR : 0 < R) (hRT : R < T)
    {U : Set ℂ} (hU : IsOpen U) (h lam C : ℝ) {F : CoefficientData}
    (hF : LowerInputRegularity T U (h : ℂ) F) {G : RealCoefficientData}
    (hreal : RealCompatible R U F G) {r eta : ℝ}
    (hr : r ∈ Ioo (-R) R) (hr0 : r ≠ 0) (heta : eta ∈ realParameterDomain U) :
    let W := positiveSolution hR.le (h : ℂ) (lam : ℂ) (C : ℂ) F
    ProfileSystem h lam C r eta (realBase G (r ^ 2, eta)) (realSource G (r ^ 2, eta))
      (xProfile W 0) (xProfile W 1) (xProfile W 2) (xProfile W 3) := by
  intro W
  have hW := positiveSolution_jointly_smooth hR.le hRT hU (lam : ℂ) (C : ℂ) hF
  have hparity r (hr : r ∈ Icc (-R) R) z (hz : z ∈ U) :=
    positiveSolution_parity hR.le hRT hU (lam : ℂ) (C : ℂ) hF hr hz
  have heq := positiveSolution_real_system hR hRT hU h lam C hF hreal
  let PV := profileVector (xProfile W 0) (xProfile W 1) (xProfile W 2) (xProfile W 3)
  have hpoint : PV r eta = realTrace W r eta :=
    xProfile_vector_eq hR hU hW hparity heq hr hr0 heta
  have hrad (i : Fin 6) : deriv (fun s ↦ PV s eta i) r =
      deriv (fun s ↦ realTrace W s eta i) r := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_Ioo.mem_nhds hr, eventually_ne_nhds hr0] with s hs hs0
    exact congrFun (xProfile_vector_eq hR hU hW hparity heq hs hs0 heta) i
  have hparam (i : Fin 6) : deriv (fun v ↦ PV r v i) eta =
      deriv (fun v ↦ realTrace W r v i) eta := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [(realParameterDomain_isOpen hU).mem_nhds heta] with v hv
    exact congrFun (xProfile_vector_eq hR hU hW hparity heq hr hr0 hv) i
  change (fun i ↦ deriv (fun s ↦ PV s eta i) r + (diagonal i : ℝ) / r * PV r eta i) =
    matrixRHS h lam C r eta (realBase G (r ^ 2, eta)) (realSource G (r ^ 2, eta))
      (PV r eta) (fun i ↦ deriv (fun z ↦ PV r z i) eta)
  funext i
  rw [hrad i, hpoint]
  simp_rw [hparam]
  exact heq r hr hr0 eta heta i

end RealSystem

section PositiveOrder

open PositiveAxisSystem SimilarityProfile

/-- The eleven real inputs are computed from the given lower-order history.
The unknown order is not used in the finite source, as proved separately by
`PositiveAxisSystem.profileLowerSource_congr`. -/
@[expose] noncomputable def lowerHistoryData (h : ℝ) (n : ℕ) (phi u beta : ℕ → InnerProfile)
    (omegaQuotient : InnerProfile) : RealCoefficientData :=
  fun i w ↦
    ![phi 0 w, partialX (phi 0) w, partialEta (phi 0) w,
      u 0 w, partialX (u 0) w, partialEta (u 0) w, beta 0 w,
      (profileLowerSource h n phi u beta omegaQuotient w).angular,
      (profileLowerSource h n phi u beta omegaQuotient w).axial,
      (profileLowerSource h n phi u beta omegaQuotient w).pressureProduct,
      (profileLowerSource h n phi u beta omegaQuotient w).omegaQuotient] i

/-- The new quotient `βₙ = Vₙ/X` computed from `Uₙ` and `Kₙ` by (5.2). -/
@[expose] noncomputable def newBeta (h : ℝ) (n : ℕ) (u k : InnerProfile) : InnerProfile :=
  fun w ↦ betaValue h (slowPower h n) w.2 (profileJet u w) (profileJet k w)

end PositiveOrder

end NavierStokes.PositiveAxisExistence
