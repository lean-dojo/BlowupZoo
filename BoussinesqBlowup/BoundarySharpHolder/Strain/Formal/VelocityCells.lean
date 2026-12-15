import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ShellLimit
import BoussinesqBlowup.Boundary.Stream.DecayingStream
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ControlPairing
import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ShiftedTail
import Upstream.PDEAtlas.Analysis.Integration.KernelFunctional

/-!
# The two undifferentiated velocity components over a finite cell cover

## Motivation
Which kernel must the cells enclose to bound the actual velocity remainder?

## The idea
Use the quadrant potential for decaying data or the vanishing shell for finite elliptic norm.
Subtract the mode integral and combine endpoint kernels before taking absolute values.

## Main results
* `velocityRemainder_eq_integral` (decay or finite elliptic norm, integrable mode products).
* `velocityRemainder_eq_integral_of_control` (all three source weights): pairing from (5.66).
* `velocityRemainder_pair_le_of_cells` (same class): weighted one- and two-point rows.
* `velocityRemainder_poissonError` (construction): both velocities for the corrected profile error.

## Relations
Uses `IsHalfPlaneStream.strainFreeVelocity_u_eq_of_decay`, its vertical counterpart, and
`VelocityModeParameters.integralApproximation_apply`. `integrableOn_mul_kernel_of_elliptic`
supplies the mode integrability from (5.66) under finite elliptic norm.

## What stays open
The actual cell enclosures, agreement of a separately supplied approximation outside its
identification class, and the three differentiated components.
-/

noncomputable section

open MeasureTheory Set PotentialTheory.Planar IncompressibleFlow
open scoped ENNReal
namespace Boussinesq.BoundaryBlowup.VelocityModeParameters

/-- The ordinary kernel after removing the origin strain and the finite-rank kernel of (4.50).
For the shears this definition alone does not include the distributional correction. -/
def remainderKernel (p : VelocityModeParameters) (f : VelocityComponent) (x y : ℝ^2) : ℝ :=
  originCorrectedKernel f x y - ∑ i, p.kernel i y * p.mode i f x

private theorem strainFreeVelocity_pairing_of_decay {ω ψ : ℝ^2 → ℝ}
    (hD : IsDecayingVorticity ω) (hψ : IsHalfPlaneStream ω ψ)
    {f : VelocityComponent} (hf : f = .u ∨ f = .v) {x : ℝ^2} (hx : 0 ≤ x 1) :
    IntegrableOn (fun y ↦ ω y * originCorrectedKernel f x y) quadrant ∧
    strainFreeVelocity ψ f x = ∫ y in quadrant, ω y * originCorrectedKernel f x y := by
  let G := fun y ↦ ω y * GreenFunction.symmetrizedKernel (velocityKernel f) x y
  let S := fun y ↦ (originCoefficient f x * (-(4 / Real.pi))) * (strainKernel y * ω y)
  have raw : IntegrableOn G quadrant ∧ strainFreeVelocity ψ f x =
      (∫ y in quadrant, G y) - originCoefficient f x * strainAtOrigin ω := by
    rcases hf with rfl | rfl
    · have he : G = fun y ↦ -(GreenFunction.symmetrizedKernel (gradientKernel 1) x y * ω y) := by
        funext y; dsimp [G, velocityKernel, GreenFunction.symmetrizedKernel]; ring
      rw [he, integral_neg, hψ.strainFreeVelocity_u_eq_of_decay hD hx]
      exact ⟨(integrableOn_symmetrizedKernel_gradientKernel hD 1 x).neg,
        by simp [originCoefficient, mul_comm, quadrant, GreenFunction.quadrant]⟩
    · have he : G = fun y ↦ GreenFunction.symmetrizedKernel (gradientKernel 0) x y * ω y := by
        funext y; exact mul_comm ..
      rw [he, hψ.strainFreeVelocity_v_eq_of_decay hD hx]
      exact ⟨integrableOn_symmetrizedKernel_gradientKernel hD 0 x,
        by simp [originCoefficient, mul_comm, quadrant, GreenFunction.quadrant]⟩
  have hS : IntegrableOn S quadrant := (integrableOn_strainKernel_mul_of_decay hD).const_mul _
  have he : EqOn (fun y ↦ ω y * originCorrectedKernel f x y) (G - S) quadrant := by
    intro y hy
    simp only [originCorrectedKernel, truncatedStrainKernel,
      ite_eq_left (hy.1.le.trans (le_max_left ..)), Pi.sub_apply, G, S]; ring
  refine ⟨(raw.1.sub hS).congr_fun (fun y hy ↦ (he hy).symm) isOpen_quadrant.measurableSet, ?_⟩
  rw [setIntegral_congr_fun isOpen_quadrant.measurableSet he, Pi.sub_def, integral_sub raw.1 hS,
    raw.2]; simp only [S, integral_const_mul, strainAtOrigin]; ring

/-- The actual velocity remainder is a single absolutely convergent integral for either
a decaying source or one of finite elliptic norm. Only the combined kernel is integrated. -/
theorem velocityRemainder_eq_integral (p : VelocityModeParameters) {ω ψ : ℝ^2 → ℝ}
    (hω : IsDecayingVorticity ω ∨ weightedNorm ω ellipticWeight < ⊤) (hψ : IsHalfPlaneStream ω ψ)
    (hi : ∀ i, IntegrableOn (fun y ↦ ω y * p.kernel i y) quadrant)
    {f : VelocityComponent} (hf : f = .u ∨ f = .v) {x : ℝ^2} (hx : 0 ≤ x 1) :
    IntegrableOn (fun y ↦ ω y * p.remainderKernel f x y) quadrant ∧
    p.integralApproximation.remainder ω ψ f x = ∫ y in quadrant, ω y * p.remainderKernel f x y := by
  have hG : IntegrableOn (fun y ↦ ω y * originCorrectedKernel f x y) quadrant ∧
      strainFreeVelocity ψ f x = ∫ y in quadrant, ω y * originCorrectedKernel f x y :=
    hω.elim (fun h ↦ strainFreeVelocity_pairing_of_decay h hψ hf hx) (fun h ↦
      ⟨hψ.integrableOn_mul_originCorrectedKernel h hx hf,
        hψ.strainFreeVelocity_eq_integral_of_elliptic h hx hf⟩)
  let A := fun y ↦ ω y * ∑ i, p.kernel i y * p.mode i f x
  have hA : IntegrableOn A quadrant := p.integrableOn_modeSum hi f x
  have he : (fun y ↦ ω y * p.remainderKernel f x y) =
      (fun y ↦ ω y * originCorrectedKernel f x y) - A := by
    funext y; exact mul_sub ..
  rw [he, Pi.sub_def, integral_sub hG.1 hA, VelocityApproximation.remainder,
    hG.2, p.integralApproximation_apply hi]
  exact ⟨hG.1.sub hA, rfl⟩

/-- Under (5.66) every source in any of the three control norms has the uncut remainder
formula for both velocities. Integrability follows from the control, not from finite energy. -/
theorem velocityRemainder_eq_integral_of_control (p : VelocityModeParameters) {ω ψ : ℝ^2 → ℝ}
    (hψ : IsHalfPlaneStream ω ψ) {k : Fin 3} {γ : Fin 2 → ℝ} {s : ℝ≥0∞} {D : Set (ℝ^2)}
    (hc : velocityControl γ s (velocityNormWeight k) ω quadrant D < ⊤)
    {c : Fin p.rank → ℝ} (hb : ∀ i, ∫⁻ y in quadrant,
      ENNReal.ofReal (|p.kernel i y| / functionalWeight y) ≤ ENNReal.ofReal (c i))
    {f : VelocityComponent} (hf : f = .u ∨ f = .v) {x : ℝ^2} (hx : 0 ≤ x 1) :
    IntegrableOn (fun y ↦ ω y * p.remainderKernel f x y) quadrant ∧
    p.integralApproximation.remainder ω ψ f x = ∫ y in quadrant, ω y * p.remainderKernel f x y :=
  p.velocityRemainder_eq_integral (.inr (weightedNorm_elliptic_lt_top_of_velocityControl hc)) hψ
    (fun i ↦ p.integrableOn_mul_kernel_of_control i hψ hc (hb i)) hf hx

/-- Bounds for the combined kernel on cells covering the quadrant give the weighted pair
inequality, including a one-point row when the second coefficient vanishes. Cells may overlap. -/
theorem velocityRemainder_pair_le_of_cells (p : VelocityModeParameters) {ω ψ : ℝ^2 → ℝ}
    (hD : IsDecayingVorticity ω ∨ weightedNorm ω ellipticWeight < ⊤) (hψ : IsHalfPlaneStream ω ψ)
    (hi : ∀ i, IntegrableOn (fun y ↦ ω y * p.kernel i y) quadrant)
    {f : VelocityComponent} (hf : f = .u ∨ f = .v) {x z : ℝ^2} (hx : 0 ≤ x 1) (hz : 0 ≤ z 1)
    (a b : ℝ) {ι : Type*} [Fintype ι] (cell : ι → Set (ℝ^2)) (cover : quadrant ⊆ ⋃ i, cell i)
    (weight : ι → ℝ^2 → ℝ) {energy budget : ι → ℝ} (he : ∀ i, 0 ≤ energy i)
    (hw : ∀ i, ∀ᵐ y ∂volume.restrict (cell i), 0 < weight i y ∧ |ω y| * weight i y ≤ energy i)
    (hb : ∀ i, ∫⁻ y in cell i, ENNReal.ofReal
      (|a * p.remainderKernel f x y - b * p.remainderKernel f z y| / weight i y) ≤
        ENNReal.ofReal (budget i)) :
    ‖a * p.integralApproximation.remainder ω ψ f x -
        b * p.integralApproximation.remainder ω ψ f z‖ₑ ≤
      ∑ i, ENNReal.ofReal (energy i) * ENNReal.ofReal (budget i) := by
  obtain ⟨ix, rx⟩ := p.velocityRemainder_eq_integral hD hψ hi hf hx
  obtain ⟨iz, rz⟩ := p.velocityRemainder_eq_integral hD hψ hi hf hz
  rw [rx, rz]
  exact PDE.Analysis.integral_pair_le_of_cell_bounds volume ix iz a b cell cover weight he hw hb

/-- The actual frozen Poisson error has the elliptic bound needed for the velocity
identity. No energy inequality for that error, or H3 velocity-remainder estimate, is used. -/
theorem velocityRemainder_poissonError (p : VelocityModeParameters) {P : FrozenProfile}
    (hp : P.Spec) {A : VelocityApproximation} {b : ResidualBudget} (hr : ResidualCertificates P A b)
    {c : Fin p.rank → ℝ} (hb : ∀ i, ∫⁻ y in quadrant,
      ENNReal.ofReal (|p.kernel i y| / functionalWeight y) ≤ ENNReal.ofReal (c i))
    {f : VelocityComponent} (hf : f = .u ∨ f = .v) {x : ℝ^2} (hx : 0 ≤ x 1) :
    p.integralApproximation.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream f x =
      ∫ y in quadrant, P.poissonErrorRemainder y * p.remainderKernel f x y :=
  (p.velocityRemainder_eq_integral (.inr (hr.poissonNorm.trans_lt ENNReal.ofReal_lt_top))
    hp.isHalfPlaneStream_poissonErrorRemainder (fun i ↦ p.integrableOn_mul_kernel_of_elliptic i
      ((hp.contDiffOn_poissonErrorRemainder.continuousOn.mono (t := quadrant)
        fun _ hy ↦ hy.2.le).aestronglyMeasurable isOpen_quadrant.measurableSet)
      (hr.poissonNorm.trans_lt ENNReal.ofReal_lt_top) (hb i)) hf hx).2

end Boussinesq.BoundaryBlowup.VelocityModeParameters
