/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Torus.Harmonics.Fields.Calculus
import NavierStokes.Profiles.Axis.Regularity.CylindricalResidual
import NavierStokes.Analysis.Calculus.ODE.TangentProjection

/-!
# Exact linear harmonic residual

The linearized Navier–Stokes operator of Proposition 9.1 for a single harmonic, with every
derivative a Fréchet derivative along given direction fields. The residual splits into the
principal operator (9.1), made of fast transport, the matrix `K` of (7.6), phase-square damping
and the phase pressure gradient, and the remainder (9.2). The remainder collects slow
transport, the transport defect (7.9) of the phase, base derivative terms, the stripped
pressure gradient and the viscous braces. The coefficient field of the linearization is
arbitrary, so the identity also holds for a curl-corrected coefficient.

The last sections transfer the operator through real linear maps and specialize it to Cartesian
and cylindrical coordinates on space-time. The cylindrical coordinate derivatives are LeanPDE's
`partialDeriv`, and their locality rule is LeanPDE's.

## Main definitions

* `linearResidual`: the linearization around the base flow with viscosity `ε`.
* `shear`: the matrix `K` of (7.6).
* `materialPhaseDefect`: the transport defect (7.9) of the phase.
* `principal`, `remainder`: the operator (9.1) and the remainder (9.2).
* `realComponentLinearResidual`: the real component form of the linearization.

## Main results

* `linearResidual_mode_split`: the identity (9.2) for a single harmonic.
* `materialPhaseDefect_slot_formula`: the explicit formula for the phase defect.
* `realMap_linearResidual`: the linearization commutes with real linear functionals.
* `laplacian_space_slice`: the cylindrical Laplacian in space-time coordinates.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.1: the principal operator (9.1) and the remainder (9.2), with the
  matrix `K` of (7.6) and the phase transport defect of (7.9).
-/

noncomputable section

namespace NavierStokes.LinearWaveResidual

open HarmonicCalculus Set Filter
open scoped Topology ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The backward-time direction `Vf - ε Vs`, fast time minus `ε` times slow time. -/
noncomputable def timeDirection (ε : ℝ) (Vf Vs : E → E) (x : E) : E :=
  Vf x - ε • Vs x

/-- Differentiation along `timeDirection` splits into its fast and slow parts. -/
theorem along_timeDirection (ε : ℝ) (Vf Vs : E → E) (f : E → ℂ) (x : E) :
    along (timeDirection ε Vf Vs) f x = along Vf f x - (ε : ℂ) * along Vs f x := by
  simp [along, timeDirection, map_sub, map_smul, Complex.real_smul]

/-- Product rule for `along` on real-valued functions. -/
theorem along_mul_real (V : E → E) {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    along V (fun y ↦ f y * g y) x = along V f x * g x + f x * along V g x := by
  simp only [along, fderiv_fun_mul hf hg, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  ring

/-- The real base components, with angular velocity `V=R F`. -/
noncomputable def base (R b F G : E → ℝ) (x : E) : Fin 3 → ℝ :=
  ![b x, R x * F x, G x]

/-- The base flow of `base`, viewed as a complex vector. -/
noncomputable def complexBase (R b F G : E → ℝ) (x : E) : ComplexVector :=
  fun i ↦ (base R b F G x i : ℂ)

/-- Cylindrical bilinear advection, including the derivative of the frame. -/
noncomputable def transport (R : E → ℝ) (Vr Vθ Vz : E → E)
    (u v : E → ComplexVector) (x : E) : ComplexVector := fun i ↦
  u x 0 * along Vr (fun y ↦ v y i) x +
    (u x 1 / (R x : ℂ)) * (along Vθ (fun y ↦ v y i) x + angularGenerator (v x) i) +
    u x 2 * along Vz (fun y ↦ v y i) x

/-- Cylindrical gradient of a complex scalar, with the angular derivative divided by `R`. -/
noncomputable def gradient (R : E → ℝ) (Vr Vθ Vz : E → E)
    (p : E → ℂ) (x : E) : ComplexVector :=
  ![along Vr p x, (R x)⁻¹ • along Vθ p x, along Vz p x]

/-- The linearization of Navier-Stokes around `B` with viscosity `ε`, with every
derivative taken as a Fréchet derivative along the given directions. -/
noncomputable def linearResidual (ε : ℝ) (R : E → ℝ) (Vr Vθ Vz Vt : E → E)
    (B a : E → ComplexVector) (p : E → ℂ) (x : E) : ComplexVector := fun i ↦
  along Vt (fun y ↦ a y i) x + transport R Vr Vθ Vz B a x i +
    transport R Vr Vθ Vz a B x i + gradient R Vr Vθ Vz p x i -
    (ε : ℂ) * cylindricalVectorLaplacian R Vr Vθ Vz a x i

/-- The matrix `K` of (7.6), with its radial coefficients differentiated. -/
noncomputable def shear (R F G : E → ℝ) (Vr : E → E)
    (a : E → ComplexVector) (x : E) : ComplexVector :=
  ![-2 * (F x : ℂ) * a x 1,
    Complex.ofReal (2 * F x + R x * along Vr F x) * a x 0,
    Complex.ofReal (along Vr G x) * a x 0]

/-- The base derivative and radial-flow connection terms outside `K`. -/
noncomputable def baseDerivativeRemainder (R b F G : E → ℝ) (Vr Vz : E → E)
    (a : E → ComplexVector) (x : E) : ComplexVector := fun i ↦
  (![a x 0 * Complex.ofReal (along Vr b x), (b x : ℂ) / (R x : ℂ) * a x 1, 0] i) +
    a x 2 * Complex.ofReal (along Vz (fun y ↦ base R b F G y i) x)

/-- The transport defect of the phase in (7.9): the material derivative of `Φ`
along `Vt` plus the base flow `(b, F, G)`. -/
noncomputable def materialPhaseDefect (_R b F G : E → ℝ) (Vr Vθ Vz Vt : E → E)
    (Φ : E → ℝ) (x : E) : ℝ :=
  along Vt Φ x + b x * along Vr Φ x + F x * along Vθ Φ x + G x * along Vz Φ x

/-- Slow-time derivative and transport by the radial and axial base velocity,
the first group of terms in the remainder (9.2). -/
noncomputable def slowTransport (ε : ℝ) (b G : E → ℝ) (Vs Vr Vz : E → E)
    (a : E → ComplexVector) (x : E) : ComplexVector := fun i ↦
  -(ε : ℂ) * along Vs (fun y ↦ a y i) x +
    (b x : ℂ) * along Vr (fun y ↦ a y i) x +
    (G x : ℂ) * along Vz (fun y ↦ a y i) x

/-- The radial and axial pressure gradient left in the remainder (9.2). -/
noncomputable def strippedPressureGradient (Vr Vz : E → E) (p : E → ℂ)
    (x : E) : ComplexVector := ![along Vr p x, 0, along Vz p x]

/-- The complete viscous braces in (9.2), after removal of phase-square damping. -/
noncomputable def viscousRemainder (R : E → ℝ) (Vr Vθ Vz : E → E) (κ : ℝ)
    (Φ : E → ℝ) (a : E → ComplexVector) (x : E) : ComplexVector := fun i ↦
  along Vr (along Vr (fun y ↦ a y i)) x + (R x)⁻¹ • along Vr (fun y ↦ a y i) x +
    along Vz (along Vz (fun y ↦ a y i)) x +
    ((R x) ^ 2)⁻¹ • angularGenerator (angularGenerator (a x)) i +
    2 * phaseFactor κ *
      (Complex.ofReal (phaseNormal R Vr Vθ Vz Φ x 0) * along Vr (fun y ↦ a y i) x +
        Complex.ofReal (phaseNormal R Vr Vθ Vz Φ x 2) * along Vz (fun y ↦ a y i) x) +
    phaseFactor κ * Complex.ofReal
      (along Vr (fun y ↦ phaseNormal R Vr Vθ Vz Φ y 0) x +
        phaseNormal R Vr Vθ Vz Φ x 0 / R x +
        along Vz (fun y ↦ phaseNormal R Vr Vθ Vz Φ y 2) x) * a x i +
    2 * phaseFactor κ * Complex.ofReal (phaseNormal R Vr Vθ Vz Φ x 1 / R x) *
      angularGenerator (a x) i

/-- The principal operator (9.1): fast transport, `K`, phase-square damping and
the phase pressure gradient. -/
noncomputable def principal (ε κ : ℝ) (R F G : E → ℝ) (Vr Vθ Vz Vf : E → E)
    (Φ : E → ℝ) (a : E → ComplexVector) (p : E → ℂ) (x : E) : ComplexVector := fun i ↦
  along Vf (fun y ↦ a y i) x + shear R F G Vr a x i +
    Complex.ofReal (ε * κ ^ 2 * ‖phaseNormal R Vr Vθ Vz Φ x‖ ^ 2) * a x i +
    phaseFactor κ * Complex.ofReal (phaseNormal R Vr Vθ Vz Φ x i) * p x

/-- The remainder (9.2) of the linear residual after removal of the principal operator. -/
noncomputable def remainder (ε κ : ℝ) (R b F G : E → ℝ) (Vr Vθ Vz Vf Vs : E → E)
    (Φ : E → ℝ) (a : E → ComplexVector) (p : E → ℂ) (x : E) : ComplexVector := fun i ↦
  slowTransport ε b G Vs Vr Vz a x i +
    phaseFactor κ * Complex.ofReal
      (materialPhaseDefect R b F G Vr Vθ Vz (timeDirection ε Vf Vs) Φ x) * a x i +
    baseDerivativeRemainder R b F G Vr Vz a x i + strippedPressureGradient Vr Vz p x i -
    (ε : ℂ) * viscousRemainder R Vr Vθ Vz κ Φ a x i

/-- The gradient of `e^{iκΦ} p` splits into the phase pressure gradient and the
gradient of `p`, when `p` has no angular derivative. -/
theorem gradient_mode (R : E → ℝ) (Vr Vθ Vz : E → E) (κ : ℝ)
    {Φ : E → ℝ} {p : E → ℂ} {x : E}
    (hΦ : DifferentiableAt ℝ Φ x) (hp : DifferentiableAt ℝ p x)
    (hpθ : along Vθ p x = 0) :
    gradient R Vr Vθ Vz (mode κ Φ p) x = fun i ↦
      (strippedPressureGradient Vr Vz p x i +
        phaseFactor κ * Complex.ofReal (phaseNormal R Vr Vθ Vz Φ x i) * p x) * carrier κ Φ x := by
  ext i
  fin_cases i <;>
    simp [gradient, strippedPressureGradient, phaseNormal, along_mode _ κ hΦ hp,
      hpθ, Complex.real_smul, div_eq_mul_inv]
  all_goals ring

/-- The two linear advection terms produce `K` and exactly the displayed
base-derivative and radial-flow connection terms. -/
theorem linearAdvection_mode (R b F G : E → ℝ) (Vr Vθ Vz : E → E) (κ : ℝ)
    {Φ : E → ℝ} {a : E → ComplexVector} {x : E}
    (hR : DifferentiableAt ℝ R x) (hF : DifferentiableAt ℝ F x)
    (hRx : R x ≠ 0) (hDr : along Vr R x = 1)
    (hBθ : ∀ i, along Vθ (fun y ↦ base R b F G y i) x = 0)
    (hΦ : DifferentiableAt ℝ Φ x)
    (ha : ∀ i, DifferentiableAt ℝ (fun y ↦ a y i) x)
    (haθ : ∀ i, along Vθ (fun y ↦ a y i) x = 0) :
    (fun i ↦ transport R Vr Vθ Vz (complexBase R b F G) (vectorMode κ Φ a) x i +
      transport R Vr Vθ Vz (vectorMode κ Φ a) (complexBase R b F G) x i) = fun i ↦
      ((b x : ℂ) * along Vr (fun y ↦ a y i) x +
        (G x : ℂ) * along Vz (fun y ↦ a y i) x + shear R F G Vr a x i +
        baseDerivativeRemainder R b F G Vr Vz a x i +
        phaseFactor κ * Complex.ofReal
          (b x * along Vr Φ x + F x * along Vθ Φ x + G x * along Vz Φ x) * a x i) *
        carrier κ Φ x := by
  have hmode (V : E → E) (i : Fin 3) :
      along V (fun y ↦ vectorMode κ Φ a y i) x =
        (along V (fun y ↦ a y i) x +
          phaseFactor κ * Complex.ofReal (along V Φ x) * a x i) * carrier κ Φ x :=
    along_mode V κ hΦ (ha i)
  have hbase (V : E → E) (i : Fin 3) :
      along V (fun y ↦ complexBase R b F G y i) x =
        Complex.ofReal (along V (fun y ↦ base R b F G y i) x) :=
    along_ofReal V _ x
  have hrad : along Vr (fun y ↦ R y * F y) x = F x + R x * along Vr F x := by
    rw [along_mul_real Vr hR hF, hDr, one_mul]
  have hrC : (R x : ℂ) ≠ 0 := by exact_mod_cast hRx
  ext i
  fin_cases i <;>
    simp only [transport, hmode, hbase, haθ, hBθ, Complex.ofReal_zero,
      zero_add] <;>
    simp [complexBase, base, vectorMode, mode, shear, baseDerivativeRemainder,
      angularGenerator, Complex.ofReal_add, Complex.ofReal_mul, hrad] <;>
    field_simp [hrC] <;> ring

/-- The scalar and frame Laplacian identities assembled into the viscous
braces of (9.2), with the phase-square term separated. -/
private theorem vectorLaplacian_mode_split {U : Set E} (R : E → ℝ)
    {Vr Vθ Vz : E → E} (κ : ℝ) {Φ : E → ℝ} {a : E → ComplexVector} {pθ : ℝ} {x : E}
    (hU : IsOpen U) (hr : ContDiffOn ℝ ∞ Vr U) (hθ : ContDiffOn ℝ ∞ Vθ U)
    (hz : ContDiffOn ℝ ∞ Vz U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ a y i) U)
    (haθ : ∀ i, EqOn (along Vθ (fun y ↦ a y i)) (fun _ ↦ 0) U)
    (hΦθ : EqOn (along Vθ Φ) (fun _ ↦ pθ) U) (hx : x ∈ U) :
    cylindricalVectorLaplacian R Vr Vθ Vz (vectorMode κ Φ a) x = fun i ↦
      (viscousRemainder R Vr Vθ Vz κ Φ a x i -
        (κ : ℂ) ^ 2 * Complex.ofReal (‖phaseNormal R Vr Vθ Vz Φ x‖ ^ 2) * a x i) *
        carrier κ Φ x := by
  rw [cylindricalVectorLaplacian_vectorMode R κ hU hr hθ hz hΦ ha hx,
    cylindricalVectorLaplacian_angular_independent R Vr Vθ Vz hU haθ hx,
    cylindricalLaplacian_phase R Vr Vθ Vz hU hΦθ hx]
  ext i
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, phaseCross, haθ i hx,
    mul_zero, add_zero, Fin.isValue, phaseNormal, Matrix.cons_val_zero, Matrix.cons_val,
    Complex.ofReal_add, Complex.ofReal_div, Matrix.cons_val_one, viscousRemainder,
    mul_eq_mul_right_iff]
  left
  ring

/-- The identity (9.2) for the amplitude supplied to the linear
operator. The principal and remainder are both explicitly defined above. -/
theorem linearResidual_mode_split {U : Set E} (ε κ : ℝ) (R b F G : E → ℝ)
    {Vr Vθ Vz : E → E} (Vf Vs : E → E) {Φ : E → ℝ} {a : E → ComplexVector}
    {p : E → ℂ} {pθ : ℝ} {x : E}
    (hU : IsOpen U) (hr : ContDiffOn ℝ ∞ Vr U) (hθ : ContDiffOn ℝ ∞ Vθ U)
    (hz : ContDiffOn ℝ ∞ Vz U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ a y i) U)
    (hR : DifferentiableAt ℝ R x) (hF : DifferentiableAt ℝ F x)
    (hRx : R x ≠ 0) (hDr : along Vr R x = 1)
    (hBθ : ∀ i, along Vθ (fun y ↦ base R b F G y i) x = 0)
    (haθ : ∀ i, EqOn (along Vθ (fun y ↦ a y i)) (fun _ ↦ 0) U)
    (hΦθ : EqOn (along Vθ Φ) (fun _ ↦ pθ) U)
    (hp : DifferentiableAt ℝ p x) (hpθ : along Vθ p x = 0) (hx : x ∈ U) :
    linearResidual ε R Vr Vθ Vz (timeDirection ε Vf Vs) (complexBase R b F G)
      (vectorMode κ Φ a) (mode κ Φ p) x = fun i ↦
      (principal ε κ R F G Vr Vθ Vz Vf Φ a p x i +
        remainder ε κ R b F G Vr Vθ Vz Vf Vs Φ a p x i) * carrier κ Φ x := by
  have dΦ := (hΦ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have da i := ((ha i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hadv := linearAdvection_mode R b F G Vr Vθ Vz κ hR hF hRx hDr hBθ dΦ da
    (fun i ↦ haθ i hx)
  have hlap := vectorLaplacian_mode_split R κ hU hr hθ hz hΦ ha haθ hΦθ hx
  have hg := gradient_mode R Vr Vθ Vz κ dΦ hp hpθ
  ext i
  have hadvi := congrFun hadv i
  have hlapi := congrFun hlap i
  have hgi := congrFun hg i
  unfold linearResidual
  rw [show along (timeDirection ε Vf Vs) (fun y ↦ vectorMode κ Φ a y i) x =
      (along (timeDirection ε Vf Vs) (fun y ↦ a y i) x +
        phaseFactor κ * Complex.ofReal (along (timeDirection ε Vf Vs) Φ x) * a x i) *
          carrier κ Φ x from along_mode _ κ dΦ (da i)]
  rw [add_assoc _ (transport R Vr Vθ Vz (complexBase R b F G) (vectorMode κ Φ a) x i)
    (transport R Vr Vθ Vz (vectorMode κ Φ a) (complexBase R b F G) x i)]
  rw [hadvi, hlapi, hgi]
  simp only [principal, remainder, slowTransport, materialPhaseDefect, along_timeDirection,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-! ## Slot phase -/

/-- The material defect used in the residual is the backward-time
material derivative already computed in `PhaseCalculus`. -/
private theorem materialPhaseDefect_slot (ε p pz x₀ : ℝ) (b F G : PhaseCalculus.Slow → ℝ)
    (q : PhaseCalculus.Slot) (hR : q.1.1 ≠ 0) :
    materialPhaseDefect (fun y : PhaseCalculus.Slot ↦ y.1.1)
      (fun y ↦ b y.1) (fun y ↦ F y.1) (fun y ↦ G y.1)
      (fun _ ↦ PhaseCalculus.eR) (fun _ ↦ PhaseCalculus.eTheta)
      (fun _ ↦ ε • PhaseCalculus.eZ)
      (timeDirection ε (fun _ ↦ PhaseCalculus.eV) (fun _ ↦ PhaseCalculus.eT))
      (PhaseCalculus.phase ε p pz x₀ F G) q =
      PhaseCalculus.backwardMaterialOp ε b F G (PhaseCalculus.phase ε p pz x₀ F G) q := by
  unfold materialPhaseDefect PhaseCalculus.backwardMaterialOp PhaseCalculus.signedMaterialOp
  simp only [along, timeDirection, map_sub, map_smul, smul_eq_mul, PhaseCalculus.baseV]
  field_simp [hR] ; ring

/-- Explicit formula for the phase material defect, including the sign of
the slow-time term. No estimate for this term is assumed. -/
theorem materialPhaseDefect_slot_formula (ε p pz x₀ : ℝ)
    (b F G : PhaseCalculus.Slow → ℝ) (q : PhaseCalculus.Slot)
    (hε : ε ≠ 0) (hR : 0 < q.1.1)
    (hF : DifferentiableAt ℝ F q.1) (hG : DifferentiableAt ℝ G q.1) :
    materialPhaseDefect (fun y : PhaseCalculus.Slot ↦ y.1.1)
      (fun y ↦ b y.1) (fun y ↦ F y.1) (fun y ↦ G y.1)
      (fun _ ↦ PhaseCalculus.eR) (fun _ ↦ PhaseCalculus.eTheta)
      (fun _ ↦ ε • PhaseCalculus.eZ)
      (timeDirection ε (fun _ ↦ PhaseCalculus.eV) (fun _ ↦ PhaseCalculus.eT))
      (PhaseCalculus.phase ε p pz x₀ F G) q =
      b q.1 * x₀ - q.2.2 *
        (b q.1 * (p * PhaseCalculus.slowR F q.1 + pz * PhaseCalculus.slowR G q.1) -
          ε * (p * PhaseCalculus.slowT F q.1 + pz * PhaseCalculus.slowT G q.1) +
          ε * G q.1 * (p * PhaseCalculus.slowZ F q.1 + pz * PhaseCalculus.slowZ G q.1)) := by
  rw [materialPhaseDefect_slot ε p pz x₀ b F G q (ne_of_gt hR)]
  exact PhaseCalculus.backwardMaterialOp_phase ε p pz x₀ b F G q hε hR hF hG

/-! ## Real-linear transfer of the complex calculation -/

section LinearMaps

variable {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- A continuous linear map commutes with `along`. -/
theorem along_map (L : F₁ →L[ℝ] F₂) (V : E → E) {f : E → F₁} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    along V (fun y ↦ L (f y)) x = L (along V f x) := by
  have hd := (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  dsimp only [Function.comp_def] at hd
  unfold along
  rw [hd]
  rfl

/-- The cylindrical divergence commutes with a real-linear map of the components. -/
theorem cylindricalDivergence_map (L : ℂ →L[ℝ] ℂ) (R : E → ℝ) (Vr Vθ Vz : E → E)
    {v : E → ComplexVector} {x : E} (hv : ∀ i, DifferentiableAt ℝ (fun y ↦ v y i) x) :
    cylindricalDivergence R Vr Vθ Vz (fun y i ↦ L (v y i)) x =
      L (cylindricalDivergence R Vr Vθ Vz v x) := by
  simp only [cylindricalDivergence, along_map L _ (hv _), map_add, map_smul]

/-- A continuous linear map commutes with the second derivative `along V (along V ·)`. -/
private theorem along_along_map (L : F₁ →L[ℝ] F₂) {U : Set E} {V : E → E}
    {f : E → F₁} {x : E} (hU : IsOpen U) (hV : ContDiffOn ℝ ∞ V U)
    (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    along V (along V (fun y ↦ L (f y))) x = L (along V (along V f) x) := by
  have he : EqOn (along V (fun y ↦ L (f y))) (fun y ↦ L (along V f y)) U := by
    intro y hy
    exact along_map L V ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
  rw [along_congr hU he hx]
  exact along_map L V
    (((contDiffOn_along hU hV hf).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))

/-- A continuous linear map commutes with the cylindrical Laplacian. -/
private theorem cylindricalLaplacian_map (L : F₁ →L[ℝ] F₂) {U : Set E} (R : E → ℝ)
    {Vr Vθ Vz : E → E} {f : E → F₁} {x : E} (hU : IsOpen U)
    (hr : ContDiffOn ℝ ∞ Vr U) (hθ : ContDiffOn ℝ ∞ Vθ U)
    (hz : ContDiffOn ℝ ∞ Vz U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    cylindricalLaplacian R Vr Vθ Vz (fun y ↦ L (f y)) x =
      L (cylindricalLaplacian R Vr Vθ Vz f x) := by
  simp only [cylindricalLaplacian, along_along_map L hU hr hf hx,
    along_along_map L hU hθ hf hx, along_along_map L hU hz hf hx,
    along_map L Vr ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)),
    map_add, map_smul]

end LinearMaps

/-- A real vector field viewed as a complex one. -/
noncomputable def realLift (a : E → Fin 3 → ℝ) (x : E) : ComplexVector := fun i ↦ (a x i : ℂ)

/-- The real angular generator `(a₀, a₁, a₂) ↦ (-a₁, a₀, 0)`. -/
noncomputable def realAngularGenerator (a : Fin 3 → ℝ) : Fin 3 → ℝ := ![-a 1, a 0, 0]

/-- Real cylindrical bilinear advection, including the derivative of the frame. -/
noncomputable def realTransport (R : E → ℝ) (Vr Vθ Vz : E → E)
    (u v : E → Fin 3 → ℝ) (x : E) : Fin 3 → ℝ := fun i ↦
  u x 0 * along Vr (fun y ↦ v y i) x +
    (u x 1 / R x) * (along Vθ (fun y ↦ v y i) x + realAngularGenerator (v x) i) +
    u x 2 * along Vz (fun y ↦ v y i) x

/-- The real vector Laplacian in the cylindrical frame. -/
noncomputable def realFrameLaplacian (R : E → ℝ) (Vr Vθ Vz : E → E)
    (a : E → Fin 3 → ℝ) (x : E) : Fin 3 → ℝ := fun i ↦
  cylindricalLaplacian R Vr Vθ Vz (fun y ↦ a y i) x + ((R x) ^ 2)⁻¹ *
    (2 * realAngularGenerator (fun j ↦ along Vθ (fun y ↦ a y j) x) i +
      realAngularGenerator (realAngularGenerator (a x)) i)

/-- Real component form of the same differential linearization. -/
noncomputable def realComponentLinearResidual (ε : ℝ) (R : E → ℝ) (Vr Vθ Vz Vt : E → E)
    (B a : E → Fin 3 → ℝ) (p : E → ℝ) (x : E) : Fin 3 → ℝ := fun i ↦
  along Vt (fun y ↦ a y i) x + realTransport R Vr Vθ Vz B a x i +
    realTransport R Vr Vθ Vz a B x i +
    (![along Vr p x, (R x)⁻¹ * along Vθ p x, along Vz p x] i) -
    ε * realFrameLaplacian R Vr Vθ Vz a x i

/-- A real-linear map from `ℂ` pulls out real scalars on the left. -/
private theorem map_ofReal_mul (L : ℂ →L[ℝ] ℝ) (r : ℝ) (z : ℂ) :
    L ((r : ℂ) * z) = r * L z := by
  change L (r • z) = _
  rw [map_smul]
  rfl

/-- A real-linear map from `ℂ` pulls out real scalars on the right. -/
private theorem map_mul_ofReal (L : ℂ →L[ℝ] ℝ) (r : ℝ) (z : ℂ) :
    L (z * (r : ℂ)) = L z * r := by
  rw [mul_comm, map_ofReal_mul]
  ring

/-- A real-linear map from `ℂ` commutes with division by a real scalar. -/
private theorem map_div_ofReal (L : ℂ →L[ℝ] ℝ) (r : ℝ) (z : ℂ) :
    L (z / (r : ℂ)) = L z / r := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, map_mul_ofReal, div_eq_mul_inv]

/-- A real-linear map from `ℂ` commutes with doubling. -/
private theorem map_two_mul (L : ℂ →L[ℝ] ℝ) (z : ℂ) : L (2 * z) = 2 * L z :=
  map_ofReal_mul L 2 z

/-- The complex linearization transfers through any real continuous linear
functional, in particular real and imaginary parts, because its base is real. -/
theorem realMap_linearResidual {U : Set E} (L : ℂ →L[ℝ] ℝ) (ε : ℝ) (R : E → ℝ)
    {Vr Vθ Vz : E → E} (Vt : E → E) {B : E → Fin 3 → ℝ}
    {a : E → ComplexVector} {p : E → ℂ} {x : E}
    (hU : IsOpen U) (hr : ContDiffOn ℝ ∞ Vr U) (hθ : ContDiffOn ℝ ∞ Vθ U)
    (hz : ContDiffOn ℝ ∞ Vz U) (ha : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ a y i) U)
    (hp : DifferentiableAt ℝ p x) (hx : x ∈ U) :
    (fun i ↦ L (linearResidual ε R Vr Vθ Vz Vt (realLift B) a p x i)) =
      realComponentLinearResidual ε R Vr Vθ Vz Vt B
        (fun y i ↦ L (a y i)) (fun y ↦ L (p y)) x := by
  have da i := ((ha i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hD (V : E → E) (i : Fin 3) := along_map L V (da i)
  have hDB (V : E → E) (i : Fin 3) := along_ofReal V (fun y ↦ B y i) x
  have hLap i := cylindricalLaplacian_map L R hU hr hθ hz (ha i) hx
  ext i
  fin_cases i <;>
    simp [linearResidual, realComponentLinearResidual, transport, realTransport, realLift,
      gradient, cylindricalVectorLaplacian, realFrameLaplacian, angularGenerator,
      realAngularGenerator, hD, hDB, hLap, along_map L _ hp,
      ← Complex.ofReal_div, map_ofReal_mul, map_mul_ofReal, map_add,
      map_sub, map_neg, Complex.real_smul] <;>
    simp only [← Complex.ofReal_neg, ← Complex.ofReal_add, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv, map_ofReal_mul, map_mul_ofReal, map_div_ofReal, map_two_mul,
      true_or] <;> ring

/-! ## The Cartesian and cylindrical linearizations -/

open ProblemStatement

/-- The constant space-time direction of the `i`-th space coordinate. -/
noncomputable def spaceDirection (i : Fin 3) (_ : SpaceTime) : SpaceTime :=
  (0, coordinateVector i)

/-- The constant space-time direction of physical time. -/
noncomputable def physicalTimeDirection (_ : SpaceTime) : SpaceTime := (1, 0)

/-- The first space coordinate, used as the radius of the cylindrical chart. -/
noncomputable def coordinateRadius (x : SpaceTime) : ℝ := x.2 0

section Slices

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Differentiation along a space direction is the coordinate derivative of the time slice. -/
theorem along_space_slice {f : SpaceTime → W} {t : ℝ} {q : ℝ^3}
    (hf : DifferentiableAt ℝ f (t, q)) (i : Fin 3) :
    along (spaceDirection i) f (t, q) = ∂[i] (fun y ↦ f (t, y)) q := by
  have hd := (hf.hasFDerivAt.comp q (hasFDerivAt_prodMk_right t q)).fderiv
  dsimp only [Function.comp_def] at hd
  dsimp only [partialDeriv_eq_fderiv_coordinateVector]
  unfold along spaceDirection
  rw [hd]
  rfl

/-- Differentiation along the time direction is the time derivative at fixed position. -/
theorem along_time_slice {f : SpaceTime → W} {t : ℝ} {q : ℝ^3}
    (hf : DifferentiableAt ℝ f (t, q)) :
    along physicalTimeDirection f (t, q) = fderiv ℝ (fun s ↦ f (s, q)) t 1 := by
  have hd := (hf.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t q)).fderiv
  dsimp only [Function.comp_def] at hd
  unfold along physicalTimeDirection
  rw [hd]
  rfl

/-- Second derivative along a space direction is the second coordinate derivative of the time slice.
-/
private theorem along_space_space_slice {U : Set SpaceTime} {f : SpaceTime → W} {t : ℝ} {q : ℝ^3}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : (t, q) ∈ U) (i : Fin 3) :
    along (spaceDirection i) (along (spaceDirection i) f) (t, q) =
      ∂[i] ∂[i] (fun y ↦ f (t, y)) q := by
  have hd := contDiffOn_along hU (show ContDiffOn ℝ ∞ (spaceDirection i) U from contDiffOn_const) hf
  rw [along_space_slice ((hd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
  refine (Filter.EventuallyEq.partialDeriv ?_ i).eq_of_nhds
  have hn : {y : ℝ^3 | (t, y) ∈ U} ∈ 𝓝 q :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU.mem_nhds hx)
  filter_upwards [hn] with y hy
  exact along_space_slice ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)) i

/-- The cylindrical Laplacian in space-time coordinates is the scalar Laplacian of the time slice.
-/
theorem laplacian_space_slice {U : Set SpaceTime} {f : SpaceTime → W} {t : ℝ} {q : ℝ^3}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : (t, q) ∈ U) :
    cylindricalLaplacian coordinateRadius (spaceDirection 0) (spaceDirection 1) (spaceDirection 2)
      f (t, q) = PDE.CoordinateSystems.cylindricalLaplacian (fun y ↦ f (t, y)) q := by
  unfold cylindricalLaplacian PDE.CoordinateSystems.cylindricalLaplacian coordinateRadius
  rw [along_space_space_slice hU hf hx 0, along_space_space_slice hU hf hx 1,
    along_space_space_slice hU hf hx 2,
    along_space_slice ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) 0]

end Slices

end NavierStokes.LinearWaveResidual
