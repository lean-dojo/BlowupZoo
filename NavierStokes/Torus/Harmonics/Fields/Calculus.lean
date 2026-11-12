/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Torus.Charts.PhaseCalculus
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Differential calculus of a single harmonic

Directional operators are evaluations of the Fréchet derivative along direction fields that may
vary with the point, so iterated operators include the derivatives of the fields. For a harmonic
`a e^{iκΦ}` with `κ = k m`, each derivative falls either on the coefficient or on the phase, and
the phase contributes `iκ` times the phase normal `∇* Φ = (D_r Φ, R⁻¹ ∂_θ Φ, D_z Φ)` of
Section 7.1. The cylindrical formulas use the unscaled angular direction and display the factors
`R⁻¹` and `R⁻²`. The divergence of a vector harmonic gives the leading incompressibility
condition `∇* Φ · a = 0` up to the stripped divergence (`longitudinal_identity`).

## Main definitions

* `along`: the derivative along a direction field.
* `mode`, `vectorMode`: a scalar and a vector harmonic `a e^{iκΦ}`.
* `phaseNormal`: the phase normal `∇* Φ`.
* `cylindricalLaplacian`, `cylindricalVectorLaplacian`, `cylindricalDivergence`: the cylindrical
  operators.

## Main results

* `along_mode`, `along_along_mode_at`: the first and second product formulas for a harmonic.
* `cylindricalLaplacian_mode_at`, `cylindricalVectorLaplacian_mode_at`: the Laplacians of a
  harmonic at a point where its inputs are smooth; `cylindricalVectorLaplacian_vectorMode` is
  the vector form on an open set.
* `longitudinal_identity`: divergence-free harmonics satisfy `∇* Φ · a = 0` up to the stripped
  divergence.
-/

public section

noncomputable section

namespace NavierStokes.HarmonicCalculus

open Set Filter
open scoped Topology ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative `V(x) · ∇f(x)` along a direction field that may vary with the point. -/
noncomputable def along (V : E → E) (f : E → F) (x : E) : F :=
  fderiv ℝ f x (V x)

/-- Derivatives of smooth functions along smooth fields are smooth. -/
theorem contDiffOn_along {U : Set E} {V : E → E} {f : E → F}
    (hU : IsOpen U) (hV : ContDiffOn ℝ ∞ V U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (along V f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply hV

/-- The derivative of a function smooth at a point along a field smooth there is smooth there. -/
theorem contDiffAt_along {V : E → E} {f : E → F} {x : E}
    (hV : ContDiffAt ℝ ∞ V x) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (along V f) x :=
  (hf.fderiv_right (by simp)).clm_apply hV

/-- A function smooth at a point is differentiable on a neighborhood of it. -/
theorem eventually_differentiableAt {f : E → F} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  have h1 : ContDiffAt ℝ 1 f x := hf.of_le (by simp)
  exact (h1.eventually (by simp)).mono (fun _ hy ↦ hy.differentiableAt (by norm_num))

/-- The derivative along `V` at `x` depends only on the germ at `x`. -/
private theorem along_congr_of_eventuallyEq {V : E → E} {f g : E → F} {x : E} (hfg : f =ᶠ[𝓝 x] g) :
    along V f x = along V g x :=
  congrArg (fun L : E →L[ℝ] F ↦ L (V x)) hfg.fderiv_eq

/-- The derivative along `V` at a point of an open set depends only on the values on the set. -/
theorem along_congr {U : Set E} {V : E → E} {f g : E → F} {x : E}
    (hU : IsOpen U) (hfg : EqOn f g U) (hx : x ∈ U) :
    along V f x = along V g x := by
  have he : f =ᶠ[𝓝 x] g := eventually_of_mem (hU.mem_nhds hx) hfg
  exact along_congr_of_eventuallyEq he

/-- The derivative along `V` is additive. -/
theorem along_add (V : E → E) {f g : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    along V (fun y ↦ f y + g y) x = along V f x + along V g x := by
  simp only [along, fderiv_fun_add hf hg, _root_.add_apply]

/-- The Leibniz rule along `V`. -/
theorem along_mul (V : E → E) {f g : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    along V (fun y ↦ f y * g y) x = along V f x * g x + f x * along V g x := by
  simp only [along, fderiv_fun_mul hf hg, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]
  ring

/-- Constants factor out of the derivative along `V`. -/
theorem along_const_mul (V : E → E) (c : ℂ) {f : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) :
    along V (fun y ↦ c * f y) x = c * along V f x := by
  simp only [along, fderiv_const_mul hf c, _root_.smul_apply, smul_eq_mul]

/-- The derivative along `V` commutes with the inclusion of `ℝ` in `ℂ`. Where `f` is not
differentiable, neither is its inclusion (the real part recovers `f`), and both sides vanish. -/
theorem along_ofReal (V : E → E) (f : E → ℝ) (x : E) :
    along V (fun y ↦ (f y : ℂ)) x = Complex.ofReal (along V f x) := by
  by_cases hf : DifferentiableAt ℝ f x
  · have hd := Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
    dsimp only [Function.comp_def] at hd
    change fderiv ℝ (fun y ↦ Complex.ofRealCLM (f y)) x (V x) = _
    rw [hd.fderiv]
    rfl
  · have hc : ¬DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) x := fun h ↦ hf <|
      (Complex.reCLM.differentiableAt.comp x h).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp)
    simp only [along, fderiv_zero_of_not_differentiableAt hf,
      fderiv_zero_of_not_differentiableAt hc, zero_apply,
      Complex.ofReal_zero]

/-- The imaginary frequency `i κ`. -/
noncomputable def phaseFactor (κ : ℝ) : ℂ := (κ : ℂ) * Complex.I

/-- The square of `iκ` is `-κ²`. -/
private theorem phaseFactor_sq (κ : ℝ) : phaseFactor κ ^ 2 = -(κ : ℂ) ^ 2 := by
  simp [phaseFactor, mul_pow, Complex.I_sq]

/-- The carrier `e^{iκΦ}`. With `κ = k m` it is the harmonic `e^{ikmΦ}` of Section 7.1. -/
noncomputable def carrier (κ : ℝ) (Φ : E → ℝ) (x : E) : ℂ :=
  Complex.exp (phaseFactor κ * (Φ x : ℂ))

/-- The carrier of a differentiable phase is differentiable. -/
theorem differentiableAt_carrier (κ : ℝ) {Φ : E → ℝ} {x : E}
    (hΦ : DifferentiableAt ℝ Φ x) : DifferentiableAt ℝ (carrier κ Φ) x := by
  exact ((Complex.ofRealCLM.hasFDerivAt.comp x hΦ.hasFDerivAt).const_mul
    (phaseFactor κ)).cexp.differentiableAt

/-- A coefficient multiplied by one complex harmonic `e^{iκΦ}`. -/
noncomputable def mode (κ : ℝ) (Φ : E → ℝ) (a : E → ℂ) (x : E) : ℂ :=
  a x * carrier κ Φ x

/-- A smooth coefficient times a smooth carrier is smooth. -/
theorem contDiffOn_mode {U : Set E} (κ : ℝ) {Φ : E → ℝ} {a : E → ℂ}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (ha : ContDiffOn ℝ ∞ a U) :
    ContDiffOn ℝ ∞ (mode κ Φ a) U :=
  ha.mul (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hΦ)).cexp

/-- First product formula, with the phase derivative and the coefficient
derivative separated. The carrier contributes `iκ (V · ∇Φ) e^{iκΦ}`. -/
theorem along_mode (V : E → E) (κ : ℝ) {Φ : E → ℝ} {a : E → ℂ} {x : E}
    (hΦ : DifferentiableAt ℝ Φ x) (ha : DifferentiableAt ℝ a x) :
    along V (mode κ Φ a) x =
      (along V a x + phaseFactor κ * Complex.ofReal (along V Φ x) * a x) *
        carrier κ Φ x := by
  have hd := ((Complex.ofRealCLM.hasFDerivAt.comp x hΦ.hasFDerivAt).const_mul
    (phaseFactor κ)).cexp
  dsimp only [Function.comp_def] at hd
  have hc : along V (carrier κ Φ) x =
      phaseFactor κ * Complex.ofReal (along V Φ x) * carrier κ Φ x := by
    change fderiv ℝ (fun y ↦ Complex.exp (phaseFactor κ * Complex.ofRealCLM (Φ y))) x
        (V x) = _
    rw [hd.fderiv]
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, carrier, along]
    ring
  unfold mode
  rw [along_mul V ha (differentiableAt_carrier κ hΦ), hc]
  ring

/-! ## Cylindrical scalar operators -/

/-- The scalar cylindrical Laplacian, also valid on prescribed graph
directions. `Vθ` is the unscaled angular direction. -/
noncomputable def cylindricalLaplacian (R : E → ℝ) (Vr Vθ Vz : E → E)
    (f : E → F) (x : E) : F :=
  along Vr (along Vr f) x + (R x)⁻¹ • along Vr f x +
    ((R x) ^ 2)⁻¹ • along Vθ (along Vθ f) x + along Vz (along Vz f) x

/-- The phase gradient `∇* Φ = (D_r Φ, R⁻¹ ∂_θ Φ, D_z Φ)` in the orthonormal cylindrical frame. -/
noncomputable def phaseNormal (R : E → ℝ) (Vr Vθ Vz : E → E)
    (Φ : E → ℝ) (x : E) : ℝ^3 :=
  !₂[along Vr Φ x, along Vθ Φ x / R x, along Vz Φ x]

/-- The phase-square coefficient before rewriting it as a normal norm. -/
noncomputable def phaseSquare (R : E → ℝ) (Vr Vθ Vz : E → E)
    (Φ : E → ℝ) (x : E) : ℝ :=
  (along Vr Φ x) ^ 2 + ((R x) ^ 2)⁻¹ * (along Vθ Φ x) ^ 2 +
    (along Vz Φ x) ^ 2

/-- The phase square is the squared length of the phase normal. -/
private theorem phaseSquare_eq_norm_sq (R : E → ℝ) (Vr Vθ Vz : E → E)
    (Φ : E → ℝ) (x : E) :
    phaseSquare R Vr Vθ Vz Φ x = ‖phaseNormal R Vr Vθ Vz Φ x‖ ^ 2 := by
  rw [PhaseCalculus.vec3_norm_sq]
  simp [phaseSquare, phaseNormal, div_eq_mul_inv]
  ring

/-- The phase/coefficient cross term in the scalar Laplacian. -/
noncomputable def phaseCross (R : E → ℝ) (Vr Vθ Vz : E → E)
    (Φ : E → ℝ) (a : E → ℂ) (x : E) : ℂ :=
  Complex.ofReal (along Vr Φ x) * along Vr a x +
    Complex.ofReal (((R x) ^ 2)⁻¹) * Complex.ofReal (along Vθ Φ x) * along Vθ a x +
    Complex.ofReal (along Vz Φ x) * along Vz a x

/-- The second product formula: the second derivative of a harmonic along one field. The field
sits inside `along`, so its derivative enters both the coefficient and the phase terms and no
constancy is assumed. -/
private theorem along_along_mode_at {V : E → E} (κ : ℝ) {Φ : E → ℝ} {a : E → ℂ} {x : E}
    (hV : ContDiffAt ℝ ∞ V x) (hΦ : ContDiffAt ℝ ∞ Φ x) (ha : ContDiffAt ℝ ∞ a x) :
    along V (along V (mode κ Φ a)) x =
      (along V (along V a) x +
        2 * phaseFactor κ * Complex.ofReal (along V Φ x) * along V a x +
        (phaseFactor κ * Complex.ofReal (along V (along V Φ) x) -
          (κ : ℂ) ^ 2 * Complex.ofReal (along V Φ x) ^ 2) * a x) * carrier κ Φ x := by
  let b : E → ℂ := fun y ↦
    along V a y + phaseFactor κ * Complex.ofReal (along V Φ y) * a y
  have hDa := contDiffAt_along hV ha
  have hDΦ := contDiffAt_along hV hΦ
  have hDc : ContDiffAt ℝ ∞ (fun y ↦ Complex.ofReal (along V Φ y)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hDΦ
  have hb : ContDiffAt ℝ ∞ b x := hDa.add ((contDiffAt_const.mul hDc).mul ha)
  have hfirst : along V (mode κ Φ a) =ᶠ[𝓝 x] mode κ Φ b := by
    filter_upwards [eventually_differentiableAt hΦ, eventually_differentiableAt ha] with y hpy hay
    exact along_mode V κ hpy hay
  have da := ha.differentiableAt (by simp)
  have dDa := hDa.differentiableAt (by simp)
  have dΦ := hΦ.differentiableAt (by simp)
  have dDc := hDc.differentiableAt (by simp)
  have db := hb.differentiableAt (by simp)
  rw [along_congr_of_eventuallyEq (V := V) hfirst, along_mode V κ dΦ db]
  have hDb : along V b x = along V (along V a) x +
      phaseFactor κ * Complex.ofReal (along V (along V Φ) x) * a x +
      phaseFactor κ * Complex.ofReal (along V Φ x) * along V a x := by
    dsimp only [b]
    rw [along_add V dDa ((differentiableAt_const _).fun_mul dDc |>.fun_mul da),
      along_mul V ((differentiableAt_const _).fun_mul dDc) da,
      along_const_mul V (phaseFactor κ) dDc, along_ofReal V]
    ring
  rw [hDb]
  dsimp only [b]
  have hs := phaseFactor_sq κ
  ring_nf at hs ⊢
  rw [hs]
  ring

/-- The scalar cylindrical Laplacian of a harmonic splits into the coefficient Laplacian,
the phase/coefficient cross term, the phase divergence, and `-κ² ‖∇* Φ‖²`. Each second
derivative is the second product formula `along_along_mode_at` along one field. -/
private theorem cylindricalLaplacian_mode_at (R : E → ℝ) {Vr Vθ Vz : E → E} (κ : ℝ)
    {Φ : E → ℝ} {a : E → ℂ} {x : E}
    (hr : ContDiffAt ℝ ∞ Vr x) (hθ : ContDiffAt ℝ ∞ Vθ x) (hz : ContDiffAt ℝ ∞ Vz x)
    (hΦ : ContDiffAt ℝ ∞ Φ x) (ha : ContDiffAt ℝ ∞ a x) :
    cylindricalLaplacian R Vr Vθ Vz (mode κ Φ a) x =
      (cylindricalLaplacian R Vr Vθ Vz a x +
        2 * phaseFactor κ * phaseCross R Vr Vθ Vz Φ a x +
        (phaseFactor κ * Complex.ofReal (cylindricalLaplacian R Vr Vθ Vz Φ x) -
          (κ : ℂ) ^ 2 * Complex.ofReal (‖phaseNormal R Vr Vθ Vz Φ x‖ ^ 2)) * a x) *
        carrier κ Φ x := by
  rw [← phaseSquare_eq_norm_sq]
  unfold cylindricalLaplacian
  rw [along_along_mode_at κ hr hΦ ha, along_along_mode_at κ hθ hΦ ha,
    along_along_mode_at κ hz hΦ ha,
    along_mode Vr κ (hΦ.differentiableAt (by simp)) (ha.differentiableAt (by simp))]
  simp only [phaseCross, phaseSquare, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-- An angular derivative which is constant near the point has zero next
angular derivative. This applies to the affine angular phase and to angularly
independent stripped coefficients. -/
private theorem along_along_eq_zero_of_const {U : Set E} {V : E → E} {f : E → F}
    {c : F} {x : E} (hU : IsOpen U) (hf : EqOn (along V f) (fun _ ↦ c) U)
    (hx : x ∈ U) : along V (along V f) x = 0 := by
  rw [along_congr hU hf hx]
  simp [along]

/-- For an affine angular phase, the phase-divergence term is exactly
`Dr n_r + n_r/R + Dz n_z`. -/
theorem cylindricalLaplacian_phase {U : Set E} (R : E → ℝ)
    (Vr Vθ Vz : E → E) {Φ : E → ℝ} {p : ℝ} {x : E}
    (hU : IsOpen U) (hΦθ : EqOn (along Vθ Φ) (fun _ ↦ p) U) (hx : x ∈ U) :
    cylindricalLaplacian R Vr Vθ Vz Φ x =
      along Vr (fun y ↦ phaseNormal R Vr Vθ Vz Φ y 0) x +
        phaseNormal R Vr Vθ Vz Φ x 0 / R x +
        along Vz (fun y ↦ phaseNormal R Vr Vθ Vz Φ y 2) x := by
  simp [cylindricalLaplacian, along_along_eq_zero_of_const hU hΦθ hx,
    phaseNormal, smul_eq_mul, div_eq_mul_inv]
  ring

/-! ## Divergence and the longitudinal gain -/

/-- Complex three-vectors in the cylindrical frame. -/
abbrev ComplexVector := Fin 3 → ℂ

/-- Complex-bilinear contraction with a real normal. -/
noncomputable def normalDot (n : ℝ^3) (a : ComplexVector) : ℂ :=
  (n 0 : ℂ) * a 0 + (n 1 : ℂ) * a 1 + (n 2 : ℂ) * a 2

/-- A vector coefficient multiplied by the carrier. -/
noncomputable def vectorMode (κ : ℝ) (Φ : E → ℝ) (a : E → ComplexVector)
    (x : E) : ComplexVector := fun i ↦ mode κ Φ (fun y ↦ a y i) x

/-- The derivative of the cylindrical frame with respect to angle. -/
noncomputable def angularGenerator (a : ComplexVector) : ComplexVector :=
  ![-a 1, a 0, 0]

/-- The scalar component Laplacians plus the two cylindrical frame
connections. Its identification with Cartesian vector Laplacian belongs to
the cylindrical coordinate calculus. -/
noncomputable def cylindricalVectorLaplacian (R : E → ℝ) (Vr Vθ Vz : E → E)
    (a : E → ComplexVector) (x : E) : ComplexVector := fun i ↦
  cylindricalLaplacian R Vr Vθ Vz (fun y ↦ a y i) x + ((R x) ^ 2)⁻¹ •
    (2 * angularGenerator (fun j ↦ along Vθ (fun y ↦ a y j) x) i +
      angularGenerator (angularGenerator (a x)) i)

/-- Harmonic vector Laplacian, including the additional angular frame
term `2 i κ (n_θ/R) J a`. All coefficient and phase derivatives are
directional Fréchet derivatives. -/
theorem cylindricalVectorLaplacian_mode_at (R : E → ℝ) {Vr Vθ Vz : E → E} (κ : ℝ)
    {Φ : E → ℝ} {a : E → ComplexVector} {x : E}
    (hr : ContDiffAt ℝ ∞ Vr x) (hθ : ContDiffAt ℝ ∞ Vθ x) (hz : ContDiffAt ℝ ∞ Vz x)
    (hΦ : ContDiffAt ℝ ∞ Φ x) (ha : ∀ i, ContDiffAt ℝ ∞ (fun y ↦ a y i) x) :
    cylindricalVectorLaplacian R Vr Vθ Vz (vectorMode κ Φ a) x = fun i ↦
      (cylindricalVectorLaplacian R Vr Vθ Vz a x i +
        2 * phaseFactor κ * phaseCross R Vr Vθ Vz Φ (fun y ↦ a y i) x +
        (phaseFactor κ * Complex.ofReal (cylindricalLaplacian R Vr Vθ Vz Φ x) -
          (κ : ℂ) ^ 2 * Complex.ofReal (‖phaseNormal R Vr Vθ Vz Φ x‖ ^ 2)) * a x i +
        2 * phaseFactor κ * Complex.ofReal (phaseNormal R Vr Vθ Vz Φ x 1 / R x) *
          angularGenerator (a x) i) * carrier κ Φ x := by
  have dΦ := hΦ.differentiableAt (by simp)
  have da i := (ha i).differentiableAt (by simp)
  have hL i := cylindricalLaplacian_mode_at R κ hr hθ hz hΦ (ha i)
  have hD (i : Fin 3) : along Vθ (fun y ↦ a y i * carrier κ Φ y) x =
      (along Vθ (fun y ↦ a y i) x +
        phaseFactor κ * Complex.ofReal (along Vθ Φ x) * a x i) * carrier κ Φ x :=
    along_mode Vθ κ dΦ (da i)
  funext i
  change cylindricalLaplacian R Vr Vθ Vz (mode κ Φ (fun y ↦ a y i)) x + _ = _
  rw [hL i]
  fin_cases i <;>
    simp [cylindricalVectorLaplacian, angularGenerator, vectorMode, hD 0, hD 1,
      mode, phaseNormal, Complex.real_smul, div_eq_mul_inv, pow_two] <;> ring

/-- `cylindricalVectorLaplacian_mode_at` at a point of an open set on which the fields, the phase
and the coefficients are smooth. -/
theorem cylindricalVectorLaplacian_vectorMode {U : Set E} (R : E → ℝ)
    {Vr Vθ Vz : E → E} (κ : ℝ) {Φ : E → ℝ} {a : E → ComplexVector} {x : E}
    (hU : IsOpen U) (hr : ContDiffOn ℝ ∞ Vr U) (hθ : ContDiffOn ℝ ∞ Vθ U)
    (hz : ContDiffOn ℝ ∞ Vz U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (ha : ∀ i, ContDiffOn ℝ ∞ (fun y ↦ a y i) U) (hx : x ∈ U) :
    cylindricalVectorLaplacian R Vr Vθ Vz (vectorMode κ Φ a) x = fun i ↦
      (cylindricalVectorLaplacian R Vr Vθ Vz a x i +
        2 * phaseFactor κ * phaseCross R Vr Vθ Vz Φ (fun y ↦ a y i) x +
        (phaseFactor κ * Complex.ofReal (cylindricalLaplacian R Vr Vθ Vz Φ x) -
          (κ : ℂ) ^ 2 * Complex.ofReal (‖phaseNormal R Vr Vθ Vz Φ x‖ ^ 2)) * a x i +
        2 * phaseFactor κ * Complex.ofReal (phaseNormal R Vr Vθ Vz Φ x 1 / R x) *
          angularGenerator (a x) i) * carrier κ Φ x := by
  have hn := hU.mem_nhds hx
  exact cylindricalVectorLaplacian_mode_at R κ (hr.contDiffAt hn) (hθ.contDiffAt hn)
    (hz.contDiffAt hn) (hΦ.contDiffAt hn) fun i ↦ (ha i).contDiffAt hn

/-- Angularly independent coefficients retain only the `J² a/R²`
connection, namely `-(a_r,a_θ,0)/R²`. -/
theorem cylindricalVectorLaplacian_angular_independent {U : Set E} (R : E → ℝ)
    (Vr Vθ Vz : E → E) {a : E → ComplexVector} {x : E}
    (hU : IsOpen U)
    (haθ : ∀ i, EqOn (along Vθ (fun y ↦ a y i)) (fun _ ↦ 0) U) (hx : x ∈ U) :
    cylindricalVectorLaplacian R Vr Vθ Vz a x = fun i ↦
      along Vr (along Vr (fun y ↦ a y i)) x +
        (R x)⁻¹ • along Vr (fun y ↦ a y i) x +
        along Vz (along Vz (fun y ↦ a y i)) x +
        ((R x) ^ 2)⁻¹ • angularGenerator (angularGenerator (a x)) i := by
  funext i
  simp only [cylindricalVectorLaplacian, cylindricalLaplacian,
    along_along_eq_zero_of_const hU (haθ i) hx, smul_zero, add_zero]
  have he : (fun j ↦ along Vθ (fun y ↦ a y j) x) = 0 := funext fun j ↦ haθ j hx
  have hzero : angularGenerator 0 = 0 := by
    funext j
    fin_cases j <;> simp [angularGenerator]
  simp only [he, hzero, Pi.zero_apply, mul_zero, zero_add]

/-- Divergence of physical cylindrical components in prescribed directions. -/
noncomputable def cylindricalDivergence (R : E → ℝ) (Vr Vθ Vz : E → E)
    (a : E → ComplexVector) (x : E) : ℂ :=
  along Vr (fun y ↦ a y 0) x + (R x)⁻¹ • a x 0 +
    (R x)⁻¹ • along Vθ (fun y ↦ a y 1) x + along Vz (fun y ↦ a y 2) x

/-- The divergence of a coefficient with no angular dependence. -/
noncomputable def strippedDivergence (R : E → ℝ) (Vr Vz : E → E)
    (a : E → ComplexVector) (x : E) : ℂ :=
  along Vr (fun y ↦ a y 0) x + (R x)⁻¹ • a x 0 + along Vz (fun y ↦ a y 2) x

/-- Exact harmonic divergence forces the longitudinal identity. The divergence of
`a e^{iκΦ}` is `(div a + iκ ∇* Φ · a) e^{iκΦ}`, and the only coefficient angular derivative it
uses is that of `a_θ`. -/
theorem longitudinal_identity (R : E → ℝ) (Vr Vθ Vz : E → E)
    (κ : ℝ) {Φ : E → ℝ} {a : E → ComplexVector} {x : E}
    (hΦ : DifferentiableAt ℝ Φ x)
    (ha : ∀ i, DifferentiableAt ℝ (fun y ↦ a y i) x)
    (haθ : along Vθ (fun y ↦ a y 1) x = 0)
    (hdiv : cylindricalDivergence R Vr Vθ Vz (vectorMode κ Φ a) x = 0) :
    phaseFactor κ * normalDot (phaseNormal R Vr Vθ Vz Φ x) (a x) =
      -strippedDivergence R Vr Vz a x := by
  have hv : cylindricalDivergence R Vr Vθ Vz (vectorMode κ Φ a) x =
      (cylindricalDivergence R Vr Vθ Vz a x +
        phaseFactor κ * normalDot (phaseNormal R Vr Vθ Vz Φ x) (a x)) * carrier κ Φ x := by
    unfold cylindricalDivergence vectorMode
    rw [along_mode Vr κ hΦ (ha 0), along_mode Vθ κ hΦ (ha 1), along_mode Vz κ hΦ (ha 2)]
    simp [normalDot, phaseNormal, mode, Complex.real_smul, div_eq_mul_inv]
    ring
  rw [hv] at hdiv
  have he := (mul_eq_zero.mp hdiv).resolve_right (Complex.exp_ne_zero _)
  have he' : strippedDivergence R Vr Vz a x +
      phaseFactor κ * normalDot (phaseNormal R Vr Vθ Vz Φ x) (a x) = 0 := by
    simpa only [cylindricalDivergence, strippedDivergence, haθ, smul_zero, add_zero] using he
  exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using he')

end NavierStokes.HarmonicCalculus
