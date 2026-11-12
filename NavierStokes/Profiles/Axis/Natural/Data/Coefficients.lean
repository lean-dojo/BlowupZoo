/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Calculus.Holomorphic.AnalyticCoefficientBounds
import NavierStokes.Analysis.Calculus.Holomorphic.AnalyticPrimitive
public import NavierStokes.Profiles.Axis.Natural.Range
public import NavierStokes.Profiles.Axis.Natural.Data.Bridge
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FunProp

/-!
# The fixed coefficients of the natural-axis problem

The fixed fields of Section B.1 of the paper: the axis data `U∗`, `H∗`, `W∗`, `Z∗` of (B.1), the
cutoff `χ` of (B.2), and the phase gradient `ζ∗` and amplitude `φ∗` of (B.3). Each field has an
explicit holomorphic extension, and the pressure uses the holomorphic integral extension of its
datum.

A common complex neighborhood is chosen by compactness and by the nonvanishing of `L` and
`H∗² + σ∗²`. Every fixed field is then embedded in the complete coefficient space of Section
B.2, with one norm bound for the whole family.

## Main definitions

* `Field`, `complexField`, `realField`: the eleven fixed fields and their extensions.
* `CoefficientFamily`: the fields embedded in the coefficient space.
* `AnalyticInputs`: the family together with its analytic phase.
* `realAmplitude`: the real amplitude `φ∗/C`.

## Main results

* `AnalyticInputs.uniformAmplitude`: `φ∗/C` lies in the same coefficient space.
* `ideal_prefix_analytic_inputs`: the analytic inputs for the ideal-prefix pressure datum,
  with the cutoff choice.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section B.1: the fields (B.1) to (B.3) and the complex neighborhood `Ω`; the proof of
  Proposition B.2: coefficient bounds for these fields, uniform in the large parameters, and for
  `g = ϕ∗/C` under (B.16).
-/

public section

noncomputable section

namespace NavierStokes.NaturalAxisCoefficients

open Set Metric Filter Complex
open scoped Topology ContDiff BigOperators
open AxisCoefficientSpace AnalyticCoefficientBounds

/-- A fixed, slightly enlarged real parameter interval. -/
@[expose] def window : Window := ⟨-11 / 10, 11 / 10, by norm_num⟩

/-- The unit interval `[-1, 1]` lies in the interior of the enlarged window. -/
theorem original_interval_interior :
    Icc (-1 : ℝ) 1 ⊆ Ioo window.left window.right := by
  intro x hx
  dsimp [window]
  constructor <;> linarith [hx.1, hx.2]

/-- The complex extension of `d = 1 - η²`. -/
def complexD (z : ℂ) : ℂ := 1 - z ^ 2
/-- The complex extension of `L = 1 - 2hη²`. -/
@[expose] def complexL (h : ℝ) (z : ℂ) : ℂ := 1 - 2 * (h : ℂ) * z ^ 2
/-- The complex extension of the axial datum `U∗ = 4η + j₀` of (B.1). -/
@[expose] def complexU (j : ℝ) (z : ℂ) : ℂ := 4 * z + (j : ℂ)
/-- The complex extension of `H∗ = Dη + dU∗` of (B.1). -/
def complexH (h j : ℝ) (z : ℂ) : ℂ :=
  (NaturalAxisData.D h : ℂ) * z + complexD z * complexU j z
/-- The complex extension of `W∗` of (B.1). -/
def complexW (h j : ℝ) (z : ℂ) : ℂ :=
  1 - 4 * complexD z - 2 * (NaturalAxisData.D h : ℂ) * z * complexU j z
/-- The denominator `H∗² + σ∗²` of the cutoff `χ` in (B.2). -/
def denominator (h j σ : ℝ) (z : ℂ) : ℂ := complexH h j z ^ 2 + (σ : ℂ) ^ 2
/-- The complex extension of `Z∗` of (B.1), with `P` the complexified pressure datum. -/
def complexZ (h j : ℝ) (P : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(NaturalAxisData.A h : ℂ) * (1 - 2 * z * complexU j z) * complexU j z -
    complexH h j z * 4 - complexD z * deriv P z +
    4 * (NaturalAxisData.A h : ℂ) * z * P z
/-- The complex extension of the cutoff `χ = H∗²/(H∗² + σ∗²)` of (B.2). -/
def complexChi (h j σ : ℝ) (z : ℂ) : ℂ :=
  complexH h j z ^ 2 / denominator h j σ z
/-- The complex phase gradient `ζ∗ = -LH∗/(H∗² + σ∗²)` of (B.3). -/
def complexGradient (h j σ : ℝ) (z : ℂ) : ℂ :=
  -complexL h z * complexH h j z / denominator h j σ z
/-- The real phase gradient `ζ∗` of (B.3). -/
@[expose] def realGradient (h j σ x : ℝ) : ℝ :=
  -NaturalAxisData.L h x * NaturalAxisData.H h j x /
    (NaturalAxisData.H h j x ^ 2 + σ ^ 2)

/-- `complexL` restricts to `L` on the real line. -/
@[simp] private theorem complexL_ofReal (h x : ℝ) :
    complexL h (x : ℂ) = (NaturalAxisData.L h x : ℂ) := by
  simp [complexL, NaturalAxisData.L]

/-- `complexH` restricts to `H∗` on the real line. -/
@[simp] private theorem complexH_ofReal (h j x : ℝ) :
    complexH h j (x : ℂ) = (NaturalAxisData.H h j x : ℂ) := by
  simp [complexH, complexD, complexU, NaturalAxisData.H, NaturalAxisData.d,
    NaturalAxisData.U]

/-- The denominator is real on the real line. -/
@[simp] private theorem denominator_ofReal (h j σ x : ℝ) :
    denominator h j σ (x : ℂ) = (NaturalAxisData.H h j x ^ 2 + σ ^ 2 : ℝ) := by
  simp [denominator]

/-- `complexGradient` restricts to `realGradient` on the real line. -/
@[simp] private theorem complexGradient_ofReal (h j σ x : ℝ) :
    complexGradient h j σ (x : ℂ) = (realGradient h j σ x : ℂ) := by
  simp [complexGradient, realGradient, denominator]

/-- `L` is positive on the enlarged window for admissible parameters. -/
theorem L_pos_on_window {h j : ℝ} (hp : NaturalAxisRange.Parameters h j)
    {x : ℝ} (hx : x ∈ window.interval) : 0 < NaturalAxisData.L h x := by
  have hx' : -(11 / 10 : ℝ) ≤ x ∧ x ≤ 11 / 10 := by
    simpa [window, Window.interval, neg_div] using hx
  have hs : x ^ 2 ≤ 2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hs hp.h_pos.le
  dsimp [NaturalAxisData.L]
  nlinarith [hp.h_le]

/-- The open region where all fixed rational expressions and pressure are analytic. -/
@[expose] def regularSet (h j σ : ℝ) : Set ℂ :=
  PressureDatum.strip ∩ {z | complexL h z ≠ 0} ∩ {z | denominator h j σ z ≠ 0}

/-- The regular set is open. -/
theorem regularSet_open (h j σ : ℝ) : IsOpen (regularSet h j σ) := by
  have hL : Continuous (complexL h) := by unfold complexL; fun_prop
  have hden : Continuous (denominator h j σ) := by
    unfold denominator complexH complexD complexU
    fun_prop
  exact (PressureDatum.strip_open.inter (isOpen_ne_fun hL continuous_const)).inter
    (isOpen_ne_fun hden continuous_const)

/-- Every real point of the window lies in the regular set. -/
theorem real_mem_regularSet {h j σ : ℝ} (hp : NaturalAxisRange.Parameters h j)
    (hσ : 0 < σ) {x : ℝ} (hx : x ∈ window.interval) :
    (x : ℂ) ∈ regularSet h j σ := by
  refine ⟨⟨PressureDatum.real_mem_strip x, ?_⟩, ?_⟩
  · change complexL h (x : ℂ) ≠ 0
    rw [complexL_ofReal]
    exact_mod_cast (L_pos_on_window hp hx).ne'
  · change denominator h j σ (x : ℂ) ≠ 0
    rw [denominator_ofReal]
    exact_mod_cast (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hσ)).ne'

/-- Labels for the eleven fixed coefficient fields of the axis problem. -/
inductive Field
  | one | eta | d | inverseL | uStar | uStarEta | wStar | hStar | zStar | chi | gradient
  deriving DecidableEq

/-- Decoding a constructor index recovers the original axis coefficient label. -/
add_decl_doc NavierStokes.NaturalAxisCoefficients.Field.ofNat_ctorIdx

/-- `Field` is finite, listed by its eleven constructors. -/
instance : Fintype Field :=
  ⟨{.one, .eta, .d, .inverseL, .uStar, .uStarEta, .wStar, .hStar, .zStar, .chi, .gradient},
    by intro x; cases x <;> simp⟩

/-- The holomorphic extension of each fixed field. -/
def complexField (h j σ : ℝ) (P : ℂ → ℂ) : Field → ℂ → ℂ
  | .one => fun _ ↦ 1
  | .eta => fun z ↦ z
  | .d => complexD
  | .inverseL => fun z ↦ (complexL h z)⁻¹
  | .uStar => complexU j
  | .uStarEta => fun _ ↦ 4
  | .wStar => complexW h j
  | .hStar => complexH h j
  | .zStar => complexZ h j P
  | .chi => complexChi h j σ
  | .gradient => complexGradient h j σ

/-- The real value of each fixed field on the axis window. -/
@[expose] def realField (h j σ : ℝ) (P : ℝ → ℝ) : Field → ℝ → ℝ
  | .one => fun _ ↦ 1
  | .eta => fun x ↦ x
  | .d => NaturalAxisData.d
  | .inverseL => fun x ↦ (NaturalAxisData.L h x)⁻¹
  | .uStar => NaturalAxisData.U j
  | .uStarEta => fun _ ↦ 4
  | .wStar => NaturalAxisData.W h j
  | .hStar => NaturalAxisData.H h j
  | .zStar => NaturalAxisData.Z h j P
  | .chi => NaturalAxisData.chi h j σ
  | .gradient => realGradient h j σ

/-- The complex pressure derivative restricts to the real pressure derivative. -/
private theorem deriv_complexPressure_ofReal {g a : ℝ → ℝ} {cap : ℝ}
    (hp : PressureDatum.Admissible g a cap) (x : ℝ) :
    deriv (PressureDatum.complexPressure g a) (x : ℂ) =
      ((deriv (PressureDatum.pressure g a) x : ℝ) : ℂ) := by
  have hc := ((PressureDatum.complexPressure_analytic hp (x : ℂ)
    (PressureDatum.real_mem_strip x)).differentiableAt.hasDerivAt).comp_ofReal
  have hr := (PressureDatum.hasDerivAt_pressure hp x).differentiableAt.hasDerivAt.ofReal_comp
  have hc' : HasDerivAt (fun t : ℝ ↦ (PressureDatum.pressure g a t : ℂ))
      (deriv (PressureDatum.complexPressure g a) (x : ℂ)) x := by
    simpa only [PressureDatum.complexPressure_ofReal] using hc
  exact hc'.unique hr

/-- Each complex field restricts to the corresponding real field on the real line. -/
private theorem complexField_ofReal {g a : ℝ → ℝ} {cap : ℝ}
    (hp : PressureDatum.Admissible g a cap) (h j σ : ℝ) (k : Field) (x : ℝ) :
    complexField h j σ (PressureDatum.complexPressure g a) k (x : ℂ) =
      (realField h j σ (PressureDatum.pressure g a) k x : ℂ) := by
  cases k <;>
    simp [complexField, realField, complexD, complexL, complexU, complexH, complexW,
      complexZ, complexChi, complexGradient, denominator, realGradient,
      NaturalAxisData.d, NaturalAxisData.L, NaturalAxisData.U, NaturalAxisData.H,
      NaturalAxisData.W, NaturalAxisData.Z, NaturalAxisData.chi,
      deriv_complexPressure_ofReal hp]

/-- Each complex field is analytic on the regular set. -/
private theorem complexField_analytic {g a : ℝ → ℝ} {cap : ℝ}
    (hp : PressureDatum.Admissible g a cap) (h j σ : ℝ) (k : Field) :
    AnalyticOnNhd ℂ (complexField h j σ (PressureDatum.complexPressure g a) k)
      (regularSet h j σ) := by
  intro z hz
  have hL : complexL h z ≠ 0 := hz.1.2
  have hden : denominator h j σ z ≠ 0 := hz.2
  have hP := PressureDatum.complexPressure_analytic hp z hz.1.1
  change AnalyticAt ℂ
    (fun w ↦ complexField h j σ (PressureDatum.complexPressure g a) k w) z
  cases k <;>
    dsimp [complexField, complexD, complexL, complexU, complexH, complexW,
      complexZ, complexChi, complexGradient, denominator] <;>
    fun_prop (disch := assumption)

/-- A convex open outer neighborhood and compact inner neighborhood.
The inner radius can be used for both the fixed fields and an analytic primitive. -/
private theorem exists_convex_common_neighborhood {h j σ : ℝ}
    (hp : NaturalAxisRange.Parameters h j) (hσ : 0 < σ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ U K : Set ℂ,
      IsOpen U ∧ Convex ℝ U ∧ (0 : ℂ) ∈ U ∧ IsCompact K ∧
      (∀ x ∈ window.interval, closedBall (x : ℂ) ρ ⊆ K) ∧
      K ⊆ U ∧ U ⊆ regularSet h j σ := by
  let R : Set ℂ := Complex.ofReal '' window.interval
  have hR : IsCompact R := isCompact_Icc.image Complex.continuous_ofReal
  have hRconv : Convex ℝ R :=
    (convex_Icc window.left window.right).linear_image Complex.ofRealCLM.toLinearMap
  have hRzero : (0 : ℂ) ∈ R := by
    refine ⟨0, ?_, by simp⟩
    norm_num [window, Window.interval]
  have hsub : R ⊆ regularSet h j σ := by
    rintro z ⟨x, hx, rfl⟩
    exact real_mem_regularSet hp hσ hx
  obtain ⟨δ, hδ, hδU⟩ := hR.exists_cthickening_subset_open (regularSet_open h j σ) hsub
  refine ⟨δ / 2, half_pos hδ, thickening δ R, cthickening (δ / 2) R,
    isOpen_thickening, hRconv.thickening δ, self_subset_thickening hδ R hRzero,
    hR.cthickening, ?_, cthickening_subset_thickening' hδ (half_lt_self hδ) R,
    (thickening_subset_cthickening δ R).trans hδU⟩
  intro x hx
  exact closedBall_subset_cthickening (mem_image_of_mem Complex.ofReal hx) (δ / 2)

/-- A holomorphic function bounded by `B` becomes unit-holomorphic after division by `B`. -/
theorem unitHolomorphic_of_bound {I : Window} {ρ B : ℝ} {f : ℂ → ℂ}
    (hB : 0 < B) (hf : AnalyticOnNhd ℂ f (closedTube I ρ))
    (hb : ∀ z ∈ closedTube I ρ, ‖f z‖ ≤ B) :
    UnitHolomorphic I ρ (fun z ↦ f z / (B : ℂ)) := by
  have hBne : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  constructor
  · intro z hz
    exact (hf z hz).div analyticAt_const hBne
  · intro z hz
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
    exact (div_le_one hB).mpr (hb z hz)

/-- Coefficients are linear under scalar multiplication. -/
private theorem coefficient_smul (I : Window) (ε c : ℝ) (a : AxisSpace I ε) (n : ℕ) (x : ℝ) :
    coefficient I (AxisWeightEstimates.weight ε) (c • a) n x =
      c * coefficient I (AxisWeightEstimates.weight ε) a n x := by
  exact jet_smul I (AxisWeightEstimates.weight ε) c a.1 n 0 x

/-- An arbitrary finite complex bound is reduced to the unit-bound Cauchy constructor. -/
def boundedAxisElement {I : Window} {ε ρ B : ℝ} {f : ℂ → ℂ}
    (hε : 0 < ε) (hερ : ε < ρ) (hB : 0 < B)
    (hf : AnalyticOnNhd ℂ f (closedTube I ρ))
    (hb : ∀ z ∈ closedTube I ρ, ‖f z‖ ≤ B) : AxisSpace I ε :=
  B • (unitHolomorphic_of_bound hB hf hb).toAxisSpace hε hερ

/-- The element built from a holomorphic function has degree-zero coefficient equal to its real part
on the window and no higher coefficients. -/
private theorem boundedAxisElement_coefficient {I : Window} {ε ρ B : ℝ} {f : ℂ → ℂ}
    (hε : 0 < ε) (hερ : ε < ρ) (hB : 0 < B)
    (hf : AnalyticOnNhd ℂ f (closedTube I ρ))
    (hb : ∀ z ∈ closedTube I ρ, ‖f z‖ ≤ B)
    (n : ℕ) {x : ℝ} (hx : x ∈ I.interval) :
    coefficient I (AxisWeightEstimates.weight ε) (boundedAxisElement hε hερ hB hf hb) n x =
      if n = 0 then (f (x : ℂ)).re else 0 := by
  rw [boundedAxisElement, coefficient_smul,
    (unitHolomorphic_of_bound hB hf hb).coefficient_toAxisSpace hε hερ n hx]
  by_cases hn : n = 0
  · rw [ite_eq_left hn, ite_eq_left hn, Complex.div_ofReal_re]
    exact mul_div_cancel₀ _ hB.ne'
  · rw [ite_eq_right hn, ite_eq_right hn, mul_zero]

/-- A finite family of degree-zero fields, all using the same
positive parameter radius. -/
structure CoefficientFamily (h j σ : ℝ) (P : ℝ → ℝ) where
  /-- The common parameter radius. -/
  epsilon : ℝ
  /-- The common coefficient radius is positive. -/
  epsilon_pos : 0 < epsilon
  /-- The field attached to each component. -/
  elements : Field → AxisSpace window epsilon
  /-- Each input has its prescribed real value at order zero and zero higher coefficients. -/
  coefficient_eq : ∀ k n x, x ∈ window.interval →
    coefficient window (AxisWeightEstimates.weight epsilon) (elements k) n x =
      if n = 0 then realField h j σ P k x else 0

/-- A compact neighborhood inside the regular set carries a coefficient family of radius `ρ/2`. -/
private theorem exists_coefficientFamily_on_neighborhood {h j σ ρ : ℝ}
    {g a : ℝ → ℝ} {cap : ℝ} (hp : PressureDatum.Admissible g a cap)
    (hρ : 0 < ρ) {K : Set ℂ} (hK : IsCompact K)
    (hcover : ∀ x ∈ window.interval, closedBall (x : ℂ) ρ ⊆ K)
    (hKU : K ⊆ regularSet h j σ) :
    ∃ v : CoefficientFamily h j σ (PressureDatum.pressure g a), v.epsilon = ρ / 2 := by
  have hsub : closedTube window ρ ⊆ K := by
    rintro z ⟨x, hx, hz⟩
    exact hcover x hx hz
  let f := complexField h j σ (PressureDatum.complexPressure g a)
  have hf : ∀ k, AnalyticOnNhd ℂ (f k) (closedTube window ρ) :=
    fun k ↦ (complexField_analytic hp h j σ k).mono (hsub.trans hKU)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (continuousOn_pi.mpr fun k ↦ ((complexField_analytic hp h j σ k).mono hKU).continuousOn)
  have hB : 0 < max C 1 := lt_max_of_lt_right one_pos
  have hb' (k : Field) (z : ℂ) (hz : z ∈ closedTube window ρ) : ‖f k z‖ ≤ max C 1 :=
    (norm_le_pi_norm (fun k ↦ f k z) k).trans ((hC z (hsub hz)).trans (le_max_left _ _))
  have hε : 0 < ρ / 2 := half_pos hρ
  have hερ : ρ / 2 < ρ := half_lt_self hρ
  let v : Field → AxisSpace window (ρ / 2) :=
    fun k ↦ boundedAxisElement hε hερ hB (hf k) (hb' k)
  refine ⟨{
    epsilon := ρ / 2
    epsilon_pos := hε
    elements := v
    coefficient_eq := ?_
  }, rfl⟩
  intro k n x hx
  rw [boundedAxisElement_coefficient hε hερ hB (hf k) (hb' k) n hx]
  simp only [f, complexField_ofReal hp, Complex.ofReal_re]

/-- The contraction input record assembled from a coefficient family. -/
@[expose] def CoefficientFamily.axisData {h j σ : ℝ} {P : ℝ → ℝ}
    (v : CoefficientFamily h j σ P) : AxisContraction.AxisData (AxisSpace window v.epsilon) where
  A := NaturalAxisData.A h
  D := NaturalAxisData.D h
  h := h
  one := v.elements .one
  eta := v.elements .eta
  d := v.elements .d
  inverseL := v.elements .inverseL
  uStar := v.elements .uStar
  uStarEta := v.elements .uStarEta
  wStar := v.elements .wStar
  hStar := v.elements .hStar
  normalizedGradient := v.elements .gradient
  zStar := v.elements .zStar

/-- Every element of a coefficient family is radially constant. -/
theorem CoefficientFamily.radiallyConstant {h j σ : ℝ} {P : ℝ → ℝ}
    (v : CoefficientFamily h j σ P) (k : Field) :
    NaturalAxisBridge.RadiallyConstant window v.epsilon (v.elements k) := by
  intro n hn x hx
  rw [v.coefficient_eq k n x hx, ite_eq_right hn]

/-- Every element of a coefficient family takes the value of its real field on the window. -/
theorem CoefficientFamily.value {h j σ : ℝ} {P : ℝ → ℝ}
    (v : CoefficientFamily h j σ P) (k : Field) {x : ℝ} (hx : x ∈ window.interval) :
    NaturalAxisBridge.inputValue window v.epsilon (v.elements k) x =
      realField h j σ P k x :=
  (v.coefficient_eq k 0 x hx).trans (ite_eq_left rfl)

/-- The assembled axis data is compatible with the family's cutoff element. -/
theorem CoefficientFamily.compatible {h j σ : ℝ} {P : ℝ → ℝ}
    (v : CoefficientFamily h j σ P) :
    NaturalAxisBridge.CompatibleData window v.epsilon (v.elements .chi) v.axisData where
  chi_radial := v.radiallyConstant .chi
  one_radial := v.radiallyConstant .one
  eta_radial := v.radiallyConstant .eta
  d_radial := v.radiallyConstant .d
  inverseL_radial := v.radiallyConstant .inverseL
  uStar_radial := v.radiallyConstant .uStar
  uStarEta_radial := v.radiallyConstant .uStarEta
  wStar_radial := v.radiallyConstant .wStar
  hStar_radial := v.radiallyConstant .hStar
  gradient_radial := v.radiallyConstant .gradient
  zStar_radial := v.radiallyConstant .zStar
  one_value _ hx := v.value .one hx
  eta_value _ hx := v.value .eta hx

/-- The normalized logarithmic phase, as a complex segment integral. -/
def axisPhase (h j σ : ℝ) : ℂ → ℂ :=
  AnalyticPrimitive.primitive (complexGradient h j σ)

/-- The real phase `∫₀^η ζ∗`, written as a unit-interval integral. -/
@[expose] def realPhase (h j σ x : ℝ) : ℝ :=
  x * ∫ t in (0 : ℝ)..1, realGradient h j σ (t * x)

/-- The complex phase restricts to the real phase on the real line. -/
@[simp] theorem axisPhase_ofReal (h j σ x : ℝ) :
    axisPhase h j σ (x : ℂ) = (realPhase h j σ x : ℂ) :=
  AnalyticPrimitive.primitive_ofReal (complexGradient h j σ) (realGradient h j σ)
    (complexGradient_ofReal h j σ) x

/-- The fixed coefficient family and its analytic phase on one
common compact neighborhood. `exists_analyticInputs` constructs them from admissible parameters
and a pressure datum, without assuming a primitive or a coefficient record. -/
structure AnalyticInputs (h j σ : ℝ) (P : ℝ → ℝ) where
  /-- The coefficient family. -/
  coefficients : CoefficientFamily h j σ P
  /-- The radius of the discs around the window, larger than `coefficients.epsilon`. -/
  radius : ℝ
  /-- The analytic disc radius is strictly larger than the coefficient radius. -/
  radius_gap : coefficients.epsilon < radius
  /-- A compact set containing those discs, on which the phase is analytic. -/
  compactSet : Set ℂ
  /-- The common set containing the analytic discs is compact. -/
  isCompact : IsCompact compactSet
  /-- The common compact set contains each closed disc centered on the real window. -/
  covers : ∀ x ∈ window.interval, closedBall (x : ℂ) radius ⊆ compactSet
  /-- The axis phase is analytic on a neighborhood of the common compact set. -/
  phase_analytic : AnalyticOnNhd ℂ (axisPhase h j σ) compactSet
  /-- The axis phase has the prescribed complex gradient on the compact set. -/
  phase_derivative : ∀ z ∈ compactSet,
    HasDerivAt (axisPhase h j σ) (complexGradient h j σ z) z

/-- Admissible parameters and pressure datum admit analytic inputs. -/
private theorem exists_analyticInputs {h j σ : ℝ}
    (hsmall : NaturalAxisRange.Parameters h j) (hσ : 0 < σ)
    {g a : ℝ → ℝ} {cap : ℝ} (hp : PressureDatum.Admissible g a cap) :
    Nonempty (AnalyticInputs h j σ (PressureDatum.pressure g a)) := by
  obtain ⟨ρ, hρ, U, K, hUopen, hUconv, hUzero, hK, hcover, hKU, hUreg⟩ :=
    exists_convex_common_neighborhood hsmall hσ
  obtain ⟨v, hv⟩ := exists_coefficientFamily_on_neighborhood hp hρ hK hcover (hKU.trans hUreg)
  have hg : DifferentiableOn ℂ (complexGradient h j σ) U :=
    ((complexField_analytic hp h j σ .gradient).mono hUreg).differentiableOn
  refine ⟨{
    coefficients := v
    radius := ρ
    radius_gap := hv ▸ half_lt_self hρ
    compactSet := K
    isCompact := hK
    covers := hcover
    phase_analytic := (AnalyticPrimitive.analyticOnNhd_primitive hUopen hUconv hUzero hg).mono hKU
    phase_derivative := fun z hz ↦
      AnalyticPrimitive.hasDerivAt_primitive hUopen hUconv hUzero hg (hKU hz)
  }⟩

/-- The phase radius of analytic inputs is positive. -/
theorem AnalyticInputs.radius_pos {h j σ : ℝ} {P : ℝ → ℝ}
    (d : AnalyticInputs h j σ P) : 0 < d.radius :=
  d.coefficients.epsilon_pos.trans d.radius_gap

/-- Real points of the window lie in the compact set of analytic inputs. -/
theorem AnalyticInputs.real_mem_compact {h j σ : ℝ} {P : ℝ → ℝ}
    (d : AnalyticInputs h j σ P) {x : ℝ} (hx : x ∈ window.interval) :
    (x : ℂ) ∈ d.compactSet :=
  d.covers x hx (mem_closedBall_self d.radius_pos.le)

/-- The real amplitude `exp(Λ ∫₀^η ζ∗)/C`, which is `φ∗/C` from (B.3). -/
@[expose] def realAmplitude (h j σ Λ C x : ℝ) : ℝ := Real.exp (Λ * realPhase h j σ x) / C

/-- The derivative of the real amplitude is `Λζ∗` times the amplitude. -/
theorem AnalyticInputs.realAmplitude_hasDerivAt {h j σ : ℝ} {P : ℝ → ℝ}
    (d : AnalyticInputs h j σ P) (Λ C : ℝ) {x : ℝ} (hx : x ∈ window.interval) :
    HasDerivAt (realAmplitude h j σ Λ C)
      ((Λ * realGradient h j σ x) * realAmplitude h j σ Λ C x) x := by
  have hφ : HasDerivAt (realPhase h j σ) (realGradient h j σ x) x := by
    simpa only [axisPhase_ofReal, complexGradient_ofReal, Complex.ofReal_re] using
      (d.phase_derivative (x : ℂ) (d.real_mem_compact hx)).real_of_complex
  have hd := ((hφ.const_mul Λ).exp).div_const C
  convert! hd using 1
  unfold realAmplitude
  ring

/-- The real amplitude is positive for `C > 0`. -/
theorem realAmplitude_pos (h j σ Λ : ℝ) {C : ℝ} (hC : 0 < C) (x : ℝ) :
    0 < realAmplitude h j σ Λ C x :=
  div_pos (Real.exp_pos _) hC

/-- The amplitude threshold `C₀(Λ)`: the exponential of `Λ` times the supremum of the real part of
the phase on the compact set. -/
@[expose] def AnalyticInputs.normalizationThreshold {h j σ : ℝ} {P : ℝ → ℝ}
    (d : AnalyticInputs h j σ P) (Λ : ℝ) : ℝ :=
  Real.exp (Λ * realPartSup (axisPhase h j σ) d.compactSet)

/-- The uniform norm bound for the normalized amplitude, the radius loss from the phase radius to
the coefficient radius. -/
def AnalyticInputs.amplitudeBound {h j σ : ℝ} {P : ℝ → ℝ}
    (d : AnalyticInputs h j σ P) : ℝ :=
  radiusLoss (d.coefficients.epsilon / d.radius)

/-- The amplitude bound is nonnegative. -/
theorem AnalyticInputs.amplitudeBound_nonneg {h j σ : ℝ} {P : ℝ → ℝ}
    (d : AnalyticInputs h j σ P) : 0 ≤ d.amplitudeBound :=
  radiusLoss_nonneg (div_nonneg d.coefficients.epsilon_pos.le d.radius_pos.le)

/-- The `φ*/C` belongs to exactly the same coefficient space as
all fixed data, uniformly for every allowed large parameter and normalization. -/
theorem AnalyticInputs.uniformAmplitude {h j σ : ℝ} {P : ℝ → ℝ}
    (d : AnalyticInputs h j σ P) :
    ∀ Λ : ℝ, 0 ≤ Λ → ∀ C : ℝ, d.normalizationThreshold Λ ≤ C →
      ∃ a : AxisSpace window d.coefficients.epsilon,
        ‖a‖ ≤ d.amplitudeBound ∧
        NaturalAxisBridge.RadiallyConstant window d.coefficients.epsilon a ∧
        ∀ x ∈ window.interval,
          NaturalAxisBridge.inputValue window d.coefficients.epsilon a x =
            realAmplitude h j σ Λ C x := by
  intro Λ hΛ C hC
  obtain ⟨a, ha, hvalue, hzero⟩ :=
    uniform_normalizedExp_axisData_of_compact d.coefficients.epsilon_pos d.radius_gap
      d.isCompact d.phase_analytic d.covers
      (fun x _ ↦ by simp only [axisPhase_ofReal, Complex.ofReal_im]) Λ hΛ C hC
  refine ⟨a, ha, hzero, ?_⟩
  intro x hx
  simpa only [NaturalAxisBridge.inputValue, realAmplitude, axisPhase_ofReal,
    Complex.ofReal_re] using hvalue x hx

/-- End-to-end fixed analytic input construction from the pressure
integral and ideal prefix, including the normalized amplitude source. -/
theorem ideal_prefix_analytic_inputs {h j : ℝ}
    (hsmall : NaturalAxisRange.Parameters h j)
    {g a : ℝ → ℝ} {cap B : ℝ}
    (hp : PressureDatum.Admissible g a cap) (hB : 2 ≤ B)
    (hg : ∀ y ≤ 0, g y = B ^ 2 * Real.exp ((1 / 5 : ℝ) * y))
    (ha : ∀ y ≤ 0, a y = 1) :
    ∃ δ σ : ℝ, 0 < δ ∧ 0 < σ ∧
      (∀ x ∈ Icc (-1 : ℝ) 1,
        |NaturalAxisData.Z h j (PressureDatum.pressure g a) x| ≤ δ →
          99 / 100 < NaturalAxisData.chi h j σ x) ∧
      Nonempty (AnalyticInputs h j σ (PressureDatum.pressure g a)) := by
  obtain ⟨δ, σ, hδ, hσ, hcut, _⟩ :=
    NaturalAxisRange.ideal_prefix_cutoff_parameters hsmall hp hB hg ha
  exact ⟨δ, σ, hδ, hσ, hcut, exists_analyticInputs hsmall hσ hp⟩

end NavierStokes.NaturalAxisCoefficients
