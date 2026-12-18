/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Torus.Charts.DiophantineGraph
import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Prod
public import Core.Geometry.EuclideanNotation
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Smooth Fourier series and directional inversion on the two-dimensional torus

Functions on the torus are written as Fourier series on the universal cover `ℝ × ℝ`, with
frequencies in `ℤ × ℤ`. Rapid coefficients have summable polynomially weighted norms of every
order, so their series are smooth and are differentiated term by term. The two native directions
are the eigenvectors `v_r` and `v_t` of the cat matrix `J_g` of (6.2). Their slopes are
irrational, and the Diophantine bounds of the graph charts give `|1/(k · v)| ≤ 6 (1 + |k₁| + |k₂|)`
for nonzero `k`. Dividing each mean-zero coefficient by `2πi k · v` therefore keeps it rapid and
yields a smooth periodic solution of `v · ∇u = f`. Along `v_r` this is the inverse `L⁻¹` of (8.10)
in the proof of Lemma 8.2, and along `v_t` the inverse `N⁻¹` of Lemma 8.6, (8.19).

## Main definitions

* `Rapid`: polynomially weighted summability of every order.
* `series`, `torusSeries`: the Fourier series of rapid coefficients on the cover and the torus.
* `directionalInverse`: the series solving `v · ∇u = f` for mean-zero `f`.

## Main results

* `contDiff_series`: a rapid Fourier series is smooth.
* `norm_multiplier_le`: the inverse multiplier grows at most linearly in the weight.
* `contDiff_directionalInverse`, `directionalInverse_solves`, `directionalInverse_periodic`,
  `inverse_zero_mean`: the inverse is smooth, periodic, of mean zero and solves the equation.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.1: the divisor bound (6.7) for both directions of (6.2); Lemma 8.6: the Fourier series
  of the inverse directional derivative.
-/

public section

noncomputable section

namespace NavierStokes.TorusInverse

open scoped BigOperators Topology ContDiff

/-- Integer frequencies `k ∈ ℤ²`. -/
abbrev Frequency := ℤ × ℤ

/-- The frequency weight `1 + |k₁| + |k₂|`. -/
@[expose] def weight (k : Frequency) : ℝ := 1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|

/-- The frequency weight is positive. -/
theorem weight_pos (k : Frequency) : 0 < weight k := by
  unfold weight
  positivity

/-- Polynomially weighted absolute summability of every order. -/
@[expose] def Rapid (a : Frequency → ℂ) : Prop :=
  ∀ p : ℕ, Summable (fun k ↦ weight k ^ p * ‖a k‖)

/-- Rapid coefficients are absolutely summable. -/
theorem Rapid.summable_norm {a : Frequency → ℂ} (ha : Rapid a) :
    Summable (fun k ↦ ‖a k‖) := by
  simpa using ha 0

/-- Multiplying rapid coefficients by a sequence of at most linear growth keeps them rapid. -/
theorem Rapid.mul_linear {a b : Frequency → ℂ} (ha : Rapid a) (C : ℝ)
    (hb : ∀ k, ‖b k‖ ≤ C * weight k) : Rapid (fun k ↦ b k * a k) := by
  intro p
  apply Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg (weight_pos k).le _) (norm_nonneg _)) _
    ((ha (p + 1)).mul_left C)
  intro k
  calc
    weight k ^ p * ‖b k * a k‖ = weight k ^ p * (‖b k‖ * ‖a k‖) := by rw [norm_mul]
    _ ≤ weight k ^ p * ((C * weight k) * ‖a k‖) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (weight_pos k).le _)
      exact mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)
    _ = C * (weight k ^ (p + 1) * ‖a k‖) := by rw [pow_succ]; ring

/-- The factor `2πi`. -/
@[expose] def omega : ℂ := 2 * Real.pi * Complex.I

/-- The first frequency `2πi k₁`. -/
@[expose] def freqX (k : Frequency) : ℂ := omega * (k.1 : ℂ)
/-- The second frequency `2πi k₂`. -/
@[expose] def freqY (k : Frequency) : ℂ := omega * (k.2 : ℂ)

/-- The first coordinate functional. -/
@[expose] def dx : Plane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
/-- The second coordinate functional. -/
@[expose] def dy : Plane →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The functional `x ↦ x₁ c`. -/
@[expose] def liftX : ℂ →L[ℝ] (Plane →L[ℝ] ℂ) :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane ℂ dx
/-- The functional `x ↦ x₂ c`. -/
@[expose] def liftY : ℂ →L[ℝ] (Plane →L[ℝ] ℂ) :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℝ Plane ℂ dy

/-- Evaluation of `liftX`. -/
@[simp] theorem liftX_apply (c : ℂ) (x : Plane) : liftX c x = x.1 • c := by rfl
/-- Evaluation of `liftY`. -/
@[simp] theorem liftY_apply (c : ℂ) (x : Plane) : liftY c x = x.2 • c := by rfl

/-- The phase `2πi k · x`. -/
@[expose] def phase (k : Frequency) : Plane →L[ℝ] ℂ := liftX (freqX k) + liftY (freqY k)

/-- The Fourier mode `e^{2πi k · x}`. -/
@[expose] def mode (k : Frequency) (x : Plane) : ℂ := Complex.exp (phase k x)

/-- The phase is `2πi (k₁x₁ + k₂x₂)`. -/
private theorem phase_formula (k : Frequency) (x : Plane) :
    phase k x = omega * ((k.1 : ℂ) * (x.1 : ℂ) + (k.2 : ℂ) * (x.2 : ℂ)) := by
  simp only [phase, freqX, freqY, add_apply,
    liftX_apply, liftY_apply, Complex.real_smul]
  ring

/-- Fourier modes have modulus one. -/
theorem norm_mode (k : Frequency) (x : Plane) : ‖mode k x‖ = 1 := by
  rw [mode, Complex.norm_exp, phase_formula]
  simp [omega, Complex.mul_re, Complex.mul_im]

/-- Fourier modes are continuous. -/
private theorem continuous_mode (k : Frequency) : Continuous (mode k) :=
  Complex.continuous_exp.comp (phase k).continuous

/-- The coefficients of the first partial derivative. -/
@[expose] def derivX (a : Frequency → ℂ) (k : Frequency) : ℂ := freqX k * a k
/-- The coefficients of the second partial derivative. -/
@[expose] def derivY (a : Frequency → ℂ) (k : Frequency) : ℂ := freqY k * a k

/-- The first frequency is bounded by `|2πi|` times the weight. -/
theorem norm_freqX_le (k : Frequency) : ‖freqX k‖ ≤ ‖omega‖ * weight k := by
  rw [freqX, norm_mul, Complex.norm_intCast]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold weight
  have := abs_nonneg (k.2 : ℝ)
  linarith

/-- The second frequency is bounded by `|2πi|` times the weight. -/
theorem norm_freqY_le (k : Frequency) : ‖freqY k‖ ≤ ‖omega‖ * weight k := by
  rw [freqY, norm_mul, Complex.norm_intCast]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold weight
  have := abs_nonneg (k.1 : ℝ)
  linarith

/-- Differentiating in the first variable keeps coefficients rapid. -/
private theorem Rapid.derivX {a : Frequency → ℂ} (ha : Rapid a) : Rapid (derivX a) :=
  ha.mul_linear ‖omega‖ norm_freqX_le

/-- Differentiating in the second variable keeps coefficients rapid. -/
private theorem Rapid.derivY {a : Frequency → ℂ} (ha : Rapid a) : Rapid (derivY a) :=
  ha.mul_linear ‖omega‖ norm_freqY_le

/-- The Fourier series with coefficients `a`. -/
@[expose] def series (a : Frequency → ℂ) (x : Plane) : ℂ := ∑' k, a k * mode k x

/-- The terms of a rapid Fourier series are summable at every point. -/
theorem summable_terms {a : Frequency → ℂ} (ha : Rapid a) (x : Plane) :
    Summable (fun k ↦ a k * mode k x) := by
  apply Summable.of_norm
  simpa only [norm_mul, norm_mode, mul_one] using ha.summable_norm

/-- The derivative of one term of the series. -/
def termDeriv (a : Frequency → ℂ) (k : Frequency) (x : Plane) : Plane →L[ℝ] ℂ :=
  liftX (derivX a k * mode k x) + liftY (derivY a k * mode k x)

/-- A summable majorant for the term derivatives. -/
def derivativeMajorant (a : Frequency → ℂ) (k : Frequency) : ℝ :=
  ‖liftX‖ * ‖derivX a k‖ + ‖liftY‖ * ‖derivY a k‖

/-- The derivative majorant of rapid coefficients is summable. -/
private theorem summable_derivativeMajorant {a : Frequency → ℂ} (ha : Rapid a) :
    Summable (derivativeMajorant a) :=
  (ha.derivX.summable_norm.mul_left ‖liftX‖).add
    (ha.derivY.summable_norm.mul_left ‖liftY‖)

/-- Each term derivative is bounded by the majorant. -/
private theorem norm_termDeriv_le (a : Frequency → ℂ) (k : Frequency) (x : Plane) :
    ‖termDeriv a k x‖ ≤ derivativeMajorant a k := by
  apply (norm_add_le _ _).trans
  apply add_le_add
  · simpa only [norm_mul, norm_mode, mul_one] using
      liftX.le_opNorm (derivX a k * mode k x)
  · simpa only [norm_mul, norm_mode, mul_one] using
      liftY.le_opNorm (derivY a k * mode k x)

/-- A rapid Fourier series is differentiated term by term. -/
private theorem hasFDerivAt_series {a : Frequency → ℂ} (ha : Rapid a) (x : Plane) :
    HasFDerivAt (series a) (∑' k, termDeriv a k x) x := by
  refine hasFDerivAt_tsum (summable_derivativeMajorant ha) (fun k x ↦ ?_)
    (norm_termDeriv_le a) (summable_terms ha (0 : Plane)) x
  have h := ((phase k).hasFDerivAt (x := x)).cexp.const_mul (a k)
  have hd : termDeriv a k x = a k • (Complex.exp (phase k x) • phase k) := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [termDeriv, phase, derivX, derivY, liftX_apply, liftY_apply,
      add_apply, smul_apply, Complex.real_smul, smul_eq_mul, mode]
    ring
  simpa only [mode, hd] using h

/-- A rapid Fourier series is smooth, by termwise differentiation. -/
private theorem contDiff_series {a : Frequency → ℂ} (ha : Rapid a) :
    ContDiff ℝ ∞ (series a) := by
  refine contDiff_infty.mpr fun p ↦ ?_
  induction p generalizing a with
  | zero =>
    refine contDiff_zero.mpr (continuous_tsum (fun k ↦ continuous_const.fun_mul
      (continuous_mode k)) ha.summable_norm fun k x ↦ ?_)
    simp only [norm_mul, norm_mode, mul_one, le_refl]
  | succ p ih =>
    have hf (x : Plane) : fderiv ℝ (series a) x =
        liftX (series (derivX a) x) + liftY (series (derivY a) x) := by
      rw [(hasFDerivAt_series ha x).fderiv]
      have hx := liftX.summable (summable_terms ha.derivX x)
      have hy := liftY.summable (summable_terms ha.derivY x)
      rw [show (fun k ↦ termDeriv a k x) =
        (fun k ↦ liftX (derivX a k * mode k x) + liftY (derivY a k * mode k x)) from rfl]
      rw [Summable.tsum_add hx hy, ← liftX.map_tsum (summable_terms ha.derivX x),
        ← liftY.map_tsum (summable_terms ha.derivY x)]
      rfl
    rw [show ((p + 1 : ℕ) : WithTop ℕ∞) = (p : WithTop ℕ∞) + 1 by simp,
      contDiff_succ_iff_fderiv, funext hf]
    exact ⟨fun x ↦ (hasFDerivAt_series ha x).differentiableAt, by simp,
      (liftX.contDiff.comp (ih ha.derivX)).add (liftY.contDiff.comp (ih ha.derivY))⟩

/-- The two native directions of the torus, radial and temporal. -/
inductive Direction
  | radial
  | temporal
  deriving DecidableEq

/-- Decoding a constructor index recovers the original native torus direction. -/
add_decl_doc NavierStokes.TorusInverse.Direction.ofNat_ctorIdx

/-- The eigenvectors `v_r = (1, -b_g)` and `v_t = (b_g, 1)` of (6.2), with `b_g = √2 - 1`. -/
@[expose] def vector : Direction → Plane
  | .radial => (1, 1 - Real.sqrt 2)
  | .temporal => (Real.sqrt 2 - 1, 1)

/-- The directional symbol `k · v`. -/
def symbol : Direction → Frequency → ℝ
  | .radial, k => DiophantineGraph.radialSymbol k.1 k.2
  | .temporal, k => DiophantineGraph.timeSymbol k.1 k.2

/-- A nonzero frequency has a nonzero component. -/
theorem pair_nonzero {k : Frequency} (hk : k ≠ 0) : k.1 ≠ 0 ∨ k.2 ≠ 0 :=
  not_and_or.1 fun h ↦ hk (Prod.ext h.1 h.2)

/-- The symbol is the dot product `k · v`. -/
theorem symbol_formula (d : Direction) (k : Frequency) :
    symbol d k = (k.1 : ℝ) * (vector d).1 + (k.2 : ℝ) * (vector d).2 := by
  cases d <;> simp only [symbol, vector, DiophantineGraph.radialSymbol_formula,
    DiophantineGraph.timeSymbol_formula] <;> ring

/-- The symbol of a nonzero frequency is nonzero, since the eigenvectors have irrational slope. -/
theorem symbol_ne_zero (d : Direction) {k : Frequency} (hk : k ≠ 0) : symbol d k ≠ 0 := by
  cases d
  · exact DiophantineGraph.radialSymbol_ne_zero k.1 k.2 (pair_nonzero hk)
  · exact DiophantineGraph.timeSymbol_ne_zero k.1 k.2 (pair_nonzero hk)

/-- The factor `2πi` is nonzero. -/
theorem omega_ne_zero : omega ≠ 0 := by
  simp [omega, Real.pi_ne_zero]

/-- The Fourier multiplier `1/(2πi k · v)` of the inverse of the derivative along `v`. -/
@[expose] def multiplier (d : Direction) (k : Frequency) : ℂ := (omega * (symbol d k : ℂ))⁻¹
/-- The coefficients of the directional inverse. -/
@[expose] def inverseCoeff (d : Direction) (a : Frequency → ℂ) (k : Frequency) : ℂ :=
  multiplier d k * a k

/-- The symbol of the zero frequency vanishes. -/
@[simp] theorem symbol_zero (d : Direction) : symbol d 0 = 0 := by
  cases d <;> simp [symbol, DiophantineGraph.radialSymbol,
    DiophantineGraph.timeSymbol, DiophantineGraph.quadraticForm]

/-- The directional inverse has zero mean. -/
@[simp] private theorem inverseCoeff_zero (d : Direction) (a : Frequency → ℂ) :
    inverseCoeff d a 0 = 0 := by
  simp [inverseCoeff, multiplier]

/-- The multiplier grows at most linearly in the weight. -/
theorem norm_multiplier_le (d : Direction) (k : Frequency) :
    ‖multiplier d k‖ ≤ (6 * ‖omega⁻¹‖) * weight k := by
  by_cases hk : k = 0
  · subst k
    simp only [multiplier, symbol_zero, Complex.ofReal_zero, mul_zero, inv_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (weight_pos _).le
  · have hb : |1 / symbol d k| ≤ 6 * (1 + DiophantineGraph.frequencyLength k.1 k.2) := by
      cases d
      · exact DiophantineGraph.radial_reciprocal_bound k.1 k.2 (pair_nonzero hk)
      · exact DiophantineGraph.time_reciprocal_bound k.1 k.2 (pair_nonzero hk)
    have hl : DiophantineGraph.frequencyLength k.1 k.2 ≤ |(k.1 : ℝ)| + |(k.2 : ℝ)| := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [sq_abs (k.1 : ℝ), sq_abs (k.2 : ℝ),
        mul_nonneg (abs_nonneg (k.1 : ℝ)) (abs_nonneg (k.2 : ℝ))]
    have h : |1 / symbol d k| ≤ 6 * weight k := hb.trans (by unfold weight; linarith)
    calc
      ‖multiplier d k‖ = ‖omega⁻¹‖ * |1 / symbol d k| := by
        simp [multiplier, Complex.norm_real, Real.norm_eq_abs,
          abs_inv, one_div, mul_inv_rev, mul_comm]
      _ ≤ ‖omega⁻¹‖ * (6 * weight k) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := by ring

/-- The directional inverse of rapid coefficients has rapid coefficients. -/
theorem Rapid.inverseCoeff {a : Frequency → ℂ} (ha : Rapid a) (d : Direction) :
    Rapid (inverseCoeff d a) := ha.mul_linear (6 * ‖omega⁻¹‖) (norm_multiplier_le d)

/-- The directional inverse: the series solving `v · ∇u = f` for mean-zero `f`. -/
@[expose] def directionalInverse (d : Direction) (a : Frequency → ℂ) : Plane → ℂ :=
  series (inverseCoeff d a)

/-- The directional inverse of rapid coefficients is smooth. -/
theorem contDiff_directionalInverse (d : Direction) {a : Frequency → ℂ} (ha : Rapid a) :
    ContDiff ℝ ∞ (directionalInverse d a) := contDiff_series (ha.inverseCoeff d)

/-- The Fréchet derivative of the smooth inverse solves the equation. -/
theorem directionalInverse_solves (d : Direction) {a : Frequency → ℂ}
    (ha : Rapid a) (hzero : a 0 = 0) (x : Plane) :
    fderiv ℝ (directionalInverse d a) x (vector d) = series a x := by
  have hterm (k : Frequency) :
      termDeriv (inverseCoeff d a) k x (vector d) = a k * mode k x := by
    have hs : (symbol d k : ℂ) = (k.1 : ℂ) * ((vector d).1 : ℂ) +
        (k.2 : ℂ) * ((vector d).2 : ℂ) := by
      exact_mod_cast symbol_formula d k
    calc
      termDeriv (inverseCoeff d a) k x (vector d) =
          (omega * (symbol d k : ℂ) * inverseCoeff d a k) * mode k x := by
        rw [hs]
        simp only [termDeriv, add_apply, liftX_apply, liftY_apply,
          derivX, derivY, freqX, freqY, Complex.real_smul]
        ring
      _ = a k * mode k x := by
        by_cases hk : k = 0
        · simp [hk, hzero]
        · have hd : omega * (symbol d k : ℂ) ≠ 0 :=
            mul_ne_zero omega_ne_zero (Complex.ofReal_ne_zero.mpr (symbol_ne_zero d hk))
          change (omega * (symbol d k : ℂ)) * ((omega * (symbol d k : ℂ))⁻¹ * a k) * _ = _
          rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  unfold directionalInverse
  rw [(hasFDerivAt_series (ha.inverseCoeff d) x).fderiv]
  calc
    (∑' k, termDeriv (inverseCoeff d a) k x) (vector d) =
        ∑' k, termDeriv (inverseCoeff d a) k x (vector d) :=
      (ContinuousLinearMap.apply ℝ ℂ (vector d)).map_tsum
        (.of_norm_bounded (summable_derivativeMajorant (ha.inverseCoeff d))
          (norm_termDeriv_le _ · x))
    _ = series a x := tsum_congr hterm

/-! ## Descent to the torus and Haar means -/

open MeasureTheory
/-- The torus `(ℝ/ℤ)²`. -/
abbrev Torus := UnitAddCircle × UnitAddCircle

/-- The Haar probability measure on the torus. -/
@[expose] def torusMeasure : Measure Torus :=
  (AddCircle.haarAddCircle : Measure UnitAddCircle).prod AddCircle.haarAddCircle

/-- The Haar measure on the torus is a probability measure. -/
instance : IsProbabilityMeasure torusMeasure := by
  unfold torusMeasure
  infer_instance

/-- The Fourier mode on the torus. -/
@[expose] def torusMode (k : Frequency) : C(Torus, ℂ) where
  toFun z := AddCircle.fourier k.1 z.1 * AddCircle.fourier k.2 z.2
  continuous_toFun := ((AddCircle.fourier k.1).continuous.comp continuous_fst).mul
    ((AddCircle.fourier k.2).continuous.comp continuous_snd)

/-- Torus modes have modulus one. -/
theorem norm_torusMode (k : Frequency) (z : Torus) : ‖torusMode k z‖ = 1 := by
  simp [torusMode, AddCircle.fourier_apply, Circle.norm_coe]

/-- The Fourier series on the torus. -/
@[expose] def torusSeries (a : Frequency → ℂ) (z : Torus) : ℂ := ∑' k, a k * torusMode k z

/-- Plane modes are lifts of torus modes. -/
theorem mode_eq_torusMode (k : Frequency) (x : Plane) :
    mode k x = torusMode k ((x.1 : UnitAddCircle), (x.2 : UnitAddCircle)) := by
  change Complex.exp (phase k x) =
    AddCircle.fourier k.1 (x.1 : UnitAddCircle) * AddCircle.fourier k.2 (x.2 : UnitAddCircle)
  rw [phase_formula, AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_one, div_one, omega]
  ring

/-- Plane series are lifts of torus series. -/
theorem series_eq_torusSeries (a : Frequency → ℂ) (x : Plane) :
    series a x = torusSeries a ((x.1 : UnitAddCircle), (x.2 : UnitAddCircle)) :=
  tsum_congr (fun k ↦ congrArg (fun z ↦ a k * z) (mode_eq_torusMode k x))

/-- Integers vanish in `ℝ/ℤ`. -/
theorem circle_int_eq_zero (m : ℤ) : (((m : ℝ) : UnitAddCircle)) = 0 := by norm_num

/-- A rapid torus series is continuous. -/
theorem continuous_torusSeries {a : Frequency → ℂ} (ha : Rapid a) :
    Continuous (torusSeries a) := by
  apply continuous_tsum (fun k ↦ continuous_const.fun_mul (torusMode k).continuous)
    ha.summable_norm
  intro k z
  simp only [norm_mul, norm_torusMode, mul_one, le_refl]

/-- The zeroth coefficient equals the normalized Haar integral. -/
theorem integral_torusSeries {a : Frequency → ℂ} (ha : Rapid a) :
    (∫ z, torusSeries a z ∂torusMeasure) = a 0 := by
  have hm (k : Frequency) :
      (∫ z, torusMode k z ∂torusMeasure) = if k = 0 then 1 else 0 := by
    change (∫ z : Torus, AddCircle.fourier k.1 z.1 * AddCircle.fourier k.2 z.2
      ∂(AddCircle.haarAddCircle : Measure UnitAddCircle).prod AddCircle.haarAddCircle) = _
    have hf (n : ℤ) : (∫ z : UnitAddCircle, AddCircle.fourier n z ∂AddCircle.haarAddCircle) =
        if n = 0 then 1 else 0 := by
      have h := (orthonormal_iff_ite.mp (AddCircle.orthonormal_fourier (T := (1 : ℝ)))) 0 n
      rw [ContinuousMap.inner_toLp] at h
      simpa [AddCircle.fourier_zero, eq_comm] using h
    rw [integral_prod_mul, hf, hf]
    by_cases h₁ : k.1 = 0 <;> by_cases h₂ : k.2 = 0 <;>
      simp [h₁, h₂, Prod.ext_iff]
  have hsum : Summable (fun k ↦ ∫ z, ‖a k * torusMode k z‖ ∂torusMeasure) := by
    simpa only [norm_mul, norm_torusMode, mul_one, integral_const,
      probReal_univ, one_smul] using ha.summable_norm
  unfold torusSeries
  have hi (k : Frequency) : Integrable (fun z ↦ a k * torusMode k z) torusMeasure :=
    (integrable_const (‖a k‖ : ℝ)).mono'
      (continuous_const.fun_mul (torusMode k).continuous).aestronglyMeasurable
      (.of_forall fun z ↦ by simp only [norm_mul, norm_torusMode, mul_one, le_refl])
  rw [← integral_tsum_of_summable_integral_norm hi hsum]
  simp only [integral_const_mul, hm]
  simp only [mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single (0 : Frequency) (fun i hi ↦ by simp [hi])]
  simp

/-- Weighted absolute Fourier coefficient seminorm. -/
@[expose] def coeffSeminorm (p : ℕ) (a : Frequency → ℂ) : ℝ :=
  ∑' k, weight k ^ p * ‖a k‖

/-- A series is bounded by the zeroth seminorm (both sums are `0` when the coefficients are not
absolutely summable). -/
theorem norm_series_le {a : Frequency → ℂ} (x : Plane) :
    ‖series a x‖ ≤ coeffSeminorm 0 a := by
  have hn : (fun k ↦ ‖a k * mode k x‖) = fun k ↦ ‖a k‖ := by
    funext k; rw [norm_mul, norm_mode, mul_one]
  by_cases hs : Summable fun k ↦ ‖a k‖
  · simpa only [series, coeffSeminorm, pow_zero, one_mul, norm_mul, norm_mode, mul_one] using
      norm_tsum_le_tsum_norm (by rw [hn]; exact hs : Summable fun k ↦ ‖a k * mode k x‖)
  · have ht : ¬ Summable fun k ↦ a k * mode k x := fun h ↦ hs (by
      have := summable_norm_iff.2 h
      rwa [hn] at this)
    simp only [series, coeffSeminorm, pow_zero, one_mul, tsum_eq_zero_of_not_summable ht,
      tsum_eq_zero_of_not_summable hs, norm_zero, le_refl]

/-! ## Parameters and support -/

/-- Inversion uses only the torus variable and preserves support in every
external parameter. No nonvanishing or convergence hypothesis is needed here. -/
theorem inverse_preserves_parameter_support {P : Type*} (d : Direction)
    (a : P → Frequency → ℂ) (S : Set P)
    (hsupport : ∀ p, p ∉ S → ∀ k, a p k = 0) :
    ∀ p, p ∉ S → ∀ x, directionalInverse d (a p) x = 0 := by
  intro p hp x
  simp [directionalInverse, series, inverseCoeff, hsupport p hp]

/-- The constructed directional inverse has zero normalized Haar mean. -/
theorem inverse_zero_mean (d : Direction) {a : Frequency → ℂ} (ha : Rapid a) :
    (∫ z, torusSeries (inverseCoeff d a) z ∂torusMeasure) = 0 := by
  rw [integral_torusSeries (ha.inverseCoeff d), inverseCoeff_zero]

/-- The directional inverse is lattice periodic. -/
theorem directionalInverse_periodic (d : Direction) (a : Frequency → ℂ)
    (x : Plane) (m n : ℤ) :
    directionalInverse d a (x.1 + m, x.2 + n) = directionalInverse d a x := by
  rw [directionalInverse, series_eq_torusSeries, series_eq_torusSeries]
  simp only [AddCircle.coe_add, circle_int_eq_zero, add_zero]

end NavierStokes.TorusInverse
