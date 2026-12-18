/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TorusFourier.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Statement
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Fourier modes and the frequency cutoff on the unit torus

The frequency cutoff `TorusEuler.smoothFourierCutoff` sends a function `g` on the unit torus to the
sum over `|k| ≤ 2Λ` of `ψ(k/Λ) ĝ(k) e^{2πi k·x}`. `TorusEuler.mFourierCoeff_smoothFourierCutoff`:
for `Λ > 0`, a symbol `ψ` that vanishes outside the ball of radius two and `g` with values in a
complex Banach space, the `k`-th Fourier coefficient of the cutoff of `g` is `ψ(k/Λ) ĝ(k)`. The
quotient map from `ℝ³`, the modes and trigonometric polynomials are defined here too. More than a
hundred modules use this file, starting with `Euler.Torus.Fourier.Convolution` and
`Euler.Torus.Fourier.TorusLerayModes`.

## Motivation

How is the frequency cutoff `S_Λ` of Appendix B of the paper defined when a field on the torus is a
periodic function on `ℝ³`? This module sets up the Fourier analysis of the library on the unit
torus: the quotient map, the modes `e^{2πi k·x}`, trigonometric polynomials and the cutoff of Lemma
B.1. Subsection 5.7 of the paper truncates the approximate solution of each step with this cutoff to
obtain the next parent (Proposition 5.11), and the proof of Theorem 1.1 does this at every step.

## The idea

The torus is the product of three circles of length one, and a point of `ℝ³` is sent to its class
coordinate by coordinate. The integral of a function on the torus for the normalized Haar measure
equals the integral of its lift over the cube `[-1/2, 1/2]³`. This is the cell of the statement
file, so Fourier coefficients and means can be computed on the cell. The mode of frequency `k ∈ ℤ³`
is `x ↦ e^{2πi k·x}`, and a derivative in the coordinate direction `i` multiplies it by `2πi kᵢ`.
The cutoff multiplies the `k`-th Fourier coefficient by `ψ(k/Λ)` and sums the modes with `|k| ≤ 2Λ`.
This is a finite sum, so the result is a trigonometric polynomial. It is smooth, and when `ψ` is
even the change of index `k ↦ -k` shows that the cutoff of an odd field is odd and the cutoff of a
real field is real.

## Main results

* **definition** `TorusEuler.toUnitTorus`: the quotient map from `ℝ³` to the unit torus `(ℝ/ℤ)³`.
  Two points have the same image exactly when they differ by an integer vector
  (`TorusEuler.toUnitTorus_eq_iff`), and a periodic function on `ℝ³` is a unique function on the
  torus composed with this map (`TorusEuler.SpatiallyPeriodic.existsUnique_torusFunction`).
* **lemma** `TorusEuler.torusIntegral_eq_centeredCell`: for every function on the torus with values
  in a real normed space, the integral for the normalized Haar measure equals the integral of the
  lift over the cube `[-1/2, 1/2]³`.
* **definition** `TorusEuler.fourierMode`: the mode `x ↦ e^{2πi k·x}` of frequency `k ∈ ℤ³` on `ℝ³`.
* **definition** `TorusEuler.finiteFourierSum`: the trigonometric polynomial with a finite set of
  frequencies and coefficients in a complex normed space.
* **definition** `TorusEuler.smoothFourierCutoff`: the cutoff `S_Λ` of Appendix B, the sum over
  `|k| ≤ 2Λ` of `ψ(k/Λ) ĝ(k) e^{2πi k·x}`, for any symbol `ψ`, any real `Λ` and any function `g` on
  the torus with values in a complex normed space.
* **lemma** `TorusEuler.mFourierCoeff_smoothFourierCutoff`: for `Λ > 0`, a symbol that vanishes
  outside the closed ball of radius two and values in a complex Banach space, the `k`-th Fourier
  coefficient of the cutoff of `g` is `ψ(k/Λ) ĝ(k)`, for every `k ∈ ℤ³`.
* **lemma** `TorusEuler.mFourierCoeff_smoothFourierCutoff_eq_zero`: for every symbol and every `g`,
  the Fourier coefficients of the cutoff vanish for `|k| > 2Λ`.
* **lemma** `TorusEuler.smoothFourierCutoff_neg_arg`: for an even symbol, `g(-z) = c g(z)` with a
  real `c` implies the same identity for the cutoff. So the cutoff of an odd field is odd.
* **lemma** `TorusEuler.conj_smoothFourierCutoff_of_real`: for an even symbol, the cutoff of a
  real-valued scalar function is real-valued.

## Relations

The module uses the statement file `Euler.Torus.Statement` (`Vec3`, `latticeVector`,
`SpatiallyPeriodic`, `centeredCell`) and Mathlib's unit torus with its characters `mFourier` and
coefficients `mFourierCoeff`. Every module of this folder builds on it:
`Euler.Torus.Fourier.TorusLerayModes` (the Leray projection on trigonometric polynomials),
`Euler.Torus.Fourier.Convolution` and `Euler.Torus.Fourier.CutoffBounds` (the cutoff as a
convolution with a kernel), `Euler.Torus.Fourier.TruncatedParentAdmissibility` (the real cutoff of a
velocity is odd and real). The folder `Endpoint` uses the quotient map, the measure and the modes
for the Leray projection and its multiplier bounds. `Euler.Torus.Paper.AppendixB` states the
frequency support and the parity of Lemma B.1 (`TorusEuler.paperLemmaB1_cutoff_support_parity`) from
`mFourierCoeff_smoothFourierCutoff_eq_zero` and `smoothFourierCutoff_neg_arg`.

## What stays open

No estimate is proved here. The bounds of Lemma B.1 (the operator norms, the Bernstein inequality
(B.1) and the tail bound (B.2)) are in `Euler.Torus.Fourier.CutoffBounds` and
`Euler.Torus.Fourier.HolderTail`. The paper fixes a radial symbol with values in `[0, 1]` that is
one on the unit ball and supported in the ball of radius two. The definition here takes any function
`ψ`: the formula for the coefficients needs that `ψ` vanishes outside the ball of radius two, and
parity and reality need that `ψ` is even. That `ψ` is one on the unit ball enters later: in the
moment conditions of `Euler.Torus.Fourier.KernelMoments` and in the Bernstein inequality of
`Euler.Torus.Fourier.CutoffBounds`.
-/

@[expose] public section

open MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate ContDiff

namespace TorusEuler

noncomputable section

/-- The quotient map from `ℝ³` to the unit torus `(ℝ/ℤ)³`: each coordinate is sent to its class
modulo one. The statement file represents a field on the torus by a periodic function on `ℝ³`, and
such a function is a function on the torus composed with this map
(`SpatiallyPeriodic.existsUnique_torusFunction`). All Fourier analysis of the library passes through
it. -/
def toUnitTorus (x : Vec3) : UnitAddTorus (Fin 3) :=
  fun i => (x i : UnitAddCircle)

/-- Every point of the unit torus is the class of a point of `ℝ³`. -/
theorem toUnitTorus_surjective : Function.Surjective toUnitTorus := by
  intro z
  have h i : ∃ t : ℝ, (t : UnitAddCircle) = z i :=
    QuotientAddGroup.mk_surjective (z i)
  choose x hx using h
  exact ⟨WithLp.toLp 2 x, funext hx⟩

/-- The quotient map to the unit torus commutes with negation. -/
theorem toUnitTorus_neg (x : Vec3) : toUnitTorus (-x) = -toUnitTorus x := by
  funext i
  change ((-(x i) : ℝ) : UnitAddCircle) = -(x i : UnitAddCircle)
  exact AddCircle.coe_neg (p := (1 : ℝ)) (x := x i)

/-- Two points of `ℝ³` have the same class in the unit torus exactly when they differ by a vector of
the integer lattice. -/
theorem toUnitTorus_eq_iff (x y : Vec3) :
    toUnitTorus x = toUnitTorus y ↔ ∃ n : Fin 3 → ℤ, x = y + latticeVector n := by
  constructor
  · intro h
    have hcoord (i : Fin 3) : ∃ n : ℤ, (n : ℝ) = x i - y i := by
      have hz : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, sub_eq_zero]
        exact congrFun h i
      simpa [zsmul_one] using (AddCircle.coe_eq_zero_iff 1).mp hz
    choose n hn using hcoord
    exact ⟨n, PiLp.ext fun i => by
      change x i = y i + (n i : ℝ)
      rw [hn]
      ring⟩
  · rintro ⟨n, rfl⟩
    funext i
    change ((y i + (n i : ℝ) : ℝ) : UnitAddCircle) = (y i : UnitAddCircle)
    rw [AddCircle.coe_add, add_eq_left]
    exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨n i, by simp⟩

/-- A periodic function on the lift determines a function on the quotient. -/
theorem SpatiallyPeriodic.existsUnique_torusFunction {α : Type*} {f : Vec3 → α}
    (hf : SpatiallyPeriodic f) :
    ∃! g : UnitAddTorus (Fin 3) → α, ∀ x, g (toUnitTorus x) = f x := by
  classical
  let g : UnitAddTorus (Fin 3) → α := fun z => f (toUnitTorus_surjective z).choose
  have hg (x : Vec3) : g (toUnitTorus x) = f x := by
    obtain ⟨n, hn⟩ := (toUnitTorus_eq_iff _ _).mp
      (toUnitTorus_surjective (toUnitTorus x)).choose_spec
    change f (toUnitTorus_surjective (toUnitTorus x)).choose = f x
    rw [hn, hf]
  refine ⟨g, hg, fun g' hg' => ?_⟩
  funext z
  obtain ⟨x, rfl⟩ := toUnitTorus_surjective z
  exact (hg' x).trans (hg x).symm

/-- Product Haar probability measure on the unit three-torus. -/
def unitTorusMeasure : Measure (UnitAddTorus (Fin 3)) :=
  Measure.pi fun _ : Fin 3 => AddCircle.haarAddCircle

/-- The integral of a function on the unit torus for the normalized Haar measure equals the integral
of its lift over the centered cube `[-1/2, 1/2]³` for Lebesgue measure. No integrability is assumed,
since both sides are Bochner integrals. This identifies the mean over the torus with the mean over
the cell of the statement file, so that Fourier coefficients and pressure means can be computed on
the cell. The proof uses Mathlib's formula for the torus integral as an integral over a half-open
unit box, replaces that box by the closed cube, which differs from it by a null set, and passes from
`Fin 3 → ℝ` to `Vec3` by a measure-preserving identification. -/
theorem torusIntegral_eq_centeredCell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : UnitAddTorus (Fin 3) → E) :
    ∫ z, g z ∂unitTorusMeasure = ∫ x in centeredCell, g (toUnitTorus x) := by
  let box (s : Set ℝ) : Set (Fin 3 → ℝ) := pi univ (fun _ => s)
  have hcell : IsClosed (box (Icc (-(1 / 2 : ℝ)) (1 / 2))) :=
    isClosed_set_pi fun _ _ => isClosed_Icc
  have hpres := (PiLp.volume_preserving_ofLp (Fin 3)).restrict_preimage hcell.measurableSet
  have hpre : WithLp.ofLp ⁻¹' box (Icc (-(1 / 2 : ℝ)) (1 / 2)) = centeredCell := by
    ext x
    simp only [mem_preimage, box, mem_pi, mem_univ, true_implies, centeredCell, mem_ofPred_eq]
  rw [hpre] at hpres
  calc
    _ = ∫ y in box (Icc (-(1 / 2 : ℝ)) (1 / 2)), g (fun i => (y i : UnitAddCircle)) := by
      rw [show (∫ z, g z ∂unitTorusMeasure) =
        ∫ (y : Fin 3 → ℝ) in {y | ∀ i, y i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)},
          g (fun i => (y i : UnitAddCircle)) from integral_preimage g (fun _ => -(1 / 2 : ℝ))]
      have hbox : {x : Fin 3 → ℝ | ∀ i, x i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} =
          box (Ioc (-(1 / 2 : ℝ)) (1 / 2)) := by
        norm_num [box, Set.pi]
      rw [hbox]
      have hrestrict :
          (volume : Measure (Fin 3 → ℝ)).restrict (box (Ioc (-(1 / 2 : ℝ)) (1 / 2))) =
            volume.restrict (box (Icc (-(1 / 2 : ℝ)) (1 / 2))) := by
        change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)).restrict _ =
          (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)).restrict _
        dsimp only [box]
        rw [Measure.restrict_pi_pi, Measure.restrict_pi_pi]
        simp only [restrict_Ioc_eq_restrict_Icc]
      rw [hrestrict]
    _ = _ := (hpres.integral_comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
      (fun y => g (fun i => (y i : UnitAddCircle)))).symm

/-- The Fourier mode of frequency `k ∈ ℤ³` on the periodic lift, `fourierMode k x = e^{2πi k·x}`
(`fourierMode_eq_exp`). It is Mathlib's character `mFourier k` of the unit torus composed with the
quotient map. The cutoff and every multiplier of the library are sums of these modes. -/
def fourierMode (k : Fin 3 → ℤ) (x : Vec3) : ℂ := mFourier k (toUnitTorus x)

/-- The Fourier coefficient of a function on the unit torus is the integral over the centered cube
of its lift against the mode of the opposite frequency: `ĝ(k) = ∫ e^{-2πi k·x} g(x) dx`. -/
theorem fourierCoeff_eq_centeredCell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : UnitAddTorus (Fin 3) → E) (k : Fin 3 → ℤ) :
    mFourierCoeff g k = ∫ x in centeredCell, fourierMode (-k) x • g (toUnitTorus x) :=
  torusIntegral_eq_centeredCell (fun z => mFourier (-k) z • g z)

/-- Every Fourier mode is periodic on `ℝ³` with respect to the integer lattice. -/
theorem spatiallyPeriodic_fourierMode (k : Fin 3 → ℤ) : SpatiallyPeriodic (fourierMode k) := by
  intro n x
  rw [fourierMode, fourierMode, (toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩]

private def fourierPhase (k : Fin 3 → ℤ) : Vec3 →L[ℝ] ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ (latticeVector k)))

private theorem fourierPhase_apply (k : Fin 3 → ℤ) (x : Vec3) :
    fourierPhase k x = 2 * (Real.pi : ℂ) * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ) := by
  simp [fourierPhase, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, latticeVector,
    mul_comm]

/-- The mode of frequency `k` is the exponential `e^{2πi k·x}`, with `k·x` written as the sum of the
products of the coordinates. -/
theorem fourierMode_eq_exp (k : Fin 3 → ℤ) (x : Vec3) :
    fourierMode k x =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ i, (k i : ℂ) * (x i : ℂ)) := by
  rw [Finset.mul_sum, Complex.exp_sum]
  simp only [fourierMode, mFourier, ContinuousMap.coe_mk, toUnitTorus, AddCircle.fourier_coe_apply,
    Complex.ofReal_one, div_one, mul_assoc]

private theorem fourierMode_eq_exp_phase (k : Fin 3 → ℤ) (x : Vec3) :
    fourierMode k x = Complex.exp (fourierPhase k x) := by
  rw [fourierMode_eq_exp, fourierPhase_apply]

/-- Every Fourier mode has modulus one at every point. -/
theorem norm_fourierMode (k : Fin 3 → ℤ) (x : Vec3) : ‖fourierMode k x‖ = 1 := by
  simp only [fourierMode, mFourier, AddCircle.fourier_apply, ContinuousMap.coe_mk, norm_prod,
    Circle.norm_coe, Finset.prod_const_one]

/-- Every Fourier mode is a smooth function on `ℝ³`. -/
theorem contDiff_fourierMode (k : Fin 3 → ℤ) : ContDiff ℝ ∞ (fourierMode k) := by
  have h : fourierMode k = Complex.exp ∘ fourierPhase k :=
    funext (fourierMode_eq_exp_phase k)
  rw [h]
  exact Complex.contDiff_exp.comp (fourierPhase k).contDiff

private theorem hasFDerivAt_fourierMode (k : Fin 3 → ℤ) (x : Vec3) :
    HasFDerivAt (fourierMode k) (fourierMode k x • fourierPhase k) x := by
  have h : fourierMode k = Complex.exp ∘ fourierPhase k :=
    funext (fourierMode_eq_exp_phase k)
  rw [h]
  have hd := ((Complex.hasDerivAt_exp (fourierPhase k x)).hasFDerivAt.restrictScalars ℝ).comp x
    (fourierPhase k).hasFDerivAt
  refine hd.congr_fderiv ?_
  ext v
  simp [mul_comm]

/-- Differentiation of a mode along a constant vector multiplies it by its
frequency paired with that vector. -/
theorem fderiv_fourierMode (k : Fin 3 → ℤ) (x v : Vec3) :
    fderiv ℝ (fourierMode k) x v =
      (2 * (Real.pi : ℂ) * Complex.I * ∑ i, (k i : ℂ) * (v i : ℂ)) * fourierMode k x := by
  rw [(hasFDerivAt_fourierMode k x).fderiv]
  simp only [smul_apply, smul_eq_mul, fourierPhase_apply]
  ac_rfl

/-- The symbol of the (i)-th coordinate derivative on a unit-torus mode. -/
def fourierDerivativeSymbol (k : Fin 3 → ℤ) (i : Fin 3) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * (k i : ℂ)

/-- The derivative of the mode of frequency `k` in the coordinate direction `i` is the mode
multiplied by the symbol `2πi kᵢ`. -/
theorem fderiv_fourierMode_single (k : Fin 3 → ℤ) (x : Vec3) (i : Fin 3) :
    fderiv ℝ (fourierMode k) x (EuclideanSpace.single i 1) =
      fourierDerivativeSymbol k i * fourierMode k x := by
  rw [(hasFDerivAt_fourierMode k x).fderiv]
  simp [fourierPhase, fourierDerivativeSymbol, EuclideanSpace.inner_single_right,
    latticeVector, mul_comm]

/-- The integer frequencies in the closed Euclidean ball of radius `R`. -/
def frequencyBand (R : ℝ) : Finset (Fin 3 → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-⌈R⌉) ⌈R⌉).filter
    (fun k => ‖latticeVector k‖ ≤ R)

/-- An integer frequency belongs to the band of radius `R` exactly when its Euclidean norm is at
most `R`. -/
@[simp] theorem mem_frequencyBand (R : ℝ) (k : Fin 3 → ℤ) :
    k ∈ frequencyBand R ↔ ‖latticeVector k‖ ≤ R := by
  classical
  rw [frequencyBand, Finset.mem_filter]
  refine ⟨And.right, fun hk => ⟨Fintype.mem_piFinset.mpr fun i => ?_, hk⟩⟩
  apply Finset.mem_Icc.mpr
  rw [← abs_le]
  apply (Int.cast_le (R := ℝ)).mp
  rw [Int.cast_abs]
  have hc : |(k i : ℝ)| ≤ ‖latticeVector k‖ :=
    PiLp.norm_apply_le (latticeVector k) i
  exact hc.trans (hk.trans (Int.le_ceil R))

/-- The lattice vector of a negated integer frequency is the negative of its lattice vector. -/
theorem latticeVector_neg (k : Fin 3 → ℤ) : latticeVector (-k) = -latticeVector k :=
  PiLp.ext fun i => Int.cast_neg (k i)

/-- The band of radius `R` is symmetric: it contains `-k` exactly when it contains `k`. -/
theorem mem_frequencyBand_neg (R : ℝ) (k : Fin 3 → ℤ) :
    -k ∈ frequencyBand R ↔ k ∈ frequencyBand R := by
  simp only [mem_frequencyBand, latticeVector_neg, norm_neg]

/-- The character of frequency `k` at the point `-z` is the character of frequency `-k` at `z`. -/
theorem mFourier_neg_arg (k : Fin 3 → ℤ) (z : UnitAddTorus (Fin 3)) :
    mFourier k (-z) = mFourier (-k) z := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, AddCircle.fourier_apply, zsmul_neg, neg_zsmul]

/-- The product measure on the unit torus is an additive Haar measure. -/
instance : Measure.IsAddHaarMeasure unitTorusMeasure :=
  inferInstanceAs (Measure.IsAddHaarMeasure
    (Measure.pi (fun _ : Fin 3 => (AddCircle.haarAddCircle : Measure UnitAddCircle))))

/-- The product measure on the unit torus has total mass one. -/
instance : IsProbabilityMeasure unitTorusMeasure :=
  inferInstanceAs (IsProbabilityMeasure
    (Measure.pi (fun _ : Fin 3 => (AddCircle.haarAddCircle : Measure UnitAddCircle))))

/-- The Fourier power basis has Kronecker coefficients for the normalized
product Haar measure. -/
theorem integral_fourier_pair (k j : Fin 3 → ℤ) :
    (∫ z, mFourier (-k) z * mFourier j z ∂unitTorusMeasure) =
      if k = j then 1 else 0 := by
  classical
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 3))) k j
  change inner ℂ ((mFourier k).toLp 2 unitTorusMeasure ℂ)
    ((mFourier j).toLp 2 unitTorusMeasure ℂ) = _ at h
  rw [MeasureTheory.ContinuousMap.inner_toLp] at h
  simpa only [← mFourier_neg, mul_comm (mFourier j _)] using h

section ComplexValues

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The trigonometric polynomial `Σ_{k ∈ s} e^{2πi k·x} a k` with frequencies in a finite set `s`
and coefficients `a k` in a complex normed space, as a function on the unit torus: the synthesis of
a field from a finite list of Fourier coefficients. The frequency cutoff, the Leray projection on
modes and the truncated parent of each step are of this form. -/
def finiteFourierSum (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → E)
    (z : UnitAddTorus (Fin 3)) : E :=
  ∑ k ∈ s, mFourier k z • a k

/-- The lift to `ℝ³` of a trigonometric polynomial is smooth. -/
theorem contDiff_lift_finiteFourierSum (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → E) :
    ContDiff ℝ ∞ (fun x => finiteFourierSum s a (toUnitTorus x)) := by
  change ContDiff ℝ ∞ (fun x => ∑ k ∈ s, fourierMode k x • a k)
  exact ContDiff.sum fun k _ => (contDiff_fourierMode k).smul contDiff_const

/-- The derivative in the coordinate direction `i` of the lift of a trigonometric polynomial is the
trigonometric polynomial whose coefficients are multiplied by the symbols `2πi kᵢ`. -/
theorem fderiv_lift_finiteFourierSum_single (s : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → E)
    (x : Vec3) (i : Fin 3) :
    fderiv ℝ (fun x => finiteFourierSum s a (toUnitTorus x)) x (EuclideanSpace.single i 1) =
      finiteFourierSum s (fun k => fourierDerivativeSymbol k i • a k) (toUnitTorus x) := by
  change fderiv ℝ (fun x => ∑ k ∈ s, fourierMode k x • a k) x (EuclideanSpace.single i 1) =
    ∑ k ∈ s, fourierMode k x • (fourierDerivativeSymbol k i • a k)
  have hd := HasFDerivAt.fun_sum (u := s)
    (fun k _ => (hasFDerivAt_fourierMode k x).smul_const (a k))
  rw [hd.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.smulRight_apply, ← (hasFDerivAt_fourierMode k x).fderiv,
    fderiv_fourierMode_single, ← smul_smul]
  exact smul_comm _ _ _

/-- A finite band symmetric in frequency transfers parity of coefficients to
parity of the synthesized field. -/
theorem finiteFourierSum_neg_arg (R : ℝ) (a : (Fin 3 → ℤ) → E) (c : ℝ)
    (ha : ∀ k, a (-k) = c • a k) (z : UnitAddTorus (Fin 3)) :
    finiteFourierSum (frequencyBand R) a (-z) =
      c • finiteFourierSum (frequencyBand R) a z := by
  classical
  rw [finiteFourierSum, finiteFourierSum, Finset.smul_sum]
  refine Finset.sum_bij' (fun k _ => -k) (fun k _ => -k) (fun k hk => ?_) (fun k hk => ?_)
    (fun k _ => neg_neg k) (fun k _ => neg_neg k) (fun k _ => ?_)
  · exact (mem_frequencyBand_neg R k).mpr hk
  · exact (mem_frequencyBand_neg R k).mpr hk
  · rw [mFourier_neg_arg, smul_comm c (mFourier (-k) z)]
    exact congrArg ((mFourier (-k) z) • ·) (by simpa only [neg_neg] using ha (-k))

/-- If `g(-z) = c g(z)` for a real number `c`, then the Fourier coefficients satisfy
`ĝ(-k) = c ĝ(k)`. With `c = 1` or `c = -1` this is the parity of the coefficients of an even or an
odd function. -/
theorem mFourierCoeff_neg_of_parity {g : UnitAddTorus (Fin 3) → E} (c : ℝ)
    (hg : ∀ z, g (-z) = c • g z) (k : Fin 3 → ℤ) :
    mFourierCoeff g (-k) = c • mFourierCoeff g k := by
  let f := fun z : UnitAddTorus (Fin 3) => mFourier k z • g z
  have hneg : MeasurePreserving (fun z : UnitAddTorus (Fin 3) => -z)
      unitTorusMeasure unitTorusMeasure :=
    AddMonoidHom.measurePreserving (f := -AddMonoidHom.id (UnitAddTorus (Fin 3)))
      continuous_neg neg_involutive.surjective rfl
  have h := hneg.integral_comp
    (MeasurableEquiv.neg (UnitAddTorus (Fin 3))).measurableEmbedding f
  change (∫ z, mFourier (-(-k)) z • g z ∂unitTorusMeasure) =
    c • ∫ z, mFourier (-k) z • g z ∂unitTorusMeasure
  rw [neg_neg, ← h, ← integral_smul]
  congr 1
  funext z
  simp only [f, mFourier_neg_arg, hg]
  exact smul_comm (mFourier (-k) z) c (g z)

/-- The Fourier coefficient at `k` of a trigonometric polynomial with frequencies in `s` is its
coefficient `a k` when `k ∈ s` and zero otherwise, by the orthonormality of the modes. The values
are in a complex Banach space. -/
theorem mFourierCoeff_finiteFourierSum [CompleteSpace E] (s : Finset (Fin 3 → ℤ))
    (a : (Fin 3 → ℤ) → E) (k : Fin 3 → ℤ) :
    mFourierCoeff (finiteFourierSum s a) k = if k ∈ s then a k else 0 := by
  classical
  change (∫ z, mFourier (-k) z • finiteFourierSum s a z ∂unitTorusMeasure) = _
  simp only [finiteFourierSum, Finset.smul_sum, smul_smul]
  rw [integral_finsetSum s]
  · simp_rw [integral_smul_const, integral_fourier_pair, ite_smul, one_smul, zero_smul]
    exact Finset.sum_ite_eq s k a
  · intro j _
    have hc : Continuous (fun z => (mFourier (-k) z * mFourier j z) • a j) :=
      ((mFourier (-k)).continuous.mul (mFourier j).continuous).smul continuous_const
    simpa using (hc.continuousOn.integrableOn_compact (μ := unitTorusMeasure) isCompact_univ)

/-- The frequency cutoff `S_Λ` of Appendix B of the paper, as the finite Fourier synthesis of its
multiplier: `smoothFourierCutoff ψ Λ g` is the trigonometric polynomial `Σ ψ(k/Λ) ĝ(k) e^{2πi k·x}`
over the integer frequencies with `|k| ≤ 2Λ`, for a function `g` on the unit torus with values in a
complex normed space. Subsection 5.7 of the paper applies it to the approximate solution of a step
to obtain the next parent. The definition takes any symbol `ψ` and any `Λ`; it is the multiplier
with symbol `ψ(k/Λ)` when `ψ` vanishes outside the ball of radius two
(`mFourierCoeff_smoothFourierCutoff`). -/
def smoothFourierCutoff (ψ : Vec3 → ℝ) (Λ : ℝ) (g : UnitAddTorus (Fin 3) → E) :
    UnitAddTorus (Fin 3) → E :=
  finiteFourierSum (frequencyBand (2 * Λ))
    (fun k => ψ (Λ⁻¹ • latticeVector k) • mFourierCoeff g k)

/-- The lift to `ℝ³` of a cutoff field is smooth, for every symbol, every `Λ` and every function
`g`, because the cutoff is a finite sum of modes. -/
theorem contDiff_lift_smoothFourierCutoff (ψ : Vec3 → ℝ) (Λ : ℝ)
    (g : UnitAddTorus (Fin 3) → E) :
    ContDiff ℝ ∞ (fun x => smoothFourierCutoff ψ Λ g (toUnitTorus x)) :=
  contDiff_lift_finiteFourierSum _ _

/-- The cutoff is the Fourier multiplier with symbol `ψ(k/Λ)`: for `Λ > 0` and a symbol `ψ` that
vanishes outside the closed ball of radius two, the Fourier coefficient at every `k ∈ ℤ³` of
`smoothFourierCutoff ψ Λ g` is `ψ(k/Λ) ĝ(k)`. The values are in a complex Banach space.
`Euler.Torus.Fourier.CutoffBounds` uses this to identify the cutoff with the convolution by the
kernel. The proof reads off the coefficients of a finite sum of modes; outside the band `|k| ≤ 2Λ`
both sides vanish because `ψ(k/Λ) = 0` there. -/
theorem mFourierCoeff_smoothFourierCutoff [CompleteSpace E] {ψ : Vec3 → ℝ} {Λ : ℝ}
    (hΛ : 0 < Λ) (hψ : ∀ x, 2 < ‖x‖ → ψ x = 0)
    (g : UnitAddTorus (Fin 3) → E) (k : Fin 3 → ℤ) :
    mFourierCoeff (smoothFourierCutoff ψ Λ g) k =
      ψ (Λ⁻¹ • latticeVector k) • mFourierCoeff g k := by
  classical
  rw [smoothFourierCutoff, mFourierCoeff_finiteFourierSum]
  by_cases hk : k ∈ frequencyBand (2 * Λ)
  · simp [hk]
  · have hscaled : 2 < ‖Λ⁻¹ • latticeVector k‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΛ), ← div_eq_inv_mul,
        lt_div_iff₀ hΛ]
      simpa using hk
    simp [hk, hψ _ hscaled]

/-- The cutoff has frequencies at most `2Λ`: the Fourier coefficient of `smoothFourierCutoff ψ Λ g`
at `k` is zero when `|k| > 2Λ`, for every symbol and every `g` with values in a complex Banach
space. This is the frequency support in Lemma B.1 of the paper, and `Euler.Torus.Paper.AppendixB`
states it in that form. The proof reads off the coefficients of a finite sum of modes. -/
theorem mFourierCoeff_smoothFourierCutoff_eq_zero [CompleteSpace E] (ψ : Vec3 → ℝ) (Λ : ℝ)
    (g : UnitAddTorus (Fin 3) → E) {k : Fin 3 → ℤ} (hk : 2 * Λ < ‖latticeVector k‖) :
    mFourierCoeff (smoothFourierCutoff ψ Λ g) k = 0 := by
  classical
  rw [smoothFourierCutoff, mFourierCoeff_finiteFourierSum]
  simp [not_le.mpr hk]

/-- The cutoff with an even symbol preserves parity: if `g(-z) = c g(z)` for a real `c`, then the
cutoff of `g` has the same property. With `c = -1` the cutoff of an odd field is odd, which is the
parity clause of Lemma B.1 of the paper; the truncated parent of each step is odd for this reason.
The proof changes the summation index `k` to `-k`, under which the band, the symbol and the relation
between the coefficients keep their form. -/
theorem smoothFourierCutoff_neg_arg {ψ : Vec3 → ℝ} (hψ : Function.Even ψ) (Λ : ℝ)
    {g : UnitAddTorus (Fin 3) → E} (c : ℝ) (hg : ∀ z, g (-z) = c • g z)
    (z : UnitAddTorus (Fin 3)) :
    smoothFourierCutoff ψ Λ g (-z) = c • smoothFourierCutoff ψ Λ g z := by
  apply finiteFourierSum_neg_arg
  intro k
  rw [latticeVector_neg, smul_neg, hψ, mFourierCoeff_neg_of_parity c hg, smul_comm]

end ComplexValues

/-- The Fourier coefficient at `k` of the complex conjugate of a scalar function is the conjugate of
the coefficient of the function at `-k`. -/
theorem mFourierCoeff_conj (g : UnitAddTorus (Fin 3) → ℂ) (k : Fin 3 → ℤ) :
    mFourierCoeff (fun z => conj (g z)) k = conj (mFourierCoeff g (-k)) := by
  change (∫ z, mFourier (-k) z * conj (g z) ∂unitTorusMeasure) =
    conj (∫ z, mFourier (-(-k)) z * g z ∂unitTorusMeasure)
  rw [neg_neg, ← integral_conj]
  simp only [mFourier_neg, map_mul]

/-- Real even symbols commute with complex conjugation. -/
theorem smoothFourierCutoff_conj {ψ : Vec3 → ℝ} (hψ : Function.Even ψ) (Λ : ℝ)
    (g : UnitAddTorus (Fin 3) → ℂ) (z : UnitAddTorus (Fin 3)) :
    smoothFourierCutoff ψ Λ (fun z => conj (g z)) z =
      conj (smoothFourierCutoff ψ Λ g z) := by
  classical
  simp only [smoothFourierCutoff, finiteFourierSum, map_sum]
  refine Finset.sum_bij' (fun k _ => -k) (fun k _ => -k) (fun k hk => ?_) (fun k hk => ?_)
    (fun k _ => neg_neg k) (fun k _ => neg_neg k) (fun k _ => ?_)
  · exact (mem_frequencyBand_neg _ k).mpr hk
  · exact (mem_frequencyBand_neg _ k).mpr hk
  · simp only [latticeVector_neg, smul_neg, mFourierCoeff_conj, smul_eq_mul, Complex.real_smul,
      map_mul, Complex.conj_ofReal, mFourier_neg, starRingEnd_self_apply]
    rw [hψ (Λ⁻¹ • latticeVector k)]

/-- The cutoff of a real-valued scalar function with an even symbol is real-valued: if the conjugate
of `g` is `g`, the same holds for its cutoff. So a real field can be cut off through its
complexification without leaving the real fields
(`Euler.Torus.Fourier.TruncatedParentAdmissibility`). This is `smoothFourierCutoff_conj` applied to
a function that equals its conjugate. -/
theorem conj_smoothFourierCutoff_of_real {ψ : Vec3 → ℝ} (hψ : Function.Even ψ) (Λ : ℝ)
    {g : UnitAddTorus (Fin 3) → ℂ} (hg : ∀ z, conj (g z) = g z) (z : UnitAddTorus (Fin 3)) :
    conj (smoothFourierCutoff ψ Λ g z) = smoothFourierCutoff ψ Λ g z := by
  rw [← smoothFourierCutoff_conj hψ Λ, show (fun z => conj (g z)) = g from funext hg]

end

end TorusEuler
