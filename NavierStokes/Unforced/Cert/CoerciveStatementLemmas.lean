/-
Authors: Levent Alpöge, Tristan Buckmaster

The lemmas of this file come from modules of the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419), where each was proved in
several modules. They are included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.CoerciveStatement
public import NavierStokes.Unforced.Space.Coord
public import NavierStokes.Unforced.Space.Calculus
public import PDE.Analysis.Calculus.Deriv
public import PDE.Analysis.MeasureTheory.IntervalIntegral
public import PDE.Analysis.MeasureTheory.Product
public import PDE.Analysis.Scalar.Sums

/-!
# Basic lemmas on the definitions of `Cert/CoerciveStatement.lean`

These are the short facts about the definitions of the coercive statement that the proofs use again
and again: the rotation `axialRot` about the third axis, the squared amplitude `cnormSq`, the curl
and the mode average. For example `Breakdown.rot_norm` says that the rotation preserves the norm,
`‖axialRot φ y‖ = ‖y‖`, and `Breakdown.cnorm_nonneg` that `0 ≤ cnormSq x`.
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCoreModes` and
`NavierStokes.Unforced.Cert.CoerciveSmoothBase` are among the modules that use the most of them.

## Motivation

Which basic facts about the definitions of `NavierStokes.Unforced.Cert.CoerciveStatement` (The
coercive estimate of a certificate and its reduction to a multiplier inequality: statements) do the
proofs of the library use again and again? This module proves each of them once. The statement
module holds its definitions in the order of the statement file and has no lemma of this kind, so
they are collected here (question `unforced`).

## The idea

Each lemma is a short consequence of a definition: it unfolds the definition and closes the goal by
`simp`, `positivity`, `fun_prop` or a measurability argument, or by a computation of a few lines.
The definitions that occur most often in the statements are `Breakdown.axialRot`,
`Breakdown.cnormSq`, `Breakdown.unitVector`, `Breakdown.curlVec`, `Breakdown.curlOfGrad` and
`Breakdown.modeAverage`.

## Main results

* **general lemma** `Breakdown.cnorm_nonneg`: for a finite type `β` and every `x : β → ℂ`,
  `0 ≤ cnormSq x`, where `cnormSq x = ∑ b, ‖x b‖ ^ 2` (used in 67 modules).
* **general lemma** `Breakdown.rot_norm`: the rotation about the third coordinate axis preserves the
  norm: `‖axialRot φ y‖ = ‖y‖` for every angle `φ` and every `y` in `ℝ³` (used in 45 modules).
* **general lemma** `Breakdown.rot_coord2`: the rotation about the third coordinate axis keeps the
  third coordinate: `axialRot φ y 2 = y 2` for every angle `φ` and every `y` in `ℝ³` (used in 19
  modules).
* **general lemma** `Breakdown.continuous_axialRot_of`: if `a : Y → ℝ` and `w : Y → ℝ³` are
  continuous on a topological space `Y`, then the map `y ↦ axialRot (a y) (w y)` is continuous on
  `Y` (used in 18 modules).
* **general lemma** `Breakdown.rot_coord0`: for every angle `φ` and every `y` in `ℝ³`, the
  coordinate `0` of `axialRot φ y` is `cos φ * y 0 - sin φ * y 1` (used in 16 modules).
* **general lemma** `Breakdown.rot_coord1`: for every angle `φ` and every `y` in `ℝ³`, the
  coordinate `1` of `axialRot φ y` is `sin φ * y 0 + cos φ * y 1` (used in 16 modules).
* **general lemma** `Breakdown.abs_alternatingSymbol_le`: for all indices `i`, `j`, `l` in `Fin 3`,
  `|alternatingSymbol i j l| ≤ 1` (used in 15 modules).
* **general lemma** `Breakdown.axialRot_smul`: the rotation about the third coordinate axis commutes
  with scalar multiplication: `axialRot φ (a • y) = a • axialRot φ y` for all reals `φ`, `a` and
  every `y` in `ℝ³` (used in 14 modules).

There are 58 further lemmas of the same kind. Each has its own docstring.

* **definition** `Breakdown.vortField`, `Breakdown.negSumSecondPartials`, `Breakdown.termMu`,
  `Breakdown.epsWeight`; **general lemma** `Breakdown.ModeWeights.ind_le_one`,
  `Breakdown.norm_curlVec_le`, `Breakdown.curl_cnormSq_le`, `Breakdown.cnormSq_modeVel_scaledField`,
  `Breakdown.abs_curlVec_le` and 6 more, in the last section of the file: definitions and basic
  facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.Cert.CoerciveStatement`,
`NavierStokes.Unforced.Space.Coord` and `NavierStokes.Unforced.Space.Calculus`. 185 modules of the
library use at least one of its lemmas; those that use the most are
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsCoreModes`,
`NavierStokes.Unforced.Cert.CoerciveSmoothBase` and
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceMuTransport`.

## What stays open

Nothing is left unproved. The lemmas are specific to the definitions of the statement module and
have no use outside this library.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

/-- The map `curlGradOfSecondDeriv`, from complex arrays on `Fin 3 × Fin 3 × Fin 3` to arrays on
`Fin 3 × Fin 3`, is additive:
`curlGradOfSecondDeriv (h + h') il = curlGradOfSecondDeriv h il + curlGradOfSecondDeriv h' il`. -/
theorem tfCurlGrad_add (h h' : Fin 3 × Fin 3 × Fin 3 → ℂ) (il : Fin 3 × Fin 3) :
    curlGradOfSecondDeriv (h + h') il = curlGradOfSecondDeriv h il + curlGradOfSecondDeriv h' il := by
  simp only [curlGradOfSecondDeriv, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The map `curlGradOfSecondDeriv` is homogeneous: for every complex `c`, every array `h` and every
index pair `il`, `curlGradOfSecondDeriv (c • h) il = c * curlGradOfSecondDeriv h il`. -/
theorem tfCurlGrad_smul (c : ℂ) (h : Fin 3 × Fin 3 × Fin 3 → ℂ) (il : Fin 3 × Fin 3) :
    curlGradOfSecondDeriv (c • h) il = c * curlGradOfSecondDeriv h il := by
  simp only [curlGradOfSecondDeriv, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- For families `x`, `y` of complex numbers on a finite type,
`‖∑ b, x b * y b‖ ≤ Real.sqrt (cnormSq x) * Real.sqrt (cnormSq y)`. By the triangle inequality
and Cauchy-Schwarz for the moduli. -/
theorem tfNorm_sum_mul_le {β : Type*} [Fintype β] (x y : β → ℂ) :
    ‖∑ b, x b * y b‖ ≤ Real.sqrt (cnormSq x) * Real.sqrt (cnormSq y) := by
  refine (norm_sum_le _ _).trans ?_
  simpa [cnormSq, norm_mul] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun b => ‖x b‖) (fun b => ‖y b‖)

/-- The curl `curlOfGrad` of a `3 × 3` complex array is homogeneous:
`curlOfGrad (c • g) i = c * curlOfGrad g i` for every complex `c` and each component `i`. -/
theorem curlOfGrad_smul (c : ℂ) (g : Fin 3 × Fin 3 → ℂ) (i : Fin 3) :
    curlOfGrad (c • g) i = c * curlOfGrad g i := by
  simp only [curlOfGrad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- For a family `z` of complex numbers on a finite type, the real number `cnormSq z`, read in `ℂ`,
is `∑ b, z b * conj (z b)`. -/
theorem cnormSq_ofReal {ι : Type*} [Fintype ι] (z : ι → ℂ) :
    ((cnormSq z : ℝ) : ℂ) = ∑ b, z b * (starRingEnd ℂ) (z b) := by
  simp only [cnormSq, Complex.ofReal_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

section

open MeasureTheory

/-- The curl `curlOfGrad g i = ∑ j, ∑ l, alternatingSymbol i j l * g (l, j)` of a `3 × 3` complex
array is additive: `curlOfGrad (g + g') i = curlOfGrad g i + curlOfGrad g' i`. -/
theorem curlOfGrad_add (g g' : Fin 3 × Fin 3 → ℂ) (i : Fin 3) :
    curlOfGrad (g + g') i = curlOfGrad g i + curlOfGrad g' i := by
  simp only [curlOfGrad, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The curl `curlOfGrad` of a `3 × 3` complex array commutes with complex conjugation of the
entries: `curlOfGrad (star g) = star (curlOfGrad g)`. -/
theorem curlOfGrad_star (g : Fin 3 × Fin 3 → ℂ) : curlOfGrad (star g) = star (curlOfGrad g) := by
  funext i
  simp [curlOfGrad, alternatingSymbol]

/-- Complex conjugation of every entry does not change `cnormSq`: `cnormSq (star z) = cnormSq z` for
every family `z` of complex numbers on a finite type. -/
theorem cnormSq_star {β : Type*} [Fintype β] (z : β → ℂ) : cnormSq (star z) = cnormSq z := by
  simp [cnormSq]

/-- For every `ι : ℤ × ℤ`, every time `σ` and every point `y` of `ℝ³`, the mode `modeVel ι` of the
zero field at `(σ, y)` is zero. -/
theorem modeVel_zero (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : modeVel ι (fun _ _ => (0 : Space)) σ y = 0 := by
  funext i
  simp [modeVel, modeAverage, axialRot]

/-- The rotation about the third coordinate axis preserves the norm: `‖axialRot φ y‖ = ‖y‖` for
every angle `φ` and every `y` in `ℝ³`. By `sin φ ^ 2 + cos φ ^ 2 = 1`. -/
theorem rot_norm (φ : ℝ) (y : Space) : ‖axialRot φ y‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp [axialRot, unitVector]
  linear_combination (y 0 ^ 2 + y 1 ^ 2) * Real.sin_sq_add_cos_sq φ

end

section

open MeasureTheory
open scoped ContDiff

/-- For every continuous linear map `G` of `ℝ³`,
`‖curlVec G‖ ^ 2 = matSq G - ∑ i, ∑ j, G (unitVector j) i * G (unitVector i) j`: the squared
norm of the curl vector of `G` is the sum of the squares of its nine entries minus the trace of
`G ∘ G`. -/
theorem curl_norm_sq (G : Space →L[ℝ] Space) :
    ‖curlVec G‖ ^ 2 = matSq G
      - ∑ i : Fin 3, ∑ j : Fin 3, G (unitVector j) i * G (unitVector i) j := by
  simp only [EuclideanSpace.real_norm_sq_eq, curlVec, matSq, sum_unit_apply]
  simp only [Fin.sum_univ_three, alternatingSymbol]
  norm_num
  ring

/-- For every angle `φ` and every `y` in `ℝ³`, the coordinate `1` of `axialRot φ y` is
`sin φ * y 0 + cos φ * y 1`. -/
theorem rot_coord1 (φ : ℝ) (y : Space) : axialRot φ y 1 = Real.sin φ * y 0 + Real.cos φ * y 1 := by
  simp [axialRot, unitVector]

/-- For every angle `φ` and every `y` in `ℝ³`, the coordinate `0` of `axialRot φ y` is
`cos φ * y 0 - sin φ * y 1`. -/
theorem rot_coord0 (φ : ℝ) (y : Space) : axialRot φ y 0 = Real.cos φ * y 0 - Real.sin φ * y 1 := by
  simp [axialRot, unitVector]

end

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- For every continuous linear map `G` of `ℝ³` and every index `i`, the coordinate `i` of
`curlVec G` is `∑ j, ∑ l, alternatingSymbol i j l * G (unitVector j) l`. -/
theorem curlVec_apply (G : Space →L[ℝ] Space) (i : Fin 3) :
    curlVec G i = ∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol i j l * G (unitVector j) l := by
  fin_cases i <;> simp [curlVec, unitVector, Fin.sum_univ_three]

/-- The rotation about the third coordinate axis commutes with scalar multiplication:
`axialRot φ (a • y) = a • axialRot φ y` for all reals `φ`, `a` and every `y` in `ℝ³`. -/
theorem axialRot_smul (φ a : ℝ) (y : Space) : axialRot φ (a • y) = a • axialRot φ y := by
  ext i
  fin_cases i <;> simp [axialRot, unitVector] <;> ring

/-- If `f : ((ℝ × ℝ³) × ℝ) × ℝ → ℝ` is almost everywhere strongly measurable for the product of the
Lebesgue measures, then for every `ι` the map
`z ↦ modeAverage ι (fun τ φ _ => f ((z, τ), φ)) ()` is almost everywhere strongly measurable on
`ℝ × ℝ³`. An integral over `τ` and `φ` of a jointly measurable function is measurable in `z`. -/
theorem aestronglyMeasurable_modeAverage (ι : ℤ × ℤ) (f : ((ℝ × Breakdown.Space) × ℝ) × ℝ → ℝ)
    (hf : AEStronglyMeasurable f (((volume : Measure (ℝ × Breakdown.Space)).prod volume).prod volume)) :
    AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => modeAverage ι (fun τ φ (_ : Unit) => f ((z, τ), φ)) ())
      volume := by
  unfold modeAverage
  simp only [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  refine aestronglyMeasurable_const.mul ?_
  have hac : (((volume : Measure (ℝ × Breakdown.Space)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))).prod
      (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) ≪
      (((volume : Measure (ℝ × Breakdown.Space)).prod volume).prod volume) :=
    (Measure.AbsolutelyContinuous.rfl.prod (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)).prod
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have h1 : AEStronglyMeasurable (fun p : ((ℝ × Breakdown.Space) × ℝ) × ℝ =>
      Complex.exp (-(((2 * Real.pi * ι.1 * p.1.2 + ι.2 * p.2 : ℝ) : ℂ) * Complex.I)) * ((f p : ℝ) : ℂ))
      (((volume : Measure (ℝ × Breakdown.Space)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))).prod
        (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    refine (Continuous.aestronglyMeasurable (by fun_prop)).mul ?_
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable (hf.mono_ac hac)
  exact h1.integral_prod_right'.integral_prod_right'

/-- For every angle `φ`, every continuous linear map `G` of `ℝ³` and every index `i`, the sum
`∑ j, ∑ l, alternatingSymbol i j l * axialRot (-φ) (G (axialRot φ (unitVector j))) l` is the
coordinate `i` of `axialRot (-φ) (curlVec G)`. So the curl of the conjugate of `G` by the
rotation is the rotated curl of `G`. -/
theorem curlVec_conj (φ : ℝ) (G : Space →L[ℝ] Space) (i : Fin 3) :
    ∑ j : Fin 3, ∑ l : Fin 3, alternatingSymbol i j l * axialRot (-φ) (G (axialRot φ (unitVector j))) l
      = axialRot (-φ) (curlVec G) i := by
  have h := Real.sin_sq_add_cos_sq φ
  fin_cases i <;>
  simp [axialRot, curlVec, unitVector, Fin.sum_univ_three, alternatingSymbol, map_add, map_smul, Real.cos_neg, Real.sin_neg] <;>
  ring_nf
  linear_combination ((G (EuclideanSpace.single 0 1)) 1 - (G (EuclideanSpace.single 1 1)) 0) * h

/-- For all reals `φ`, `a`, every `x` in `ℝ³` and every index `i`,
`axialRot φ (a • x) i = a * axialRot φ x i`. -/
theorem axialRot_smul_apply (φ a : ℝ) (x : Space) (i : Fin 3) :
    axialRot φ (a • x) i = a * axialRot φ x i := by
  fin_cases i <;> simp [axialRot, unitVector] <;> ring

/-- For every set `T` of pairs of integers and every `ι : ℤ × ℤ`, `|PieceWeights.sgn T ι| ≤ 1`. The
sign `sgn T ι` is `1` if `ι ∈ T`, otherwise `-1` if `-ι ∈ T`, otherwise `0`. -/
theorem abs_sgn_le (T : Set (ℤ × ℤ)) (ι : ℤ × ℤ) : |PieceWeights.sgn T ι| ≤ 1 := by
  unfold PieceWeights.sgn
  split_ifs <;> norm_num

/-- The frequency `PieceWeights.frameFreq P a ι = 2 * π * ι.1 / P + a * ι.2` is odd in `ι`:
`frameFreq P a (-ι) = -frameFreq P a ι` for all reals `P`, `a` and every `ι : ℤ × ℤ`. -/
theorem frameFreq_neg (P a : ℝ) (ι : ℤ × ℤ) : PieceWeights.frameFreq P a (-ι) = -PieceWeights.frameFreq P a ι := by
  unfold PieceWeights.frameFreq
  simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
  ring

/-- For every set `T` of pairs of integers and every `ι : ℤ × ℤ`,
`|PieceWeights.sgn T ι| = ModeWeights.ind (PieceWeights.inPiece T ι)`: the absolute value of the
sign is `1` if `ι ∈ T` or `-ι ∈ T`, and `0` otherwise. -/
theorem abs_sgn_eq_ind (T : Set (ℤ × ℤ)) (ι : ℤ × ℤ) :
    |PieceWeights.sgn T ι| = ModeWeights.ind (PieceWeights.inPiece T ι) := by
  unfold PieceWeights.sgn ModeWeights.ind PieceWeights.inPiece
  split_ifs <;> simp_all

/-- The pairing `cdot x z = ∑ i, x i * conj (z i)` is additive in its second argument:
`cdot x (z₁ + z₂) = cdot x z₁ + cdot x z₂` for all `x`, `z₁`, `z₂ : Fin 3 → ℂ`. -/
theorem cdot_add_right (x z₁ z₂ : Fin 3 → ℂ) : cdot x (z₁ + z₂) = cdot x z₁ + cdot x z₂ := by
  simp only [cdot, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

/-- If the mode weights `m` are admissible (`m.IsAdmissible P b w w₀ epsSup epsGradSup ratio`), then
for every class `c` the function `m.epsW c` is continuous on `ℝ³`. It is Lipschitz by the clause
`epsW_increment`. -/
theorem epsW_continuous {C : Type} {m : ModeWeights C} {P : ℝ} {b : FlowBounds C} {w : Space → ℝ}
    {w₀ epsSup epsGradSup ratio : ℝ} (hm : m.IsAdmissible P b w w₀ epsSup epsGradSup ratio) (c : C) :
    Continuous (m.epsW c) := by
  obtain ⟨K, hK⟩ := hm.epsW_increment c
  exact hK.continuous

/-- If `|f τ φ b| ≤ K` for all real `τ` and `φ`, then `‖modeAverage ι f b‖ ≤ K` for every `ι`. The
phase has modulus one, and the average is `1 / (2 * π)` times an integral over a box of area
`2 * π`. -/
theorem modeAverage_norm_le {β : Type*} (ι : ℤ × ℤ) (f : ℝ → ℝ → β → ℝ) (b : β) {K : ℝ}
    (hK : ∀ τ φ, |f τ φ b| ≤ K) : ‖modeAverage ι f b‖ ≤ K := by
  unfold modeAverage
  have hin : ∀ τ : ℝ, ‖∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((f τ φ b : ℝ) : ℂ)‖
        ≤ K * |2 * Real.pi - 0| := by
    intro τ
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun φ _ => ?_
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, neg_zero, Real.exp_zero, one_mul]
    exact hK τ φ
  have h1 : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [norm_mul, h1]
  refine le_trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ => hin τ) (by positivity)) (le_of_eq ?_)
  rw [sub_zero, sub_zero, abs_one, abs_of_pos Real.two_pi_pos]
  field_simp

/-- If `(σ, y) ↦ F σ y` is of class `C¹` on `ℝ × ℝ³`, then `(σ, y) ↦ gradField F σ y`, the
derivative `fderiv ℝ (F σ) y` in the space variable, is continuous on `ℝ × ℝ³`. -/
theorem continuous_gradField {F : ℝ → Space → Space} (hF : ContDiff ℝ 1 (fun z : ℝ × Space => F z.1 z.2)) :
    Continuous (fun z : ℝ × Space => gradField F z.1 z.2) :=
  (ContDiff.fderiv (m := 1) (n := 0) (f := fun (p : ℝ × Space) (x : Space) => F p.1 x) (g := fun p => p.2)
    (hF.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by norm_num)).continuous

/-- Let `x k = P k + Q k * I` and `l k = -(LP k + LQ k * I)` for every index `k`, with `P`, `Q`,
`LP`, `LQ` in `ℝ³` and `I` the imaginary unit. Then for every real `a`, the real part of
`I * a * cdot x l` is `a * (inner ℝ LP Q - inner ℝ LQ P)`. -/
theorem re_I_cdot (a : ℝ) (x l : Fin 3 → ℂ) (P Q LP LQ : Space)
    (hx : ∀ i, x i = ((P i : ℝ) : ℂ) + ((Q i : ℝ) : ℂ) * Complex.I)
    (hl : ∀ i, l i = -(((LP i : ℝ) : ℂ) + ((LQ i : ℝ) : ℂ) * Complex.I)) :
    (Complex.I * (a : ℂ) * cdot x l).re = a * (inner ℝ LP Q - inner ℝ LQ P) := by
  simp only [cdot, Fin.sum_univ_three, hx, hl, PiLp.inner_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- If `f τ φ b = c * g τ φ b'` for all real `τ` and `φ`, with a real constant `c`, then
`modeAverage ι f b = c * modeAverage ι g b'` for every `ι`. -/
theorem modeAverage_congr_mul {β : Type*} (ι : ℤ × ℤ) (f g : ℝ → ℝ → β → ℝ) (b b' : β) (c : ℝ)
    (h : ∀ τ φ, f τ φ b = c * g τ φ b') : modeAverage ι f b = (c : ℂ) * modeAverage ι g b' := by
  unfold modeAverage
  simp only [h]
  simp_rw [Complex.ofReal_mul, mul_left_comm _ (c : ℂ), intervalIntegral.integral_const_mul]
  ring

/-- Let `x, Z : Fin 3 → ℂ` and reals `c`, `a` satisfy `Z 0 = -a * x 1`, `Z 1 = a * x 0`, `Z 2 = 0`.
Then `|(I * c * cdot x Z).re| ≤ |c| * |a| * cnormSq x`. The real part is
`-2 * c * a * ((x 1).im * (x 0).re - (x 1).re * (x 0).im)`, and twice the last factor is at most
`‖x 0‖ ^ 2 + ‖x 1‖ ^ 2` in absolute value. -/
theorem rotation_term_le (c a : ℝ) (x : Fin 3 → ℂ) (Z : Fin 3 → ℂ) (h0 : Z 0 = ((-a : ℝ) : ℂ) * x 1)
    (h1 : Z 1 = (a : ℂ) * x 0) (h2 : Z 2 = 0) :
    |(Complex.I * (c : ℂ) * cdot x Z).re| ≤ |c| * |a| * cnormSq x := by
  unfold cdot cnormSq
  simp only [Fin.sum_univ_three, h0, h1, h2]
  have e : (Complex.I * (c : ℂ) * (x 0 * (starRingEnd ℂ) (((-a : ℝ) : ℂ) * x 1) + x 1 * (starRingEnd ℂ) ((a : ℂ) * x 0)
      + x 2 * (starRingEnd ℂ) 0)).re = -2 * c * a * ((x 1).im * (x 0).re - (x 1).re * (x 0).im) := by
    simp only [map_mul, Complex.conj_ofReal, map_zero, mul_zero, add_zero, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [e, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    Complex.normSq_apply]
  have hb : 2 * |(x 1).im * (x 0).re - (x 1).re * (x 0).im| ≤
      (x 0).re * (x 0).re + (x 0).im * (x 0).im + ((x 1).re * (x 1).re + (x 1).im * (x 1).im) := by
    rcases abs_cases ((x 1).im * (x 0).re - (x 1).re * (x 0).im) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      nlinarith [sq_nonneg ((x 1).im - (x 0).re), sq_nonneg ((x 1).re + (x 0).im),
        sq_nonneg ((x 1).im + (x 0).re), sq_nonneg ((x 1).re - (x 0).im)]
  have h2' : 0 ≤ (x 2).re * (x 2).re + (x 2).im * (x 2).im := by nlinarith [sq_nonneg (x 2).re, sq_nonneg (x 2).im]
  rw [show -2 * c * a * ((x 1).im * (x 0).re - (x 1).re * (x 0).im)
      = -(c * a) * (2 * ((x 1).im * (x 0).re - (x 1).re * (x 0).im)) by ring, abs_mul, abs_neg, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hca : 0 ≤ |c| * |a| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  calc |c| * |a| * (2 * |(x 1).im * (x 0).re - (x 1).re * (x 0).im|)
      ≤ |c| * |a| * ((x 0).re * (x 0).re + (x 0).im * (x 0).im + ((x 1).re * (x 1).re + (x 1).im * (x 1).im)) :=
        mul_le_mul_of_nonneg_left hb hca
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hca

/-- The rotation about the third coordinate axis respects differences:
`axialRot φ (a - c) = axialRot φ a - axialRot φ c` for every angle `φ` and all `a`, `c` in `ℝ³`. -/
theorem axialRot_sub (φ : ℝ) (a c : Space) : axialRot φ (a - c) = axialRot φ a - axialRot φ c := by
  ext i
  fin_cases i <;> simp [axialRot, unitVector] <;> ring

/-- The pairing `cdot x z = ∑ i, x i * conj (z i)` respects differences in its first argument:
`cdot (x₁ - x₂) z = cdot x₁ z - cdot x₂ z` for all `x₁`, `x₂`, `z : Fin 3 → ℂ`. -/
theorem cdot_sub_left (x₁ x₂ z : Fin 3 → ℂ) : cdot (x₁ - x₂) z = cdot x₁ z - cdot x₂ z := by
  simp only [cdot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- For all `g₁`, `g₂ : Fin 3 × Fin 3 → ℂ`, `curlOfGrad (g₁ - g₂) = curlOfGrad g₁ - curlOfGrad g₂`.
-/
theorem curlOfGrad_sub (g₁ g₂ : Fin 3 × Fin 3 → ℂ) :
    curlOfGrad (g₁ - g₂) = curlOfGrad g₁ - curlOfGrad g₂ := by
  funext i
  simp only [curlOfGrad, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- For every angle `φ` and every `y` in `ℝ³`, `axialRot (-(φ + 2 * π)) y = axialRot (-φ) y`. -/
theorem axialRot_neg_add_two_pi (φ : ℝ) (y : Space) :
    axialRot (-(φ + 2 * Real.pi)) y = axialRot (-φ) y := by
  rw [show -(φ + 2 * Real.pi) = -φ - 2 * Real.pi by ring]
  simp only [axialRot, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

/-- The rotation about the third coordinate axis has period `2 * π` in the angle:
`axialRot (φ + 2 * π) y = axialRot φ y` for every real `φ` and every `y` in `ℝ³`. -/
theorem axialRot_add_two_pi (φ : ℝ) (y : Space) : axialRot (φ + 2 * Real.pi) y = axialRot φ y := by
  simp only [axialRot, Real.cos_add_two_pi, Real.sin_add_two_pi]

end

open MeasureTheory in
open scoped ContDiff ENNReal Topology in
/-- For every angle `ψ`, all real coefficients `c k` and all vectors `X k` of `ℝ³` with `k : Fin 3`,
`axialRot ψ (∑ k, c k • X k) = ∑ k, c k • axialRot ψ (X k)`. -/
theorem rot_sum (ψ : ℝ) (c : Fin 3 → ℝ) (X : Fin 3 → Space) :
    axialRot ψ (∑ k : Fin 3, c k • X k) = ∑ k : Fin 3, c k • axialRot ψ (X k) := by
  simp only [Fin.sum_univ_three]
  ext i
  fin_cases i <;> simp [axialRot, unitVector] <;> ring

section

open MeasureTheory
open scoped ENNReal

/-- For all indices `i`, `j`, `l` in `Fin 3`, `|alternatingSymbol i j l| ≤ 1`. -/
theorem abs_alternatingSymbol_le (i j l : Fin 3) : |alternatingSymbol i j l| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num [alternatingSymbol]

/-- For every angle `φ`, every `x` in `ℝ³` and every index `i`,
`axialRot φ x i = ∑ j, axialRot φ (unitVector j) i * x j`: the rotation acts by its matrix in
the standard basis. -/
theorem axialRot_apply (φ : ℝ) (x : Space) (i : Fin 3) :
    axialRot φ x i = ∑ j : Fin 3, axialRot φ (unitVector j) i * x j := by
  fin_cases i <;> simp [axialRot, unitVector, Fin.sum_univ_three]; ring

/-- If `u : Fin 3 → ℂ` satisfies `cnormSq u = 0`, then `u = 0`. A sum of squares of norms vanishes
only if every term does. -/
theorem eq_zero_of_cnormSq_eq_zero {u : Fin 3 → ℂ} (hu : cnormSq u = 0) : u = 0 := by
  funext b
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg ‖u b‖)).1 hu b (Finset.mem_univ b)
  simpa using h

/-- For every angle `ψ`, the rotation `axialRot ψ` about the third axis takes the standard basis of
`ℝ³` to an orthonormal family: `∑ i, axialRot ψ (unitVector a) i * axialRot ψ (unitVector b) i`
is `1` if `a = b` and `0` otherwise. The nine cases reduce to `sin² + cos² = 1`. -/
theorem rot_orth (ψ : ℝ) (a b : Fin 3) :
    ∑ i : Fin 3, axialRot ψ (unitVector a) i * axialRot ψ (unitVector b) i = if a = b then 1 else 0 := by
  have h := Real.sin_sq_add_cos_sq ψ
  fin_cases a <;> fin_cases b <;> simp [axialRot, unitVector, Fin.sum_univ_three] <;> nlinarith [h]

end

open MeasureTheory in
open scoped ENNReal ComplexOrder in
/-- For every angle `φ`, the rotation `axialRot φ` of `ℝ³` about the third coordinate axis sends the
zero vector to the zero vector. -/
theorem axialRot_zero_vec (φ : ℝ) : axialRot φ 0 = 0 := by
  simp [axialRot]

section

open MeasureTheory Filter
open scoped ContDiff ENNReal Topology

/-- The map `(φ, y) ↦ axialRot φ y` is continuous on `ℝ × ℝ³`. -/
theorem continuous_axialRot : Continuous (fun p : ℝ × Space => axialRot p.1 p.2) := by
  unfold axialRot
  fun_prop

/-- For a finite type `β`, every complex number `c` and every `x : β → ℂ`,
`cnormSq (fun b => c * x b) = ‖c‖ ^ 2 * cnormSq x`. -/
theorem cnormSq_const_mul {β : Type*} [Fintype β] (c : ℂ) (x : β → ℂ) :
    cnormSq (fun b => c * x b) = ‖c‖ ^ 2 * cnormSq x := by
  simp only [cnormSq, norm_mul, mul_pow, Finset.mul_sum]

end

open MeasureTheory Filter in
open scoped ENNReal in
/-- For every index `i`, the map `(φ, y) ↦ axialRot (-φ) y i` is continuous on `ℝ × ℝ³`. -/
theorem continuous_rotCoord (i : Fin 3) : Continuous (fun q : ℝ × Space => axialRot (-q.1) q.2 i) := by
  unfold axialRot
  fun_prop

open MeasureTheory Filter in
open scoped ENNReal Topology in
/-- If `z ↦ inner ℝ (A z.1 z.2) (B z.1 z.2)` is integrable for the product `μ` of Lebesgue measure
restricted to `[0, 1]` and Lebesgue measure on `ℝ³`, then `periodPairing A B`, the iterated
integral over `σ` in `[0, 1]` and `y` in `ℝ³`, is the integral of this function for `μ`. By
Fubini. -/
theorem periodPairing_eq_integral {A B : ℝ → Space → Space}
    (hi : Integrable (fun z : ℝ × Space => inner ℝ (A z.1 z.2) (B z.1 z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume)) :
    periodPairing A B = ∫ z, inner ℝ (A z.1 z.2) (B z.1 z.2)
      ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
  rw [integral_prod _ hi]
  rfl

section

open MeasureTheory Matrix
open scoped ComplexOrder

/-- For a continuous `V : ℝ × ℝ → ℝ³` and each coordinate `a`, the complex-valued function
`z ↦ (axialRot (-z.2) (V z)) a` is continuous on `ℝ × ℝ`. -/
theorem rotated_coord_continuous (V : ℝ × ℝ → Space) (hV : Continuous V) (a : Fin 3) :
    Continuous (fun z : ℝ × ℝ => ((axialRot (-z.2) (V z) a : ℝ) : ℂ)) := by
  unfold axialRot
  fun_prop

/-- For a finite type `β` and every `x : β → ℂ`, `0 ≤ cnormSq x`, where
`cnormSq x = ∑ b, ‖x b‖ ^ 2`. -/
theorem cnorm_nonneg {β : Type*} [Fintype β] (x : β → ℂ) : 0 ≤ cnormSq x :=
  Finset.sum_nonneg (fun _ _ => by positivity)

end

open MeasureTheory Set in
/-- For every `x : Fin 3 → ℂ`, `0 ≤ cnormSq x`, where `cnormSq x = ∑ b, ‖x b‖ ^ 2`. -/
theorem cnormSq_nonneg_of (x : Fin 3 → ℂ) : 0 ≤ cnormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

open MeasureTheory Set in
open scoped ContDiff ENNReal in
/-- The rotation about the third coordinate axis fixes the third basis vector:
`axialRot φ (unitVector 2) = unitVector 2` for every angle `φ`. -/
theorem rot_axial (φ : ℝ) : axialRot φ (unitVector 2) = unitVector 2 := by
  ext i
  fin_cases i <;> simp [axialRot, unitVector]

open MeasureTheory Set in
open scoped ENNReal in
/-- A real constant comes out of the mode average: for every `ι`, every real `c`, every
`f : ℝ → ℝ → β → ℝ` and every `b : β`,
`modeAverage ι (fun τ φ b => c * f τ φ b) b = c * modeAverage ι f b`. -/
theorem modeAverage_const_mul {β : Type*} (ι : ℤ × ℤ) (c : ℝ) (f : ℝ → ℝ → β → ℝ) (b : β) :
    modeAverage ι (fun τ φ b => c * f τ φ b) b = (c : ℂ) * modeAverage ι f b := by
  unfold modeAverage
  simp only [Complex.ofReal_mul, mul_left_comm _ (c : ℂ), intervalIntegral.integral_const_mul]

open MeasureTheory Set in
open scoped ENNReal NNReal in
/-- If `a : Y → ℝ` and `w : Y → ℝ³` are continuous on a topological space `Y`, then the map
`y ↦ axialRot (a y) (w y)` is continuous on `Y`. -/
theorem continuous_axialRot_of {Y : Type*} [TopologicalSpace Y] {a : Y → ℝ} {w : Y → Space}
    (ha : Continuous a) (hw : Continuous w) : Continuous (fun y => axialRot (a y) (w y)) := by
  unfold axialRot
  fun_prop

section

open MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate

/-- Let `X : ℝ → ℝ³ → E` take values in a topological space `E` and be continuous as a function of
`(σ, y)`. Then for every `σ` and `y` the map `(τ, φ) ↦ X (σ + τ) (axialRot φ y)` is continuous
on `ℝ × ℝ`, as a composition with the continuous map `(τ, φ) ↦ (σ + τ, axialRot φ y)`. -/
theorem continuous_orbit {E : Type*} [TopologicalSpace E] {X : ℝ → Space → E}
    (hX : Continuous (fun z : ℝ × Space => X z.1 z.2)) (σ : ℝ) (y : Space) :
    Continuous (fun q : ℝ × ℝ => X (σ + q.1) (axialRot q.2 y)) := by
  have h : Continuous (fun q : ℝ × ℝ => ((σ + q.1, axialRot q.2 y) : ℝ × Space)) := by
    refine (continuous_const.add continuous_fst).prodMk ?_
    unfold axialRot
    fun_prop
  exact hX.comp h

/-- For an angle `φ` and `c : Fin 3 → ℂ`: if `∑ j, (axialRot φ (unitVector j) i : ℂ) * c j = 0` for
each coordinate `i`, then `c = 0`. So the matrix of the rotation `axialRot φ` has trivial kernel
on `ℂ³`. The first two equations are combined with `cos² + sin² = 1`; the third is `c 2 = 0`. -/
theorem rotC_eq_zero (φ : ℝ) {c : Fin 3 → ℂ}
    (h : ∀ i, ∑ j : Fin 3, ((axialRot φ (unitVector j) i : ℝ) : ℂ) * c j = 0) : c = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [axialRot, unitVector, Fin.sum_univ_three] at h0 h1 h2
  have hs : Complex.cos (φ : ℂ) ^ 2 + Complex.sin (φ : ℂ) ^ 2 = 1 := Complex.cos_sq_add_sin_sq _
  funext k
  fin_cases k
  · change c 0 = 0
    linear_combination Complex.cos (φ : ℂ) * h0 + Complex.sin (φ : ℂ) * h1 - c 0 * hs
  · change c 1 = 0
    linear_combination -Complex.sin (φ : ℂ) * h0 + Complex.cos (φ : ℂ) * h1 - c 1 * hs
  · change c 2 = 0
    exact h2

end

open MeasureTheory Set Filter Topology in
open scoped ContDiff ENNReal in
/-- There is a continuous linear map `Λ` from the space of continuous linear maps of `ℝ³` to `ℝ³`
with `Λ A = curlVec A` for every `A`. It is a finite sum of the maps `A ↦ A (unitVector j) l`,
each multiplied by a fixed vector. -/
theorem exists_curl_clm : ∃ Λ : (Space →L[ℝ] Space) →L[ℝ] Space, ∀ A, Λ A = curlVec A := by
  refine ⟨∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3,
    ((EuclideanSpace.proj l : Space →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ Space (unitVector j))).smulRight
        (alternatingSymbol i j l • unitVector i), fun A => ?_⟩
  simp only [curlVec, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.apply_apply, smul_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]
  rfl

open scoped ComplexConjugate in
/-- For every `ι : ℤ × ℤ`, every `f : ℝ → ℝ → β → ℝ` and every `b : β`, `modeAverage (-ι) f b` is
the complex conjugate of `modeAverage ι f b`. The function `f` is real, and conjugation reverses
the sign of the phase. -/
theorem modeAverage_neg {β : Type*} (ι : ℤ × ℤ) (f : ℝ → ℝ → β → ℝ) (b : β) :
    modeAverage (-ι) f b = conj (modeAverage ι f b) := by
  unfold modeAverage
  rw [map_mul, ← intervalIntegral.intervalIntegral_conj]
  congr 1
  · simp only [map_div₀, map_one, map_mul, Complex.conj_ofReal, map_ofNat]
  · refine intervalIntegral.integral_congr fun τ _ => ?_
    rw [← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I]
    congr 2
    simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    push_cast
    ring

open scoped ContDiff in
/-- The rotation about the third coordinate axis keeps the third coordinate: `axialRot φ y 2 = y 2`
for every angle `φ` and every `y` in `ℝ³`. -/
theorem rot_coord2 (φ : ℝ) (y : Space) : axialRot φ y 2 = y 2 := by
  simp [axialRot, unitVector]

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- For every `A` in `ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³` and all indices `j`, `m`, `|vortGrad A j m| ≤ 9 * ‖A‖`.
The sum that defines `vortGrad A j m` has nine terms, each of absolute value at most `‖A‖`. -/
theorem abs_vortGrad_le (A : Space →L[ℝ] Space →L[ℝ] Space) (j m : Fin 3) :
    |vortGrad A j m| ≤ 9 * ‖A‖ := by
  unfold vortGrad
  have hterm : ∀ a b : Fin 3, |Breakdown.alternatingSymbol j a b * A (Breakdown.unitVector m) (Breakdown.unitVector a) b| ≤ ‖A‖ := by
    intro a b
    rw [abs_mul]
    have h1 := abs_alternatingSymbol_le j a b
    have h2 : |A (Breakdown.unitVector m) (Breakdown.unitVector a) b| ≤ ‖A‖ := by
      have h3 : ‖A (Breakdown.unitVector m) (Breakdown.unitVector a) b‖ ≤ ‖A (Breakdown.unitVector m) (Breakdown.unitVector a)‖ :=
        PiLp.norm_apply_le _ _
      have h4 := A.le_opNorm₂ (Breakdown.unitVector m) (Breakdown.unitVector a)
      rw [norm_unitVector, norm_unitVector, mul_one, mul_one] at h4
      rw [← Real.norm_eq_abs]
      exact h3.trans h4
    calc |Breakdown.alternatingSymbol j a b| * |A (Breakdown.unitVector m) (Breakdown.unitVector a) b| ≤ 1 * ‖A‖ :=
          mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = ‖A‖ := one_mul _
  calc |∑ a : Fin 3, ∑ b : Fin 3, Breakdown.alternatingSymbol j a b * A (Breakdown.unitVector m) (Breakdown.unitVector a) b|
      ≤ ∑ a : Fin 3, ∑ b : Fin 3, |Breakdown.alternatingSymbol j a b * A (Breakdown.unitVector m) (Breakdown.unitVector a) b| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, ‖A‖ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
    _ = 9 * ‖A‖ := by simp; ring

/-- If `(σ, y) ↦ X σ y` is continuous on `ℝ × ℝ³` with values in `ℝ³`, then for every `σ`, every `y`
and every index `i` the map `p ↦ axialRot (-p.2) (X (σ + p.1) (axialRot p.2 y)) i` is continuous
on `ℝ × ℝ`. -/
theorem integrand_continuous {X : ℝ → Space → Space} (h : Continuous (fun z : ℝ × Space => X z.1 z.2))
    (σ : ℝ) (y : Space) (i : Fin 3) :
    Continuous (fun p : ℝ × ℝ => axialRot (-p.2) (X (σ + p.1) (axialRot p.2 y)) i) := by
  have h1 : Continuous (fun p : ℝ × ℝ => X (σ + p.1) (axialRot p.2 y)) :=
    h.comp ((continuous_const.add continuous_fst).prodMk (continuous_axialRot_of continuous_snd continuous_const))
  exact (PiLp.continuous_apply 2 _ i).comp (continuous_axialRot_of continuous_snd.neg h1)

/-- For every angle `φ` and every index `i`, `‖axialRot φ (unitVector i)‖ = 1`. The rotation
preserves the norm, and `unitVector i` has norm one. -/
theorem norm_rot_unit (φ : ℝ) (i : Fin 3) : ‖axialRot φ (unitVector i)‖ = 1 := by
  rw [rot_norm, norm_unitVector]

/-- For every `ι : ℤ × ℤ`, every field `H` with values in `ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³`, every time `σ`,
every point `y` and every triple of indices `ijl`, `modeSecondDeriv (-ι) H σ y ijl` is the
complex conjugate of `modeSecondDeriv ι H σ y ijl`. -/
theorem modeSecondDeriv_neg (ι : ℤ × ℤ) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (σ : ℝ) (y : Space)
    (ijl : Fin 3 × Fin 3 × Fin 3) : modeSecondDeriv (-ι) H σ y ijl = (starRingEnd ℂ) (modeSecondDeriv ι H σ y ijl) := by
  unfold modeSecondDeriv
  exact modeAverage_neg _ _ _

/-- Suppose that there is `Ωs > 0` with `Ωs ≤ PieceWeights.frameFreq P a ι` for every `ι ∈ T`. Then
for every `ι : ℤ × ℤ`, `sgn T ι * frameFreq P a ι = ind (inPiece T ι) * |frameFreq P a ι|`. The
frequency is positive on `T` and negative on `-T`, and both sides vanish for the other `ι`. -/
theorem sgn_mul_frameFreq (P a : ℝ) (T : Set (ℤ × ℤ))
    (hT : ∃ Ωs > 0, ∀ ι ∈ T, Ωs ≤ PieceWeights.frameFreq P a ι) (ι : ℤ × ℤ) :
    PieceWeights.sgn T ι * PieceWeights.frameFreq P a ι
      = ModeWeights.ind (PieceWeights.inPiece T ι) * |PieceWeights.frameFreq P a ι| := by
  obtain ⟨Ωs, hΩ, hT⟩ := hT
  unfold PieceWeights.sgn ModeWeights.ind PieceWeights.inPiece
  by_cases h1 : ι ∈ T
  · have := hT ι h1
    rw [ite_eq_left h1, ite_eq_left (Or.inl h1), abs_of_pos (by linarith)]
  · by_cases h2 : -ι ∈ T
    · have := hT (-ι) h2
      rw [frameFreq_neg] at this
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (Or.inr h2), abs_of_neg (by linarith)]
      ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by tauto)]
      ring

/-- If `(σ, y) ↦ G σ y`, a field of continuous linear maps of `ℝ³`, is continuous on `ℝ × ℝ³` and
`u : ℝ × ℝ → ℝ³` is continuous, then for every `σ`, every `y` and every index `i` the map
`p ↦ axialRot (-p.2) (G (σ + p.1) (axialRot p.2 y) (u p)) i` is continuous on `ℝ × ℝ`. -/
theorem applied_integrand_continuous {G : ℝ → Space → (Space →L[ℝ] Space)}
    (hG : Continuous (fun z : ℝ × Space => G z.1 z.2)) {u : ℝ × ℝ → Space} (hu : Continuous u)
    (σ : ℝ) (y : Space) (i : Fin 3) :
    Continuous (fun p : ℝ × ℝ => axialRot (-p.2) (G (σ + p.1) (axialRot p.2 y) (u p)) i) := by
  have h1 : Continuous (fun p : ℝ × ℝ => ((σ + p.1, axialRot p.2 y) : ℝ × Space)) :=
    (continuous_const.add continuous_fst).prodMk
      (continuous_axialRot_of continuous_snd continuous_const)
  have h2 : Continuous (fun p : ℝ × ℝ => G (σ + p.1) (axialRot p.2 y) (u p)) :=
    (hG.comp h1).clm_apply hu
  have h3 := continuous_axialRot_of continuous_snd.neg h2
  exact (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp h3

end

open MeasureTheory in
open scoped ENNReal in
/-- For every pair of indices `ij`, the map sending an angle `φ` and a continuous linear map `A` of
`ℝ³` to the coordinate `ij.1` of `axialRot (-φ) (A (axialRot φ (unitVector ij.2)))` is
continuous. It is composed of the rotation, the evaluation of `A` and a coordinate, all
continuous. -/
theorem continuous_rotGrad (ij : Fin 3 × Fin 3) :
    Continuous (fun p : ℝ × (Breakdown.Space →L[ℝ] Breakdown.Space) =>
      axialRot (-p.1) (p.2 (axialRot p.1 (unitVector ij.2))) ij.1) := by
  have h0 : Continuous (fun p : ℝ × (Breakdown.Space →L[ℝ] Breakdown.Space) => (p.1, unitVector ij.2)) :=
    continuous_fst.prodMk continuous_const
  have h1 := continuous_axialRot.comp h0
  have h2 : Continuous (fun p : ℝ × (Breakdown.Space →L[ℝ] Breakdown.Space) => p.2 (axialRot p.1 (unitVector ij.2))) :=
    continuous_snd.clm_apply h1
  have h3 : Continuous (fun p : ℝ × (Breakdown.Space →L[ℝ] Breakdown.Space) => (-p.1, p.2 (axialRot p.1 (unitVector ij.2)))) :=
    continuous_fst.neg.prodMk h2
  have h4 := continuous_axialRot.comp h3
  have h5 := (continuous_coord ij.1).comp h4
  exact h5

open MeasureTheory Filter Topology in
open scoped ContDiff in
/-- For every continuous linear map `G` of `ℝ³`, `‖curlVec G‖ ^ 2 ≤ 2 * matSq G`, where `matSq G` is
the sum of the squared norms of the three columns `G (unitVector i)`. The squared norm of the
curl is `matSq G` minus the sum over `i`, `j` of `G (unitVector j) i * G (unitVector i) j`, and
this sum is at least `-matSq G`. -/
theorem curl_le_matNorm (G : Space →L[ℝ] Space) : ‖curlVec G‖ ^ 2 ≤ 2 * matSq G := by
  rw [curl_norm_sq]
  simp only [matSq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  nlinarith [sq_nonneg (G (unitVector 0) 1 + G (unitVector 1) 0),
    sq_nonneg (G (unitVector 0) 2 + G (unitVector 2) 0),
    sq_nonneg (G (unitVector 1) 2 + G (unitVector 2) 1),
    sq_nonneg (G (unitVector 0) 0), sq_nonneg (G (unitVector 1) 1),
    sq_nonneg (G (unitVector 2) 2)]

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal in
/-- For all indices `i`, `j`, `l` and all reals `x`, `M` with `|x| ≤ M`,
`|alternatingSymbol i j l * x| ≤ M`. The symbol has absolute value at most one. -/
theorem eps_mul_le (i j l : Fin 3) (x : ℝ) (M : ℝ) (hx : |x| ≤ M) : |alternatingSymbol i j l * x| ≤ M := by
  rw [abs_mul]
  have h0 : 0 ≤ M := (abs_nonneg x).trans hx
  calc |alternatingSymbol i j l| * |x| ≤ 1 * M := by
        gcongr
        exact abs_alternatingSymbol_le i j l
    _ = M := one_mul M

open MeasureTheory Set Filter Topology in
open scoped ContDiff ENNReal in
/-- If `(σ, y) ↦ F σ y` is of class `C¹` on `ℝ × ℝ³`, then `(σ, y) ↦ curlVec (fderiv ℝ (F σ) y)` is
continuous on `ℝ × ℝ³`. The curl is a continuous linear function of the derivative, and the
derivative is continuous. -/
theorem continuous_curl {F : ℝ → Space → Space}
    (hF : ContDiff ℝ 1 (fun z : ℝ × Space => F z.1 z.2)) :
    Continuous (fun z : ℝ × Space => curlVec (fderiv ℝ (F z.1) z.2)) := by
  obtain ⟨Λ, hΛ⟩ := exists_curl_clm
  simp_rw [← hΛ]
  exact Λ.continuous.comp (continuous_slice_fderiv hF)

section

open scoped ComplexOrder

/-- For a finite set `S` of integers, complex coefficients `c n` and `3 × 3` complex arrays `g n`,
`curlOfGrad (∑ n ∈ S, c n • g n) i = ∑ n ∈ S, c n * curlOfGrad (g n) i`. By induction on `S`,
from additivity and homogeneity. -/
theorem curlOfGrad_sum (S : Finset ℤ) (c : ℤ → ℂ) (g : ℤ → Fin 3 × Fin 3 → ℂ) (i : Fin 3) :
    curlOfGrad (∑ n ∈ S, c n • g n) i = ∑ n ∈ S, c n * curlOfGrad (g n) i := by
  classical
  refine Finset.induction_on S (by simp [curlOfGrad]) ?_
  intro n S hn ih
  rw [Finset.sum_insert hn, Finset.sum_insert hn, curlOfGrad_add, curlOfGrad_smul, ih]

/-- For a finite set `S` of integers, complex coefficients `c n` and complex arrays `h n` on
`Fin 3 × Fin 3 × Fin 3`, `curlGradOfSecondDeriv (∑ n ∈ S, c n • h n) il` is
`∑ n ∈ S, c n * curlGradOfSecondDeriv (h n) il`. By induction on `S`, from additivity and
homogeneity. -/
theorem tfCurlGrad_sum (S : Finset ℤ) (c : ℤ → ℂ) (h : ℤ → Fin 3 × Fin 3 × Fin 3 → ℂ)
    (il : Fin 3 × Fin 3) :
    curlGradOfSecondDeriv (∑ n ∈ S, c n • h n) il = ∑ n ∈ S, c n * curlGradOfSecondDeriv (h n) il := by
  classical
  refine Finset.induction_on S (by simp [curlGradOfSecondDeriv]) ?_
  intro n S hn ih
  rw [Finset.sum_insert hn, Finset.sum_insert hn, tfCurlGrad_add, tfCurlGrad_smul, ih]

end

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- For a continuous linear map `G : ℝ³ → ℝ³`, `‖curlVec G‖ ≤ 27 * ‖G‖`. -/
theorem norm_curlVec_le (G : Space →L[ℝ] Space) : ‖curlVec G‖ ≤ 27 * ‖G‖ := by
  unfold curlVec
  refine le_trans (norm_sum_le _ _) ?_
  have hterm : ∀ i : Fin 3, ‖(∑ j : Fin 3, ∑ l : Fin 3, Breakdown.alternatingSymbol i j l * G (Breakdown.unitVector j) l) • Breakdown.unitVector i‖
      ≤ 9 * ‖G‖ := by
    intro i
    rw [norm_smul, norm_unitVector, mul_one, Real.norm_eq_abs]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hjl : ∀ j l : Fin 3, |Breakdown.alternatingSymbol i j l * G (Breakdown.unitVector j) l| ≤ ‖G‖ := by
      intro j l
      rw [abs_mul]
      have h1 := abs_alternatingSymbol_le i j l
      have h2 : |G (Breakdown.unitVector j) l| ≤ ‖G‖ := by
        refine le_trans (coord_abs_le _ l) ?_
        refine le_trans (ContinuousLinearMap.le_opNorm _ _) ?_
        rw [norm_unitVector, mul_one]
      calc |Breakdown.alternatingSymbol i j l| * |G (Breakdown.unitVector j) l| ≤ 1 * ‖G‖ :=
            mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = ‖G‖ := one_mul _
    calc ∑ j : Fin 3, |∑ l : Fin 3, Breakdown.alternatingSymbol i j l * G (Breakdown.unitVector j) l|
        ≤ ∑ j : Fin 3, ∑ l : Fin 3, |Breakdown.alternatingSymbol i j l * G (Breakdown.unitVector j) l| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 3, ∑ _l : Fin 3, ‖G‖ := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hjl j l
      _ = 9 * ‖G‖ := by simp [Finset.sum_const]; ring
  calc ∑ i : Fin 3, ‖(∑ j : Fin 3, ∑ l : Fin 3, Breakdown.alternatingSymbol i j l * G (Breakdown.unitVector j) l) • Breakdown.unitVector i‖
      ≤ ∑ _i : Fin 3, 9 * ‖G‖ := Finset.sum_le_sum fun i _ => hterm i
    _ = 27 * ‖G‖ := by simp [Finset.sum_const]; ring

open MeasureTheory Matrix in
open scoped ComplexOrder in
/-- For `g : Fin 3 × Fin 3 → ℂ`, `cnormSq (curlOfGrad g) ≤ 27 * cnormSq g`. -/
theorem curl_cnormSq_le (g : Fin 3 × Fin 3 → ℂ) : Breakdown.cnormSq (Breakdown.curlOfGrad g) ≤ 27 * Breakdown.cnormSq g := by
  have hi : ∀ i, ‖Breakdown.curlOfGrad g i‖ ^ 2 ≤ 9 * Breakdown.cnormSq g := by
    intro i
    have h1 : ‖Breakdown.curlOfGrad g i‖ ≤ ∑ j : Fin 3, ∑ l : Fin 3, ‖g (l, j)‖ := by
      unfold Breakdown.curlOfGrad
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j _ => le_trans (norm_sum_le _ _)
        (Finset.sum_le_sum (fun l _ => ?_))))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact le_trans (mul_le_mul_of_nonneg_right (abs_alternatingSymbol_le i j l) (norm_nonneg _)) (by rw [one_mul])
    have h2 : (∑ j : Fin 3, ∑ l : Fin 3, ‖g (l, j)‖) ^ 2 ≤ 9 * Breakdown.cnormSq g := by
      have e : (∑ j : Fin 3, ∑ l : Fin 3, ‖g (l, j)‖) = ∑ lj : Fin 3 × Fin 3, ‖g lj‖ := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [e]
      have hs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3 × Fin 3))) (f := fun lj => ‖g lj‖)
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hs
      unfold Breakdown.cnormSq
      norm_num at hs ⊢
      linarith
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2
  unfold Breakdown.cnormSq
  calc ∑ i : Fin 3, ‖Breakdown.curlOfGrad g i‖ ^ 2 ≤ ∑ _i : Fin 3, 9 * Breakdown.cnormSq g := Finset.sum_le_sum (fun i _ => hi i)
    _ = 27 * Breakdown.cnormSq g := by simp; ring

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

section

open MeasureTheory
open scoped ContDiff

/-- Integration by parts in time for a mode average. Let `F`, `G : ℝ → ℝ → β → ℝ` be continuous in
`(τ, φ)` at a fixed `b`, with `G τ φ b` the derivative of `τ ↦ F τ φ b` and `F 1 φ b = F 0 φ b`.
Then `modeAverage ι G b = (2 π ι.1 * i) * modeAverage ι F b`: the boundary terms cancel by
periodicity. -/
theorem modeAverage_tau_ibp {β : Type*} (ι : ℤ × ℤ) (F G : ℝ → ℝ → β → ℝ) (b : β)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2 b)) (hG : Continuous (fun p : ℝ × ℝ => G p.1 p.2 b))
    (hd : ∀ τ φ, HasDerivAt (fun t => F t φ b) (G τ φ b) τ) (hper : ∀ φ, F 1 φ b = F 0 φ b) :
    modeAverage ι G b = ((2 * Real.pi * ι.1 : ℝ) * Complex.I) * modeAverage ι F b := by
  have cE : Continuous (fun p : ℝ × ℝ =>
      Complex.exp (-(((2 * Real.pi * ι.1 * p.1 + ι.2 * p.2 : ℝ) : ℂ) * Complex.I))) := by fun_prop
  have hin : ∀ φ : ℝ, ∫ τ in (0 : ℝ)..1, Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I))
        * ((G τ φ b : ℝ) : ℂ)
      = ((2 * Real.pi * ι.1 : ℝ) * Complex.I) * ∫ τ in (0 : ℝ)..1,
        Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((F τ φ b : ℝ) : ℂ) := by
    intro φ
    have hE : ∀ t : ℝ, HasDerivAt
        (fun s : ℝ => Complex.exp (-(((2 * Real.pi * ι.1 * s + ι.2 * φ : ℝ) : ℂ) * Complex.I)))
        (-(((2 * Real.pi * ι.1 : ℝ) : ℂ) * Complex.I)
          * Complex.exp (-(((2 * Real.pi * ι.1 * t + ι.2 * φ : ℝ) : ℂ) * Complex.I))) t :=
      fun t => hasDerivAt_cexp_neg_mul_add_mul_I (2 * Real.pi * ι.1) (ι.2 * φ) t
    have c1 : Continuous (fun t : ℝ => F t φ b) := hF.comp (Continuous.prodMk continuous_id continuous_const)
    have c2 : Continuous (fun t : ℝ => G t φ b) := hG.comp (Continuous.prodMk continuous_id continuous_const)
    refine integral_mul_deriv_eq_const_mul_integral (fun t => ((F t φ b : ℝ) : ℂ)) (fun t => ((G t φ b : ℝ) : ℂ))
      (fun s => Complex.exp (-(((2 * Real.pi * ι.1 * s + ι.2 * φ : ℝ) : ℂ) * Complex.I)))
      (2 * Real.pi * ι.1) hE (fun t => (hd t φ).ofReal_comp)
      (by fun_prop) (Complex.continuous_ofReal.comp c2) ?_
    have h2 : Complex.exp (-(((2 * Real.pi * ι.1 * 1 + ι.2 * φ : ℝ) : ℂ) * Complex.I))
        = Complex.exp (-(((2 * Real.pi * ι.1 * 0 + ι.2 * φ : ℝ) : ℂ) * Complex.I)) := by
      have : -(((2 * Real.pi * ι.1 * 1 + ι.2 * φ : ℝ) : ℂ) * Complex.I)
          = -(((2 * Real.pi * ι.1 * 0 + ι.2 * φ : ℝ) : ℂ) * Complex.I)
            + ((-ι.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    show Complex.exp (-(((2 * Real.pi * ι.1 * 1 + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((F 1 φ b : ℝ) : ℂ)
      = Complex.exp (-(((2 * Real.pi * ι.1 * 0 + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((F 0 φ b : ℝ) : ℂ)
    rw [h2, hper φ]
  have s1 := intervalIntegral_swap_of_continuous (fun τ φ => Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I))
      * ((G τ φ b : ℝ) : ℂ)) (cE.mul (Complex.continuous_ofReal.comp hG)) zero_le_one Real.two_pi_pos.le
  have s2 := intervalIntegral_swap_of_continuous (fun τ φ => Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I))
      * ((F τ φ b : ℝ) : ℂ)) (cE.mul (Complex.continuous_ofReal.comp hF)) zero_le_one Real.two_pi_pos.le
  unfold modeAverage
  rw [s1, s2, intervalIntegral.integral_congr (fun φ _ => hin φ), intervalIntegral.integral_const_mul]
  ring

/-- Integration by parts in the angle for a mode average. Let `F`, `G : ℝ → ℝ → β → ℝ` be continuous in
`(τ, φ)` at a fixed `b`, with `G τ φ b` the derivative of `φ ↦ F τ φ b` and `F τ (2 π) b = F τ 0 b`.
Then `modeAverage ι G b = (ι.2 * i) * modeAverage ι F b`: the boundary terms cancel by periodicity.
-/
theorem modeAverage_phi_ibp {β : Type*} (ι : ℤ × ℤ) (F G : ℝ → ℝ → β → ℝ) (b : β)
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2 b)) (hG : Continuous (fun p : ℝ × ℝ => G p.1 p.2 b))
    (hd : ∀ τ φ, HasDerivAt (fun t => F τ t b) (G τ φ b) φ) (hper : ∀ τ, F τ (2 * Real.pi) b = F τ 0 b) :
    modeAverage ι G b = ((ι.2 : ℝ) * Complex.I) * modeAverage ι F b := by
  have hin : ∀ τ : ℝ, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((G τ φ b : ℝ) : ℂ)
      = ((ι.2 : ℝ) * Complex.I) * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I)) * ((F τ φ b : ℝ) : ℂ) := by
    intro τ
    have hE : ∀ t : ℝ, HasDerivAt
        (fun s : ℝ => Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * s : ℝ) : ℂ) * Complex.I)))
        (-(((ι.2 : ℝ) : ℂ) * Complex.I)
          * Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * t : ℝ) : ℂ) * Complex.I))) t :=
      fun t => hasDerivAt_cexp_neg_add_mul_mul_I (ι.2) (2 * Real.pi * ι.1 * τ) t
    have c1 : Continuous (fun t : ℝ => F τ t b) := hF.comp (Continuous.prodMk continuous_const continuous_id)
    have c2 : Continuous (fun t : ℝ => G τ t b) := hG.comp (Continuous.prodMk continuous_const continuous_id)
    refine integral_mul_deriv_eq_const_mul_integral (fun t => ((F τ t b : ℝ) : ℂ)) (fun t => ((G τ t b : ℝ) : ℂ))
      (fun s => Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * s : ℝ) : ℂ) * Complex.I)))
      (ι.2) hE (fun t => (hd τ t).ofReal_comp)
      (by fun_prop) (Complex.continuous_ofReal.comp c2) ?_
    have h2 : Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I))
        = Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * 0 : ℝ) : ℂ) * Complex.I)) := by
      have : -(((2 * Real.pi * ι.1 * τ + ι.2 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
          = -(((2 * Real.pi * ι.1 * τ + ι.2 * 0 : ℝ) : ℂ) * Complex.I)
            + ((-ι.2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    show Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * (2 * Real.pi) : ℝ) : ℂ) * Complex.I))
        * ((F τ (2 * Real.pi) b : ℝ) : ℂ)
      = Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * 0 : ℝ) : ℂ) * Complex.I)) * ((F τ 0 b : ℝ) : ℂ)
    rw [h2, hper τ]
  unfold modeAverage
  rw [intervalIntegral.integral_congr (fun τ _ => hin τ), intervalIntegral.integral_const_mul]
  ring

end

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- Minus the sum of the second partial derivatives of the field `v` at `(σ, y)`:
`negSumSecondPartials v σ y = -secondDerivTrace (secondDerivField v σ y)`. -/
def negSumSecondPartials (v : ℝ → Space → Space) (σ : ℝ) (y : Space) : Space := -secondDerivTrace (secondDerivField v σ y)

end

open MeasureTheory in
open scoped ContDiff ENNReal InnerProductSpace in
/-- The weight of the piece `β` of `m.epsP` at the mode `ι` and the point `y`:
`epsWeight m β ι y = PieceWeights.sgn (m.epsP β).modes ι * (m.epsP β).wt y`. -/
def epsWeight {C : Type} {nE : ℕ} {nM : ℕ} (m : PieceWeights C nE nM) (β : Fin nE) : ℤ × ℤ → Space → ℝ :=
  fun ι y => PieceWeights.sgn (m.epsP β).modes ι * (m.epsP β).wt y

end Breakdown

namespace Breakdown.ModeWeights

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- For every proposition `p`, the indicator `ModeWeights.ind p` is at most `1`. -/
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by
  unfold ind
  split_ifs <;> norm_num

end Breakdown.ModeWeights

/-! ### Lemmas shared by several modules -/

namespace Breakdown

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- The term of the mode `ι` in the pairing with the weights `muW` of `m`:
`termMu m v Q ι σ y = Re (i * muW (classOf ι) y * cdot (modeVel ι v σ y) (modeVel ι Q σ y))`. -/
def termMu {C : Type} (m : ModeWeights C) (v Q : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  (Complex.I * (m.muW (m.classOf ι) y : ℂ) * cdot (modeVel ι v σ y) (modeVel ι Q σ y)).re

/-- The curl of a field that depends on time: `vortField X σ y = curlVec (fderiv ℝ (X σ) y)`. -/
def vortField (X : ℝ → Space → Space) : ℝ → Space → Space := fun σ y => curlVec (fderiv ℝ (X σ) y)

/-- The mode `ι` of the field `scaledField v`, which is `v` divided by `1 + ‖y‖`, is the mode of `v`
divided by `1 + ‖y‖`, in each coordinate `i`. -/
theorem modeVel_scaledField (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) (i : Fin 3) :
    modeVel ι (Breakdown.scaledField v) σ y i = ((1 + ‖y‖)⁻¹ : ℝ) * modeVel ι v σ y i := by
  have e : ∀ τ φ : ℝ, Breakdown.axialRot (-φ) (Breakdown.scaledField v (σ + τ) (Breakdown.axialRot φ y)) i
      = (1 + ‖y‖)⁻¹ * Breakdown.axialRot (-φ) (v (σ + τ) (Breakdown.axialRot φ y)) i := by
    intro τ φ
    unfold Breakdown.scaledField
    rw [axialRot_smul_apply, rot_norm]
  unfold modeVel modeAverage
  simp only [e]
  push_cast
  have e2 : ∀ τ φ : ℝ, Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I))
      * (((1 + ‖y‖ : ℝ) : ℂ)⁻¹ * ((Breakdown.axialRot (-φ) (v (σ + τ) (Breakdown.axialRot φ y)) i : ℝ) : ℂ))
      = ((1 + ‖y‖ : ℝ) : ℂ)⁻¹ * (Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I))
        * ((Breakdown.axialRot (-φ) (v (σ + τ) (Breakdown.axialRot φ y)) i : ℝ) : ℂ)) := fun τ φ => by ring
  push_cast at e2
  simp only [e2, intervalIntegral.integral_const_mul]
  ring

/-- For admissible piece weights `m`, every weight `epsWeight m β ι y` is at most `epsSup` in absolute
value. -/
theorem abs_epsWeight_le {C : Type} {nE nM : ℕ} {m : PieceWeights C nE nM} {P : ℝ} {h : HarmonicBounds}
    {w : Space → ℝ} {W : ℝ → Space → Space} {w₀ epsSup epsGradSup ratio : ℝ}
    (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio) (β : Fin nE) (ι : ℤ × ℤ) (y : Space) :
    |epsWeight m β ι y| ≤ epsSup := by
  unfold epsWeight
  rw [abs_mul, abs_of_nonneg (hm.eps_wt_nonneg β y)]
  refine (mul_le_of_le_one_left (hm.eps_wt_nonneg β y) (abs_sgn_le _ _)).trans ?_
  refine le_trans ?_ (hm.eps_sum_le y)
  exact Finset.single_le_sum (f := fun β => (m.epsP β).wt y) (fun β _ => hm.eps_wt_nonneg β y)
    (Finset.mem_univ β)

/-- The mode `ι` of the field `dampedField v`, which is `v` divided by `√(1 + ‖y‖²)`, is the mode of
`v` divided by `√(1 + ‖y‖²)`, coordinate by coordinate. -/
theorem modeVel_dampedField (ι : ℤ × ℤ) (v : ℝ → Space → Space) (σ : ℝ) (y : Space) :
    modeVel ι (dampedField v) σ y =
      fun i => (((Real.sqrt (1 + ‖y‖ ^ 2))⁻¹ : ℝ) : ℂ) * modeVel ι v σ y i := by
  funext i
  unfold modeVel dampedField
  rw [← modeAverage_const_mul]
  congr 1
  funext τ φ j
  rw [rot_norm, axialRot_smul, PiLp.smul_apply, smul_eq_mul]

/-- The squared norm of the mode `ι` of `scaledField v` at `(σ, y)` is the squared norm of the mode of
`v` divided by `(1 + ‖y‖)²`. -/
theorem cnormSq_modeVel_scaledField (v : ℝ → Space → Space) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) :
    cnormSq (Breakdown.modeVel ι (Breakdown.scaledField v) σ y) = cnormSq (Breakdown.modeVel ι v σ y) / (1 + ‖y‖) ^ 2 := by
  have hrot : ∀ φ : ℝ, ‖Breakdown.axialRot φ y‖ = ‖y‖ := fun φ => rot_norm φ y
  have e : ∀ i, Breakdown.modeVel ι (Breakdown.scaledField v) σ y i = ((1 + ‖y‖)⁻¹ : ℝ) * Breakdown.modeVel ι v σ y i := by
    intro i
    have e1 : ∀ τ φ : ℝ, Breakdown.axialRot (-φ) (Breakdown.scaledField v (σ + τ) (Breakdown.axialRot φ y)) i
        = (1 + ‖y‖)⁻¹ * Breakdown.axialRot (-φ) (v (σ + τ) (Breakdown.axialRot φ y)) i := by
      intro τ φ
      unfold Breakdown.scaledField
      rw [axialRot_smul_apply, hrot]
    unfold Breakdown.modeVel modeAverage
    simp only [e1]
    push_cast
    have e2 : ∀ τ φ : ℝ, Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I))
        * (((1 + ‖y‖ : ℝ) : ℂ)⁻¹ * ((Breakdown.axialRot (-φ) (v (σ + τ) (Breakdown.axialRot φ y)) i : ℝ) : ℂ))
        = ((1 + ‖y‖ : ℝ) : ℂ)⁻¹ * (Complex.exp (-(((2 * Real.pi * ι.1 * τ + ι.2 * φ : ℝ) : ℂ) * Complex.I))
          * ((Breakdown.axialRot (-φ) (v (σ + τ) (Breakdown.axialRot φ y)) i : ℝ) : ℂ)) := fun τ φ => by ring
    push_cast at e2
    simp only [e2, intervalIntegral.integral_const_mul]
    ring
  have hpos : 0 < 1 + ‖y‖ := by positivity
  unfold cnormSq
  simp only [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← Finset.mul_sum, inv_pow, div_eq_inv_mul]

end

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal in
/-- Each component of the curl of a continuous linear map `G` of `ℝ³` is at most `9 ‖G‖` in absolute
value. -/
theorem abs_curlVec_le (G : Space →L[ℝ] Space) (l : Fin 3) : |curlVec G l| ≤ 9 * ‖G‖ := by
  rw [curlVec_apply]
  exact abs_sum_sum_three_le_nine_mul _ _ (fun a b => eps_mul_le _ _ _ _ _ (entry_abs_le G a b))

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- The squared norm of the mode `ι` of `dampedField v` at `(σ, y)` is the squared norm of the mode of
`v` divided by `1 + ‖y‖²`. -/
theorem cnormSq_modeVel_dampedField (ι : ℤ × ℤ) (v : ℝ → Space → Space) (σ : ℝ) (y : Space) :
    cnormSq (modeVel ι (dampedField v) σ y) = cnormSq (modeVel ι v σ y) / (1 + ‖y‖ ^ 2) := by
  rw [modeVel_dampedField]
  have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
  unfold cnormSq
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← Finset.mul_sum, inv_pow, Real.sq_sqrt hpos.le, div_eq_inv_mul]

end Breakdown
