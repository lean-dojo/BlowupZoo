/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import Euler.Analysis.Cylinder.Cover.Geometry.Coordinates
import Euler.Analysis.Sobolev.Basic
import Euler.Analysis.Sobolev.Embedding.DerivativeNorm
import Euler.Analysis.Sobolev.Products.Estimates
public import Euler.Analysis.Transport.Commutator.Derivatives
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Derivative-word Sobolev norms on ℝ³ × T

The cylinder ℝ³ × T is four-dimensional, so a derivative word of order `n` is a map `Fin n → Fin 4`,
with direction `0` the angle and `1, 2, 3` the spatial coordinates. `liftSobolevNorm s f` is the ℓ¹
sum over all words of length at most `s` of the L² norms of the word derivatives of a classical
field. This is the ℓ¹ convention over ordered words of the derivative norms (2.8) in §2.4 of the
paper. Each summand is an `ENNReal.toReal`, so a word derivative outside L² contributes zero; every
estimate here therefore carries an explicit `MemLp` hypothesis on the words it uses. The main result
is the embedding H³ ↪ L∞ (`cylinder_pointwise_le_H3`), proved by localizing with a fixed bump in a
Euclidean chart. Two other Sobolev conventions live next door: the closed-graph space `SobolevSpace`
in `Euler.Analysis.Cylinder.Sobolev.Space` with the sup norm over words, and its ℓ¹ norm
`Euler.CylinderSobolevSpace.sumNorm` in `Euler.Analysis.Cylinder.Sobolev.Operators`.

## Main definitions

* `standardDirection`, `spatialDirection`: the coordinate direction `i` of the cylinder and its
  spatial part
* `iteratedFieldDerivative`: the classical derivative along a word `w`; the head `w 0` is
  differentiated last
* `liftSobolevNorm`: the ℓ¹ Sobolev norm `∑_{n ≤ s} ∑_{|w| = n} ‖∂_w f‖_{L²}` of a classical
  cylinder field
* `euclideanLift`: the field read in Euclidean coordinates of ℝ⁴ centered at a cylinder point `x`
* `totalMagnitude`: the pointwise sum of all word magnitudes through order `s`
* `translated`: the translate `y ↦ f (y + x)` of a cylinder field
* `localBump`: the fixed smooth bump on ℝ⁴ equal to one on the ball of radius `period` and supported
  in the ball of radius `2 · period`
* `localized`: the Schwartz function `bump · f` read in the Euclidean chart centered at `x`
* `cylinderEmbeddingConstant`: the H³ ↪ L∞ constant on the cylinder

## Main results

* `euclideanLift_eq_translated_cover`: the Euclidean lift centered at `x` is the translate by `x`
  read through the covering map
* `totalMagnitude_memLp`: the total magnitude is in L² when every word through order `s` is
* `localBump_support`: the bump is supported where the angular chart coordinate satisfies
  `|z 0| ≤ 2 · period`
* `liftSobolevNorm_mono`: the ℓ¹ Sobolev norm is monotone in the order
* `cylinder_pointwise_le_H3`: the H³ ↪ L∞ embedding on ℝ³ × T for smooth fields whose words through
  order three are in L²
* `iteratedFieldDerivative_comp_exists`: composing two derivative words gives a word of the combined
  length
* `word_L2_le_liftSobolevNorm`: each word L² norm through order `s` is bounded by
  `liftSobolevNorm s`
* `word_memLp`: composing two words of total length at most `s` stays in L² when every word through
  order `s` is

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 2.4.
-/

public section

noncomputable section

section

namespace Euler.CylinderSobolev

open MeasureTheory Euler.Sobolev Euler.SobolevProducts Euler.SobolevDerivativeNorm
open Euler.LiftedGradientSpace Euler.MetricTransport Euler.TransportDerivatives
open Euler.CylinderCoordinates
open scoped SchwartzMap ENNReal NNReal ContDiff Topology LineDeriv

/-- The coordinate direction `i` of the cylinder: `0` is the angle and `i + 1` the spatial axis `i`.
-/
@[expose] noncomputable def standardDirection (i : Fin 4) : LiftTangent :=
  coordinateEquiv (EuclideanSpace.single i 1)

/-- Direction `0` is the unit angular vector. -/
@[simp] theorem standardDirection_zero : standardDirection 0 = (0,1) := by rfl

/-- Direction `i + 1` is the spatial unit vector along axis `i`. -/
@[simp] theorem standardDirection_succ (i : Fin 3) :
    standardDirection i.succ = (EuclideanSpace.single i 1, 0) := by
  apply Prod.ext
  · ext j
    simp [standardDirection]
  · simp [standardDirection]

/-- Every standard angular or spatial cylinder coordinate vector has norm one. -/
theorem standardDirection_norm (i : Fin 4) : ‖standardDirection i‖ = 1 := by
  cases i using Fin.cases <;> simp [Prod.norm_def]

/-- Every standard coordinate vector has norm at most one. -/
theorem standardDirection_norm_le (i : Fin 4) : ‖standardDirection i‖ ≤ 1 :=
  (standardDirection_norm i).le

/-- The spatial part `(standardDirection i).1` of the coordinate direction `i`: zero for the angle,
the unit vector of the axis for a spatial direction. -/
@[expose] def spatialDirection (i : Fin 4) : ℝ^3 := (standardDirection i).1

/-- The spatial part of every coordinate direction has norm at most one. -/
theorem spatialDirection_norm_le (i : Fin 4) : ‖spatialDirection i‖ ≤ 1 :=
  (norm_fst_le (standardDirection i)).trans (standardDirection_norm_le i)

variable (period : ℝ)

section Fields

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The classical derivative along a word `w`; the head `w 0` is differentiated last. -/
@[expose] noncomputable def iteratedFieldDerivative : {n : ℕ} → (Fin n → Fin 4) →
    (LiftDomain period → F) → LiftDomain period → F
  | 0, _, f => f
  | _n+1, w, f => fieldDerivative period (standardDirection (w 0))
      (iteratedFieldDerivative (Fin.tail w) f)

/-- The empty word leaves the field unchanged. -/
@[simp] theorem iteratedFieldDerivative_zero (w : Fin 0 → Fin 4) (f : LiftDomain period → F) :
    iteratedFieldDerivative period w f = f := by rfl

/-- A word of length `n + 1` differentiates the tail word first and then the head direction. -/
@[simp] theorem iteratedFieldDerivative_succ {n : ℕ} (w : Fin (n + 1) → Fin 4)
    (f : LiftDomain period → F) :
    iteratedFieldDerivative period w f = fieldDerivative period (standardDirection (w 0))
      (iteratedFieldDerivative period (Fin.tail w) f) := by rfl

/-- The ℓ¹ Sobolev norm `∑_{n ≤ s} ∑_{|w| = n} ‖∂_w f‖_{L²}` of a classical cylinder field. A word
derivative that is not in L² has infinite `eLpNorm`, whose `toReal` is zero, so this quantity is a
Sobolev norm only for fields whose words through order `s` satisfy `MemLp _ 2`; every estimate using
it assumes this. -/
@[expose] noncomputable def liftSobolevNorm (s : ℕ) (f : LiftDomain period → F)
    [Fact (0 < period)] : ℝ :=
  Finset.sum (Finset.range (s+1)) (fun n ↦ ∑ w : Fin n → Fin 4,
    (eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)).toReal)

/-- Word derivatives of a field with smooth local lifts again have smooth local lifts. -/
theorem iteratedFieldDerivative_smooth {n : ℕ} (w : Fin n → Fin 4)
    (f : LiftDomain period → F) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (iteratedFieldDerivative period w f) x) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    exact fieldDerivative_smooth period _ _ (ih (Fin.tail w))

/-- The field read in Euclidean coordinates of ℝ⁴ centered at a cylinder point `x`. -/
@[expose] noncomputable def euclideanLift (f : LiftDomain period → F) (x : LiftDomain period) :
    ℝ^4 → F :=
  localFieldLift period f x ∘ coordinateEquiv

/-- The Euclidean lift of a field with smooth local lifts is smooth. -/
theorem euclideanLift_smooth (f : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) :
    ContDiff ℝ ∞ (euclideanLift period f x) := (hf x).comp coordinateEquiv.contDiff

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The Euclidean lift at the origin is the value of the field at the center. -/
theorem euclideanLift_zero (f : LiftDomain period → F) (x : LiftDomain period) :
    euclideanLift period f x 0 = f x := by
  change localFieldLift period f x (coordinateEquiv 0) = _
  rw [map_zero]
  simp [localFieldLift]

/-- A cylinder directional derivative is the Fréchet derivative of the Euclidean lift. -/
private theorem euclideanLift_fieldDerivative (f : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (v z : ℝ^4)
    (x : LiftDomain period) :
    euclideanLift period (fieldDerivative period (coordinateEquiv v) f) x z =
      fderiv ℝ (euclideanLift period f x) z v := by
  have hchain := ((hf x).differentiable (by simp) (coordinateEquiv z)).hasFDerivAt.comp z
    coordinateEquiv.hasFDerivAt
  rw [euclideanLift, localFieldLift_fieldDerivative]
  change fderiv ℝ (localFieldLift period f x) (coordinateEquiv z) (coordinateEquiv v) = _
  rw [show fderiv ℝ (euclideanLift period f x) z =
      (fderiv ℝ (localFieldLift period f x) (coordinateEquiv z)).comp
        coordinateEquiv.toContinuousLinearMap from hchain.fderiv]
  rfl

/-- The Euclidean lift of a word derivative is the corresponding entry of the Fréchet tensor. -/
theorem euclideanLift_iteratedFieldDerivative {n : ℕ} (w : Fin n → Fin 4)
    (f : LiftDomain period → F) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (x : LiftDomain period) (z : ℝ^4) :
    euclideanLift period (iteratedFieldDerivative period w f) x z =
      iteratedFDeriv ℝ n (euclideanLift period f x) z
        (fun j ↦ EuclideanSpace.single (w j) 1) := by
  induction n generalizing z with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [iteratedFieldDerivative_succ, standardDirection,
      euclideanLift_fieldDerivative _ _ (iteratedFieldDerivative_smooth period (Fin.tail w) f hf),
      iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply]
    · congr 2
      funext y
      exact ih (Fin.tail w) y
    · exact (euclideanLift_smooth period f hf x).differentiable_iteratedFDeriv
        (show (n : ℕ∞ω) < (∞ : ℕ∞ω) by exact_mod_cast ENat.natCast_lt_top n) z

/-- The operator norm of the `n`-th Fréchet tensor is at most the sum of all word derivatives of
order `n`. -/
theorem euclideanLift_tensor_norm_le (n : ℕ) (f : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) (z : ℝ^4) :
    ‖iteratedFDeriv ℝ n (euclideanLift period f x) z‖ ≤
      ∑ w : Fin n → Fin 4, ‖euclideanLift period (iteratedFieldDerivative period w f) x z‖ := by
  have h := multilinear_norm_le_coordinate_sum 4 n (iteratedFDeriv ℝ n (euclideanLift period f x) z)
  simpa only [euclideanLift_iteratedFieldDerivative period _ f hf] using h

/-- The pointwise sum `∑_{|w| = n} |∂_w f(x)|` over the words of one order. -/
@[expose]
noncomputable def wordMagnitude (n : ℕ) (f : LiftDomain period → F) (x : LiftDomain period) : ℝ :=
  ∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative period w f x‖

/-- Word magnitudes are nonnegative. -/
private theorem wordMagnitude_nonneg (n : ℕ) (f : LiftDomain period → F) (x : LiftDomain period) :
    0 ≤ wordMagnitude period n f x := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)

/-- The pointwise sum of all word magnitudes through order `s`. -/
noncomputable def totalMagnitude (s : ℕ) (f : LiftDomain period → F) (x : LiftDomain period) : ℝ :=
  Finset.sum (Finset.range (s+1)) (fun n ↦ wordMagnitude period n f x)

/-- Total magnitudes are nonnegative. -/
theorem totalMagnitude_nonneg (s : ℕ) (f : LiftDomain period → F) (x : LiftDomain period) :
    0 ≤ totalMagnitude period s f x :=
  Finset.sum_nonneg (fun n _ ↦ wordMagnitude_nonneg period n f x)

/-- The word magnitude of one order is bounded by the total through any larger order. -/
theorem wordMagnitude_le_total (s n : ℕ) (hn : n ≤ s) (f : LiftDomain period → F)
    (x : LiftDomain period) : wordMagnitude period n f x ≤ totalMagnitude period s f x :=
  Finset.single_le_sum (fun j _ ↦ wordMagnitude_nonneg period j f x)
    (Finset.mem_range.2 (by omega))

end Fields

section Translations

variable [Fact (0 < period)]
variable {F : Type*} [NormedAddCommGroup F]

/-- The translate `y ↦ f (y + x)` of a cylinder field. -/
@[expose] noncomputable def translated (f : LiftDomain period → F) (x : LiftDomain period) :
    LiftDomain period → F := fun y ↦ f (y + x)

/-- Translation preserves the L² norm. -/
private theorem eLpNorm_translated (f : LiftDomain period → F)
    (hf : AEStronglyMeasurable f (liftMeasure period)) (x : LiftDomain period) :
    eLpNorm (translated period f x) 2 (liftMeasure period) = eLpNorm f 2 (liftMeasure period) :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_translation period x)

/-- Translation preserves square integrability. -/
private theorem memLp_translated (f : LiftDomain period → F)
    (hf : MemLp f 2 (liftMeasure period)) (x : LiftDomain period) :
    MemLp (translated period f x) 2 (liftMeasure period) :=
  hf.comp_measurePreserving (measurePreserving_translation period x)

variable [NormedSpace ℝ F]

omit [Fact (0 < period)] [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The Euclidean lift centered at `x` is the translate by `x` read through the covering map. -/
theorem euclideanLift_eq_translated_cover (f : LiftDomain period → F)
    (x : LiftDomain period) (z : ℝ^4) :
    euclideanLift period f x z = translated period f x (euclideanCover period z) := by
  change f (x.1 + (coordinateEquiv z).1, x.2 + ((coordinateEquiv z).2 : AddCircle period)) =
    f ((coveringMap period (coordinateEquiv z)) + x)
  congr 1
  ext <;> simp [coveringMap, add_comm]

/-- A word magnitude is in L² when each of its words is. -/
private theorem wordMagnitude_memLp (n : ℕ) (f : LiftDomain period → F)
    (hf : ∀ w : Fin n → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) :
    MemLp (wordMagnitude period n f) 2 (liftMeasure period) :=
  memLp_finsetSum _ (fun w _ ↦ (hf w).norm)

/-- The L² norm of a word magnitude is at most the sum of the L² norms of its words. -/
private theorem eLpNorm_wordMagnitude_le (n : ℕ) (f : LiftDomain period → F)
    (hf : ∀ w : Fin n → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) :
    eLpNorm (wordMagnitude period n f) 2 (liftMeasure period) ≤
      ∑ w : Fin n → Fin 4, eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period) := by
  have he : wordMagnitude period n f = ∑ w : Fin n → Fin 4,
      (fun x ↦ ‖iteratedFieldDerivative period w f x‖) := by
    funext x
    simp [wordMagnitude]
  rw [he]
  calc
    _ ≤ ∑ w : Fin n → Fin 4,
        eLpNorm (fun x ↦ ‖iteratedFieldDerivative period w f x‖) 2 (liftMeasure period) :=
      eLpNorm_sum_le (by norm_num)
    _ = _ := Finset.sum_congr rfl fun w _ ↦
      eLpNorm_norm _ (hf w).aestronglyMeasurable

/-- The total magnitude is in L² when every word through order `s` is. -/
theorem totalMagnitude_memLp (s : ℕ) (f : LiftDomain period → F)
    (hf : ∀ n ≤ s, ∀ w : Fin n → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) :
    MemLp (totalMagnitude period s f) 2 (liftMeasure period) :=
  memLp_finsetSum _
      (fun n hn ↦ wordMagnitude_memLp period n f (hf n (by simpa using Finset.mem_range.1 hn)))

/-- The L² norm of the total magnitude is at most `liftSobolevNorm`. -/
theorem totalMagnitude_L2_le (s : ℕ) (f : LiftDomain period → F)
    (hf : ∀ n ≤ s, ∀ w : Fin n → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) :
    ‖(totalMagnitude_memLp period s f hf).toLp (totalMagnitude period s f)‖ ≤
      liftSobolevNorm period s f := by
  have he : totalMagnitude period s f = ∑ n ∈ Finset.range (s+1), wordMagnitude period n f := by
    funext x
    simp [totalMagnitude]
  have hA : eLpNorm (totalMagnitude period s f) 2 (liftMeasure period) ≤
      ∑ n ∈ Finset.range (s+1), eLpNorm (wordMagnitude period n f) 2 (liftMeasure period) := by
    rw [he]
    exact eLpNorm_sum_le (by norm_num)
  have hB : (∑ n ∈ Finset.range (s+1), eLpNorm (wordMagnitude period n f) 2 (liftMeasure period)) ≤
      ∑ n ∈ Finset.range (s+1), ∑ w : Fin n → Fin 4,
        eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period) := by
    exact Finset.sum_le_sum (fun n hn ↦ eLpNorm_wordMagnitude_le period n f
      (hf n (by simpa using Finset.mem_range.1 hn)))
  have hfin (n : ℕ) (hn : n ∈ Finset.range (s+1)) :
      (∑ w : Fin n → Fin 4, eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)) ≠
          ⊤ :=
    ENNReal.sum_ne_top.2 (fun w _ ↦ (hf n (by simpa using Finset.mem_range.1 hn) w).eLpNorm_ne_top)
  have hreal := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) (hA.trans hB)
  rw [Lp.norm_toLp]
  convert hreal using 1
  rw [ENNReal.toReal_sum hfin]
  apply Finset.sum_congr rfl
  intro n hn
  exact (ENNReal.toReal_sum (fun w _ ↦
    (hf n (by simpa using Finset.mem_range.1 hn) w).eLpNorm_ne_top)).symm

end Translations

variable [Fact (0 < period)]

/-- The fixed smooth bump on ℝ⁴ equal to one on the ball of radius `period` and supported in the
ball of radius `2 · period`. -/
noncomputable def localBump : ContDiffBump (0 : ℝ^4) where
  rIn := period
  rOut := 2 * period
  rIn_pos := Fact.out
  rIn_lt_rOut := by have h : 0 < period := Fact.out; linarith

/-- The bump is smooth. -/
theorem localBump_smooth : ContDiff ℝ ∞ (localBump period) := (localBump period).contDiff

/-- The bump equals one at the origin. -/
private theorem localBump_zero : localBump period 0 = 1 :=
  (localBump period).one_of_mem_closedBall
    (by simpa [localBump] using (show 0 ≤ period from (Fact.out : 0 < period).le))

/-- The bump is supported where the angular chart coordinate satisfies `|z 0| ≤ 2 · period`. -/
private theorem localBump_support :
    tsupport (localBump period) ⊆ ({z : ℝ^4 | |z 0| ≤ 2 * period}) := by
  rw [(localBump period).tsupport_eq]
  intro z hz
  have hnorm : ‖z‖ ≤ 2 * period := by simpa [localBump] using hz
  exact (PiLp.norm_apply_le z 0).trans hnorm

/-- The bump as a real Schwartz function. -/
noncomputable def bumpSchwartz : 𝓢(ℝ^4, ℝ) :=
  (localBump period).hasCompactSupport.toSchwartzMap (localBump_smooth period)

/-- The sup bound on the `j`-th derivative of the bump, its Schwartz seminorm of order `(0, j)`. -/
noncomputable def bumpBound (j : ℕ) : NNReal :=
  ⟨SchwartzMap.seminorm ℝ 0 j (bumpSchwartz period), apply_nonneg _ _⟩

/-- Every derivative of the bump is bounded by `bumpBound`. -/
private theorem localBump_derivative_bound (j : ℕ) (z : ℝ^4) :
    ‖iteratedFDeriv ℝ j (localBump period) z‖ ≤ bumpBound period j :=
  SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (bumpSchwartz period) j z

/-- The Leibniz constant `∑_{j ≤ n} C(n, j) · bumpBound j` for localizing at order `n`. -/
noncomputable def bumpCoefficient (n : ℕ) : NNReal :=
  Finset.sum (Finset.range (n+1)) (fun j ↦ (n.choose j : ℝ≥0) * bumpBound period j)

/-- The Schwartz function `bump · f` read in the Euclidean chart centered at `x`. -/
noncomputable def localized (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) : 𝓢(ℝ^4, ℂ) :=
  ((localBump period).hasCompactSupport.smul_right (f' := euclideanLift period f x)).toSchwartzMap
    ((localBump_smooth period).smul (euclideanLift_smooth period f hf x))

/-- Pointwise formula for the localization. -/
@[simp] private theorem localized_apply (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) (z : ℝ^4) :
    localized period f hf x z = localBump period z • euclideanLift period f x z := rfl

/-- The localization at the origin is the value of the field at the center. -/
private theorem localized_zero (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) :
    localized period f hf x 0 = f x := by
  rw [localized_apply, localBump_zero, one_smul, euclideanLift_zero]

/-- The localization is supported in the chart strip `|z 0| ≤ 2 · period`. -/
private theorem localized_tsupport (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) :
    tsupport (localized period f hf x) ⊆ ({z : ℝ^4 | |z 0| ≤ 2 * period}) :=
  (tsupport_smul_subset_left (localBump period) (euclideanLift period f x)).trans
    (localBump_support period)

/-- By the Leibniz rule, every Fréchet derivative of the localization is bounded by
`bumpCoefficient n` times the total word magnitude of `f`. -/
private theorem localized_tensor_norm_le (n : ℕ) (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) (z : ℝ^4) :
    ‖iteratedFDeriv ℝ n (localized period f hf x) z‖ ≤
      bumpCoefficient period n * translated period (totalMagnitude period n f) x
        (euclideanCover period z) := by
  have hA := norm_iteratedFDeriv_smul_le (localBump_smooth period)
    (euclideanLift_smooth period f hf x) z (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  apply hA.trans
  change (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) *
    ‖iteratedFDeriv ℝ j (localBump period) z‖ *
      ‖iteratedFDeriv ℝ (n-j) (euclideanLift period f x) z‖) ≤ _
  have hB (j : ℕ) (_ : j ∈ Finset.range (n+1)) :
      ‖iteratedFDeriv ℝ (n-j) (euclideanLift period f x) z‖ ≤
        translated period (totalMagnitude period n f) x (euclideanCover period z) := by
    have hT := euclideanLift_tensor_norm_le period (n-j) f hf x z
    simp only [euclideanLift_eq_translated_cover, translated] at hT
    exact hT.trans (wordMagnitude_le_total period n (n-j) (by omega) f _)
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), ((n.choose j : ℝ) * bumpBound period j) *
        translated period (totalMagnitude period n f) x (euclideanCover period z) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (localBump_derivative_bound period j z) (Nat.cast_nonneg _))
        (hB j hj) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (bumpBound period j).coe_nonneg)
    _ = _ := by simp only [bumpCoefficient, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_natCast,
      Finset.sum_mul]

/-- Each pure directional derivative of the localization keeps the chart support. -/
private theorem directional_localized_support (n : ℕ) (i : Fin 4) (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) :
    Function.support (directional 4 n (EuclideanSpace.single i 1) (localized period f hf x)) ⊆
      ({z : ℝ^4 | |z 0| ≤ 2 * period}) := by
  have he : (directional 4 n (EuclideanSpace.single i 1) (localized period f hf x) :
      ℝ^4 → ℂ) = (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ^4) ℂ ↦
        T (fun _ ↦ EuclideanSpace.single i 1)) ∘ iteratedFDeriv ℝ n (localized period f hf x) := by
    funext z
    exact SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv
  rw [he]
  exact subset_closure.trans ((tsupport_comp_subset (by simp) _).trans
    ((tsupport_iteratedFDeriv_subset n).trans (localized_tsupport period f hf x)))

/-- Every localized pure derivative has L² norm at most `bumpCoefficient n · 6^{1/2}` times
`liftSobolevNorm n f`; the factor `6^{1/2}` comes from the chart comparison `localized_L2_le`. -/
private theorem localized_directional_L2_le (n : ℕ) (i : Fin 4) (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ n, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) (x : LiftDomain period) :
    ‖(directional 4 n (EuclideanSpace.single i 1) (localized period f hf x)).toLp 2‖ ≤
      (bumpCoefficient period n : ℝ) * (6 : ℝ) ^ (1/2 : ℝ) * liftSobolevNorm period n f := by
  let q := totalMagnitude period n f
  have hq : MemLp q 2 (liftMeasure period) := totalMagnitude_memLp period n f hfL2
  have hqt := memLp_translated period q hq x
  have hb (z : ℝ^4) :
      ‖directional 4 n (EuclideanSpace.single i 1) (localized period f hf x) z‖ ≤
        (bumpCoefficient period n : ℝ) * ‖translated period q x (euclideanCover period z)‖ := by
    rw [directional, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    have hA := (iteratedFDeriv ℝ n (localized period f hf x) z).le_opNorm
      (fun _ : Fin n ↦ EuclideanSpace.single i (1 : ℝ))
    simp only [PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] at hA
    have hB := localized_tensor_norm_le period n f hf x z
    change _ ≤ (bumpCoefficient period n : ℝ) * ‖totalMagnitude period n f (_ + x)‖
    rw [Real.norm_of_nonneg (totalMagnitude_nonneg period n f _)]
    exact hA.trans hB
  have hA := localized_L2_le period (translated period q x) hqt
    (directional 4 n (EuclideanSpace.single i 1) (localized period f hf x))
    (directional_localized_support period n i f hf x) (bumpCoefficient period n) hb
  have hnorm : ‖hqt.toLp (translated period q x)‖ = ‖hq.toLp q‖ := by
    simp only [Lp.norm_toLp, eLpNorm_translated period q hq.aestronglyMeasurable]
  rw [hnorm] at hA
  exact hA.trans (mul_le_mul_of_nonneg_left (totalMagnitude_L2_le period n f hfL2)
    (mul_nonneg (bumpCoefficient period n).coe_nonneg (Real.rpow_nonneg (by norm_num) _)))

/-- The ℓ¹ Sobolev norm is nonnegative. -/
theorem liftSobolevNorm_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : ℕ) (f : LiftDomain period → F) : 0 ≤ liftSobolevNorm period s f :=
  Finset.sum_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg))

/-- The ℓ¹ Sobolev norm is monotone in the order. -/
theorem liftSobolevNorm_mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s t : ℕ} (hst : s ≤ t) (f : LiftDomain period → F) :
    liftSobolevNorm period s f ≤ liftSobolevNorm period t f := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
  intro n _ _
  exact Finset.sum_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)

/-- The H³ ↪ L∞ constant on the cylinder. The factors `25` and `(2π)^{-3}` come from the Euclidean
estimate `pointwise_le_L2_third_derivatives`, `6^{1/2}` from `localized_L2_le`, and `4` from the
four third-order pure derivatives. -/
noncomputable def cylinderEmbeddingConstant : ℝ :=
  embeddingConstant 4 3 (by norm_num) * 25 * (6 : ℝ) ^ (1/2 : ℝ) *
    ((bumpCoefficient period 0 : ℝ) + (2 * Real.pi) ^ (-3 : ℤ) * 4 * bumpCoefficient period 3)

/-- The embedding constant is nonnegative. -/
theorem cylinderEmbeddingConstant_nonneg : 0 ≤ cylinderEmbeddingConstant period := by
  unfold cylinderEmbeddingConstant
  have hc : 0 ≤ embeddingConstant 4 3 (by norm_num) := norm_nonneg _
  positivity

/-- The H³ ↪ L∞ embedding on ℝ³ × T for smooth fields whose words through order three are in L². -/
theorem cylinder_pointwise_le_H3 (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ 3, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) (x : LiftDomain period) :
    ‖f x‖ ≤ cylinderEmbeddingConstant period * liftSobolevNorm period 3 f := by
  have hbase := localized_directional_L2_le period 0 0 f hf
    (fun j hj ↦ hfL2 j (by omega)) x
  have he : directional 4 0 (EuclideanSpace.single 0 1) (localized period f hf x) =
      localized period f hf x := by ext z; simp [directional]
  rw [he] at hbase
  have hbase' := hbase.trans (mul_le_mul_of_nonneg_left
    (liftSobolevNorm_mono period (show 0 ≤ 3 by omega) f)
    (mul_nonneg (bumpCoefficient period 0).coe_nonneg (Real.rpow_nonneg (by norm_num) _)))
  have hthird : (∑ i : Fin 4,
      ‖(directional 4 3 (EuclideanSpace.single i 1) (localized period f hf x)).toLp 2‖) ≤
        4 * ((bumpCoefficient period 3 : ℝ) * (6 : ℝ) ^ (1/2 : ℝ) *
            liftSobolevNorm period 3 f) := by
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) ↦
      localized_directional_L2_le period 3 i f hf hfL2 x)
  have hA := pointwise_le_L2_third_derivatives (localized period f hf x) 0
  rw [localized_zero] at hA
  have hB := add_le_add hbase' (mul_le_mul_of_nonneg_left hthird
    (zpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (-3 : ℤ)))
  have hC := mul_le_mul_of_nonneg_left hB
    (mul_nonneg (show 0 ≤ embeddingConstant 4 3 (by norm_num) from norm_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 25))
  refine hA.trans (hC.trans_eq ?_)
  unfold cylinderEmbeddingConstant
  ring

section WordComposition
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Fact (0 < period)] in
/-- Composing two derivative words gives a word of the combined length. -/
theorem iteratedFieldDerivative_comp_exists {m n : ℕ} (v : Fin n → Fin 4)
    (w : Fin m → Fin 4) (f : LiftDomain period → F) :
    ∃ u : Fin (m+n) → Fin 4, iteratedFieldDerivative period v
      (iteratedFieldDerivative period w f) = iteratedFieldDerivative period u f := by
  induction n with
  | zero => exact ⟨w, rfl⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih (Fin.tail v)
    refine ⟨Fin.cons (v 0) u, ?_⟩
    simp only [iteratedFieldDerivative_succ, Fin.cons_zero, Fin.tail_cons, hu]

/-- Each word L² norm through order `s` is bounded by `liftSobolevNorm s`. -/
theorem word_L2_le_liftSobolevNorm {s n : ℕ} (hn : n ≤ s) (w : Fin n → Fin 4)
    (f : LiftDomain period → F) :
    (eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)).toReal ≤
      liftSobolevNorm period s f := by
  have hA : (eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)).toReal ≤
      ∑ v : Fin n → Fin 4,
          (eLpNorm (iteratedFieldDerivative period v f) 2 (liftMeasure period)).toReal :=
    Finset.single_le_sum (f := fun v : Fin n → Fin 4 ↦
      (eLpNorm (iteratedFieldDerivative period v f) 2 (liftMeasure period)).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ w)
  have hB : (∑ v : Fin n → Fin 4,
      (eLpNorm (iteratedFieldDerivative period v f) 2 (liftMeasure period)).toReal) ≤
        liftSobolevNorm period s f :=
    Finset.single_le_sum (s := Finset.range (s+1)) (a := n)
      (f := fun j ↦ ∑ v : Fin j → Fin 4,
        (eLpNorm (iteratedFieldDerivative period v f) 2 (liftMeasure period)).toReal)
      (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg))
      (Finset.mem_range.2 (by omega))
  exact hA.trans hB

/-- Composing two words of total length at most `s` stays in L² when every word through order `s`
is. -/
theorem word_memLp {s m n : ℕ} (h : m + n ≤ s) (v : Fin n → Fin 4) (w : Fin m → Fin 4)
    (f : LiftDomain period → F)
    (hfL2 : ∀ j ≤ s, ∀ u : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period u f) 2 (liftMeasure period)) :
    MemLp (iteratedFieldDerivative period v (iteratedFieldDerivative period w f)) 2
      (liftMeasure period) := by
  obtain ⟨u, hu⟩ := iteratedFieldDerivative_comp_exists period v w f
  rw [hu]
  exact hfL2 (m+n) h u

end WordComposition

end Euler.CylinderSobolev

end

end
