/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Sobolev.Embedding.Smooth
public import Euler.LocalTheory.Sobolev.Tower
import Euler.LocalTheory.Evolution.Uniqueness
public import Euler.LocalTheory.Sobolev.Field.Scaling
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Smoothing operators on solenoidal L²

A `SmoothingOperator` is a symmetric contraction of `L²` into the solenoidal space that
commutes with translations and has smooth translation orbits. Its image lies in every
complete Sobolev space, and the lifts are bounded by the closed graph theorem. The smoothed field
then has jets bounded by `‖jetMap n‖·‖u‖₂` and sup norm bounded by `pointwiseCost·‖u‖₂`, and it
preserves word bounds and word energies. This is the abstract regularization used by the
approximation scheme of §5.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal
  Euler.MeanSmoothRepresentative Euler.MeanOrdinaryLift Euler.CylinderSobolevSpace
  Euler.ParameterWordGevrey Euler.SmoothSobolev Finset
open scoped ContDiff Topology

/-- A symmetric solenoidal contraction of `L²` with smooth translation orbits that commutes with
translations. -/
structure SmoothingOperator where
  /-- The smoothing operator on `L²`. -/
  op : L2 →L[ℝ] L2
  /-- Every output has smooth translation orbit. -/
  smooth : ∀ u, SmoothOrbit (op u)
  /-- The operator commutes with translations. -/
  translation : ∀ a u, EulerMeanSolenoidal.translation a (op u) =
    op (EulerMeanSolenoidal.translation a u)
  /-- The operator is symmetric. -/
  symmetric : ∀ u v, ⟪op u, v⟫_ℝ=⟪u, op v⟫_ℝ
  /-- The operator does not increase the `L²` norm. -/
  contraction : ∀ u, ‖op u‖ ≤ ‖u‖
  /-- Every output is divergence free. -/
  solenoidal : ∀ u, op u ∈ solenoidalSpace

namespace SmoothingOperator

variable (S : SmoothingOperator)

/-- The smooth representative of `S u`. -/
@[expose] def field (u : L2) : SmoothL2Field ℝ^3 := smoothL2Field (S.op u) (S.smooth u)

/-- The `L²` class of the smoothed field is `S u`. -/
@[simp] theorem field_toLp (u : L2) : (S.field u).toLp = S.op u := smoothL2Field_toLp _ _

/-- The value of the ordinary Sobolev lift is the ordinary lift. -/
private theorem valueOperator_ordinary (q : ℕ) (u : L2) (hu : SmoothOrbit u) :
    valueOperator 1 q (ordinarySobolev q u hu) = ordinaryLift u :=
  ordinarySobolev_value q u hu

/-- `S` as a linear map into the Sobolev space of order `q`. -/
def liftLinear (q : ℕ) : L2 →ₗ[ℝ] SobolevSpace 1 q where
  toFun u := ordinarySobolev q (S.op u) (S.smooth u)
  map_add' u v := by
    apply value_injective 1
    change valueOperator 1 q (ordinarySobolev q (S.op (u + v)) _) =
      valueOperator 1 q (ordinarySobolev q (S.op u) _ + ordinarySobolev q (S.op v) _)
    rw [(valueOperator 1 q).map_add]
    simp only [valueOperator_ordinary, map_add]
  map_smul' c u := by
    apply value_injective 1
    change valueOperator 1 q (ordinarySobolev q (S.op (c • u)) _) =
      valueOperator 1 q (c • ordinarySobolev q (S.op u) _)
    rw [(valueOperator 1 q).map_smul]
    simp only [valueOperator_ordinary, map_smul]

/-- The value of the linear lift. -/
@[simp] private theorem liftLinear_value (q : ℕ) (u : L2) :
    value 1 (S.liftLinear q u) = ordinaryLift (S.op u) := ordinarySobolev_value _ _ _

/-- `S` as a continuous linear map into the Sobolev space of order `q`, by the closed graph theorem.
-/
def lift (q : ℕ) : L2 →L[ℝ] SobolevSpace 1 q :=
  ContinuousLinearMap.ofSeqClosedGraph (g := S.liftLinear q) (by
    intro u x y hu hy
    apply value_injective 1
    rw [liftLinear_value]
    have hl := ((valueOperator 1 q).continuous.tendsto y).comp hy
    have hr := ((ordinaryLift.toContinuousLinearMap.comp S.op).continuous.tendsto x).comp hu
    have hv (z : L2) : valueOperator 1 q (S.liftLinear q z) = ordinaryLift (S.op z) :=
      S.liftLinear_value q z
    simp only [Function.comp_def, hv] at hl
    change Tendsto (fun n ↦ ordinaryLift (S.op (u n))) atTop (𝓝 (ordinaryLift (S.op x))) at hr
    exact tendsto_nhds_unique hl hr)

/-- Evaluation of the lift. -/
@[simp] private theorem lift_apply (q : ℕ) (u : L2) :
    S.lift q u = ordinarySobolev q (S.op u) (S.smooth u) := rfl

/-- The `n`-th jet of the smoothed field as a continuous linear map of `u`. -/
def jetMap (n : ℕ) : L2 →L[ℝ] Lp (ℝ^3 [×n]→L[ℝ] ℝ^3) 2 (volume : Measure ℝ^3) :=
  (ordinaryTensorOperator n).comp (S.lift n)

/-- The `n`-th jet of the smoothed field is `jetMap n u`. -/
theorem field_jetLp (u : L2) (n : ℕ) : (S.field u).jetLp n = S.jetMap n u := by
  rw [jetMap, ContinuousLinearMap.comp_apply, lift_apply]
  have h := ordinaryTensorOperator_apply (S.field u) n
  simpa only [field_toLp] using h.symm

/-- Jets of the smoothed field along a continuous path are continuous. -/
theorem field_jet_continuous {K : Type*} [TopologicalSpace K]
    (u : K → L2) (hu : Continuous u) (n : ℕ) :
    Continuous (fun t ↦ (S.field (u t)).jetLp n) := by
  simp only [field_jetLp]
  exact (S.jetMap n).continuous.comp hu

/-- `‖∇ⁿ(S u)‖₂ ≤ ‖jetMap n‖·‖u‖₂`. -/
theorem field_jet_norm (u : L2) (n : ℕ) :
    ‖(S.field u).jetLp n‖ ≤ ‖S.jetMap n‖ * ‖u‖ := by
  rw [field_jetLp]
  exact (S.jetMap n).le_opNorm u

/-- The smoothed field is additive. -/
theorem field_add (u v : L2) : S.field (u + v) = addField (S.field u) (S.field v) := by
  apply smoothField_eq_of_toLp_eq
  simp only [field_toLp, toLp_addField, map_add]

/-- The smoothed field is homogeneous. -/
theorem field_smul (c : ℝ) (u : L2) : S.field (c • u) = scaleField c (S.field u) := by
  apply smoothField_eq_of_toLp_eq
  simp only [field_toLp, scaleField_toLp, map_smul]

/-- Word derivatives commute with `S` on smooth fields. -/
theorem field_word (A : SmoothL2Field ℝ^3) {n : ℕ} (w : Fin n → Fin 3) :
    (wordField (S.field A.toLp) w).toLp = S.op (wordField A w).toLp := by
  rw [word_toLp_eq_orbit, field_toLp, word_toLp_eq_orbit,
    ← wordDerivative_comp_clm basisVector S.op _ A.translation_contDiff]
  congr 2
  exact funext (fun a ↦ S.translation a A.toLp)

/-- `S` does not increase the norm of any word derivative. -/
private theorem field_word_norm (A : SmoothL2Field ℝ^3) {n : ℕ} (w : Fin n → Fin 3) :
    ‖(wordField (S.field A.toLp) w).toLp‖ ≤ ‖(wordField A w).toLp‖ := by
  rw [field_word]
  exact S.contraction _

/-- `S` preserves word bounds. -/
theorem field_wordBound (A : SmoothL2Field ℝ^3) (q : ℕ) (N : ℝ) (hN : WordBound q N A) :
    WordBound q N (S.field A.toLp) :=
  fun n hn w ↦ (S.field_word_norm A w).trans (hN n hn w)

/-- `S` does not increase word energies. -/
theorem field_energy_le (A : SmoothL2Field ℝ^3) (q : ℕ) :
    wordEnergy q (S.field A.toLp) ≤ wordEnergy q A :=
  sum_le_sum (fun _ _ ↦ sum_le_sum (fun w _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (S.field_word_norm A w) 2))

/-- The sup norm constant `smoothEmbeddingConstant·∑_{n<3} ‖jetMap n‖` of the smoothed field. -/
def pointwiseCost : ℝ := smoothEmbeddingConstant * (∑ n ∈ range 3, ‖S.jetMap n‖)

/-- The sup norm constant is nonnegative. -/
theorem pointwiseCost_nonneg : 0 ≤ S.pointwiseCost :=
  mul_nonneg smoothEmbeddingConstant_nonneg
    (sum_nonneg (fun n _ ↦ (S.jetMap n).opNorm_nonneg))

/-- `|S u(x)| ≤ pointwiseCost·‖u‖₂`. -/
theorem field_pointwise (u : L2) (x : ℝ^3) : ‖(S.field u).field x‖ ≤ S.pointwiseCost * ‖u‖ := by
  apply (real_pointwise_H2 (S.field u) x).trans
  calc
    _ ≤ smoothEmbeddingConstant * (∑ n ∈ range 3, ‖S.jetMap n‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun n _ ↦ S.field_jet_norm u n))
        smoothEmbeddingConstant_nonneg
    _ = _ := by rw [← sum_mul]; exact (mul_assoc _ _ _).symm

end SmoothingOperator
end EulerOrdinarySobolev
