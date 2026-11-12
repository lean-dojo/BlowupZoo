/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Mollification.Cylinder.Basic

public import Euler.Analysis.Cylinder.Sobolev.Space

/-!
# Operators on the cylinder Sobolev spaces

The coordinate projections of `SobolevSpace period q` are continuous linear maps, its sup norm is
comparable with the ℓ¹ norm `sumNorm` (the convention of `liftSobolevNorm` in
`Euler.Analysis.Cylinder.Sobolev.Basic` and of the paper), and bounded L² operators lift to Sobolev
operators. Translation-commuting operators such as mollifiers and translations lift coordinatewise
with the same norm (`liftOperator`); more general operators lift through a construction on strong
jets (`jetLift`). Cylinder translations are strongly continuous on every Sobolev space.

## Main definitions

* `arrayOperator`: the continuous inclusion of the Sobolev space into its finite derivative array
* `valueOperator`: continuous evaluation of the underlying L² field
* `wordOperator`: continuous evaluation of one derivative coordinate
* `sumNorm`: the ℓ¹ Sobolev norm `∑_w ‖u_w‖_{L²}`, the convention of the paper and of
  `liftSobolevNorm`
* `jetLift`: lift an L² operator from order `p` to order `q` using a construction of strong
  derivative jets
* `liftOperator`: a translation-commuting L² operator acts on every derivative coordinate
* `sobolevTranslation`: cylinder translation as a bounded operator on the Sobolev space

## Main results

* `norm_le_sumNorm`: the sup norm of the array is bounded by the ℓ¹ norm
* `sumNorm_le_card_norm`: the ℓ¹ norm is at most the number of words times the sup norm
* `sumNorm_eq_jet`: the ℓ¹ norm of an array equals the norm of its reconstructed strong jet
* `jetLift_value`: the lifted operator retains its prescribed L² action
* `jetLift_bound`: a derivative-sum estimate gives a bound in the complete Sobolev norm
* `liftOperator_bound`: the lifted Sobolev operator has the same uniform bound as its L² action
* `translations_commute`: translations commute in the cylinder's additive group
* `sobolevTranslation_continuous`: the translation action is strongly continuous in the complete
  Sobolev topology

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSobolevSpace

open Euler.LiftedGradientSpace Euler.PressureSpatialRegularity Euler.SpatialSobolevInverse
  Euler.CylinderSobolev Euler.CylinderMollifier
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The continuous inclusion of the Sobolev space into its finite derivative array. -/
@[expose] def arrayOperator (q : ℕ) : SobolevSpace period q →L[ℝ] (SobolevWord q → LiftL2 period) :=
  (sobolevSubspace period q).toSubmodule.subtypeL

/-- Continuous evaluation of the underlying L² field. -/
@[expose] def valueOperator (q : ℕ) : SobolevSpace period q →L[ℝ] LiftL2 period :=
  (ContinuousLinearMap.proj (emptyWord q)).comp (arrayOperator period q)

/-- Continuous evaluation of one derivative coordinate. -/
@[expose]
def wordOperator {q : ℕ} (w : SobolevWord q) : SobolevSpace period q →L[ℝ] LiftL2 period :=
  (ContinuousLinearMap.proj w).comp (arrayOperator period q)

/-- The L² norm of each derivative coordinate is bounded by the Sobolev norm. -/
theorem word_norm_le {q : ℕ} (u : SobolevSpace period q) (w : SobolevWord q) : ‖u.val w‖ ≤ ‖u‖ :=
  norm_le_pi_norm u.val w

/-- The underlying L² evaluation is contractive. -/
theorem value_norm_le {q : ℕ} (u : SobolevSpace period q) : ‖value period u‖ ≤ ‖u‖ :=
  word_norm_le period u (emptyWord q)

/-- The ℓ¹ Sobolev norm `∑_w ‖u_w‖_{L²}`, the convention of the paper and of `liftSobolevNorm`. -/
@[expose] def sumNorm {q : ℕ} (u : SobolevSpace period q) : ℝ := ∑ w : SobolevWord q, ‖u.val w‖

/-- The sup norm of the array is bounded by the ℓ¹ norm. -/
theorem norm_le_sumNorm {q : ℕ} (u : SobolevSpace period q) : ‖u‖ ≤ sumNorm period u := by
  change ‖u.val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr
  intro w
  exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ w)

/-- The ℓ¹ norm is at most the number of words times the sup norm. -/
theorem sumNorm_le_card_norm {q : ℕ} (u : SobolevSpace period q) :
    sumNorm period u ≤ (Fintype.card (SobolevWord q) : ℝ) * ‖u‖ := by
  change (∑ w : SobolevWord q, ‖u.val w‖) ≤
    (Fintype.card (SobolevWord q) : ℝ) * ‖u.val‖
  simpa only [nsmul_eq_mul] using Pi.sum_norm_apply_le_norm u.val

/-- The finite array and its strong derivative jet have the same derivative-sum norm.
The array uses a sigma type of words; the jet groups the same terms by word length. -/
private theorem sumNorm_ofJet {q : ℕ} {f : LiftL2 period}
    (J : SpatialJet period standardDirection q f) :
    sumNorm period (ofJet period J) = J.sobolevNorm := by
  rw [SpatialJet.sobolevNorm_eq_sum_words]
  unfold sumNorm
  simp only [Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range
    (fun n ↦ ∑ w : Fin n → Fin 4, ‖J.word w‖) (q + 1)]
  rfl

/-- The ℓ¹ norm of an array equals the norm of its reconstructed strong jet. -/
theorem sumNorm_eq_jet {q : ℕ} (u : SobolevSpace period q) :
    sumNorm period u = (toJet period u).sobolevNorm := by
  simpa only [ofJet_toJet] using sumNorm_ofJet period (toJet period u)

/-- Lift an L² operator from order `p` to order `q` using a construction of strong
derivative jets. No linearity assumptions on the chosen jets are needed: uniqueness
of strong derivatives determines the entire output array from its L² value.

Allowing different orders covers both coefficient/pressure operators and smoothing.
Continuity is supplied separately by `LinearMap.mkContinuous`, so a sharper
coordinatewise estimate need not pass through the derivative-sum norm. -/
@[expose] def jetLift {p q : ℕ} (A : LiftL2 period →L[ℝ] LiftL2 period)
    (Jmap : ∀ {f : LiftL2 period}, SpatialJet period standardDirection p f →
      SpatialJet period standardDirection q (A f)) :
    SobolevSpace period p →ₗ[ℝ] SobolevSpace period q where
  toFun := fun u ↦ ofJet period (Jmap (toJet period u))
  map_add' := by
    intro u v
    apply value_injective period
    change value period (ofJet period (Jmap (toJet period (u + v)))) =
      value period (ofJet period (Jmap (toJet period u))) +
        value period (ofJet period (Jmap (toJet period v)))
    simp only [value_ofJet]
    exact map_add A _ _
  map_smul' := by
    intro r u
    apply value_injective period
    change value period (ofJet period (Jmap (toJet period (r • u)))) =
      r • value period (ofJet period (Jmap (toJet period u)))
    simp only [value_ofJet]
    exact map_smul A r _

/-- The lifted operator retains its prescribed L² action. -/
@[simp]
theorem jetLift_value {p q : ℕ} (A : LiftL2 period →L[ℝ] LiftL2 period)
    (Jmap : ∀ {f : LiftL2 period}, SpatialJet period standardDirection p f →
      SpatialJet period standardDirection q (A f)) (u : SobolevSpace period p) :
    value period (jetLift period A Jmap u) = A (value period u) := value_ofJet period _

/-- A derivative-sum estimate gives a bound in the complete Sobolev norm. The
finite-cardinality loss comes only from comparing the input array's sum and
maximum norms; it depends on `p`, even when the operator changes derivative order. -/
theorem jetLift_bound {p q : ℕ} (A : LiftL2 period →L[ℝ] LiftL2 period)
    (Jmap : ∀ {f : LiftL2 period}, SpatialJet period standardDirection p f →
      SpatialJet period standardDirection q (A f)) (C : ℝ) (hC : 0 ≤ C)
    (hJ : ∀ {f : LiftL2 period} (J : SpatialJet period standardDirection p f),
      (Jmap J).sobolevNorm ≤ C * J.sobolevNorm) (u : SobolevSpace period p) :
    ‖jetLift period A Jmap u‖ ≤ (C * (Fintype.card (SobolevWord p) : ℝ)) * ‖u‖ := by
  have h := norm_le_sumNorm period (ofJet period (Jmap (toJet period u)))
  rw [sumNorm_ofJet] at h
  have hj := hJ (toJet period u)
  rw [← sumNorm_eq_jet] at hj
  exact (h.trans hj).trans
    ((mul_le_mul_of_nonneg_left (sumNorm_le_card_norm period u) hC).trans_eq
      (mul_assoc _ _ _).symm)

/-- A translation-commuting L² operator acts on every derivative coordinate. -/
@[expose] def liftOperator (q : ℕ) (A : LiftL2 period →L[ℝ] LiftL2 period)
    (hA : ∀ a f, A (translation period a f) = translation period a (A f)) :
    SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  ((ContinuousLinearMap.pi (fun w : SobolevWord q ↦ A.comp (ContinuousLinearMap.proj w))).comp
    (arrayOperator period q)).codRestrict (sobolevSubspace period q).toSubmodule (by
      intro u
      apply ClosedSubmodule.mem_iInf.mpr
      intro e
      have hd := A.hasFDerivAt.comp_hasDerivAt 0
        (word_hasDerivAt period u e.1.isLt e.2.1 e.2.2)
      change HasDerivAt (fun t ↦ translation period
        (translationPath period (standardDirection e.2.2) t) (A (u.val (edgeParent e))))
        (A (u.val (edgeChild e))) 0
      simpa only [Function.comp_def, hA, word, edgeParent, edgeChild] using hd)

/-- A lifted operator applies the same L² operator to each derivative coordinate. -/
@[simp]
theorem liftOperator_apply {q : ℕ} (A : LiftL2 period →L[ℝ] LiftL2 period)
    (hA : ∀ a f, A (translation period a f) = translation period a (A f))
    (u : SobolevSpace period q) (w : SobolevWord q) :
    (liftOperator period q A hA u).val w = A (u.val w) := by rfl

/-- The lifted Sobolev operator has the same uniform bound as its L² action. -/
theorem liftOperator_bound {q : ℕ} (A : LiftL2 period →L[ℝ] LiftL2 period)
    (hA : ∀ a f, A (translation period a f) = translation period a (A f))
    (u : SobolevSpace period q) : ‖liftOperator period q A hA u‖ ≤ ‖A‖ * ‖u‖ := by
  change ‖(liftOperator period q A hA u).val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg u))).mpr
  intro w
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (word_norm_le period u w) (norm_nonneg A))

/-- The action on the underlying field is the original L² operator. -/
@[simp]
theorem value_liftOperator {q : ℕ} (A : LiftL2 period →L[ℝ] LiftL2 period)
    (hA : ∀ a f, A (translation period a f) = translation period a (A f))
    (u : SobolevSpace period q) :
    value period (liftOperator period q A hA u) = A (value period u) := by rfl

/-- Translations commute in the cylinder's additive group. -/
theorem translations_commute (a b : LiftDomain period) (f : LiftL2 period) :
    translation period a (translation period b f) =
      translation period b (translation period a f) := by
  rw [translation_add, translation_add, add_comm a b]

/-- Cylinder translation as a bounded operator on the Sobolev space. -/
@[expose] def sobolevTranslation (q : ℕ) (a : LiftDomain period) :
    SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  liftOperator period q (translation period a).toContinuousLinearMap (translations_commute period a)

/-- The translation action is strongly continuous in the complete Sobolev topology. -/
theorem sobolevTranslation_continuous {q : ℕ} (u : SobolevSpace period q) :
    Continuous (fun a ↦ sobolevTranslation period q a u) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro w
  exact translation_continuous period (u.val w)

end Euler.CylinderSobolevSpace
