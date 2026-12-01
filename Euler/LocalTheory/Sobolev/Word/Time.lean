/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Sobolev.Word.Constraints
public import Euler.Analysis.Smooth.Paths.FieldSobolevTime

/-!
# Time derivatives of word derivatives

Along a smooth field path with continuous jets, each word derivative is a continuous `L²`
path, and so is each word energy. If `B` is the pointwise time derivative of `A`, the word
derivative `∂_w B` is the strong `L²` time derivative of `∂_w A`. This uses the bounded word
operator on `SobolevSpace 1 n`. The word energy then has derivative
`2∑ ⟪∂_w A, ∂_w B⟫`. This is the differentiation step of the energy identity (5.2) in §5.1.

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

open Set MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field Euler.MeanOrdinaryLift Euler.MeanSmoothRepresentative
  Euler.CylinderSobolevSpace Euler.SmoothFieldSobolevTime Euler.VolterraConvolution Finset
open scoped ContDiff

/-- The word derivative as a continuous linear map from `SobolevSpace 1 n` to `L²`. -/
@[expose] def ordinaryWordOperator {n : ℕ} (w : Fin n → Fin 3) :
    SobolevSpace 1 n →L[ℝ] EulerMeanSolenoidal.L2 :=
  ordinaryLift.toContinuousLinearMap.adjoint.comp
    (wordOperator 1 ⟨⟨n, Nat.lt_succ_self n⟩, fun i ↦ (w i).succ⟩)

/-- On an ordinary Sobolev lift the word operator returns `∂_w A`. -/
theorem ordinaryWordOperator_apply (A : SmoothL2Field ℝ^3) {n : ℕ} (w : Fin n → Fin 3) :
    ordinaryWordOperator w (ordinarySobolev n A.toLp A.translation_contDiff) =
      (wordField A w).toLp := by
  change ordinaryLift.toContinuousLinearMap.adjoint
    ((ordinarySobolev n A.toLp A.translation_contDiff).val
      ⟨⟨n, Nat.lt_succ_self n⟩, fun i ↦ (w i).succ⟩) = _
  erw [ordinarySobolev_coordinate]
  have he (u : EulerMeanSolenoidal.L2) : ordinaryLift.toContinuousLinearMap.adjoint
      (ordinaryLift u) = u :=
    congrArg (fun L : EulerMeanSolenoidal.L2 →L[ℝ] EulerMeanSolenoidal.L2 ↦ L u)
      ordinaryLift.adjoint_comp_self
  rw [he, word_toLp_eq_orbit]
  have hc : coordinateTuple (fun i ↦ (w i).succ) = (fun i ↦ basisVector (w i)) := by
    funext i
    simp only [coordinateTuple, Euler.CylinderSobolev.standardDirection_succ, basisVector]
  change iteratedFDeriv ℝ n (fun a ↦ EulerMeanSolenoidal.translation a A.toLp) 0
    (coordinateTuple (fun i ↦ (w i).succ)) = _
  rw [hc]
  rfl

variable {K : Type*} [TopologicalSpace K]

/-- The word derivative of a jet-continuous field path, as a continuous `L²` path. -/
@[expose] def ordinaryWordPath (A : K → SmoothL2Field ℝ^3)
    (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n)) {n : ℕ} (w : Fin n → Fin 3) :
    C(K, EulerMeanSolenoidal.L2) :=
  ⟨fun t ↦ ordinaryWordOperator w (sobolevPath A hA n t),
    (ordinaryWordOperator w).continuous.comp (sobolevPath A hA n).continuous⟩

/-- Evaluation of `ordinaryWordPath`. -/
@[simp] theorem ordinaryWordPath_apply (A : K → SmoothL2Field ℝ^3)
    (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n)) {n : ℕ} (w : Fin n → Fin 3) (t : K) :
    ordinaryWordPath A hA w t = (wordField (A t) w).toLp :=
  ordinaryWordOperator_apply (A t) w

/-- Word energies are continuous along jet-continuous field paths. -/
theorem wordEnergy_continuous (A : K → SmoothL2Field ℝ^3)
    (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n)) (s : ℕ) :
    Continuous (fun t ↦ wordEnergy s (A t)) := by
  apply continuous_finsetSum
  intro n _
  apply continuous_finsetSum
  intro w _
  have hc : Continuous (fun t ↦ (wordField (A t) w).toLp) := by
    exact (ordinaryWordPath A hA w).continuous.congr (ordinaryWordPath_apply A hA w)
  exact hc.norm.pow 2

variable (T : ℝ) (hT : 0 ≤ T)
  (A B : Icc (0 : ℝ) T → SmoothL2Field ℝ^3)
  (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n))
  (hB : ∀ n, Continuous (fun t ↦ (B t).jetLp n))
  (hd : ∀ t (ht : t ∈ Ioo 0 T) x,
    HasDerivAt (fun r ↦ (A (projIcc 0 T hT r)).field x)
      ((B ⟨t, ht.1.le, ht.2.le⟩).field x) t)

include hA hB hd in
/-- `∂_w B` is the `L²` time derivative of `∂_w A` within `[0,T]`. -/
theorem ordinaryWord_hasDerivWithinAt {n : ℕ} (w : Fin n → Fin 3) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun r ↦ (wordField (A (projIcc 0 T hT r)) w).toLp)
      (wordField (B t) w).toLp (Icc (0 : ℝ) T) t := by
  have h := (ordinaryWordOperator w).hasFDerivAt.comp_hasDerivWithinAt (t : ℝ)
    (sobolevPath_hasDerivWithinAt T hT A B hA hB hd n t)
  simpa only [Function.comp_def, extendPath, sobolevPath, ContinuousMap.coe_mk,
    ordinaryWordOperator_apply] using h

include hA hB hd in
/-- The word energy has derivative `2∑ ⟪∂_w A, ∂_w B⟫` within `[0,T]`. -/
theorem wordEnergy_hasDerivWithinAt (s : ℕ) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun r ↦ wordEnergy s (A (projIcc 0 T hT r)))
      (2 * (∑ n ∈ range (s + 1), ∑ w : Fin n → Fin 3,
        ⟪(wordField (A t) w).toLp, (wordField (B t) w).toLp⟫_ℝ)) (Icc (0 : ℝ) T) t := by
  have hw (n : ℕ) (w : Fin n → Fin 3) :=
    (ordinaryWord_hasDerivWithinAt T hT A B hA hB hd w t).norm_sq
  have hp : projIcc 0 T hT (t : ℝ) = t := projIcc_of_mem hT t.property
  simp only [hp] at hw
  have hs := HasDerivWithinAt.fun_sum (u := range (s + 1))
    (fun n _ ↦ HasDerivWithinAt.fun_sum (u := univ) (fun w _ ↦ hw n w))
  simpa only [wordEnergy, ← Finset.mul_sum] using hs

end EulerOrdinarySobolev
