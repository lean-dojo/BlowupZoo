/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Smooth.L2.Gevrey

/-!
# Word derivatives of smooth L² fields

A word `w : Fin n → Fin 3` names the coordinate derivative `∂_{w 0} ⋯ ∂_{w (n-1)}`. On a
smooth `L²` field with all derivatives in `L²`, every word derivative is again such a field,
so no Sobolev regularity or distributional derivative is postulated. The word energy
`wordEnergy s A` sums `‖∂_w A‖₂²` over all words of length at most `s`. `WordBound s M A`
says every such word derivative has `L²` norm at most `M`. These are the energies of (5.2)
in §5.1.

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

open MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field Euler.ParameterWordGevrey Finset
open scoped ContDiff ENNReal

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Smooth `L²` fields with the same pointwise field are equal. -/
theorem field_ext {A B : SmoothL2Field V} (h : A.field = B.field) : A = B := by
  cases A
  cases B
  cases h
  rfl

/-- The word derivative `∂_w A`, applying the first letter last. -/
@[expose] def wordField (A : SmoothL2Field V) : {n : ℕ} → (Fin n → Fin 3) → SmoothL2Field V
  | 0, _ => A
  | _ + 1, w => (wordField A (Fin.tail w)).directionalField (basisVector (w 0))

/-- The empty word is the identity. -/
@[simp] theorem wordField_zero (A : SmoothL2Field V) (w : Fin 0 → Fin 3) :
    wordField A w = A := by rfl

/-- Prepending a letter differentiates the word derivative once more. -/
@[simp] theorem wordField_cons (A : SmoothL2Field V) {n : ℕ}
    (w : Fin n → Fin 3) (i : Fin 3) :
    wordField A (Fin.cons i w) = (wordField A w).directionalField (basisVector i) := by rfl

/-- The pointwise field of `∂_w A` is the iterated directional derivative. -/
theorem wordField_field (A : SmoothL2Field V) {n : ℕ} (w : Fin n → Fin 3) :
    (wordField A w).field = wordDerivative basisVector A.field w := by
  induction n with
  | zero => exact (funext (wordDerivative_zero basisVector A.field w)).symm
  | succ n ih =>
    funext x
    change fderiv ℝ (wordField A (Fin.tail w)).field x (basisVector (w 0)) = _
    rw [ih]
    have h := (A.smooth.differentiable_iteratedFDeriv
      (show (n : ℕ∞ω) < (∞ : ℕ∞ω) by exact_mod_cast ENat.natCast_lt_top n)
          x).iteratedFDeriv_succ_apply_left' (m := basisVector ∘ w)
    change fderiv ℝ (fun y ↦ iteratedFDeriv ℝ n A.field y
      (fun j ↦ basisVector (w j.succ))) x (basisVector (w 0)) =
        iteratedFDeriv ℝ (n + 1) A.field x (fun j ↦ basisVector (w j))
    exact h.symm

/-- Appending a letter differentiates `A` first. -/
theorem wordField_snoc (A : SmoothL2Field V) {n : ℕ}
    (w : Fin n → Fin 3) (i : Fin 3) :
    wordField A (Fin.snoc w i) = wordField (A.directionalField (basisVector i)) w := by
  apply field_ext
  rw [wordField_field, wordField_field]
  exact funext (wordDerivative_snoc basisVector A.field A.smooth w i)

/-- Word derivatives commute with a continuous linear map on values. -/
theorem wordField_map (L : V →L[ℝ] W) (A : SmoothL2Field V)
    {n : ℕ} (w : Fin n → Fin 3) :
    wordField (mapField L A) w = mapField L (wordField A w) := by
  apply field_ext
  funext x
  rw [wordField_field, mapField_field, wordField_field]
  exact wordDerivative_comp_clm basisVector L A.field A.smooth w x

/-- Word derivatives are additive. -/
theorem wordField_add (A B : SmoothL2Field V) {n : ℕ} (w : Fin n → Fin 3) :
    wordField (addField A B) w = addField (wordField A w) (wordField B w) := by
  apply field_ext
  funext x
  rw [wordField_field, addField_field, wordField_field, wordField_field]
  exact wordDerivative_add basisVector A.field B.field A.smooth B.smooth w x

/-- `‖∂_w A‖₂ ≤ ‖∇ⁿA‖₂` for a word of length `n`. -/
theorem wordField_toLp_norm_le (A : SmoothL2Field V) {n : ℕ} (w : Fin n → Fin 3) :
    ‖(wordField A w).toLp‖ ≤ ‖A.jetLp n‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (wordField A w).toLp_ae,
    norm_jetLp]
  apply ENNReal.toReal_mono (A.integrable n).eLpNorm_ne_top
  apply eLpNorm_mono (wordField A w).memLp.aestronglyMeasurable
  intro x
  rw [wordField_field]
  have h := (iteratedFDeriv ℝ n A.field x).le_opNorm (fun i ↦ basisVector (w i))
  simpa only [wordDerivative, norm_basisVector, prod_const_one, mul_one] using h

/-- The word energy `∑_{n ≤ s} ∑_{|w| = n} ‖∂_w A‖₂²`. -/
@[expose] def wordEnergy (s : ℕ) (A : SmoothL2Field V) : ℝ :=
  ∑ n ∈ range (s + 1), ∑ w : Fin n → Fin 3, ‖(wordField A w).toLp‖ ^ 2

/-- Every word derivative of length at most `s` has `L²` norm at most `M`. -/
@[expose] def WordBound (s : ℕ) (M : ℝ) (A : SmoothL2Field V) : Prop :=
  ∀ n ≤ s, ∀ w : Fin n → Fin 3, ‖(wordField A w).toLp‖ ≤ M

/-- The word energy is nonnegative. -/
theorem wordEnergy_nonneg (s : ℕ) (A : SmoothL2Field V) : 0 ≤ wordEnergy s A :=
  sum_nonneg (fun _ _ ↦ sum_nonneg (fun _ _ ↦ sq_nonneg _))

/-- Each squared word norm is at most the word energy. -/
private theorem word_norm_sq_le_energy (A : SmoothL2Field V) {n s : ℕ} (hn : n ≤ s)
    (w : Fin n → Fin 3) : ‖(wordField A w).toLp‖ ^ 2 ≤ wordEnergy s A := by
  apply (single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_univ w)).trans
  exact single_le_sum (f := fun n ↦ ∑ w : Fin n → Fin 3, ‖(wordField A w).toLp‖ ^ 2)
    (fun _ _ ↦ sum_nonneg (fun _ _ ↦ sq_nonneg _)) (mem_range.mpr (by omega))

/-- `√(wordEnergy s A)` is an `s`-word bound. -/
theorem wordBound_sqrt_energy (s : ℕ) (A : SmoothL2Field V) :
    WordBound s (Real.sqrt (wordEnergy s A)) A := by
  intro n hn w
  exact (Real.le_sqrt (norm_nonneg _) (wordEnergy_nonneg s A)).mpr
    (word_norm_sq_le_energy A hn w)

/-- A `(k+s)`-word bound on `A` is an `s`-word bound on each `∂_w A` with `|w| = k`. -/
theorem wordBound_wordField {s k : ℕ} {M : ℝ} {A : SmoothL2Field V}
    (h : WordBound (k + s) M A) (w : Fin k → Fin 3) : WordBound s M (wordField A w) := by
  induction k generalizing A with
  | zero => simpa only [wordField_zero, Nat.zero_add] using h
  | succ k ih =>
    have hd : WordBound (k + s) M (A.directionalField (basisVector (w (Fin.last k)))) := by
      intro n hn v
      rw [← wordField_snoc]
      exact h (n + 1) (by omega) (Fin.snoc v (w (Fin.last k)))
    have he : wordField A w =
        wordField (A.directionalField (basisVector (w (Fin.last k)))) (Fin.init w) := by
      simpa only [Fin.snoc_init_self] using wordField_snoc A (Fin.init w) (w (Fin.last k))
    rw [he]
    exact ih hd (Fin.init w)

/-- The `L²` norm of a smooth field as an `eLpNorm`. -/
theorem field_norm (A : SmoothL2Field V) :
    ‖A.toLp‖ = (eLpNorm A.field 2 (volume : Measure ℝ^3)).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae A.toLp_ae]

/-- `‖L ∘ A‖₂ ≤ ‖L‖·‖A‖₂`. -/
theorem mapField_norm_le (L : V →L[ℝ] W) (A : SmoothL2Field V) :
    ‖(mapField L A).toLp‖ ≤ ‖L‖ * ‖A.toLp‖ := by
  rw [toLp_mapField]
  exact ((L.compLpL 2 volume).le_opNorm A.toLp).trans
    (mul_le_mul_of_nonneg_right (L.norm_compLpL_le (p := 2) (μ := volume)) (norm_nonneg _))

end EulerOrdinarySobolev
