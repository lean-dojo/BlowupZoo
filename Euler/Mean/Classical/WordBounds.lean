/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Parameters.Word.Higher

import Euler.Analysis.Sobolev.Embedding.StrongSmoothJet
public import Euler.Mean.Reconstruction.Spatial.Evaluation
import Euler.Analysis.Gevrey.Basic
public import Euler.Analysis.Parameters.Sobolev.Algebra.Linear

/-!
# Classical derivatives of the reconstructed mean field

The mean estimates of Lemma 3.2 are proved for strong L² derivatives, defined through the
translation orbit. They agree with the classical derivatives of the canonical smooth representative.
In first order, the Fréchet derivative of the representative is, almost everywhere, the strong
directional derivative, and it is square integrable.

The same holds for ordered words of derivatives. Consequently the finite `H^q` sums and the external
word sums used in §3.3 transfer to the classical representative with constant one, uniformly in
time, with no change of radius.

## Main definitions

* `ordinaryWord`: strong word derivatives in L².
* `classicalWordLp`: the L² class of a classical word derivative.
* `classicalBaseSize`: the classical `H^q` size.
* `classicalBlockSize`: the classical block of external derivatives.

## Main results

* `orbitDerivative_ae_fderiv`: strong directional derivatives are classical derivatives almost
  everywhere.
* `classicalWordLp_eq`: classical word derivatives agree with strong ones in L².
* `classicalBaseSize_eq`: the classical and strong `H^q` sizes agree.
* `classicalBlockSize_eq`: the classical and strong blocks agree.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3 and Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 7.4 and 8.
-/

public section

section

noncomputable section


namespace Euler.MeanSmoothRepresentative

open MeasureTheory InnerProductSpace EulerMeanSolenoidal
open scoped ContDiff

/-- Along a line `s ↦ x + s v`, the smooth representative has derivative equal to the
representative of the strong directional derivative. -/
private theorem representative_pointwise_translation_hasDerivAt (u : EulerMeanSolenoidal.L2)
    (hu : SmoothOrbit u) (v x : ℝ^3) :
    HasDerivAt (fun t : ℝ ↦ representative u hu (x+t•v))
      (fderiv ℝ (representative u hu) x v) 0 := by
  have H := ((representative_smooth u hu).differentiable (by simp) x).hasFDerivAt
  have ht : HasDerivAt (fun t : ℝ ↦ x+t•v) v 0 := by
    simpa only [id_eq, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  simpa only [Function.comp_def] using H.comp_hasDerivAt_of_eq (0 : ℝ) ht (by simp)

/-- The strong directional derivative `orbitDerivative u v` is almost everywhere the classical
derivative `x ↦ D(representative u) x v`. -/
private theorem orbitDerivative_ae_fderiv (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u)
    (v : ℝ^3) :
    (orbitDerivative u v : ℝ^3 → ℝ^3) =ᵐ[volume]
      fun x ↦ fderiv ℝ (representative u hu) x v := by
  apply Euler.StrongSmoothJet.lp_derivative_ae volume
    (fun t ↦ EulerMeanSolenoidal.translation (t•v) u) (orbitDerivative u v)
    (fun t x ↦ representative u hu (x+t•v))
    (fun x ↦ fderiv ℝ (representative u hu) x v)
    _ (orbitDerivative_hasDerivAt u hu v) (representative_pointwise_translation_hasDerivAt u hu v)
  intro t
  filter_upwards [EulerMeanSolenoidal.translation_ae (t•v) u,
    (measurePreserving_add_right (volume : Measure ℝ^3) (t•v)).quasiMeasurePreserving.ae
      (representative_ae u hu)] with x h₁ h₂
  exact h₁.trans h₂

/-- The classical directional derivative of the smooth representative is the smooth representative
of the strong directional derivative. -/
private theorem fderiv_representative_apply (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u)
    (v x : ℝ^3) :
    fderiv ℝ (representative u hu) x v =
      representative (orbitDerivative u v) (orbitDerivative_smooth u hu v) x := by
  have H := representative_unique (orbitDerivative u v) (orbitDerivative_smooth u hu v)
    (fun y ↦ fderiv ℝ (representative u hu) y v)
    (((representative_smooth u hu).fderiv_right (m := ∞) (by simp)).continuous.clm_apply
        continuous_const)
    (orbitDerivative_ae_fderiv u hu v)
  exact (congrFun H x).symm

end Euler.MeanSmoothRepresentative

end

end

section

/-!
## Classical spatial words and strong word norms

Each derivative of the smooth representative is the corresponding `L²` translation
derivative. Finite `Hq` sums and ordered-word sums therefore transfer with constant one,
including under uniform time evaluation.
-/

noncomputable section

namespace Euler.MeanClassicalWordBounds

open MeasureTheory Set ContinuousLinearMap Finset EulerMeanSolenoidal Euler.MeanSmoothRepresentative
  Euler.ParameterWordGevrey
open scoped ContDiff

variable {ι : Type*}

/-- The strong L² derivative of `u` along the ordered word `w` of directions. -/
@[expose] def ordinaryWord (directions : ι → ℝ^3) (u : L2) {n : ℕ} (w : Fin n → ι) : L2 :=
  wordDerivative directions (fun a : ℝ^3 ↦ translation a u) w 0

/-- The empty derivative word is the field itself. -/
@[simp] private theorem ordinaryWord_zero (directions : ι → ℝ^3) (u : L2) (w : Fin 0 → ι) :
    ordinaryWord directions u w = u := by
  simp only [ordinaryWord, wordDerivative_zero, translation_zero]

/-- Adding a last direction is the strong directional derivative. -/
private theorem ordinaryWord_snoc (directions : ι → ℝ^3) (u : L2) (hu : SmoothOrbit u)
    {n : ℕ} (w : Fin n → ι) (i : ι) :
    ordinaryWord directions u (Fin.snoc w i) =
      ordinaryWord directions (orbitDerivative u (directions i)) w := by
  have he : directional directions (fun a : ℝ^3 ↦ translation a u) i =
      fun a : ℝ^3 ↦ translation a (orbitDerivative u (directions i)) :=
    funext (fun a ↦ (orbitDerivative_translation u hu (directions i) a).symm)
  unfold ordinaryWord
  rw [wordDerivative_snoc directions _ hu w i 0, he]

/-- Translating the strong word derivative by `a` gives the word derivative of the translation orbit
of `u` at `a`. -/
theorem ordinaryWord_translation (directions : ι → ℝ^3) (u : L2) (hu : SmoothOrbit u)
    {n : ℕ} (w : Fin n → ι) (a : ℝ^3) :
    translation a (ordinaryWord directions u w) =
      wordDerivative directions (fun b : ℝ^3 ↦ translation b u) w a := by
  induction n generalizing u with
  | zero => simp only [ordinaryWord_zero, wordDerivative_zero]
  | succ n ih =>
    have ho : ordinaryWord directions u w =
        ordinaryWord directions (orbitDerivative u (directions (w (Fin.last n)))) (Fin.init w) := by
      simpa only [Fin.snoc_init_self] using ordinaryWord_snoc directions u hu (Fin.init w)
          (w (Fin.last n))
    rw [ho, ih _ (orbitDerivative_smooth u hu _) (Fin.init w)]
    have he : directional directions (fun b : ℝ^3 ↦ translation b u) (w (Fin.last n)) =
        fun b : ℝ^3 ↦ translation b (orbitDerivative u (directions (w (Fin.last n)))) :=
      funext (fun b ↦ (orbitDerivative_translation u hu _ b).symm)
    simpa only [Fin.snoc_init_self, he] using
      (wordDerivative_snoc directions (fun b : ℝ^3 ↦ translation b u) hu
        (Fin.init w) (w (Fin.last n)) a).symm

/-- Every strong word derivative of a field with smooth translation orbit again has a smooth
translation orbit. -/
theorem ordinaryWord_smooth (directions : ι → ℝ^3) (u : L2) (hu : SmoothOrbit u)
    {n : ℕ} (w : Fin n → ι) : SmoothOrbit (ordinaryWord directions u w) := by
  have he : (fun a : ℝ^3 ↦ translation a (ordinaryWord directions u w)) =
      wordDerivative directions (fun a : ℝ^3 ↦ translation a u) w :=
    funext (ordinaryWord_translation directions u hu w)
  change ContDiff ℝ ∞ _
  rw [he]
  exact wordDerivative_contDiff directions _ hu w

/-- Equal L² fields have the same smooth representative. -/
private theorem representative_congr {u v : L2} (h : u = v) (hu : SmoothOrbit u)
    (hv : SmoothOrbit v) :
    representative u hu = representative v hv := by
  subst v
  rfl

/-- The classical word derivative of the smooth representative is, pointwise, the smooth
representative of the strong word derivative. -/
theorem representative_word (directions : ι → ℝ^3) (u : L2) (hu : SmoothOrbit u)
    {n : ℕ} (w : Fin n → ι) (x : ℝ^3) :
    wordDerivative directions (representative u hu) w x =
      representative (ordinaryWord directions u w) (ordinaryWord_smooth directions u hu w) x := by
  induction n generalizing u with
  | zero => simp only [wordDerivative_zero, ordinaryWord_zero]
  | succ n ih =>
    have ho : ordinaryWord directions u w =
        ordinaryWord directions (orbitDerivative u (directions (w (Fin.last n)))) (Fin.init w) := by
      simpa only [Fin.snoc_init_self] using ordinaryWord_snoc directions u hu (Fin.init w)
          (w (Fin.last n))
    have he : directional directions (representative u hu) (w (Fin.last n)) =
        representative (orbitDerivative u (directions (w (Fin.last n))))
            (orbitDerivative_smooth u hu _) :=
      funext (fun y ↦ fderiv_representative_apply u hu _ y)
    have hw : wordDerivative directions (representative u hu) w x =
        wordDerivative directions (directional directions (representative u hu) (w (Fin.last n)))
            (Fin.init w) x := by
      simpa only [Fin.snoc_init_self] using wordDerivative_snoc directions (representative u hu)
        (representative_smooth u hu) (Fin.init w) (w (Fin.last n)) x
    rw [hw, he, ih _ (orbitDerivative_smooth u hu _) (Fin.init w)]
    exact congrFun (representative_congr ho _ _).symm x

/-- The strong word derivative is almost everywhere the classical word derivative of the smooth
representative. -/
theorem ordinaryWord_ae (directions : ι → ℝ^3) (u : L2) (hu : SmoothOrbit u)
    {n : ℕ} (w : Fin n → ι) :
    (ordinaryWord directions u w : ℝ^3 → ℝ^3) =ᵐ[volume]
      wordDerivative directions (representative u hu) w :=
  (representative_ae _ (ordinaryWord_smooth directions u hu w)).trans
    (Filter.Eventually.of_forall (fun x ↦ (representative_word directions u hu w x).symm))

/-- The classical derivative word of the smooth representative is square integrable. -/
theorem classicalWord_memLp (directions : ι → ℝ^3) (u : L2) (hu : SmoothOrbit u)
    {n : ℕ} (w : Fin n → ι) :
    MemLp (wordDerivative directions (representative u hu) w) 2 (volume : Measure ℝ^3) :=
  (Lp.memLp (ordinaryWord directions u w)).ae_eq (ordinaryWord_ae directions u hu w)

/-- The L² class of the classical derivative of the smooth representative. -/
def classicalWordLp (directions : ι → ℝ^3) (u : L2) (hu : SmoothOrbit u)
    {n : ℕ} (w : Fin n → ι) : L2 :=
  (classicalWord_memLp directions u hu w).toLp (wordDerivative directions (representative u hu) w)

/-- The L² class of the classical derivative word is the strong derivative word. -/
@[simp] private theorem classicalWordLp_eq (directions : ι → ℝ^3) (u : L2) (hu : SmoothOrbit u)
    {n : ℕ} (w : Fin n → ι) :
    classicalWordLp directions u hu w = ordinaryWord directions u w := by
  apply Lp.ext
  exact (classicalWord_memLp directions u hu w).coeFn_toLp.trans
    (ordinaryWord_ae directions u hu w).symm

variable [Fintype ι]

/-- The `H^q` size `∑_{k ≤ q} ∑_{|w| = k} ‖∂_w u‖₂` computed with classical derivatives of the
smooth representative. -/
@[expose] def classicalBaseSize (directions : ι → ℝ^3) (q : ℕ) (u : L2) (hu : SmoothOrbit u) : ℝ :=
  ∑ k ∈ range (q+1), ∑ w : Fin k → ι, ‖classicalWordLp directions u hu w‖

/-- The classical `H^q` size equals the strong `H^q` size. -/
private theorem classicalBaseSize_eq (directions : ι → ℝ^3) (q : ℕ) (u : L2) (hu : SmoothOrbit u) :
    classicalBaseSize directions q u hu =
      baseSize directions q (fun a : ℝ^3 ↦ translation a u) 0 := by
  simp only [classicalBaseSize, classicalWordLp_eq, ordinaryWord, baseSize, wordSum]

/-- The sum over words `w` of length `n` of the classical `H^q` sizes of `∂_w u`. -/
@[expose]
def classicalBlockSize (directions : ι → ℝ^3) (q : ℕ) (u : L2) (hu : SmoothOrbit u) (n : ℕ) : ℝ :=
  ∑ w : Fin n → ι, classicalBaseSize directions q (ordinaryWord directions u w)
    (ordinaryWord_smooth directions u hu w)

/-- The classical block size equals the strong block `block` of the translation orbit at `0`. -/
theorem classicalBlockSize_eq (directions : ι → ℝ^3) (q : ℕ) (u : L2) (hu : SmoothOrbit u)
    (n : ℕ) :
    classicalBlockSize directions q u hu n =
      block directions q (fun a : ℝ^3 ↦ translation a u) n 0 := by
  unfold classicalBlockSize block
  apply sum_congr rfl
  intro w _
  rw [classicalBaseSize_eq]
  exact congrArg (fun g : ℝ^3 → L2 ↦ baseSize directions q g 0)
    (funext (ordinaryWord_translation directions u hu w))

end Euler.MeanClassicalWordBounds

end

end
