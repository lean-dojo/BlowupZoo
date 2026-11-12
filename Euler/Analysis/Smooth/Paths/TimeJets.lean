/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Finite.Path.TensorIntegral

/-!
# Time jets of smooth path families

A smooth family of time paths carries the differentiated time equation at every spatial order. The
proof goes through the bounded Bochner integral identity.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

open scoped ContDiff

namespace Euler.SmoothPathTimeJets

open Set Euler.ContinuousTimeIntegral Euler.VolterraConvolution Euler.FinitePathTensor

variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (T : ℝ) (hT : 0 ≤ T) (f q : E → C(Icc (0 : ℝ) T, V))
  (hf : ContDiff ℝ ∞ f) (hq : ContDiff ℝ ∞ q)

/-- The path of `n`-th spatial derivatives of a smooth family of paths. -/
@[expose] def jetFamily (n : ℕ) (x : E) : C(Icc (0 : ℝ) T, E [×n]→L[ℝ] V) :=
  tensorPathMap n (iteratedFDeriv ℝ n f x)

include hf in
/-- The jet family is smooth. -/
theorem jetFamily_contDiff (n : ℕ) : ContDiff ℝ ∞ (jetFamily T f n) := by
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := E [×n]→L[ℝ] C(Icc (0 : ℝ) T, V))
    (F := C(Icc (0 : ℝ) T, E [×n]→L[ℝ] V)) (tensorPathMap n)).comp
    (hf.iteratedFDeriv_right (by simp))

include hf in
/-- The jet family evaluates to the `n`-th derivative at a fixed time. -/
theorem jetFamily_apply (n : ℕ) (x : E) (t : Icc (0 : ℝ) T) :
    jetFamily T f n x t = iteratedFDeriv ℝ n (fun y ↦ f y t) x :=
  tensorPathMap_iteratedFDeriv f hf n x t

variable (hd : ∀ x (t : Icc (0 : ℝ) T),
  HasDerivWithinAt (extendPath T hT (f x)) (q x t) (Icc (0 : ℝ) T) t)

include hf hq hd in
/-- Each jet is its initial value plus the integral of the jet of the time derivative. -/
private theorem jetFamily_integral (n : ℕ) (x : E) :
    jetFamily T f n x =
      (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T))
        ((ContinuousMap.evalCLM ℝ (⟨0, le_rfl, hT⟩ : Icc (0 : ℝ) T)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ n f x)) + integral T hT (jetFamily T q n x) := by
  let K : C(Icc (0 : ℝ) T, V) →L[ℝ] C(Icc (0 : ℝ) T, V) :=
    (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)).comp
      (ContinuousMap.evalCLM ℝ ⟨0, le_rfl, hT⟩)
  let J : C(Icc (0 : ℝ) T, V) →L[ℝ] C(Icc (0 : ℝ) T, V) := integral T hT
  have hfun : f = (K ∘ f) + (J ∘ q) := by
    funext y
    apply ContinuousMap.ext
    intro t
    have h := eq_initial_add_integral T hT (q y) (extendPath T hT (f y)) (hd y) t
    change f y t = f y ⟨0, le_rfl, hT⟩ + integral T hT (q y) t
    simpa only [extendPath, projIcc_of_mem hT t.property,
      projIcc_of_mem hT ⟨le_rfl, hT⟩] using h
  have hKf : ContDiff ℝ ∞ (K ∘ f) := K.contDiff.comp hf
  have hJq : ContDiff ℝ ∞ (J ∘ q) := J.contDiff.comp hq
  have hD := congrArg (fun g : E → C(Icc (0 : ℝ) T, V) ↦ iteratedFDeriv ℝ n g x) hfun
  have hs := iteratedFDeriv_add_apply (i := n) (x := x)
    (hKf.contDiffAt.of_le (by simp)) (hJq.contDiffAt.of_le (by simp))
  have hK := K.iteratedFDeriv_comp_left (x := x) hf.contDiffAt (by simp : (n : ℕ∞) ≤ ∞)
  have hJ := J.iteratedFDeriv_comp_left (x := x) hq.contDiffAt (by simp : (n : ℕ∞) ≤ ∞)
  have hjets :=
      hD.trans (hs.trans (congrArg₂ (fun A B : E [×n]→L[ℝ] C(Icc (0 : ℝ) T, V) ↦ A + B) hK hJ))
  have hp := congrArg (tensorPathMap n) hjets
  rw [map_add] at hp
  have hKi : tensorPathMap n (K.compContinuousMultilinearMap (iteratedFDeriv ℝ n f x)) =
      (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T))
        ((ContinuousMap.evalCLM ℝ (⟨0, le_rfl, hT⟩ : Icc (0 : ℝ) T)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ n f x)) :=
    tensorPath_const (E := E) (V := V) (K := Icc (0 : ℝ) T) n
      ((ContinuousMap.evalCLM ℝ (⟨0, le_rfl, hT⟩ : Icc (0 : ℝ) T)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ n f x))
  exact hp.trans (congrArg₂ (fun a b : C(Icc (0 : ℝ) T, E [×n]→L[ℝ] V) ↦ a + b)
    hKi (tensorPath_integral T hT n _))

include hf hq hd in
/-- The jets have time derivative the jets of the time derivative. -/
theorem jetFamily_hasDerivWithinAt (n : ℕ) (x : E) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (jetFamily T f n x))
      (jetFamily T q n x t) (Icc (0 : ℝ) T) t := by
  have he := jetFamily_integral T hT f q hf hq hd n x
  have hfun := congrArg (fun p : C(Icc (0 : ℝ) T, E [×n]→L[ℝ] V) ↦ extendPath T hT p) he
  rw [hfun]
  exact (integral_hasDerivWithinAt T hT (jetFamily T q n x) t).const_add _

end Euler.SmoothPathTimeJets
