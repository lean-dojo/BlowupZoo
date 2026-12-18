/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.Notation

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Directional derivatives and pointwise norms of Schwartz functions

Basic calculus for Schwartz functions on `ℝ^d` shared by the Fourier Sobolev estimates:
the iterated directional derivative `∂ᵥⁿ f` (`directional`), its Fourier multiplier
`|𝓕(∂ᵥⁿ f)(ξ)| = (2π)ⁿ |⟨ξ, v⟩|ⁿ |𝓕f(ξ)|` (`fourier_directional_norm`), the pointwise norm
`x ↦ ‖f(x)‖` as an element of real `L²` (`normLp`), and the `L²` triangle inequality for a
pointwise bound `|f| ≤ C ∑ᵢ |gᵢ|` (`normLp_le_sum`). The last one is how the Fourier-side
weight estimates become bounds on `L²` norms of derivatives.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

section

namespace Euler.SobolevProducts

open MeasureTheory FourierTransform
open scoped SchwartzMap ENNReal ContDiff LineDeriv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `n`-th derivative `∂ᵥⁿ f` of a Schwartz function in one fixed direction `v`. -/
@[expose] noncomputable def directional (d n : ℕ) (v : ℝ^d) (f : 𝓢(ℝ^d, F)) :
    𝓢(ℝ^d, F) := ∂^{fun _ : Fin n ↦ v} f

/-- On the Fourier side a directional derivative is multiplication by `2πi⟨ξ, v⟩`, so
`|𝓕(∂ᵥⁿ f)(ξ)| = (2π)ⁿ |⟨ξ, v⟩|ⁿ |𝓕 f(ξ)|`. -/
theorem fourier_directional_norm {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (d n : ℕ) (v : ℝ^d) (f : 𝓢(ℝ^d, G)) (ξ : ℝ^d) :
    ‖𝓕 (directional d n v f) ξ‖ =
      (2 * Real.pi) ^ n * ‖inner ℝ ξ v‖ ^ n * ‖𝓕 f ξ‖ := by
  induction n with
  | zero => simp [directional]
  | succ n ih =>
    have ht : (fun ξ : ℝ^d ↦ inner ℝ ξ v).HasTemperateGrowth :=
      ((innerSL ℝ).flip v).hasTemperateGrowth
    have hd : directional d (n+1) v f = ∂_{v} (directional d n v f) := rfl
    rw [hd, SchwartzMap.fourier_lineDerivOp_eq]
    simp only [smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply ht, norm_smul]
    have hc : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by norm_num
    rw [hc, ih, pow_succ, pow_succ]
    ring

/-- The pointwise norm `x ↦ ‖f(x)‖` of a Schwartz function as an element of real `L²`. -/
noncomputable def normLp (d : ℕ) (f : 𝓢(ℝ^d, F)) :
    Lp ℝ 2 (volume : Measure (ℝ^d)) :=
  (f.memLp 2 two_ne_zero volume).norm.toLp (fun x ↦ ‖f x‖)

/-- The pointwise norm has the same `L²` norm as the function. -/
private theorem norm_normLp (d : ℕ) (f : 𝓢(ℝ^d, F)) :
    ‖normLp d f‖ = ‖f.toLp 2‖ := by
  simp only [normLp, Lp.norm_toLp,
    eLpNorm_norm _ f.continuous.aestronglyMeasurable, SchwartzMap.norm_toLp]

/-- The `L²` class of the pointwise norm is a.e. equal to `x ↦ ‖f(x)‖`. -/
private theorem coe_normLp (d : ℕ) (f : 𝓢(ℝ^d, F)) :
    (normLp d f : ℝ^d → ℝ) =ᵐ[volume] (fun x ↦ ‖f x‖) :=
  (f.memLp 2 two_ne_zero volume).norm.coeFn_toLp

/-- If `‖f(x)‖ ≤ C ∑ᵢ ‖gᵢ(x)‖` for every `x`, then `‖f‖_{L²} ≤ C ∑ᵢ ‖gᵢ‖_{L²}`. -/
theorem normLp_le_sum {ι : Type*} [Fintype ι] (d : ℕ) (f : 𝓢(ℝ^d, F))
    (g : ι → 𝓢(ℝ^d, F)) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, ‖f x‖ ≤ C * ∑ i, ‖g i x‖) :
    ‖f.toLp 2‖ ≤ C * ∑ i, ‖(g i).toLp 2‖ := by
  have hs : ∀ᵐ x ∂(volume : Measure (ℝ^d)), ∀ i, normLp d (g i) x = ‖g i x‖ :=
    Filter.eventually_all.2 (fun i ↦ coe_normLp d (g i))
  have hb : ‖f.toLp 2‖ ≤ C * ‖∑ i, normLp d (g i)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [f.coeFn_toLp (p := 2) two_ne_zero volume,
      Lp.coeFn_finsetSum Finset.univ (fun i ↦ normLp d (g i)), hs]
      with x hf hsum hx
    rw [hf, hsum]
    simp only [Finset.sum_apply, hx, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _))]
    exact h x
  refine hb.trans ?_
  calc
    _ ≤ C * ∑ i, ‖normLp d (g i)‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hC
    _ = _ := by simp only [norm_normLp]

end Euler.SobolevProducts

end

end
