/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.H3.WeakEmbedding
import NavierStokes.R3.H3.Approximation.Operations

/-!
# Uniform convergence of H³ approximations

The smooth approximations of an `H³` field converge to it uniformly: the supremum bound
`‖g(x)‖ ≤ 3 ‖g‖_{H³}` applied to the difference gives `‖approx n - f‖_∞ ≤ 3 ε_n`, where
`ε_n = approximationErrorNorm h n` tends to zero.

## Main definitions

* `approximationErrorNorm`: the weak `H³` norm of `approx n - f`.

## Main results

* `approximation_uniform_error`: the approximations converge uniformly to the field.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators

namespace NavierStokesR3.H3Embedding

open NavierStokes.ProblemStatement NavierStokes.PeriodicIntegration
open H3Comparison

/-- `L²` convergence of a sequence gives convergence of the squared energies of the differences
to zero. -/
private theorem squareEnergy_difference_tendsto {f : ℕ → ℝ^3 → ℝ^3} {g : ℝ^3 → ℝ^3}
    (hf : ∀ n, MemLp (f n) 2 volume) (hg : MemLp g 2 volume)
    (ht : Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g))) :
    Tendsto (fun n ↦ squareEnergy (f n - g)) atTop (𝓝 0) := by
  have he : (fun n ↦ squareEnergy (f n - g)) =
      fun n ↦ ‖(hf n).toLp (f n) - hg.toLp g‖ ^ 2 := by
    funext n
    rw [squareEnergy_eq_norm_toLp ((hf n).sub hg), MemLp.toLp_sub]
  rw [he]
  have hc : Tendsto (fun _ : ℕ ↦ hg.toLp g) atTop (𝓝 (hg.toLp g)) := tendsto_const_nhds
  simpa only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] using (ht.sub hc).norm.pow 2

/-- The weak `H³` norm of the difference between the `n`th approximation and the field. -/
def approximationErrorNorm {f : ℝ^3 → ℝ^3} {df : Fin 3 → ℝ^3 → ℝ^3}
    {ddf : Fin 3 → Fin 3 → ℝ^3 → ℝ^3}
    {dddf : Fin 3 → Fin 3 → Fin 3 → ℝ^3 → ℝ^3}
    (h : H3Approximation f df ddf dddf) (n : ℕ) : ℝ :=
  weakH3Norm (h.approx n - f) (fun i ↦ (∂[i] (h.approx n)) - df i)
    (fun i j ↦ (∂[i] ∂[j] (h.approx n)) - ddf i j)
    (fun i j k ↦ (∂[i] ∂[j] ∂[k] (h.approx n)) - dddf i j k)

/-- The approximation error tends to zero. -/
private theorem approximationErrorNorm_tendsto {f : ℝ^3 → ℝ^3} {df : Fin 3 → ℝ^3 → ℝ^3}
    {ddf : Fin 3 → Fin 3 → ℝ^3 → ℝ^3}
    {dddf : Fin 3 → Fin 3 → Fin 3 → ℝ^3 → ℝ^3}
    (h : H3Approximation f df ddf dddf) :
    Tendsto (approximationErrorNorm h) atTop (𝓝 0) := by
  have h0 := squareEnergy_difference_tendsto h.approx_memLp h.memLp h.tendsto
  have h1 (i) := squareEnergy_difference_tendsto (fun n ↦ h.approx_memLp n [i])
    (h.derivative_memLp i) (h.derivative_tendsto i)
  have h2 (i j) := squareEnergy_difference_tendsto (fun n ↦ h.approx_memLp n [j, i])
    (h.second_memLp i j) (h.second_tendsto i j)
  have h3 (i j k) := squareEnergy_difference_tendsto (fun n ↦ h.approx_memLp n [k, j, i])
    (h.third_memLp i j k) (h.third_tendsto i j k)
  have hs2 := tendsto_finsetSum Finset.univ (fun i _ ↦
    tendsto_finsetSum Finset.univ (fun j _ ↦ h2 i j))
  have hs3 := tendsto_finsetSum Finset.univ (fun i _ ↦
    tendsto_finsetSum Finset.univ (fun j _ ↦
      tendsto_finsetSum Finset.univ (fun k _ ↦ h3 i j k)))
  have hm := ((((((h0.add (h1 0)).add (h1 1)).add (h1 2)).add (h2 1 0)).add
    (h2 2 0)).add (h2 2 1))
  have he := (((hm.add (h3 2 1 0)).add hs2).add hs3)
  unfold approximationErrorNorm weakH3Norm weakH3Energy
  simpa only [List.foldl, Finset.sum_const_zero, add_zero, Real.sqrt_zero] using he.sqrt

/-- Pointwise, `‖approx n x - f x‖ ≤ 3 ε_n`. -/
private theorem approximation_norm_sub_le {f : ℝ^3 → ℝ^3} {df : Fin 3 → ℝ^3 → ℝ^3}
    {ddf : Fin 3 → Fin 3 → ℝ^3 → ℝ^3}
    {dddf : Fin 3 → Fin 3 → Fin 3 → ℝ^3 → ℝ^3}
    (h : H3Approximation f df ddf dddf) (hf : Continuous f) (n : ℕ) (x : ℝ^3) :
    ‖h.approx n x - f x‖ ≤ 3 * approximationErrorNorm h n := by
  have ha := (H3Approximation.ofContDiffCompact (h.smooth n) (h.compact n)).sub h
  exact norm_le_weakH3Norm ha ((h.smooth n).continuous.sub hf) x

/-- The approximations converge uniformly to the field, with an explicit null sequence of errors. -/
theorem approximation_uniform_error {f : ℝ^3 → ℝ^3} {df : Fin 3 → ℝ^3 → ℝ^3}
    {ddf : Fin 3 → Fin 3 → ℝ^3 → ℝ^3}
    {dddf : Fin 3 → Fin 3 → Fin 3 → ℝ^3 → ℝ^3}
    (h : H3Approximation f df ddf dddf) (hf : Continuous f) :
    ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ Tendsto a atTop (𝓝 0) ∧
      ∀ n x, ‖h.approx n x - f x‖ ≤ a n := by
  refine ⟨fun n ↦ 3 * approximationErrorNorm h n, ?_, ?_, approximation_norm_sub_le h hf⟩
  · intro n
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  · simpa only [mul_zero] using tendsto_const_nhds.mul (approximationErrorNorm_tendsto h)

end NavierStokesR3.H3Embedding
