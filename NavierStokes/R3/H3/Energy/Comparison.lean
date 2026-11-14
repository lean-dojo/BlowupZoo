/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.H3.Approximation.Basic
import PDE.Analysis.Integration.InnerProductByParts
import PDE.Analysis.MeasureTheory.Integral.CollarEstimate

/-!
# Whole-space integration by parts for Sobolev competitors

The limiting fields need not be classically differentiable. Integration by
parts follows from their L² weak-derivative approximations.

## Main results

* `H1Approximation.integral_inner_derivative`: integration by parts for `H¹` fields.
* `H3Approximation.integral_inner_laplacian`: `∫ ⟪u, Δu⟫ = -∑ᵢ ∫ ‖∂ᵢu‖²` for weak `H³`
  fields.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators InnerProductSpace

namespace NavierStokesR3.H3Comparison

open NavierStokes.ProblemStatement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Hilbert pairing equals the ordinary whole-space integral. -/
theorem inner_toLp {f g : ℝ^3 → E} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, ⟪f x, g x⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

/-- Simultaneous L² convergence passes products to their integrals. -/
theorem tendsto_integral_inner {f g : ℕ → ℝ^3 → E} {F G : ℝ^3 → E}
    (hf : ∀ n, MemLp (f n) 2 volume) (hg : ∀ n, MemLp (g n) 2 volume)
    (hF : MemLp F 2 volume) (hG : MemLp G 2 volume)
    (hflim : Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hF.toLp F)))
    (hglim : Tendsto (fun n ↦ (hg n).toLp (g n)) atTop (𝓝 (hG.toLp G))) :
    Tendsto (fun n ↦ ∫ x, ⟪f n x, g n x⟫_ℝ) atTop (𝓝 (∫ x, ⟪F x, G x⟫_ℝ)) := by
  have h : Tendsto (fun n ↦ ⟪(hf n).toLp (f n), (hg n).toLp (g n)⟫_ℝ) atTop
      (𝓝 ⟪hF.toLp F, hG.toLp G⟫_ℝ) := hflim.inner hglim
  simpa only [inner_toLp] using h

/-- Global integration by parts for H¹ fields, with no classical
smoothness or compact support requirement on either limiting field. -/
private theorem H1Approximation.integral_inner_derivative {f g : ℝ^3 → E}
    {df dg : Fin 3 → ℝ^3 → E} (hf : H1Approximation f df) (hg : H1Approximation g dg)
    (i : Fin 3) :
    (∫ x, ⟪f x, dg i x⟫_ℝ) = -(∫ x, ⟪df i x, g x⟫_ℝ) := by
  have hl := tendsto_integral_inner hf.approx_memLp (fun n ↦ hg.approx_memLp n [i])
    hf.memLp (hg.derivative_memLp i) hf.tendsto (hg.derivative_tendsto i)
  have hr := (tendsto_integral_inner (fun n ↦ hf.approx_memLp n [i]) hg.approx_memLp
    (hf.derivative_memLp i) hg.memLp (hf.derivative_tendsto i) hg.tendsto).neg
  have he (n : ℕ) := PDE.Analysis.integral_inner_partialDeriv_eq_neg i
    ((hf.smooth n).of_le (by simp)) ((hg.smooth n).of_le (by simp)) (hf.compact n)
  exact tendsto_nhds_unique (hl.congr (fun n ↦ he n)) hr

/-- The weak H³ Laplacian has the usual negative energy pairing. -/
theorem H3Approximation.integral_inner_laplacian {f : ℝ^3 → E}
    {df : Fin 3 → ℝ^3 → E} {ddf : Fin 3 → Fin 3 → ℝ^3 → E}
    {dddf : Fin 3 → Fin 3 → Fin 3 → ℝ^3 → E}
    (hf : H3Approximation f df ddf dddf) :
    (∫ x, ⟪f x, ∑ i : Fin 3, ddf i i x⟫_ℝ) =
      -(∑ i : Fin 3, ∫ x, ‖df i x‖ ^ 2) := by
  simp only [inner_sum]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_inner_of_memLp_two hf.memLp (hf.second_memLp i i)),
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [real_inner_self_eq_norm_sq] using
    hf.toH1Approximation.integral_inner_derivative (hf.partialToH1 i) i

end NavierStokesR3.H3Comparison
