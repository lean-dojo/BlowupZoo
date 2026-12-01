/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.H3.Approximation.Basic

/-!
# Differences of Sobolev approximations

Coordinate derivatives of order one to three commute with subtraction of smooth fields, so
the difference of two `H1Approximation` or `H3Approximation` records is again one, with the
difference of the weak jets.

## Main definitions

* `H1Approximation.sub`: the difference of two `H¹` approximations.
* `H3Approximation.sub`: the difference of two `H³` approximations.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace NavierStokesR3.H3Comparison

open NavierStokes.ProblemStatement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Second coordinate partials commute with subtraction of smooth fields. -/
private theorem partialDeriv_two_sub_smooth {f g : ℝ^3 → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i j : Fin 3) :
    ∂[i] ∂[j] (f - g) = ∂[i] ∂[j] f - ∂[i] ∂[j] g := by
  rw [hf.partialDeriv_sub hg, (hf.partialDeriv j).partialDeriv_sub (hg.partialDeriv j)]

/-- Third coordinate partials commute with subtraction of smooth fields. -/
private theorem partialDeriv_three_sub_smooth {f g : ℝ^3 → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i j k : Fin 3) :
    ∂[i] ∂[j] ∂[k] (f - g) = ∂[i] ∂[j] ∂[k] f - ∂[i] ∂[j] ∂[k] g := by
  rw [partialDeriv_two_sub_smooth hf hg,
    ((hf.partialDeriv k).partialDeriv j).partialDeriv_sub ((hg.partialDeriv k).partialDeriv j)]

/-- The difference of two `H¹` approximations, approximating the difference of the fields. -/
def H1Approximation.sub {f g : ℝ^3 → E} {df dg : Fin 3 → ℝ^3 → E}
    (hf : H1Approximation f df) (hg : H1Approximation g dg) :
    H1Approximation (f - g) (df - dg) where
  memLp := hf.memLp.sub hg.memLp
  derivative_memLp := fun i ↦ (hf.derivative_memLp i).sub (hg.derivative_memLp i)
  approx := fun n ↦ hf.approx n - hg.approx n
  smooth := fun n ↦ (hf.smooth n).sub (hg.smooth n)
  compact := fun n ↦ (hf.compact n).sub (hg.compact n)
  tendsto := by
    have he (n) := MemLp.toLp_sub (hf.approx_memLp n) (hg.approx_memLp n)
    simp only [List.foldl] at he
    simpa only [MemLp.toLp_sub hf.memLp hg.memLp, he] using hf.tendsto.sub hg.tendsto
  derivative_tendsto := fun i ↦ by
    have he (n) := MemLp.toLp_sub (hf.approx_memLp n [i]) (hg.approx_memLp n [i])
    simp only [List.foldl] at he
    simpa only [(hf.smooth _).partialDeriv_sub (hg.smooth _), Pi.sub_apply,
      MemLp.toLp_sub (hf.derivative_memLp i) (hg.derivative_memLp i), he] using
      (hf.derivative_tendsto i).sub (hg.derivative_tendsto i)

/-- The difference of two `H³` approximations, approximating the difference of the fields. -/
def H3Approximation.sub {f g : ℝ^3 → E} {df dg : Fin 3 → ℝ^3 → E}
    {ddf ddg : Fin 3 → Fin 3 → ℝ^3 → E}
    {dddf dddg : Fin 3 → Fin 3 → Fin 3 → ℝ^3 → E}
    (hf : H3Approximation f df ddf dddf) (hg : H3Approximation g dg ddg dddg) :
    H3Approximation (f - g) (df - dg) (ddf - ddg) (dddf - dddg) where
  toH1Approximation := hf.toH1Approximation.sub hg.toH1Approximation
  second_memLp := fun i j ↦ (hf.second_memLp i j).sub (hg.second_memLp i j)
  third_memLp := fun i j k ↦ (hf.third_memLp i j k).sub (hg.third_memLp i j k)
  second_tendsto := fun i j ↦ by
    have he (n) := MemLp.toLp_sub (hf.approx_memLp n [j, i]) (hg.approx_memLp n [j, i])
    simp only [List.foldl] at he
    simpa only [H1Approximation.sub, partialDeriv_two_sub_smooth (hf.smooth _) (hg.smooth _),
      Pi.sub_apply, MemLp.toLp_sub (hf.second_memLp i j) (hg.second_memLp i j),
      he] using
      (hf.second_tendsto i j).sub (hg.second_tendsto i j)
  third_tendsto := fun i j k ↦ by
    have he (n) := MemLp.toLp_sub (hf.approx_memLp n [k, j, i]) (hg.approx_memLp n [k, j, i])
    simp only [List.foldl] at he
    simpa only [H1Approximation.sub, partialDeriv_three_sub_smooth (hf.smooth _) (hg.smooth _),
      Pi.sub_apply, MemLp.toLp_sub (hf.third_memLp i j k) (hg.third_memLp i j k),
      he] using
      (hf.third_tendsto i j k).sub (hg.third_tendsto i j k)

end NavierStokesR3.H3Comparison
