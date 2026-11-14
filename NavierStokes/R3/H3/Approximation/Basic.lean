/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Energy.Compact
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Sobolev fields represented by smooth compact approximations

The derivatives in these records are weak derivatives: each is the `L²` limit of the
corresponding derivatives of one smooth compactly supported sequence, so `H¹` and `H³` on
`ℝ³` are defined as completions. Integrability of the approximating jets follows from
compact support (`H1Approximation.approx_memLp`).

## Main definitions

* `H1Approximation`: an `L²` field with `L²` weak first derivatives given by one smooth
  compactly supported approximating sequence.
* `H3Approximation`: the same through order three.

## Main results

* `H1Approximation.map`: a bounded linear image of an `H¹` field is `H¹`.
* `ofContDiffCompact`: a compactly supported smooth field is its own approximation.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace NavierStokesR3.H3Comparison

open NavierStokes.ProblemStatement PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every ordered coordinate derivative of a smooth compact field is in L².
The list records derivatives in the order they are applied. -/
theorem smooth_compact_memLp {f : ℝ^3 → E} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (is : List (Fin 3) := []) :
    MemLp (is.foldl (fun g i ↦ ∂[i] g) f) 2 volume := by
  induction is generalizing f with
  | nil => exact hf.continuous.memLp_of_hasCompactSupport hc
  | cons i _ ih =>
    exact ih (contDiff_top_partialDeriv hf) (hc.partialDeriv i)

/-- The standard completion definition of a first-order Sobolev field. -/
structure H1Approximation (f : ℝ^3 → E) (df : Fin 3 → ℝ^3 → E) where
  /-- The approximated function belongs to spatial `L²`. -/
  memLp : MemLp f 2 volume
  /-- Each prescribed first derivative belongs to spatial `L²`. -/
  derivative_memLp : ∀ i, MemLp (df i) 2 volume
  /-- The smooth compactly supported approximating sequence. -/
  approx : ℕ → ℝ^3 → E
  /-- Every function in the approximating sequence is smooth. -/
  smooth : ∀ n, ContDiff ℝ ∞ (approx n)
  /-- Every function in the approximating sequence has compact support. -/
  compact : ∀ n, HasCompactSupport (approx n)
  /-- The approximating functions converge in `L²` to the specified function. -/
  tendsto : Tendsto (fun n ↦ (smooth_compact_memLp (smooth n) (compact n)).toLp (approx n))
    atTop (𝓝 (memLp.toLp f))
  /-- The first derivatives of the approximants converge in `L²` to the prescribed derivatives. -/
  derivative_tendsto : ∀ i,
    Tendsto (fun n ↦ (smooth_compact_memLp (smooth n) (compact n) [i]).toLp
      (∂[i] (approx n))) atTop (𝓝 ((derivative_memLp i).toLp (df i)))

namespace H1Approximation

variable {f : ℝ^3 → E} {df : Fin 3 → ℝ^3 → E}

/-- Integrability of all approximating jets is derived from the common smooth compact sequence. -/
theorem approx_memLp (h : H1Approximation f df) (n : ℕ) (is : List (Fin 3) := []) :
    MemLp (is.foldl (fun g i ↦ ∂[i] g) (h.approx n)) 2 volume :=
  smooth_compact_memLp (h.smooth n) (h.compact n) is

end H1Approximation

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A bounded linear image of an `H¹` field is `H¹`, with the image of the weak derivatives. -/
def H1Approximation.map {f : ℝ^3 → E} {df : Fin 3 → ℝ^3 → E}
    (hf : H1Approximation f df) (L : E →L[ℝ] F) :
    H1Approximation (L ∘ f) (fun i ↦ L ∘ df i) where
  memLp := L.comp_memLp' hf.memLp
  derivative_memLp := fun i ↦ L.comp_memLp' (hf.derivative_memLp i)
  approx := fun n ↦ L ∘ hf.approx n
  smooth := fun n ↦ L.contDiff.comp (hf.smooth n)
  compact := fun n ↦ (hf.compact n).comp_left L.map_zero
  tendsto := by
    exact (L.compLpL 2 volume).continuous.tendsto _ |>.comp hf.tendsto
  derivative_tendsto := by
    intro i
    have h (n : ℕ) : ∂[i] (L ∘ hf.approx n) = L ∘ ∂[i] (hf.approx n) :=
      funext fun x ↦ L.partialDeriv_comp i ((hf.smooth n).differentiable (by simp) x)
    simp only [h]
    exact (L.compLpL 2 volume).continuous.tendsto _ |>.comp (hf.derivative_tendsto i)

/-- One smooth compact approximation controls all ordered derivatives through
order three, the usual completion definition of H³ on Euclidean space. -/
structure H3Approximation (f : ℝ^3 → E) (df : Fin 3 → ℝ^3 → E)
    (ddf : Fin 3 → Fin 3 → ℝ^3 → E)
    (dddf : Fin 3 → Fin 3 → Fin 3 → ℝ^3 → E) extends H1Approximation f df where
  /-- Each prescribed second derivative belongs to spatial `L²`. -/
  second_memLp : ∀ i j, MemLp (ddf i j) 2 volume
  /-- Each prescribed third derivative belongs to spatial `L²`. -/
  third_memLp : ∀ i j k, MemLp (dddf i j k) 2 volume
  /-- The second derivatives of the approximants converge in `L²` to the prescribed derivatives. -/
  second_tendsto : ∀ i j,
    Tendsto (fun n ↦ (smooth_compact_memLp (smooth n) (compact n) [j, i]).toLp
      (∂[i] ∂[j] (approx n))) atTop
        (𝓝 ((second_memLp i j).toLp (ddf i j)))
  /-- The third derivatives of the approximants converge in `L²` to the prescribed derivatives. -/
  third_tendsto : ∀ i j k,
    Tendsto (fun n ↦ (smooth_compact_memLp (smooth n) (compact n) [k, j, i]).toLp
      (∂[i] ∂[j] ∂[k] (approx n))) atTop
        (𝓝 ((third_memLp i j k).toLp (dddf i j k)))

namespace H3Approximation

variable {f : ℝ^3 → E} {df : Fin 3 → ℝ^3 → E}
  {ddf : Fin 3 → Fin 3 → ℝ^3 → E} {dddf : Fin 3 → Fin 3 → Fin 3 → ℝ^3 → E}

/-- The weak derivative is itself an H¹ field, with the next weak jets. -/
def partialToH1 (h : H3Approximation f df ddf dddf) (i : Fin 3) :
    H1Approximation (df i) (fun j ↦ ddf j i) where
  memLp := h.derivative_memLp i
  derivative_memLp := fun j ↦ h.second_memLp j i
  approx := fun n ↦ (∂[i] (h.approx n))
  smooth := fun n ↦ contDiff_top_partialDeriv (h.smooth n)
  compact := fun n ↦ (h.compact n).partialDeriv i
  tendsto := h.derivative_tendsto i
  derivative_tendsto := fun j ↦ h.second_tendsto j i

/-- Every compact smooth field supplies its weak jets by a constant
approximating sequence. -/
def ofContDiffCompact (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    H3Approximation f (fun i ↦ ∂[i] f)
      (fun i j ↦ ∂[i] ∂[j] f)
      (fun i j k ↦ ∂[i] ∂[j] ∂[k] f) where
  memLp := smooth_compact_memLp hf hc
  derivative_memLp := fun i ↦ smooth_compact_memLp hf hc [i]
  approx := fun _ ↦ f
  smooth := fun _ ↦ hf
  compact := fun _ ↦ hc
  tendsto := tendsto_const_nhds
  derivative_tendsto := fun _ ↦ tendsto_const_nhds
  second_memLp := fun i j ↦ smooth_compact_memLp hf hc [j, i]
  third_memLp := fun i j k ↦ smooth_compact_memLp hf hc [k, j, i]
  second_tendsto := fun _ _ ↦ tendsto_const_nhds
  third_tendsto := fun _ _ _ ↦ tendsto_const_nhds

end H3Approximation

end NavierStokesR3.H3Comparison
