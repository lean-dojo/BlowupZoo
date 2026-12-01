/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Parameters.Sobolev.Summation.Blocks

/-!
# Word sums are local

Word derivatives, word sums, base sizes and blocks at `x` depend only on the germ of the function at
`x`. So the fixed-Sobolev estimates can be applied to functions that agree near the point, such as a
field and its cutoff version.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

section

namespace Euler.ParameterWordGevrey

open scoped Topology

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

omit [Fintype ι] in
/-- Equality on a neighborhood identifies every ordered word derivative. -/
private theorem wordDerivative_eq_of_eventuallyEq (directions : ι → P) {f g : P → E} {x : P}
    (h : f =ᶠ[𝓝 x] g) {n : ℕ} (w : Fin n → ι) :
    wordDerivative directions f w x = wordDerivative directions g w x := by
  unfold wordDerivative
  rw [(h.iteratedFDeriv ℝ n).eq_of_nhds]

/-- The identical external-word sum transfers across local equality, with no radius factor. -/
private theorem wordSum_eq_of_eventuallyEq (directions : ι → P) {f g : P → E} {x : P}
    (h : f =ᶠ[𝓝 x] g) (n : ℕ) : wordSum directions f n x = wordSum directions g n x := by
  unfold wordSum
  apply Finset.sum_congr rfl
  intro w _
  rw [wordDerivative_eq_of_eventuallyEq directions h w]

end Euler.ParameterWordGevrey

end

section

/-! Local equality preserves fixed-Sobolev external derivative blocks. -/

namespace Euler.ParameterWordGevrey

open scoped Topology

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- A fixed finite Sobolev sum depends only on the function germ. -/
private theorem baseSize_eq_of_eventuallyEq (directions : ι → P) (q : ℕ) {f g : P → E} {x : P}
    (h : f =ᶠ[𝓝 x] g) : baseSize directions q f x = baseSize directions q g x := by
  unfold baseSize
  exact Finset.sum_congr rfl (fun k _ ↦ wordSum_eq_of_eventuallyEq directions h k)

/-- All inner and external word derivatives agree under equality on a neighborhood. -/
theorem block_eq_of_eventuallyEq (directions : ι → P) (q : ℕ) {f g : P → E} {x : P}
    (h : f =ᶠ[𝓝 x] g) (n : ℕ) : block directions q f n x = block directions q g n x := by
  unfold block
  apply Finset.sum_congr rfl
  intro w _
  apply baseSize_eq_of_eventuallyEq directions q
  filter_upwards [h.iteratedFDeriv ℝ n] with y hy
  exact congrArg (fun D : P [×n]→L[ℝ] E ↦ D (fun j ↦ directions (w j))) hy

end Euler.ParameterWordGevrey

end
