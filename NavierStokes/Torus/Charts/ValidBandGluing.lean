/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Analysis.Calculus.PhysicalCurl

/-!
# Gluing compatible local formulas

Given open sets `U i` and local formulas `f i` that agree on every overlap `U i ∩ U j`,
`representative U f` picks the value of any chart containing the point (and `0` off the union).
Since the charts are open, the representative coincides with `f i` on a neighborhood of each
point of `U i`, so it inherits smoothness on the union, all Fréchet jets, and the spatial curl
from the local formulas. The dyadic bands of `ValidDyadicBandCover` are the main instance.

## Main definitions

* `Compatible`: the formulas agree on every overlap.
* `representative`: the glued function.

## Main results

* `representative_germ`: near each point of `U i`, the representative equals `f i`.
* `representative_contDiffOn`: the representative is smooth on the union.
-/

noncomputable section

namespace NavierStokes.ValidBandGluing

open Set Filter Function
open scoped Topology ContDiff

variable {ι D E : Type*}

/-- The union `⋃ i, U i`. -/
def domain (U : ι → Set D) : Set D := ⋃ i, U i

/-- The formulas agree on every overlap `U i ∩ U j`. -/
def Compatible (U : ι → Set D) (f : ι → D → E) : Prop :=
  ∀ i j, EqOn (f i) (f j) (U i ∩ U j)

/-- The glued function: the value of some chart containing `x`, and `0` outside the union. -/
noncomputable def representative [Zero E] (U : ι → Set D) (f : ι → D → E) (x : D) : E := by
  classical
  exact if h : ∃ i, x ∈ U i then f (Classical.choose h) x else 0

/-- Membership in the union. -/
theorem mem_domain_iff {U : ι → Set D} {x : D} : x ∈ domain U ↔ ∃ i, x ∈ U i :=
  mem_iUnion

/-- On `U i`, the representative equals `f i`. -/
theorem representative_eq_of_mem [Zero E] {U : ι → Set D} {f : ι → D → E}
    (hf : Compatible U f) {i : ι} {x : D} (hx : x ∈ U i) :
    representative U f x = f i x := by
  classical
  have h : ∃ j, x ∈ U j := ⟨i, hx⟩
  simp only [representative, dite_eq_left h]
  exact hf (Classical.choose h) i ⟨Classical.choose_spec h, hx⟩

section Topology

variable [TopologicalSpace D]

/-- For open charts, the representative equals `f i` near each point of `U i`. -/
theorem representative_germ [Zero E] {U : ι → Set D} {f : ι → D → E}
    (hU : ∀ i, IsOpen (U i)) (hf : Compatible U f) {i : ι} {x : D} (hx : x ∈ U i) :
    representative U f =ᶠ[𝓝 x] f i :=
  eventually_of_mem ((hU i).mem_nhds hx) (fun _ hy ↦ representative_eq_of_mem hf hy)

end Topology

section Derivatives

variable [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : ι → Set D} {f : ι → D → E}

/-- The representative is `Cⁿ` on the union if every `f i` is on `U i`. -/
theorem representative_contDiffOn {n : WithTop ℕ∞}
    (hU : ∀ i, IsOpen (U i)) (hf : Compatible U f)
    (hs : ∀ i, ContDiffOn ℝ n (f i) (U i)) : ContDiffOn ℝ n (representative U f) (domain U) := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_domain_iff.mp hx
  exact ((hs i).contDiffAt ((hU i).mem_nhds hi)).congr_of_eventuallyEq
    (representative_germ hU hf hi) |>.contDiffWithinAt

end Derivatives

end NavierStokes.ValidBandGluing
