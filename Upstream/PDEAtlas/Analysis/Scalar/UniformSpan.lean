module

public import Mathlib.Analysis.Asymptotics.Ring
public import PDE.LinearAlgebra.PointEvaluation

/-!
# A common rate of vanishing from pointwise bounds

**Motivation.** When do individually vanishing histories have one common rate constant?

**The idea.** On the observation set, finitely many point evaluations reproduce each member of
the space. The bounds at those points control its coefficients; only finitely many reproducing
functions need asymptotic estimates.

**Main results.** `Submodule.exists_uniform_isBigO_of_eval_le` (all finite-dimensional spaces).

**Relations.** Uses `Submodule.exists_eq_sum_eval` for the restrictions to the observation set.

**What stays open.** Without finite dimension a moving peak can escape each fixed observation.
-/

open Asymptotics Filter
open scoped BigOperators

public section

/-- Pointwise upper bounds for a family in a finite-dimensional space on a filter set give one
asymptotic constant for the whole family if each observed function has that rate. Unused
directions in the ambient space need not vanish. -/
theorem Submodule.exists_uniform_isBigO_of_eval_le {X ι : Type*} (ambient : Submodule ℝ (X → ℝ))
    [FiniteDimensional ℝ ambient] {family : ι → X → ℝ} {region : Set X} {along : Filter X}
    {weight : X → ℝ} (inside : region ∈ along) (member : ∀ idx, family idx ∈ ambient)
    (decay : ∀ idx, family idx =O[along] weight) (budget : region → ℝ)
    (observe : ∀ idx (point : region), |family idx point| ≤ budget point) :
    ∃ cost ≥ 0, ∀ᶠ point in along, ∀ idx, |family idx point| ≤ cost * |weight point| := by
  classical
  let space := Submodule.span ℝ (Set.range family)
  have sub : space ≤ ambient := Submodule.span_le.mpr (by
    rintro _ ⟨idx, rfl⟩; exact member idx)
  let : FiniteDimensional ℝ space := Submodule.finiteDimensional_of_le sub
  have rate : ∀ field ∈ space, field =O[along] weight := by
    intro field hf
    induction hf using Submodule.span_induction with
    | mem _ hin => obtain ⟨idx, rfl⟩ := hin; exact decay idx
    | zero => exact Asymptotics.isBigO_zero _ _
    | add _ _ _ _ hl hr => exact hl.add hr
    | smul scalar _ _ ih => exact ih.const_mul_left scalar
  obtain ⟨count, basis, coeff, hmem, reproduce⟩ := space.exists_eq_sum_eval region
  choose price hpos hprice using fun idx ↦ (rate _ (hmem idx)).exists_pos
  let cap (idx : Fin count) := (coeff idx).sum fun point atom ↦ |atom| * |budget point|
  have hcap idx : 0 ≤ cap idx :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have bound idx time :
      |(coeff idx).sum (fun point atom ↦ atom * family time point)| ≤ cap idx := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun point _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((observe time point).trans (le_abs_self _)) (abs_nonneg _)
  have shared : ∀ᶠ point in along, ∀ idx, |basis idx point| ≤ price idx * |weight point| :=
    Filter.eventually_all.2 fun idx ↦ by simpa only [Real.norm_eq_abs] using (hprice idx).bound
  refine ⟨∑ idx, cap idx * price idx, Finset.sum_nonneg fun idx _ ↦
    mul_nonneg (hcap idx) (hpos idx).le, ?_⟩
  filter_upwards [inside, shared] with point hin hpoint
  intro time
  rw [reproduce _ (Submodule.subset_span (Set.mem_range_self time)) point hin, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun idx _ ↦ ?_)
  rw [abs_mul, mul_assoc]
  exact mul_le_mul (bound idx time) (hpoint idx) (abs_nonneg _) (hcap idx)
