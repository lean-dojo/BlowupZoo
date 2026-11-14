/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Calculus.WeightedClasses

/-!
# Exponent changes on finitely many initial bands

A band family that vanishes beyond a fixed band `N` belongs to the weighted classes of all
exponents: on the first `N` bands the ratio `ε_n^(α-β)` is bounded by one constant. Only the
band exponent changes; the weight, domain, polynomial degree and band cutoff are kept. This is
used when a fixed stage of Section 9.3 creates finitely many terms whose order can be
reassigned at no cost.

## Main definitions

* `comparison`: the constant comparing two exponents on the first `N` bands.

## Main results

* `jet_bound`: exponent transfer for jet bounds.
* `all_exponents`, `meanClass_all_exponents`: families vanishing beyond band `N` belong to the
  classes of every exponent.
-/

public section

noncomputable section

namespace NavierStokes.FiniteHeadClass

open Set WeightedClasses
open scoped BigOperators ContDiff

variable {D E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One constant, independent of the point and derivative order, compares
the two exponents on the fixed finite set of bands. -/
noncomputable def comparison (s : StripData D) (N : ℕ) (α β : ℝ) : ℝ :=
  1 + ∑ n ∈ Finset.range N, s.epsilon n ^ (α - β)

/-- The comparison constant is at least one. -/
private theorem one_le_comparison (s : StripData D) (N : ℕ) (α β : ℝ) :
    1 ≤ comparison s N α β := by
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg (fun n _ ↦ (Real.rpow_pos_of_pos (s.epsilon_pos n) _).le)

/-- The comparison constant is nonnegative. -/
private theorem comparison_nonneg (s : StripData D) (N : ℕ) (α β : ℝ) :
    0 ≤ comparison s N α β := zero_le_one.trans (one_le_comparison s N α β)

/-- On a band below `N` the ratio `ε_n^(α-β)` is at most the comparison constant. -/
private theorem ratio_le_comparison (s : StripData D) {N n : ℕ} (hn : n < N) (α β : ℝ) :
    s.epsilon n ^ (α - β) ≤ comparison s N α β := by
  have h := Finset.single_le_sum
    (fun k (_ : k ∈ Finset.range N) ↦
      (Real.rpow_pos_of_pos (s.epsilon_pos k) (α - β)).le)
    (Finset.mem_range.mpr hn)
  exact h.trans (le_add_of_nonneg_left zero_le_one)

/-- On a band below `N` the power `ε_n^α` is at most the comparison constant times `ε_n^β`. -/
private theorem exponent_le (s : StripData D) {N n : ℕ} (hn : n < N) (α β : ℝ) :
    s.epsilon n ^ α ≤ comparison s N α β * s.epsilon n ^ β := by
  calc
    _ = s.epsilon n ^ (α - β) * s.epsilon n ^ β := by
      rw [← Real.rpow_add (s.epsilon_pos n)]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (ratio_le_comparison s hn α β)
      (Real.rpow_pos_of_pos (s.epsilon_pos n) β).le

/-- On a band below `N` the majorant of exponent `α` is at most the majorant of exponent `β`
with constant multiplied by the comparison constant. -/
private theorem majorant_le {s : StripData D} {w : ℕ → D → ℝ} {α β C : ℝ}
    {N n p : ℕ} {x : D} (hn : n < N) (hC : 0 ≤ C) (hw : 0 ≤ w n x) :
    majorant s w α C p n x ≤
      majorant s w β (C * comparison s N α β) p n x := by
  unfold majorant
  apply mul_le_mul_of_nonneg_right _ hw
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (s.growth_nonneg n x) p)
  calc
    _ ≤ C * (comparison s N α β * s.epsilon n ^ β) :=
      mul_le_mul_of_nonneg_left (exponent_le s hn α β) hC
    _ = _ := (mul_assoc _ _ _).symm

/-- A function vanishing on the open strip domain has zero derivatives of every order there. -/
private theorem jet_eq_zero {s : StripData D} {f : D → E}
    (hz : ∀ x ∈ s.domain, f x = 0) {x : D} (hx : x ∈ s.domain) (j : ℕ) :
    iteratedFDeriv ℝ j f x = 0 := by
  have he : EqOn f (fun _ ↦ (0 : E)) s.domain := fun y hy ↦ hz y hy
  have hd := iteratedFDerivWithin_congr (𝕜 := ℝ) he hx j
  rw [iteratedFDerivWithin_of_isOpen j s.isOpen_domain hx,
    iteratedFDerivWithin_of_isOpen j s.isOpen_domain hx] at hd
  simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply] using hd

/-- Jet bounds with exponent `α` on the bands `n < N`, for a family vanishing from band `N` on,
give jet bounds with exponent `β` on every band, with the same degree `p` and the constant
multiplied by the comparison constant. -/
private theorem jet_bound {s : StripData D} {w : ℕ → D → ℝ} {f : ℕ → D → E}
    {N m p : ℕ} {α β C : ℝ}
    (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x) (hC : 0 ≤ C)
    (hb : ∀ n, n < N → ∀ x, x ∈ s.domain → ∀ j, j ≤ m →
      ‖iteratedFDeriv ℝ j (f n) x‖ ≤ majorant s w α C p n x)
    (hz : ∀ n, N ≤ n → ∀ x ∈ s.domain, f n x = 0) :
    ∀ n x, x ∈ s.domain → ∀ j, j ≤ m →
      ‖iteratedFDeriv ℝ j (f n) x‖ ≤
        majorant s w β (C * comparison s N α β) p n x := by
  intro n x hx j hj
  by_cases hn : n < N
  · exact (hb n hn x hx j hj).trans (majorant_le hn hC (hw n x hx))
  · rw [jet_eq_zero (hz n (Nat.le_of_not_gt hn)) hx j, norm_zero]
    exact majorant_nonneg s w β (mul_nonneg hC (comparison_nonneg s N α β))
      p n x (hw n x hx)

/-- A class member vanishing beyond band `N` belongs to the class of every exponent, with the
same weight. -/
theorem all_exponents {s : StripData D} {w : ℕ → D → ℝ}
    {α : ℝ} {f : ℕ → D → E} (hf : MemClass s w α f) (N : ℕ)
    (hz : ∀ n, N ≤ n → ∀ x ∈ s.domain, f n x = 0) :
    ∀ β : ℝ, MemClass s w β f := by
  intro β
  refine ⟨hf.weight_nonneg, hf.smooth, ?_⟩
  intro m
  obtain ⟨C, hC, p, hb⟩ := hf.bounds m
  refine ⟨C * comparison s N α β, mul_nonneg hC (comparison_nonneg s N α β), p, ?_⟩
  exact jet_bound hf.weight_nonneg hC (fun n _ ↦ hb n) hz

/-- A mean class member vanishing from band `N` on belongs to the mean class of every
exponent. -/
theorem meanClass_all_exponents {s : StripData D} {α : ℝ} {f : ℕ → D → E}
    (hf : MeanClass s α f) (N : ℕ)
    (hz : ∀ n, N ≤ n → ∀ x ∈ s.domain, f n x = 0) :
    ∀ β : ℝ, MeanClass s β f := all_exponents hf N hz

end NavierStokes.FiniteHeadClass
