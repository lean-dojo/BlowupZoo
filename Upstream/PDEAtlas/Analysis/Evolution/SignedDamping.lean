module

public import PDE.Hyperbolic.Transport.Bootstrap

/-!
# A one-sided perturbation of characteristic damping

## Motivation
When can a favorable part of a source proportional to the solution be retained in the damping?

## The idea
Move the rate correction to the coefficient before bounding the remaining source in absolute value.

## Main results
* `SolvesAlongPaths.transferRate` (all): rewrite the equation without changing the paths.
* `SolvesAlongPaths.abs_le_max_of_signed_rate` (all): a signed upper bound suffices.
* `corrected_row_of_active` (all): check a positive-threshold row only on its active set.

## Relations
The proof applies `SolvesAlongPaths.congr` and `SolvesAlongPaths.abs_le_max` on unchanged paths.

## What stays open
The remaining source must fit the stated margin.
-/

@[expose] public section

namespace PDE.Hyperbolic.Transport

/-- Keep the prescribed correction except where both the field and source vanish. -/
noncomputable def correctionOnActiveRow (a g f F E ε : ℝ) : ℝ :=
  if f = 0 ∧ F = 0 then a - ε / E else g

/-- At an inactive point the rewritten equation is independent of the rate. Choose it so
that the residual allowance vanishes exactly, without a sign check on the original damping. -/
theorem corrected_row_of_active {a g f F E ε μ M : ℝ} (hE : 0 < E) (hM : 0 ≤ M)
    (h : (f ≠ 0 ∨ F ≠ 0) → μ * |F - g * f| ≤ M ∧ μ * |F - g * f| ≤ (a - g) * E - ε) :
    let k := correctionOnActiveRow a g f F E ε
    μ * |F - k * f| ≤ M ∧ μ * |F - k * f| ≤ (a - k) * E - ε := by
  by_cases hz : f = 0 ∧ F = 0
  · obtain ⟨rfl, rfl⟩ := hz
    simp [correctionOnActiveRow, hM, div_mul_cancel₀ _ hE.ne']
  · simpa [correctionOnActiveRow, hz] using h (by tauto)

namespace SolvesAlongPaths

open Set

/-- Transfer any multiple of the solution from forcing to damping along the same paths.
Only the right-hand side of the path equation matters; the correction need not be continuous. -/
theorem transferRate {X : Type*} {D : Set X} {a F f : X → ℝ → ℝ} {t₀ T : ℝ}
    (h : SolvesAlongPaths D a F f t₀ T) (g : X → ℝ → ℝ) :
    SolvesAlongPaths D (fun p t ↦ a p t - g p t) (fun p t ↦ F p t - g p t * f p t) f t₀ T :=
  h.congr fun _ _ _ _ ↦ by ring

/-- Move a rate correction `g` to damping before taking absolute values. Only an upper bound
`s` on the correction enters the comparison, even if the improvement in damping is large. -/
theorem abs_le_max_of_signed_rate {X : Type*} {D : Set X} {a F f g s : X → ℝ → ℝ}
    {t₀ T t K M : ℝ} (h : SolvesAlongPaths D a F f t₀ T) (ht : t ∈ Icc t₀ T)
    {p : X} (hp : p ∈ D) (hK : 0 ≤ K) (hinit : ∀ q ∈ D, |f q t₀| ≤ M)
    (hrow : ∀ u ∈ Ico t₀ t, ∀ q ∈ D, g q u ≤ s q u ∧ s q u ≤ a q u ∧
      |F q u - g q u * f q u| ≤ (a q u - s q u) * K) : |f p t| ≤ max M K := by
  apply (h.transferRate g).abs_le_max ht hp hinit
  intro u hu q hq
  obtain ⟨hgs, hsa, hF⟩ := hrow u hu q hq
  exact ⟨sub_nonneg.mpr (hgs.trans hsa), hF.trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hgs _) hK)⟩

end SolvesAlongPaths

end PDE.Hyperbolic.Transport
