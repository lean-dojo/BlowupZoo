/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperHierarchyActiveNormBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ActualNorms

/-!
# The norms of Appendix D are finite for fields given only on the active interval

## Motivation

Are the norms of Appendix D finite for fields that are given only after the activation time?
Lemma 5.3(i) and Lemma 5.5 of the paper are stated in the norms `‖f‖_[n]` and `‖f‖_[n],γ` of
(D.1) for fields on the interval `[t₀, T]` after the activation time. Each norm is a sum of
suprema of derivatives. This module proves that these suprema are finite, so that the norms in
the paper-facing statements of Subsection 5.4 are real numbers and not conventions.

## The idea

A field of the expansion is smooth on the closed slab `[t₀, T]`, has period one in the phase `s`
and is invariant under the shifts `(a, s) ↦ (a + j, s + k·j)` by the vectors `j` of the lattice.
So each of its derivatives in label and phase is continuous and is determined by its values on
the compact set of times `[t₀, T]`, labels in one cell and phases in `[0, 1]`, where it is
bounded. A factor that depends on time only, such as `1/γ`, keeps the bound when it is bounded.
The library proves this for profiles on a slab `[0, T]`; a field on `[t₀, T]` becomes such a
profile after the shift of time `t ↦ t - t₀`.

## Main results

* **lemma** `TorusEuler.paperHierarchyActiveWord_bddAbove`: for every `f` that is smooth on
  `[t₀, T] × ℝ³ × ℝ`, `t₀ < T`, of period one in the phase and invariant under the lattice shifts
  with wave vector `k`, every set of times `A ⊆ [t₀, T]`, every function `τ` of time that is
  bounded on `A` and every word `w` of label and phase derivatives with the scales `ℓ` and `h`,
  the values `|∂ʷ(τ(t) f(t))|` over `t ∈ A` and all labels and phases are bounded above.

## Relations

The lemma is the shift in time of `TorusEuler.hierarchyTwistedMixedWord_bddAbove_weighted`
(`Euler.Torus.Hierarchy.ActualNorms`), applied to the profile
`TorusEuler.HierarchyTwistedProfile.ofSmooth` built from `f`. The set of values is
`TorusEuler.hierarchyJetValues`, and its supremum is one term of
`TorusEuler.hierarchyFiniteWordNorm` (`Euler.Torus.Hierarchy.ProductEstimates`).
`Euler.Torus.Paper.HierarchyActiveInverse` uses the lemma for the initial value at the single
time `t₀` (with `A = {t₀}`, `τ = 1`) and for the source divided by `γ` (with `A = [t₀, T]`,
`τ = 1/γ`). Neither main theorem uses it.

## What stays open

The lemma gives no size: it says only that the suprema exist. The bounds for the norms are in
`Euler.Torus.Paper.HierarchyActiveInverse` and `Euler.Torus.Paper.HierarchyInverse`. The two
invariances are hypotheses here; for the profiles of the expansion they hold by construction.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

/-- Phase and label periodicity bound all fixed-order jet samples of a smooth
profile defined on the active slab, including a singleton launch slice.

Statement. Let `f` be smooth on `[t₀, T] × ℝ³ × ℝ`, `t₀ < T`, of period one in the phase and
invariant under `(a, s) ↦ (a + j, s + k·j)` for `j ∈ ℤ³` at each time of `[t₀, T]`. Let
`A ⊆ [t₀, T]`, let `τ` be bounded by `B` on `A`, and let `w` be a word of derivatives in the label
directions scaled by `ℓ` and in the phase scaled by `h`. Then the set of the values
`|∂ʷ(τ(t) f(t))(a, s)|`, `t ∈ A`, together with `0`, is bounded above.

Use. This makes the norms of (D.1) on `[t₀, T]` finite, which the paper-facing form of
Lemma 5.3(i) needs for its initial value and its source.

Proof. Shift the time by `t₀`, extend by zero outside the slab to obtain a profile on
`[0, T - t₀]` with the same two invariances, and apply the corresponding lemma for profiles. -/
theorem paperHierarchyActiveWord_bddAbove {t₀ T ℓ h : ℝ} {k : Vec3}
    {f : ℝ → Vec3 × ℝ → Vec3} (htT : t₀ < T)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc t₀ T ×ˢ univ))
    (hphase : ∀ t ∈ Icc t₀ T, ∀ (a : Vec3) (s : ℝ), f t (a, s + 1) = f t (a, s))
    (htwist : ∀ t ∈ Icc t₀ T, ∀ (a : Vec3) (s : ℝ) (j : Fin 3 → ℤ),
      f t (a + latticeVector j, s + ⟪k, latticeVector j⟫_ℝ) = f t (a, s))
    {A : Set ℝ} (hA : A ⊆ Icc t₀ T) (τ : ℝ → ℝ) {B : ℝ}
    (hτ : ∀ t ∈ A, ‖τ t‖ ≤ B) (w : List (Fin 4)) :
    BddAbove (hierarchyJetValues False (hierarchyMixedDirection ℓ h) w
      (fun (t : A) x => τ t • f t x)) := by
  classical
  -- shift the time by `t₀`: the slab `[t₀, T]` becomes `[0, T - t₀]`
  let S := hierarchyProfileSlab (T - t₀)
  let shift (x : HierarchyProfilePoint) : HierarchyProfilePoint := (t₀ + x.1, x.2)
  have hShift : MapsTo shift S (Icc t₀ T ×ˢ univ) := by
    rintro ⟨u, x⟩ ⟨hu, _⟩
    exact ⟨⟨by change t₀ ≤ t₀ + u; linarith [hu.1],
      by change t₀ + u ≤ T; linarith [hu.2]⟩, mem_univ x⟩
  -- the shifted field, set to zero outside the slab; it is smooth on the slab
  let F (x : HierarchyProfilePoint) := if x ∈ S then f (t₀ + x.1) x.2 else 0
  have hFc : ContDiffOn ℝ ∞ F S := by
    have hsc : ContDiff ℝ ∞ shift :=
      (contDiff_const.add contDiff_fst).prodMk contDiff_snd
    refine (hf.comp hsc.contDiffOn hShift).congr ?_
    intro x hx
    exact ite_eq_left hx
  -- it has period one in the phase
  have hFp : Function.Periodic F hierarchyPhasePeriod := by
    rintro ⟨u, a, s⟩
    change F ((u, a, s) + hierarchyPhasePeriod) = F (u, a, s)
    rw [add_hierarchyPhasePeriod]
    by_cases hu : u ∈ Icc 0 (T - t₀)
    · have ht := (hShift (show (u, a, s) ∈ S from ⟨hu, mem_univ _⟩)).1
      rw [show F (u, a, s + 1) = f (t₀ + u) (a, s + 1) from ite_eq_left ⟨hu, mem_univ _⟩,
        show F (u, a, s) = f (t₀ + u) (a, s) from ite_eq_left ⟨hu, mem_univ _⟩]
      exact hphase (t₀ + u) ht a s
    · have hn : ¬ (0 ≤ u ∧ u ≤ T - t₀) := hu
      simp [F, S, hierarchyProfileSlab, hn]
  -- and it is invariant under the lattice shifts `(a, s) ↦ (a + j, s + k·j)`
  have hFt (j : Fin 3 → ℤ) : Function.Periodic F (hierarchyLatticeShift k j) := by
    rintro ⟨u, a, s⟩
    change F ((u, a, s) + hierarchyLatticeShift k j) = F (u, a, s)
    rw [add_hierarchyLatticeShift]
    by_cases hu : u ∈ Icc 0 (T - t₀)
    · have ht := (hShift (show (u, a, s) ∈ S from ⟨hu, mem_univ _⟩)).1
      rw [show F (u, a + latticeVector j, s + ⟪k, latticeVector j⟫_ℝ) =
        f (t₀ + u) (a + latticeVector j, s + ⟪k, latticeVector j⟫_ℝ) from ite_eq_left ⟨hu, mem_univ _⟩,
        show F (u, a, s) = f (t₀ + u) (a, s) from ite_eq_left ⟨hu, mem_univ _⟩]
      exact htwist (t₀ + u) ht a s j
    · have hn : ¬ (0 ≤ u ∧ u ≤ T - t₀) := hu
      simp [F, S, hierarchyProfileSlab, hn]
  -- so it is a profile of the library, and the bound for profiles applies on the shifted times
  let g := HierarchyTwistedProfile.ofSmooth F hFc hFp hFt
  let A' := (fun u : ℝ => t₀ + u) ⁻¹' A
  have hA' : A' ⊆ Icc 0 (T - t₀) := by
    intro u hu
    have ht : t₀ + u ∈ Icc t₀ T := hA hu
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hBound := hierarchyTwistedMixedWord_bddAbove_weighted (sub_pos.mpr htT) ℓ h False w g
    hA' (fun u => τ (t₀ + u)) (fun u hu => hτ (t₀ + u) hu)
  have hTime (t : A) : t₀ + ((t : ℝ) - t₀) = t := by ring
  let idx (t : A) : A' := ⟨(t : ℝ) - t₀, by
    change t₀ + ((t : ℝ) - t₀) ∈ A
    rw [hTime t]
    exact t.property⟩
  -- the samples of the profile at the shifted times are the samples of `τ f` at the times of `A`
  have hSample (t : A) :
      (fun x => τ (t₀ + (idx t : ℝ)) • g.val.val.val ((idx t : ℝ), x)) =
        fun x => τ t • f t x := by
    funext x
    have hIdx : ((idx t : A') : ℝ) ∈ Icc 0 (T - t₀) := hA' (idx t).property
    rw [show g.val.val.val ((idx t : ℝ), x) = F ((idx t : ℝ), x) from
      HierarchyTwistedProfile.ofSmooth_eval hFc hFp hFt ⟨hIdx, mem_univ x⟩]
    rw [show F ((idx t : ℝ), x) = f (t₀ + (idx t : ℝ)) x from ite_eq_left ⟨hIdx, mem_univ x⟩]
    simp only [idx, hTime t]
  refine hBound.mono ?_
  rintro r (rfl | ⟨t, x, rfl⟩ | ⟨hFalse, _⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨idx t, x,
      congrArg (fun q => ‖phaseOperatorWord (hierarchyMixedDirection ℓ h) w q x‖) (hSample t)⟩)
  · exact hFalse.elim

end TorusEuler
