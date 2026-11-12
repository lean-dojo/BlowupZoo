/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

public import AffineCore.Design.Statement.Planar
import BoussinesqBlowup.CurlInversion.Basic
import AffineCore.Cascade.Proofs.Planar.SubstPressure
import AffineCore.Framework.Planar.MixedDerivBridge
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Proposition 3.3 (e): space-time norms of the substituted fields

Under `SubstData`, the space-time `C^k` norms `cnormST` of the velocity, the vorticity, the two
residuals, the velocity force, the field `substZ` and the pressure are bounded by norms of `Θ` and
`Ψ` with a few more derivatives, and all of them are finite when every norm of `Θ` and `Ψ` is
(`SubstNormBoundsStatement.proof`). The force bounds of the construction start from these estimates.

The estimates rest on a calculus of time derivatives on a slab: commuting `pdt` with spatial
derivatives (`Slab.pdt_pd_comm`), the iterated mixed derivatives `mixedPartial`, and the Leibniz
bound `e33_cnormST_mul_le` for the norm of a product. The pressure bound integrates the gradient
along rays from the origin (`e33_p32_clause_p_abs`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal

namespace AffineCore.Planar

open BoussinesqBlowup TwoScale

namespace SubstNormBoundsStatement

/-- A time slab lies in `[0, ∞)`. -/
theorem e33_slab_subset {S : Set ℝ} (hS : IsTimeSlab S) : S ⊆ Ici 0 := by
  rcases hS with rfl | ⟨T, _, rfl⟩
  · exact Subset.rfl
  · exact Ico_subset_Ici_self

/-- A time slice of a family that is `C^n` on the slab with `n ≠ 0` has as derivative the derivative
within the slab restricted to spatial directions. -/
private theorem bnd_hasFDerivAt_slice {S : Set ℝ} {n : WithTop ℕ∞} {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ n (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (hn : n ≠ 0) {t : ℝ}
    (ht : t ∈ S) (x : R2) :
    HasFDerivAt (g t)
      ((fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ R2)) x := by
  have hd : HasFDerivWithinAt (fun z : ℝ × R2 ↦ g z.1 z.2)
      (fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) (t, x)) (S ×ˢ univ) (t, x) :=
    (hg.differentiableOn hn (t, x) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun y : R2 ↦ ((t, y) : ℝ × R2)) (ContinuousLinearMap.inr ℝ ℝ R2)
      univ x := (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt
  exact (hd.comp x h2 (fun y _ ↦ ⟨ht, mem_univ _⟩)).hasFDerivAt_of_univ

/-- For a smooth family on the slab, `pdt g t x` is the derivative within `[0, ∞)` of `τ ↦ g τ x`.
-/
private theorem e33_pdt_hasDerivWithinAt {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) {t : ℝ} (ht : t ∈ S) (x : R2) :
    HasDerivWithinAt (fun τ ↦ g τ x) (pdt g t x) (Ici 0) t := by
  rw [Planar.SubstPressureStatement.pdt_eq_fderivWithin hS hg ht x]
  exact (Planar.SubstPressureStatement.hasDerivWithinAt_tsection hg ht x).mono_of_mem_nhdsWithin
      (Planar.SubstPressureStatement.slab_mem_nhdsWithin_Ici hS ht)

/-- Every iterated time derivative of a smooth family on the slab is smooth there. -/
theorem e33_pdt_iterate_contDiffOn {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (a : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (pdt^[a]) g z.1 z.2) (S ×ˢ univ) := by
  induction a with
  | zero => simpa only [Function.iterate_zero, id_eq] using hg
  | succ a ih =>
    simp only [Function.iterate_succ_apply']
    exact Planar.SubstPressureStatement.contDiffOn_pdt hS ih

/-- A family vanishing at `x` at all times of the slab has every iterated time derivative zero
there. -/
theorem e33_pdt_iterate_vanish {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ} {x : R2}
    (h : ∀ τ ∈ S, g τ x = 0) (a : ℕ) : ∀ t ∈ S, (pdt^[a]) g t x = 0 := by
  induction a with
  | zero => simpa only [Function.iterate_zero, id_eq] using h
  | succ a ih =>
    intro t ht
    rw [Function.iterate_succ_apply']
    exact Planar.SubstPressureStatement.pdt_eq_zero hS ih ht

/-- The time derivative of a sum of smooth families is the sum of the time derivatives. -/
private theorem e33_pdt_add {S : Set ℝ} (hS : IsTimeSlab S) {g₁ g₂ : ℝ → R2 → ℝ}
    (h₁ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₁ z.1 z.2) (S ×ˢ univ))
    (h₂ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₂ z.1 z.2) (S ×ˢ univ)) {t : ℝ} (ht : t ∈ S) (x : R2) :
    pdt (fun τ y ↦ g₁ τ y + g₂ τ y) t x = pdt g₁ t x + pdt g₂ t x :=
  ((e33_pdt_hasDerivWithinAt hS h₁ ht x).add (e33_pdt_hasDerivWithinAt hS h₂ ht x)).derivWithin
    (uniqueDiffOn_Ici 0 t (e33_slab_subset hS ht))

/-- Product rule for the time derivative of smooth families on the slab. -/
private theorem e33_pdt_mul {S : Set ℝ} (hS : IsTimeSlab S) {g₁ g₂ : ℝ → R2 → ℝ}
    (h₁ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₁ z.1 z.2) (S ×ˢ univ))
    (h₂ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₂ z.1 z.2) (S ×ˢ univ)) {t : ℝ} (ht : t ∈ S) (x : R2) :
    pdt (fun τ y ↦ g₁ τ y * g₂ τ y) t x = pdt g₁ t x * g₂ t x + g₁ t x * pdt g₂ t x := by
  have h :=
    ((e33_pdt_hasDerivWithinAt hS h₁ ht x).mul (e33_pdt_hasDerivWithinAt hS h₂ ht x)).derivWithin
    (uniqueDiffOn_Ici 0 t (e33_slab_subset hS ht))
  rw [pdt, show (fun τ ↦ g₁ τ x * g₂ τ x) = ((fun τ ↦ g₁ τ x) * fun τ ↦ g₂ τ x) from rfl, h]

/-- The space-time slab lies in the closure of its interior. -/
private theorem e33_slab_subset_closure_interior {S : Set ℝ} (hS : IsTimeSlab S) :
    S ×ˢ (univ : Set R2) ⊆ closure (interior (S ×ˢ (univ : Set R2))) := by
  rw [interior_prod_eq, interior_univ, closure_prod_eq, closure_univ]
  refine prod_mono ?_ Subset.rfl
  rcases hS with rfl | ⟨T, hT, rfl⟩
  · rw [interior_Ici, closure_Ioi]
  · rw [interior_Ico, closure_Ioo hT.ne]
    exact Ico_subset_Icc_self

/-- The partial derivative `∂_j` of a slice is the derivative within the slab in direction
`(0, e_j)`. -/
theorem bnd_pd_slice_eq {S : Set ℝ} {n : WithTop ℕ∞} {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ n (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (hn : n ≠ 0) {t : ℝ}
    (ht : t ∈ S) (x : R2) (j : Fin 2) :
    pd j (g t) x
      = fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) (t, x) ((0 : ℝ), e j) := by
  rw [pd, (bnd_hasFDerivAt_slice hg hn ht x).fderiv]
  simp

/-- The time curve of a family `C^n` on the slab with `n ≠ 0` has the slab derivative in direction
`(1, 0)` as derivative within the slab. -/
theorem bnd_hasDerivWithinAt_slab {S : Set ℝ} {n : WithTop ℕ∞} {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ n (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (hn : n ≠ 0) {t : ℝ}
    (ht : t ∈ S) (x : R2) :
    HasDerivWithinAt (fun τ ↦ g τ x)
      (fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) (t, x) ((1 : ℝ), (0 : R2)))
      S t := by
  have hd : HasFDerivWithinAt (fun z : ℝ × R2 ↦ g z.1 z.2)
      (fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) (t, x)) (S ×ˢ univ) (t, x) :=
    (hg.differentiableOn hn (t, x) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have hι : HasDerivWithinAt (fun τ : ℝ ↦ ((τ, x) : ℝ × R2)) ((1 : ℝ), (0 : R2)) S t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt
  have hmaps : MapsTo (fun τ : ℝ ↦ ((τ, x) : ℝ × R2)) S (S ×ˢ univ) :=
    fun τ hτ ↦ ⟨hτ, mem_univ _⟩
  exact hd.comp_hasDerivWithinAt t hι hmaps

/-- The time derivative `pdt` of a family `C^n` on the slab with `n ≠ 0` is its slab derivative in
direction `(1, 0)`. -/
theorem bnd_pdt_slice_eq {S : Set ℝ} (hS : IsTimeSlab S) {n : WithTop ℕ∞} {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ n (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (hn : n ≠ 0) {t : ℝ}
    (ht : t ∈ S) (x : R2) :
    pdt g t x
      = fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) (t, x) ((1 : ℝ), (0 : R2)) := by
  have h2 := (bnd_hasDerivWithinAt_slab hg hn ht x).mono_of_mem_nhdsWithin
    (Planar.SubstPressureStatement.slab_mem_nhdsWithin_Ici hS ht)
  exact h2.derivWithin (uniqueDiffOn_Ici 0 t (e33_slab_subset hS ht))

end SubstNormBoundsStatement

namespace Slab

/-- Time and space partial derivatives commute for a function that is `C²` on a time slab. -/
theorem pdt_pd_comm {S : Set ℝ} (hS : IsTimeSlab S) {n : WithTop ℕ∞} {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ n (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (hn : 2 ≤ n) {t : ℝ}
    (ht : t ∈ S) (x : R2) (i : Fin 2) :
    pdt (fun τ y ↦ pd i (g τ) y) t x = pd i (pdt g t) x := by
  have hU := Planar.SubstPressureStatement.uniqueDiffOn_slab_prod hS
  have hn0 : n ≠ 0 := ((show (0 : WithTop ℕ∞) < 2 by norm_num).trans_le hn).ne'
  have hmem : ((t, x) : ℝ × R2) ∈ S ×ˢ (univ : Set R2) := ⟨ht, mem_univ _⟩
  obtain ⟨DG, hDGdef⟩ : ∃ DG : ℝ × R2 → (ℝ × R2 →L[ℝ] ℝ),
      DG = fderivWithin ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) := ⟨_, rfl⟩
  have hDG : ContDiffOn ℝ 1 DG (S ×ˢ univ) := by
    rw [hDGdef]; exact hg.fderivWithin hU (by rwa [one_add_one_eq_two])
  have hDGd : DifferentiableWithinAt ℝ DG (S ×ˢ univ) (t, x) :=
    hDG.differentiableOn one_ne_zero (t, x) hmem
  have hev : ∀ v : ℝ × R2, ContDiffOn ℝ 1 (fun z : ℝ × R2 ↦ DG (z.1, z.2) v) (S ×ˢ univ) :=
    fun v ↦ hDG.clm_apply contDiffOn_const
  have hclm : ∀ u v : ℝ × R2,
      fderivWithin ℝ (fun z : ℝ × R2 ↦ DG (z.1, z.2) v) (S ×ˢ univ) (t, x) u
        = (fderivWithin ℝ DG (S ×ˢ univ) (t, x) u) v := by
    intro u v
    have h1 : (fun z : ℝ × R2 ↦ DG (z.1, z.2) v) = fun z ↦ DG z v := rfl
    rw [h1, fderivWithin_clm_apply (hU _ hmem) hDGd (differentiableWithinAt_const v)]
    simp [fderivWithin_const_apply]
  have lhs : pdt (fun τ y ↦ pd i (g τ) y) t x
      = (fderivWithin ℝ DG (S ×ˢ univ) (t, x) ((1 : ℝ), (0 : R2))) ((0 : ℝ), e i) := by
    rw [Planar.SubstPressureStatement.pdt_congr hS (h := fun τ y ↦ DG (τ, y) ((0 : ℝ), e i))
      (fun τ hτ ↦ by
        rw [hDGdef]; exact Planar.SubstNormBoundsStatement.bnd_pd_slice_eq hg hn0 hτ x i) ht,
      Planar.SubstNormBoundsStatement.bnd_pdt_slice_eq hS (hev _) one_ne_zero ht x, hclm]
  have rhs : pd i (pdt g t) x
      = (fderivWithin ℝ DG (S ×ˢ univ) (t, x) ((0 : ℝ), e i)) ((1 : ℝ), (0 : R2)) := by
    have hfun : pdt g t = fun y ↦ DG (t, y) ((1 : ℝ), (0 : R2)) := by
      funext y; rw [hDGdef]; exact Planar.SubstNormBoundsStatement.bnd_pdt_slice_eq hS hg hn0 ht y
    rw [hfun, Planar.SubstNormBoundsStatement.bnd_pd_slice_eq (g := fun τ y ↦
        DG (τ, y) ((1 : ℝ), (0 : R2)))
        (hev _) one_ne_zero
      ht x i, hclm]
  have hsym : IsSymmSndFDerivWithinAt ℝ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ) (t, x) :=
    (hg (t, x) hmem).isSymmSndFDerivWithinAt (n := n)
      (by simp only [minSmoothness_of_isRCLikeNormedField]; exact hn) hU
      (Planar.SubstNormBoundsStatement.e33_slab_subset_closure_interior hS hmem) hmem
  rw [lhs, rhs, hDGdef]
  exact hsym _ _

end Slab

namespace SubstNormBoundsStatement

open PDE

/-- `Slab.pdt_pd_comm` for smooth families: the time derivative commutes with `∂_i`. -/
private theorem e33_pdt_pd_comm {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) {t : ℝ} (ht : t ∈ S) (x : R2)
    (i : Fin 2) : pdt (fun τ y ↦ pd i (g τ) y) t x = pd i (pdt g t) x :=
  Slab.pdt_pd_comm hS hg (by simp) ht x i

/-- Iterated partial derivatives commute with negation. -/
theorem e33_iterPartial_neg (w : List (Fin 2)) (f : R2 → ℝ) :
    iteratedPartialDeriv w (fun x ↦ -f x) = fun x ↦ -iteratedPartialDeriv w f x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change pd i (iteratedPartialDeriv w (fun x ↦ -f x)) = fun x ↦ -pd i (iteratedPartialDeriv w f) x
    rw [ih]
    funext x
    exact BoussinesqBlowup.pd_neg _ x i

/-- Every iterated spatial derivative of a smooth family on the slab is smooth there. -/
private theorem e33_contDiffOn_iterPartial_family {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (w : List (Fin 2)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ iteratedPartialDeriv w (g z.1) z.2) (S ×ˢ univ) := by
  induction w with
  | nil => exact hg
  | cons i w ih =>
      exact Planar.SubstPressureStatement.contDiffOn_pd hS (g := fun τ y ↦
        iteratedPartialDeriv w (g τ) y) ih i

/-- Families that agree on the slab have the same iterated time derivatives there. -/
private theorem e33_iterate_pdt_congr {S : Set ℝ} (hS : IsTimeSlab S) {g₁ g₂ : ℝ → R2 → ℝ}
    (h : ∀ τ ∈ S, ∀ y : R2, g₁ τ y = g₂ τ y) :
    ∀ a : ℕ, ∀ t ∈ S, ∀ x : R2, (pdt^[a]) g₁ t x = (pdt^[a]) g₂ t x := by
  intro a
  induction a with
  | zero => simpa only [Function.iterate_zero, id_eq] using h
  | succ a ih =>
    intro t ht x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Planar.SubstPressureStatement.pdt_congr hS (fun τ hτ ↦ ih τ hτ x) ht

/-- Iterated time derivatives are additive on smooth families. -/
private theorem e33_iterate_pdt_add {S : Set ℝ} (hS : IsTimeSlab S) :
    ∀ a : ℕ, ∀ {g₁ g₂ : ℝ → R2 → ℝ},
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₁ z.1 z.2) (S ×ˢ univ) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₂ z.1 z.2) (S ×ˢ univ) →
      ∀ t ∈ S, ∀ x : R2,
        (pdt^[a]) (fun τ y ↦ g₁ τ y + g₂ τ y) t x = (pdt^[a]) g₁ t x + (pdt^[a]) g₂ t x := by
  intro a
  induction a with
  | zero => intro g₁ g₂ _ _ t _ x; simp only [Function.iterate_zero, id_eq]
  | succ a ih =>
    intro g₁ g₂ h₁ h₂ t ht x
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      e33_iterate_pdt_congr hS (g₁ := pdt (fun τ y ↦ g₁ τ y + g₂ τ y))
        (g₂ := fun τ y ↦ pdt g₁ τ y + pdt g₂ τ y) (fun τ hτ y ↦ e33_pdt_add hS h₁ h₂ hτ y) a t ht x]
    exact ih (Planar.SubstPressureStatement.contDiffOn_pdt hS h₁)
        (Planar.SubstPressureStatement.contDiffOn_pdt hS h₂) t ht x

/-- Iterated time derivatives commute with negation. -/
private theorem e33_iterate_pdt_neg : ∀ (a : ℕ) (g : ℝ → R2 → ℝ) (t : ℝ) (x : R2),
    (pdt^[a]) (fun τ y ↦ -g τ y) t x = -(pdt^[a]) g t x := by
  intro a
  induction a with
  | zero => intro g t x; simp only [Function.iterate_zero, id_eq]
  | succ a ih =>
    intro g t x
    have h : pdt (fun τ y ↦ -g τ y) = fun τ y ↦ -pdt g τ y := by
      funext τ y
      exact derivWithin.neg
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h]
    exact ih (pdt g) t x

/-- The time derivative commutes with an iterated spatial derivative for smooth families. -/
private theorem e33_pdt_iterPartial_comm {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (w : List (Fin 2)) :
    ∀ t ∈ S, ∀ x : R2, pdt (fun τ y ↦ iteratedPartialDeriv w (g τ) y) t x =
      iteratedPartialDeriv w (pdt g t) x := by
  induction w with
  | nil => intro t _ x; rfl
  | cons i w ih =>
    intro t ht x
    have hfun : pdt (fun τ y ↦ iteratedPartialDeriv w (g τ) y) t = fun y ↦
        iteratedPartialDeriv w (pdt g t) y :=
      funext fun y ↦ ih t ht y
    change pdt (fun τ y ↦ pd i (iteratedPartialDeriv w (g τ)) y) t x =
        pd i (iteratedPartialDeriv w (pdt g t)) x
    rw [e33_pdt_pd_comm hS (g := fun τ y ↦ iteratedPartialDeriv w (g τ) y)
      (e33_contDiffOn_iterPartial_family hS hg w) ht x i, hfun]

/-- A mixed derivative with no spatial index is the iterated time derivative. -/
theorem e33_mixedPartial_nil (a : ℕ) (g : ℝ → R2 → ℝ) : mixedPartial a [] g = (pdt^[a]) g := by rfl

/-- A mixed derivative of `∂_i g` is the mixed derivative of `g` with `i` appended to the word. -/
private theorem e33_mixedPartial_pd (a : ℕ) (w : List (Fin 2)) (g : ℝ → R2 → ℝ) (i : Fin 2) :
    mixedPartial a w (fun t x ↦ pd i (g t) x) = mixedPartial a (w ++ [i]) g := by
  unfold mixedPartial
  congr 1
  funext t y
  rw [Analysis.iterPartial_append]
  rfl

/-- A mixed derivative of `pdt g` is the mixed derivative of `g` with one more time derivative. -/
theorem e33_mixedPartial_pdt {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (a : ℕ) (w : List (Fin 2)) :
    ∀ t ∈ S, ∀ x : R2, mixedPartial a w (pdt g) t x = mixedPartial (a + 1) w g t x := by
  intro t ht x
  change (pdt^[a]) (fun τ y ↦ iteratedPartialDeriv w (pdt g τ) y) t x
    = (pdt^[a + 1]) (fun τ y ↦ iteratedPartialDeriv w (g τ) y) t x
  rw [Function.iterate_succ_apply]
  exact e33_iterate_pdt_congr hS (fun τ hτ y ↦
      (e33_pdt_iterPartial_comm hS hg w τ hτ y).symm) a t ht x

/-- Families that agree on the slab have the same mixed derivatives there. -/
theorem e33_mixedPartial_congr_on {S : Set ℝ} (hS : IsTimeSlab S) {g₁ g₂ : ℝ → R2 → ℝ}
    (h : ∀ τ ∈ S, ∀ y : R2, g₁ τ y = g₂ τ y) (a : ℕ) (w : List (Fin 2)) :
    ∀ t ∈ S, ∀ x : R2, mixedPartial a w g₁ t x = mixedPartial a w g₂ t x :=
  e33_iterate_pdt_congr hS (fun τ hτ y ↦ by rw [show g₁ τ = g₂ τ from funext (h τ hτ)]) a

/-- Mixed derivatives are additive on smooth families. -/
theorem e33_mixedPartial_add {S : Set ℝ} (hS : IsTimeSlab S) {g₁ g₂ : ℝ → R2 → ℝ}
    (h₁ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₁ z.1 z.2) (S ×ˢ univ))
    (h₂ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₂ z.1 z.2) (S ×ˢ univ)) (a : ℕ) (w : List (Fin 2)) :
    ∀ t ∈ S, ∀ x : R2, mixedPartial a w (fun τ y ↦ g₁ τ y + g₂ τ y) t x
      = mixedPartial a w g₁ t x + mixedPartial a w g₂ t x := by
  intro t ht x
  unfold mixedPartial
  rw [e33_iterate_pdt_congr hS (g₁ := fun τ y ↦ iteratedPartialDeriv w (fun y ↦ g₁ τ y + g₂ τ y) y)
      (g₂ := fun τ y ↦ iteratedPartialDeriv w (g₁ τ) y +
        iteratedPartialDeriv w (g₂ τ) y) ?_ a t ht x]
  · exact e33_iterate_pdt_add hS a (e33_contDiffOn_iterPartial_family hS h₁ w)
      (e33_contDiffOn_iterPartial_family hS h₂ w) t ht x
  · intro τ hτ y
    exact congrFun (CurlInversion.iteratedPartialDeriv_add_sub_smul
        (contDiff_time_slice h₁ hτ)
        (contDiff_time_slice h₂ hτ) w).1 y

/-- Mixed derivatives commute with negation. -/
private theorem e33_mixedPartial_neg (a : ℕ) (w : List (Fin 2)) (g : ℝ → R2 → ℝ) (t : ℝ) (x : R2) :
    mixedPartial a w (fun τ y ↦ -g τ y) t x = -mixedPartial a w g t x := by
  unfold mixedPartial
  rw [show (fun τ y ↦ iteratedPartialDeriv w (fun y ↦ -g τ y) y) = fun τ y ↦
      -iteratedPartialDeriv w (g τ) y from by
    funext τ y; rw [e33_iterPartial_neg]]
  exact e33_iterate_pdt_neg a _ t x

/-- Mixed derivatives of a difference of smooth families are the differences. -/
theorem e33_mixedPartial_sub {S : Set ℝ} (hS : IsTimeSlab S) {g₁ g₂ : ℝ → R2 → ℝ}
    (h₁ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₁ z.1 z.2) (S ×ˢ univ))
    (h₂ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₂ z.1 z.2) (S ×ˢ univ)) (a : ℕ) (w : List (Fin 2)) :
    ∀ t ∈ S, ∀ x : R2, mixedPartial a w (fun τ y ↦ g₁ τ y - g₂ τ y) t x
      = mixedPartial a w g₁ t x - mixedPartial a w g₂ t x := by
  intro t ht x
  rw [show (fun τ y ↦ g₁ τ y - g₂ τ y) = fun τ y ↦ g₁ τ y + -g₂ τ y from by rfl,
    e33_mixedPartial_add hS h₁ h₂.neg a w t ht x, e33_mixedPartial_neg, sub_eq_add_neg]

/-- A uniform bound `b` on all mixed derivatives of order at most `k` on the slab bounds
`cnormST S k g`. -/
theorem e33_cnormST_le_of_forall {S : Set ℝ} {k : ℕ} {g : ℝ → R2 → ℝ} {b : ℝ≥0∞}
    (h : ∀ (a : ℕ) (w : List (Fin 2)), a + w.length ≤ k → ∀ t ∈ S, ∀ x : R2,
      (‖mixedPartial a w g t x‖₊ : ℝ≥0∞) ≤ b) : cnormST S k g ≤ b := by
  unfold cnormST
  exact iSup_le fun a ↦ iSup_le fun w ↦ iSup_le fun hw ↦ iSup_le fun t ↦ iSup_le fun ht ↦
    iSup_le fun x ↦ h a w hw t ht x

/-- The space-time norm is monotone in the order. -/
private theorem e33_cnormST_mono {S : Set ℝ} {k k' : ℕ} (h : k ≤ k') (g : ℝ → R2 → ℝ) :
    cnormST S k g ≤ cnormST S k' g :=
  e33_cnormST_le_of_forall fun _ _ hw _ ht x ↦
    MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST _ _ _ _ (hw.trans h) g _ ht x

/-- Families that agree on the slab have the same space-time norms. -/
theorem e33_cnormST_congr {S : Set ℝ} (hS : IsTimeSlab S) {g₁ g₂ : ℝ → R2 → ℝ}
    (h : ∀ τ ∈ S, ∀ y : R2, g₁ τ y = g₂ τ y) (k : ℕ) : cnormST S k g₁ = cnormST S k g₂ := by
  refine le_antisymm (e33_cnormST_le_of_forall fun a w hw t ht x ↦ ?_)
    (e33_cnormST_le_of_forall fun a w hw t ht x ↦ ?_)
  · rw [e33_mixedPartial_congr_on hS h a w t ht x]
    exact MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST _ _ _ _ hw g₂ _ ht x
  · rw [← e33_mixedPartial_congr_on hS h a w t ht x]
    exact MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST _ _ _ _ hw g₁ _ ht x

/-- The `C^k` norm of `∂_i g` is at most the `C^(k+1)` norm of `g`. -/
theorem e33_cnormST_pd_le (S : Set ℝ) (k : ℕ) (g : ℝ → R2 → ℝ) (i : Fin 2) :
    cnormST S k (fun t x ↦ pd i (g t) x) ≤ cnormST S (k + 1) g :=
  e33_cnormST_le_of_forall fun a w hw t ht x ↦ by
    rw [e33_mixedPartial_pd]
    exact MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST _ _ _ _
      (by rw [List.length_append, List.length_singleton]; omega) g _ ht x

/-- The `C^k` norm of `pdt g` is at most the `C^(k+1)` norm of `g`, for smooth `g`. -/
private theorem e33_cnormST_pdt_le {S : Set ℝ} (hS : IsTimeSlab S) (k : ℕ) {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) :
    cnormST S k (pdt g) ≤ cnormST S (k + 1) g :=
  e33_cnormST_le_of_forall fun a w hw t ht x ↦ by
    rw [e33_mixedPartial_pdt hS hg a w t ht x]
    exact MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST _ _ _ _ (by omega) g _ ht x

/-- The space-time norm of `-g` equals that of `g`. -/
private theorem e33_cnormST_neg (S : Set ℝ) (k : ℕ) (g : ℝ → R2 → ℝ) :
    cnormST S k (fun t x ↦ -g t x) = cnormST S k g := by
  refine le_antisymm (e33_cnormST_le_of_forall fun a w hw t ht x ↦ ?_)
    (e33_cnormST_le_of_forall fun a w hw t ht x ↦ ?_)
  · rw [e33_mixedPartial_neg, nnnorm_neg]
    exact MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST _ _ _ _ hw g _ ht x
  · rw [← nnnorm_neg, ← e33_mixedPartial_neg]
    exact MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST _ _ _ _ hw _ _ ht x

/-- Triangle inequality for the space-time norm of smooth families. -/
theorem e33_cnormST_add_le {S : Set ℝ} (hS : IsTimeSlab S) (k : ℕ) {g₁ g₂ : ℝ → R2 → ℝ}
    (h₁ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₁ z.1 z.2) (S ×ˢ univ))
    (h₂ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₂ z.1 z.2) (S ×ˢ univ)) :
    cnormST S k (fun t x ↦ g₁ t x + g₂ t x) ≤ cnormST S k g₁ + cnormST S k g₂ :=
  e33_cnormST_le_of_forall fun a w hw t ht x ↦ by
    rw [e33_mixedPartial_add hS h₁ h₂ a w t ht x]
    calc (‖mixedPartial a w g₁ t x + mixedPartial a w g₂ t x‖₊ : ℝ≥0∞)
        ≤ (‖mixedPartial a w g₁ t x‖₊ : ℝ≥0∞) + ‖mixedPartial a w g₂ t x‖₊ := by
          exact_mod_cast nnnorm_add_le _ _
      _ ≤ cnormST S k g₁ + cnormST S k g₂ :=
          add_le_add (MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST
            _ _ _ _ hw g₁ _ ht x)
            (MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST _ _ _ _ hw g₂ _ ht x)

/-- The space-time norm of a difference is at most the sum of the norms. -/
theorem e33_cnormST_sub_le {S : Set ℝ} (hS : IsTimeSlab S) (k : ℕ) {g₁ g₂ : ℝ → R2 → ℝ}
    (h₁ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₁ z.1 z.2) (S ×ˢ univ))
    (h₂ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₂ z.1 z.2) (S ×ˢ univ)) :
    cnormST S k (fun t x ↦ g₁ t x - g₂ t x) ≤ cnormST S k g₁ + cnormST S k g₂ :=
  e33_cnormST_le_of_forall fun a w hw t ht x ↦ by
    rw [e33_mixedPartial_sub hS h₁ h₂ a w t ht x]
    calc (‖mixedPartial a w g₁ t x - mixedPartial a w g₂ t x‖₊ : ℝ≥0∞)
        ≤ (‖mixedPartial a w g₁ t x‖₊ : ℝ≥0∞) + ‖mixedPartial a w g₂ t x‖₊ := by
          exact_mod_cast nnnorm_sub_le _ _
      _ ≤ cnormST S k g₁ + cnormST S k g₂ :=
          add_le_add (MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST
            _ _ _ _ hw g₁ _ ht x)
            (MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST _ _ _ _ hw g₂ _ ht x)

/-- Leibniz bound: each mixed derivative of order at most `m` of a product `g₁ g₂` is at most
`2^m ‖g₁‖_{C^m} ‖g₂‖_{C^m}`, by induction on `m`. -/
private theorem e33_nnnorm_mixedPartial_mul_le {S : Set ℝ} (hS : IsTimeSlab S) :
    ∀ m : ℕ, ∀ {g₁ g₂ : ℝ → R2 → ℝ},
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₁ z.1 z.2) (S ×ˢ univ) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₂ z.1 z.2) (S ×ˢ univ) →
      ∀ (a : ℕ) (w : List (Fin 2)), a + w.length ≤ m → ∀ t ∈ S, ∀ x : R2,
        (‖mixedPartial a w (fun τ y ↦ g₁ τ y * g₂ τ y) t x‖₊ : ℝ≥0∞)
          ≤ 2 ^ m * cnormST S m g₁ * cnormST S m g₂ := by
  intro m
  induction m with
  | zero =>
    intro g₁ g₂ _ _ a w hw t ht x
    have ha : a = 0 := by omega
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha hw0
    rw [e33_mixedPartial_nil, Function.iterate_zero, id_eq, nnnorm_mul, ENNReal.coe_mul, pow_zero,
      one_mul]
    have e₁ := MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST S 0 0 [] le_rfl g₁ _ ht x
    have e₂ := MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST S 0 0 [] le_rfl g₂ _ ht x
    rw [e33_mixedPartial_nil, Function.iterate_zero, id_eq] at e₁ e₂
    exact mul_le_mul' e₁ e₂
  | succ m ih =>
    intro g₁ g₂ h₁ h₂ a w hw t ht x
    by_cases hle : a + w.length ≤ m
    · refine (ih h₁ h₂ a w hle t ht x).trans ?_
      exact mul_le_mul' (mul_le_mul' (pow_le_pow_right₀ one_le_two (Nat.le_succ m))
        (e33_cnormST_mono (Nat.le_succ m) g₁)) (e33_cnormST_mono (Nat.le_succ m) g₂)
    · have heq : a + w.length = m + 1 := by omega
      have key : ∀ {A B : ℝ} {F₁ G₁ F₂ G₂ : ℝ → R2 → ℝ},
          (‖A‖₊ : ℝ≥0∞) ≤ 2 ^ m * cnormST S m F₁ * cnormST S m G₁ →
          (‖B‖₊ : ℝ≥0∞) ≤ 2 ^ m * cnormST S m F₂ * cnormST S m G₂ →
          cnormST S m F₁ ≤ cnormST S (m + 1) g₁ → cnormST S m G₁ ≤ cnormST S (m + 1) g₂ →
          cnormST S m F₂ ≤ cnormST S (m + 1) g₁ → cnormST S m G₂ ≤ cnormST S (m + 1) g₂ →
          (‖A + B‖₊ : ℝ≥0∞) ≤ 2 ^ (m + 1) * cnormST S (m + 1) g₁ * cnormST S (m + 1) g₂ := by
        intro A B F₁ G₁ F₂ G₂ hA hB e₁ e₂ e₃ e₄
        calc (‖A + B‖₊ : ℝ≥0∞) ≤ (‖A‖₊ : ℝ≥0∞) + ‖B‖₊ := by exact_mod_cast nnnorm_add_le _ _
          _ ≤ 2 ^ m * cnormST S (m + 1) g₁ * cnormST S (m + 1) g₂
              + 2 ^ m * cnormST S (m + 1) g₁ * cnormST S (m + 1) g₂ :=
            add_le_add (hA.trans (mul_le_mul' (mul_le_mul' le_rfl e₁) e₂))
              (hB.trans (mul_le_mul' (mul_le_mul' le_rfl e₃) e₄))
          _ = 2 ^ (m + 1) * cnormST S (m + 1) g₁ * cnormST S (m + 1) g₂ := by ring
      rcases List.eq_nil_or_concat w with hw0 | ⟨w', i, hw'⟩
      · subst hw0
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by simp at heq; omega⟩
        have ha' : a' + ([] : List (Fin 2)).length ≤ m := by simp at heq ⊢; omega
        rw [e33_mixedPartial_nil, Function.iterate_succ_apply,
          e33_iterate_pdt_congr hS (g₁ := pdt (fun τ y ↦ g₁ τ y * g₂ τ y))
            (g₂ := fun τ y ↦ pdt g₁ τ y * g₂ τ y + g₁ τ y * pdt g₂ τ y)
            (fun τ hτ y ↦ e33_pdt_mul hS h₁ h₂ hτ y) a' t ht x,
          e33_iterate_pdt_add hS a' ((Planar.SubstPressureStatement.contDiffOn_pdt hS h₁).mul h₂)
            (h₁.mul (Planar.SubstPressureStatement.contDiffOn_pdt hS h₂)) t ht x]
        exact key
          ((e33_mixedPartial_nil a' _) ▸
            ih (Planar.SubstPressureStatement.contDiffOn_pdt hS h₁) h₂ a' [] ha' t ht x)
          ((e33_mixedPartial_nil a' _) ▸
            ih h₁ (Planar.SubstPressureStatement.contDiffOn_pdt hS h₂) a' [] ha' t ht x)
          (e33_cnormST_pdt_le hS m h₁) (e33_cnormST_mono (Nat.le_succ m) g₂)
          (e33_cnormST_mono (Nat.le_succ m) g₁) (e33_cnormST_pdt_le hS m h₂)
      · rw [List.concat_eq_append] at hw'
        subst hw'
        have ha' : a + w'.length ≤ m := by grind
        rw [← e33_mixedPartial_pd,
          e33_mixedPartial_congr_on hS
            (g₂ := fun τ y ↦ pd i (g₁ τ) y * g₂ τ y + g₁ τ y * pd i (g₂ τ) y)
            (fun τ hτ y ↦ pd_mul
              ((contDiff_time_slice h₁ hτ).differentiable (by simp) y)
              ((contDiff_time_slice h₂ hτ).differentiable (by simp) y)
                i) a w' t ht x,
          e33_mixedPartial_add hS ((Planar.SubstPressureStatement.contDiffOn_pd hS h₁ i).mul h₂)
            (h₁.mul (Planar.SubstPressureStatement.contDiffOn_pd hS h₂ i)) a w' t ht x]
        exact key (ih (Planar.SubstPressureStatement.contDiffOn_pd hS h₁ i) h₂ a w' ha' t ht x)
          (ih h₁ (Planar.SubstPressureStatement.contDiffOn_pd hS h₂ i) a w' ha' t ht x)
          (e33_cnormST_pd_le S m g₁ i) (e33_cnormST_mono (Nat.le_succ m) g₂)
          (e33_cnormST_mono (Nat.le_succ m) g₁) (e33_cnormST_pd_le S m g₂ i)

/-- The space-time norm of a product: `‖g₁ g₂‖_{C^k} ≤ 2^k ‖g₁‖_{C^k} ‖g₂‖_{C^k}`. -/
theorem e33_cnormST_mul_le {S : Set ℝ} (hS : IsTimeSlab S) (k : ℕ) {g₁ g₂ : ℝ → R2 → ℝ}
    (h₁ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₁ z.1 z.2) (S ×ˢ univ))
    (h₂ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₂ z.1 z.2) (S ×ˢ univ)) :
    cnormST S k (fun t x ↦ g₁ t x * g₂ t x) ≤ 2 ^ k * cnormST S k g₁ * cnormST S k g₂ :=
  e33_cnormST_le_of_forall fun a w hw t ht x ↦
    e33_nnnorm_mixedPartial_mul_le hS k h₁ h₂ a w hw t ht x

/-- A smooth compactly supported function has finite `C^j` norm. -/
theorem e33_cnorm_lt_top {f : R2 → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (j : ℕ) :
    cnorm j f < ⊤ := by
  obtain ⟨K, -, hK⟩ := CurlInversion.exists_bound_iteratedPartialDeriv hf hc j
  refine lt_of_le_of_lt (CurlInversion.cnormOn_le_of_forall_le (r := ENNReal.ofReal K)
    fun w hw x _ ↦ ?_) ENNReal.ofReal_lt_top
  rw [← enorm_eq_nnnorm, ← ofReal_norm, Real.norm_eq_abs]
  exact ENNReal.ofReal_le_ofReal (hK w hw x)

/-- The first velocity coordinate is `-∂₁ Ψ`. -/
private theorem e33_substU_zero (Ψ : ℝ → R2 → ℝ) :
    (fun t x ↦ (substU Ψ t x) 0) = fun t x ↦ -pd 1 (Ψ t) x := by
  funext t x
  exact perpGrad_apply_zero (Ψ t) x

/-- The second velocity coordinate is `∂₀ Ψ`. -/
private theorem e33_substU_one (Ψ : ℝ → R2 → ℝ) :
    (fun t x ↦ (substU Ψ t x) 1) = fun t x ↦ pd 0 (Ψ t) x := by
  funext t x
  exact perpGrad_apply_one (Ψ t) x

/-- The velocity coordinates are smooth on the slab when `Ψ` is. -/
private theorem e33_substU_smooth {S : Set ℝ} (hS : IsTimeSlab S) {Ψ : ℝ → R2 → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψ z.1 z.2) (S ×ˢ univ)) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (substU Ψ z.1 z.2) i) (S ×ˢ univ) := by
  fin_cases i
  · exact (Planar.SubstPressureStatement.contDiffOn_pd hS hΨ 1).neg.congr (fun z _ ↦
        perpGrad_apply_zero _ _)
  · exact (Planar.SubstPressureStatement.contDiffOn_pd hS hΨ 0).congr (fun z _ ↦
        perpGrad_apply_one _ _)

/-- Velocity clause: `‖u_i‖_{C^k} ≤ ‖Ψ‖_{C^(k+1)}`. -/
private theorem e33_clause_u (S : Set ℝ) (Ψ : ℝ → R2 → ℝ) (k : ℕ) (i : Fin 2) :
    cnormST S k (fun t x ↦ (substU Ψ t x) i) ≤ cnormST S (k + 1) Ψ := by
  fin_cases i
  · change cnormST S k (fun t x ↦ (substU Ψ t x) 0) ≤ _
    rw [e33_substU_zero, e33_cnormST_neg]
    exact e33_cnormST_pd_le S k Ψ 1
  · change cnormST S k (fun t x ↦ (substU Ψ t x) 1) ≤ _
    rw [e33_substU_one]
    exact e33_cnormST_pd_le S k Ψ 0

/-- Vorticity clause: `‖ΔΨ‖_{C^k} ≤ 2 ‖Ψ‖_{C^(k+2)}`. -/
private theorem e33_clause_omega {S : Set ℝ} (hS : IsTimeSlab S) {Ψ : ℝ → R2 → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψ z.1 z.2) (S ×ˢ univ)) (k : ℕ) :
    cnormST S k (substOmega Ψ) ≤ 2 * cnormST S (k + 2) Ψ := by
  have h : ∀ t ∈ S, ∀ x : R2, substOmega Ψ t x = pd 0 (pd 0 (Ψ t)) x + pd 1 (pd 1 (Ψ t)) x :=
    fun t ht x ↦ biotSavart_curl_aux (Ψ t) (contDiff_time_slice hΨ ht) x
  rw [e33_cnormST_congr hS h k, two_mul]
  have h00 := Planar.SubstPressureStatement.contDiffOn_pd hS (g := fun t y ↦ pd 0 (Ψ t) y)
      (Planar.SubstPressureStatement.contDiffOn_pd hS hΨ 0) 0
  have h11 := Planar.SubstPressureStatement.contDiffOn_pd hS (g := fun t y ↦ pd 1 (Ψ t) y)
      (Planar.SubstPressureStatement.contDiffOn_pd hS hΨ 1) 1
  exact (e33_cnormST_add_le hS k h00 h11).trans (add_le_add
    ((e33_cnormST_pd_le S k (fun t y ↦ pd 0 (Ψ t) y) 0).trans (e33_cnormST_pd_le S (k + 1) Ψ 0))
    ((e33_cnormST_pd_le S k (fun t y ↦ pd 1 (Ψ t) y) 1).trans (e33_cnormST_pd_le S (k + 1) Ψ 1)))

/-- The vorticity `ΔΨ` is smooth on the slab when `Ψ` is. -/
private theorem e33_substOmega_smooth {S : Set ℝ} (hS : IsTimeSlab S) {Ψ : ℝ → R2 → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψ z.1 z.2) (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ substOmega Ψ z.1 z.2) (S ×ˢ univ) := by
  have h00 := Planar.SubstPressureStatement.contDiffOn_pd hS (g := fun t y ↦ pd 0 (Ψ t) y)
      (Planar.SubstPressureStatement.contDiffOn_pd hS hΨ 0) 0
  have h11 := Planar.SubstPressureStatement.contDiffOn_pd hS (g := fun t y ↦ pd 1 (Ψ t) y)
      (Planar.SubstPressureStatement.contDiffOn_pd hS hΨ 1) 1
  refine (h00.add h11).congr ?_
  rintro ⟨t, x⟩ ⟨ht, -⟩
  exact biotSavart_curl_aux (Ψ t) (contDiff_time_slice hΨ ht) x

/-- Advection bound: `‖u · ∇G‖_{C^k} ≤ 2^(k+1) ‖Ψ‖_{C^(k+1)} ‖G‖_{C^(k+1)}` for `u = ∇^⊥ Ψ`. -/
private theorem e33_advect_bound {S : Set ℝ} (hS : IsTimeSlab S) {Ψ G : ℝ → R2 → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψ z.1 z.2) (S ×ˢ univ))
    (hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (S ×ˢ univ)) (k : ℕ) :
    cnormST S k (fun t x ↦ advect (substU Ψ t) (G t) x)
      ≤ (2 : ℝ≥0∞) ^ (k + 1) * cnormST S (k + 1) Ψ * cnormST S (k + 1) G := by
  have hform : (fun t x ↦ advect (substU Ψ t) (G t) x)
      = fun t x ↦ (-pd 1 (Ψ t) x) * pd 0 (G t) x + pd 0 (Ψ t) x * pd 1 (G t) x := by
    funext t x
    simp only [advect, substU, perpGrad_apply_zero, perpGrad_apply_one]
  rw [hform]
  have hu0 := (Planar.SubstPressureStatement.contDiffOn_pd hS hΨ 1).neg
  have hu1 := Planar.SubstPressureStatement.contDiffOn_pd hS hΨ 0
  have hg0 := Planar.SubstPressureStatement.contDiffOn_pd hS hG 0
  have hg1 := Planar.SubstPressureStatement.contDiffOn_pd hS hG 1
  have h1 : cnormST S k (fun t x ↦ (-pd 1 (Ψ t) x) * pd 0 (G t) x)
      ≤ (2 : ℝ≥0∞) ^ k * cnormST S (k + 1) Ψ * cnormST S (k + 1) G := by
    refine (e33_cnormST_mul_le hS k hu0 hg0).trans ?_
    rw [e33_cnormST_neg]
    gcongr
    · exact e33_cnormST_pd_le S k Ψ 1
    · exact e33_cnormST_pd_le S k G 0
  have h2 : cnormST S k (fun t x ↦ pd 0 (Ψ t) x * pd 1 (G t) x)
      ≤ (2 : ℝ≥0∞) ^ k * cnormST S (k + 1) Ψ * cnormST S (k + 1) G := by
    refine (e33_cnormST_mul_le hS k hu1 hg1).trans ?_
    gcongr
    · exact e33_cnormST_pd_le S k Ψ 0
    · exact e33_cnormST_pd_le S k G 1
  calc cnormST S k (fun t x ↦ (-pd 1 (Ψ t) x) * pd 0 (G t) x + pd 0 (Ψ t) x * pd 1 (G t) x)
      ≤ cnormST S k (fun t x ↦ (-pd 1 (Ψ t) x) * pd 0 (G t) x)
          + cnormST S k (fun t x ↦ pd 0 (Ψ t) x * pd 1 (G t) x) :=
        e33_cnormST_add_le hS k (hu0.mul hg0) (hu1.mul hg1)
    _ ≤ (2 : ℝ≥0∞) ^ k * cnormST S (k + 1) Ψ * cnormST S (k + 1) G
          + (2 : ℝ≥0∞) ^ k * cnormST S (k + 1) Ψ * cnormST S (k + 1) G := add_le_add h1 h2
    _ = (2 : ℝ≥0∞) ^ (k + 1) * cnormST S (k + 1) Ψ * cnormST S (k + 1) G := by ring

/-- The advection `u · ∇G` is smooth on the slab when `Ψ` and `G` are. -/
private theorem e33_advect_smooth {S : Set ℝ} (hS : IsTimeSlab S) {Ψ G : ℝ → R2 → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψ z.1 z.2) (S ×ˢ univ))
    (hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ advect (substU Ψ z.1) (G z.1) z.2) (S ×ˢ univ) := by
  have h :=
    ((Planar.SubstPressureStatement.contDiffOn_pd hS hΨ 1).neg.mul
        (Planar.SubstPressureStatement.contDiffOn_pd hS hG 0)).add
    ((Planar.SubstPressureStatement.contDiffOn_pd hS hΨ 0).mul
      (Planar.SubstPressureStatement.contDiffOn_pd hS hG 1))
  refine h.congr (fun z _ ↦ ?_)
  simp only [advect, substU, perpGrad_apply_zero, perpGrad_apply_one]

/-- Temperature residual clause: `‖Rtheta‖_{C^k} ≤ ‖Θ‖_{C^(k+1)} (1 + 2^(k+1) ‖Ψ‖_{C^(k+1)})`. -/
private theorem e33_clause_theta {S : Set ℝ} (hS : IsTimeSlab S) {Θ Ψ : ℝ → R2 → ℝ}
    (hΘ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Θ z.1 z.2) (S ×ˢ univ))
    (hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψ z.1 z.2) (S ×ˢ univ)) (k : ℕ) :
    cnormST S k (Rtheta Θ Ψ)
      ≤ cnormST S (k + 1) Θ * (1 + (2 : ℝ≥0∞) ^ (k + 1) * cnormST S (k + 1) Ψ) := by
  have hform : Rtheta Θ Ψ = fun t x ↦ pdt Θ t x + advect (substU Ψ t) (Θ t) x := by rfl
  rw [hform]
  calc cnormST S k (fun t x ↦ pdt Θ t x + advect (substU Ψ t) (Θ t) x)
      ≤ cnormST S k (pdt Θ) + cnormST S k (fun t x ↦ advect (substU Ψ t) (Θ t) x) :=
        e33_cnormST_add_le hS k (Planar.SubstPressureStatement.contDiffOn_pdt hS hΘ)
          (e33_advect_smooth hS hΨ hΘ)
    _ ≤ cnormST S (k + 1) Θ
          + (2 : ℝ≥0∞) ^ (k + 1) * cnormST S (k + 1) Ψ * cnormST S (k + 1) Θ :=
        add_le_add (e33_cnormST_pdt_le hS k hΘ) (e33_advect_bound hS hΨ hΘ k)
    _ = cnormST S (k + 1) Θ * (1 + (2 : ℝ≥0∞) ^ (k + 1) * cnormST S (k + 1) Ψ) := by ring

/-- Vorticity residual clause: `‖Romega‖_{C^k} ≤ 2 ‖Ψ‖_{C^(k+3)} (1 + 2^(k+1) ‖Ψ‖_{C^(k+1)}) +
‖Θ‖_{C^(k+1)}`. -/
private theorem e33_clause_E {S : Set ℝ} (hS : IsTimeSlab S) {Θ Ψ : ℝ → R2 → ℝ}
    (hΘ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Θ z.1 z.2) (S ×ˢ univ))
    (hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψ z.1 z.2) (S ×ˢ univ)) (k : ℕ) :
    cnormST S k (Romega Θ Ψ)
      ≤ 2 * cnormST S (k + 3) Ψ * (1 + (2 : ℝ≥0∞) ^ (k + 1) * cnormST S (k + 1) Ψ)
          + cnormST S (k + 1) Θ := by
  have hform : Romega Θ Ψ = fun t x ↦
      (pdt (substOmega Ψ) t x + advect (substU Ψ t) (substOmega Ψ t) x) - pd 0 (Θ t) x := by rfl
  rw [hform]
  have hω := e33_substOmega_smooth hS hΨ
  have hωk : cnormST S (k + 1) (substOmega Ψ) ≤ 2 * cnormST S (k + 3) Ψ :=
    e33_clause_omega hS hΨ (k + 1)
  calc cnormST S k (fun t x ↦
        (pdt (substOmega Ψ) t x + advect (substU Ψ t) (substOmega Ψ t) x) - pd 0 (Θ t) x)
      ≤ cnormST S k (fun t x ↦ pdt (substOmega Ψ) t x + advect (substU Ψ t) (substOmega Ψ t) x)
          + cnormST S k (fun t x ↦ pd 0 (Θ t) x) :=
        e33_cnormST_sub_le hS k ((Planar.SubstPressureStatement.contDiffOn_pdt hS hω).add
          (e33_advect_smooth hS hΨ hω))
          (Planar.SubstPressureStatement.contDiffOn_pd hS hΘ 0)
    _ ≤ (cnormST S k (pdt (substOmega Ψ))
          + cnormST S k (fun t x ↦ advect (substU Ψ t) (substOmega Ψ t) x))
          + cnormST S (k + 1) Θ :=
        add_le_add (e33_cnormST_add_le hS k (Planar.SubstPressureStatement.contDiffOn_pdt hS hω)
          (e33_advect_smooth hS hΨ hω))
          (e33_cnormST_pd_le S k Θ 0)
    _ ≤ (cnormST S (k + 1) (substOmega Ψ)
          + (2 : ℝ≥0∞) ^ (k + 1) * cnormST S (k + 1) Ψ * cnormST S (k + 1) (substOmega Ψ))
          + cnormST S (k + 1) Θ := by
        gcongr
        · exact e33_cnormST_pdt_le hS k hω
        · exact e33_advect_bound hS hΨ hω k
    _ ≤ (2 * cnormST S (k + 3) Ψ
          + (2 : ℝ≥0∞) ^ (k + 1) * cnormST S (k + 1) Ψ * (2 * cnormST S (k + 3) Ψ))
          + cnormST S (k + 1) Θ := by gcongr
    _ = 2 * cnormST S (k + 3) Ψ * (1 + (2 : ℝ≥0∞) ^ (k + 1) * cnormST S (k + 1) Ψ)
          + cnormST S (k + 1) Θ := by ring

/-- Velocity force clause, from Lemma 3.1 (e): `‖(substFu)_i‖_{C^k} ≤ CkR φ₀ k R ‖Romega‖_{C^k}`. -/
private theorem e33_clause_fu (h31e : RotatedBogovskiiTimeStatement) {S : Set ℝ} {φ₀ : R2 → ℝ}
    {Θ Ψ : ℝ → R2 → ℝ} {R : ℝ}
    (hS : IsTimeSlab S) (hφ₀ : IsUnitBump φ₀) (hR : (1 : ℝ) / 2 ≤ R)
    (hEsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Romega Θ Ψ z.1 z.2) (S ×ˢ univ))
    (hEvan : ∀ t ∈ S, ∀ x : R2, R ≤ ‖x‖ → Romega Θ Ψ t x = 0) (k : ℕ) (i : Fin 2) :
    cnormST S k (fun t x ↦ (substFu φ₀ Θ Ψ t x) i)
      ≤ CkR φ₀ k R * cnormST S k (Romega Θ Ψ) := by
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  obtain ⟨-, -, h3⟩ := h31e φ₀ hφ₀ S k R (Romega Θ Ψ) hS hRpos
    (hEsm.of_le (by exact_mod_cast le_top)) (fun t ht x hx ↦ hEvan t ht x hx.le)
  exact h3 i

/-- The first coordinate of `substZ` is the material derivative of `u₀` minus `(substFu)₀`. -/
private theorem e33_substZ_zero (φ₀ : R2 → ℝ) (Θ Ψ : ℝ → R2 → ℝ) :
    (fun t x ↦ (substZ φ₀ Θ Ψ t x) 0) = fun t x ↦
      (pdt (fun τ y ↦ (substU Ψ τ y) 0) t x
          + advect (substU Ψ t) (fun y ↦ (substU Ψ t y) 0) x)
        - (substFu φ₀ Θ Ψ t x) 0 := by
  funext t x
  simp [substZ, e, Fin.sum_univ_two]

/-- The second coordinate of `substZ` is the material derivative of `u₁` minus `Θ` minus
`(substFu)₁`. -/
private theorem e33_substZ_one (φ₀ : R2 → ℝ) (Θ Ψ : ℝ → R2 → ℝ) :
    (fun t x ↦ (substZ φ₀ Θ Ψ t x) 1) = fun t x ↦
      (pdt (fun τ y ↦ (substU Ψ τ y) 1) t x
          + advect (substU Ψ t) (fun y ↦ (substU Ψ t y) 1) x)
        - Θ t x - (substFu φ₀ Θ Ψ t x) 1 := by
  funext t x
  simp [substZ, e, Fin.sum_univ_two]

/-- Material derivative bound: `‖∂_t u_j + u · ∇u_j‖_{C^k} ≤ ‖Ψ‖_{C^(k+2)} (1 + 2^(k+2)
‖Ψ‖_{C^(k+2)})`. -/
private theorem e33_transport_bound {S : Set ℝ} (hS : IsTimeSlab S) {Ψ : ℝ → R2 → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψ z.1 z.2) (S ×ˢ univ)) (k : ℕ) (j : Fin 2) :
    cnormST S k (fun t x ↦ pdt (fun τ y ↦ (substU Ψ τ y) j) t x
        + advect (substU Ψ t) (fun y ↦ (substU Ψ t y) j) x)
      ≤ cnormST S (k + 2) Ψ * (1 + (2 : ℝ≥0∞) ^ (k + 2) * cnormST S (k + 2) Ψ) := by
  have huj := e33_substU_smooth hS hΨ j
  calc cnormST S k (fun t x ↦ pdt (fun τ y ↦ (substU Ψ τ y) j) t x
        + advect (substU Ψ t) (fun y ↦ (substU Ψ t y) j) x)
      ≤ cnormST S k (pdt (fun τ y ↦ (substU Ψ τ y) j))
          + cnormST S k (fun t x ↦ advect (substU Ψ t) (fun y ↦ (substU Ψ t y) j) x) :=
        e33_cnormST_add_le hS k (Planar.SubstPressureStatement.contDiffOn_pdt hS
          (g := fun τ y ↦ (substU Ψ τ y) j) huj)
          (e33_advect_smooth hS hΨ (G := fun τ y ↦ (substU Ψ τ y) j) huj)
    _ ≤ cnormST S (k + 1) (fun t x ↦ (substU Ψ t x) j)
          + (2 : ℝ≥0∞) ^ (k + 1) * cnormST S (k + 1) Ψ
              * cnormST S (k + 1) (fun t x ↦ (substU Ψ t x) j) :=
        add_le_add (e33_cnormST_pdt_le hS k (g := fun τ y ↦ (substU Ψ τ y) j) huj)
          (e33_advect_bound hS hΨ (G := fun τ y ↦ (substU Ψ τ y) j) huj k)
    _ ≤ cnormST S (k + 2) Ψ
          + (2 : ℝ≥0∞) ^ (k + 1) * cnormST S (k + 2) Ψ * cnormST S (k + 2) Ψ := by
        gcongr
        · exact e33_clause_u S Ψ (k + 1) j
        · exact e33_cnormST_mono (Nat.le_succ _) Ψ
        · exact e33_clause_u S Ψ (k + 1) j
    _ ≤ cnormST S (k + 2) Ψ
          + (2 : ℝ≥0∞) ^ (k + 2) * cnormST S (k + 2) Ψ * cnormST S (k + 2) Ψ := by
        gcongr
        · exact one_le_two
        · exact Nat.le_succ _
    _ = cnormST S (k + 2) Ψ * (1 + (2 : ℝ≥0∞) ^ (k + 2) * cnormST S (k + 2) Ψ) := by ring

/-- The material derivative of `u_j` is smooth on the slab. -/
private theorem e33_transport_smooth {S : Set ℝ} (hS : IsTimeSlab S) {Ψ : ℝ → R2 → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψ z.1 z.2) (S ×ˢ univ)) (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pdt (fun τ y ↦ (substU Ψ τ y) j) z.1 z.2
        + advect (substU Ψ z.1) (fun y ↦ (substU Ψ z.1 y) j) z.2) (S ×ˢ univ) :=
  (Planar.SubstPressureStatement.contDiffOn_pdt hS (g := fun τ y ↦ (substU Ψ τ y) j)
    (e33_substU_smooth hS hΨ j)).add
    (e33_advect_smooth hS hΨ (G := fun τ y ↦ (substU Ψ τ y) j) (e33_substU_smooth hS hΨ j))

/-- Clause for `substZ`: its `C^k` norm is at most the material derivative bound plus `‖Θ‖_{C^k}`
plus the largest `C^k` norm of a coordinate of `substFu`. -/
private theorem e33_clause_Z {S : Set ℝ} (hS : IsTimeSlab S) {φ₀ : R2 → ℝ} {Θ Ψ : ℝ → R2 → ℝ}
    (hΘ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Θ z.1 z.2) (S ×ˢ univ))
    (hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Ψ z.1 z.2) (S ×ˢ univ))
    (hfu : ∀ i : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (substFu φ₀ Θ Ψ z.1 z.2) i) (S ×ˢ univ))
    (k : ℕ) (i : Fin 2) :
    cnormST S k (fun t x ↦ (substZ φ₀ Θ Ψ t x) i)
      ≤ cnormST S (k + 2) Ψ * (1 + (2 : ℝ≥0∞) ^ (k + 2) * cnormST S (k + 2) Ψ)
          + cnormST S k Θ + ⨆ j : Fin 2, cnormST S k (fun t x ↦ (substFu φ₀ Θ Ψ t x) j) := by
  fin_cases i
  · change cnormST S k (fun t x ↦ (substZ φ₀ Θ Ψ t x) 0) ≤ _
    rw [e33_substZ_zero]
    calc _ ≤ cnormST S k (fun t x ↦ pdt (fun τ y ↦ (substU Ψ τ y) 0) t x
              + advect (substU Ψ t) (fun y ↦ (substU Ψ t y) 0) x)
            + cnormST S k (fun t x ↦ (substFu φ₀ Θ Ψ t x) 0) :=
          e33_cnormST_sub_le hS k (e33_transport_smooth hS hΨ 0) (hfu 0)
      _ ≤ cnormST S (k + 2) Ψ * (1 + (2 : ℝ≥0∞) ^ (k + 2) * cnormST S (k + 2) Ψ)
            + (cnormST S k Θ + ⨆ j : Fin 2, cnormST S k (fun t x ↦ (substFu φ₀ Θ Ψ t x) j)) :=
          add_le_add (e33_transport_bound hS hΨ k 0)
            (le_add_left (le_iSup (fun j ↦ cnormST S k (fun t x ↦ (substFu φ₀ Θ Ψ t x) j)) 0))
      _ = _ := by rw [add_assoc]
  · change cnormST S k (fun t x ↦ (substZ φ₀ Θ Ψ t x) 1) ≤ _
    rw [e33_substZ_one]
    calc _ ≤ cnormST S k (fun t x ↦ (pdt (fun τ y ↦ (substU Ψ τ y) 1) t x
              + advect (substU Ψ t) (fun y ↦ (substU Ψ t y) 1) x) - Θ t x)
            + cnormST S k (fun t x ↦ (substFu φ₀ Θ Ψ t x) 1) :=
          e33_cnormST_sub_le hS k ((e33_transport_smooth hS hΨ 1).sub hΘ) (hfu 1)
      _ ≤ (cnormST S k (fun t x ↦ pdt (fun τ y ↦ (substU Ψ τ y) 1) t x
              + advect (substU Ψ t) (fun y ↦ (substU Ψ t y) 1) x) + cnormST S k Θ)
            + cnormST S k (fun t x ↦ (substFu φ₀ Θ Ψ t x) 1) :=
          add_le_add (e33_cnormST_sub_le hS k (e33_transport_smooth hS hΨ 1) hΘ) le_rfl
      _ ≤ (cnormST S (k + 2) Ψ * (1 + (2 : ℝ≥0∞) ^ (k + 2) * cnormST S (k + 2) Ψ)
            + cnormST S k Θ)
            + ⨆ j : Fin 2, cnormST S k (fun t x ↦ (substFu φ₀ Θ Ψ t x) j) :=
          add_le_add (add_le_add (e33_transport_bound hS hΨ k 1) le_rfl)
            (le_iSup (fun j ↦ cnormST S k (fun t x ↦ (substFu φ₀ Θ Ψ t x) j)) 1)

/-- The constant `CkR φ₀ k R` of a unit bump is finite. -/
private theorem e33_p32_CkR_lt_top {φ₀ : R2 → ℝ} (hφ : IsUnitBump φ₀) (k : ℕ) (R : ℝ) :
    CkR φ₀ k R < ⊤ := by
  obtain ⟨hφs, -, hφt, -⟩ := hφ
  have hφc : HasCompactSupport φ₀ := (isCompact_closedBall (0 : R2) (1 / 2)).of_isClosed_subset
    (isClosed_tsupport φ₀) (hφt.trans Metric.ball_subset_closedBall)
  unfold CkR
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (e33_cnorm_lt_top hφs hφc k)

/-- Finiteness clause: given the seven bounds of the proposition, finite norms of `Θ` and `Ψ` in
every order give finite norms of every substituted field in every order. -/
private theorem e33_p32_finite {S : Set ℝ} {φ₀ : R2 → ℝ} {Θ Ψ : ℝ → R2 → ℝ} {R : ℝ}
    (hφ : IsUnitBump φ₀)
    (h1 : ∀ j : ℕ, ∀ i : Fin 2, cnormST S j (fun t x ↦ (substU Ψ t x) i) ≤ cnormST S (j + 1) Ψ)
    (h2 : ∀ j : ℕ, cnormST S j (substOmega Ψ) ≤ 2 * cnormST S (j + 2) Ψ)
    (h3 : ∀ j : ℕ, cnormST S j (Rtheta Θ Ψ)
      ≤ cnormST S (j + 1) Θ * (1 + (2 : ℝ≥0∞) ^ (j + 1) * cnormST S (j + 1) Ψ))
    (h4 : ∀ j : ℕ, cnormST S j (Romega Θ Ψ)
      ≤ 2 * cnormST S (j + 3) Ψ * (1 + (2 : ℝ≥0∞) ^ (j + 1) * cnormST S (j + 1) Ψ)
          + cnormST S (j + 1) Θ)
    (h5 : ∀ j : ℕ, ∀ i : Fin 2, cnormST S j (fun t x ↦ (substFu φ₀ Θ Ψ t x) i)
      ≤ CkR φ₀ j R * cnormST S j (Romega Θ Ψ))
    (h6 : ∀ j : ℕ, ∀ i : Fin 2, cnormST S j (fun t x ↦ (substZ φ₀ Θ Ψ t x) i)
      ≤ cnormST S (j + 2) Ψ * (1 + (2 : ℝ≥0∞) ^ (j + 2) * cnormST S (j + 2) Ψ)
          + cnormST S j Θ + ⨆ j' : Fin 2, cnormST S j (fun t x ↦ (substFu φ₀ Θ Ψ t x) j'))
    (h7 : ∀ j : ℕ, cnormST S j (substP φ₀ Θ Ψ)
      ≤ (2 : ℝ≥0∞) ^ (j + 1) * ENNReal.ofReal (R + 1)
          * ⨆ i : Fin 2, cnormST S j (fun t x ↦ (substZ φ₀ Θ Ψ t x) i)) :
    ((∀ j : ℕ, cnormST S j Θ < (⊤ : ℝ≥0∞) ∧ cnormST S j Ψ < (⊤ : ℝ≥0∞)) →
      ∀ j : ℕ, (∀ i : Fin 2, cnormST S j (fun t x ↦ (substU Ψ t x) i) < (⊤ : ℝ≥0∞)) ∧
        cnormST S j (substOmega Ψ) < (⊤ : ℝ≥0∞) ∧ cnormST S j (Rtheta Θ Ψ) < (⊤ : ℝ≥0∞) ∧
        cnormST S j (Romega Θ Ψ) < (⊤ : ℝ≥0∞) ∧
        (∀ i : Fin 2, cnormST S j (fun t x ↦ (substFu φ₀ Θ Ψ t x) i) < (⊤ : ℝ≥0∞)) ∧
        (∀ i : Fin 2, cnormST S j (fun t x ↦ (substZ φ₀ Θ Ψ t x) i) < (⊤ : ℝ≥0∞)) ∧
        cnormST S j (substP φ₀ Θ Ψ) < (⊤ : ℝ≥0∞)) := by
  intro hfin j
  have hΘ : ∀ j : ℕ, cnormST S j Θ < ⊤ := fun j ↦ (hfin j).1
  have hΨ : ∀ j : ℕ, cnormST S j Ψ < ⊤ := fun j ↦ (hfin j).2
  have htwo : ∀ n : ℕ, (2 : ℝ≥0∞) ^ n < ⊤ := fun n ↦ ENNReal.pow_lt_top ENNReal.ofNat_lt_top
  have hparen : ∀ n m : ℕ, 1 + (2 : ℝ≥0∞) ^ n * cnormST S m Ψ < ⊤ := fun n m ↦
    ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.mul_lt_top (htwo n) (hΨ m)⟩
  have hE : ∀ j : ℕ, cnormST S j (Romega Θ Ψ) < ⊤ := fun j ↦
    (h4 j).trans_lt (ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hΨ _)) (hparen _ _), hΘ _⟩)
  have hFu : ∀ j : ℕ, ∀ i : Fin 2, cnormST S j (fun t x ↦ (substFu φ₀ Θ Ψ t x) i) < ⊤ :=
    fun j i ↦ (h5 j i).trans_lt (ENNReal.mul_lt_top (e33_p32_CkR_lt_top hφ j R) (hE j))
  have hZ : ∀ j : ℕ, ∀ i : Fin 2, cnormST S j (fun t x ↦ (substZ φ₀ Θ Ψ t x) i) < ⊤ :=
    fun j i ↦ (h6 j i).trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top (hΨ _) (hparen _ _), hΘ _⟩, Finite.ciSup_lt_iff.mpr (hFu j)⟩)
  refine ⟨fun i ↦ (h1 j i).trans_lt (hΨ _), ?_, ?_, hE j, hFu j, hZ j, ?_⟩
  · exact (h2 j).trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hΨ _))
  · exact (h3 j).trans_lt (ENNReal.mul_lt_top (hΘ _) (hparen _ _))
  · exact (h7 j).trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (htwo _) ENNReal.ofReal_lt_top) (Finite.ciSup_lt_iff.mpr (hZ j)))

/-- `∂_j` commutes with iterated time derivatives for smooth families. -/
private theorem e33_p32_pdt_iterate_pd_comm {S : Set ℝ} (hS : IsTimeSlab S) {g : ℝ → R2 → ℝ}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (S ×ˢ univ)) (j : Fin 2) (a : ℕ) :
    ∀ t ∈ S, ∀ x : R2, pd j ((pdt^[a]) g t) x = (pdt^[a]) (fun τ y ↦ pd j (g τ) y) t x := by
  induction a with
  | zero => intro t _ x; rfl
  | succ a ih =>
    intro t ht x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← e33_pdt_pd_comm hS (e33_pdt_iterate_contDiffOn hS hg a) ht x j]
    exact Planar.SubstPressureStatement.pdt_congr hS (fun τ hτ ↦ ih τ hτ x) ht

/-- Families equal at `x` on the slab have equal iterated time derivatives at `x`. -/
private theorem e33_p32_pdt_iterate_congr_pt {S : Set ℝ} (hS : IsTimeSlab S) {g₁ g₂ : ℝ → R2 → ℝ}
    {x : R2}
    (h : ∀ τ ∈ S, g₁ τ x = g₂ τ x) (a : ℕ) : ∀ t ∈ S, (pdt^[a]) g₁ t x = (pdt^[a]) g₂ t x := by
  induction a with
  | zero => exact h
  | succ a ih =>
    intro t ht
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Planar.SubstPressureStatement.pdt_congr hS ih ht

/-- Iterated time derivatives commute with a fixed change of the spatial variable. -/
private theorem e33_p32_pdt_iterate_comp (g : ℝ → R2 → ℝ) (φ : R2 → R2) (a : ℕ) :
    ∀ (t : ℝ) (x : R2), (pdt^[a]) (fun τ y ↦ g τ (φ y)) t x = (pdt^[a]) g t (φ x) := by
  induction a with
  | zero => intro t x; rfl
  | succ a ih =>
    intro t x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    unfold pdt
    congr 1
    funext τ
    exact ih τ x

/-- Pressure bound for any `p` that is smooth, zero at `0`, has `∇p = -Z` and is constant outside
radius `R ≥ 1/2`: `‖p‖_{C^k} ≤ 2^(k+1) (R + 1) max_i ‖Z_i‖_{C^k}`. -/
private theorem e33_p32_clause_p_abs {S : Set ℝ} (hS : IsTimeSlab S) {p : ℝ → R2 → ℝ}
    {Z : ℝ → R2 → R2} {R : ℝ} (hR : (1 : ℝ) / 2 ≤ R)
    (hpsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ p z.1 z.2) (S ×ˢ univ))
    (hp0 : ∀ t ∈ S, p t 0 = 0)
    (hgrad : ∀ t ∈ S, ∀ x : R2, ∀ i : Fin 2, pd i (p t) x = -(Z t x) i)
    (hconst : ∀ t ∈ S, ∀ x y : R2, R < ‖x‖ → R < ‖y‖ → p t x = p t y) (k : ℕ) :
    cnormST S k p ≤ (2 : ℝ≥0∞) ^ (k + 1) * ENNReal.ofReal (R + 1)
        * ⨆ i : Fin 2, cnormST S k (fun t x ↦ (Z t x) i) := by
  have hcoef : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (k + 1) * ENNReal.ofReal (R + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (ENNReal.one_le_ofReal.2 (by linarith))
  have hZle : ∀ j : Fin 2, cnormST S k (fun t x ↦ (Z t x) j)
      ≤ ⨆ i : Fin 2, cnormST S k (fun t x ↦ (Z t x) i) :=
    fun j ↦ le_iSup (fun i ↦ cnormST S k (fun t x ↦ (Z t x) i)) j
  refine e33_cnormST_le_of_forall fun a w haw t ht x ↦ ?_
  rcases List.eq_nil_or_concat w with rfl | ⟨w', j, rfl⟩
  · have haw' : a + ([] : List (Fin 2)).length ≤ k := haw
    set q : R2 → ℝ := (pdt^[a]) p t with hq
    have hqs : ContDiff ℝ ∞ q :=
      contDiff_time_slice (e33_pdt_iterate_contDiffOn hS hpsm a) ht
    have hq0 : q 0 = 0 := e33_pdt_iterate_vanish hS (fun τ hτ ↦ hp0 τ hτ) a t ht
    have hpdq : ∀ (j : Fin 2) (y : R2), pd j q y = -(pdt^[a]) (fun τ y ↦ (Z τ y) j) t y := by
      intro j y
      rw [hq, e33_p32_pdt_iterate_pd_comm hS hpsm j a t ht y,
        e33_iterate_pdt_congr hS (g₂ := fun τ y ↦ -(Z τ y) j)
          (fun τ hτ y ↦ hgrad τ hτ y j) a t ht y]
      exact e33_iterate_pdt_neg a (fun τ y ↦ (Z τ y) j) t y
    by_cases htop : (⨆ i : Fin 2, cnormST S k (fun t x ↦ (Z t x) i)) = ⊤
    · rw [htop, ENNReal.mul_top (zero_lt_one.trans_le hcoef).ne']
      exact le_top
    set M : ℝ := (⨆ i : Fin 2, cnormST S k (fun t x ↦ (Z t x) i)).toReal with hM
    have hMb : ∀ (j : Fin 2) (y : R2), |(pdt^[a]) (fun τ y ↦ (Z τ y) j) t y| ≤ M := by
      intro j y
      have h1 : (‖mixedPartial a [] (fun τ y ↦ (Z τ y) j) t y‖₊ : ℝ≥0∞)
          ≤ ⨆ i : Fin 2, cnormST S k (fun t x ↦ (Z t x) i) :=
        (MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST _ _ _ _ haw' _ _ ht y).trans
          (hZle j)
      have h2 := ENNReal.toReal_mono htop h1
      rwa [← enorm_eq_nnnorm, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
        Real.norm_eq_abs] at h2
    have hfd : ∀ y : R2, ‖fderiv ℝ q y‖ ≤ 2 * M := by
      intro y
      have hj : ∀ j : Fin 2, |fderiv ℝ q y (e j)| ≤ M := fun j ↦ by
        have := hMb j y
        rw [← abs_neg, ← hpdq j y] at this
        exact this
      exact (BoussinesqBlowup.norm_le_abs_apply_e_add _).trans (by linarith [hj 0, hj 1])
    have hlip : ∀ y : R2, |q y| ≤ 2 * M * ‖y‖ := by
      intro y
      have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (f := q) (𝕜 := ℝ)
        (fun z _ ↦ (hqs.differentiable (by simp)) z) (fun z _ ↦ hfd z) (mem_univ 0) (mem_univ y)
      simpa [hq0, Real.norm_eq_abs] using this
    have hkey : |q x| ≤ 2 * M * (R + 1) := by
      by_cases hx : ‖x‖ ≤ R + 1
      · exact (hlip x).trans (by gcongr)
      · have hxpos : 0 < ‖x‖ := by linarith
        have hn : ‖((R + 1) / ‖x‖) • x‖ = R + 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
              div_mul_cancel₀ _ hxpos.ne']
        have heq : q x = q (((R + 1) / ‖x‖) • x) := by
          rw [hq, e33_p32_pdt_iterate_congr_pt hS (g₂ := fun τ y ↦ p τ (((R + 1) / ‖x‖) • y))
            (fun τ hτ ↦ hconst τ hτ x _ (by linarith) (by rw [hn]; linarith)) a t ht,
            e33_p32_pdt_iterate_comp p (fun y ↦ ((R + 1) / ‖x‖) • y) a t x]
        rw [heq]
        exact (hlip _).trans (by rw [hn])
    change (‖q x‖₊ : ℝ≥0∞) ≤ _
    calc (‖q x‖₊ : ℝ≥0∞) = ENNReal.ofReal |q x| := by
          rw [← enorm_eq_nnnorm, ← ofReal_norm, Real.norm_eq_abs]
      _ ≤ ENNReal.ofReal (2 * M * (R + 1)) := ENNReal.ofReal_le_ofReal hkey
      _ = 2 * ENNReal.ofReal (R + 1) * ⨆ i : Fin 2, cnormST S k (fun t x ↦ (Z t x) i) := by cas
      _ ≤ (2 : ℝ≥0∞) ^ (k + 1) * ENNReal.ofReal (R + 1)
            * ⨆ i : Fin 2, cnormST S k (fun t x ↦ (Z t x) i) := by
          gcongr
          exact le_self_pow (by norm_num) (Nat.succ_ne_zero k)
  · rw [List.concat_eq_append] at haw ⊢
    have hlen : a + w'.length ≤ k := by simp at haw; omega
    rw [← e33_mixedPartial_pd a w' p j,
      e33_mixedPartial_congr_on hS (g₁ := fun t x ↦ pd j (p t) x) (g₂ := fun t x ↦ -(Z t x) j)
        (fun τ hτ y ↦ hgrad τ hτ y j) a w' t ht x, e33_mixedPartial_neg, nnnorm_neg]
    exact ((MixedDerivBridge.mixedBridge_nnnorm_mixedPartial_le_cnormST _ _ _ _ hlen _ _ ht x).trans
      (hZle j)).trans
      (le_mul_of_one_le_left bot_le hcoef)

/-- Pressure clause: the bound of `e33_p32_clause_p_abs` for `substP` and `substZ`. -/
private theorem e33_p32_clause_p {S : Set ℝ} {φ₀ : R2 → ℝ} {Θ Ψ : ℝ → R2 → ℝ} {R : ℝ}
    (hS : IsTimeSlab S) (hR : (1 : ℝ) / 2 ≤ R)
    (hpsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ substP φ₀ Θ Ψ z.1 z.2) (S ×ˢ univ))
    (hp0 : ∀ t ∈ S, substP φ₀ Θ Ψ t 0 = 0)
    (hgrad : ∀ t ∈ S, ∀ x : R2, ∀ i : Fin 2, pd i (substP φ₀ Θ Ψ t) x = -(substZ φ₀ Θ Ψ t x) i)
    (hconst : ∀ t ∈ S, ∀ x y : R2, R < ‖x‖ → R < ‖y‖ → substP φ₀ Θ Ψ t x = substP φ₀ Θ Ψ t y) :
    ∀ k : ℕ, cnormST S k (substP φ₀ Θ Ψ) ≤ (2 : ℝ≥0∞) ^ (k + 1) * ENNReal.ofReal (R + 1)
        * ⨆ i : Fin 2, cnormST S k (fun t x ↦ (substZ φ₀ Θ Ψ t x) i) :=
  fun k ↦ e33_p32_clause_p_abs hS hR hpsm hp0 hgrad hconst k

end SubstNormBoundsStatement

open Planar.SubstNormBoundsStatement in
/-- Proposition 3.3 (e), from Lemma 3.1 (e) and parts (b), (c). Under `SubstData`, for every `k` the
space-time `C^k` norms of `u`, `ΔΨ`, `Rtheta`, `Romega`, `substFu`, `substZ` and `substP` obey the
stated bounds in norms of `Θ` and `Ψ`, and they are all finite when every norm of `Θ` and `Ψ` is. -/
theorem SubstNormBoundsStatement.proof (h31e : RotatedBogovskiiTimeStatement)
    (h33b : SubstForcesStatement) (h33c : SubstPressureStatement) :
    SubstNormBoundsStatement := by
  intro S φ₀ Θ Ψ R hD k
  obtain ⟨-, -, -, -, hEsm, hEvan, -, -, hfusm, -, -, -⟩ := h33b S φ₀ Θ Ψ R hD
  obtain ⟨-, -, -, -, hpsm, -, hp0, hgrad, hconst⟩ := h33c S φ₀ Θ Ψ R hD
  obtain ⟨hS, hφ₀, hΘ, hΨ, -, -, hR, -⟩ := hD
  refine ⟨e33_clause_u S Ψ k, e33_clause_omega hS hΨ k, e33_clause_theta hS hΘ hΨ k,
      e33_clause_E hS hΘ hΨ k,
    e33_clause_fu h31e hS hφ₀ hR hEsm hEvan k, e33_clause_Z hS hΘ hΨ hfusm k,
    e33_p32_clause_p hS hR hpsm hp0 hgrad hconst k, ?_⟩
  exact e33_p32_finite hφ₀ (fun j ↦ e33_clause_u S Ψ j) (fun j ↦ e33_clause_omega hS hΨ j)
    (fun j ↦ e33_clause_theta hS hΘ hΨ j) (fun j ↦ e33_clause_E hS hΘ hΨ j)
    (fun j ↦ e33_clause_fu h31e hS hφ₀ hR hEsm hEvan j) (fun j ↦ e33_clause_Z hS hΘ hΨ hfusm j)
    (e33_p32_clause_p hS hR hpsm hp0 hgrad hconst)

end AffineCore.Planar
