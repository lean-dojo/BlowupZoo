/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Classes

public import AffineCore.Design.Statement.Planar
import AffineCore.Cascade.Framework.ForceBound
import BoussinesqBlowup.Kit.SmoothODE

/-!
# Space-time norm facts for the bound of Lemma 5.8

Facts about the space-time `C^n` norm `Planar.cnormST` and the mixed partial derivatives used in the
bound behind Lemma 5.8 (b): derivatives vanish at negative times and before a function is switched
on, iterated time derivatives of smooth slices are ordinary iterated derivatives, the norm only
depends on the function on the time interval, it can be computed after the planting time for a
function that vanishes before, and it is subadditive for smooth functions.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology ENNReal
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.SpaceTimeNormFacts

open AffineCore.Framework.Cascade AffineCore.CascadeClasses PDE

/-- The time derivative `pdt` vanishes at negative times, by its definition. -/
private theorem lem_5_8_bound_pdt_of_neg (G : ℝ → R2 → ℝ) {t : ℝ} (ht : t < 0) (x : R2) :
    BoussinesqBlowup.pdt G t x = 0 := by
  unfold BoussinesqBlowup.pdt
  apply derivWithin_zero_of_notMem_closure
  rw [closure_Ici]
  exact fun h ↦ absurd (mem_Ici.1 h) (not_le.2 ht)

/-- A mixed partial derivative with at least one time derivative vanishes at negative times. -/
theorem lem_5_8_bound_mixedPartial_of_neg {a : ℕ} (ha : 1 ≤ a) (w : List (Fin 2))
    (g : ℝ → R2 → ℝ) {t : ℝ} (ht : t < 0) (x : R2) : Planar.mixedPartial a w g t x = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  unfold Planar.mixedPartial
  rw [Function.iterate_succ_apply']
  exact lem_5_8_bound_pdt_of_neg _ ht x

/-- On an open set of nonnegative times where the slices are smooth, iterated `pdt` is the iterated
derivative of the time slice. -/
private theorem lem_5_8_bound_iterate_pdt_eq {V : Set ℝ} (hV : IsOpen V) {G : ℝ → R2 → ℝ}
    (hG : ∀ x : R2, ContDiffOn ℝ ∞ (fun s ↦ G s x) V) (a : ℕ) :
    ∀ t ∈ V, 0 ≤ t → ∀ x : R2,
      (BoussinesqBlowup.pdt^[a]) G t x = iteratedDeriv a (fun s ↦ G s x) t := by
  induction a with
  | zero => intro t _ _ x; simp
  | succ a ih =>
    intro t ht h0 x
    rw [Function.iterate_succ_apply', iteratedDeriv_succ]
    change derivWithin (fun τ ↦ (BoussinesqBlowup.pdt^[a]) G τ x) (Ici 0) t = _
    have hev : (fun τ ↦ (BoussinesqBlowup.pdt^[a]) G τ x) =ᶠ[𝓝[Ici 0] t]
        iteratedDeriv a (fun s ↦ G s x) := by
      have hmem : Ici (0 : ℝ) ∩ V ∈ 𝓝[Ici 0] t := inter_mem_nhdsWithin (Ici 0) (hV.mem_nhds ht)
      filter_upwards [hmem] with τ hτ
      exact ih τ hτ.2 hτ.1 x
    rw [hev.derivWithin_eq (ih t ht h0 x)]
    have hsm := contDiffOn_iteratedDeriv_of_isOpen hV (hG x) a
    have hd : DifferentiableAt ℝ (iteratedDeriv a fun s ↦ G s x) t :=
      (hsm.contDiffAt (hV.mem_nhds ht)).differentiableAt (by simp)
    exact hd.derivWithin (uniqueDiffOn_Ici (0 : ℝ) t h0)

/-- The time slices of the space derivatives of a smooth function are smooth. -/
private theorem lem_5_8_bound_slice_contDiffAt {V : Set ℝ} (hV : IsOpen V) {G : ℝ → R2 → ℝ}
    (hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (V ×ˢ (univ : Set R2)))
    (w : List (Fin 2)) (y : R2) {t : ℝ} (ht : t ∈ V) :
    ContDiffAt ℝ ∞ (fun s ↦ iteratedPartialDeriv w (G s) y) t := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds ht)
  set lo : ℝ := t - ε / 2 with hlo
  set hi : ℝ := t + ε / 2 with hhi
  have htlo : lo < t := by rw [hlo]; linarith
  have hthi : t < hi := by rw [hhi]; linarith
  have hWV : Icc lo hi ⊆ V := fun s hs ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> [rw [hlo] at hs; rw [hhi] at hs] <;>
      linarith [hs.1, hs.2])
  have hGW : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (Icc lo hi ×ˢ (univ : Set R2)) :=
    hG.mono (prod_mono hWV subset_rfl)
  have hH := (BoussinesqBlowup.Kit.iterPartial_slice_contDiffOn G lo hi hGW w).1
  have hn : Icc lo hi ×ˢ (univ : Set R2) ∈ 𝓝 (t, y) :=
    prod_mem_nhds (Icc_mem_nhds htlo hthi) Filter.univ_mem
  exact (hH.contDiffAt hn).comp t (contDiffAt_id.prodMk contDiffAt_const)

/-- The space slice at a time of the set of a smooth function is smooth. -/
private theorem lem_5_8_bound_xslice_contDiff {V : Set ℝ} {G : ℝ → R2 → ℝ}
    (hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (V ×ˢ (univ : Set R2))) {t : ℝ}
    (ht : t ∈ V) : ContDiff ℝ ∞ (G t) := by
  have h := hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun (y : R2) (_ : y ∈ (univ : Set R2)) ↦ (⟨ht, mem_univ y⟩ : (t, y) ∈ V ×ˢ (univ : Set R2)))
  exact contDiffOn_univ.1 (h.congr (fun y _ ↦ rfl))

/-- Iterated time derivatives on `[0, T)` only depend on the function on `[0, T)`. -/
private theorem lem_5_8_bound_iterate_pdt_congr {T : ℝ} {G₁ G₂ : ℝ → R2 → ℝ}
    (h : ∀ t ∈ Ico 0 T, G₁ t = G₂ t) (a : ℕ) :
    ∀ t ∈ Ico 0 T, ∀ x : R2, (BoussinesqBlowup.pdt^[a]) G₁ t x =
      (BoussinesqBlowup.pdt^[a]) G₂ t x := by
  induction a with
  | zero => intro t ht x; simp [h t ht]
  | succ a ih =>
    intro t ht x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change derivWithin (fun τ ↦ (BoussinesqBlowup.pdt^[a]) G₁ τ x) (Ici 0) t
      = derivWithin (fun τ ↦ (BoussinesqBlowup.pdt^[a]) G₂ τ x) (Ici 0) t
    have hmem : Ici (0 : ℝ) ∩ Iio T ∈ 𝓝[Ici 0] t := inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2)
    have hev : (fun τ ↦ (BoussinesqBlowup.pdt^[a]) G₁ τ x) =ᶠ[𝓝[Ici 0] t]
        fun τ ↦ (BoussinesqBlowup.pdt^[a]) G₂ τ x := by
      filter_upwards [hmem] with τ hτ
      exact ih τ ⟨hτ.1, hτ.2⟩ x
    exact hev.derivWithin_eq (ih t ht x)

/-- The space-time norm on `[0, T)` only depends on the function on `[0, T)`. -/
theorem lem_5_8_bound_cnormST_congr {T : ℝ} {g₁ g₂ : ℝ → R2 → ℝ}
    (h : ∀ t ∈ Ico 0 T, g₁ t = g₂ t) (n : ℕ) :
    Planar.cnormST (Ico 0 T) n g₁ = Planar.cnormST (Ico 0 T) n g₂ := by
  unfold Planar.cnormST
  have key : ∀ (a : ℕ) (w : List (Fin 2)), ∀ t ∈ Ico 0 T, ∀ x : R2,
      Planar.mixedPartial a w g₁ t x = Planar.mixedPartial a w g₂ t x := by
    intro a w t ht x
    unfold Planar.mixedPartial
    exact lem_5_8_bound_iterate_pdt_congr (fun τ hτ ↦ by simp [h τ hτ]) a t ht x
  refine le_antisymm ?_ ?_ <;>
    refine iSup_le fun a ↦ iSup_le fun w ↦ iSup_le fun haw ↦ iSup_le fun t ↦
      iSup_le fun ht ↦ iSup_le fun x ↦ ?_
  · rw [key a w t ht x]
    exact le_iSup_of_le (i := a) (le_iSup_of_le (i := w) (le_iSup_of_le (i := haw)
      (le_iSup_of_le (i := t) (le_iSup_of_le (i := ht) (le_iSup_of_le (i := x) le_rfl)))))
  · rw [← key a w t ht x]
    exact le_iSup_of_le (i := a) (le_iSup_of_le (i := w) (le_iSup_of_le (i := haw)
      (le_iSup_of_le (i := t) (le_iSup_of_le (i := ht) (le_iSup_of_le (i := x) le_rfl)))))

/-- A function that vanishes before `tin` has mixed partial derivatives that vanish there. -/
theorem lem_5_8_bound_mixedPartial_of_lt {tin : ℝ} {g : ℝ → R2 → ℝ}
    (h : ∀ t < tin, g t = fun _ ↦ 0) (a : ℕ) (w : List (Fin 2)) :
    ∀ t < tin, ∀ x : R2, Planar.mixedPartial a w g t x = 0 := by
  induction a with
  | zero =>
    intro t ht x
    simp [Planar.mixedPartial, h t ht, show iteratedPartialDeriv w (fun _ : R2 ↦ (0 : ℝ)) = fun _ ↦
        0 from Cm24_iterPartial_zero w]
  | succ a ih =>
    intro t ht x
    unfold Planar.mixedPartial
    rw [Function.iterate_succ_apply']
    change derivWithin (fun τ ↦
        (BoussinesqBlowup.pdt^[a]) (fun t y ↦ iteratedPartialDeriv w (g t) y)
      τ x) (Ici 0) t = 0
    have hev : (fun τ ↦ (BoussinesqBlowup.pdt^[a]) (fun t y ↦ iteratedPartialDeriv w (g t) y) τ x)
        =ᶠ[𝓝[Ici 0] t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with τ hτ
      exact ih τ hτ x
    rw [hev.derivWithin_eq (ih t ht x)]
    simp

/-- For a function that vanishes before `tin`, a bound on its norm over `[tin, T)` bounds its norm
over `[0, T)`. -/
theorem lem_5_8_bound_cnormST_Ico_le_of_vanish {tin T : ℝ} {g : ℝ → R2 → ℝ}
    (h : ∀ t < tin, g t = fun _ ↦ 0) (n : ℕ) {c : ℝ≥0∞}
    (hbd : Planar.cnormST (Ico tin T) n g ≤ c) :
    Planar.cnormST (Ico 0 T) n g ≤ c := by
  unfold Planar.cnormST at hbd ⊢
  refine iSup_le fun a ↦ iSup_le fun w ↦ iSup_le fun haw ↦ iSup_le fun t ↦
    iSup_le fun ht ↦ iSup_le fun x ↦ ?_
  rcases lt_or_ge t tin with h1 | h1
  · rw [lem_5_8_bound_mixedPartial_of_lt h a w t h1 x]
    simp
  · refine le_trans ?_ hbd
    refine le_iSup_of_le (i := a) (le_iSup_of_le (i := w) (le_iSup_of_le (i := haw) ?_))
    refine le_iSup_of_le (i := t) (le_iSup_of_le (i := (⟨h1, ht.2⟩ : t ∈ Ico tin T)) ?_)
    exact le_iSup (fun y : R2 ↦ ((‖Planar.mixedPartial a w g t y‖₊ : NNReal) : ℝ≥0∞)) x

/-- Mixed partial derivatives are additive on smooth functions. -/
private theorem lem_5_8_bound_mixedPartial_add {V : Set ℝ} (hV : IsOpen V) {g₁ g₂ : ℝ → R2 → ℝ}
    (hg₁ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₁ z.1 z.2) (V ×ˢ (univ : Set R2)))
    (hg₂ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₂ z.1 z.2) (V ×ˢ (univ : Set R2)))
    (a : ℕ) (w : List (Fin 2)) {t : ℝ} (ht : t ∈ V) (x : R2) :
    Planar.mixedPartial a w (fun t x ↦ g₁ t x + g₂ t x) t x
      = Planar.mixedPartial a w g₁ t x + Planar.mixedPartial a w g₂ t x := by
  have hg : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₁ z.1 z.2 + g₂ z.1 z.2) (V ×ˢ (univ : Set R2)) :=
    hg₁.add hg₂
  have hx : ∀ s ∈ V, iteratedPartialDeriv w (fun y ↦ g₁ s y + g₂ s y)
      = fun y ↦ iteratedPartialDeriv w (g₁ s) y + iteratedPartialDeriv w (g₂ s) y := by
    intro s hs
    have h1 : ContDiff ℝ (w.length : ℕ) (g₁ s) :=
      (lem_5_8_bound_xslice_contDiff hg₁ hs).of_le (by exact_mod_cast le_top)
    have h2 : ContDiff ℝ (w.length : ℕ) (g₂ s) :=
      (lem_5_8_bound_xslice_contDiff hg₂ hs).of_le (by exact_mod_cast le_top)
    exact BoussinesqBlowup.Analysis.iterPartial_add h1 h2 w le_rfl
  rcases lt_or_ge t 0 with h0 | h0
  · rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      simp [Planar.mixedPartial, hx t ht]
    · rw [lem_5_8_bound_mixedPartial_of_neg ha, lem_5_8_bound_mixedPartial_of_neg ha,
        lem_5_8_bound_mixedPartial_of_neg ha, add_zero] <;> assumption
  · have hs₁ : ∀ y : R2, ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv w (g₁ s) y) V :=
      fun y s hs ↦ (lem_5_8_bound_slice_contDiffAt hV hg₁ w y hs).contDiffWithinAt
    have hs₂ : ∀ y : R2, ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv w (g₂ s) y) V :=
      fun y s hs ↦ (lem_5_8_bound_slice_contDiffAt hV hg₂ w y hs).contDiffWithinAt
    have hs : ∀ y : R2, ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv w (fun y ↦ g₁ s y + g₂ s y) y)
        V := fun y s hs ↦ (lem_5_8_bound_slice_contDiffAt hV hg w y hs).contDiffWithinAt
    have e : ∀ (g : ℝ → R2 → ℝ), Planar.mixedPartial a w g t x
        = (BoussinesqBlowup.pdt^[a]) (fun s y ↦ iteratedPartialDeriv w (g s) y) t x := by
      intro g; simp [Planar.mixedPartial]
    rw [e, e, e, lem_5_8_bound_iterate_pdt_eq hV hs a t ht h0 x,
      lem_5_8_bound_iterate_pdt_eq hV hs₁ a t ht h0 x,
      lem_5_8_bound_iterate_pdt_eq hV hs₂ a t ht h0 x]
    have hev : (fun s ↦ iteratedPartialDeriv w (fun y ↦ g₁ s y + g₂ s y) x)
        =ᶠ[𝓝 t] fun s ↦ iteratedPartialDeriv w (g₁ s) x + iteratedPartialDeriv w (g₂ s) x := by
      filter_upwards [hV.mem_nhds ht] with s hs'
      exact congrFun (hx s hs') x
    rw [hev.iteratedDeriv_eq a]
    exact iteratedDeriv_fun_add
      ((lem_5_8_bound_slice_contDiffAt hV hg₁ w x ht).of_le (by exact_mod_cast le_top))
      ((lem_5_8_bound_slice_contDiffAt hV hg₂ w x ht).of_le (by exact_mod_cast le_top))

/-- The space-time `C^n` norm is subadditive on smooth functions. -/
theorem lem_5_8_bound_cnormST_add_le {V S : Set ℝ} (hV : IsOpen V) (hSV : S ⊆ V)
    {g₁ g₂ : ℝ → R2 → ℝ}
    (hg₁ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₁ z.1 z.2) (V ×ˢ (univ : Set R2)))
    (hg₂ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g₂ z.1 z.2) (V ×ˢ (univ : Set R2))) (n : ℕ) :
    Planar.cnormST S n (fun t x ↦ g₁ t x + g₂ t x)
      ≤ Planar.cnormST S n g₁ + Planar.cnormST S n g₂ := by
  unfold Planar.cnormST
  refine iSup_le fun a ↦ iSup_le fun w ↦ iSup_le fun haw ↦ iSup_le fun t ↦
    iSup_le fun ht ↦ iSup_le fun x ↦ ?_
  rw [lem_5_8_bound_mixedPartial_add hV hg₁ hg₂ a w (hSV ht) x]
  refine (ENNReal.coe_le_coe.2 (nnnorm_add_le _ _)).trans ?_
  rw [ENNReal.coe_add]
  refine add_le_add ?_ ?_
  · exact le_iSup_of_le (i := a) (le_iSup_of_le (i := w) (le_iSup_of_le (i := haw)
      (le_iSup_of_le (i := t) (le_iSup_of_le (i := ht)
        (le_iSup (fun y : R2 ↦ ((‖Planar.mixedPartial a w g₁ t y‖₊ : NNReal) : ℝ≥0∞)) x)))))
  · exact le_iSup_of_le (i := a) (le_iSup_of_le (i := w) (le_iSup_of_le (i := haw)
      (le_iSup_of_le (i := t) (le_iSup_of_le (i := ht)
        (le_iSup (fun y : R2 ↦ ((‖Planar.mixedPartial a w g₂ t y‖₊ : NNReal) : ℝ≥0∞)) x)))))

end AffineCore.Construction.Cascade.SpaceTimeNormFacts
