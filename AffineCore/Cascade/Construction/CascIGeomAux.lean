/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Composition
import AffineCore.Cascade.Framework.Periodic
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The geometric part of the cascade lemma

The geometric part `cascadeLemma_i_geom` asks that the tube lies in the ball of radius `1/4` and
that the supports of the layer temperature and stream function lie in that ball. Both fields are
lifts of sums of levels, so they vanish outside the tube when the levels vanish for `|a| > ℓ`, and
their supports lie in any closed set that contains the tube (`cascI_geom_supports_closedBall`).
-/

public section

noncomputable section
open Set

namespace AffineCore.Construction.Cascade.CascIGeomAux

open BoussinesqBlowup AffineCore.Cascade AffineCore.TwoScale
open AffineCore.CascadeClasses (dd dirA natural dperp Js brA)

/-- A function that vanishes outside a closed set has its support inside it. -/
private theorem cascI_geom_tsupport_subset {α β : Type} [TopologicalSpace α] [Zero β] {g : α → β}
    {C : Set α} (hC : IsClosed C) (hg : ∀ x, x ∉ C → g x = 0) : tsupport g ⊆ C :=
  closure_minimal (fun x hx ↦ by_contra fun hxC ↦ hx (hg x hxC)) hC

/-- The zero function has empty support. -/
private theorem cascI_geom_tsupport_subset_of_eq_zero {α β : Type} [TopologicalSpace α] [Zero β]
    {g : α → β} (hg : ∀ x, g x = 0) (C : Set α) : tsupport g ⊆ C := by
  have : g = 0 := funext hg
  rw [this, tsupport_zero]
  exact empty_subset C

/-- `x` is outside the tube exactly when `|Minv x| > ℓ`. -/
private theorem cascI_geom_not_mem_tube {Minv : Mat2} {ℓ : ℝ} {x : R2} :
    x ∉ tube Minv ℓ ↔ ℓ < ‖Minv x‖ := by
  simp [tube, not_le]

/-- The lift of a function that vanishes for `|a| > ℓ` at time `t` vanishes outside the tube. -/
private theorem cascI_geom_natural_eq_zero {N : ℝ} {ζ : ℝ → R2} {Minv : ℝ → Mat2}
    {Φ : ℝ × ℝ × R2 → ℝ} {ℓ t : ℝ} (hΦ : ∀ (s : ℝ) (a : R2), ℓ < ‖a‖ → Φ (t, s, a) = 0)
    {x : R2} (hx : x ∉ tube (Minv t) ℓ) : natural N ζ Minv Φ (t, x) = 0 :=
  hΦ _ _ (cascI_geom_not_mem_tube.1 hx)

/-- The support of such a lift lies in any closed set that contains the tube. -/
private theorem cascI_geom_tsupport_natural_subset {N : ℝ} {ζ : ℝ → R2} {Minv : ℝ → Mat2}
    {Φ : ℝ × ℝ × R2 → ℝ} {ℓ t : ℝ} {C : Set R2} (hC : IsClosed C) (htube : tube (Minv t) ℓ ⊆ C)
    (hΦ : ∀ (s : ℝ) (a : R2), ℓ < ‖a‖ → Φ (t, s, a) = 0) :
    tsupport (fun x ↦ natural N ζ Minv Φ (t, x)) ⊆ C :=
  cascI_geom_tsupport_subset hC
    (fun _ hx ↦ cascI_geom_natural_eq_zero hΦ (fun h ↦ hx (htube h)))

/-- A sum of levels that all vanish at a point vanishes there. -/
private theorem cascI_geom_sumUpTo_eq_zero {J : ℕ} {V : ℕ → ℝ × ℝ × R2 → ℝ} {z : ℝ × ℝ × R2}
    (h : ∀ n, n ≤ J → V n z = 0) : Fields.sumUpTo J V z = 0 :=
  Finset.sum_eq_zero (fun n hn ↦ h n (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)))

/-- A sum of levels that vanish for `|a| > ℓ` vanishes there. -/
private theorem cascI_geom_sumUpTo_eq_zero_of_levels {J : ℕ} {V : ℕ → ℝ × ℝ × R2 → ℝ} {ℓ t : ℝ}
    (h : ∀ n, n ≤ J → ∀ (s : ℝ) (a : R2), ℓ < ‖a‖ → V n (t, s, a) = 0) :
    ∀ (s : ℝ) (a : R2), ℓ < ‖a‖ → Fields.sumUpTo J V (t, s, a) = 0 :=
  fun s a ha ↦ cascI_geom_sumUpTo_eq_zero (fun n hn ↦ h n hn s a ha)

/-- The stream function vanishes at `(t, s, a)` when its argument vanishes on the whole `s` line. -/
private theorem cascI_geom_Psi_eq_zero (L : LayerCoeffs) {X : CascadeClasses.P3 → ℝ} {t : ℝ}
    {a : R2} (hX : ∀ s : ℝ, X (t, s, a) = 0) (s : ℝ) : Psi L X (t, s, a) = 0 := by
  have h : CascadeClasses.sAnti X (t, s, a) = 0 :=
    CascadeClasses.sAnti_eq_zero_of (fun σ ↦ hX σ)
  simp [Psi, h]

/-- The stream function of a level vanishes for `|a| > ℓ` when its vorticity does. -/
private theorem cascI_geom_PsiLv_eq_zero_of_lvW (L : LayerCoeffs) (Y : ℕ → LevelPair) {n : ℕ}
    {ℓ t : ℝ} (hW : ∀ (s : ℝ) (a : R2), ℓ < ‖a‖ → lvW Y n (t, s, a) = 0) :
    ∀ (s : ℝ) (a : R2), ℓ < ‖a‖ → PsiLv L Y n (t, s, a) = 0 :=
  fun s a ha ↦ cascI_geom_Psi_eq_zero L (fun σ ↦ hW σ a ha) s

/-- The stream function of a level vanishes at time `t` when its vorticity does. -/
private theorem cascI_geom_PsiLv_eq_zero_of_lvW_zero (L : LayerCoeffs) (Y : ℕ → LevelPair) {n : ℕ}
    {t : ℝ} (hW : ∀ (s : ℝ) (a : R2), lvW Y n (t, s, a) = 0) :
    ∀ (s : ℝ) (a : R2), PsiLv L Y n (t, s, a) = 0 :=
  fun s a ↦ cascI_geom_Psi_eq_zero L (fun σ ↦ hW σ a) s

/-- The layer temperature at time `t` is the lift of the summed level temperatures. -/
private theorem cascI_geom_layerTheta_eq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (Y : ℕ → LevelPair) (t : ℝ) :
    layerTheta P N1 k S m Y t
      = fun x ↦ natural (N P N1 m) (S.zeta m) (S.Minv m) (Fields.sumUpTo (J k m) (lvV Y)) (t, x) :=
  rfl

/-- The layer stream function at time `t` is the lift of the summed level stream functions. -/
private theorem cascI_geom_layerPsi_eq (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) (L : LayerCoeffs) (Y : ℕ → LevelPair) (t : ℝ) :
    layerPsi P N1 k S m L Y t
      = fun x ↦ natural (N P N1 m) (S.zeta m) (S.Minv m) (Fields.sumUpTo (J k m) (PsiLv L Y))
          (t, x) :=
  rfl

/-- The support of the layer temperature lies in any closed set containing the tube, when the level
temperatures vanish for `|a| > ℓ`. -/
private theorem cascI_geom_layerTheta_tsupport (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (Y : ℕ → LevelPair) {t : ℝ} {C : Set R2} (hC : IsClosed C)
    (htube : tube (S.Minv m t) (ell P N1 m) ⊆ C)
    (hV : ∀ n, n ≤ J k m → ∀ (s : ℝ) (a : R2), ell P N1 m < ‖a‖ → lvV Y n (t, s, a) = 0) :
    tsupport (layerTheta P N1 k S m Y t) ⊆ C := by
  rw [cascI_geom_layerTheta_eq]
  exact cascI_geom_tsupport_natural_subset hC htube (cascI_geom_sumUpTo_eq_zero_of_levels hV)

/-- The support of the layer stream function lies in any closed set containing the tube, when the
level vorticities vanish for `|a| > ℓ`. -/
private theorem cascI_geom_layerPsi_tsupport (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (L : LayerCoeffs) (Y : ℕ → LevelPair) {t : ℝ} {C : Set R2}
    (hC : IsClosed C) (htube : tube (S.Minv m t) (ell P N1 m) ⊆ C)
    (hW : ∀ n, n ≤ J k m → ∀ (s : ℝ) (a : R2), ell P N1 m < ‖a‖ → lvW Y n (t, s, a) = 0) :
    tsupport (layerPsi P N1 k S m L Y t) ⊆ C := by
  rw [cascI_geom_layerPsi_eq]
  exact cascI_geom_tsupport_natural_subset hC htube (cascI_geom_sumUpTo_eq_zero_of_levels
    (fun n hn ↦ cascI_geom_PsiLv_eq_zero_of_lvW L Y (hW n hn)))

/-- The layer temperature has empty support at a time where all level temperatures vanish. -/
private theorem cascI_geom_layerTheta_tsupport_of_zero (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (Y : ℕ → LevelPair) {t : ℝ}
    (hV : ∀ n, n ≤ J k m → ∀ (s : ℝ) (a : R2), lvV Y n (t, s, a) = 0) (C : Set R2) :
    tsupport (layerTheta P N1 k S m Y t) ⊆ C := by
  rw [cascI_geom_layerTheta_eq]
  exact cascI_geom_tsupport_subset_of_eq_zero
    (fun x ↦ cascI_geom_sumUpTo_eq_zero (fun n hn ↦ hV n hn _ _)) C

/-- The layer stream function has empty support at a time where all level vorticities vanish. -/
private theorem cascI_geom_layerPsi_tsupport_of_zero (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (L : LayerCoeffs) (Y : ℕ → LevelPair) {t : ℝ}
    (hW : ∀ n, n ≤ J k m → ∀ (s : ℝ) (a : R2), lvW Y n (t, s, a) = 0) (C : Set R2) :
    tsupport (layerPsi P N1 k S m L Y t) ⊆ C := by
  rw [cascI_geom_layerPsi_eq]
  exact cascI_geom_tsupport_subset_of_eq_zero
    (fun x ↦ cascI_geom_sumUpTo_eq_zero
      (fun n hn ↦ cascI_geom_PsiLv_eq_zero_of_lvW_zero L Y (hW n hn) _ _)) C

/-- If the tube lies in the ball of radius `1/4` and the levels vanish for `|a| > ℓ`, the supports
of the layer temperature and stream function lie in that ball. -/
theorem cascI_geom_supports_closedBall (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (L : LayerCoeffs) (Y : ℕ → LevelPair) {t : ℝ}
    (htube : tube (S.Minv m t) (ell P N1 m) ⊆ Metric.closedBall (0 : R2) (1 / 4))
    (hV : ∀ n, n ≤ J k m → ∀ (s : ℝ) (a : R2), ell P N1 m < ‖a‖ → lvV Y n (t, s, a) = 0)
    (hW : ∀ n, n ≤ J k m → ∀ (s : ℝ) (a : R2), ell P N1 m < ‖a‖ → lvW Y n (t, s, a) = 0) :
    tsupport (layerTheta P N1 k S m Y t) ⊆ Metric.closedBall (0 : R2) (1 / 4)
      ∧ tsupport (layerPsi P N1 k S m L Y t) ⊆ Metric.closedBall (0 : R2) (1 / 4) :=
  ⟨cascI_geom_layerTheta_tsupport P N1 k S m Y Metric.isClosed_closedBall htube hV,
    cascI_geom_layerPsi_tsupport P N1 k S m L Y Metric.isClosed_closedBall htube hW⟩

/-- At a time where all levels vanish, both supports lie in the ball of radius `1/4`. -/
theorem cascI_geom_supports_closedBall_of_zero (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (L : LayerCoeffs) (Y : ℕ → LevelPair) {t : ℝ}
    (hV : ∀ n, n ≤ J k m → ∀ (s : ℝ) (a : R2), lvV Y n (t, s, a) = 0)
    (hW : ∀ n, n ≤ J k m → ∀ (s : ℝ) (a : R2), lvW Y n (t, s, a) = 0) :
    tsupport (layerTheta P N1 k S m Y t) ⊆ Metric.closedBall (0 : R2) (1 / 4)
      ∧ tsupport (layerPsi P N1 k S m L Y t) ⊆ Metric.closedBall (0 : R2) (1 / 4) :=
  ⟨cascI_geom_layerTheta_tsupport_of_zero P N1 k S m Y hV _,
    cascI_geom_layerPsi_tsupport_of_zero P N1 k S m L Y hW _⟩

end AffineCore.Construction.Cascade.CascIGeomAux
