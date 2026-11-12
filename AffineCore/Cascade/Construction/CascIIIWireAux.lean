/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.ForceBound

public import AffineCore.Cascade.Construction.Lem58BoundAux

/-!
# Norms of lifted sums

The space-time `C^n` norm of the lift of a finite sum of smooth pieces that vanish before planting
is at most the sum of the bounds of the pieces, on the window (`casc_iii_cnormST_pieces_I`) and on
`[0, T*)` (`casc_iii_cnormST_pieces`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology ENNReal
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.CascIIIWireAux

open AffineCore.Framework.Cascade AffineCore.CascadeClasses
    AffineCore.Construction.Cascade.SpaceTimeNormFacts
open PDE

/-- On the window, the norm of the lift of `∑ P_i` is at most `∑ c_i` when each lifted piece has
norm at most `c_i`. -/
private theorem casc_iii_cnormST_pieces_I {D : Frame} {N : ℝ} {ζ : ℝ → R2} {Mi : ℝ → (R2 →L[ℝ] R2)}
    (hz : ContDiffOn ℝ ∞ ζ D.cdom) (hM : ContDiffOn ℝ ∞ Mi D.cdom) {ι : Type*} (s : Finset ι)
    {P : ι → P3 → ℝ} (hP : ∀ i ∈ s, ContDiffOn ℝ ∞ (P i) D.slab)
    (hvan : ∀ i ∈ s, ∀ z : P3, z.1 ≤ D.tin → P i z = 0) {n : ℕ} {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hb : ∀ i ∈ s, Planar.cnormST D.I n (fun t x ↦ natural N ζ Mi (P i) (t, x))
      ≤ ENNReal.ofReal (c i)) :
    Planar.cnormST D.I n (fun t x ↦ natural N ζ Mi (fun z ↦ ∑ i ∈ s, P i z) (t, x))
      ≤ ENNReal.ofReal (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, ENNReal.ofReal_zero, nonpos_iff_eq_zero]
    unfold Planar.cnormST
    refine le_antisymm (iSup_le fun a ↦ iSup_le fun w ↦ iSup_le fun _ ↦ iSup_le fun t ↦
      iSup_le fun _ ↦ iSup_le fun x ↦ ?_) bot_le
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      simp [Planar.mixedPartial, natural, show iteratedPartialDeriv w (fun _ : R2 ↦ (0 : ℝ)) =
          fun _ ↦ 0 from Cm24_iterPartial_zero w]
    · have : ∀ t', Planar.mixedPartial a w (fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ)) t' x = 0 := by
        intro t'
        rcases lt_or_ge t' 0 with h | _
        · exact lem_5_8_bound_mixedPartial_of_neg ha w _ h x
        · exact lem_5_8_bound_mixedPartial_of_lt (tin := t' + 1) (fun _ _ ↦ rfl) a w t'
            (by linarith) x
      simp [natural, this t]
  | insert i s hi ih =>
    have hPi := hP i (Finset.mem_insert_self i s)
    have hvi := hvan i (Finset.mem_insert_self i s)
    have hPs : ∀ j ∈ s, ContDiffOn ℝ ∞ (P j) D.slab :=
      fun j hj ↦ hP j (Finset.mem_insert_of_mem hj)
    have hvs : ∀ j ∈ s, ∀ z : P3, z.1 ≤ D.tin → P j z = 0 :=
      fun j hj ↦ hvan j (Finset.mem_insert_of_mem hj)
    have hsm_i := natural_contDiffOn_Iio hz hM hPi hvi (N := N)
    have hsm_s := natural_contDiffOn_Iio hz hM (ContDiffOn.sum (fun j hj ↦ hPs j hj))
      (fun z hz' ↦ Finset.sum_eq_zero (fun j hj ↦ hvs j hj z hz')) (N := N)
    have hsub := lem_5_8_bound_cnormST_add_le isOpen_Iio (fun t (ht : t ∈ D.I) ↦ ht.2)
      (g₁ := fun t x ↦ natural N ζ Mi (P i) (t, x))
      (g₂ := fun t x ↦ natural N ζ Mi (fun z ↦ ∑ j ∈ s, P j z) (t, x))
      (by simpa using hsm_i) (by simpa using hsm_s) n
    have e : (fun t x ↦ natural N ζ Mi (fun z ↦ ∑ j ∈ insert i s, P j z) (t, x))
        = fun t x ↦ natural N ζ Mi (P i) (t, x)
          + natural N ζ Mi (fun z ↦ ∑ j ∈ s, P j z) (t, x) := by
      funext t x
      change (∑ j ∈ insert i s, P j (t, _, _)) = P i (t, _, _) + ∑ j ∈ s, P j (t, _, _)
      exact Finset.sum_insert hi
    rw [e, Finset.sum_insert hi, ENNReal.ofReal_add (hc i (Finset.mem_insert_self i s))
      (Finset.sum_nonneg (fun j hj ↦ hc j (Finset.mem_insert_of_mem hj)))]
    exact hsub.trans (add_le_add (hb i (Finset.mem_insert_self i s))
      (ih hPs hvs (fun j hj ↦ hc j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))))

/-- On `[0, T*)`, the norm of the lift of `∑ P_i` is at most `∑ c_i`, the pieces vanishing before
planting. -/
theorem casc_iii_cnormST_pieces {D : Frame} {N : ℝ} {ζ : ℝ → R2} {Mi : ℝ → (R2 →L[ℝ] R2)}
    (hz : ContDiffOn ℝ ∞ ζ D.cdom) (hM : ContDiffOn ℝ ∞ Mi D.cdom) {ι : Type*} (s : Finset ι)
    {P : ι → P3 → ℝ} (hP : ∀ i ∈ s, ContDiffOn ℝ ∞ (P i) D.slab)
    (hvan : ∀ i ∈ s, ∀ z : P3, z.1 ≤ D.tin → P i z = 0) {n : ℕ} {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hb : ∀ i ∈ s, Planar.cnormST D.I n (fun t x ↦ natural N ζ Mi (P i) (t, x))
      ≤ ENNReal.ofReal (c i)) :
    Planar.cnormST (Ico 0 D.Tstar) n (fun t x ↦ natural N ζ Mi (fun z ↦ ∑ i ∈ s, P i z) (t, x))
      ≤ ENNReal.ofReal (∑ i ∈ s, c i) := by
  have hvan' : ∀ t < D.tin, (fun x ↦ natural N ζ Mi (fun z ↦ ∑ i ∈ s, P i z) (t, x))
      = fun _ ↦ 0 := by
    intro t ht; funext x
    change (∑ i ∈ s, P i (t, _, _)) = 0
    exact Finset.sum_eq_zero (fun i hi ↦ hvan i hi _ ht.le)
  exact lem_5_8_bound_cnormST_Ico_le_of_vanish hvan' n
    (casc_iii_cnormST_pieces_I hz hM s hP hvan hc hb)

end AffineCore.Construction.Cascade.CascIIIWireAux
