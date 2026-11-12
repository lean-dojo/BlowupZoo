/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.Levels

/-!
# The cascade levels solve their forced systems

Each framework cascade level `m + 1` is the time cut off of Duhamel's integral of its forcing
(`level_succ_eq_duhamel`). Under the three leaves the forcing is a regular `Forcing`, so Duhamel's
integral solves `∂_t y = A y + f` (`prop_5_7_ii_solves`) and vanishes before planting. This gives
the time derivative of every level on the slab (`level_succ_hasDerivAt`) and its vanishing
before planting, facts used for Proposition 5.7 (ii).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade
namespace LevelStructureFacts

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The cascade level `m + 1` is the time cut off of Duhamel's integral of the forcing of the levels
below it. -/
theorem level_succ_eq_duhamel (C : LevelData) (F : ℕ → Pair) (hF : C.IsCascade F) (m : ℕ) :
    F (m + 1) = (cutT C.D (comp 0 (duh C.D C.R (C.forcing (trunc F (m + 1)) (m + 1)))),
      cutT C.D (comp 1 (duh C.D C.R (C.forcing (trunc F (m + 1)) (m + 1))))) :=
  hF.succ m

/-- The forcing of level `m + 1` is a regular `Forcing` when `2(m + 1) + 1 ≤ rstar`. -/
private theorem prop_5_7_ii_forcing (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega)
    (F : ℕ → Pair) (hF : C.IsCascade F) (m : ℕ) (hm : 2 * (m + 1) + 1 ≤ C.rstar) :
    Forcing C.D (C.forcing (trunc F (m + 1)) (m + 1)) := by
  have hI : C.Inv (trunc F (m + 1)) (m + 1) := C.inv_trunc (C.inv_all hZ hθ hω hF) (m + 1) (m + 1)
  have hIZ : C.InvZ (trunc F (m + 1)) (m + 1) := C.invZ_of_inv hZ hI
  have hwt : ∀ t ∈ C.D.I, 0 ≤ C.S.wt t := fun t ht ↦ C.D.wt_nonneg ht
  obtain ⟨hT, -⟩ := hθ (trunc F (m + 1)) (m + 1) (Nat.succ_pos m) hI hIZ
  obtain ⟨hO, -⟩ := hω (trunc F (m + 1)) (m + 1) (Nat.succ_pos m) hI hIZ
  have hT0 := hT 0 (by omega)
  have hO0 := hO 0 (by omega)
  have f1 := (hT0.Pne hwt (mul_nonneg (C.cth_nonneg 0) (C.ampS_nonneg _ _))).toYMem.neg
  have h2 := (hO0.Pne hwt (mul_nonneg (C.com_nonneg 0) (C.ampS_nonneg _ _))).toYMem.sAnti
  have f2 := h2.toYMem.neg
  exact ⟨contDiffOn_pairOf f1.smooth f2.smooth,
    fun x hx ↦ by simp [LevelGeom.forcing, pairOf, f1.vanish x hx, f2.vanish x hx]⟩

/-- Duhamel's integral of the forcing of level `m + 1` has time derivative `A y + f` at every time
of the time domain. -/
private theorem prop_5_7_ii_solves (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega)
    (F : ℕ → Pair) (hF : C.IsCascade F) (m : ℕ) (hm : 2 * (m + 1) + 1 ≤ C.rstar)
    (q : ℝ × R2) (t : ℝ) (ht : t ∈ C.D.cdom) :
    HasDerivAt (fun t' ↦ duh C.D C.R (C.forcing (trunc F (m + 1)) (m + 1)) (t', q))
      (C.Acoef t (duh C.D C.R (C.forcing (trunc F (m + 1)) (m + 1)) (t, q))
        + C.forcing (trunc F (m + 1)) (m + 1) (t, q)) t :=
  duh_hasDerivAt C.prop (prop_5_7_ii_forcing C hZ hθ hω F hF m hm) q ht

/-- Each component of Duhamel's integral of the forcing vanishes up to the planting time. -/
private theorem prop_5_7_ii_duh_vanish_early (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (m : ℕ)
    (hm : 2 * (m + 1) + 1 ≤ C.rstar) (i : Fin 2) (x : P3) (hx : x.1 ≤ C.D.tin) :
    comp i (duh C.D C.R (C.forcing (trunc F (m + 1)) (m + 1))) x = 0 := by
  change duh C.D C.R (C.forcing (trunc F (m + 1)) (m + 1)) x i = 0
  rw [duh_eq_zero_of_le (prop_5_7_ii_forcing C hZ hθ hω F hF m hm) hx]
  simp

/-- Each cascade level `n` with `2n + 1 ≤ rstar` vanishes up to the planting time. -/
theorem level_eq_zero_of_le_tin (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (n : ℕ) (hn : 2 * n + 1 ≤ C.rstar)
    (x : P3) (hx : x.1 ≤ C.D.tin) : (F n).1 x = 0 ∧ (F n).2 x = 0 :=
  ⟨((C.levelOK_all hZ hθ hω hF n).memV 0 (by omega)).vanish x hx,
    ((C.levelOK_all hZ hθ hω hF n).memW 0 (by omega)).vanish x hx⟩

/-- A pair function is rebuilt from its two components. -/
private theorem prop_5_7_ii_pairOf_comp (G : P3 → R2) (x : P3) :
    pairOf (comp 0 G) (comp 1 G) x = G x := by
  ext i
  fin_cases i
  · simp [pairOf_apply_zero, comp]
  · simp [pairOf_apply_one, comp]

/-- On the slab, the cascade level `m + 1` has time derivative `A y + f`, with `f` its forcing. -/
theorem level_succ_hasDerivAt (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (m : ℕ)
    (hm : 2 * (m + 1) + 1 ≤ C.rstar) (x : P3) (hx : x ∈ C.D.slab) :
    HasDerivAt (fun t' ↦ pairOf (F (m + 1)).1 (F (m + 1)).2 (t', x.2))
      (C.Acoef x.1 (pairOf (F (m + 1)).1 (F (m + 1)).2 x)
        + C.forcing (trunc F (m + 1)) (m + 1) x) x.1 := by
  have hd := prop_5_7_ii_solves C hZ hθ hω F hF m hm x.2 x.1 hx
  have hv0 := prop_5_7_ii_duh_vanish_early C hZ hθ hω F hF m hm 0
  have hv1 := prop_5_7_ii_duh_vanish_early C hZ hθ hω F hF m hm 1
  have heq : ∀ t' : ℝ, t' < C.D.Tstar → pairOf (F (m + 1)).1 (F (m + 1)).2 (t', x.2)
      = duh C.D C.R (C.forcing (trunc F (m + 1)) (m + 1)) (t', x.2) := by
    intro t' ht'
    rw [level_succ_eq_duhamel C F hF m]
    change pairOf (cutT C.D _) (cutT C.D _) (t', x.2) = _
    rw [← prop_5_7_ii_pairOf_comp (duh C.D C.R (C.forcing (trunc F (m + 1)) (m + 1))) (t', x.2)]
    simp only [pairOf, cutT_of_lt _ hv0 (show ((t', x.2) : P3).1 < C.D.Tstar from ht'),
      cutT_of_lt _ hv1 (show ((t', x.2) : P3).1 < C.D.Tstar from ht')]
  have hev : (fun t' ↦ pairOf (F (m + 1)).1 (F (m + 1)).2 (t', x.2))
      =ᶠ[𝓝 x.1] fun t' ↦ duh C.D C.R (C.forcing (trunc F (m + 1)) (m + 1)) (t', x.2) := by
    filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hx.2] with t' ht'
    exact heq t' ht'
  rw [heq x.1 hx.2]
  exact hd.congr_of_eventuallyEq hev

end LevelStructureFacts
end AffineCore.Construction.Cascade
