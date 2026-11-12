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
# Means, flat core and planting time for the cascade levels

Facts of Proposition 5.7 (ii) for the levels of framework level data with the three leaves: each
level and its stream function has zero `s` mean on the slab, the levels from one on and their stream
functions vanish on the flat core, level zero and every level do not depend on `a` on the flat core,
and all iterated derivatives of the levels and their stream functions vanish up to the planting
time.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade
namespace LevelStructureFacts

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- Each cascade level `n` with `2n + 1 ≤ rstar` has temperature and vorticity of zero `s` mean on
the slab. -/
theorem smean_level_eq_zero (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (n : ℕ) (hn : 2 * n + 1 ≤ C.rstar)
    (x : P3) (hx : x ∈ C.D.slab) : smean (F n).1 x = 0 ∧ smean (F n).2 x = 0 :=
  ⟨((C.levelOK_all hZ hθ hω hF n).memV 0 (by omega)).mean_zero x hx,
    ((C.levelOK_all hZ hθ hω hF n).memW 0 (by omega)).mean_zero x hx⟩

/-- The stream function of the vorticity of level `n` lies in `Y0Mem` with amplitude
`π / 2 · 2^r kap ampV n r / (N σ)`, when `kinv` lies in the time class with amplitude `kap`. -/
private theorem prop_5_7_ii_psi_mem (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega)
    (F : ℕ → Pair) (hF : C.IsCascade F) (kinv : ℝ → ℝ) (kap : ℝ) (r n : ℕ)
    (hk : TMem C.D (fun _ ↦ 1) kap r kinv) (hkap : 0 ≤ kap) (hn : r + 2 * n + 1 ≤ C.rstar) :
    Y0Mem C.D C.S.wt (π / 2 * 2 ^ r * kap * C.ampV n r / (C.S.N * C.S.sigma)) r
      (C.Psi kinv (F n).2) :=
  C.psi_mem hk hkap ((C.levelOK_all hZ hθ hω hF n).memW r hn)

/-- The stream function of each level has zero `s` mean on the slab. -/
theorem smean_psi_eq_zero (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (kinv : ℝ → ℝ) (kap : ℝ) (r n : ℕ)
    (hk : TMem C.D (fun _ ↦ 1) kap r kinv) (hkap : 0 ≤ kap) (hn : r + 2 * n + 1 ≤ C.rstar)
    (x : P3) (hx : x ∈ C.D.slab) : smean (C.Psi kinv (F n).2) x = 0 :=
  (prop_5_7_ii_psi_mem C hZ hθ hω F hF kinv kap r n hk hkap hn).mean_zero x hx

/-- Each cascade level `n ≥ 1` vanishes on the flat core. -/
theorem flatCore_level (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (n : ℕ) (hn1 : 1 ≤ n)
    (hn : 2 * n + 1 ≤ C.rstar) : FlatCore C.D (F n).1 ∧ FlatCore C.D (F n).2 :=
  ⟨(C.levelOK_all hZ hθ hω hF n).flatV hn1 hn, (C.levelOK_all hZ hθ hω hF n).flatW hn1 hn⟩

/-- The stream function of each cascade level `n ≥ 1` vanishes on the flat core. -/
theorem flatCore_psi (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (kinv : ℝ → ℝ) (n : ℕ) (hn1 : 1 ≤ n)
    (hn : 2 * n + 1 ≤ C.rstar) : FlatCore C.D (C.Psi kinv (F n).2) :=
  ((flatCore_level C hZ hθ hω F hF n hn1 hn).2.sAnti.mul_right
    (fun x : P3 ↦ kinv x.1)).const_mul ((C.S.N * C.S.sigma)⁻¹)

/-- The slow derivatives of the stream function of each level vanish on the flat core. -/
private theorem prop_5_7_ii_core_dd_psi (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (kinv : ℝ → ℝ) (kap : ℝ) (r n : ℕ)
    (hk : TMem C.D (fun _ ↦ 1) kap r kinv) (hn : r + 2 * n + 1 ≤ C.rstar) (k : Fin 2) :
    FlatCore C.D (dd (Ltr.a k).vec (C.Psi kinv (F n).2)) :=
  C.psi_core hk ((C.levelOK_all hZ hθ hω hF n).memW r hn)
    (fun k' ↦ (C.levelOK_all hZ hθ hω hF n).coreW (by omega) k') k

/-- A smooth function whose slow derivatives vanish on the flat core takes the same value at two
points of the flat core with the same `t` and `s`. -/
private theorem prop_5_7_ii_innerIndep_of_core (D : Frame) (φ : P3 → ℝ)
    (hφ : ContDiffOn ℝ ∞ φ D.slab)
    (hcore : ∀ k : Fin 2, FlatCore D (dd (Ltr.a k).vec φ)) (x : P3) (hx : x ∈ D.slab) (y : P3)
    (ht : x.1 = y.1) (hs : x.2.1 = y.2.1) (hxa : ‖x.2.2‖ < D.ell / 2)
    (hya : ‖y.2.2‖ < D.ell / 2) : φ x = φ y := by
  have hmem : ∀ a : R2, ((x.1, x.2.1, a) : P3) ∈ D.slab := fun _ ↦ hx
  have hemb : ∀ a : R2, HasFDerivAt (fun b : R2 ↦ ((x.1, x.2.1, b) : P3))
      ((ContinuousLinearMap.inr ℝ ℝ (ℝ × R2)).comp (ContinuousLinearMap.inr ℝ ℝ R2)) a :=
    fun a ↦ (hasFDerivAt_prodMk_right (𝕜 := ℝ) x.1 (x.2.1, a)).comp a
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x.2.1 a)
  have hsl : ∀ a : R2, HasFDerivAt (fun b : R2 ↦ φ (x.1, x.2.1, b))
      ((fderiv ℝ φ (x.1, x.2.1, a)).comp
        ((ContinuousLinearMap.inr ℝ ℝ (ℝ × R2)).comp (ContinuousLinearMap.inr ℝ ℝ R2))) a :=
    fun a ↦ (differentiableAt_of_contDiffOn D.isOpen_slab hφ (hmem a)).hasFDerivAt.comp a (hemb a)
  have hzero : EqOn (fderiv ℝ (fun b : R2 ↦ φ (x.1, x.2.1, b))) 0
      (Metric.ball (0 : R2) (D.ell / 2)) := by
    intro a ha
    rw [(hsl a).fderiv]
    ext u
    have hu : ((0 : ℝ), (0 : ℝ), u) = u 0 • (Ltr.a 0).vec + u 1 • (Ltr.a 1).vec := by
      refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      ext i
      fin_cases i <;> simp [Ltr.vec, BoussinesqBlowup.e]
    have ha' : ‖((x.1, x.2.1, a) : P3).2.2‖ < D.ell / 2 := by simpa using ha
    have h0 : fderiv ℝ φ (x.1, x.2.1, a) (Ltr.a 0).vec = 0 := hcore 0 _ (hmem a) ha'
    have h1 : fderiv ℝ φ (x.1, x.2.1, a) (Ltr.a 1).vec = 0 := hcore 1 _ (hmem a) ha'
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, Pi.zero_apply,
      zero_apply]
    rw [hu, map_add, map_smul, map_smul, h0, h1, smul_zero, smul_zero, add_zero]
  have hconst := (Metric.isOpen_ball).is_const_of_fderiv_eq_zero
    (convex_ball (0 : R2) (D.ell / 2)).isPreconnected
    (fun a _ ↦ (hsl a).differentiableAt.differentiableWithinAt) hzero
    (x := x.2.2) (y := y.2.2) (by simpa using hxa) (by simpa using hya)
  have ey : y = (x.1, x.2.1, y.2.2) := by cas
  rw [ey]
  exact hconst

/-- Each cascade level does not depend on `a` on the flat core. -/
theorem innerIndep_level (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (n : ℕ) (hn : 2 * n + 1 ≤ C.rstar)
    (x : P3) (hx : x ∈ C.D.slab) (y : P3) (ht : x.1 = y.1)
    (hs : x.2.1 = y.2.1) (hxa : ‖x.2.2‖ < C.D.ell / 2) (hya : ‖y.2.2‖ < C.D.ell / 2) :
    (F n).1 x = (F n).1 y ∧ (F n).2 x = (F n).2 y :=
  ⟨prop_5_7_ii_innerIndep_of_core C.D (F n).1
      ((C.levelOK_all hZ hθ hω hF n).memV 0 (by omega)).smooth
      ((C.levelOK_all hZ hθ hω hF n).coreV hn) x hx y ht hs hxa hya,
    prop_5_7_ii_innerIndep_of_core C.D (F n).2
      ((C.levelOK_all hZ hθ hω hF n).memW 0 (by omega)).smooth
      ((C.levelOK_all hZ hθ hω hF n).coreW hn) x hx y ht hs hxa hya⟩

/-- The stream function of each cascade level does not depend on `a` on the flat core. -/
theorem innerIndep_psi (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (kinv : ℝ → ℝ) (kap : ℝ) (r n : ℕ)
    (hk : TMem C.D (fun _ ↦ 1) kap r kinv) (hkap : 0 ≤ kap) (hn : r + 2 * n + 1 ≤ C.rstar)
    (x : P3) (hx : x ∈ C.D.slab) (y : P3) (ht : x.1 = y.1)
    (hs : x.2.1 = y.2.1) (hxa : ‖x.2.2‖ < C.D.ell / 2) (hya : ‖y.2.2‖ < C.D.ell / 2) :
    C.Psi kinv (F n).2 x = C.Psi kinv (F n).2 y :=
  prop_5_7_ii_innerIndep_of_core C.D (C.Psi kinv (F n).2)
    (prop_5_7_ii_psi_mem C hZ hθ hω F hF kinv kap r n hk hkap hn).smooth
    (prop_5_7_ii_core_dd_psi C hZ hθ hω F hF kinv kap r n hk hn) x hx y ht hs hxa hya

/-- All iterated derivatives of each cascade level vanish up to the planting time. -/
theorem iter_level_eq_zero_of_le_tin (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (n : ℕ) (hn : 2 * n + 1 ≤ C.rstar)
    (w : List Ltr) (x : P3) (hx : x.1 ≤ C.D.tin) :
    iter w (F n).1 x = 0 ∧ iter w (F n).2 x = 0 :=
  ⟨((C.levelOK_all hZ hθ hω hF n).memV 0 (by omega)).iter_eq_zero_of_early w x hx,
    ((C.levelOK_all hZ hθ hω hF n).memW 0 (by omega)).iter_eq_zero_of_early w x hx⟩

/-- All iterated derivatives of the stream function of each cascade level vanish up to the planting
time. -/
theorem iter_psi_eq_zero_of_le_tin (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (F : ℕ → Pair) (hF : C.IsCascade F) (kinv : ℝ → ℝ) (kap : ℝ) (r n : ℕ)
    (hk : TMem C.D (fun _ ↦ 1) kap r kinv) (hkap : 0 ≤ kap) (hn : r + 2 * n + 1 ≤ C.rstar)
    (w : List Ltr) (x : P3) (hx : x.1 ≤ C.D.tin) : iter w (C.Psi kinv (F n).2) x = 0 :=
  (prop_5_7_ii_psi_mem C hZ hθ hω F hF kinv kap r n hk hkap hn).iter_eq_zero_of_early w x hx

end LevelStructureFacts
end AffineCore.Construction.Cascade
