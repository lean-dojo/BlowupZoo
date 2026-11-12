/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.Parity

public import AffineCore.Cascade.Statement.Structure
public import AffineCore.Cascade.Construction.Prop57iSupportAux

/-!
# Support of the levels in the tube, for part C of Lemma 5.6

`OffTube ℓ φ` says that `φ` vanishes where the slow variable has `|a| > ℓ`, outside the
tube of the layer. The property passes through every operator of the recursion
(`AffineCore.Cascade.Framework.Operators`), through the sources
and the forcing (`lem_5_6_C_out_fPair`), and through the forced system (`lem_5_6_C_out_level`),
since at each fixed `(s, a)` the system is an ordinary differential equation in time, and a forcing
that vanishes there at all times gives a solution that vanishes there. Level zero is supported in
the tube by the shape of the bump, so every level of a family satisfying the level equations is
(`lem_5_6_C_out_levels`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.LevelsOutsideTube

open BoussinesqBlowup AffineCore AffineCore.CascadeClasses AffineCore.Cascade


/-- The stream functions of levels below `n` vanish outside the tube when those levels do. -/
private theorem lem_5_6_C_out_PsiLv {ell : ℝ} {L : LayerCoeffs} {Y : ℕ → LevelPair} {n i : ℕ}
    (hY : ∀ j < n, OffTube ell (lvV Y j) ∧ OffTube ell (lvW Y j))
    (hi : i < n) : OffTube ell (PsiLv L Y i) :=
  SourcesOffTube.OffTube.Psi L (hY i hi).2

/-- The flat corrections up to `n` vanish outside the tube when the levels below `n` do. -/
private theorem lem_5_6_C_out_Zflat {ell : ℝ} {L : LayerCoeffs} {Y : ℕ → LevelPair} {n : ℕ}
    (hY : ∀ j < n, OffTube ell (lvV Y j) ∧ OffTube ell (lvW Y j)) :
    ∀ q ≤ n, OffTube ell (Zflat L Y q)
  | 0, _ => fun _ _ ↦ rfl
  | 1, h1 => fun x hx ↦ by
      have hD : D1 L.cp (PsiLv L Y 0) x = 0 :=
        OffTube.D1 L.cp (lem_5_6_C_out_PsiLv (i := 0) hY (by omega)) x hx
      simp only [Cascade.Zflat, hD, mul_zero]
  | q + 2, hq => fun x hx ↦ by
      have hD : D1 L.cp (PsiLv L Y (q + 1)) x = 0 :=
        OffTube.D1 L.cp (lem_5_6_C_out_PsiLv (i := q + 1) hY (by omega)) x hx
      have hM : DeltaM L.Cm (PsiLv L Y q) x = 0 :=
        OffTube.DeltaM L.Cm (lem_5_6_C_out_PsiLv (i := q) hY (by omega)) x hx
      simp only [Cascade.Zflat, hD, hM, mul_zero, add_zero]

/-- The corrections `Zq` below `n` vanish outside the tube when the levels below `n` do. -/
private theorem lem_5_6_C_out_Zq {ell : ℝ} {L : LayerCoeffs} {Y : ℕ → LevelPair} {n q : ℕ}
    (hY : ∀ j < n, OffTube ell (lvV Y j) ∧ OffTube ell (lvW Y j))
    (hq : q < n) : OffTube ell (Zq L Y q) :=
  fun x hx ↦ by
    have h2 : ∀ v w, dd v (dd w (PsiLv L Y q)) x = 0 :=
      fun v w ↦ OffTube.dd (OffTube.dd (lem_5_6_C_out_PsiLv hY hq) w) v x hx
    simp only [Cascade.Zq, h2, lem_5_6_C_out_Zflat hY q hq.le x hx, mul_zero, add_zero]

/-- The temperature source of level `n ≥ 1` vanishes outside the tube when the levels below do. -/
private theorem lem_5_6_C_out_Stheta {ell : ℝ} {L : LayerCoeffs} {Y : ℕ → LevelPair} {n : ℕ}
    (hn : 1 ≤ n)
    (hY : ∀ j < n, OffTube ell (lvV Y j) ∧ OffTube ell (lvW Y j)) :
    OffTube ell (Stheta L Y n) := by
  have hT1 : OffTube ell (termT1 L Y n) := fun x hx ↦ by
    have h1 : ∀ v, dd v (PsiLv L Y (n - 1)) x = 0 :=
      fun v ↦ OffTube.dd (lem_5_6_C_out_PsiLv (i := n - 1) hY (by omega)) v x hx
    simp only [Cascade.termT1, h1, zero_mul, add_zero, neg_zero]
  have hT2 : OffTube ell (termT2 L Y n) := fun x hx ↦ by
    have : ∀ i ∈ Finset.range n, Js L.p (PsiLv L Y i) (lvV Y (n - 1 - i)) x = 0 := fun i hi ↦
      OffTube.Js (lem_5_6_C_out_PsiLv hY (Finset.mem_range.1 hi))
        (hY (n - 1 - i) (by omega)).1 L.p x hx
    simp only [Cascade.termT2, Finset.sum_eq_zero this, mul_zero]
  have hT3 : OffTube ell (termT3 L Y n) := fun x hx ↦ by
    have : ∀ i ∈ Finset.range (n - 1), brA (PsiLv L Y i) (lvV Y (n - 2 - i)) x = 0 := fun i hi ↦
      OffTube.brA (lem_5_6_C_out_PsiLv hY (by have := Finset.mem_range.1 hi; omega))
        (lvV Y (n - 2 - i)) x hx
    simp only [Cascade.termT3, Finset.sum_eq_zero this]
  exact fun x hx ↦ by simp only [Cascade.Stheta, hT1 x hx, hT2 x hx, hT3 x hx, add_zero]

/-- The vorticity source of level `n ≥ 1` vanishes outside the tube when the levels below do. -/
private theorem lem_5_6_C_out_Somega {ell : ℝ} {L : LayerCoeffs} {Y : ℕ → LevelPair} {n : ℕ}
    (hn : 1 ≤ n)
    (hY : ∀ j < n, OffTube ell (lvV Y j) ∧ OffTube ell (lvW Y j)) :
    OffTube ell (Somega L Y n) := by
  have hΨ1 : OffTube ell (PsiLv L Y (n - 1)) :=
    lem_5_6_C_out_PsiLv (i := n - 1) hY (by omega)
  have hU1 : OffTube ell (termU1 L Y n) :=
    OffTube.dd (OffTube.const_mul (OffTube.D1 L.cp hΨ1) L.N) _
  have hU2 : OffTube ell (termU2 L Y n) := by
    cases n with
    | zero => exact absurd hn (by omega)
    | succ k =>
      cases k with
      | zero => exact fun _ _ ↦ rfl
      | succ m =>
        exact OffTube.dd (OffTube.DeltaM L.Cm
          (lem_5_6_C_out_PsiLv (i := m) hY (by omega))) _
  have hU3 : OffTube ell (termU3 L Y n) := fun x hx ↦ by
    have h1 : ∀ v, dd v (lvV Y (n - 1)) x = 0 :=
      fun v ↦ OffTube.dd (hY (n - 1) (by omega)).1 v x hx
    simp only [Cascade.termU3, h1, mul_zero, add_zero, neg_zero]
  have hU4 : OffTube ell (termU4 L Y n) := fun x hx ↦ by
    have : ∀ i ∈ Finset.range n, Js L.p (PsiLv L Y i) (Zq L Y (n - 1 - i)) x = 0 := fun i hi ↦
      OffTube.Js (lem_5_6_C_out_PsiLv hY (Finset.mem_range.1 hi))
        (lem_5_6_C_out_Zq hY (show n - 1 - i < n by omega)) L.p x hx
    simp only [Cascade.termU4, Finset.sum_eq_zero this, mul_zero]
  have hU5 : OffTube ell (termU5 L Y n) := fun x hx ↦ by
    have : ∀ i ∈ Finset.range (n - 1), brA (PsiLv L Y i) (Zq L Y (n - 2 - i)) x = 0 := fun i hi ↦
      OffTube.brA (lem_5_6_C_out_PsiLv hY (by have := Finset.mem_range.1 hi; omega))
        (Zq L Y (n - 2 - i)) x hx
    simp only [Cascade.termU5, Finset.sum_eq_zero this]
  exact fun x hx ↦ by
    simp only [Cascade.Somega, hU1 x hx, hU2 x hx, hU3 x hx, hU4 x hx, hU5 x hx, add_zero]

/-- The forcing of level `n ≥ 1` vanishes outside the tube when the levels below do. -/
private theorem lem_5_6_C_out_fPair {ell : ℝ} {L : LayerCoeffs} {Y : ℕ → LevelPair} {n : ℕ}
    (hn : 1 ≤ n)
    (hY : ∀ j < n, OffTube ell (lvV Y j) ∧ OffTube ell (lvW Y j)) :
    OffTube ell (fPair L Y n) := by
  have hθ : OffTube ell (fTheta L Y n) :=
    OffTube.neg (OffTube.Pne (lem_5_6_C_out_Stheta hn hY))
  have hSt : OffTube ell (Stomega L Y n) :=
    OffTube.const_mul (lem_5_6_C_out_Somega hn hY) (L.sigma / L.N)
  have hω : OffTube ell (fOmega L Y n) :=
    OffTube.neg (OffTube.sAnti (OffTube.Pne hSt))
  exact fun x hx ↦ by simp only [Cascade.fPair, hθ x hx, hω x hx, zero_smul, add_zero]

/-- A solution of the forced system with continuous amplitude matrix vanishes outside the tube when
its forcing does. -/
private theorem lem_5_6_C_out_level {D : Frame} {ah bh : ℝ → ℝ}
    (hA : ContinuousOn (fun t ↦ Cascade.ampOp (ah t) (bh t)) D.cdom)
    {ell : ℝ} {f y : P3 → R2} (hsol : SolvesForced D ah bh f y)
    (hf : OffTube ell f) : OffTube ell y := by
  intro x hx
  rcases le_or_gt x.1 D.tin with hle | hlt
  · exact hsol.planted x hle
  rcases le_or_gt D.Tstar x.1 with hge | hb
  · exact hsol.off x hge
  have hsub : Icc D.tin x.1 ⊆ D.cdom :=
    fun t ht ↦ ⟨D.t0_lt_tin.trans_le ht.1, ht.2.trans_lt hb⟩
  have hz' : ∀ t ∈ Icc D.tin x.1, HasDerivAt (fun τ ↦ y (τ, x.2))
      (Cascade.ampOp (ah t) (bh t) (y (t, x.2)) + 0) t := by
    intro t ht
    have := hsol.ode x.2.1 x.2.2 t (hsub ht)
    rwa [hf (t, x.2) hx] at this
  have hw' : ∀ t ∈ Icc D.tin x.1, HasDerivAt (fun _ : ℝ ↦ (0 : R2))
      (Cascade.ampOp (ah t) (bh t) ((fun _ : ℝ ↦ (0 : R2)) t) + 0) t := by
    intro t _
    simp only [map_zero, add_zero]
    exact hasDerivAt_const t 0
  have heq := Framework.Cascade.amp_unique (D := D) hA hb (fun _ ↦ (0 : R2))
    (fun t ht ↦ (hz' t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hw' t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hz' t (Ico_subset_Icc_self ht)) (fun t ht ↦ hw' t (Ico_subset_Icc_self ht))
    (by exact hsol.planted _ le_rfl)
  exact heq ⟨hlt.le, le_rfl⟩

/-- A level pair that vanishes outside the tube has temperature and vorticity that vanish there. -/
private theorem lem_5_6_C_out_components {ell : ℝ} {Y : ℕ → LevelPair} {n : ℕ}
    (h : OffTube ell (yPair Y n)) :
    OffTube ell (lvV Y n) ∧ OffTube ell (lvW Y n) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have := congrArg (fun v : R2 ↦ v 0) (h x hx)
    simpa [Cascade.yPair, BoussinesqBlowup.e] using this
  · have := congrArg (fun v : R2 ↦ v 1) (h x hx)
    simpa [Cascade.yPair, BoussinesqBlowup.e] using this

/-- The lifted bump `f(a / ℓ)` vanishes outside the tube when `f` vanishes outside the unit ball. -/
private theorem lem_5_6_C_out_gLift {ell : ℝ} (hell : 0 < ell) {f : R2 → ℝ}
    (hf : ∀ a : R2, 1 < ‖a‖ → f a = 0) : OffTube ell (gLift ell f) := by
  intro x hx
  simp only [Cascade.gLift]
  apply hf
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hell)]
  rwa [← div_eq_inv_mul, one_lt_div hell]

/-- Every level of the family truncated at `J + 1`, for a family satisfying the level equations with
a bump supported in the unit ball, vanishes outside the tube. -/
theorem lem_5_6_C_out_levels {D : Frame} {L : LayerCoeffs} {PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ}
    {f : R2 → ℝ} {ah bh : ℝ → ℝ} {J : ℕ} {Y : ℕ → LevelPair}
    (hA : ContinuousOn (fun t ↦ Cascade.ampOp (ah t) (bh t)) D.cdom)
    (hf : ∀ a : R2, 1 < ‖a‖ → f a = 0) (hEq : LevelEqs D L PΘ PΩ F f ah bh J Y) :
    ∀ j : ℕ, OffTube D.ell (lvV (truncLv Y (J + 1)) j)
      ∧ OffTube D.ell (lvW (truncLv Y (J + 1)) j) := by
  obtain ⟨hV0, hW0, hsol⟩ := hEq
  have hg := lem_5_6_C_out_gLift D.ell_pos hf
  have key : ∀ j : ℕ, j ≤ J → OffTube D.ell (lvV Y j)
      ∧ OffTube D.ell (lvW Y j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      cases j with
      | zero =>
        exact ⟨fun x hx ↦ by rw [hV0]; simp [hg x hx], fun x hx ↦ by rw [hW0]; simp [hg x hx]⟩
      | succ m =>
        have hY : ∀ i < m + 1, OffTube D.ell (lvV Y i)
            ∧ OffTube D.ell (lvW Y i) := fun i hi ↦ ih i hi (by omega)
        exact lem_5_6_C_out_components
          (lem_5_6_C_out_level hA (hsol (m + 1) (by omega) hj) (lem_5_6_C_out_fPair (by omega) hY))
  intro j
  by_cases hj : j < J + 1
  · have e : truncLv Y (J + 1) j = Y j := by simp [Cascade.truncLv, hj]
    have := key j (by omega)
    simp only [Cascade.lvV, Cascade.lvW, e] at this ⊢
    exact this
  · have e : truncLv Y (J + 1) j = (fun _ ↦ 0, fun _ ↦ 0) := by simp [Cascade.truncLv, hj]
    simp only [Cascade.lvV, Cascade.lvW, e]
    exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end AffineCore.Construction.Cascade.LevelsOutsideTube
