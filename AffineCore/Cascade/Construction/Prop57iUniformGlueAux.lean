/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Statement.Induction
import AffineCore.Cascade.Framework.Operators
import AffineCore.Cascade.Framework.Levels
public import AffineCore.Cascade.Construction.Lem55OpsAux
import AffineCore.Cascade.Construction.Prop57iSupportAux
public import AffineCore.Cascade.Construction.Prop57iTableAux
public import AffineCore.Cascade.Construction.LevelFamilyAux

/-!
# Gluing the level bounds of Proposition 5.7 (i)

The uniform part of Proposition 5.7 (`LevelBounds`) bounds the levels, stream functions,
corrections and sources of a layer in the classes `YMem` and `Y0Mem`. The framework proves these
bounds for its cascade levels on the slab (`uniform_at_of_remainders`). The gluing moves them to the
statement's truncated family: the family equals the truncated cascade (`trunc_eq`), its members
vanish off the tube (`offTube_levels`) and are `Good`, and a bound on the slab transfers to a
function that agrees there, is periodic, supported in the tube and zero before planting
(`yMem_transfer`, `glue_slab`, `glue_good`).
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.LevelBoundsGlue

open AffineCore.Cascade

open AffineCore.Framework.Cascade AffineCore.CascadeClasses
open AffineCore.Construction.Cascade

/-- A family that agrees with the cascade levels up to `J` has the same truncation at `J + 1`. -/
theorem trunc_eq (C : LevelData) {J : ℕ} {Y : ℕ → LevelPair}
    (hY : ∀ n, n ≤ J → Y n = C.levels n) :
    truncLv Y (J + 1) = trunc C.levels (J + 1) := by
  funext j
  by_cases hj : j < J + 1
  · simp [truncLv, trunc, hj, hY j (by omega)]
  · simp [truncLv, trunc, hj]

/-- Proposition 5.7 (i) holds at the truncated levels once both remainders at every stage
`g ≥ 1` lie in their weighted classes. -/
private theorem uniform_at_of_remainders (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (L : LayerCoeffs) (LC : LevelTableCoeffs) (pf : ℕ → ℝ) {kinv : ℝ → ℝ}
    {kap : ℕ → ℝ} (δ Ystar : ℝ) (J rstar km : ℕ) (Y : ℕ → LevelPair)
    (hδ : δ = C.S.delta) (hYs : Ystar = C.S.Ystar) (hrs : rstar = C.rstar)
    (hNs : L.N * L.sigma = C.S.N * C.S.sigma)
    (htab : ∀ n r, LC.calC n r = C.K.Ccal n r ∧ LC.calCp n r = C.K.Ccalp n r ∧
      LC.frakS n r = C.K.sfrak n r)
    (hkap : ∀ r, 0 ≤ kap r) (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv)
    (hpf : ∀ r, pf r = π / 2 * 2 ^ r * kap r)
    (hPsi : ∀ X : P3 → ℝ, AffineCore.Cascade.Psi L X = C.Psi kinv X)
    (hY : ∀ n, n ≤ J → Y n = C.levels n)
    (hZq : ∀ q, AffineCore.Cascade.calZ L (truncLv Y (J + 1)) q = C.calZ
      (trunc C.levels (J + 1)) q)
    (hsrc : ∀ g r, 1 ≤ g → r + 2 * g + 1 ≤ C.rstar →
      CascadeClasses.YMem C.D C.D.wt
          (LC.frakS g r * Ystar * δ ^ g * (C.D.piL ^ 2)⁻¹) r (AffineCore.Cascade.Stheta L
            (truncLv Y (J + 1)) g) ∧
        CascadeClasses.YMem C.D C.D.wt
          (LC.frakS g r * Ystar * δ ^ g * (C.D.piL ^ 2)⁻¹) r
          (AffineCore.Cascade.Stomega L (truncLv Y (J + 1)) g)) :
    LevelBounds C.D L δ Ystar J rstar km LC pf (truncLv Y (J + 1)) := by
  have hF := C.levels_isCascade
  have htr : ∀ j, j ≤ J → truncLv Y (J + 1) j = C.levels j := by
    intro j hj; simp [truncLv, Nat.lt_succ_of_le hj, hY j hj]
  have hInv : ∀ n, C.Inv (trunc C.levels (J + 1)) n :=
    C.inv_trunc (C.inv_all hZ hθ hω hF) (J + 1)
  have hampV : ∀ j r, C.ampV j r = LC.calC j r * Ystar * δ ^ j := by
    intro j r; rw [(htab j r).1, hYs, hδ]; rfl
  have hampZ : ∀ q r, C.ampZ q r = LC.calCp q r * Ystar * δ ^ q := by
    intro q r; rw [(htab q r).2.1, hYs, hδ]; rfl
  refine ⟨fun j r hj hr ↦ ?_, fun q r hq _ hr ↦ ?_, fun n r hn _ hr ↦ hsrc n r hn (hrs ▸ hr),
    fun g r hg _ hr ↦ hsrc g r (by omega) (hrs ▸ hr)⟩
  · have hL := C.levelOK_all hZ hθ hω hF j
    have hr' : r + 2 * j + 1 ≤ C.rstar := hrs ▸ hr
    have h1 := hL.memV r hr'
    have h2 := hL.memW r hr'
    have h3 := C.psi_mem (hk r (by omega)) (hkap r) h2
    refine ⟨?_, ?_, ?_⟩
    · change YMem C.D C.S.wt _ r _
      rw [lvV, htr j hj, ← hampV]
      exact h1.toYMem
    · change YMem C.D C.S.wt _ r _
      rw [lvW, htr j hj, ← hampV]
      exact h2.toYMem
    · change Y0Mem C.D C.S.wt _ r _
      rw [PsiLv, hPsi, lvW, htr j hj]
      refine h3.mono (fun t ht ↦ C.D.wt_nonneg ht) (le_of_eq ?_) le_rfl
      rw [hpf r, hampV, mul_div_assoc, div_eq_mul_inv, ← hNs]
      ring
  · have hr' : r + 2 * q ≤ C.rstar := hrs ▸ hr
    have h := ((C.invZ_of_inv hZ (hInv (q + 1))) q hq (Nat.lt_succ_self q)).1 r hr'
    change YMem C.D C.S.wt _ r _
    rw [hZq q, ← hampZ]
    exact h

/-- A class bound for `ψ` gives one for `φ` when `φ = ψ` on the slab and `φ` is periodic, supported
in the tube and zero before planting. -/
theorem yMem_transfer {D : Frame} {ρ : ℝ → ℝ} {A : ℝ} {n : ℕ}
    {φ ψ : P3 → ℝ} (h : YMem D ρ A n ψ) (hslab : EqOn φ ψ D.slab) (hper : SPeriodic φ)
    (hsupp : ∀ x : P3, D.ell < ‖x.2.2‖ → φ x = 0) (hvan : ∀ x : P3, x.1 ≤ D.tin → φ x = 0) :
    YMem D ρ A n φ where
  smooth := h.smooth.congr (fun x hx ↦ hslab hx)
  periodic := hper
  bound w hw x hx ha := by
    rw [iter_congr D.isOpen_slab hslab w (D.mem_slab_of_I hx)]
    exact h.bound w hw x hx ha
  suppA := hsupp
  vanish := hvan

/-- The uniform bounds of Proposition 5.7 (i) for a family whose levels agree with the cascade
levels on the slab. -/
private theorem glue_slab (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (L : LayerCoeffs) (LC : LevelTableCoeffs) (pf : ℕ → ℝ) {kinv : ℝ → ℝ}
    {kap : ℕ → ℝ} (δ Ystar : ℝ) (J rstar km : ℕ) (Y : ℕ → LevelPair)
    (hδ : δ = C.S.delta) (hYs : Ystar = C.S.Ystar) (hrs : rstar = C.rstar)
    (hNs : L.N * L.sigma = C.S.N * C.S.sigma)
    (htab : ∀ n r, LC.calC n r = C.K.Ccal n r ∧ LC.calCp n r = C.K.Ccalp n r ∧
      LC.frakS n r = C.K.sfrak n r)
    (hkap : ∀ r, 0 ≤ kap r) (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv)
    (hpf : ∀ r, pf r = π / 2 * 2 ^ r * kap r)
    (hPsi : ∀ X : P3 → ℝ, AffineCore.Cascade.Psi L X = C.Psi kinv X)
    (hY : ∀ n, n ≤ J → Y n = C.levels n)
    (hS : ∀ n, 1 ≤ n →
      EqOn (AffineCore.Cascade.Stheta L (truncLv Y (J + 1)) n) (C.Stheta
        (trunc C.levels (J + 1)) n) C.D.slab)
    (hSp : ∀ n, SPeriodic (AffineCore.Cascade.Stheta L (truncLv Y (J + 1)) n))
    (hSa : ∀ n (x : P3), C.D.ell < ‖x.2.2‖ → AffineCore.Cascade.Stheta L (truncLv Y (J + 1)) n x
      = 0)
    (hSv : ∀ n (x : P3), x.1 ≤ C.D.tin → AffineCore.Cascade.Stheta L (truncLv Y (J + 1)) n x = 0)
    (hO : ∀ n, 1 ≤ n →
      EqOn (AffineCore.Cascade.Stomega L (truncLv Y (J + 1)) n) (C.Stomega
        (trunc C.levels (J + 1)) n) C.D.slab)
    (hOp : ∀ n, SPeriodic (AffineCore.Cascade.Stomega L (truncLv Y (J + 1)) n))
    (hOa : ∀ n (x : P3), C.D.ell < ‖x.2.2‖ → AffineCore.Cascade.Stomega L (truncLv Y (J + 1)) n x
      = 0)
    (hOv : ∀ n (x : P3), x.1 ≤ C.D.tin → AffineCore.Cascade.Stomega L (truncLv Y (J + 1)) n x = 0)
    (hZq : ∀ q, AffineCore.Cascade.calZ L (truncLv Y (J + 1)) q = C.calZ
      (trunc C.levels (J + 1)) q) :
    LevelBounds C.D L δ Ystar J rstar km LC pf (truncLv Y (J + 1)) := by
  have hF := C.levels_isCascade
  have hampS : ∀ g r, C.K.sfrak g r * C.S.Ystar * C.S.delta ^ g * (C.S.piL ^ 2)⁻¹
      = LC.frakS g r * Ystar * δ ^ g * (C.D.piL ^ 2)⁻¹ := by
    intro g r; rw [(htab g r).2.2, hYs, hδ]
  refine uniform_at_of_remainders C hZ hθ hω L LC pf δ Ystar J rstar km Y hδ hYs hrs hNs
      htab hkap hk hpf
    hPsi hY hZq (fun g r hg hr' ↦ ⟨?_, ?_⟩)
  · change YMem C.D C.S.wt _ r _
    rw [← hampS]
    exact yMem_transfer
      (C.remainder_theta_mem hZ hθ hω hF (J + 1) g r hg hr') (hS g hg) (hSp g) (hSa g) (hSv g)
  · change YMem C.D C.S.wt _ r _
    rw [← hampS]
    exact yMem_transfer
      (C.remainder_omega_mem hZ hθ hω hF (J + 1) g r hg hr') (hO g hg) (hOp g) (hOa g) (hOv g)

/-- The truncated family of cascade levels vanishes off the tube, when `2J + 1 ≤ rstar`. -/
theorem offTube_levels (C : LevelData) (hZ : C.LeafZ)
    (hθ : C.LeafTheta) (hω : C.LeafOmega) {J : ℕ} {Y : ℕ → LevelPair}
    (hY : ∀ n, n ≤ J → Y n = C.levels n) (hJr : 2 * J + 1 ≤ C.rstar) :
    ∀ j, CascadeClasses.OffTube C.D.ell (lvV (truncLv Y (J + 1)) j) ∧
      CascadeClasses.OffTube C.D.ell (lvW (truncLv Y (J + 1)) j) := by
  intro j
  by_cases hj : j < J + 1
  · have htr : truncLv Y (J + 1) j = C.levels j := by simp [truncLv, hj, hY j (by omega)]
    have hL := C.levelOK_all hZ hθ hω C.levels_isCascade j
    have h1 := (hL.memV 0 (by omega)).suppA
    have h2 := (hL.memW 0 (by omega)).suppA
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [lvV, htr]; exact h1 x hx
    · rw [lvW, htr]; exact h2 x hx
  · have htr : truncLv Y (J + 1) j = (fun _ ↦ 0, fun _ ↦ 0) := by simp [truncLv, hj]
    refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · rw [lvV, htr]
    · rw [lvW, htr]

/-- The uniform bounds of Proposition 5.7 (i) for a `Good` family that agrees with the cascade
levels up to `J`. -/
theorem glue_good (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta)
    (hω : C.LeafOmega) (L : LayerCoeffs) (hL : GoodFunctions.CoeffsOK C.D L)
    (LC : LevelTableCoeffs) (pf : ℕ → ℝ) {kinv : ℝ → ℝ} {kap : ℕ → ℝ} (δ Ystar : ℝ)
    (J rstar km : ℕ) (Y : ℕ → LevelPair)
    (hgood : ∀ j, GoodFunctions.Good C.D (lvV (truncLv Y (J + 1)) j) ∧
      GoodFunctions.Good C.D (lvW (truncLv Y (J + 1)) j))
    (hδ : δ = C.S.delta) (hYs : Ystar = C.S.Ystar) (hrs : rstar = C.rstar) (hJr : 2 * J + 1 ≤ rstar)
    (hNs : L.N * L.sigma = C.S.N * C.S.sigma)
    (htab : ∀ n r, LC.calC n r = C.K.Ccal n r ∧ LC.calCp n r = C.K.Ccalp n r ∧
      LC.frakS n r = C.K.sfrak n r)
    (hkap : ∀ r, 0 ≤ kap r) (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv)
    (hpf : ∀ r, pf r = π / 2 * 2 ^ r * kap r)
    (hPsi : ∀ X : P3 → ℝ, AffineCore.Cascade.Psi L X = C.Psi kinv X)
    (hY : ∀ n, n ≤ J → Y n = C.levels n)
    (hS : ∀ n, 1 ≤ n →
      EqOn (AffineCore.Cascade.Stheta L (truncLv Y (J + 1)) n) (C.Stheta
        (trunc C.levels (J + 1)) n) C.D.slab)
    (hO : ∀ n, 1 ≤ n →
      EqOn (AffineCore.Cascade.Stomega L (truncLv Y (J + 1)) n) (C.Stomega
        (trunc C.levels (J + 1)) n) C.D.slab)
    (hZq : ∀ q, AffineCore.Cascade.calZ L (truncLv Y (J + 1)) q = C.calZ
      (trunc C.levels (J + 1)) q) :
    LevelBounds C.D L δ Ystar J rstar km LC pf (truncLv Y (J + 1)) := by
  have hoff := offTube_levels C hZ hθ hω hY (hrs ▸ hJr)
  have gS := fun n ↦ GoodFunctions.Good.Stheta hL hgood n
  have gO := fun n ↦ GoodFunctions.Good.Stomega hL hgood n
  exact glue_slab C hZ hθ hω L LC pf δ Ystar J rstar km Y hδ hYs hrs hNs
    htab hkap hk hpf hPsi hY hS (fun n ↦ (gS n).periodic)
    (fun n ↦ SourcesOffTube.OffTube.Stheta L hoff n) (fun n ↦ (gS n).early) hO
    (fun n ↦ (gO n).periodic) (fun n ↦ SourcesOffTube.OffTube.Stomega L hoff n)
    (fun n ↦ (gO n).early) hZq

/-- The level gain of layer `m` is the `δ` of its scales. -/
theorem delta_eq {P : DesignParams} {N1 : ℝ} {S : SkeletonReadout} {m : ℕ}
    {Sc : CascadeClasses.Scales} (h : IsLayerScales P N1 S m Sc) :
    levelGain P N1 m = Sc.delta := by
  obtain ⟨hF, hN, -, -, -⟩ := h
  have hP : Sc.piL = gaugePi P N1 m := hF.2.2.2.2.1
  change levelGain P N1 m = Sc.piL ^ 5 * Sc.N ^ (-(7 : ℝ) / 8)
  rw [hP, hN]
  unfold levelGain levelGainExp thetaStarExp
  norm_num

/-- The truncated family of a `Good` family that agrees with the cascade levels up to `J` is
regular. -/
theorem familyRegular_trunc (C : LevelData) (hZ : C.LeafZ) (hθ : C.LeafTheta) (hω : C.LeafOmega)
    {J : ℕ} {Y : ℕ → LevelPair} (hY : ∀ n, n ≤ J → Y n = C.levels n) (hJr : 2 * J + 1 ≤ C.rstar)
    (hgood : ∀ j, GoodFunctions.Good C.D (lvV (truncLv Y (J + 1)) j) ∧
      GoodFunctions.Good C.D (lvW (truncLv Y (J + 1)) j)) :
    Decomp.FamilyRegular C.D (truncLv Y (J + 1)) := by
  intro j
  refine ⟨(hgood j).1.smooth, (hgood j).2.smooth, (hgood j).1.periodic, (hgood j).2.periodic,
    fun x hx ↦ ?_⟩
  by_cases hj : j < J + 1
  · have htr : truncLv Y (J + 1) j = C.levels j := by simp [truncLv, hj, hY j (by omega)]
    rw [htr]
    exact ((C.levelOK_all hZ hθ hω C.levels_isCascade j).memW 0 (by omega)).mean_zero x hx
  · have htr : truncLv Y (J + 1) j = (fun _ ↦ 0, fun _ ↦ 0) := by simp [truncLv, hj]
    rw [htr]
    exact smean_zero x

end AffineCore.Construction.Cascade.LevelBoundsGlue
