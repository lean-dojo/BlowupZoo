/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

import AffineCore.Cascade.Framework.Levels
public import AffineCore.Cascade.Framework.LevelsParity
import AffineCore.Cascade.Framework.Brackets
import AffineCore.Cascade.Construction.LeafT1Aux
import AffineCore.Cascade.Construction.LeafT2Aux
import AffineCore.Cascade.Construction.ParityCalculus
import CAS.CEGA

/-!
# The `U4` leaf of the cascade

The fast transport term of the vorticity source is `termU4 = termU4W + termU4Z`. At level `n`,
`termU4W` is `N` times a sum over `i < n` of products of `s` derivatives of the stream function of
level `i` and of the vorticity of level `n - 1 - i`, each product with one derivative along `p⊥`,
and `termU4Z` is the same sum with the corrections `calZ` in place of the vorticities. `leafS_U4`
puts the term in the level class `TermLeafS` with row constants `constU4`, and `parity_U4` gives it
the parity of a vorticity source of its level.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.LeafU4Aux

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The stream function of a function that vanishes on the flat core vanishes there too. -/
private theorem flatPsi_U4 (C : LevelData) (kinv : ℝ → ℝ) {φ : P3 → ℝ} (h : FlatCore C.D φ) :
    FlatCore C.D (C.Psi kinv φ) := by
  intro x hs hx
  change (C.S.N * C.S.sigma)⁻¹ * (kinv x.1 * sAnti φ x) = 0
  rw [h.sAnti x hs hx]
  ring

/-- The part of the `U4` term on the vorticities of the earlier levels. -/
@[expose] def termU4W (C : LevelData) (kinv : ℝ → ℝ) (F : ℕ → Pair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ ∑ i ∈ Finset.range n, C.S.N *
    (dd Ltr.s.vec (C.Psi kinv (F i).2) x * dd Ltr.s.vec (dperp C.S.p (F (n - 1 - i)).2) x
      - dd Ltr.s.vec (dd Ltr.s.vec (F (n - 1 - i)).2) x * C.Psi kinv (dperp C.S.p (F i).2) x)

/-- The part of the `U4` term on the corrections `calZ` of the earlier levels. -/
@[expose] def termU4Z (C : LevelData) (kinv : ℝ → ℝ) (F : ℕ → Pair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ ∑ i ∈ Finset.range (n - 1), C.S.N *
    (dd Ltr.s.vec (C.Psi kinv (F i).2) x * dperp C.S.p (C.calZ F (n - 1 - i)) x
      - dd Ltr.s.vec (C.calZ F (n - 1 - i)) x * C.Psi kinv (dperp C.S.p (F i).2) x)

/-- The fast transport term of the vorticity source, `termU4W + termU4Z`. -/
@[expose] def termU4 (C : LevelData) (kinv : ℝ → ℝ) (F : ℕ → Pair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ termU4W C kinv F n x + termU4Z C kinv F n x

/-- The row constants of each half of the `U4` leaf at order `r`. -/
@[expose] def constU4half (kap : ℕ → ℝ) (Ybr : ℝ) (r : ℕ) : ℝ :=
  2 * Real.sqrt 2 * 2 ^ r * (π / 2 * 2 ^ (r + 1) * kap (r + 1)) * Ybr

/-- The row constants of the `U4` leaf, twice `constU4half`. -/
@[expose]
def constU4 (kap : ℕ → ℝ) (Ybr : ℝ) (r : ℕ) : ℝ := constU4half kap Ybr r + constU4half kap Ybr r

/-- The convolution sum `∑_(i ≤ m) Ccal i (r + 2) Ccal (m - i) (r + 2)` is at most the bracket
`SBracket m r`. -/
private theorem sumCcal_le_SBracket_U4 (C : LevelData) (m r : ℕ) :
    ∑ i ∈ Finset.range (m + 1), C.K.Ccal i (r + 2) * C.K.Ccal (m - i) (r + 2) ≤ C.SBracket m r :=
  (Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (C.K.Ccalp_nonneg _ _)) (C.K.Ccal_nonneg _ _)).trans
    (C.parts_le_SBracket m r).2.2.1

/-- The convolution sum `∑_(i < m) Ccal i (r + 2) Ccalp (m - i) (r + 2)` is at most the bracket
`SBracket m r`. -/
private theorem sumCcalp_le_SBracket_U4 (C : LevelData) (m r : ℕ) :
    ∑ i ∈ Finset.range m, C.K.Ccal i (r + 2) * C.K.Ccalp (m - i) (r + 2) ≤ C.SBracket m r := by
  refine le_trans ?_ (C.parts_le_SBracket m r).2.2.1
  rw [Finset.sum_range_succ]
  exact le_add_of_le_of_nonneg (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (C.K.Ccal_nonneg _ _)) (C.K.Ccal_nonneg _ _))
    (mul_nonneg (C.K.Ccal_nonneg _ _) (add_nonneg (C.K.Ccal_nonneg _ _) (C.K.Ccalp_nonneg _ _)))

/-- A product summand of the U4 term lies in its class once the two partner factors carry the
amplitudes `(|p 1| + |p 0|) / ell * a` and `a`, where `a = c * Ystar * delta ^ (n - 1 - i)`. -/
private theorem summand_mem_U4 (C : LevelData) {kinv : ℝ → ℝ} {kap : ℕ → ℝ} {Ybr : ℝ}
    (hkap : ∀ r, 0 ≤ kap r) (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv)
    (hYbr : 1 ≤ Ybr) (hY : C.S.Ystar ≤ Ybr * C.S.N ^ (-(7 : ℝ) / 8))
    {F : ℕ → Pair} {n i r : ℕ} (hi : i < n) (hr : r + 1 ≤ C.rstar)
    (hWi2 : Y0Mem C.D C.S.wt (C.ampV i (r + 2)) (r + 2) (F i).2) {a c : ℝ} {B Cf : P3 → ℝ}
    (ha : a = c * C.S.Ystar * C.S.delta ^ (n - 1 - i)) (hc : 0 ≤ c)
    (hB : YMem C.D C.S.wt ((|C.S.p 1| + |C.S.p 0|) * C.D.ell⁻¹ * a) r B)
    (hCf : YMem C.D C.S.wt a r Cf) :
    YMem C.D C.S.wt (constU4half kap Ybr r * (C.S.Ystar * C.S.delta ^ n * (C.S.piL ^ 2)⁻¹)
        * (C.K.Ccal i (r + 2) * c)) r
      (fun x ↦ C.S.N * (dd Ltr.s.vec (C.Psi kinv (F i).2) x * B x
        - Cf x * C.Psi kinv (dperp C.S.p (F i).2) x)) := by
  subst ha
  have hwt : ∀ t ∈ C.D.I, 0 ≤ C.S.wt t := fun t ht ↦ C.D.wt_nonneg ht
  have hWi : Y0Mem C.D C.S.wt (C.ampV i (r + 2)) (r + 1) (F i).2 := hWi2.mono hwt le_rfl (by omega)
  have hA := (C.psi_mem (hk (r + 1) hr) (hkap (r + 1)) hWi).toYMem.dd_s
  have hDf := (C.psi_mem (hk (r + 1) hr) (hkap (r + 1)) (hWi2.dperp C.S.p)).toYMem.mono hwt le_rfl
    (Nat.le_succ r)
  have hJ := ((hA.mul_wt hB).sub (hCf.mul_wt hDf)).const_mul C.S.N
  have hN := C.S.N_pos
  have hσ := C.S.sigma_pos
  have hδ := C.S.delta_pos
  have hYs := C.S.Ystar_pos
  have hP := C.S.piL_pos
  have hl := C.S.ell_pos
  have hb0 : 0 < Ybr := by linarith
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hci := C.K.Ccal_nonneg i (r + 2)
  have hkr := hkap (r + 1)
  have hbr : C.S.Ystar * C.S.piL ^ 2 * (C.S.ell * C.S.sigma * C.S.delta)⁻¹ ≤ Ybr := by
    have h1 := C.S.bracket_T2 hYbr hY
    have h2 : (C.S.piL ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ C.S.one_le_piL)
    exact h1.trans (mul_le_of_le_one_right hb0.le h2)
  refine hJ.retarget hwt
    (T := constU4half kap Ybr r * (C.S.Ystar * C.S.delta ^ n * (C.S.piL ^ 2)⁻¹)
        * (C.K.Ccal i (r + 2) * c))
    (b := ((|C.S.p 1| + |C.S.p 0|) / Real.sqrt 2)
        * (C.S.Ystar * C.S.piL ^ 2 * (C.S.ell * C.S.sigma * C.S.delta)⁻¹ / Ybr)) ?_ ?_ ?_
  · unfold LevelData.ampV constU4half
    have hδn : C.S.delta ^ i * C.S.delta ^ (n - 1 - i) * C.S.delta = C.S.delta ^ n := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [abs_of_pos hN, ← hδn]
    field_simp
    ring
  · have h1 : (|C.S.p 1| + |C.S.p 0|) / Real.sqrt 2 ≤ 1 := (div_le_one hs2).2 C.S.abs_p_sum_le
    have h2 : C.S.Ystar * C.S.piL ^ 2 * (C.S.ell * C.S.sigma * C.S.delta)⁻¹ / Ybr ≤ 1 :=
      (div_le_one hb0).2 hbr
    have h3 : 0 ≤ C.S.Ystar * C.S.piL ^ 2 * (C.S.ell * C.S.sigma * C.S.delta)⁻¹ / Ybr := by
      positivity
    calc _ ≤ 1 * 1 := mul_le_mul h1 h2 h3 zero_le_one
      _ = 1 := one_mul 1
  · unfold constU4half
    positivity

/-- Each summand `i < n` of `termU4W` lies in the class `YMem` with amplitude
`constU4half kap Ybr r Ystar δ^n / piL²` times `Ccal i (r + 2) Ccal (n - 1 - i) (r + 2)`, given the
invariants of the earlier levels. -/
private theorem summandW_mem_U4 (C : LevelData) {kinv : ℝ → ℝ} {kap : ℕ → ℝ} {Ybr : ℝ}
    (hkap : ∀ r, 0 ≤ kap r) (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv)
    (hYbr : 1 ≤ Ybr) (hY : C.S.Ystar ≤ Ybr * C.S.N ^ (-(7 : ℝ) / 8))
    {F : ℕ → Pair} {n : ℕ} (hI : C.Inv F n) {i : ℕ} (hi : i < n) {r : ℕ}
    (hr : r + 2 * n + 1 ≤ C.rstar) :
    YMem C.D C.S.wt (constU4half kap Ybr r * (C.S.Ystar * C.S.delta ^ n * (C.S.piL ^ 2)⁻¹)
        * (C.K.Ccal i (r + 2) * C.K.Ccal (n - 1 - i) (r + 2))) r
      (fun x ↦
        C.S.N * (dd Ltr.s.vec (C.Psi kinv (F i).2) x *
          dd Ltr.s.vec (dperp C.S.p (F (n - 1 - i)).2) x
        - dd Ltr.s.vec (dd Ltr.s.vec (F (n - 1 - i)).2) x *
          C.Psi kinv (dperp C.S.p (F i).2) x)) := by
  have hWq : YMem C.D C.S.wt (C.ampV (n - 1 - i) (r + 2)) (r + 2) (F (n - 1 - i)).2 :=
    ((hI (n - 1 - i) (by omega)).memW (r + 2) (by omega)).toYMem
  exact summand_mem_U4 C hkap hk hYbr hY hi (by omega) ((hI i hi).memW (r + 2) (by omega))
    (c := C.K.Ccal (n - 1 - i) (r + 2)) rfl (C.K.Ccal_nonneg _ _) (hWq.dperp C.S.p).dd_s
    hWq.dd_s.dd_s

/-- Each summand `i < n - 1` of `termU4Z` lies in the class `YMem` with amplitude
`constU4half kap Ybr r Ystar δ^n / piL²` times `Ccal i (r + 2) Ccalp (n - 1 - i) (r + 2)`, given the
invariants of the earlier levels and of the corrections. -/
private theorem summandZ_mem_U4 (C : LevelData) {kinv : ℝ → ℝ} {kap : ℕ → ℝ} {Ybr : ℝ}
    (hkap : ∀ r, 0 ≤ kap r) (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv)
    (hYbr : 1 ≤ Ybr) (hY : C.S.Ystar ≤ Ybr * C.S.N ^ (-(7 : ℝ) / 8))
    {F : ℕ → Pair} {n : ℕ} (hI : C.Inv F n) (hZ : C.InvZ F n) {i : ℕ} (hi : i < n - 1) {r : ℕ}
    (hr : r + 2 * n + 1 ≤ C.rstar) :
    YMem C.D C.S.wt (constU4half kap Ybr r * (C.S.Ystar * C.S.delta ^ n * (C.S.piL ^ 2)⁻¹)
        * (C.K.Ccal i (r + 2) * C.K.Ccalp (n - 1 - i) (r + 2))) r
      (fun x ↦ C.S.N * (dd Ltr.s.vec (C.Psi kinv (F i).2) x * dperp C.S.p (C.calZ F (n - 1 - i)) x
        - dd Ltr.s.vec (C.calZ F (n - 1 - i)) x * C.Psi kinv (dperp C.S.p (F i).2) x)) := by
  have hwt : ∀ t ∈ C.D.I, 0 ≤ C.S.wt t := fun t ht ↦ C.D.wt_nonneg ht
  have hZq : YMem C.D C.S.wt (C.ampZ (n - 1 - i) (r + 2)) (r + 1) (C.calZ F (n - 1 - i)) :=
    ((hZ (n - 1 - i) (by omega) (by omega)).1 (r + 2) (by omega)).mono hwt le_rfl (by omega)
  exact summand_mem_U4 C hkap hk hYbr hY (by omega) (by omega)
    ((hI i (by omega)).memW (r + 2) (by omega)) (c := C.K.Ccalp (n - 1 - i) (r + 2)) rfl
    (C.K.Ccalp_nonneg _ _) (hZq.dperp C.S.p) hZq.dd_s

/-- A sum of U4 summands with weights `Ccal i (r + 2) * c i` lies in the class of
`constU4half * ampS m r` once those weights sum to at most `SBracket m r`. -/
private theorem sum_mem_U4 (C : LevelData) {kap : ℕ → ℝ} {Ybr : ℝ} (hkap : ∀ r, 0 ≤ kap r)
    (hYbr : 1 ≤ Ybr) {m r : ℕ} (s : Finset ℕ) {c : ℕ → ℝ} {g : ℕ → P3 → ℝ}
    (hg : ∀ i ∈ s, YMem C.D C.S.wt (constU4half kap Ybr r *
      (C.S.Ystar * C.S.delta ^ (m + 1) * (C.S.piL ^ 2)⁻¹) * (C.K.Ccal i (r + 2) * c i)) r (g i))
    (hsum : ∑ i ∈ s, C.K.Ccal i (r + 2) * c i ≤ C.SBracket m r) (hc : ∀ i, 0 ≤ c i) :
    YMem C.D C.S.wt (constU4half kap Ybr r * C.ampS m r) r (fun x ↦ ∑ i ∈ s, g i x) := by
  have hwt : ∀ t ∈ C.D.I, 0 ≤ C.S.wt t := fun t ht ↦ C.D.wt_nonneg ht
  have hYs := C.S.Ystar_pos
  have hδ := C.S.delta_pos
  have hP := C.S.piL_pos
  have hkr := hkap (r + 1)
  have hK : 0 ≤ constU4half kap Ybr r * (C.S.Ystar * C.S.delta ^ (m + 1) * (C.S.piL ^ 2)⁻¹) := by
    cas
  refine (YMem.sum s _ g hwt (fun i _ ↦ mul_nonneg hK (mul_nonneg (C.K.Ccal_nonneg _ _) (hc i)))
    hg).mono hwt ?_ le_rfl
  rw [← Finset.mul_sum]
  unfold LevelData.ampS
  calc _ ≤ constU4half kap Ybr r * (C.S.Ystar * C.S.delta ^ (m + 1) * (C.S.piL ^ 2)⁻¹) *
        C.SBracket m r :=
        mul_le_mul_of_nonneg_left hsum hK
    _ = _ := by ring

/-- `termU4W` obeys the leaf bound `TermLeafS` with row constants `constU4half kap Ybr`, when `kinv`
lies in the time class with amplitude `kap r` and `Ystar ≤ Ybr N^(-7/8)`. -/
private theorem leafS_termU4W (C : LevelData) {kinv : ℝ → ℝ} {kap : ℕ → ℝ} {Ybr : ℝ}
    (hkap : ∀ r, 0 ≤ kap r) (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv)
    (hYbr : 1 ≤ Ybr) (hY : C.S.Ystar ≤ Ybr * C.S.N ^ (-(7 : ℝ) / 8)) :
    C.TermLeafS (termU4W C kinv) (constU4half kap Ybr) := by
  intro F n hn hI hZ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  constructor
  · intro r hr
    exact sum_mem_U4 C hkap hYbr (Finset.range (m + 1))
      (fun i hi ↦ summandW_mem_U4 C hkap hk hYbr hY hI (Finset.mem_range.1 hi) hr)
      (sumCcal_le_SBracket_U4 C m r) (fun _ ↦ C.K.Ccal_nonneg _ _)
  · intro hg x hs hx
    simp only [termU4W]
    refine Finset.sum_eq_zero (fun i hi ↦ ?_)
    have hi' := Finset.mem_range.1 hi
    have h1 : dd Ltr.s.vec (dperp C.S.p (F (m + 1 - 1 - i)).2) x = 0 :=
      ((LeafT2Aux.dperp_flatCore C.S.p (fun k ↦
        (hI (m + 1 - 1 - i) (by omega)).coreW (by omega) k)).dd Ltr.s.vec) x hs hx
    have h2 : C.Psi kinv (dperp C.S.p (F i).2) x = 0 :=
      (flatPsi_U4 C kinv (LeafT2Aux.dperp_flatCore C.S.p (fun k ↦
        (hI i hi').coreW (by omega) k))) x hs hx
    rw [h1, h2]
    ring

/-- `termU4Z` obeys the leaf bound `TermLeafS` with row constants `constU4half kap Ybr`, under the
hypotheses of `leafS_termU4W`. -/
private theorem leafS_termU4Z (C : LevelData) {kinv : ℝ → ℝ} {kap : ℕ → ℝ} {Ybr : ℝ}
    (hkap : ∀ r, 0 ≤ kap r) (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv)
    (hYbr : 1 ≤ Ybr) (hY : C.S.Ystar ≤ Ybr * C.S.N ^ (-(7 : ℝ) / 8)) :
    C.TermLeafS (termU4Z C kinv) (constU4half kap Ybr) := by
  intro F n hn hI hZ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  constructor
  · intro r hr
    exact sum_mem_U4 C hkap hYbr (Finset.range (m + 1 - 1))
      (fun i hi ↦ summandZ_mem_U4 C hkap hk hYbr hY hI hZ (Finset.mem_range.1 hi) hr)
      (sumCcalp_le_SBracket_U4 C m r) (fun _ ↦ C.K.Ccalp_nonneg _ _)
  · intro hg x hs hx
    simp only [termU4Z]
    refine Finset.sum_eq_zero (fun i hi ↦ ?_)
    have hi' := Finset.mem_range.1 hi
    have h1 : dperp C.S.p (C.calZ F (m + 1 - 1 - i)) x = 0 :=
      (((hZ (m + 1 - 1 - i) (by omega) (by omega)).2 (by omega)).dd
        (dirA (Mat2.perp C.S.p))) x hs hx
    have h2 : C.Psi kinv (dperp C.S.p (F i).2) x = 0 :=
      (flatPsi_U4 C kinv (LeafT2Aux.dperp_flatCore C.S.p (fun k ↦
        (hI i (by omega)).coreW (by omega) k))) x hs hx
    rw [h1, h2]
    ring

/-- The `U4` term obeys the leaf bound `TermLeafS` with row constants `constU4 kap Ybr`, when `kinv`
lies in the time class with amplitude `kap r` and `Ystar ≤ Ybr N^(-7/8)`. -/
private theorem leafS_U4 (C : LevelData) {kinv : ℝ → ℝ} {kap : ℕ → ℝ} {Ybr : ℝ}
    (hkap : ∀ r, 0 ≤ kap r) (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv)
    (hYbr : 1 ≤ Ybr) (hY : C.S.Ystar ≤ Ybr * C.S.N ^ (-(7 : ℝ) / 8)) :
    C.TermLeafS (termU4 C kinv) (constU4 kap Ybr) :=
  LevelData.TermLeafS.add C (leafS_termU4W C hkap hk hYbr hY) (leafS_termU4Z C hkap hk hYbr hY)

/-- `leafS_U4` with the amplitude ratio `Ybr` of the level data, for which `Ystar ≤ Ybr N^(-7/8)` is
part of the data. -/
theorem leafS_U4_ofLayer (C : LevelData) {kinv : ℝ → ℝ} {kap : ℕ → ℝ}
    (hkap : ∀ r, 0 ≤ kap r) (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv) :
    C.TermLeafS (termU4 C kinv) (constU4 kap C.U.Ybr) :=
  leafS_U4 C hkap hk C.U.one_le_Ybr C.hYstar

/-- Directional derivatives of a smooth function commute on the slab. -/
theorem dd_comm_U4 {D : Frame} {φ : P3 → ℝ} (hφ : ContDiffOn ℝ ∞ φ D.slab) (u v : P3) :
    EqOn (dd u (dd v φ)) (dd v (dd u φ)) D.slab := by
  intro x hx
  have hcd : ContDiffAt ℝ 2 φ x :=
    (hφ.contDiffAt (D.isOpen_slab.mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hcd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsym : IsSymmSndFDerivAt ℝ φ x := hcd.isSymmSndFDerivAt (by simp)
  have h1 : dd u (dd v φ) x = fderiv ℝ (fderiv ℝ φ) x u v := by
    unfold dd; rw [fderiv_clm_apply hd (differentiableAt_const v)]; simp
  have h2 : dd v (dd u φ) x = fderiv ℝ (fderiv ℝ φ) x v u := by
    unfold dd; rw [fderiv_clm_apply hd (differentiableAt_const u)]; simp
  rw [h1, h2, hsym.eq u v]

/-- A product summand `N (A B - C D)` has parity `ε` when the parities of `A` and `B`, and of `C`
and `D`, multiply to `ε`. -/
private theorem parity_summand_U4 {L : P3 →L[ℝ] P3} {ε a b c d : ℝ} {A B Cf Df : P3 → ℝ} (N : ℝ)
    (hA : HasParity L a A) (hB : HasParity L b B) (hC : HasParity L c Cf) (hD : HasParity L d Df)
    (h1 : a * b = ε) (h2 : c * d = ε) :
    HasParity L ε (fun x ↦ N * (A x * B x - Cf x * Df x)) := by
  intro x
  change N * (A (L x) * B (L x) - Cf (L x) * Df (L x)) = ε • (N * (A x * B x - Cf x * Df x))
  rw [hA x, hB x, hC x, hD x]
  simp only [smul_eq_mul]
  rw [show a * A x * (b * B x) = (a * b) * (A x * B x) by ring,
    show c * Cf x * (d * Df x) = (c * d) * (Cf x * Df x) by ring, h1, h2]
  ring

/-- Phase parity of a `U4` summand from the source level and the parities of its two
partner factors. -/
private theorem phase_parity_summand (C : LevelData) (kinv : ℝ → ℝ) {F : ℕ → Pair} {i : ℕ}
    (hPi : LevelData.ParityOK F i) {B Cf : P3 → ℝ} {b c ε : ℝ}
    (hB : HasParity sNegL b B) (hC : HasParity sNegL c Cf)
    (h1 : -Cascade.epsSign i * b = ε) (h2 : c * Cascade.epsSign i = ε) :
    HasParity sNegL ε (fun x ↦ C.S.N *
      (dd Ltr.s.vec (C.Psi kinv (F i).2) x * B x - Cf x * C.Psi kinv (dperp C.S.p (F i).2) x)) := by
  refine parity_summand_U4 C.S.N ?_ hB hC ?_ h1 h2
  · simpa only [neg_neg] using
      (LeafT1Aux.psiS_T1 C kinv hPi.sW hPi.pW).dd_reversed sNegL_sNegL
        (by simp [LeafT1Aux.lsign_ne_zero_T1]) sNegL_vec_s
  · simpa only [neg_neg, dperp] using LeafT1Aux.psiS_T1 C kinv
      (hPi.sW.dd_fixed sNegL_sNegL (by simp [LeafT1Aux.lsign_ne_zero_T1])
        (LeafT2Aux.sNegL_dirA (Mat2.perp C.S.p))) (hPi.pW.dd _)

/-- Slow parity of a `U4` summand from the source level and the parities of its two
partner factors. -/
private theorem slow_parity_summand (C : LevelData) (kinv : ℝ → ℝ) {F : ℕ → Pair} {i : ℕ}
    (hPi : LevelData.ParityOK F i) {B Cf : P3 → ℝ} {b c ε : ℝ}
    (hB : HasParity aNegL b B) (hC : HasParity aNegL c Cf)
    (h1 : Cascade.epsSign i * b = ε) (h2 : c * -Cascade.epsSign i = ε) :
    HasParity aNegL ε (fun x ↦ C.S.N *
      (dd Ltr.s.vec (C.Psi kinv (F i).2) x * B x - Cf x * C.Psi kinv (dperp C.S.p (F i).2) x)) :=
  parity_summand_U4 C.S.N
    ((LeafT1Aux.psiA_T1 C kinv hPi.aW).dd_fixed aNegL_aNegL
      (LeafT1Aux.lsign_ne_zero_T1 i) aNegL_vec_s) hB hC
    (LeafT1Aux.psiA_T1 C kinv (hPi.aW.dd_reversed aNegL_aNegL
      (LeafT1Aux.lsign_ne_zero_T1 i) (LeafT2Aux.aNegL_dirA (Mat2.perp C.S.p)))) h1 h2

/-- A product summand `N (A B - C D)` of `s` periodic factors is `s` periodic. -/
private theorem periodic_summand_U4 {A B Cf Df : P3 → ℝ} (N : ℝ) (hA : SPeriodic A)
    (hB : SPeriodic B) (hC : SPeriodic Cf) (hD : SPeriodic Df) :
    SPeriodic (fun x ↦ N * (A x * B x - Cf x * Df x)) := by
  intro x
  change N * (A (x + sPer) * B (x + sPer) - Cf (x + sPer) * Df (x + sPer)) =
      N * (A x * B x - Cf x * Df x)
  rw [hA x, hB x, hC x, hD x]

/-- `termU4W` at level `n` has sign `epsSign n` under `s ↦ -s`, given the parities of the earlier
levels. -/
private theorem termU4W_sParity (C : LevelData) (kinv : ℝ → ℝ) {F : ℕ → Pair} {n : ℕ}
    (hP : ∀ j < n, LevelData.ParityOK F j) :
    HasParity sNegL (Cascade.epsSign n) (termU4W C kinv F n) := by
  refine Framework.Cascade.HasParity.fsum (Finset.range n) (fun i hi ↦ ?_)
  have hi' := Finset.mem_range.1 hi
  have key := ParityCalculus.eps_pair1_56A (i := i) (j := n - 1 - i) (n := n) (by omega)
  refine phase_parity_summand C kinv (hP i hi')
    ((((hP (n - 1 - i) (by omega)).sW.dd_fixed sNegL_sNegL (by simp [LeafT1Aux.lsign_ne_zero_T1])
      (LeafT2Aux.sNegL_dirA (Mat2.perp C.S.p))).dd_reversed sNegL_sNegL
        (by simp [LeafT1Aux.lsign_ne_zero_T1]) sNegL_vec_s))
    ((((hP (n - 1 - i) (by omega)).sW.dd_reversed sNegL_sNegL (by simp [LeafT1Aux.lsign_ne_zero_T1])
      sNegL_vec_s).dd_reversed sNegL_sNegL (by simp [LeafT1Aux.lsign_ne_zero_T1]) sNegL_vec_s))
    (by linear_combination (-1 : ℝ) * key) (by linear_combination (-1 : ℝ) * key)

/-- `termU4W` at level `n` has sign `epsSign n` under `a ↦ -a`, given the parities of the earlier
levels. -/
private theorem termU4W_aParity (C : LevelData) (kinv : ℝ → ℝ) {F : ℕ → Pair} {n : ℕ}
    (hP : ∀ j < n, LevelData.ParityOK F j) :
      HasParity aNegL (Cascade.epsSign n) (termU4W C kinv F n) := by
  refine Framework.Cascade.HasParity.fsum (Finset.range n) (fun i hi ↦ ?_)
  have hi' := Finset.mem_range.1 hi
  have key := ParityCalculus.eps_pair1_56A (i := i) (j := n - 1 - i) (n := n) (by omega)
  refine slow_parity_summand C kinv (hP i hi')
    ((((hP (n - 1 - i) (by omega)).aW.dd_reversed aNegL_aNegL (LeafT1Aux.lsign_ne_zero_T1 _)
      (LeafT2Aux.aNegL_dirA (Mat2.perp C.S.p))).dd_fixed aNegL_aNegL
        (by simp [LeafT1Aux.lsign_ne_zero_T1]) aNegL_vec_s))
    ((((hP (n - 1 - i) (by omega)).aW.dd_fixed aNegL_aNegL (LeafT1Aux.lsign_ne_zero_T1 _)
      aNegL_vec_s).dd_fixed aNegL_aNegL (LeafT1Aux.lsign_ne_zero_T1 _) aNegL_vec_s))
    (by linear_combination (-1 : ℝ) * key) (by linear_combination (-1 : ℝ) * key)

/-- `termU4W` is `s` periodic when the earlier levels are. -/
private theorem termU4W_periodic (C : LevelData) (kinv : ℝ → ℝ) {F : ℕ → Pair} {n : ℕ}
    (hP : ∀ j < n, LevelData.ParityOK F j) : SPeriodic (termU4W C kinv F n) := by
  refine CascadeClasses.SPeriodic.fsum (Finset.range n) (fun i hi ↦ ?_)
  have hi' := Finset.mem_range.1 hi
  exact periodic_summand_U4 C.S.N ((LeafT1Aux.psiPer_T1 C kinv (hP i hi').pW).dd _)
    (((hP (n - 1 - i) (by omega)).pW.dd _).dd _) (((hP (n - 1 - i) (by omega)).pW.dd _).dd _)
    (LeafT1Aux.psiPer_T1 C kinv ((hP i hi').pW.dd _))

/-- `termU4Z` at level `n` has sign `epsSign n` under `s ↦ -s`, given the parities of the earlier
levels and of their corrections. -/
private theorem termU4Z_sParity (C : LevelData) (kinv : ℝ → ℝ) {F : ℕ → Pair} {n : ℕ}
    (hP : ∀ j < n, LevelData.ParityOK F j)
    (hZs : ∀ q, 1 ≤ q → q < n → HasParity sNegL (Cascade.epsSign q) (C.calZ F q)) :
    HasParity sNegL (Cascade.epsSign n) (termU4Z C kinv F n) := by
  refine Framework.Cascade.HasParity.fsum (Finset.range (n - 1)) (fun i hi ↦ ?_)
  have hi' := Finset.mem_range.1 hi
  have key := ParityCalculus.eps_pair1_56A (i := i) (j := n - 1 - i) (n := n) (by omega)
  refine phase_parity_summand C kinv (hP i (by omega))
    ((hZs (n - 1 - i) (by omega) (by omega)).dd_fixed sNegL_sNegL (LeafT1Aux.lsign_ne_zero_T1 _)
      (LeafT2Aux.sNegL_dirA (Mat2.perp C.S.p)))
    ((hZs (n - 1 - i) (by omega) (by omega)).dd_reversed sNegL_sNegL
      (LeafT1Aux.lsign_ne_zero_T1 _) sNegL_vec_s)
    (by linear_combination (-1 : ℝ) * key) (by linear_combination (-1 : ℝ) * key)

/-- `termU4Z` at level `n` has sign `epsSign n` under `a ↦ -a`, given the parities of the earlier
levels and of their corrections. -/
private theorem termU4Z_aParity (C : LevelData) (kinv : ℝ → ℝ) {F : ℕ → Pair} {n : ℕ}
    (hP : ∀ j < n, LevelData.ParityOK F j)
    (hZa : ∀ q, 1 ≤ q → q < n → HasParity aNegL (Cascade.epsSign q) (C.calZ F q)) :
    HasParity aNegL (Cascade.epsSign n) (termU4Z C kinv F n) := by
  refine Framework.Cascade.HasParity.fsum (Finset.range (n - 1)) (fun i hi ↦ ?_)
  have hi' := Finset.mem_range.1 hi
  have key := ParityCalculus.eps_pair1_56A (i := i) (j := n - 1 - i) (n := n) (by omega)
  refine slow_parity_summand C kinv (hP i (by omega))
    ((hZa (n - 1 - i) (by omega) (by omega)).dd_reversed aNegL_aNegL (LeafT1Aux.lsign_ne_zero_T1 _)
      (LeafT2Aux.aNegL_dirA (Mat2.perp C.S.p)))
    ((hZa (n - 1 - i) (by omega) (by omega)).dd_fixed aNegL_aNegL
      (LeafT1Aux.lsign_ne_zero_T1 _) aNegL_vec_s)
    (by linear_combination (-1 : ℝ) * key) (by linear_combination (-1 : ℝ) * key)

/-- `termU4Z` is `s` periodic when the earlier levels and their corrections are. -/
private theorem termU4Z_periodic (C : LevelData) (kinv : ℝ → ℝ) {F : ℕ → Pair} {n : ℕ}
    (hP : ∀ j < n, LevelData.ParityOK F j) (hZp : ∀ q, 1 ≤ q → q < n → SPeriodic (C.calZ F q)) :
    SPeriodic (termU4Z C kinv F n) := by
  refine CascadeClasses.SPeriodic.fsum (Finset.range (n - 1)) (fun i hi ↦ ?_)
  have hi' := Finset.mem_range.1 hi
  exact periodic_summand_U4 C.S.N ((LeafT1Aux.psiPer_T1 C kinv (hP i (by omega)).pW).dd _)
    ((hZp (n - 1 - i) (by omega) (by omega)).dd _) ((hZp (n - 1 - i) (by omega) (by omega)).dd _)
    (LeafT1Aux.psiPer_T1 C kinv ((hP i (by omega)).pW.dd _))

/-- The `U4` term at level `n` has sign `epsSign n` under `s ↦ -s`. -/
private theorem sParity_U4 (C : LevelData) (kinv : ℝ → ℝ) {F : ℕ → Pair} {n : ℕ}
    (hP : ∀ j < n, LevelData.ParityOK F j)
    (hZs : ∀ q, 1 ≤ q → q < n → HasParity sNegL (Cascade.epsSign q) (C.calZ F q)) :
    HasParity sNegL (Cascade.epsSign n) (termU4 C kinv F n) :=
  (termU4W_sParity C kinv hP).add (termU4Z_sParity C kinv hP hZs)

/-- The `U4` term at level `n` has sign `epsSign n` under `a ↦ -a`. -/
private theorem aParity_U4 (C : LevelData) (kinv : ℝ → ℝ) {F : ℕ → Pair} {n : ℕ}
    (hP : ∀ j < n, LevelData.ParityOK F j)
    (hZa : ∀ q, 1 ≤ q → q < n → HasParity aNegL (Cascade.epsSign q) (C.calZ F q)) :
    HasParity aNegL (Cascade.epsSign n) (termU4 C kinv F n) :=
  (termU4W_aParity C kinv hP).add (termU4Z_aParity C kinv hP hZa)

/-- The `U4` term is `s` periodic when the earlier levels and their corrections are. -/
private theorem periodic_U4 (C : LevelData) (kinv : ℝ → ℝ) {F : ℕ → Pair} {n : ℕ}
    (hP : ∀ j < n, LevelData.ParityOK F j) (hZp : ∀ q, 1 ≤ q → q < n → SPeriodic (C.calZ F q)) :
    SPeriodic (termU4 C kinv F n) :=
  (termU4W_periodic C kinv hP).add (termU4Z_periodic C kinv hP hZp)

/-- The `U4` term has the parity and periodicity of a vorticity source of its level
(`TermParityOmega` with the corrections `C.calZ`). -/
theorem parity_U4 (C : LevelData) (kinv : ℝ → ℝ) :
    LevelData.TermParityOmega C.calZ (termU4 C kinv) := by
  intro F n _ hP hZ
  exact ⟨sParity_U4 C kinv hP (fun q h1 h2 ↦ (hZ q h1 h2).1),
    aParity_U4 C kinv hP (fun q h1 h2 ↦ (hZ q h1 h2).2.1),
    periodic_U4 C kinv hP (fun q h1 h2 ↦ (hZ q h1 h2).2.2)⟩

end AffineCore.Construction.Cascade.LeafU4Aux
