/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Framework.LevelsParity
import AffineCore.Cascade.Framework.Brackets
import AffineCore.Cascade.Construction.LeafT1Aux
import CAS.CEGA

/-!
# The `U5` leaf of the cascade

The slow transport term of the vorticity source at level `n` is a sum of slow brackets `brA` of the
stream function of a level `i` with the `s` derivative of the vorticity of level `q` and with the
correction `calZ` of level `q`, over `i + q = n - 2`. `leafS_U5_guarded` puts it in the level class
`TermLeafS` with row constants `rowU5`, and `parity_U5` gives it the parity of a vorticity source of
its level. The parity lemmas for the stream function of a level (`sParity_Psi_level`,
`aParity_Psi_level`) are reused by the other leaves.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology

namespace AffineCore.Construction.Cascade.LeafU5Aux

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The bracket `brA` of the stream function of level `i` with the `s` derivative of the vorticity
of level `q`. -/
@[expose] def termU5W (C : LevelData) (kinv : ℝ → ℝ) (F : ℕ → Pair) (i q : ℕ) (x : P3) : ℝ :=
  brA (C.Psi kinv (F i).2) (dd Ltr.s.vec (F q).2) x

/-- The bracket `brA` of the stream function of level `i` with the correction `calZ` of level `q`.
-/
@[expose] def termU5Z (C : LevelData) (kinv : ℝ → ℝ) (F : ℕ → Pair) (i q : ℕ) (x : P3) : ℝ :=
  brA (C.Psi kinv (F i).2) (C.calZ F q) x

/-- The slow transport term of the vorticity source at level `n`: the sums of `termU5W` and
`termU5Z` over the pairs `i + q = n - 2`. -/
@[expose] def termU5 (C : LevelData) (kinv : ℝ → ℝ) (F : ℕ → Pair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ (∑ i ∈ Finset.range (n - 1), termU5W C kinv F i (n - 1 - 1 - i) x)
    + ∑ i ∈ Finset.range (n - 1 - 1), termU5Z C kinv F i (n - 1 - 1 - i) x

/-- The constant of one bracket at order `r`, from the bound `kap (r + 3)` on `kinv`. -/
def gconst (kap : ℕ → ℝ) (r : ℕ) : ℝ := 2 * 2 ^ r * (π / 2 * 2 ^ (r + 3) * kap (r + 3))

/-- The row constants of the `U5` leaf, `gconst` times the amplitude ratio `Ybr`. -/
@[expose] def rowU5 (kap : ℕ → ℝ) (Ybr : ℝ) (r : ℕ) : ℝ :=
  2 * 2 ^ r * (π / 2 * 2 ^ (r + 3) * kap (r + 3)) * Ybr

/-- The size `Ystar² ℓ⁻² (N σ)⁻¹ δ^p` of a bracket of two levels whose indices add up to `p`. -/
def escale (C : LevelData) (p : ℕ) : ℝ :=
  C.S.Ystar ^ 2 * C.S.ell⁻¹ ^ 2 * (C.S.N * C.S.sigma)⁻¹ * C.S.delta ^ p

/-- The bracket constants are nonnegative. -/
private theorem gconst_nonneg {kap : ℕ → ℝ} (hkap : ∀ r, 0 ≤ kap r) (r : ℕ) : 0 ≤ gconst kap r := by
  unfold gconst; have := hkap (r + 3); positivity

/-- The bracket size `escale` is nonnegative. -/
private theorem escale_nonneg (C : LevelData) (p : ℕ) : 0 ≤ escale C p := by
  unfold escale
  have hN := C.S.N_pos; have hσ := C.S.sigma_pos; have hδ := C.S.delta_pos
  have hY := C.S.Ystar_pos; have hl := C.S.ellInv_pos
  positivity

/-- A bracket `termU5W` of levels `i` and `q` lies in the class `YMem` at order `r` with amplitude
`gconst kap r Ccal i (r + 3) Ccal q (r + 3) escale (i + q)`, from the class bounds of the two
vorticities at order `r + 3`. -/
private theorem termU5W_mem_guarded (C : LevelData) {kinv : ℝ → ℝ} {kap : ℕ → ℝ}
    (hkap : ∀ r, 0 ≤ kap r)
    (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv) {F : ℕ → Pair} {i q r : ℕ}
    (hWi : Y0Mem C.D C.S.wt (C.ampV i (r + 3)) (r + 3) (F i).2)
    (hWq : Y0Mem C.D C.S.wt (C.ampV q (r + 3)) (r + 3) (F q).2) (hr : r + 3 ≤ C.rstar) :
    YMem C.D C.S.wt (gconst kap r * (C.K.Ccal i (r + 3) * C.K.Ccal q (r + 3)) * escale C (i + q))
      r (termU5W C kinv F i q) := by
  have hwt : ∀ t ∈ C.D.I, 0 ≤ C.S.wt t := fun t ht ↦ C.D.wt_nonneg ht
  have hΨ := (C.psi_mem (hk (r + 3) hr) (hkap (r + 3)) hWi).toYMem.mono hwt le_rfl
    (show r + 1 ≤ r + 3 by omega)
  have hW := hWq.toYMem.mono hwt le_rfl (show r + 1 + 1 ≤ r + 3 by omega)
  refine (hΨ.brA' hW.dd_s).mono hwt (le_of_eq ?_) le_rfl
  unfold gconst escale LevelData.ampV
  ring

/-- A bracket `termU5Z` of level `i` with the correction of level `q` lies in the class `YMem` with
amplitude `gconst kap r Ccal i (r + 3) Ccalp q (r + 3) escale (i + q)`. -/
private theorem termU5Z_mem_guarded (C : LevelData) {kinv : ℝ → ℝ} {kap : ℕ → ℝ}
    (hkap : ∀ r, 0 ≤ kap r)
    (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv) {F : ℕ → Pair} {i q r : ℕ}
    (hWi : Y0Mem C.D C.S.wt (C.ampV i (r + 3)) (r + 3) (F i).2)
    (hZq : YMem C.D C.S.wt (C.ampZ q (r + 3)) (r + 3) (C.calZ F q)) (hr : r + 3 ≤ C.rstar) :
    YMem C.D C.S.wt (gconst kap r * (C.K.Ccal i (r + 3) * C.K.Ccalp q (r + 3)) * escale C (i + q))
      r (termU5Z C kinv F i q) := by
  have hwt : ∀ t ∈ C.D.I, 0 ≤ C.S.wt t := fun t ht ↦ C.D.wt_nonneg ht
  have hΨ := (C.psi_mem (hk (r + 3) hr) (hkap (r + 3)) hWi).toYMem.mono hwt le_rfl
    (show r + 1 ≤ r + 3 by omega)
  have hZ' := hZq.mono hwt le_rfl (show r + 1 ≤ r + 3 by omega)
  refine (hΨ.brA' hZ').mono hwt (le_of_eq ?_) le_rfl
  unfold gconst escale LevelData.ampV LevelData.ampZ
  ring

/-- The convolution sum
`∑_(i < m) Ccal i (r + 3) (Ccal (m - 1 - i) (r + 3) + Ccalp (m - 1 - i) (r + 3))` is at most the
bracket `SBracket m r`. -/
private theorem conv_le_SBracket (C : LevelData) (m r : ℕ) :
    ∑ i ∈ Finset.range m, C.K.Ccal i (r + 3)
        * (C.K.Ccal (m - 1 - i) (r + 3) + C.K.Ccalp (m - 1 - i) (r + 3)) ≤ C.SBracket m r :=
  (C.parts_le_SBracket m r).2.2.2

/-- For `m ≥ 1` the bracket size `escale (m - 1)` factors as a scale ratio times the source
amplitude `Ystar δ^(m+1) / piL²`. -/
private theorem escale_eq (C : LevelData) {m : ℕ} (hm : 1 ≤ m) :
    escale C (m - 1) = (C.S.Ystar * C.S.piL ^ 2 * C.S.ell⁻¹ ^ 2
        * (C.S.N * C.S.sigma * C.S.delta ^ 2)⁻¹)
      * (C.S.Ystar * C.S.delta ^ (m + 1) * (C.S.piL ^ 2)⁻¹) := by
  unfold escale
  have hN := C.S.N_pos; have hσ := C.S.sigma_pos; have hδ := C.S.delta_pos
  have hP := C.S.piL_pos; have hl := C.S.ell_pos
  have hpow : C.S.delta ^ (m + 1) = C.S.delta ^ (m - 1) * C.S.delta ^ 2 := by cas
  rw [hpow]
  field_simp

/-- The scale ratio `Ystar piL² ℓ⁻² (N σ δ²)⁻¹` is at most `Ybr` when `Ystar ≤ Ybr N^(-7/8)`. -/
private theorem bracket_le (C : LevelData) {Ybr : ℝ} (hYbr : 1 ≤ Ybr)
    (hY : C.S.Ystar ≤ Ybr * C.S.N ^ (-(7 : ℝ) / 8)) :
    C.S.Ystar * C.S.piL ^ 2 * C.S.ell⁻¹ ^ 2 * (C.S.N * C.S.sigma * C.S.delta ^ 2)⁻¹ ≤ Ybr := by
  refine (C.S.bracket_T3 hYbr hY).trans ?_
  have h1 : (C.S.piL ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ C.S.one_le_piL)
  have h2 : C.S.N ^ (-(1 : ℝ) / 8) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos C.S.one_lt_N.le (by norm_num)
  have h3 : 0 ≤ C.S.N ^ (-(1 : ℝ) / 8) := Real.rpow_nonneg C.S.N_pos.le _
  calc Ybr * (C.S.piL ^ 6)⁻¹ * C.S.N ^ (-(1 : ℝ) / 8) ≤ Ybr * 1 * 1 := by gcongr
    _ = Ybr := by ring

/-- The `U5` term obeys the leaf bound `TermLeafS` with row constants `rowU5 kap Ybr`, when `kinv`
lies in the time class with amplitude `kap r` for all orders `r ≤ rstar`. The term vanishes on the
flat core because the slow derivatives of the stream functions do. -/
theorem leafS_U5_guarded (C : LevelData) {kinv : ℝ → ℝ} {kap : ℕ → ℝ}
    (hkap : ∀ r, 0 ≤ kap r) (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv) :
    C.TermLeafS (termU5 C kinv) (rowU5 kap C.U.Ybr) := by
  have hYbr : 1 ≤ C.U.Ybr := C.U.one_le_Ybr
  have hY : C.S.Ystar ≤ C.U.Ybr * C.S.N ^ (-(7 : ℝ) / 8) := C.hYstar
  intro F n hn hI hZ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : m + 1 - 1 = m := by omega
  have hwt : ∀ t ∈ C.D.I, 0 ≤ C.S.wt t := fun t ht ↦ C.D.wt_nonneg ht
  have hfun : termU5 C kinv F (m + 1) = fun x ↦
      (∑ i ∈ Finset.range m, termU5W C kinv F i (m - 1 - i) x)
      + ∑ i ∈ Finset.range (m - 1), termU5Z C kinv F i (m - 1 - i) x := by rfl
  rw [hfun, hm]
  constructor
  · intro r hr
    have hWmem : ∀ j, j < m → Y0Mem C.D C.S.wt (C.ampV j (r + 3)) (r + 3) (F j).2 :=
      fun j hj ↦ (hI j (by omega)).memW (r + 3) (by omega)
    have hZmem : ∀ q, 1 ≤ q → q < m →
        YMem C.D C.S.wt (C.ampZ q (r + 3)) (r + 3) (C.calZ F q) :=
      fun q hq1 hq ↦ (hZ q hq1 (by omega)).1 (r + 3) (by omega)
    have hg := gconst_nonneg hkap r
    have he := escale_nonneg C (m - 1)
    have hsumW := YMem.sum (D := C.D) (ρ := C.S.wt) (n := r) (Finset.range m)
      (fun i ↦ gconst kap r * (C.K.Ccal i (r + 3) * C.K.Ccal (m - 1 - i) (r + 3))
        * escale C (m - 1))
      (fun i x ↦ termU5W C kinv F i (m - 1 - i) x) hwt
      (fun i _ ↦ mul_nonneg (mul_nonneg hg
        (mul_nonneg (C.K.Ccal_nonneg _ _) (C.K.Ccal_nonneg _ _))) he)
      (fun i hi ↦ by
        have hi' : i < m := Finset.mem_range.1 hi
        have h := termU5W_mem_guarded C hkap hk (hWmem i hi') (hWmem (m - 1 - i) (by omega))
          (by omega)
        have heq : i + (m - 1 - i) = m - 1 := by omega
        rw [heq] at h
        exact h)
    have hsumZ := YMem.sum (D := C.D) (ρ := C.S.wt) (n := r) (Finset.range (m - 1))
      (fun i ↦ gconst kap r * (C.K.Ccal i (r + 3) * C.K.Ccalp (m - 1 - i) (r + 3))
        * escale C (m - 1))
      (fun i x ↦ termU5Z C kinv F i (m - 1 - i) x) hwt
      (fun i _ ↦ mul_nonneg (mul_nonneg hg
        (mul_nonneg (C.K.Ccal_nonneg _ _) (C.K.Ccalp_nonneg _ _))) he)
      (fun i hi ↦ by
        have hi' : i < m - 1 := Finset.mem_range.1 hi
        have h := termU5Z_mem_guarded C hkap hk (hWmem i (by omega))
          (hZmem (m - 1 - i) (by omega) (by omega)) (by omega)
        have heq : i + (m - 1 - i) = m - 1 := by omega
        rw [heq] at h
        exact h)
    refine (hsumW.add hsumZ).mono hwt ?_ le_rfl
    have hSB := C.SBracket_nonneg m r
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · subst hm0
      have hT := C.ampS_nonneg 0 r
      have hc : 0 ≤ rowU5 kap C.U.Ybr r := by unfold rowU5; have := hkap (r + 3); positivity
      simp only [Nat.zero_sub, Finset.range_zero, Finset.sum_empty, add_zero]
      positivity
    · have hsub : Finset.range (m - 1) ⊆ Finset.range m := Finset.range_mono (Nat.sub_le m 1)
      have hnn : ∀ i ∈ Finset.range m, 0 ≤ gconst kap r
          * (C.K.Ccal i (r + 3) * C.K.Ccalp (m - 1 - i) (r + 3)) * escale C (m - 1) :=
        fun i _ ↦ mul_nonneg (mul_nonneg hg (mul_nonneg (C.K.Ccal_nonneg _ _)
          (C.K.Ccalp_nonneg _ _))) he
      have hT : 0 ≤ C.S.Ystar * C.S.delta ^ (m + 1) * (C.S.piL ^ 2)⁻¹ := by
        have hδ := C.S.delta_pos; have hY := C.S.Ystar_pos; have hP := C.S.piL_pos
        positivity
      calc (∑ i ∈ Finset.range m, gconst kap r
              * (C.K.Ccal i (r + 3) * C.K.Ccal (m - 1 - i) (r + 3)) * escale C (m - 1))
            + ∑ i ∈ Finset.range (m - 1), gconst kap r
              * (C.K.Ccal i (r + 3) * C.K.Ccalp (m - 1 - i) (r + 3)) * escale C (m - 1)
          ≤ (∑ i ∈ Finset.range m, gconst kap r
              * (C.K.Ccal i (r + 3) * C.K.Ccal (m - 1 - i) (r + 3)) * escale C (m - 1))
            + ∑ i ∈ Finset.range m, gconst kap r
              * (C.K.Ccal i (r + 3) * C.K.Ccalp (m - 1 - i) (r + 3)) * escale C (m - 1) := by
            exact add_le_add le_rfl
              (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ ↦ hnn i hi))
        _ = gconst kap r * escale C (m - 1) * ∑ i ∈ Finset.range m, C.K.Ccal i (r + 3)
              * (C.K.Ccal (m - 1 - i) (r + 3) + C.K.Ccalp (m - 1 - i) (r + 3)) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ ↦ by ring)
        _ ≤ gconst kap r * escale C (m - 1) * C.SBracket m r :=
            mul_le_mul_of_nonneg_left (conv_le_SBracket C m r) (mul_nonneg hg he)
        _ = gconst kap r * ((C.S.Ystar * C.S.piL ^ 2 * C.S.ell⁻¹ ^ 2
              * (C.S.N * C.S.sigma * C.S.delta ^ 2)⁻¹)
              * (C.S.Ystar * C.S.delta ^ (m + 1) * (C.S.piL ^ 2)⁻¹)) * C.SBracket m r := by
            rw [escale_eq C hmpos]
        _ ≤ gconst kap r * (C.U.Ybr * (C.S.Ystar * C.S.delta ^ (m + 1) * (C.S.piL ^ 2)⁻¹))
              * C.SBracket m r := by
            have := bracket_le C hYbr hY
            gcongr
        _ = rowU5 kap C.U.Ybr r * C.ampS m r := by
            unfold rowU5 gconst LevelData.ampS
            ring
  · intro hg x hs hx
    have hΨ0 : ∀ i, i < m → ∀ k, dd (Ltr.a k).vec (C.Psi kinv (F i).2) x = 0 :=
      fun i hi k ↦ (C.psi_core (hk 0 (Nat.zero_le _)) ((hI i (by omega)).memW 0 (by omega))
        ((hI i (by omega)).coreW (by omega)) k) x hs hx
    have s1 : ∑ i ∈ Finset.range m, termU5W C kinv F i (m - 1 - i) x = 0 :=
      Finset.sum_eq_zero (fun i hi ↦ by
        have hi' : i < m := Finset.mem_range.1 hi
        simp only [termU5W, brA, hΨ0 i hi' 0, hΨ0 i hi' 1]
        ring)
    have s2 : ∑ i ∈ Finset.range (m - 1), termU5Z C kinv F i (m - 1 - i) x = 0 :=
      Finset.sum_eq_zero (fun i hi ↦ by
        have hi' : i < m - 1 := Finset.mem_range.1 hi
        simp only [termU5Z, brA, hΨ0 i (by omega) 0, hΨ0 i (by omega) 1]
        ring)
    simp only [s1, s2, add_zero]

open AffineCore.Framework.Cascade.LevelData

/-- `epsSign (i + j) = epsSign i * epsSign j`. -/
private theorem lsign_add (i j : ℕ) :
    Cascade.epsSign (i + j) = Cascade.epsSign i * Cascade.epsSign j :=
  pow_add _ i j

/-- `epsSign i * epsSign q = epsSign n` when `i + q + 2 = n`. -/
private theorem lsign_split {i q n : ℕ} (h : i + q + 1 + 1 = n) :
    Cascade.epsSign i * Cascade.epsSign q = Cascade.epsSign n := by
  rw [← lsign_add, ← h]
  unfold Cascade.epsSign
  ring

/-- The stream function of the vorticity of a level `i` with its parities has sign `epsSign i` under
`s ↦ -s`. -/
theorem sParity_Psi_level (C : LevelData) (kinv : ℝ → ℝ) {F : ℕ → Pair} {i : ℕ} (h : ParityOK F i) :
    HasParity sNegL (Cascade.epsSign i) (C.Psi kinv (F i).2) := by
  have := LeafT1Aux.psiS_T1 C kinv h.sW h.pW
  rwa [neg_neg] at this

/-- The stream function of the vorticity of a level `i` with its parities has sign `epsSign i` under
`a ↦ -a`. -/
theorem aParity_Psi_level (C : LevelData) (kinv : ℝ → ℝ) {F : ℕ → Pair} {i : ℕ} (h : ParityOK F i) :
    HasParity aNegL (Cascade.epsSign i) (C.Psi kinv (F i).2) :=
  LeafT1Aux.psiA_T1 C kinv h.aW

/-- Under `s ↦ -s` the bracket `brA Ψ Φ` has sign `εΨ εΦ` when `Ψ` and `Φ` have the nonzero signs
`εΨ` and `εΦ`. -/
theorem sParity_brA {εΨ εΦ : ℝ} (hεΨ : εΨ ≠ 0) (hεΦ : εΦ ≠ 0) {Ψ Φ : P3 → ℝ}
    (hΨ : HasParity sNegL εΨ Ψ) (hΦ : HasParity sNegL εΦ Φ) :
    HasParity sNegL (εΨ * εΦ) (brA Ψ Φ) := by
  intro x
  have e1 := hΨ.dd_fixed sNegL_sNegL hεΨ (sNegL_vec_a 1) x
  have e2 := hΦ.dd_fixed sNegL_sNegL hεΦ (sNegL_vec_a 0) x
  have e3 := hΨ.dd_fixed sNegL_sNegL hεΨ (sNegL_vec_a 0) x
  have e4 := hΦ.dd_fixed sNegL_sNegL hεΦ (sNegL_vec_a 1) x
  change -(dd (Ltr.a 1).vec Ψ (sNegL x) * dd (Ltr.a 0).vec Φ (sNegL x))
      + dd (Ltr.a 0).vec Ψ (sNegL x) * dd (Ltr.a 1).vec Φ (sNegL x)
      = (εΨ * εΦ) • (-(dd (Ltr.a 1).vec Ψ x * dd (Ltr.a 0).vec Φ x)
        + dd (Ltr.a 0).vec Ψ x * dd (Ltr.a 1).vec Φ x)
  rw [e1, e2, e3, e4]
  simp only [smul_eq_mul]
  ring

/-- Under `a ↦ -a` the bracket `brA Ψ Φ` has sign `εΨ εΦ` when `Ψ` and `Φ` have the nonzero signs
`εΨ` and `εΦ`, since it takes two slow derivatives. -/
theorem aParity_brA {εΨ εΦ : ℝ} (hεΨ : εΨ ≠ 0) (hεΦ : εΦ ≠ 0) {Ψ Φ : P3 → ℝ}
    (hΨ : HasParity aNegL εΨ Ψ) (hΦ : HasParity aNegL εΦ Φ) :
    HasParity aNegL (εΨ * εΦ) (brA Ψ Φ) := by
  intro x
  have e1 := hΨ.dd_reversed aNegL_aNegL hεΨ (aNegL_vec_a 1) x
  have e2 := hΦ.dd_reversed aNegL_aNegL hεΦ (aNegL_vec_a 0) x
  have e3 := hΨ.dd_reversed aNegL_aNegL hεΨ (aNegL_vec_a 0) x
  have e4 := hΦ.dd_reversed aNegL_aNegL hεΦ (aNegL_vec_a 1) x
  change -(dd (Ltr.a 1).vec Ψ (aNegL x) * dd (Ltr.a 0).vec Φ (aNegL x))
      + dd (Ltr.a 0).vec Ψ (aNegL x) * dd (Ltr.a 1).vec Φ (aNegL x)
      = (εΨ * εΦ) • (-(dd (Ltr.a 1).vec Ψ x * dd (Ltr.a 0).vec Φ x)
        + dd (Ltr.a 0).vec Ψ x * dd (Ltr.a 1).vec Φ x)
  rw [e1, e2, e3, e4]
  simp only [smul_eq_mul]
  ring

/-- The bracket of two `s` periodic functions is `s` periodic. -/
theorem periodic_brA {Ψ Φ : P3 → ℝ} (hΨ : SPeriodic Ψ) (hΦ : SPeriodic Φ) :
    SPeriodic (brA Ψ Φ) := by
  intro x
  change -(dd (Ltr.a 1).vec Ψ (x + sPer) * dd (Ltr.a 0).vec Φ (x + sPer))
      + dd (Ltr.a 0).vec Ψ (x + sPer) * dd (Ltr.a 1).vec Φ (x + sPer)
      = -(dd (Ltr.a 1).vec Ψ x * dd (Ltr.a 0).vec Φ x) + dd (Ltr.a 0).vec Ψ x * dd (Ltr.a 1).vec Φ x
  rw [hΨ.dd _ x, hΦ.dd _ x, hΨ.dd _ x, hΦ.dd _ x]

/-- The `s` derivative of the vorticity of a level `q` has sign `epsSign q` under `s ↦ -s`. -/
private theorem sParity_dsW {F : ℕ → Pair} {q : ℕ} (h : ParityOK F q) :
    HasParity sNegL (Cascade.epsSign q) (dd Ltr.s.vec (F q).2) := by
  have := h.sW.dd_reversed sNegL_sNegL (neg_ne_zero.mpr (LeafT1Aux.lsign_ne_zero_T1 q)) sNegL_vec_s
  rwa [neg_neg] at this

/-- The `s` derivative of the vorticity of a level `q` has sign `epsSign q` under `a ↦ -a`. -/
private theorem aParity_dsW {F : ℕ → Pair} {q : ℕ} (h : ParityOK F q) :
    HasParity aNegL (Cascade.epsSign q) (dd Ltr.s.vec (F q).2) :=
  h.aW.dd_fixed aNegL_aNegL (LeafT1Aux.lsign_ne_zero_T1 q) aNegL_vec_s

/-- `termU5W` of levels `i` and `q` with `i + q + 2 = n` has sign `epsSign n` under `s ↦ -s`. -/
private theorem sParity_termU5W (C : LevelData) (kinv : ℝ → ℝ) {F : ℕ → Pair} {i q n : ℕ}
    (hiq : i + q + 1 + 1 = n) (hi : ParityOK F i) (hq : ParityOK F q) :
    HasParity sNegL (Cascade.epsSign n) (termU5W C kinv F i q) := by
  have h := sParity_brA (LeafT1Aux.lsign_ne_zero_T1 i) (LeafT1Aux.lsign_ne_zero_T1 q)
      (sParity_Psi_level C kinv hi)
    (sParity_dsW hq)
  rwa [lsign_split hiq] at h

/-- `termU5W` of levels `i` and `q` with `i + q + 2 = n` has sign `epsSign n` under `a ↦ -a`. -/
private theorem aParity_termU5W (C : LevelData) (kinv : ℝ → ℝ) {F : ℕ → Pair} {i q n : ℕ}
    (hiq : i + q + 1 + 1 = n) (hi : ParityOK F i) (hq : ParityOK F q) :
    HasParity aNegL (Cascade.epsSign n) (termU5W C kinv F i q) := by
  have h := aParity_brA (LeafT1Aux.lsign_ne_zero_T1 i) (LeafT1Aux.lsign_ne_zero_T1 q)
      (aParity_Psi_level C kinv hi)
    (aParity_dsW hq)
  rwa [lsign_split hiq] at h

/-- `termU5W` is `s` periodic. -/
private theorem periodic_termU5W (C : LevelData) (kinv : ℝ → ℝ) {F : ℕ → Pair} {i q : ℕ}
    (hi : ParityOK F i) (hq : ParityOK F q) : SPeriodic (termU5W C kinv F i q) :=
  periodic_brA (LeafT1Aux.psiPer_T1 C kinv hi.pW) (hq.pW.dd _)

/-- `termU5Z` of level `i` and the correction of level `q`, with `i + q + 2 = n`, has sign
`epsSign n` under `s ↦ -s`. -/
private theorem sParity_termU5Z (C : LevelData) (kinv : ℝ → ℝ) {F : ℕ → Pair} {i q n : ℕ}
    (hiq : i + q + 1 + 1 = n) (hi : ParityOK F i)
    (hZ : HasParity sNegL (Cascade.epsSign q) (C.calZ F q)) :
    HasParity sNegL (Cascade.epsSign n) (termU5Z C kinv F i q) := by
  have h := sParity_brA (LeafT1Aux.lsign_ne_zero_T1 i) (LeafT1Aux.lsign_ne_zero_T1 q)
      (sParity_Psi_level C kinv hi) hZ
  rwa [lsign_split hiq] at h

/-- `termU5Z` of level `i` and the correction of level `q`, with `i + q + 2 = n`, has sign
`epsSign n` under `a ↦ -a`. -/
private theorem aParity_termU5Z (C : LevelData) (kinv : ℝ → ℝ) {F : ℕ → Pair} {i q n : ℕ}
    (hiq : i + q + 1 + 1 = n) (hi : ParityOK F i)
    (hZ : HasParity aNegL (Cascade.epsSign q) (C.calZ F q)) :
    HasParity aNegL (Cascade.epsSign n) (termU5Z C kinv F i q) := by
  have h := aParity_brA (LeafT1Aux.lsign_ne_zero_T1 i) (LeafT1Aux.lsign_ne_zero_T1 q)
      (aParity_Psi_level C kinv hi) hZ
  rwa [lsign_split hiq] at h

/-- `termU5Z` is `s` periodic when the correction is. -/
private theorem periodic_termU5Z (C : LevelData) (kinv : ℝ → ℝ) {F : ℕ → Pair} {i q : ℕ}
    (hi : ParityOK F i) (hZ : SPeriodic (C.calZ F q)) : SPeriodic (termU5Z C kinv F i q) :=
  periodic_brA (LeafT1Aux.psiPer_T1 C kinv hi.pW) hZ

/-- The `U5` term has the parity and periodicity of a vorticity source of its level
(`TermParityOmega` with the corrections `C.calZ`). -/
theorem parity_U5 (C : LevelData) (kinv : ℝ → ℝ) : TermParityOmega C.calZ (termU5 C kinv) := by
  intro F n hn hP hPZ
  have hW : ∀ i ∈ Finset.range (n - 1),
      i < n ∧ n - 1 - 1 - i < n ∧ i + (n - 1 - 1 - i) + 1 + 1 = n := by
    intro i hi
    have := Finset.mem_range.mp hi
    omega
  have hZ : ∀ i ∈ Finset.range (n - 1 - 1),
      i < n ∧ 1 ≤ n - 1 - 1 - i ∧ n - 1 - 1 - i < n ∧ i + (n - 1 - 1 - i) + 1 + 1 = n := by
    intro i hi
    have := Finset.mem_range.mp hi
    omega
  have hsW : HasParity sNegL (Cascade.epsSign n)
      (fun x ↦ ∑ i ∈ Finset.range (n - 1), termU5W C kinv F i (n - 1 - 1 - i) x) :=
    Framework.Cascade.HasParity.fsum _ (fun i hi ↦
      sParity_termU5W C kinv (hW i hi).2.2 (hP i (hW i hi).1)
      (hP _ (hW i hi).2.1))
  have haW : HasParity aNegL (Cascade.epsSign n)
      (fun x ↦ ∑ i ∈ Finset.range (n - 1), termU5W C kinv F i (n - 1 - 1 - i) x) :=
    Framework.Cascade.HasParity.fsum _ (fun i hi ↦
      aParity_termU5W C kinv (hW i hi).2.2 (hP i (hW i hi).1)
      (hP _ (hW i hi).2.1))
  have hpW : SPeriodic (fun x ↦ ∑ i ∈ Finset.range (n - 1), termU5W C kinv F i (n - 1 - 1 - i) x) :=
    CascadeClasses.SPeriodic.fsum _ (fun i hi ↦
      periodic_termU5W C kinv (hP i (hW i hi).1) (hP _ (hW i hi).2.1))
  have hsZ : HasParity sNegL (Cascade.epsSign n)
      (fun x ↦ ∑ i ∈ Finset.range (n - 1 - 1), termU5Z C kinv F i (n - 1 - 1 - i) x) :=
    Framework.Cascade.HasParity.fsum _ (fun i hi ↦
      sParity_termU5Z C kinv (hZ i hi).2.2.2 (hP i (hZ i hi).1)
      (hPZ _ (hZ i hi).2.1 (hZ i hi).2.2.1).1)
  have haZ : HasParity aNegL (Cascade.epsSign n)
      (fun x ↦ ∑ i ∈ Finset.range (n - 1 - 1), termU5Z C kinv F i (n - 1 - 1 - i) x) :=
    Framework.Cascade.HasParity.fsum _ (fun i hi ↦
      aParity_termU5Z C kinv (hZ i hi).2.2.2 (hP i (hZ i hi).1)
      (hPZ _ (hZ i hi).2.1 (hZ i hi).2.2.1).2.1)
  have hpZ : SPeriodic
      (fun x ↦ ∑ i ∈ Finset.range (n - 1 - 1), termU5Z C kinv F i (n - 1 - 1 - i) x) :=
    CascadeClasses.SPeriodic.fsum _ (fun i hi ↦ periodic_termU5Z C kinv (hP i (hZ i hi).1)
      (hPZ _ (hZ i hi).2.1 (hZ i hi).2.2.1).2.2)
  exact ⟨hsW.add hsZ, haW.add haZ, hpW.add hpZ⟩

end AffineCore.Construction.Cascade.LeafU5Aux
