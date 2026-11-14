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

/-!
# The `T2` leaf of the cascade

The fast transport term `termT2` of the temperature source at level `n` is `N` times the sum over
`i < n` of the Jacobian `Js p` of the stream function of level `i` and the temperature of level
`n - 1 - i`. `leafS_T2_guarded` puts it in the level class `TermLeafS` with row constants `rowT2`,
and `parity_T2` gives it the parity of a temperature of its level. The parity and periodicity rules
for sums, products, the stream function and `Js` proved here are reused by other leaves.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff Topology
open BoussinesqBlowup (R2)

namespace AffineCore.Construction.Cascade.LeafT2Aux

open AffineCore.Framework.Cascade AffineCore.CascadeClasses

/-- The fast transport term of the temperature source at level `n`, written with the explicit stream
function `(N σ)⁻¹ kinv sAnti`. -/
@[expose] def termT2 (S : Scales) (kinv : ℝ → ℝ) (F : ℕ → Pair) (n : ℕ) : P3 → ℝ :=
  fun x ↦ S.N * ∑ i ∈ Finset.range n,
    Js S.p (fun y ↦ (S.N * S.sigma)⁻¹ * (kinv y.1 * sAnti (F i).2 y)) (F (n - 1 - i)).1 x

/-- `termT2` written with the stream function `C.Psi kinv` of the level data. -/
theorem termT2_eq (C : LevelData) (kinv : ℝ → ℝ) (F : ℕ → Pair) (n : ℕ) :
    termT2 C.S kinv F n
      = fun x ↦ C.S.N * ∑ i ∈ Finset.range n, Js C.S.p (C.Psi kinv (F i).2) (F (n - 1 - i)).1 x :=
  by rfl

/-- The row constants of the `T2` leaf at order `r`, `2 √2 π 4^r kap (r + 1) Ybr`. -/
def rowT2 (Ybr : ℝ) (kap : ℕ → ℝ) (r : ℕ) : ℝ :=
  2 * Real.sqrt 2 * π * 4 ^ r * kap (r + 1) * Ybr

/-- The row constants of the `T2` leaf are nonnegative. -/
theorem rowT2_nonneg {Ybr : ℝ} {kap : ℕ → ℝ} (hYbr : 0 ≤ Ybr) (hkap : ∀ r, 0 ≤ kap r) (r : ℕ) :
    0 ≤ rowT2 Ybr kap r := by
  unfold rowT2
  have := hkap (r + 1)
  positivity

/-- If all slow derivatives of `φ` vanish on the flat core, so does its derivative along `p⊥`. -/
theorem dperp_flatCore {D : Frame} (p : R2) {φ : P3 → ℝ}
    (h : ∀ k, FlatCore D (dd (Ltr.a k).vec φ)) : FlatCore D (dperp p φ) := by
  intro y hs hy
  simp only [dperp, dirA]
  rw [dd_dirA_eq, (h 0) y hs hy, (h 1) y hs hy]
  simp

/-- The `T2` term obeys the leaf bound `TermLeafS` with row constants `rowT2 Ybr kap`, when `kinv`
lies in the time class with amplitude `kap r` for all orders `r ≤ rstar`. Each Jacobian is bounded
by the class bounds of its two factors and the sum by the bracket `SBracket`, and the term vanishes
on the flat core because the slow derivatives of the levels do. -/
theorem leafS_T2_guarded (C : LevelData) {kinv : ℝ → ℝ} {kap : ℕ → ℝ} (hkap : ∀ r, 0 ≤ kap r)
    (hk : ∀ r, r ≤ C.rstar → TMem C.D (fun _ ↦ 1) (kap r) r kinv) :
    C.TermLeafS (termT2 C.S kinv) (rowT2 C.U.Ybr kap) := by
  intro F n hn hI _
  have hwt : ∀ t ∈ C.D.I, 0 ≤ C.S.wt t := fun t ht ↦ C.D.wt_nonneg ht
  constructor
  · intro r hr
    have hN := C.S.N_pos
    have hσ := C.S.sigma_pos
    have hδ := C.S.delta_pos
    have hYs := C.S.Ystar_pos
    have hP := C.S.piL_pos
    have hl := C.S.ellInv_pos
    have hk0 := hkap (r + 1)
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * Real.sqrt 2 * π * 4 ^ r * kap (r + 1) * C.S.ell⁻¹
        * (C.S.N * C.S.sigma)⁻¹ * C.S.Ystar * C.S.Ystar * C.S.delta ^ (n - 1) := ⟨_, rfl⟩
    have hK0 : 0 ≤ K := by rw [hK]; positivity
    have h4 : (4 : ℝ) ^ r = 2 ^ r * 2 ^ r := by rw [← mul_pow]; norm_num
    have hterm : ∀ i ∈ Finset.range n, YMem C.D C.S.wt
        (K * (C.K.Ccal i (r + 2)
          * (C.K.Ccal (n - 1 - i) (r + 2) + C.K.Ccalp (n - 1 - i) (r + 2))))
        r (Js C.S.p (C.Psi kinv (F i).2) (F (n - 1 - i)).1) := by
      intro i hi
      have hi' : i < n := Finset.mem_range.1 hi
      have hW1 : Y0Mem C.D C.S.wt (C.ampV i (r + 2)) (r + 1) (F i).2 :=
        ((hI i hi').memW (r + 2) (by omega)).mono hwt le_rfl (by omega)
      have hV : YMem C.D C.S.wt (C.ampV (n - 1 - i) (r + 2)) (r + 1) (F (n - 1 - i)).1 :=
        ((hI (n - 1 - i) (by omega)).memV (r + 2) (by omega)).toYMem.mono hwt le_rfl (by omega)
      have hΨ := C.psi_mem (hk (r + 1) (by omega)) (hkap (r + 1)) hW1
      have hJ := YMem.Js_unit C.S hΨ.toYMem hV
      refine hJ.mono hwt ?_ le_rfl
      have hδi : C.S.delta ^ (n - 1) = C.S.delta ^ i * C.S.delta ^ (n - 1 - i) := by
        rw [← pow_add]; congr 1; omega
      have hCi := C.K.Ccal_nonneg i (r + 2)
      have hCpj := C.K.Ccalp_nonneg (n - 1 - i) (r + 2)
      calc _ = K * (C.K.Ccal i (r + 2) * C.K.Ccal (n - 1 - i) (r + 2)) := by
            rw [hK, hδi, h4]; unfold LevelData.ampV; field_simp; ring
        _ ≤ K * (C.K.Ccal i (r + 2)
            * (C.K.Ccal (n - 1 - i) (r + 2) + C.K.Ccalp (n - 1 - i) (r + 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hCpj) hCi) hK0
    have hsum := YMem.sum (Finset.range n)
      (fun i ↦ K * (C.K.Ccal i (r + 2)
        * (C.K.Ccal (n - 1 - i) (r + 2) + C.K.Ccalp (n - 1 - i) (r + 2))))
      (fun i ↦ Js C.S.p (C.Psi kinv (F i).2) (F (n - 1 - i)).1)
      hwt (fun i _ ↦ mul_nonneg hK0 (mul_nonneg (C.K.Ccal_nonneg _ _)
        (add_nonneg (C.K.Ccal_nonneg _ _) (C.K.Ccalp_nonneg _ _)))) hterm
    have hall := hsum.const_mul C.S.N
    rw [termT2_eq]
    refine hall.mono hwt ?_ le_rfl
    have hPS : ∑ i ∈ Finset.range n, C.K.Ccal i (r + 2)
        * (C.K.Ccal (n - 1 - i) (r + 2) + C.K.Ccalp (n - 1 - i) (r + 2))
        ≤ C.SBracket (n - 1) r := by
      have h := (C.parts_le_SBracket (n - 1) r).2.2.1
      rwa [Nat.sub_add_cancel hn] at h
    have hbr : C.S.Ystar * C.S.piL ^ 2 * (C.S.ell * C.S.sigma * C.S.delta)⁻¹ ≤ C.U.Ybr :=
      (C.S.bracket_T2 C.U.one_le_Ybr C.hYstar).trans (mul_le_of_le_one_right C.U.Ybr_nonneg
        (inv_le_one_of_one_le₀ (one_le_pow₀ C.S.one_le_piL)))
    have key : C.S.Ystar * C.S.ell⁻¹ * C.S.sigma⁻¹
        ≤ C.U.Ybr * (C.S.delta * (C.S.piL ^ 2)⁻¹) := by
      have e : C.S.Ystar * C.S.ell⁻¹ * C.S.sigma⁻¹ = C.S.Ystar * C.S.piL ^ 2
          * (C.S.ell * C.S.sigma * C.S.delta)⁻¹ * (C.S.delta * (C.S.piL ^ 2)⁻¹) := by
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right hbr (by positivity)
    have hSB := C.SBracket_nonneg (n - 1) r
    calc |C.S.N| * ∑ i ∈ Finset.range n, K * (C.K.Ccal i (r + 2)
          * (C.K.Ccal (n - 1 - i) (r + 2) + C.K.Ccalp (n - 1 - i) (r + 2)))
        = C.S.N * (K * ∑ i ∈ Finset.range n, C.K.Ccal i (r + 2)
          * (C.K.Ccal (n - 1 - i) (r + 2) + C.K.Ccalp (n - 1 - i) (r + 2))) := by
          rw [abs_of_pos hN, ← Finset.mul_sum]
      _ ≤ C.S.N * (K * C.SBracket (n - 1) r) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPS hK0) hN.le
      _ = (2 * Real.sqrt 2 * π * 4 ^ r * kap (r + 1) * C.SBracket (n - 1) r * C.S.Ystar
          * C.S.delta ^ (n - 1)) * (C.S.Ystar * C.S.ell⁻¹ * C.S.sigma⁻¹) := by grind
      _ ≤ (2 * Real.sqrt 2 * π * 4 ^ r * kap (r + 1) * C.SBracket (n - 1) r * C.S.Ystar
          * C.S.delta ^ (n - 1)) * (C.U.Ybr * (C.S.delta * (C.S.piL ^ 2)⁻¹)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = rowT2 C.U.Ybr kap r * C.ampS (n - 1) r := by
          unfold rowT2 LevelData.ampS; rw [pow_succ]; ring
  · intro hg x hs hx
    have h0 : ∀ i ∈ Finset.range n, Js C.S.p (C.Psi kinv (F i).2) (F (n - 1 - i)).1 x = 0 := by
      intro i hi
      have hi' : i < n := Finset.mem_range.1 hi
      have hcV := dperp_flatCore C.S.p ((hI (n - 1 - i) (by omega)).coreV (by omega))
      have hW0 : Y0Mem C.D C.S.wt (C.ampV i 0) 0 (F i).2 := (hI i hi').memW 0 (by omega)
      have hcΨ := dperp_flatCore C.S.p
        (fun k ↦ C.psi_core (hk 0 (Nat.zero_le _)) hW0 ((hI i hi').coreW (by omega)) k)
      simp only [Js]
      rw [hcV x hs hx, hcΨ x hs hx, mul_zero, mul_zero, sub_zero]
    change C.S.N * ∑ i ∈ Finset.range n, Js C.S.p (C.Psi kinv (F i).2) (F (n - 1 - i)).1 x = 0
    rw [Finset.sum_eq_zero h0, mul_zero]

open AffineCore.Framework.Cascade.LevelData

/-- A parity statement can be rewritten along an equality of signs. -/
private theorem hasParity_congr {L : P3 →L[ℝ] P3} {ε ε' : ℝ} {φ : P3 → ℝ} (h : HasParity L ε φ)
    (he : ε = ε') : HasParity L ε' φ := he ▸ h

/-- The difference of two functions with the same parity has that parity. -/
private theorem hasParity_sub {L : P3 →L[ℝ] P3} {ε : ℝ} {φ ψ : P3 → ℝ} (h : HasParity L ε φ)
    (h' : HasParity L ε ψ) : HasParity L ε (fun x ↦ φ x - ψ x) := by
  intro x; simp only [h x, h' x, smul_eq_mul]; ring

/-- A constant multiple keeps the parity. -/
private theorem hasParity_const_mul {L : P3 →L[ℝ] P3} {ε : ℝ} {φ : P3 → ℝ} (h : HasParity L ε φ)
    (c : ℝ) : HasParity L ε (fun x ↦ c * φ x) := by
  intro x; simp only [h x, smul_eq_mul]; ring

/-- The product of two `s` periodic functions is `s` periodic. -/
private theorem sPeriodic_mul {φ ψ : P3 → ℝ} (hφ : SPeriodic φ) (hψ : SPeriodic ψ) :
    SPeriodic (fun x ↦ φ x * ψ x) := fun x ↦ by simp only [hφ x, hψ x]

/-- The difference of two `s` periodic functions is `s` periodic. -/
private theorem sPeriodic_sub {φ ψ : P3 → ℝ} (hφ : SPeriodic φ) (hψ : SPeriodic ψ) :
    SPeriodic (fun x ↦ φ x - ψ x) := fun x ↦ by simp only [hφ x, hψ x]

/-- A constant multiple of an `s` periodic function is `s` periodic. -/
private theorem sPeriodic_const_mul {φ : P3 → ℝ} (hφ : SPeriodic φ) (c : ℝ) :
    SPeriodic (fun x ↦ c * φ x) := fun x ↦ by simp only [hφ x]

/-- A function of time alone is `s` periodic. -/
private theorem sPeriodic_of_t (c : ℝ → ℝ) : SPeriodic (fun x : P3 ↦ c x.1) := fun x ↦ by
  simp [sPer]

/-- The reflection `s ↦ -s` fixes the slow directions. -/
theorem sNegL_dirA (v : R2) : sNegL (dirA v) = dirA v := by
  simp [dirA]

/-- The reflection `a ↦ -a` reverses the slow directions. -/
theorem aNegL_dirA (v : R2) : aNegL (dirA v) = -dirA v := by
  simp [dirA]

/-- The explicit stream function of an `s` periodic `W` has the opposite parity to `W` under
`s ↦ -s`. -/
private theorem psi_sParity (S : Scales) (kinv : ℝ → ℝ) {ε : ℝ} {W : P3 → ℝ}
    (h : HasParity sNegL ε W) (hp : SPeriodic W) :
    HasParity sNegL (-ε) (fun y ↦ (S.N * S.sigma)⁻¹ * (kinv y.1 * sAnti W y)) := by
  have h1 := (HasParity.of_t sNegL (fun _ ↦ rfl) kinv).mul (sParity_sAnti h hp)
  exact hasParity_congr (hasParity_const_mul h1 _) (one_mul _)

/-- The explicit stream function of `W` has the parity of `W` under `a ↦ -a`. -/
private theorem psi_aParity (S : Scales) (kinv : ℝ → ℝ) {ε : ℝ} {W : P3 → ℝ}
    (h : HasParity aNegL ε W) :
    HasParity aNegL ε (fun y ↦ (S.N * S.sigma)⁻¹ * (kinv y.1 * sAnti W y)) := by
  have h1 := (HasParity.of_t aNegL (fun _ ↦ rfl) kinv).mul (aParity_sAnti h)
  exact hasParity_congr (hasParity_const_mul h1 _) (one_mul _)

/-- The explicit stream function of an `s` periodic `W` is `s` periodic. -/
private theorem psi_periodic (S : Scales) (kinv : ℝ → ℝ) {W : P3 → ℝ} (hp : SPeriodic W) :
    SPeriodic (fun y ↦ (S.N * S.sigma)⁻¹ * (kinv y.1 * sAnti W y)) :=
  sPeriodic_const_mul (sPeriodic_mul (sPeriodic_of_t kinv) (sAnti_periodic hp)) _

/-- Under `s ↦ -s`, the Jacobian `Js p Ψ Φ` has sign `-(εΨ εΦ)` when `Ψ` and `Φ` have the nonzero
signs `εΨ` and `εΦ`. -/
private theorem Js_sParity (p : R2) {εΨ εΦ : ℝ} {Ψ Φ : P3 → ℝ} (hεΨ : εΨ ≠ 0) (hεΦ : εΦ ≠ 0)
    (hΨ : HasParity sNegL εΨ Ψ) (hΦ : HasParity sNegL εΦ Φ) :
    HasParity sNegL (-(εΨ * εΦ)) (Js p Ψ Φ) := by
  have h1 := hΨ.dd_reversed sNegL_sNegL hεΨ sNegL_vec_s
  have h2 := hΦ.dd_fixed sNegL_sNegL hεΦ (sNegL_dirA (Mat2.perp p))
  have h3 := hΦ.dd_reversed sNegL_sNegL hεΦ sNegL_vec_s
  have h4 := hΨ.dd_fixed sNegL_sNegL hεΨ (sNegL_dirA (Mat2.perp p))
  have hA := hasParity_congr (h1.mul h2) (show -εΨ * εΦ = -(εΨ * εΦ) by ring)
  have hB := hasParity_congr (h3.mul h4) (show -εΦ * εΨ = -(εΨ * εΦ) by ring)
  exact hasParity_sub hA hB

/-- Under `a ↦ -a`, the Jacobian `Js p Ψ Φ` has sign `-(εΨ εΦ)` when `Ψ` and `Φ` have the nonzero
signs `εΨ` and `εΦ`. -/
private theorem Js_aParity (p : R2) {εΨ εΦ : ℝ} {Ψ Φ : P3 → ℝ} (hεΨ : εΨ ≠ 0) (hεΦ : εΦ ≠ 0)
    (hΨ : HasParity aNegL εΨ Ψ) (hΦ : HasParity aNegL εΦ Φ) :
    HasParity aNegL (-(εΨ * εΦ)) (Js p Ψ Φ) := by
  have h1 := hΨ.dd_fixed aNegL_aNegL hεΨ aNegL_vec_s
  have h2 := hΦ.dd_reversed aNegL_aNegL hεΦ (aNegL_dirA (Mat2.perp p))
  have h3 := hΦ.dd_fixed aNegL_aNegL hεΦ aNegL_vec_s
  have h4 := hΨ.dd_reversed aNegL_aNegL hεΨ (aNegL_dirA (Mat2.perp p))
  have hA := hasParity_congr (h1.mul h2) (show εΨ * -εΦ = -(εΨ * εΦ) by ring)
  have hB := hasParity_congr (h3.mul h4) (show εΦ * -εΨ = -(εΨ * εΦ) by ring)
  exact hasParity_sub hA hB

/-- The Jacobian of two `s` periodic functions is `s` periodic. -/
private theorem Js_periodic (p : R2) {Ψ Φ : P3 → ℝ} (hΨ : SPeriodic Ψ) (hΦ : SPeriodic Φ) :
    SPeriodic (Js p Ψ Φ) :=
  sPeriodic_sub (sPeriodic_mul (hΨ.dd _) (hΦ.dd _)) (sPeriodic_mul (hΦ.dd _) (hΨ.dd _))

/-- The `T2` term has the parity and periodicity of a temperature of its level (`TermParityTheta`).
-/
theorem parity_T2 (S : Scales) (kinv : ℝ → ℝ) (Z : (ℕ → Pair) → ℕ → P3 → ℝ) :
    TermParityTheta Z (termT2 S kinv) := by
  intro F n hn hP hZ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hij : ∀ i, i < m + 1 → Cascade.epsSign i * Cascade.epsSign (m + 1 - 1 - i) =
      -Cascade.epsSign (m + 1) := by
    intro i hi
    unfold Cascade.epsSign
    rw [← pow_add, show i + (m + 1 - 1 - i) = m by omega, pow_succ]
    ring
  have hs : ∀ i ∈ Finset.range (m + 1), HasParity sNegL (-Cascade.epsSign (m + 1))
      (Js S.p (fun y ↦ (S.N * S.sigma)⁻¹ * (kinv y.1 * sAnti (F i).2 y))
        (F (m + 1 - 1 - i)).1) := by
    intro i hi
    have hi' : i < m + 1 := Finset.mem_range.1 hi
    have hW := hP i hi'
    have hV := hP (m + 1 - 1 - i) (by omega)
    have hΨ := hasParity_congr (psi_sParity S kinv hW.sW hW.pW) (neg_neg (Cascade.epsSign i))
    have hJ := Js_sParity S.p (LeafT1Aux.lsign_ne_zero_T1 i)
        (neg_ne_zero.2 (LeafT1Aux.lsign_ne_zero_T1 _)) hΨ hV.sV
    refine hasParity_congr hJ ?_
    rw [mul_neg, neg_neg, hij i hi']
  have ha : ∀ i ∈ Finset.range (m + 1), HasParity aNegL (Cascade.epsSign (m + 1))
      (Js S.p (fun y ↦ (S.N * S.sigma)⁻¹ * (kinv y.1 * sAnti (F i).2 y))
        (F (m + 1 - 1 - i)).1) := by
    intro i hi
    have hi' : i < m + 1 := Finset.mem_range.1 hi
    have hW := hP i hi'
    have hV := hP (m + 1 - 1 - i) (by omega)
    have hJ :=
      Js_aParity S.p (LeafT1Aux.lsign_ne_zero_T1 i) (LeafT1Aux.lsign_ne_zero_T1 _)
        (psi_aParity S kinv hW.aW) hV.aV
    refine hasParity_congr hJ ?_
    rw [hij i hi', neg_neg]
  have hp : ∀ i ∈ Finset.range (m + 1), SPeriodic
      (Js S.p (fun y ↦ (S.N * S.sigma)⁻¹ * (kinv y.1 * sAnti (F i).2 y))
        (F (m + 1 - 1 - i)).1) := by
    intro i hi
    have hi' : i < m + 1 := Finset.mem_range.1 hi
    exact Js_periodic S.p (psi_periodic S kinv (hP i hi').pW) (hP (m + 1 - 1 - i) (by omega)).pV
  exact ⟨hasParity_const_mul (Framework.Cascade.HasParity.fsum _ hs) S.N,
    hasParity_const_mul (Framework.Cascade.HasParity.fsum _ ha) S.N,
      sPeriodic_const_mul (CascadeClasses.SPeriodic.fsum _ hp) S.N⟩

end AffineCore.Construction.Cascade.LeafT2Aux
