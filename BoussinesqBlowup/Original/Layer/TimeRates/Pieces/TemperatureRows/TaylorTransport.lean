/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.PresentationCalculus
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.Original.Layer.TimeRates.Pieces.TemperatureRows.Quadratic

/-!
# Time rows of the Taylor and transport temperature rows

The time rows of the Taylor row of the temperature error (`timeRows_rowTh_taylor`), the time
version of `cnorm_ftTh_taylor_le`, come from time rows of the background temperature gradient
beyond its linear Taylor part (`timeRows_rowTh_taylor_aux_gradTh`), a Leibniz rule in time for
products and a bound on the phase convolution. The same scheme with the background velocity beyond
its linear Taylor part (`timeRows_rowTh_transport_aux_taylorU`) gives the time rows of the
transport row (`timeRows_rowTh_transport`), the time version of `exists_cnorm_ftTh_transport_le`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Time rows of the gradient of the background temperature beyond its linear Taylor part,
`∂_i (P_M Θ - P_1 Θ)`. It is jointly smooth, and on the ball of radius `2ℓ'` (with `ℓ' ≤ 1`) the
space derivatives `v` of its `a`-th time derivative are at most a constant in `M` times
`K.P^(M + 1) ℓ'² L^a ℓ'^(-|v|)`. -/
private theorem timeRows_rowTh_taylor_aux_gradTh {κ : ℝ} (p : LayerParams)
    {B : Background} {K : S4Const}
    {j : ℕ} {L : ℝ}
    (hwf : B.WellFormed) (hbg : BgTimeData κ p B K j L) (hM1 : 1 ≤ p.M) (i : Fin 2)
    (ℓ' : ℝ) (hℓ : 0 < ℓ')
    (hℓ1 : ℓ' ≤ 1) :
    EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ pd i (B.PMTh p.M s) x - pd i (B.PMTh 1 s) x) ∧
    ∀ a ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ (v : List (Fin 2)) (x : R2), x ∈ Metric.ball (0 : R2) (2 * ℓ') →
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin a (fun s ↦
        pd i (B.PMTh p.M s) x - pd i (B.PMTh 1 s) x) (Icc B.tIn B.τ) t) x| ≤
        (((p.M : ℝ) + 1) ^ 2 * (K.P ^ (p.M + 1) * ((p.M : ℝ) + 1) ^ (p.M + 2) *
          ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M) *
          ℓ' ^ 2) * L ^ a * (ℓ'⁻¹) ^ v.length := by
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  set U : ℝ → R2 → ℝ := fun s y ↦ B.Th s y
  have hU : EnvSmooth (Icc B.tIn B.τ) U := hwf.smoothTh
  obtain ⟨hsM, hcM⟩ := timeRows_rowTh_taylor_aux_tayComm hab U hU p.M
  obtain ⟨hs1, hc1⟩ := timeRows_rowTh_taylor_aux_tayComm hab U hU 1
  have hpM := timeRows_parA_aux_pdw _ hsM [i]
  have hp1 := timeRows_parA_aux_pdw _ hs1 [i]
  have hfam : (fun s x ↦ pd i (B.PMTh p.M s) x - pd i (B.PMTh 1 s) x) =
      fun s x ↦ iteratedPartialDeriv [i] (fun y ↦ Analysis.taylorTrunc p.M (U s) y) x -
        iteratedPartialDeriv [i] (fun y ↦ Analysis.taylorTrunc 1 (U s) y) x := by rfl
  refine ⟨by rw [hfam]; exact hpM.sub hp1, ?_⟩
  intro a ha t ht v x hx
  have hP1 := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hbg.P_le
  have hLa : 0 < L ^ a := by positivity
  set g : R2 → ℝ := fun y ↦ iteratedDerivWithin a (fun s ↦ U s y) (Icc B.tIn B.τ) t with hgdef
  set h : R2 → ℝ := fun y ↦ (L ^ a)⁻¹ * g y with hhdef
  have hgs : ContDiff ℝ ∞ g := timeRows_mul_fun_aux_xsmooth hab U hU a t ht
  have hhs : ContDiff ℝ (⊤ : ℕ∞) h := contDiff_const.mul hgs
  have hodd : Analysis.IsOdd h := by
    intro y
    change (L ^ a)⁻¹ * iteratedDerivWithin a (fun s ↦ U s (-y)) (Icc B.tIn B.τ) t =
      -((L ^ a)⁻¹ * iteratedDerivWithin a (fun s ↦ U s y) (Icc B.tIn B.τ) t)
    have hneg : ∀ s ∈ Icc B.tIn B.τ, U s (-y) = (-1) * U s y := by
      intro s hs
      change B.Th s (-y) = (-1) * B.Th s y
      rw [hwf.oddTh s hs y]; ring
    rw [iteratedDerivWithin_congr hneg ht, iteratedDerivWithin_const_mul_field]
    ring
  have hb : ∀ k ≤ p.M, Analysis.cnormOn (Metric.ball (0 : R2) 2) k h ≤
      ENNReal.ofReal (K.P ^ (k + 1)) := by
    intro k hk
    have h1 := hbg.dtTh' a ha t ht k (by nlinarith [Nat.zero_le p.m0, Nat.zero_le p.M])
    have h2 := BoussinesqBlowup.Evolution.cnormOn_const_mul_le (L ^ a)⁻¹ h1
    rw [abs_of_pos (by positivity), show (L ^ a)⁻¹ * (K.P ^ (k + 1) * L ^ a) = K.P ^ (k + 1) by
      field_simp] at h2
    exact h2
  obtain ⟨-, hT⟩ := abs_deriv_pd_taylorTrunc_sub_one_le p.M hM1 h K.P hP1 hhs hodd hb ℓ' hℓ hℓ1 i
  have hid :
      (fun x ↦ iteratedDerivWithin a (fun s ↦
        pd i (B.PMTh p.M s) x - pd i (B.PMTh 1 s) x) (Icc B.tIn B.τ) t) =
      fun x ↦ L ^ a * (pd i (Analysis.taylorTrunc p.M h) x -
        pd i (Analysis.taylorTrunc 1 h) x) := by
    funext x'
    have hsub : iteratedDerivWithin a (fun s ↦ pd i (B.PMTh p.M s) x' - pd i (B.PMTh 1 s) x')
        (Icc B.tIn B.τ) t =
        iteratedDerivWithin a (fun s ↦ pd i (fun y ↦ Analysis.taylorTrunc p.M (U s) y) x')
          (Icc B.tIn B.τ) t -
          iteratedDerivWithin a (fun s ↦ pd i (fun y ↦ Analysis.taylorTrunc 1 (U s) y) x')
            (Icc B.tIn B.τ) t :=
      iteratedDerivWithin_sub ht hUq
        (((timeRows_mul_fun_aux_tslice hab _ hpM x') t ht).of_le (hle a))
        (((timeRows_mul_fun_aux_tslice hab _ hp1 x') t ht).of_le (hle a))
    have hgh : g = fun y ↦ L ^ a * h y := by cas
    have hcMf :
        (fun y ↦ iteratedDerivWithin a (fun s ↦
          Analysis.taylorTrunc p.M (U s) y) (Icc B.tIn B.τ) t) =
        fun y ↦ L ^ a * Analysis.taylorTrunc p.M h y := by
      funext y; rw [hcM a t ht y, ← hgdef, hgh, timeRows_rowTh_taylor_aux_tayLin]
    have hc1f :
        (fun y ↦ iteratedDerivWithin a (fun s ↦ Analysis.taylorTrunc 1 (U s) y) (Icc B.tIn B.τ) t) =
        fun y ↦ L ^ a * Analysis.taylorTrunc 1 h y := by
      funext y; rw [hc1 a t ht y, ← hgdef, hgh, timeRows_rowTh_taylor_aux_tayLin]
    rw [hsub, ← timeRows_recip_aux_comm hab i a _ hsM t ht x',
        ← timeRows_recip_aux_comm hab i a _ hs1 t ht x', hcMf, hc1f]
    have e1 : pd i (fun y ↦ L ^ a * Analysis.taylorTrunc p.M h y) x' =
        L ^ a * pd i (Analysis.taylorTrunc p.M h) x' :=
      congrFun (Analysis.iterPartial_const_mul (L ^ a) (Analysis.taylorTrunc p.M h) [i]) x'
    have e2 : pd i (fun y ↦ L ^ a * Analysis.taylorTrunc 1 h y) x' =
        L ^ a * pd i (Analysis.taylorTrunc 1 h) x' :=
      congrFun (Analysis.iterPartial_const_mul (L ^ a) (Analysis.taylorTrunc 1 h) [i]) x'
    rw [e1, e2]; ring
  rw [hid, Analysis.iterPartial_const_mul, abs_mul, abs_of_pos hLa]
  calc L ^ a * |iteratedPartialDeriv v (fun x ↦
        pd i (Analysis.taylorTrunc p.M h) x - pd i (Analysis.taylorTrunc 1 h) x) x|
      ≤ L ^ a *
        ((((p.M : ℝ) + 1) ^ 2 * (K.P ^ (p.M + 1) * ((p.M : ℝ) + 1) ^ (p.M + 2) *
          ((p.M : ℝ) + 1) ^ (p.M + 2) *
          2 ^ p.M) * ℓ' ^ 2) * (ℓ'⁻¹) ^ v.length) := mul_le_mul_of_nonneg_left (hT v x hx) hLa.le
    _ = _ := by ring

/-- Leibniz rule in time for a product `U T`, where the time derivatives of `U` are supported in the
ball of radius `ℓ'` and those of `T` have space derivatives at most `KT m Λ^|v|` on the ball of
radius `2ℓ'`. The `n`-th time derivative of the product has `C^k` norm at most
`∑_m C(n, m) 2^k KT (n - m) ∑_i cn_i(∂_t^m U) Λ^(k - i)`. -/
theorem timeRows_rowTh_taylor_aux_prodT {a b : ℝ} (hab : a < b) (U T : ℝ → R2 → ℝ)
    (hU : EnvSmooth (Icc a b) U)
    (hT : EnvSmooth (Icc a b) T) (ℓ' Λ : ℝ) (hΛ : 1 ≤ Λ) (KT : ℕ → ℝ) (hKT : ∀ m, 0 ≤ KT m)
    (n k : ℕ) (t : ℝ)
    (ht : t ∈ Icc a b)
    (hUsupp : ∀ m ≤ n, tsupport (fun x ↦ iteratedDerivWithin m (fun s ↦ U s x) (Icc a b) t) ⊆
      Metric.ball 0 ℓ')
    (hTb : ∀ m ≤ n, ∀ (v : List (Fin 2)), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin m (fun s ↦ T s x) (Icc a b) t) y| ≤
          KT m * Λ ^ v.length) :
    Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦ U s x * T s x) (Icc a b) t) ≤
      ENNReal.ofReal (∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (2 ^ k * KT (n - m) *
        ∑ i ∈ Finset.range (k + 1),
          Analysis.cn i (fun x ↦ iteratedDerivWithin m (fun s ↦ U s x) (Icc a b) t) * Λ ^
            (k - i))) := by
  have hUq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hUs := fun x ↦ ((timeRows_mul_fun_aux_tslice hab U hU x) t ht).of_le (hle n)
  have hTs := fun x ↦ ((timeRows_mul_fun_aux_tslice hab T hT x) t ht).of_le (hle n)
  have hUx := fun m ↦ timeRows_mul_fun_aux_xsmooth hab U hU m t ht
  have hTx := fun m ↦ timeRows_mul_fun_aux_xsmooth hab T hT m t ht
  have hL : (fun x ↦ iteratedDerivWithin n (fun s ↦ U s x * T s x) (Icc a b) t) = fun x ↦
      ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) *
        (iteratedDerivWithin m (fun s ↦ U s x) (Icc a b) t * iteratedDerivWithin (n - m)
          (fun s ↦ T s x) (Icc a b) t) := by
    funext x
    have h := iteratedDerivWithin_mul ht hUq (hUs x) (hTs x)
    refine h.trans (Finset.sum_congr rfl fun m _ ↦ by ring)
  rw [hL, ← Analysis.cnormOn_univ]
  refine BoussinesqBlowup.Evolution.cnormOn_sum_le isOpen_univ (Finset.range (n + 1)) _
      (fun m _ ↦ ?_) _
      (fun m _ ↦ ?_) (fun m hm ↦ ?_)
  · exact (contDiff_const.mul ((hUx m).mul (hTx (n - m)))).contDiffOn
  · refine mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (by positivity) (hKT _)) ?_)
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (Analysis.cn_nonneg _ _) (by positivity)
  · have hm' : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have hprod := cnorm_mul_le_of_deriv_bound k (fun x ↦
        iteratedDerivWithin m (fun s ↦ U s x) (Icc a b) t)
      (fun x ↦ iteratedDerivWithin (n - m) (fun s ↦ T s x) (Icc a b) t) ℓ' (KT (n - m)) Λ
        (hUx m) (hUsupp m hm')
      (hTx (n - m)) (hKT _) hΛ (fun v hv y hy ↦ hTb (n - m) (by omega) v hv y hy)
    rw [← Analysis.cnormOn_univ] at hprod
    have h2 := BoussinesqBlowup.Evolution.cnormOn_const_mul_le (n.choose m : ℝ) hprod
    rw [Nat.abs_cast] at h2
    exact h2

/-- Bound on the phase convolution `phaseConv G Y a t` when `G b t ≤ X A^b` and `Y ≤ W A` with
`A, W ≥ 1`: it is at most `(a + 1) X W^a A^a`. -/
theorem timeRows_rowTh_taylor_aux_phaseConv (G : ℕ → ℝ → ℝ) (X A W Y : ℝ) (a : ℕ) (t : ℝ)
    (hX : 0 ≤ X) (hA : 1 ≤ A)
    (hW : 1 ≤ W) (hY0 : 0 ≤ Y) (hY : Y ≤ W * A) (hG : ∀ b ≤ a, G b t ≤ X * A ^ b) :
    phaseConv G Y a t ≤ ((a : ℝ) + 1) * X * W ^ a * A ^ a := by
  unfold phaseConv
  have hterm : ∀ b ∈ Finset.range (a + 1), G b t * Y ^ (a - b) ≤ X * W ^ a * A ^ a := by
    intro b hb
    have hb' : b ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
    have h1 : Y ^ (a - b) ≤ (W * A) ^ (a - b) := pow_le_pow_left₀ hY0 hY _
    have h2 : G b t * Y ^ (a - b) ≤ (X * A ^ b) * (W * A) ^ (a - b) :=
      mul_le_mul (hG b hb') h1 (pow_nonneg hY0 _) (by positivity)
    have h3 : (X * A ^ b) * (W * A) ^ (a - b) = X * W ^ (a - b) * A ^ a := by
      rw [mul_pow, show A ^ a =
          A ^ b * A ^ (a - b) by rw [← pow_add, Nat.add_sub_cancel' hb']]; ring
    have h4 : W ^ (a - b) ≤ W ^ a := pow_le_pow_right₀ hW (Nat.sub_le a b)
    calc G b t * Y ^ (a - b) ≤ X * W ^ (a - b) * A ^ a := h2.trans h3.le
      _ ≤ X * W ^ a * A ^ a := by gcongr
  calc ∑ b ∈ Finset.range (a + 1), G b t * Y ^ (a - b) ≤ ∑ _ ∈ Finset.range (a + 1),
        X * W ^ a * A ^ a :=
        Finset.sum_le_sum hterm
    _ = ((a : ℝ) + 1) * X * W ^ a * A ^ a := by cas

/-- `∑_(i ≤ k) c i Λ^(k - i) ≤ (k + 1) Z λ^k` when `c i ≤ Z λ^i` and `0 ≤ Λ ≤ λ`. -/
theorem timeRows_rowTh_taylor_aux_innerSum (c : ℕ → ℝ) (Z lam Λ : ℝ) (k : ℕ) (hZ : 0 ≤ Z)
    (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ lam)
    (hc : ∀ i ≤ k, c i ≤ Z * lam ^ i) : ∑ i ∈ Finset.range (k + 1), c i * Λ ^ (k - i) ≤
      ((k : ℝ) + 1) * Z * lam ^ k := by
  have hlam0 : 0 ≤ lam := hΛ0.trans hΛ
  have hterm : ∀ i ∈ Finset.range (k + 1), c i * Λ ^ (k - i) ≤ Z * lam ^ k := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 : Λ ^ (k - i) ≤ lam ^ (k - i) := pow_le_pow_left₀ hΛ0 hΛ _
    calc c i * Λ ^ (k - i) ≤ (Z * lam ^ i) * lam ^ (k - i) := mul_le_mul (hc i hi') h1
          (pow_nonneg hΛ0 _) (by positivity)
      _ = Z * lam ^ k := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi']
  calc ∑ i ∈ Finset.range (k + 1), c i * Λ ^ (k - i) ≤ ∑ _ ∈ Finset.range (k + 1),
        Z * lam ^ k := Finset.sum_le_sum hterm
    _ = ((k : ℝ) + 1) * Z * lam ^ k := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- The arithmetic of the Taylor temperature row: once every factor is bounded by a power of the
gauge `g` and those by powers of `log N`, the Leibniz bound of the row is at most
`C (log N)^C Lr^n env lamkn N4` with `C = A₀ + |Cg| E + Cf`. The gain `N4` comes from the factor
`lsq ≤ 4 g² N4`. -/
private theorem timeRows_rowTh_taylor_aux_fold (n k Mβ e4 E : ℕ)
    (KT C4 cα rg Cf Cg g P γ CX νN lsq N4 lnN Lr env lamk lamn lamkn A₀ : ℝ)
    (hKT : 0 ≤ KT) (hC4 : 0 ≤ C4) (hcα : 0 ≤ cα) (hrg : 1 ≤ rg) (hCf : 0 ≤ Cf) (hg : 1 ≤ g)
    (hP0 : 0 ≤ P) (hP : P ≤ g)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ g) (hCX0 : 0 ≤ CX) (hCX : CX ≤ g) (hν0 : 0 ≤ νN) (hν : νN ≤ g)
    (hl0 : 0 ≤ lsq)
    (hl : lsq ≤ 4 * g ^ 2 * N4) (hN4 : 0 ≤ N4) (hln : 1 ≤ lnN) (hgE : g ^ E ≤ lnN ^ (|Cg| * E))
    (hlam : lamk * lamn = lamkn) (hlamk : 0 ≤ lamk) (hlamn : 0 ≤ lamn)
    (henv : 0 ≤ env) (hLr : 0 ≤ Lr)
    (hA₀ : A₀ = 8 * ((n : ℝ) + 1) ^ 2 * 2 ^ n * 2 ^ k * KT * ((k : ℝ) + 1) * C4 * (2 + 2 * cα) ^
      e4 * (2 * rg) ^ n * Cf)
    (hE : E = Mβ + 2 * e4 + n + 4) :
    2 *
      (((n : ℝ) + 1) * (2 ^ n *
        (2 ^ k * (KT * P ^ (Mβ + 1) * lsq) *
          (((k : ℝ) + 1) * (C4 * (γ + CX + cα * (1 + |g ^ 2|)) ^ e4 *
      (((n : ℝ) + 1) * (νN * (Cf * lnN ^ Cf * env * lamn)) * (2 * g * rg) ^ n)) *
        lamk)) * Lr ^ n)) ≤
      (A₀ + |Cg| * E + Cf) * lnN ^ (A₀ + |Cg| * E + Cf) * Lr ^ n * env * lamkn * N4 := by
  have hln0 : 0 < lnN := by linarith
  have hA0 : 0 ≤ A₀ := by rw [hA₀]; positivity
  have hE0 : (0 : ℝ) ≤ |Cg| * E := by positivity
  have hQ : γ + CX + cα * (1 + |g ^ 2|) ≤ (2 + 2 * cα) * g ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have hgg : g ≤ g ^ 2 := by nlinarith
    nlinarith
  have hQ0 : 0 ≤ γ + CX + cα * (1 + |g ^ 2|) := by positivity
  have hPM : P ^ (Mβ + 1) ≤ g ^ (Mβ + 1) := pow_le_pow_left₀ hP0 hP _
  have hQe : (γ + CX + cα * (1 + |g ^ 2|)) ^ e4 ≤ (2 + 2 * cα) ^ e4 * (g ^ 2) ^ e4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hQ0 hQ _
  have step1 :
      2 * (((n : ℝ) + 1) * (2 ^ n * (2 ^ k * (KT * P ^ (Mβ + 1) * lsq) * (((k : ℝ) + 1) * (C4 *
      (γ + CX + cα * (1 + |g ^ 2|)) ^ e4 *
        (((n : ℝ) + 1) * (νN * (Cf * lnN ^ Cf * env * lamn)) * (2 * g * rg) ^ n)) * lamk)) *
      Lr ^ n)) ≤
      2 *
        (((n : ℝ) + 1) * (2 ^ n *
          (2 ^ k * (KT * g ^ (Mβ + 1) * (4 * g ^ 2 * N4)) * (((k : ℝ) + 1) * (C4 *
      ((2 + 2 * cα) ^ e4 * (g ^ 2) ^ e4) *
        (((n : ℝ) + 1) * (g * (Cf * lnN ^ Cf * env * lamn)) * (2 * g * rg) ^ n)) * lamk)) *
      Lr ^ n)) := by
    gcongr
  refine step1.trans ?_
  have hid :
      2 *
      (((n : ℝ) + 1) * (2 ^ n *
        (2 ^ k * (KT * g ^ (Mβ + 1) * (4 * g ^ 2 * N4)) * (((k : ℝ) + 1) * (C4 *
      ((2 + 2 * cα) ^ e4 * (g ^ 2) ^ e4) *
        (((n : ℝ) + 1) * (g * (Cf * lnN ^ Cf * env * lamn)) * (2 * g * rg) ^ n)) * lamk)) *
      Lr ^ n)) = A₀ * g ^ E * lnN ^ Cf * (Lr ^ n * env * (lamk * lamn) * N4) := by
    rw [hA₀, hE]; ring
  rw [hid, hlam]
  have hX0 : 0 ≤ Lr ^ n * env * lamkn * N4 := by rw [← hlam]; positivity
  have h3 : A₀ * g ^ E * lnN ^ Cf ≤ (A₀ + |Cg| * E + Cf) * lnN ^ (A₀ + |Cg| * E + Cf) := by
    have h31 : g ^ E * lnN ^ Cf ≤ lnN ^ (A₀ + |Cg| * E + Cf) := by
      calc g ^ E * lnN ^ Cf ≤ lnN ^ (|Cg| * E) * lnN ^ Cf :=
            mul_le_mul_of_nonneg_right hgE (Real.rpow_nonneg hln0.le _)
        _ = lnN ^ (|Cg| * E + Cf) := by rw [← Real.rpow_add hln0]
        _ ≤ lnN ^ (A₀ + |Cg| * E + Cf) := Real.rpow_le_rpow_of_exponent_le hln (by linarith)
    have h32 : A₀ ≤ A₀ + |Cg| * E + Cf := by linarith
    calc A₀ * g ^ E * lnN ^ Cf = A₀ * (g ^ E * lnN ^ Cf) := by ring
      _ ≤ (A₀ + |Cg| * E + Cf) * lnN ^ (A₀ + |Cg| * E + Cf) :=
          mul_le_mul h32 h31 (by have := Real.rpow_nonneg hln0.le Cf; positivity) (by linarith)
  calc A₀ * g ^ E * lnN ^ Cf * (Lr ^ n * env * lamkn * N4) ≤
      ((A₀ + |Cg| * E + Cf) * lnN ^ (A₀ + |Cg| * E + Cf)) * (Lr ^ n * env * lamkn * N4) :=
        mul_le_mul_of_nonneg_right h3 hX0
    _ = _ := by ring

set_option maxHeartbeats 400000 in
-- 214757 heartbeats: 23 `positivity`, 17 `linarith`, 6 `simp`; 449-line proof, 21-line statement
/-- Time rows of the Taylor row of the temperature error, the time version of
`cnorm_ftTh_taylor_le`. Under the time envelope bounds of pieces `1` to `i` with rate `L + bbar σ`,
every coefficient of `FtTh_taylor` of piece `i` is jointly smooth, and its `n`-th time derivative is
at most `C (log N)^C (L + bbar σ)^n envScale_i(t) N^(2β(k + n)) N^(-4β)` in `C^k`. -/
theorem timeRows_rowTh_taylor (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (i n k : ℕ), 1 ≤ i → ∀ (C₀ : ℝ), ∃ C : ℝ, ∀ (p : LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → n ≤ j →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      i ≤ p.M →
      (∀ (i' : ℕ), 1 ≤ i' → i' ≤ i → ∀ n' ≤ n, ∀ k' ≤ k + 2 * p.M + 3, ∀ t ∈ Icc B.tIn B.τ,
        EnvTimeBoundAt Pr p R Nprev (fun _ ↦ C₀) (L + bbar * B.sigma κ) i' n' k' t) →
      ∀ (l : ℕ) (s : Fin 2),
        EnvSmooth (Icc B.tIn B.τ) ((Def46.FtTh_taylor R p.N (pieceFam Pr p R Nprev i) i).g l s) ∧
        ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
              (fun s' ↦ (Def46.FtTh_taylor R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
                (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
              lamPow p (k + n) *
              p.N ^ (-(4 * p.β))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun i n k _ C₀ ↦ ⟨0, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨N1, hN1⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨N3, hN3⟩ := piece_smooth_auxMain Pr β Cg
  obtain ⟨N4, hN4⟩ := piece_jointSmooth Pr β Cg
  obtain ⟨N5, hN5⟩ := envTimeRows_of_envTimeBound Pr β Cg
  obtain ⟨cα, hcα1, N6, hN6⟩ := timeRows_phaseFactors β Cg
  obtain ⟨N7, hN7⟩ := polylog_absorb 1 Cg (2 * β) (by positivity)
  obtain ⟨N8, hN8⟩ := polylog_absorb 2 Cg (2 * β) (by positivity)
  refine ⟨max N1 (max N3 (max N4 (max N5 (max N6 (max N7 N8))))), fun i n k hi C₀ ↦ ?_⟩
  obtain ⟨C4, hC4, e4, h4⟩ := timeRows_uM_coef n (k + 2 * Mβ + 3)
  set KT : ℝ := ((Mβ : ℝ) + 1) ^ 2 *
      (((Mβ : ℝ) + 1) ^ (Mβ + 2) * ((Mβ : ℝ) + 1) ^ (Mβ + 2) * 2 ^ Mβ) with hKT
  set c₁ : ℝ := max C₀ 1 with hc₁
  set Cf : ℝ := ((k + 2 * Mβ + 3 + 1 : ℕ) : ℝ) * c₁ with hCf
  set A₀ : ℝ := 8 * ((n : ℝ) + 1) ^ 2 * 2 ^ n * 2 ^ k * KT * ((k : ℝ) + 1) * C4 *
      (2 + 2 * cα) ^ e4 *
    (2 * rowG cα (n + 1)) ^ n * Cf with hA₀
  set E : ℕ := Mβ + 2 * e4 + n + 4 with hEdef
  have hc₁1 : 1 ≤ c₁ := le_max_right _ _
  have hc₁0 : 0 ≤ c₁ := zero_le_one.trans hc₁1
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  have hKT0 : 0 ≤ KT := by rw [hKT]; positivity
  have hcα0 : 0 ≤ cα := zero_le_one.trans hcα1
  have hrg1 : 1 ≤ rowG cα (n + 1) := one_le_pow₀ hcα1
  have hrg0 : 0 ≤ rowG cα (n + 1) := zero_le_one.trans hrg1
  have hA₀0 : 0 ≤ A₀ := by rw [hA₀]; positivity
  clear_value KT c₁ Cf A₀ E
  refine ⟨A₀ + |Cg| * E + Cf, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA j L hBT _ hnj bbar hbbar _ _ hE' l s
  have hpN1 : N1 ≤ p.N := le_trans (le_max_left _ _) hpN
  have hpN3 : N3 ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hpN
  have hpN4 : N4 ≤ p.N :=
    le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hpN
  have hpN5 : N5 ≤ p.N :=
    le_trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) hpN
  have hpN6 : N6 ≤ p.N :=
    le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))))) hpN
  have hpN7 : N7 ≤ p.N :=
    le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))) hpN
  have hpN8 : N8 ≤ p.N :=
    le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))) hpN
  have hpM : p.M = Mβ := by simp only [LayerParams.M, hpβ, hMβ]
  have hwf := hH.wf
  have hτ := hwf.tIn_lt
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hτ
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN0 : p.N ≠ 0 := hNpos.ne'
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hg1 : 1 ≤ p.gauge Cg := hG.Aflat.1.trans hG.Aflat.2
  have hg0 : 0 ≤ p.gauge Cg := by linarith
  have hP1 := K.P_one
  have hP0 : 0 ≤ K.P := zero_le_one.trans hP1
  have hPg : K.P ≤ p.gauge Cg := hG.P
  have hL1 : 1 ≤ L := hP1.trans hBT.P_le
  have hL0 : 0 ≤ L := by linarith
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hLL' : L ≤ L + bbar * B.sigma κ := le_add_of_nonneg_right (mul_nonneg hbbar hσ)
  have hL'1 : 1 ≤ L + bbar * B.sigma κ := hL1.trans hLL'
  have hL'0 : 0 ≤ L + bbar * B.sigma κ := by linarith
  have hM1 : 1 ≤ p.M := by linarith
  obtain ⟨hr, hpos, _, hFs, _⟩ := hN3 p hpβ hpN3 R K Nprev hG hH
  have hP : ∀ t ∈ Icc B.tIn B.τ, PhaseHyp (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) :=
    fun t ht ↦ hN1 p hpβ hpN1 R K Nprev hG hH t ht
  have htIn : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hτ.le⟩
  have hγ1 : 1 ≤ p.gammaStar := (hP B.tIn htIn).one_le_γ
  have hγ0 : 0 ≤ p.gammaStar := by linarith
  have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hCX0 : 0 < K.CX := (hP B.tIn htIn).CX_pos
  have hCXg : K.CX ≤ p.gauge Cg := hG.CX
  have hell0 : 0 < p.ell := p.ell_pos
  have hlam1 : (1 : ℝ) ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1' (by have := p.β_pos; positivity)
  have hlam0 : (0 : ℝ) ≤ p.N ^ (2 * p.β) := by linarith
  have hglam : p.gauge Cg ≤ p.N ^ (2 * p.β) := by
    have h := hN7 p.N hpN7
    rw [one_mul, ← hpβ] at h
    exact h
  have hℓinv : p.ell⁻¹ = p.N ^ (2 * p.β) := by
    unfold LayerParams.ell; rw [Real.rpow_neg hNpos.le, inv_inv]
  have hℓ2le : 2 * (p.gammaStar * p.ell) ≤ 1 := by
    have h := hN8 p.N hpN8
    rw [← hpβ] at h
    have hγg' : p.gammaStar ≤ Real.log p.N ^ Cg := hγg
    have h2 : 2 * p.gammaStar ≤ p.N ^ (2 * p.β) := le_trans (by linarith) h
    calc 2 * (p.gammaStar * p.ell) = (2 * p.gammaStar) * p.ell := by ring
      _ ≤ p.N ^ (2 * p.β) * p.ell := mul_le_mul_of_nonneg_right h2 hell0.le
      _ = 1 := by rw [← hℓinv, inv_mul_cancel₀ hell0.ne']
  have hℓ2pos : 0 < 2 * (p.gammaStar * p.ell) := by positivity
  have hΛ1 : 1 ≤ (2 * (p.gammaStar * p.ell))⁻¹ := (one_le_inv₀ hℓ2pos).mpr hℓ2le
  have hΛlam : (2 * (p.gammaStar * p.ell))⁻¹ ≤ p.N ^ (2 * p.β) := by
    rw [← hℓinv]
    refine inv_anti₀ hell0 ?_
    have : p.ell * 1 ≤ p.ell * (2 * p.gammaStar) := mul_le_mul_of_nonneg_left (by linarith) hell0.le
    linarith
  have hZi : pieceFam Pr p R Nprev i i = piece Pr p R Nprev i :=
    (pieceFam_stable Pr p R Nprev i i).1 le_rfl
  have hZsm : ∀ (l' : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((piece Pr p R Nprev i).om.g l' sl))
      (Icc B.tIn B.τ ×ˢ univ) := fun l' sl ↦ (hN4 p hpβ hpN4 R K Nprev hG hH i hi l' sl).2.1
  have hZs : ∀ t' ∈ Icc B.tIn B.τ, ∀ (l' : ℕ) (sl : Fin 2),
      ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
      (piece Pr p R Nprev i).om.g l' sl t' x = 0 := by rw [← hZi]; exact (hFs i i).2
  have hUMj : ∀ m : Fin 2, ∀ (l' : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞
      (Function.uncurry ((uMpres p.M R.X p.N (piece Pr p R Nprev i).om m).g l' sl))
        (Icc B.tIn B.τ ×ˢ univ) :=
    fun m ↦ piece_jointSmooth_auxUMp R hwf p.N hN0 hr hpos p.M hZsm hZs m
  have hUMjF : ∀ m : Fin 2, ∀ (l' : ℕ) (sl : Fin 2), ContDiffOn ℝ ∞
      (Function.uncurry ((uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om m).g l' sl))
        (Icc B.tIn B.τ ×ˢ univ) := by
    fun_prop
  have hTT := fun d : Fin 2 ↦
      timeRows_rowTh_taylor_aux_gradTh p hwf hBT hM1 d (2 * (p.gammaStar * p.ell)) hℓ2pos hℓ2le
  have hsm : ∀ (l' : ℕ) (sl : Fin 2),
      EnvSmooth (Icc B.tIn B.τ)
        ((Def46.FtTh_taylor R p.N (pieceFam Pr p R Nprev i) i).g l' sl) := by
    intro l' sl
    exact piece_jointSmooth_auxJ_P_add
      (piece_jointSmooth_auxJ_P_smulFun (a := fun t x ↦
        pd 0 (B.PMTh p.M t) x - pd 0 (B.PMTh 1 t) x) (hTT 0).1 (hUMjF 0))
      (piece_jointSmooth_auxJ_P_smulFun (a := fun t x ↦
        pd 1 (B.PMTh p.M t) x - pd 1 (B.PMTh 1 t) x) (hTT 1).1 (hUMjF 1))
      l' sl
  refine ⟨hsm l s, fun t ht ↦ ?_⟩
  have hU0 : ∀ (m : Fin 2) (s' : ℝ), (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om m).g 0 s
      s' = fun _ ↦ 0 :=
    fun m s' ↦ piece_smooth_auxUM0 p.M R.X p.N _ m s s'
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · have hz : (fun x ↦ iteratedDerivWithin n
        (fun s' ↦ (Def46.FtTh_taylor R p.N (pieceFam Pr p R Nprev i) i).g 0 s s' x) (Icc B.tIn B.τ)
          t) = fun _ ↦ 0 := by
      funext x
      have e : (fun s' ↦ (Def46.FtTh_taylor R p.N (pieceFam Pr p R Nprev i) i).g 0 s s' x) =
          fun _ ↦ (0 : ℝ) := by
        funext s'
        change (if 0 ≤ (pieceFam Pr p R Nprev i i).om.L then
            (pd 0 (B.PMTh p.M s') x - pd 0 (B.PMTh 1 s') x) *
                (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om 0).g 0 s s' x
            else 0) +
          (if 0 ≤ (pieceFam Pr p R Nprev i i).om.L then
            (pd 1 (B.PMTh p.M s') x - pd 1 (B.PMTh 1 s') x) *
                (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om 1).g 0 s s' x
            else 0) = 0
        rw [hU0 0, hU0 1]; simp
      rw [e, iteratedDerivWithin_const]; simp
    rw [hz]; exact cnorm_zero_fun_le k _
  by_cases hlL : l ≤ (pieceFam Pr p R Nprev i i).om.L
  swap
  · have hz : (fun x ↦ iteratedDerivWithin n
        (fun s' ↦ (Def46.FtTh_taylor R p.N (pieceFam Pr p R Nprev i) i).g l s s' x) (Icc B.tIn B.τ)
          t) = fun _ ↦ 0 := by
      funext x
      have e : (fun s' ↦ (Def46.FtTh_taylor R p.N (pieceFam Pr p R Nprev i) i).g l s s' x) =
          fun _ ↦ (0 : ℝ) := by
        funext s'
        change (if l ≤ (pieceFam Pr p R Nprev i i).om.L then
            (pd 0 (B.PMTh p.M s') x - pd 0 (B.PMTh 1 s') x) *
                (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om 0).g l s s' x
            else 0) +
          (if l ≤ (pieceFam Pr p R Nprev i i).om.L then
            (pd 1 (B.PMTh p.M s') x - pd 1 (B.PMTh 1 s') x) *
                (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om 1).g l s s' x
            else 0) = 0
        rw [ite_eq_right hlL, ite_eq_right hlL, add_zero]
      rw [e, iteratedDerivWithin_const]; simp
    rw [hz]; exact cnorm_zero_fun_le k _
  set U : Fin 2 → ℝ → R2 → ℝ :=
    fun m ↦ (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om m).g l s with hU
  set T : Fin 2 → ℝ → R2 → ℝ := fun m s' x ↦ pd m (B.PMTh p.M s') x - pd m (B.PMTh 1 s') x with hT
  have e : ∀ x, (fun s' ↦ (Def46.FtTh_taylor R p.N (pieceFam Pr p R Nprev i) i).g l s s' x) =
      fun s' ↦ U 0 s' x * T 0 s' x + U 1 s' x * T 1 s' x := by
    intro x; funext s'
    change (if l ≤ (pieceFam Pr p R Nprev i i).om.L then
        (pd 0 (B.PMTh p.M s') x - pd 0 (B.PMTh 1 s') x) *
            (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om 0).g l s s' x
        else 0) +
      (if l ≤ (pieceFam Pr p R Nprev i i).om.L then
        (pd 1 (B.PMTh p.M s') x - pd 1 (B.PMTh 1 s') x) *
            (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om 1).g l s s' x
        else 0) = _
    rw [ite_eq_left hlL, ite_eq_left hlL]
    simp only [hU, hT]
    ring
  have hUs : ∀ m, EnvSmooth (Icc B.tIn B.τ) (U m) := fun m ↦ hUMjF m l s
  have hTs : ∀ m, EnvSmooth (Icc B.tIn B.τ) (T m) := fun m ↦ (hTT m).1
  have hUT : ∀ m, EnvSmooth (Icc B.tIn B.τ) (fun s' x ↦ U m s' x * T m s' x) :=
    fun m ↦ (hUs m).mul (hTs m)
  have esplit : (fun x ↦ iteratedDerivWithin n
      (fun s' ↦ (Def46.FtTh_taylor R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
        (Icc B.tIn B.τ) t) = fun x ↦
      iteratedDerivWithin n (fun s' ↦ U 0 s' x * T 0 s' x) (Icc B.tIn B.τ) t +
        iteratedDerivWithin n (fun s' ↦ U 1 s' x * T 1 s' x) (Icc B.tIn B.τ) t := by
    funext x
    rw [e x]
    exact iteratedDerivWithin_add ht hUq
        (((timeRows_mul_fun_aux_tslice hτ _ (hUT 0) x) t ht).of_le (hle n))
      (((timeRows_mul_fun_aux_tslice hτ _ (hUT 1) x) t ht).of_le (hle n))
  rw [esplit]
  have hbgn : BgTimeData κ p B K n L := bgTimeData_mono hBT hnj
  have hMX := Xt_le_gauge p R K hH hG
  have hPTR : PhaseTimeRows (Icc B.tIn B.τ) R.X (2 * (p.gammaStar * p.ell)) n
      (cα * (1 + |p.gauge Cg ^ 2|)) K.P
      (rowG cα (n + 1) * (L + K.P ^ 2)) :=
    timeRows_rowTh_quad_aux_ptrMono
      (hN6 p hpβ hpN6 R K Nprev hG hH hA n L hbgn (p.gauge Cg ^ 2) hMX hL1) (Nat.le_succ n)
  have henv0 : ∀ t' ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i t' := fun t' ht' ↦ by
    unfold envScale
    have := (hA t' ht').1
    have : 0 < p.thetaSeed := by unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos hNpos _
    positivity
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Background.nu; positivity
  have hETB : ∀ n' ≤ n, ∀ k' ≤ k + 2 * Mβ + 3, ∀ t' ∈ Icc B.tIn B.τ,
      EnvTimeBoundAt Pr p R Nprev (fun _ ↦ c₁) (L + bbar * B.sigma κ) i n' k' t' := by
    intro n' hn' k' hk' t' ht'
    rw [hc₁]
    exact timeRows_rowTh_quad_aux_etbMono Pr p R Nprev hlog1 (zero_le_one.trans (le_max_right _ _))
        (le_max_left _ _)
      hL'0 (henv0 t' ht') hν0 (hE' i hi le_rfl n' hn' k' (by rw [hpM]; exact hk') t' ht')
  have hEnv := fun q : Fin 2 ↦
      (hN5 p hpβ hpN5 R K Nprev hG hH hA (fun _ ↦ c₁) (L + bbar * B.sigma κ) i n
    (k + 2 * Mβ + 3) hi (fun _ ↦ hc₁0) hL'0 hETB l hl1 q).2
  have hgrows := timeRows_parA_aux_grows hτ (hEnv 0)
  have hG0 := hgrows.2.2.2.2.1
  have hKPlam : K.P ≤ p.N ^ (2 * p.β) := hPg.trans hglam
  have h4' := h4 hτ R.X p.M p.gammaStar K.CX (p.gammaStar * p.ell) (cα * (1 + |p.gauge Cg ^ 2|)) K.P
    (rowG cα (n + 1) * (L + K.P ^ 2)) hP hPTR p.N hN1' l hl1 (piece Pr p R Nprev i).om _
      (p.N ^ (2 * p.β)) hEnv hKPlam
  have hUeq : ∀ m : Fin 2, U m = (uMpres p.M R.X p.N (piece Pr p R Nprev i).om m).g l s :=
    fun m ↦ by rw [hU, hZi]
  have hUz : ∀ (m : Fin 2), ∀ s' ∈ Icc B.tIn B.τ,
      ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell), U m s' x = 0 := by
    intro m s' hs' x hx
    exact uMpres_eq_zero_off (X := R.X) (N := p.N) (t := s') Metric.isClosed_closedBall p.M
      (fun l' sl y hy ↦ hZs s' hs' l' sl y hy) m l s x hx
  have hUsupp : ∀ (m : Fin 2), ∀ a ≤ n,
      tsupport (fun x ↦ iteratedDerivWithin a (fun s' ↦ U m s' x) (Icc B.tIn B.τ) t) ⊆
      Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)) := by
    intro m a _
    refine (closure_minimal (t := Metric.closedBall (0 : R2) (p.gammaStar * p.ell)) (fun x hx ↦ ?_)
      Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball (by linarith [hr]))
    by_contra hx'
    refine hx ?_
    have heq : Set.EqOn (fun s' ↦ U m s' x) (fun _ ↦ (0 : ℝ)) (Icc B.tIn B.τ) :=
      fun s' hs' ↦ hUz m s' hs' x hx'
    change iteratedDerivWithin a (fun s' ↦ U m s' x) (Icc B.tIn B.τ) t = 0
    rw [iteratedDerivWithin_congr heq ht, iteratedDerivWithin_const]; simp
  set ℓ₂ : ℝ := 2 * (p.gammaStar * p.ell) with hℓ₂
  set KKp : ℝ := ((p.M : ℝ) + 1) ^ 2 *
    (K.P ^ (p.M + 1) * ((p.M : ℝ) + 1) ^ (p.M + 2) *
      ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M) with hKKp
  have hKKp0 : 0 ≤ KKp := by rw [hKKp]; positivity
  set lam : ℝ := p.N ^ (2 * p.β) with hlam
  set Lr : ℝ := L + bbar * B.sigma κ with hLr
  set Q : ℝ := p.gammaStar + K.CX + cα * (1 + |p.gauge Cg ^ 2|) with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  set Θr : ℝ := rowG cα (n + 1) * (L + K.P ^ 2) with hΘr
  set W : ℝ := 2 * p.gauge Cg * rowG cα (n + 1) with hW
  clear_value ℓ₂ KKp lam Lr Q Θr W
  have hW1 : 1 ≤ W := by
    have h := mul_le_mul hg1 hrg1 zero_le_one hg0
    rw [one_mul] at h
    rw [hW]; linarith
  have hYW : K.P * Θr ≤ W * Lr := by
    rw [hΘr, hW, hLr]
    have h1 : L + K.P ^ 2 ≤ 2 * (L + bbar * B.sigma κ) := by linarith [hBT.P2_le]
    have h2 : K.P * (rowG cα (n + 1) * (L + K.P ^ 2)) ≤
        p.gauge Cg * (rowG cα (n + 1) * (2 * (L + bbar * B.sigma κ))) :=
      mul_le_mul hPg (mul_le_mul_of_nonneg_left h1 hrg0) (by positivity) hg0
    linarith
  have hY0 : 0 ≤ K.P * Θr := by rw [hΘr]; positivity
  set Gω : ℕ → ℝ → ℝ := fun n' t' ↦
      B.nu κ p.N * l * ((∑ k' ∈ Finset.range (k + 2 * Mβ + 3 + 1), (fun _ ↦ c₁) (n' + k')) *
    Real.log p.N ^ (∑ k' ∈ Finset.range (k + 2 * Mβ + 3 + 1), (fun _ ↦ c₁) (n' + k')) * Lr ^ n' *
    envScale p R i t' * lamPow p n')
  set Xg : ℝ := B.nu κ p.N * l * (Cf * Real.log p.N ^ Cf * envScale p R i t * lamPow p n) with hXg
  have hXg0 : 0 ≤ Xg := by
    rw [hXg]; have := henv0 t ht; have := Real.rpow_nonneg hlog0 Cf
    have : 0 ≤ lamPow p n := Real.rpow_nonneg hNpos.le _
    positivity
  clear_value Xg
  have hGle : ∀ b ≤ n, Gω b t ≤ Xg * Lr ^ b := by
    intro b hb
    have hsum : (∑ k' ∈ Finset.range (k + 2 * Mβ + 3 + 1), (fun _ ↦ c₁) (b + k')) = Cf := by cas
    have hlp : lamPow p b ≤ lamPow p n := by
      unfold lamPow
      exact Real.rpow_le_rpow_of_exponent_le hN1' (by have := p.β_pos; gcongr)
    change B.nu κ p.N * l * ((∑ k' ∈ Finset.range (k + 2 * Mβ + 3 + 1), (fun _ ↦ c₁) (b + k')) *
      Real.log p.N ^ (∑ k' ∈ Finset.range (k + 2 * Mβ + 3 + 1), (fun _ ↦ c₁) (b + k')) * Lr ^ b *
      envScale p R i t * lamPow p b) ≤ Xg * Lr ^ b
    rw [hsum, hXg]
    have h0 : 0 ≤ B.nu κ p.N * l * (Cf * Real.log p.N ^ Cf * envScale p R i t) * Lr ^ b := by
      have := henv0 t ht; have := Real.rpow_nonneg hlog0 Cf; positivity
    calc B.nu κ p.N * l * (Cf * Real.log p.N ^ Cf * Lr ^ b * envScale p R i t * lamPow p b)
        = (B.nu κ p.N * l * (Cf * Real.log p.N ^ Cf * envScale p R i t) * Lr ^ b) *
          lamPow p b := by ring
      _ ≤ (B.nu κ p.N * l * (Cf * Real.log p.N ^ Cf * envScale p R i t) * Lr ^ b) * lamPow p n :=
          mul_le_mul_of_nonneg_left hlp h0
      _ = _ := by ring
  have hPC : ∀ a ≤ n, phaseConv Gω (K.P * Θr) a t ≤ ((n : ℝ) + 1) * Xg * W ^ n * Lr ^ a := by
    intro a ha
    have h := timeRows_rowTh_taylor_aux_phaseConv Gω Xg Lr W (K.P * Θr) a t hXg0 hL'1 hW1 hY0 hYW
      (fun b hb ↦ hGle b (hb.trans ha))
    refine h.trans ?_
    have h1 : ((a : ℝ) + 1) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ ha
    have h2 : W ^ a ≤ W ^ n := pow_le_pow_right₀ hW1 ha
    gcongr
  set TB : ℝ := 2 ^ n * (2 ^ k * (KKp * ℓ₂ ^ 2) * (((k : ℝ) + 1) * (C4 * Q ^ e4 *
    (((n : ℝ) + 1) * Xg * W ^ n / (p.N * l))) * lam ^ k)) * Lr ^ n with hTB
  clear_value TB
  have hterm : ∀ m : Fin 2,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
        (fun s' ↦ U m s' x * T m s' x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (((n : ℝ) + 1) * TB) := by
    intro m
    have hp := timeRows_rowTh_taylor_aux_prodT hτ (U m) (T m) (hUs m) (hTs m) ℓ₂ ℓ₂⁻¹ hΛ1
      (fun b ↦ (KKp * ℓ₂ ^ 2) * L ^ b) (fun b ↦ by positivity) n k t ht (hUsupp m)
      (fun b hb v _ y hy ↦ (hTT m).2 b (hb.trans hnj) t ht v y hy)
    refine hp.trans (ENNReal.ofReal_le_ofReal ?_)
    have hNl : 0 < p.N * l := by positivity
    have hIn : ∀ a ≤ n, ∑ i' ∈ Finset.range (k + 1),
        Analysis.cn i' (fun x ↦ iteratedDerivWithin a (fun s' ↦ U m s' x) (Icc B.tIn B.τ) t) *
          ℓ₂⁻¹ ^ (k - i') ≤
        ((k : ℝ) + 1) * (C4 * Q ^ e4 * (((n : ℝ) + 1) * Xg * W ^ n * Lr ^ a / (p.N * l))) *
          lam ^ k := by
      intro a ha
      have hZ0 : 0 ≤ C4 * Q ^ e4 * (((n : ℝ) + 1) * Xg * W ^ n * Lr ^ a / (p.N * l)) := by
        have : 0 ≤ W := by linarith
        positivity
      refine timeRows_rowTh_taylor_aux_innerSum _ _ lam ℓ₂⁻¹ k hZ0 (by positivity) hΛlam
          fun i' hi' ↦ ?_
      have hb := h4' a ha t ht i' (by rw [hpM]; omega) m s
      rw [← hUeq m] at hb
      have hpc0 : 0 ≤ phaseConv Gω (K.P * Θr) a t := by
        unfold phaseConv
        exact Finset.sum_nonneg fun b hb' ↦
            mul_nonneg (hG0 b ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hb')).trans ha) t ht)
          (pow_nonneg hY0 _)
      have h1 : Analysis.cn i' (fun x ↦
          iteratedDerivWithin a (fun s' ↦ U m s' x) (Icc B.tIn B.τ) t) ≤
          C4 * Q ^ e4 * (phaseConv Gω (K.P * Θr) a t / (p.N * l) * lam ^ i') :=
        ENNReal.toReal_le_of_le_ofReal (by positivity) hb
      refine h1.trans ?_
      have h2 : phaseConv Gω (K.P * Θr) a t / (p.N * l) ≤
          ((n : ℝ) + 1) * Xg * W ^ n * Lr ^ a / (p.N * l) :=
        div_le_div_of_nonneg_right (hPC a ha) hNl.le
      calc C4 * Q ^ e4 * (phaseConv Gω (K.P * Θr) a t / (p.N * l) * lam ^ i')
          = C4 * Q ^ e4 * (phaseConv Gω (K.P * Θr) a t / (p.N * l)) * lam ^ i' := by ring
        _ ≤ C4 * Q ^ e4 * (((n : ℝ) + 1) * Xg * W ^ n * Lr ^ a / (p.N * l)) * lam ^ i' := by gcongr
    have hTBa : ∀ a ∈ Finset.range (n + 1),
        (n.choose a : ℝ) * (2 ^ k * ((KKp * ℓ₂ ^ 2) * L ^ (n - a)) *
        ∑ i' ∈ Finset.range (k + 1),
          Analysis.cn i' (fun x ↦ iteratedDerivWithin a
            (fun s' ↦ U m s' x) (Icc B.tIn B.τ) t) * ℓ₂⁻¹ ^
            (k - i')) ≤ TB := by
      intro a ha
      have ha' : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      have hch : (n.choose a : ℝ) ≤ 2 ^ n := by
        have h := Nat.choose_le_two_pow n a
        exact_mod_cast h
      have hLL : L ^ (n - a) * Lr ^ a ≤ Lr ^ n := by
        calc L ^ (n - a) * Lr ^ a ≤ Lr ^ (n - a) * Lr ^ a :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL0 hLL' _) (by positivity)
          _ = Lr ^ n := by rw [← pow_add, Nat.sub_add_cancel ha']
      calc (n.choose a : ℝ) * (2 ^ k * ((KKp * ℓ₂ ^ 2) * L ^ (n - a)) *
            ∑ i' ∈ Finset.range (k + 1),
              Analysis.cn i' (fun x ↦ iteratedDerivWithin a (fun s' ↦ U m s' x) (Icc B.tIn B.τ) t) *
                ℓ₂⁻¹ ^ (k - i'))
          ≤ (n.choose a : ℝ) * (2 ^ k * ((KKp * ℓ₂ ^ 2) * L ^ (n - a)) *
            (((k : ℝ) + 1) * (C4 * Q ^ e4 * (((n : ℝ) + 1) * Xg * W ^ n * Lr ^ a / (p.N * l))) *
              lam ^ k)) := by
            gcongr
            exact hIn a ha'
        _ = (n.choose a : ℝ) * (2 ^ k * (KKp * ℓ₂ ^ 2) * (((k : ℝ) + 1) * (C4 * Q ^ e4 *
            (((n : ℝ) + 1) * Xg * W ^ n / (p.N * l))) * lam ^ k)) * (L ^ (n - a) * Lr ^ a) := by
            ring
        _ ≤ TB := by
            rw [hTB]; gcongr
    calc ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * (2 ^ k * ((KKp * ℓ₂ ^ 2) * L ^ (n - a)) *
          ∑ i' ∈ Finset.range (k + 1),
            Analysis.cn i' (fun x ↦ iteratedDerivWithin a (fun s' ↦ U m s' x) (Icc B.tIn B.τ) t) *
              ℓ₂⁻¹ ^ (k - i'))
        ≤ ∑ _ ∈ Finset.range (n + 1), TB := Finset.sum_le_sum hTBa
      _ = ((n : ℝ) + 1) * TB := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hTB0 : 0 ≤ ((n : ℝ) + 1) * TB := by
    rw [hTB]; have : 0 ≤ W := by linarith
    positivity
  have hxs := fun m : Fin 2 ↦ timeRows_mul_fun_aux_xsmooth hτ _ (hUT m) n t ht
  refine (cnorm_add_le_ofReal (hxs 0) (hxs 1) hTB0 hTB0 (hterm 0) (hterm 1)).trans
      (ENNReal.ofReal_le_ofReal ?_)
  have hνN : B.nu κ p.N / p.N ≤ p.gauge Cg := by
    have eν : B.nu κ p.N / p.N = Real.sqrt (κ / B.Aflat) := by unfold Background.nu; field_simp
    rw [eν]
    obtain ⟨hk0, hk1, -⟩ := hG.kappa
    have hA1 := hG.Aflat.1
    have h1 : κ / B.Aflat ≤ p.gauge Cg := (div_le_self hk0.le hA1).trans hk1
    calc Real.sqrt (κ / B.Aflat) ≤ Real.sqrt (p.gauge Cg) := Real.sqrt_le_sqrt h1
      _ ≤ p.gauge Cg := (Real.sqrt_le_left hg0).mpr (le_self_pow₀ hg1 two_ne_zero)
  have hν0' : 0 ≤ B.nu κ p.N / p.N := by positivity
  have hell2 : p.ell ^ 2 = p.N ^ (-(4 * p.β)) := by
    unfold LayerParams.ell
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
  have hN4 : 0 ≤ p.N ^ (-(4 * p.β)) := Real.rpow_nonneg hNpos.le _
  have hlsq : ℓ₂ ^ 2 ≤ 4 * p.gauge Cg ^ 2 * p.N ^ (-(4 * p.β)) := by
    rw [hℓ₂, ← hell2]
    calc (2 * (p.gammaStar * p.ell)) ^ 2 = 4 * (p.gammaStar ^ 2 * p.ell ^ 2) := by ring
      _ ≤ 4 * (p.gauge Cg ^ 2 * p.ell ^ 2) := by gcongr
      _ = 4 * p.gauge Cg ^ 2 * p.ell ^ 2 := by ring
  have hgpow : p.gauge Cg ^ E ≤ Real.log p.N ^ (|Cg| * E) := by
    unfold LayerParams.gauge
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
    exact Real.rpow_le_rpow_of_exponent_le hlog1
        (mul_le_mul_of_nonneg_right (le_abs_self Cg) (Nat.cast_nonneg E))
  have hlamkn : lam ^ k * lamPow p n = lamPow p (k + n) := by
    rw [hlam, lamPow, lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
    congr 1; push_cast; ring
  have hKKpe : KKp = KT * K.P ^ (Mβ + 1) := by rw [hKKp, hKT, hpM]; ring
  have hXgN : ((n : ℝ) + 1) * Xg * W ^ n / (p.N * l) =
      ((n : ℝ) + 1) * ((B.nu κ p.N / p.N) *
        (Cf * Real.log p.N ^ Cf * envScale p R i t * lamPow p n)) *
        (2 * p.gauge Cg * rowG cα (n + 1)) ^ n := by
    rw [hXg, hW]; field_simp
  have hid : ((n : ℝ) + 1) * TB + ((n : ℝ) + 1) * TB =
      2 *
        (((n : ℝ) + 1) * (2 ^ n *
          (2 ^ k * (KT * K.P ^ (Mβ + 1) * ℓ₂ ^ 2) * (((k : ℝ) + 1) * (C4 * Q ^ e4 *
        (((n : ℝ) + 1) * ((B.nu κ p.N / p.N) *
          (Cf * Real.log p.N ^ Cf * envScale p R i t * lamPow p n)) *
        (2 * p.gauge Cg * rowG cα (n + 1)) ^ n)) * lam ^ k)) * Lr ^ n)) := by
    rw [hTB, hXgN, hKKpe]; ring
  rw [hid, hQ]
  exact timeRows_rowTh_taylor_aux_fold n k Mβ e4 E KT C4 cα (rowG cα (n + 1)) Cf Cg (p.gauge Cg) K.P
      p.gammaStar K.CX
    (B.nu κ p.N / p.N) (ℓ₂ ^ 2) (p.N ^ (-(4 * p.β))) (Real.log p.N) Lr (envScale p R i t)
      (lam ^ k) (lamPow p n)
    (lamPow p (k + n)) A₀ hKT0 hC4 hcα0 hrg1 hCf0 hg1 hP0 hPg hγ0 hγg hCX0.le hCXg hν0' hνN
      (sq_nonneg _) hlsq hN4 hlog1
    hgpow hlamkn (pow_nonneg hlam0 k) (Real.rpow_nonneg hNpos.le _) (henv0 t ht) hL'0 hA₀ hEdef

/-- Pointwise Leibniz rule in time and space for a product `u v`: if the mixed derivatives of `u`
and `v` are at most `Ag` and `Bh` and every product `Ag n' a' Bh (n - n') b'` with `a' + b' ≤ |w|`
is at most `Mb`, the derivative `w` of the `n`-th time derivative of `u v` is at most
`2^|w| 2^n Mb`. -/
theorem timeRows_rowTh_transport_aux_leib3 {a b : ℝ} (hab : a < b) (u v : ℝ → R2 → ℝ)
    (hu : EnvSmooth (Icc a b) u) (hv : EnvSmooth (Icc a b) v) (n : ℕ) (t : ℝ)
    (ht : t ∈ Icc a b) (y : R2)
    (Ag Bh : ℕ → ℕ → ℝ) (Mb : ℝ) (w : List (Fin 2))
    (hub : ∀ n' ≤ n, ∀ u' : List (Fin 2), u'.length ≤ w.length →
      |iteratedPartialDeriv u' (fun x ↦ iteratedDerivWithin n' (fun s ↦ u s x) (Icc a b) t) y| ≤
          Ag n' u'.length)
    (hvb : ∀ n' ≤ n, ∀ v' : List (Fin 2), v'.length ≤ w.length →
      |iteratedPartialDeriv v' (fun x ↦ iteratedDerivWithin n' (fun s ↦ v s x) (Icc a b) t) y| ≤
          Bh n' v'.length)
    (hM : ∀ n' ≤ n, ∀ a' b' : ℕ, a' + b' ≤ w.length → Ag n' a' * Bh (n - n') b' ≤ Mb) :
    |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ u s x * v s x) (Icc a b) t) y| ≤
      2 ^ w.length * 2 ^ n * Mb := by
  have hUq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hLeib : (fun x ↦ iteratedDerivWithin n (fun s ↦ u s x * v s x) (Icc a b) t) =
      fun x ↦ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (iteratedDerivWithin i (fun s ↦ u s x) (Icc a b) t * iteratedDerivWithin (n - i)
          (fun s ↦ v s x) (Icc a b) t) := by
    funext x
    have hfx : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ u s x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab u hu x) t ht).of_le (by exact_mod_cast le_top)
    have hgx : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ v s x) (Icc a b) t :=
      ((timeRows_mul_fun_aux_tslice hab v hv x) t ht).of_le (by exact_mod_cast le_top)
    have hmul := iteratedDerivWithin_mul ht hUq hfx hgx
    have hfg : (fun s ↦ u s x * v s x) = (fun s ↦ u s x) * (fun s ↦ v s x) := rfl
    rw [hfg, hmul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsmF : ∀ i ∈ Finset.range (n + 1), ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin i (fun s ↦ u s x) (Icc a b) t * iteratedDerivWithin (n - i)
        (fun s ↦ v s x) (Icc a b) t) :=
    fun i _ ↦ (timeRows_mul_fun_aux_xsmooth hab u hu i t ht).mul
      (timeRows_mul_fun_aux_xsmooth hab v hv (n - i) t ht)
  rw [hLeib, timeRows_recip_aux_sum (Finset.range (n + 1)) (fun i ↦ (n.choose i : ℝ)) _ hsmF w y]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      |(n.choose i : ℝ) * iteratedPartialDeriv w (fun x ↦
        iteratedDerivWithin i (fun s ↦ u s x) (Icc a b) t * iteratedDerivWithin (n - i)
          (fun s ↦ v s x) (Icc a b) t) y| ≤
      (n.choose i : ℝ) * (2 ^ w.length * Mb) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.choose i : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hF : ContDiff ℝ w.length (fun x ↦ iteratedDerivWithin i (fun s ↦ u s x) (Icc a b) t) :=
      (timeRows_mul_fun_aux_xsmooth hab u hu i t ht).of_le (by exact_mod_cast le_top)
    have hG : ContDiff ℝ w.length (fun x ↦
        iteratedDerivWithin (n - i) (fun s ↦ v s x) (Icc a b) t) :=
      (timeRows_mul_fun_aux_xsmooth hab v hv (n - i) t ht).of_le (by exact_mod_cast le_top)
    refine Analysis.abs_iteratedPartialDeriv_mul_le_of_prod {y} w _ _ Mb hF hG
        (fun u' v' huv z hz ↦ ?_) y rfl
    have hz' : z = y := hz
    subst hz'
    have h1 := hub i hi' u' (by omega)
    have h2 := hvb (n - i) (Nat.sub_le n i) v' (by omega)
    exact (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)).trans (hM i hi' _ _ huv)
  calc |∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin i (fun s ↦ u s x) (Icc a b) t * iteratedDerivWithin (n - i)
            (fun s ↦ v s x) (Icc a b) t) y|
      ≤ ∑ i ∈ Finset.range (n + 1), |(n.choose i : ℝ) * iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin i (fun s ↦ u s x) (Icc a b) t * iteratedDerivWithin (n - i)
            (fun s ↦ v s x) (Icc a b) t) y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 ^ w.length * Mb) :=
      Finset.sum_le_sum hterm
    _ = 2 ^ w.length * 2 ^ n * Mb := by
        rw [← Finset.sum_mul]
        have hsum : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [hsum]; ring

/-- Time rows of a component of the background velocity beyond its linear Taylor part,
`P_M U_c - P_1 U_c`. It is jointly smooth, and on the disc `|x| ≤ 2ℓ'` (with `ℓ' ≤ 1`) the space
derivatives `w` of its `a`-th time derivative are at most a constant in `M` times
`K.P^(M + 1) L^a ℓ'^max(3 - |w|, 0)`. -/
private theorem timeRows_rowTh_transport_aux_taylorU {κ : ℝ} (p : LayerParams) {B : Background}
    {K : S4Const} {j : ℕ} {L : ℝ}
    (hwf : B.WellFormed) (hbg : BgTimeData κ p B K j L) (hM1 : 1 ≤ p.M) (c : Fin 2)
    (ℓ' : ℝ) (hℓ : 0 < ℓ')
    (hℓ1 : ℓ' ≤ 1) :
    EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
      Analysis.taylorTrunc p.M (fun y ↦ B.U s y c) x -
        Analysis.taylorTrunc 1 (fun y ↦ B.U s y c) x) ∧
    ∀ a ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ (w : List (Fin 2)) (x : R2), ‖x‖ ≤ 2 * ℓ' →
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin a (fun s ↦
        Analysis.taylorTrunc p.M (fun y ↦ B.U s y c) x -
          Analysis.taylorTrunc 1 (fun y ↦ B.U s y c) x) (Icc
          B.tIn B.τ) t) x| ≤
        ((p.M : ℝ) + 1) ^ 2 * (K.P ^ (p.M + 1) * ((p.M : ℝ) + 1) ^ (p.M + 2) *
          ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M) *
          L ^ a * ℓ' ^ (max (3 - w.length) 0) := by
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  set U : ℝ → R2 → ℝ := fun s y ↦ B.U s y c
  have hU : EnvSmooth (Icc B.tIn B.τ) U := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 c) (Icc B.tIn B.τ ×ˢ univ)
    exact (EuclideanSpace.proj c : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hwf.smoothU
  obtain ⟨hsM, hcM⟩ := timeRows_rowTh_taylor_aux_tayComm hab U hU p.M
  obtain ⟨hs1, hc1⟩ := timeRows_rowTh_taylor_aux_tayComm hab U hU 1
  refine ⟨hsM.sub hs1, ?_⟩
  intro a ha t ht w x hx
  have hP1 := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hbg.P_le
  have hLa : 0 < L ^ a := by positivity
  set g : R2 → ℝ := fun y ↦ iteratedDerivWithin a (fun s ↦ U s y) (Icc B.tIn B.τ) t with hgdef
  set h : R2 → ℝ := fun y ↦ (L ^ a)⁻¹ * g y
  have hgs : ContDiff ℝ ∞ g := timeRows_mul_fun_aux_xsmooth hab U hU a t ht
  have hhs : ContDiff ℝ (⊤ : ℕ∞) h := contDiff_const.mul hgs
  have hodd : Analysis.IsOdd h := by
    intro y
    change (L ^ a)⁻¹ * iteratedDerivWithin a (fun s ↦ U s (-y)) (Icc B.tIn B.τ) t =
      -((L ^ a)⁻¹ * iteratedDerivWithin a (fun s ↦ U s y) (Icc B.tIn B.τ) t)
    have hneg : ∀ s ∈ Icc B.tIn B.τ, U s (-y) = (-1) * U s y := by
      intro s hs
      change B.U s (-y) c = (-1) * B.U s y c
      rw [hwf.oddU s hs y, PiLp.neg_apply]; ring
    rw [iteratedDerivWithin_congr hneg ht, iteratedDerivWithin_const_mul_field]
    ring
  have hb : ∀ k ≤ p.M, Analysis.cnormOn (Metric.ball (0 : R2) 2) k h ≤
      ENNReal.ofReal (K.P ^ (k + 1)) := by
    intro k hk
    have h1 := hbg.dtU' a ha t ht c k (by nlinarith [Nat.zero_le p.m0, Nat.zero_le p.M])
    have h2 := BoussinesqBlowup.Evolution.cnormOn_const_mul_le (L ^ a)⁻¹ h1
    rw [abs_of_pos (by positivity), show (L ^ a)⁻¹ * (K.P ^ (k + 1) * L ^ a) = K.P ^ (k + 1) by
      field_simp] at h2
    exact h2
  obtain ⟨-, hT⟩ := abs_deriv_taylorTrunc_sub_one_le p.M hM1 h K.P hP1 hhs hodd hb ℓ' hℓ hℓ1
  have hid : (fun x ↦ iteratedDerivWithin a (fun s ↦
      Analysis.taylorTrunc p.M (fun y ↦ B.U s y c) x -
        Analysis.taylorTrunc 1 (fun y ↦ B.U s y c) x) (Icc
        B.tIn B.τ) t) =
      fun x ↦ L ^ a * (Analysis.taylorTrunc p.M h x - Analysis.taylorTrunc 1 h x) := by
    funext x'
    have hsub : iteratedDerivWithin a ((fun s ↦ Analysis.taylorTrunc p.M (U s) x') -
        (fun s ↦ Analysis.taylorTrunc 1 (U s) x'))
        (Icc B.tIn B.τ) t = iteratedDerivWithin a (fun s ↦ Analysis.taylorTrunc p.M (U s) x')
          (Icc B.tIn B.τ) t -
          iteratedDerivWithin a (fun s ↦ Analysis.taylorTrunc 1 (U s) x') (Icc B.tIn B.τ) t :=
      iteratedDerivWithin_sub ht hUq
        (((timeRows_mul_fun_aux_tslice hab _ hsM x') t ht).of_le (by exact_mod_cast le_top))
        (((timeRows_mul_fun_aux_tslice hab _ hs1 x') t ht).of_le (by exact_mod_cast le_top))
    change iteratedDerivWithin a ((fun s ↦ Analysis.taylorTrunc p.M (U s) x') -
        (fun s ↦ Analysis.taylorTrunc 1 (U s) x'))
      (Icc B.tIn B.τ) t = _
    rw [hsub, hcM a t ht x', hc1 a t ht x', ← hgdef, timeRows_rowTh_taylor_aux_tayLin,
      timeRows_rowTh_taylor_aux_tayLin, mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hLa.ne',
        one_mul, one_mul]
  rw [hid, Analysis.iterPartial_const_mul, abs_mul, abs_of_pos hLa]
  calc L ^ a * |iteratedPartialDeriv w (fun x ↦
        Analysis.taylorTrunc p.M h x - Analysis.taylorTrunc 1 h x) x|
      ≤ L ^ a * (((p.M : ℝ) + 1) ^ 2 *
        (K.P ^ (p.M + 1) * ((p.M : ℝ) + 1) ^ (p.M + 2) * ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M) *
          ℓ' ^ (max (3 - w.length) 0)) := mul_le_mul_of_nonneg_left (hT w x hx) hLa.le
    _ = _ := by ring

/-- Time rows of the transport row of the temperature error, the time version of
`exists_cnorm_ftTh_transport_le`. Under the time envelope bounds of pieces `1` to `i` with rate
`L + bbar σ`, every coefficient of `FtTh_transport` of piece `i` is jointly smooth, and its `n`-th
time derivative is at most `C (log N)^C (L + bbar σ)^n envScale_i(t) N^(2β(k + n)) N^(-4β)` in
`C^k`. -/
theorem timeRows_rowTh_transport (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (i n k : ℕ), 1 ≤ i → ∀ (C₀ : ℝ), ∃ C : ℝ, ∀ (p : LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → n ≤ j →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      i ≤ p.M →
      (∀ (i' : ℕ), 1 ≤ i' → i' ≤ i → ∀ n' ≤ n, ∀ k' ≤ k + 2 * p.M + 3, ∀ t ∈ Icc B.tIn B.τ,
        EnvTimeBoundAt Pr p R Nprev (fun _ ↦ C₀) (L + bbar * B.sigma κ) i' n' k' t) →
      ∀ (l : ℕ) (s : Fin 2),
        EnvSmooth (Icc B.tIn B.τ) ((Def46.FtTh_transport R p.N (pieceFam Pr p R Nprev i) i).g l s) ∧
        ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
              (fun s' ↦ (Def46.FtTh_transport R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
                (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
              lamPow p (k + n) *
              p.N ^ (-(4 * p.β))) := by
  by_cases hβ0 : 0 < β
  swap
  · refine ⟨0, fun i n k _ C₀ ↦ ⟨0, ?_⟩⟩
    intro p hβ; intros
    exact absurd (hβ ▸ p.β_pos) hβ0
  obtain ⟨N₁, hN₁⟩ := piece_jointSmooth Pr β Cg
  obtain ⟨N₂, hN₂⟩ := exists_log_rpow_le_rpow Cg (by positivity : 0 < 2 * β)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨KM, hKM⟩ : ∃ KM : ℝ, KM = ((M₀ : ℝ) + 1) ^ 2 *
      (((M₀ : ℝ) + 1) ^ (M₀ + 2) * ((M₀ : ℝ) + 1) ^ (M₀ + 2) * 2 ^ M₀) := ⟨_, rfl⟩
  have hKM0 : 0 ≤ KM := by rw [hKM]; positivity
  refine ⟨max N₁ N₂, fun i n k hi C₀ ↦
    ⟨2 ^ (k + n + 1) * (|C₀| + 1) * KM + |C₀| + ((M₀ : ℝ) + 4) * |Cg| + 1, ?_⟩⟩
  intro p hβ hN κ B R K Nprev hG hS hA j L hbg hNL hnj bbar hbbar hamp hiM hE l s
  have hN1' : N₁ ≤ p.N := (le_max_left _ _).trans hN
  have hN2' : N₂ ≤ p.N := (le_max_right _ _).trans hN
  obtain ⟨hNpos, hlog, hgpos, hg1⟩ := gauge_basic_bounds p hG
  set C : ℝ := 2 ^ (k + n + 1) * (|C₀| + 1) * KM + |C₀| + ((M₀ : ℝ) + 4) * |Cg| + 1 with hCdef
  have hC1 : 2 ^ (k + n + 1) * |C₀| * KM ≤ C := by
    have : 0 ≤ 2 ^ (k + n + 1) * KM := by positivity
    have := abs_nonneg C₀; have := abs_nonneg Cg
    nlinarith
  have hC2 : C₀ + Cg * ((M₀ : ℝ) + 4) ≤ C := by
    have := le_abs_self C₀; have := le_abs_self Cg
    have : Cg * ((M₀ : ℝ) + 4) ≤ ((M₀ : ℝ) + 4) * |Cg| := by nlinarith [abs_nonneg Cg]
    have : 0 ≤ 2 ^ (k + n + 1) * (|C₀| + 1) * KM := by positivity
    linarith
  set Lg := Real.log p.N with hLgdef
  have hLgpos : 0 < Lg := by linarith
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold LayerParams.M; rw [hβ]
  have hM1 : 1 ≤ p.M := by linarith
  have hZ : pieceFam Pr p R Nprev i i = piece Pr p R Nprev i :=
    (pieceFam_stable Pr p R Nprev i i).1 le_rfl
  have hP1 := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hbg.P_le
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hLL' : L ≤ L + bbar * B.sigma κ := le_add_of_nonneg_right (mul_nonneg hbbar hσ0)
  have hL'1 : 1 ≤ L + bbar * B.sigma κ := hL1.trans hLL'
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlam : ∀ a : ℕ, 0 < lamPow p a := fun a ↦ by
    unfold lamPow; exact Real.rpow_pos_of_pos hNpos _
  have hlamdef : ∀ m : ℕ, lamPow p m = p.N ^ (2 * p.β * (m : ℝ)) := fun m ↦ rfl
  have hlamadd : ∀ a' b' : ℕ, lamPow p (a' + b') = lamPow p a' * lamPow p b' := by
    intro a' b'; rw [hlamdef, hlamdef, hlamdef, ← Real.rpow_add hNpos]; congr 1; push_cast; ring
  have hlammono : ∀ a' b' : ℕ, a' ≤ b' → lamPow p a' ≤ lamPow p b' := by
    intro a' b' h
    rw [hlamdef, hlamdef]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have : (a' : ℝ) ≤ b' := by exact_mod_cast h
    have := p.β_pos
    nlinarith
  set ℓ' := p.gammaStar * p.ell with hℓ'
  have hγ1 : 1 ≤ p.gammaStar := by
    unfold LayerParams.gammaStar
    have h1 := hG.psi0_pos; have h2 := hG.psi0_le
    rw [le_div_iff₀ h1]; linarith
  have hγpos : 0 < p.gammaStar := by linarith
  have hℓpos : 0 < p.ell := p.ell_pos
  have hℓ'pos : 0 < ℓ' := by positivity
  have hℓ'1 : ℓ' ≤ 1 := by
    rw [hℓ']
    have hγg : p.gammaStar ≤ Lg ^ Cg := hG.gammaStar
    have h2 := hN₂ p.N hN2'
    rw [← hLgdef] at h2
    unfold LayerParams.ell
    rw [hβ]
    calc p.gammaStar * p.N ^ (-(2 * β)) ≤ Lg ^ Cg * p.N ^ (-(2 * β)) :=
          mul_le_mul_of_nonneg_right hγg (Real.rpow_nonneg hNpos.le _)
      _ ≤ p.N ^ (2 * β) * p.N ^ (-(2 * β)) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hNpos.le _)
      _ = 1 := by rw [← Real.rpow_add hNpos]; simp
  obtain ⟨gFam, hgFdef⟩ : ∃ gFam : ℝ → R2 → ℝ, gFam = (piece Pr p R Nprev i).th.g l s := ⟨_, rfl⟩
  obtain ⟨aFam, haFdef⟩ : ∃ aFam : Fin 2 → ℝ → R2 → ℝ, aFam = fun c s' x ↦
      Analysis.taylorTrunc p.M (fun y ↦ B.U s' y c) x -
        Analysis.taylorTrunc 1 (fun y ↦ B.U s' y c) x :=
        ⟨_, rfl⟩
  have hTay := fun c : Fin 2 ↦ timeRows_rowTh_transport_aux_taylorU p hwf hbg hM1 c ℓ' hℓ'pos hℓ'1
  have hgFs : EnvSmooth (Icc B.tIn B.τ) gFam := by
    rw [hgFdef]; exact (hN₁ p hβ hN1' R K Nprev hG hS i hi l s).1
  have haFs : ∀ c : Fin 2, EnvSmooth (Icc B.tIn B.τ) (aFam c) := fun c ↦ by
    rw [haFdef]; exact (hTay c).1
  have hGFs : ∀ c : Fin 2, EnvSmooth (Icc B.tIn B.τ) (fun s' x ↦
      iteratedPartialDeriv [c] (gFam s') x) :=
    fun c ↦ timeRows_parA_aux_pdw gFam hgFs [c]
  have hPFs : ∀ c : Fin 2, EnvSmooth (Icc B.tIn B.τ) (fun s' x ↦
      iteratedPartialDeriv [c] (gFam s') x * aFam c s' x) :=
    fun c ↦ (hGFs c).mul (haFs c)
  have hPMU : ∀ (kk : ℕ) (t : ℝ) (c : Fin 2) (x : R2), B.PMU kk t x c =
      Analysis.taylorTrunc kk (fun y ↦ B.U t y c) x := by
    intro kk t c x; fin_cases c <;> simp [Background.PMU, Analysis.taylorTruncVec]
  have hrhs0 : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ n *
      envScale p R i t *
      lamPow p (k + n) * p.N ^ (-(4 * p.β)) := by
    intro t ht
    have hth : 0 < p.thetaSeed := by
      unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos hNpos _
    have henv : 0 ≤ envScale p R i t := by
      unfold envScale
      exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
    have := hlam (k + n); have : 0 < Real.log p.N ^ C := Real.rpow_pos_of_pos hLgpos _
    have : 0 < p.N ^ (-(4 * p.β)) := Real.rpow_pos_of_pos hNpos _
    positivity
  by_cases hl : l ≤ (piece Pr p R Nprev i).th.L
  swap
  · have hz : ∀ (s' : ℝ) (x : R2), (Def46.FtTh_transport R p.N (pieceFam Pr p R Nprev i) i).g l
        s s' x = 0 := by
      intro s' x
      simp [Def46.FtTh_transport, Analysis.Pres.add, Analysis.Pres.coef, Analysis.Pres.smulFun,
          presGradCoeff, hZ, hl]
    refine ⟨?_, fun t ht ↦ ?_⟩
    · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          (Def46.FtTh_transport R p.N (pieceFam Pr p R Nprev i) i).g l s z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ)
      have :
          (fun z : ℝ × R2 ↦
            (Def46.FtTh_transport R p.N (pieceFam Pr p R Nprev i) i).g l s z.1 z.2) =
          fun _ ↦ (0 : ℝ) := funext fun z ↦ hz z.1 z.2
      rw [this]; exact contDiffOn_const
    · have hfun : (fun x ↦ iteratedDerivWithin n
          (fun s' ↦ (Def46.FtTh_transport R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
            (Icc B.tIn B.τ) t) =
          fun _ ↦ (0 : ℝ) := by cas
      rw [hfun]
      exact Analysis.cnorm_zero_le k _ (hrhs0 t ht)
  have hcoef : ∀ (s' : ℝ) (x : R2),
      (Def46.FtTh_transport R p.N (pieceFam Pr p R Nprev i) i).g l s s' x =
      iteratedPartialDeriv [0] (gFam s') x * aFam 0 s' x + iteratedPartialDeriv [1] (gFam s') x *
        aFam 1 s' x := by
    intro s' x
    simp only [Def46.FtTh_transport, Analysis.Pres.add, Analysis.Pres.coef, Analysis.Pres.smulFun,
        presGradCoeff, hZ, hPMU]
    rw [ite_eq_left (show l ≤ ((piece Pr p R Nprev i).th).L from hl),
      ite_eq_left (show l ≤ ((piece Pr p R Nprev i).th).L from hl), haFdef, hgFdef]
    simp only [iteratedPartialDeriv_word, pd, PDE.partialDeriv, e]
    ring
  refine ⟨?_, fun t ht ↦ ?_⟩
  · change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        (Def46.FtTh_transport R p.N (pieceFam Pr p R Nprev i) i).g l s z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ)
    have :
        (fun z : ℝ × R2 ↦ (Def46.FtTh_transport R p.N (pieceFam Pr p R Nprev i) i).g l s z.1 z.2) =
        fun z ↦ iteratedPartialDeriv [0] (gFam z.1) z.2 * aFam 0 z.1 z.2 +
          iteratedPartialDeriv [1] (gFam z.1) z.2 * aFam 1 z.1 z.2 :=
      funext fun z ↦ hcoef z.1 z.2
    rw [this]; exact (hPFs 0).add (hPFs 1)
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : 0 ≤ envScale p R i t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hfun : (fun x ↦ iteratedDerivWithin n
      (fun s' ↦ (Def46.FtTh_transport R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
        (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin n (fun s' ↦ iteratedPartialDeriv [0] (gFam s') x * aFam 0 s' x)
        (Icc B.tIn B.τ) t +
        iteratedDerivWithin n (fun s' ↦ iteratedPartialDeriv [1] (gFam s') x * aFam 1 s' x)
          (Icc B.tIn B.τ) t := by
    funext x
    have h0 : ContDiffWithinAt ℝ (n : ℕ) (fun s' ↦
        iteratedPartialDeriv [0] (gFam s') x * aFam 0 s' x) (Icc B.tIn B.τ) t :=
      ((timeRows_mul_fun_aux_tslice hab _ (hPFs 0) x) t ht).of_le (by exact_mod_cast le_top)
    have h1 : ContDiffWithinAt ℝ (n : ℕ) (fun s' ↦
        iteratedPartialDeriv [1] (gFam s') x * aFam 1 s' x) (Icc B.tIn B.τ) t :=
      ((timeRows_mul_fun_aux_tslice hab _ (hPFs 1) x) t ht).of_le (by exact_mod_cast le_top)
    rw [show (fun s' ↦ (Def46.FtTh_transport R p.N (pieceFam Pr p R Nprev i) i).g l s s' x) =
        fun s' ↦ iteratedPartialDeriv [0] (gFam s') x * aFam 0 s' x +
          iteratedPartialDeriv [1] (gFam s') x * aFam 1 s' x
      from funext fun s' ↦ hcoef s' x]
    exact iteratedDerivWithin_fun_add ht hUq h0 h1
  rw [hfun]
  set A0 : ℝ := |C₀| * Lg ^ C₀ * envScale p R i t with hA0
  set KM' : ℝ := KM * K.P ^ (M₀ + 1) with hKM'
  have hKM'0 : 0 ≤ KM' := by positivity
  set Mb : ℝ := A0 * KM' * (p.gammaStar ^ 3 * ((L + bbar * B.sigma κ) ^ n *
      (lamPow p n * (lamPow p k * p.N ^ (-(4 * p.β)))))) with hMb
  have hMb0 : 0 ≤ Mb := by
    have := hlam n; have := hlam k; have : 0 < p.N ^ (-(4 * p.β)) := Real.rpow_pos_of_pos hNpos _
    positivity
  have hAg : ∀ (c : Fin 2), ∀ n' ≤ n, ∀ (u' : List (Fin 2)), u'.length ≤ k → ∀ y : R2,
      |iteratedPartialDeriv u' (fun x ↦
          iteratedDerivWithin n' (fun s' ↦
            iteratedPartialDeriv [c] (gFam s') x) (Icc B.tIn B.τ) t) y| ≤
        A0 * (L + bbar * B.sigma κ) ^ n' * lamPow p n' * lamPow p (u'.length + 1) := by
    intro c n' hn' u' hu' y
    rw [timeRows_parA_aux_commw hab n' t ht [c] gFam hgFs, ← Analysis.iterPartial_append]
    have h1 := (hE i hi le_rfl n' hn' (u'.length + 1) (by omega) t ht l s).1
    rw [← hgFdef] at h1
    have h2 : Analysis.cnorm (u'.length + 1) (fun x ↦
        iteratedDerivWithin n' (fun s' ↦ gFam s' x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (A0 * (L + bbar * B.sigma κ) ^ n' * lamPow p n' *
          lamPow p (u'.length + 1)) := by
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hrw : lamPow p (u'.length + 1 + n') = lamPow p n' * lamPow p (u'.length + 1) := by grind
      change C₀ * Real.log p.N ^ C₀ * (L + bbar * B.sigma κ) ^ n' * envScale p R i t *
          lamPow p (u'.length + 1 + n') ≤ _
      rw [hrw, hA0]
      have h0 : 0 ≤ Lg ^ C₀ * (L + bbar * B.sigma κ) ^ n' * envScale p R i t *
          (lamPow p n' * lamPow p (u'.length + 1)) := by
        have : 0 < Lg ^ C₀ := Real.rpow_pos_of_pos hLgpos _
        have := hlam n'; have := hlam (u'.length + 1); positivity
      calc C₀ * Real.log p.N ^ C₀ * (L + bbar * B.sigma κ) ^ n' * envScale p R i t * (lamPow p n' *
          lamPow p (u'.length + 1))
          = C₀ * (Lg ^ C₀ * (L + bbar * B.sigma κ) ^ n' * envScale p R i t *
            (lamPow p n' * lamPow p (u'.length + 1))) := by
            linarith
        _ ≤ |C₀| * (Lg ^ C₀ * (L + bbar * B.sigma κ) ^ n' * envScale p R i t *
            (lamPow p n' * lamPow p (u'.length + 1))) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ = _ := by ring
    exact Analysis.abs_iterPartial_le_of_cnorm_le
      (by have := hlam n'; have := hlam (u'.length + 1); positivity) h2 (u' ++ [c]) (by simp) y
  have hBh : ∀ (c : Fin 2), ∀ n' ≤ n, ∀ (v' : List (Fin 2)), ∀ y : R2, ‖y‖ ≤ 2 * ℓ' →
      |iteratedPartialDeriv v' (fun x ↦
          iteratedDerivWithin n' (fun s' ↦ aFam c s' x) (Icc B.tIn B.τ) t) y| ≤
        KM' * (L + bbar * B.sigma κ) ^ n' * ℓ' ^ (max (3 - v'.length) 0) := by
    intro c n' hn' v' y hy
    have h := (hTay c).2 n' (by omega) t ht v' y hy
    rw [hMeq] at h
    have haF : (fun x ↦ iteratedDerivWithin n' (fun s' ↦ aFam c s' x) (Icc B.tIn B.τ) t) =
        fun x ↦ iteratedDerivWithin n' (fun s' ↦
          Analysis.taylorTrunc M₀ (fun y ↦ B.U s' y c) x -
            Analysis.taylorTrunc 1 (fun y ↦ B.U s' y c) x)
            (Icc B.tIn B.τ) t := by
      cas
    rw [haF]
    refine h.trans ?_
    have hLn : L ^ n' ≤ (L + bbar * B.sigma κ) ^ n' := pow_le_pow_left₀ (by linarith) hLL' n'
    have hℓk : 0 ≤ ℓ' ^ (max (3 - v'.length) 0) := by positivity
    calc ((M₀ : ℝ) + 1) ^ 2 *
          (K.P ^ (M₀ + 1) * ((M₀ : ℝ) + 1) ^ (M₀ + 2) * ((M₀ : ℝ) + 1) ^ (M₀ + 2) * 2 ^ M₀) *
          L ^ n' * ℓ' ^ (max (3 - v'.length) 0)
        = KM' * L ^ n' * ℓ' ^ (max (3 - v'.length) 0) := by rw [hKM', hKM]; ring
      _ ≤ KM' * (L + bbar * B.sigma κ) ^ n' * ℓ' ^ (max (3 - v'.length) 0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLn hKM'0) hℓk
  have hM : ∀ n' ≤ n, ∀ a' b' : ℕ, a' + b' ≤ k →
      (A0 * (L + bbar * B.sigma κ) ^ n' * lamPow p n' * lamPow p (a' + 1)) *
        (KM' * (L + bbar * B.sigma κ) ^ (n - n') * ℓ' ^ (max (3 - b') 0)) ≤ Mb := by
    intro n' hn' a' b' hab'
    have hsc := transport_row_scale_le p.N p.β p.gammaStar hN1 p.β_pos hγ1 k a' b' hab'
    have hLsplit : (L + bbar * B.sigma κ) ^ n' * (L + bbar * B.sigma κ) ^ (n - n') =
        (L + bbar * B.sigma κ) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hn']
    have hln : lamPow p n' ≤ lamPow p n := hlammono n' n hn'
    have hprodsc : lamPow p (a' + 1) * ℓ' ^ (max (3 - b') 0) ≤
        p.gammaStar ^ 3 * (lamPow p k * p.N ^ (-(4 * p.β))) := by
      rw [hlamdef, hlamdef, hℓ']; unfold LayerParams.ell; exact hsc
    have h0a : 0 ≤ lamPow p (a' + 1) * ℓ' ^ (max (3 - b') 0) := by have := hlam (a' + 1); positivity
    calc (A0 * (L + bbar * B.sigma κ) ^ n' * lamPow p n' * lamPow p (a' + 1)) *
          (KM' * (L + bbar * B.sigma κ) ^ (n - n') * ℓ' ^ (max (3 - b') 0))
        = A0 * KM' * ((L + bbar * B.sigma κ) ^ n' * (L + bbar * B.sigma κ) ^ (n - n')) *
            (lamPow p n' * (lamPow p (a' + 1) * ℓ' ^ (max (3 - b') 0))) := by ring
      _ ≤ A0 * KM' * (L + bbar * B.sigma κ) ^ n *
            (lamPow p n * (p.gammaStar ^ 3 * (lamPow p k * p.N ^ (-(4 * p.β))))) := by
          rw [hLsplit]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hln hprodsc h0a (hlam n).le) (by positivity)
      _ = Mb := by rw [hMb]; ring
  have hgsupp : ∀ s' ∈ Icc B.tIn B.τ, tsupport (gFam s') ⊆ Metric.ball (0 : R2) ℓ' := by
    intro s' hs'
    obtain ⟨hsupp1, hsupp2⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS s' hs'
    rw [hgFdef]; exact (hsupp1 i hi l s).1.trans hsupp2
  have hPz : ∀ (c : Fin 2), ∀ s' ∈ Icc B.tIn B.τ, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' →
      iteratedPartialDeriv [c] (gFam s') x * aFam c s' x = 0 := by
    intro c s' hs' x hx
    rw [image_eq_zero_of_notMem_tsupport (f := iteratedPartialDeriv [c] (gFam s'))
        (fun h ↦ hx (hgsupp s' hs' ((tsupport_iteratedPartialDeriv_subset [c] _) h))),
      zero_mul]
  have hprod : ∀ c : Fin 2, Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
      (fun s' ↦ iteratedPartialDeriv [c] (gFam s') x * aFam c s' x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (2 ^ k * 2 ^ n * Mb) := by
    intro c
    refine Analysis.cnorm_le_of_forall_le fun w hw y ↦ ?_
    by_cases hy : ‖y‖ ≤ 2 * ℓ'
    · refine (timeRows_rowTh_transport_aux_leib3 hab _ _ (hGFs c) (haFs c) n t ht y
        (fun n' a' ↦ A0 * (L + bbar * B.sigma κ) ^ n' * lamPow p n' * lamPow p (a' + 1))
        (fun n' b' ↦ KM' * (L + bbar * B.sigma κ) ^ n' * ℓ' ^ (max (3 - b') 0)) Mb w
        (fun n' hn' u' hu' ↦ hAg c n' hn' u' (hu'.trans hw) y)
        (fun n' hn' v' _ ↦ hBh c n' hn' v' y hy)
        (fun n' hn' a' b' hab' ↦ hM n' hn' a' b' (hab'.trans hw))).trans ?_
      exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hw) (by positivity)) hMb0
    · have hy' : y ∉ Metric.ball (0 : R2) (3 / 2 * ℓ') := by
        rw [Metric.mem_ball, dist_zero_right, not_lt]; push Not at hy; linarith
      rw [timeRows_parA_aux_offV _ ℓ' hℓ'pos (hPz c) n t ht w y hy', abs_zero]
      positivity
  have hsm : ∀ c : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ iteratedDerivWithin n
      (fun s' ↦ iteratedPartialDeriv [c] (gFam s') x * aFam c s' x) (Icc B.tIn B.τ) t) :=
    fun c ↦ timeRows_mul_fun_aux_xsmooth hab _ (hPFs c) n t ht
  have h2M0 : 0 ≤ 2 ^ k * 2 ^ n * Mb := by positivity
  refine (Analysis.cnorm_add_le_ofReal (hsm 0) (hsm 1) h2M0 h2M0 (hprod 0) (hprod 1)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hgauge : p.gauge Cg = Lg ^ Cg := rfl
  have hPg : K.P ≤ Lg ^ Cg := hgauge ▸ hG.P
  have hγg : p.gammaStar ≤ Lg ^ Cg := hgauge ▸ hG.gammaStar
  have hkey := transport_row_gauge_le Lg C₀ Cg KM K.P p.gammaStar C (k + n) M₀ hlog
      hKM0 K.P_one hPg
    hγpos.le hγg hC1 hC2
  have hlkn : lamPow p n * lamPow p k = lamPow p (k + n) := by rw [hlamadd]; ring
  have hrest : 0 ≤ (L + bbar * B.sigma κ) ^ n * envScale p R i t *
      (lamPow p (k + n) * p.N ^ (-(4 * p.β))) := by
    have := hlam (k + n); have : 0 < p.N ^ (-(4 * p.β)) := Real.rpow_pos_of_pos hNpos _; positivity
  calc 2 ^ k * 2 ^ n * Mb + 2 ^ k * 2 ^ n * Mb
      = (2 ^ (k + n + 1) * (|C₀| * Lg ^ C₀) * (KM * K.P ^ (M₀ + 1)) * p.gammaStar ^ 3) *
          ((L + bbar * B.sigma κ) ^ n * envScale p R i t *
            ((lamPow p n * lamPow p k) * p.N ^ (-(4 * p.β)))) := by
        ring
    _ ≤ (C * Lg ^ C) * ((L + bbar * B.sigma κ) ^ n * envScale p R i t *
        (lamPow p (k + n) * p.N ^ (-(4 * p.β)))) := by
        rw [hlkn]; exact mul_le_mul_of_nonneg_right hkey hrest
    _ = C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ n * envScale p R i t * lamPow p (k + n) *
        p.N ^ (-(4 * p.β)) := by
        linarith

end Layer
end BoussinesqBlowup
