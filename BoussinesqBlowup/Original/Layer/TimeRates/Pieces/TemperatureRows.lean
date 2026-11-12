/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.Original.Layer.TimeRates.Pieces.TemperatureRows.TaylorTransport

/-!
# Time rows of the transport row of the vorticity error

Bounds the time derivatives of the transport row of the vorticity error
(`timeRows_rowOm_transport`), the time version of `exists_cnorm_ftOm_transport_le`. Time derivatives
of odd families are odd (`timeRows_rowOm_transport_aux_oddT`), a Leibniz rule in time handles the
dot product `F₀ G₀ + F₁ G₁`, and `timeRows_rowOm_transport_aux_book` collects the binomial sum of
the slot bounds. The envelope time bound `EnvTimeBoundAt` and the quadratic temperature row are in
`BoussinesqBlowup.Layer.TimeRates.Pieces.TemperatureRows.Quadratic`, and the Taylor and transport
temperature rows in `BoussinesqBlowup.Layer.TimeRates.Pieces.TemperatureRows.TaylorTransport`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- Time derivatives of a family of odd functions are odd. -/
private theorem timeRows_rowOm_transport_aux_oddT {J : Set ℝ} (h : ℝ → R2 → ℝ)
    (hodd : ∀ s ∈ J, Analysis.IsOdd (h s)) (n : ℕ)
    {t : ℝ} (ht : t ∈ J) :
    Analysis.IsOdd (fun y ↦ iteratedDerivWithin n (fun s ↦ h s y) J t) := by
  intro y
  change iteratedDerivWithin n (fun s ↦ h s (-y)) J t = -iteratedDerivWithin n (fun s ↦ h s y) J t
  have : Set.EqOn (fun s ↦ h s (-y)) (fun s ↦ -h s y) J := fun s hs ↦ hodd s hs y
  rw [iteratedDerivWithin_congr this ht, iteratedDerivWithin_fun_neg]

/-- Leibniz rule in time for a dot product `F₀ G₀ + F₁ G₁`: if each product of an `n1`-th time
derivative of `F_d` with the `(n - n1)`-th time derivative of `G_d` has `C^k` norm at most `bd n1`,
the `n`-th time derivative of the dot product has `C^k` norm at most `∑_(n1) C(n, n1) 2 bd n1`. -/
theorem timeRows_rowOm_transport_aux_leib {a b : ℝ} (hab : a < b) (F G : Fin 2 → ℝ → R2 → ℝ)
    (hF : ∀ d, EnvSmooth (Icc a b) (F d)) (hG : ∀ d, EnvSmooth (Icc a b) (G d)) (n k : ℕ) {t : ℝ}
    (ht : t ∈ Icc a b) (bd : ℕ → ℝ) (hbd : ∀ n1, 0 ≤ bd n1)
    (hprod : ∀ (d : Fin 2), ∀ n1 ≤ n,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n1 (fun s ↦ F d s x) (Icc a b) t *
        iteratedDerivWithin (n - n1) (fun s ↦ G d s x) (Icc a b) t) ≤ ENNReal.ofReal (bd n1)) :
    Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦
      F 0 s x * G 0 s x + F 1 s x * G 1 s x) (Icc a b) t) ≤
      ENNReal.ofReal (∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ) * (2 * bd n1)) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hFs : ∀ (d : Fin 2) (x : R2), ContDiffWithinAt ℝ n (fun s ↦ F d s x) (Icc a b) t := fun d x ↦
    ((timeRows_mul_fun_aux_tslice hab (F d) (hF d) x) t ht).of_le (by exact_mod_cast le_top)
  have hGs : ∀ (d : Fin 2) (x : R2), ContDiffWithinAt ℝ n (fun s ↦ G d s x) (Icc a b) t := fun d x ↦
    ((timeRows_mul_fun_aux_tslice hab (G d) (hG d) x) t ht).of_le (by exact_mod_cast le_top)
  set Pr : Fin 2 → ℕ → R2 → ℝ := fun d n1 x ↦
    iteratedDerivWithin n1 (fun s ↦ F d s x) (Icc a b) t * iteratedDerivWithin (n - n1)
      (fun s ↦ G d s x) (Icc a b) t
    with hPr
  have hPs : ∀ d n1, ContDiff ℝ ∞ (Pr d n1) := fun d n1 ↦
    (timeRows_mul_fun_aux_xsmooth hab (F d) (hF d) n1 t ht).mul
      (timeRows_mul_fun_aux_xsmooth hab (G d) (hG d) (n - n1) t ht)
  have hpt :
      (fun x ↦ iteratedDerivWithin n (fun s ↦ F 0 s x * G 0 s x + F 1 s x * G 1 s x) (Icc a b) t) =
      fun x ↦ (∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ) * Pr 0 n1 x) +
        ∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ) * Pr 1 n1 x := by
    funext x
    have h0 := iteratedDerivWithin_mul ht hU (hFs 0 x) (hGs 0 x)
    have h1 := iteratedDerivWithin_mul ht hU (hFs 1 x) (hGs 1 x)
    have hm0 : ContDiffWithinAt ℝ n ((fun s ↦ F 0 s x) * fun s ↦ G 0 s x) (Icc a b) t :=
      (hFs 0 x).mul (hGs 0 x)
    have hm1 : ContDiffWithinAt ℝ n ((fun s ↦ F 1 s x) * fun s ↦ G 1 s x) (Icc a b) t :=
      (hFs 1 x).mul (hGs 1 x)
    have hfun : (fun s ↦ F 0 s x * G 0 s x + F 1 s x * G 1 s x) =
        ((fun s ↦ F 0 s x) * (fun s ↦ G 0 s x)) + ((fun s ↦ F 1 s x) * (fun s ↦ G 1 s x)) := rfl
    rw [hfun, iteratedDerivWithin_add ht hU hm0 hm1, h0, h1]
    simp only [hPr, mul_assoc]
  rw [hpt]
  have hS : ∀ d : Fin 2, ContDiff ℝ ∞ (fun x ↦ ∑ n1 ∈ Finset.range (n + 1),
      (n.choose n1 : ℝ) * Pr d n1 x) :=
    fun d ↦ ContDiff.sum fun n1 _ ↦ contDiff_const.mul (hPs d n1)
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  rw [Analysis.iterPartial_add ((hS 0).of_le (by exact_mod_cast le_top))
      ((hS 1).of_le (by exact_mod_cast le_top)) w hw]
  dsimp only
  rw [timeRows_recip_aux_sum _ _ _ (fun n1 _ ↦ hPs 0 n1),
      timeRows_recip_aux_sum _ _ _ (fun n1 _ ↦ hPs 1 n1)]
  have hterm : ∀ (d : Fin 2), ∀ n1 ∈ Finset.range (n + 1),
      |(n.choose n1 : ℝ) * iteratedPartialDeriv w (Pr d n1) x| ≤ (n.choose n1 : ℝ) * bd n1 := by
    intro d n1 hn1
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left
      (Analysis.abs_iterPartial_le_of_cnorm_le (hbd n1)
        (hprod d n1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1))) w hw x)
      (Nat.cast_nonneg _)
  calc |(∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ) * iteratedPartialDeriv w (Pr 0 n1) x) +
        ∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ) * iteratedPartialDeriv w (Pr 1 n1) x|
      ≤ ∑ n1 ∈ Finset.range (n + 1), |(n.choose n1 : ℝ) * iteratedPartialDeriv w (Pr 0 n1) x| +
        ∑ n1 ∈ Finset.range (n + 1), |(n.choose n1 : ℝ) * iteratedPartialDeriv w (Pr 1 n1) x| :=
        (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
          (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ) * bd n1 + ∑ n1 ∈ Finset.range (n + 1),
        (n.choose n1 : ℝ) * bd n1 :=
        add_le_add (Finset.sum_le_sum (hterm 0)) (Finset.sum_le_sum (hterm 1))
    _ = ∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ) * (2 * bd n1) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun n1 _ ↦ by ring

/-- The Leibniz book-keeping of the transported vorticity row: the binomial sum of the slot bounds
is at most `ν l C Lg^C L'^n env lam (k + n) Nq`, given the gauge bound `hkey` on the constant with
the factor `Γ`. -/
theorem timeRows_rowOm_transport_aux_book (n k M₀ : ℕ)
    (ν l env KM Pb Γ L L' Lg C₀ C Nq : ℝ) (lam : ℕ → ℝ)
    (hν : 0 ≤ ν) (hl : 0 ≤ l) (henv : 0 ≤ env) (hKM : 0 ≤ KM) (hPb : 1 ≤ Pb)
    (hΓ : 0 ≤ Γ) (hLg : 1 ≤ Lg)
    (hkey : 2 ^ (n + k + 1) * (|C₀| * Lg ^ C₀) * (KM * Pb ^ (M₀ + 1)) * Γ ≤ C * Lg ^ C)
    (hL : 1 ≤ L) (hLL' : L ≤ L') (hlam0 : ∀ a, 0 ≤ lam a) (hlam : ∀ a b, a ≤ b → lam a ≤ lam b)
    (hNq : 0 ≤ Nq) :
    ∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ) * (2 * (2 ^ k *
      (ν * l * (|C₀| * Lg ^ C₀ * env) * L' ^ n1 * (KM * Pb ^ (M₀ + 1) * L ^ (n - n1)) *
        (Γ * (lam (k + n1) * Nq))))) ≤
      ν * l * (C * Lg ^ C * L' ^ n * env * lam (k + n) * Nq) := by
  have hLgpos : 0 < Lg := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hL'0 : 0 ≤ L' := by linarith
  have hA0 : 0 ≤ |C₀| * Lg ^ C₀ * env :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hLgpos.le _)) henv
  have hKM' : 0 ≤ KM * Pb ^ (M₀ + 1) := mul_nonneg hKM (pow_nonneg (by linarith) _)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ν * l * (|C₀| * Lg ^ C₀ * env) * (KM * Pb ^ (M₀ + 1)) * Γ *
      (L' ^ n * (lam (k + n) * Nq)) := ⟨_, rfl⟩
  have hMb_le : ∀ n1 ∈ Finset.range (n + 1),
      ν * l * (|C₀| * Lg ^ C₀ * env) * L' ^ n1 * (KM * Pb ^ (M₀ + 1) * L ^ (n - n1)) *
        (Γ * (lam (k + n1) * Nq)) ≤ X := by
    intro n1 hn1
    have hn1' : n1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1)
    have h1 : L' ^ n1 * L ^ (n - n1) ≤ L' ^ n := by
      calc L' ^ n1 * L ^ (n - n1) ≤ L' ^ n1 * L' ^ (n - n1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hLL' _) (pow_nonneg hL'0 _)
        _ = L' ^ n := by rw [← pow_add]; congr 1; omega
    have h2 : lam (k + n1) * Nq ≤ lam (k + n) * Nq :=
      mul_le_mul_of_nonneg_right (hlam _ _ (by omega)) hNq
    calc ν * l * (|C₀| * Lg ^ C₀ * env) * L' ^ n1 * (KM * Pb ^ (M₀ + 1) * L ^ (n - n1)) *
          (Γ * (lam (k + n1) * Nq))
        = (ν * l * (|C₀| * Lg ^ C₀ * env) * (KM * Pb ^ (M₀ + 1)) * Γ) *
            ((L' ^ n1 * L ^ (n - n1)) * (lam (k + n1) * Nq)) := by ring
      _ ≤ (ν * l * (|C₀| * Lg ^ C₀ * env) * (KM * Pb ^ (M₀ + 1)) * Γ) *
          (L' ^ n * (lam (k + n) * Nq)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (mul_nonneg (hlam0 _) hNq) (pow_nonneg hL'0 n))
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hν hl) hA0) hKM') hΓ)
      _ = X := by rw [hX]
  have hsum : ∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ) * (2 * (2 ^ k *
      (ν * l * (|C₀| * Lg ^ C₀ * env) * L' ^ n1 * (KM * Pb ^ (M₀ + 1) * L ^ (n - n1)) *
        (Γ * (lam (k + n1) * Nq))))) ≤
      2 ^ (n + k + 1) * X := by
    calc ∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ) * (2 * (2 ^ k *
          (ν * l * (|C₀| * Lg ^ C₀ * env) * L' ^ n1 * (KM * Pb ^ (M₀ + 1) * L ^ (n - n1)) *
            (Γ * (lam (k + n1) * Nq)))))
        ≤ ∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ) * (2 * (2 ^ k * X)) :=
          Finset.sum_le_sum fun n1 hn1 ↦
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hMb_le n1 hn1) (pow_nonneg zero_le_two k)) zero_le_two)
                (Nat.cast_nonneg _)
      _ = (∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ)) * (2 * (2 ^ k * X)) := by
        rw [Finset.sum_mul]
      _ = 2 ^ (n + k + 1) * X := by
          have : (∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ)) = 2 ^ n := by
            have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose n); push_cast at h; exact h
          rw [this]; ring
  refine hsum.trans ?_
  have hrest : 0 ≤ ν * l * (env * (L' ^ n * (lam (k + n) * Nq))) :=
    mul_nonneg (mul_nonneg hν hl)
      (mul_nonneg henv (mul_nonneg (pow_nonneg hL'0 n) (mul_nonneg (hlam0 _) hNq)))
  calc 2 ^ (n + k + 1) * X
      = (2 ^ (n + k + 1) * (|C₀| * Lg ^ C₀) * (KM * Pb ^ (M₀ + 1)) * Γ) *
        (ν * l * (env * (L' ^ n * (lam (k + n) * Nq)))) := by
        grind
    _ ≤ (C * Lg ^ C) * (ν * l * (env * (L' ^ n * (lam (k + n) * Nq)))) :=
      mul_le_mul_of_nonneg_right hkey hrest
    _ = ν * l * (C * Lg ^ C * L' ^ n * env * lam (k + n) * Nq) := by ring

/-- Time rows of the transport row of the vorticity error, the time version of
`exists_cnorm_ftOm_transport_le`. Under the time envelope bounds of pieces `1` to `i` with rate
`L + bbar σ`, every coefficient of `FtOm_transport` of piece `i` on harmonic `l` is jointly smooth,
and its `n`-th time derivative is at most
`ν l C (log N)^C (L + bbar σ)^n envScale_i(t) N^(2β(k + n)) N^(-4β)` in `C^k`. -/
theorem timeRows_rowOm_transport (Pr : Profiles) (β Cg : ℝ) :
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
        EnvSmooth (Icc B.tIn B.τ) ((Def46.FtOm_transport R p.N (pieceFam Pr p R Nprev i) i).g l s) ∧
        ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
              (fun s' ↦ (Def46.FtOm_transport R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
                (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (B.nu κ p.N * l *
              (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
              lamPow p (k + n) * p.N ^ (-(4 * p.β)))) := by
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨0, fun i n k hi C₀ ↦ ⟨0, fun p hβ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦
      absurd (hβ ▸ p.β_pos) hβ0⟩⟩
  obtain ⟨N₁, hN₁⟩ := piece_jointSmooth Pr β Cg
  obtain ⟨N₂, hN₂⟩ := exists_log_rpow_le_rpow Cg (by positivity : 0 < 2 * β)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨KM, hKM⟩ : ∃ KM : ℝ, KM = ((M₀ : ℝ) + 1) ^ 2 *
      (((M₀ : ℝ) + 1) ^ (M₀ + 2) * ((M₀ : ℝ) + 1) ^ (M₀ + 2) * 2 ^ M₀) := ⟨_, rfl⟩
  have hKM0 : 0 ≤ KM := by rw [hKM]; positivity
  refine ⟨max N₁ N₂, fun i n k hi C₀ ↦
    ⟨2 ^ (n + k + 1) * (|C₀| + 1) * KM + |C₀| + ((M₀ : ℝ) + 4) * |Cg| + 1, ?_⟩⟩
  intro p hβ hN κ B R K Nprev hG hS hA j L hBT hNL hnj bbar hbbar hamp hiM hE l s
  have hN1' : N₁ ≤ p.N := (le_max_left _ _).trans hN
  have hN2' : N₂ ≤ p.N := (le_max_right _ _).trans hN
  obtain ⟨hNpos, hlog, hgpos, hg1⟩ := gauge_basic_bounds p hG
  set C : ℝ := 2 ^ (n + k + 1) * (|C₀| + 1) * KM + |C₀| + ((M₀ : ℝ) + 4) * |Cg| + 1 with hCdef
  have hC1 : 2 ^ (n + k + 1) * |C₀| * KM ≤ C := by
    have : 0 ≤ 2 ^ (n + k + 1) * KM := by positivity
    have := abs_nonneg C₀; have := abs_nonneg Cg
    nlinarith
  have hC2 : C₀ + Cg * ((M₀ : ℝ) + 4) ≤ C := by
    have := le_abs_self C₀; have := le_abs_self Cg
    have : Cg * ((M₀ : ℝ) + 4) ≤ ((M₀ : ℝ) + 4) * |Cg| := by nlinarith [abs_nonneg Cg]
    have : 0 ≤ 2 ^ (n + k + 1) * (|C₀| + 1) * KM := by positivity
    linarith
  have hC0 : 0 ≤ C := le_trans (by positivity) hC1
  set Lg := Real.log p.N with hLgdef
  have hLgpos : 0 < Lg := by linarith
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold LayerParams.M; rw [hβ]
  have hM1 : 1 ≤ p.M := by linarith
  have hZ : pieceFam Pr p R Nprev i i = piece Pr p R Nprev i :=
    (pieceFam_stable Pr p R Nprev i i).1 le_rfl
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i t := fun t ht ↦ by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hlam : ∀ a : ℕ, 0 < lamPow p a := fun a ↦ by
    unfold lamPow; exact Real.rpow_pos_of_pos hNpos _
  have hν0 : 0 ≤ B.nu κ p.N := by
    have hk0 := hG.kappa.1
    change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hσB0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  set L' := L + bbar * B.sigma κ with hL'def
  have hLL' : L ≤ L' := by rw [hL'def]; linarith [mul_nonneg hbbar hσB0]
  have hL'1 : 1 ≤ L' := hL1.trans hLL'
  have hL'0 : 0 < L' := by linarith
  have hL0 : 0 < L := by linarith
  have hNq0 : 0 < p.N ^ (-(4 * p.β)) := Real.rpow_pos_of_pos hNpos _
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlam_mono : ∀ a b : ℕ, a ≤ b → lamPow p a ≤ lamPow p b := fun a b hab' ↦ by
    unfold lamPow
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have : (a : ℝ) ≤ b := by exact_mod_cast hab'
    exact mul_le_mul_of_nonneg_left this (by linarith [p.β_pos])
  have hrhs0 : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ B.nu κ p.N * l *
      (C * Lg ^ C * L' ^ n * envScale p R i t * lamPow p (k + n) * p.N ^ (-(4 * p.β))) := by
    intro t ht
    have := hlam (k + n); have : 0 < Lg ^ C := Real.rpow_pos_of_pos hLgpos _
    have : 0 < p.N ^ (-(4 * p.β)) := Real.rpow_pos_of_pos hNpos _
    have := henv t ht
    positivity
  by_cases hl : l ≤ (piece Pr p R Nprev i).om.L
  swap
  · have hz : (Def46.FtOm_transport R p.N (pieceFam Pr p R Nprev i) i).g l s =
        fun _ _ ↦ (0 : ℝ) := by
      funext t x
      simp [Def46.FtOm_transport, Analysis.Pres.add, Analysis.Pres.coef,
          Analysis.Pres.smulFun, presGradCoeff,
        omToTrig, hZ, hl]
    rw [hz]
    refine ⟨contDiffOn_const, fun t ht ↦ ?_⟩
    have : (fun x : R2 ↦ iteratedDerivWithin n (fun _ : ℝ ↦ (0 : ℝ)) (Icc B.tIn B.τ) t) =
        fun _ ↦ 0 := by
      norm_num
    rw [this]
    exact Analysis.cnorm_zero_le k _ (hrhs0 t ht)
  obtain ⟨σ, s', hgt, hσ⟩ : ∃ (σ : ℝ) (s' : Fin 2),
      (∀ t, (omToTrig (piece Pr p R Nprev i).om).g l s t =
        (fun x ↦ σ * (piece Pr p R Nprev i).om.g l s' t x)) ∧
      |σ| = 1 := by
    have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    rcases hs01 with rfl | rfl
    · exact ⟨-1, 1, fun t ↦ by funext x; simp [omToTrig], by norm_num⟩
    · exact ⟨1, 0, fun t ↦ by funext x; simp [omToTrig], by norm_num⟩
  set gω : ℝ → R2 → ℝ := (piece Pr p R Nprev i).om.g l s' with hgωdef
  set gt : ℝ → R2 → ℝ := fun t x ↦ σ * gω t x with hgtdef
  set a : Fin 2 → ℝ → R2 → ℝ := fun d t x ↦
      Analysis.taylorTrunc p.M (fun y ↦ B.U t y d) x -
        Analysis.taylorTrunc 1 (fun y ↦ B.U t y d) x with hadef
  have hPMU : ∀ (k : ℕ) (t : ℝ) (d : Fin 2) (x : R2), B.PMU k t x d =
      Analysis.taylorTrunc k (fun y ↦ B.U t y d) x := by
    intro k t d x; fin_cases d <;> simp [Background.PMU, Analysis.taylorTruncVec]
  have hcoef : (Def46.FtOm_transport R p.N (pieceFam Pr p R Nprev i) i).g l s =
      fun t x ↦ iteratedPartialDeriv [0] (gt t) x * a 0 t x +
        iteratedPartialDeriv [1] (gt t) x * a 1 t x := by
    funext t x
    simp only [Def46.FtOm_transport, Analysis.Pres.add, Analysis.Pres.coef,
        Analysis.Pres.smulFun, presGradCoeff,
      hZ, hPMU]
    rw [ite_eq_left (show l ≤ (omToTrig (piece Pr p R Nprev i).om).L from hl),
      ite_eq_left (show l ≤ (omToTrig (piece Pr p R Nprev i).om).L from hl), hgt t, hadef, hgtdef]
    simp only [iteratedPartialDeriv_word, pd, PDE.partialDeriv, e]
    ring
  rw [hcoef]
  have hgω : EnvSmooth (Icc B.tIn B.τ) gω := (hN₁ p hβ hN1' R K Nprev hG hS i hi l s').2.1
  have hgts : EnvSmooth (Icc B.tIn B.τ) gt := contDiffOn_const.mul hgω
  have hGd : ∀ d : Fin 2, EnvSmooth (Icc B.tIn B.τ) (fun t x ↦
      iteratedPartialDeriv [d] (gt t) x) := fun d ↦
    (Kit.iterPartial_slice_contDiffOn gt _ _ hgts [d]).1
  have hUd : ∀ d : Fin 2, EnvSmooth (Icc B.tIn B.τ) (fun t y ↦ B.U t y d) := fun d ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) d).contDiff.comp_contDiffOn hwf.smoothU).congr fun z _ ↦ rfl
  have haM : ∀ d : Fin 2, EnvSmooth (Icc B.tIn B.τ) (fun t x ↦
      Analysis.taylorTrunc p.M (fun y ↦ B.U t y d) x) ∧
      ∀ (n' : ℕ), ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
        iteratedDerivWithin n' (fun s ↦ Analysis.taylorTrunc p.M (fun y ↦ B.U s y d) x)
          (Icc B.tIn B.τ) t =
          Analysis.taylorTrunc p.M (fun y ↦
            iteratedDerivWithin n' (fun s ↦ B.U s y d) (Icc B.tIn B.τ) t) x :=
    fun d ↦ timeRows_rowTh_taylor_aux_tayComm hab _ (hUd d) p.M
  have ha1 : ∀ d : Fin 2, EnvSmooth (Icc B.tIn B.τ) (fun t x ↦
      Analysis.taylorTrunc 1 (fun y ↦ B.U t y d) x) ∧
      ∀ (n' : ℕ), ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
        iteratedDerivWithin n' (fun s ↦ Analysis.taylorTrunc 1 (fun y ↦ B.U s y d) x)
          (Icc B.tIn B.τ) t =
          Analysis.taylorTrunc 1 (fun y ↦
            iteratedDerivWithin n' (fun s ↦ B.U s y d) (Icc B.tIn B.τ) t) x :=
    fun d ↦ timeRows_rowTh_taylor_aux_tayComm hab _ (hUd d) 1
  have has : ∀ d : Fin 2, EnvSmooth (Icc B.tIn B.τ) (a d) := fun d ↦ (haM d).1.sub (ha1 d).1
  refine ⟨((hGd 0).mul (has 0)).add ((hGd 1).mul (has 1)), fun t ht ↦ ?_⟩
  set A0 : ℝ := |C₀| * Lg ^ C₀ * envScale p R i t with hA0
  have henvt := henv t ht
  have hA00 : 0 ≤ A0 := by have : 0 < Lg ^ C₀ := Real.rpow_pos_of_pos hLgpos _; positivity
  obtain ⟨hsupp1, hsupp2⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS t ht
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
  set KM' : ℝ := KM * K.P ^ (M₀ + 1) with hKM'
  have hKM'0 : 0 ≤ KM' := by have := K.P_one; positivity
  have hGω_supp : ∀ n1 : ℕ,
      tsupport (fun y ↦ iteratedDerivWithin n1 (fun s' ↦ gt s' y) (Icc B.tIn B.τ) t) ⊆
      Metric.closedBall (0 : R2) (2 * ℓ') := by
    intro n1
    have hsub : Function.support (fun y ↦
        iteratedDerivWithin n1 (fun s' ↦ gt s' y) (Icc B.tIn B.τ) t) ⊆
        Metric.ball (0 : R2) ℓ' := by
      intro y hy
      by_contra hyb
      apply hy
      have h0 : ∀ s'' ∈ Icc B.tIn B.τ, gt s'' y = 0 := by
        intro s'' hs''
        obtain ⟨hsp1, hsp2⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS s'' hs''
        have hty : y ∉ tsupport (gω s'') := fun h ↦ hyb ((hsp1 i hi l s').2.1.trans hsp2 h)
        change σ * gω s'' y = 0
        rw [image_eq_zero_of_notMem_tsupport hty, mul_zero]
      change iteratedDerivWithin n1 (fun s' ↦ gt s' y) (Icc B.tIn B.τ) t = 0
      rw [iteratedDerivWithin_congr (f := fun s' ↦ gt s' y) (g := fun _ ↦ (0 : ℝ)) h0 ht,
          iteratedDerivWithin_const]
      split_ifs <;> rfl
    calc tsupport (fun y ↦ iteratedDerivWithin n1 (fun s' ↦ gt s' y) (Icc B.tIn B.τ) t)
        ⊆ closure (Metric.ball (0 : R2) ℓ') := closure_mono hsub
      _ ⊆ Metric.closedBall (0 : R2) ℓ' := Metric.closure_ball_subset_closedBall
      _ ⊆ Metric.closedBall (0 : R2) (2 * ℓ') := Metric.closedBall_subset_closedBall (by linarith)
  have hAg : ∀ (n1 : ℕ), n1 ≤ n → ∀ (d : Fin 2) (u : List (Fin 2)), u.length ≤ k → ∀ y,
      |iteratedPartialDeriv u (iteratedPartialDeriv [d]
        (fun y ↦ iteratedDerivWithin n1 (fun s' ↦ gt s' y) (Icc B.tIn B.τ) t)) y| ≤
        B.nu κ p.N * l * A0 * L' ^ n1 * lamPow p (u.length + 1 + n1) := by
    intro n1 hn1 d u hu y
    have hgn : (fun y ↦ iteratedDerivWithin n1 (fun s' ↦ gt s' y) (Icc B.tIn B.τ) t) =
        fun y ↦ σ * iteratedDerivWithin n1 (fun s' ↦ gω s' y) (Icc B.tIn B.τ) t := by cas
    rw [← Analysis.iterPartial_append, hgn, Analysis.iterPartial_const_mul, abs_mul, hσ, one_mul]
    have h1 := (hE i hi le_rfl n1 hn1 (u.length + 1) (by omega) t ht l s').2
    have h2 : Analysis.cnorm (u.length + 1) (fun y ↦
        iteratedDerivWithin n1 (fun s' ↦ gω s' y) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (B.nu κ p.N * l * A0 * L' ^ n1 * lamPow p (u.length + 1 + n1)) := by
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hA0]
      have h0 : 0 ≤ Lg ^ C₀ * L' ^ n1 * envScale p R i t * lamPow p (u.length + 1 + n1) := by
        have : 0 < Lg ^ C₀ := Real.rpow_pos_of_pos hLgpos _
        have := hlam (u.length + 1 + n1); positivity
      have : C₀ * Real.log p.N ^ C₀ * L' ^ n1 * envScale p R i t * lamPow p (u.length + 1 + n1) ≤
          |C₀| * Lg ^ C₀ * L' ^ n1 * envScale p R i t * lamPow p (u.length + 1 + n1) := by
        calc C₀ * Real.log p.N ^ C₀ * L' ^ n1 * envScale p R i t * lamPow p (u.length + 1 + n1)
            = C₀ * (Lg ^ C₀ * L' ^ n1 * envScale p R i t * lamPow p (u.length + 1 + n1)) := by
              rw [hLgdef]; ring
          _ ≤ |C₀| * (Lg ^ C₀ * L' ^ n1 * envScale p R i t * lamPow p (u.length + 1 + n1)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) h0
          _ = _ := by ring
      calc B.nu κ p.N * l *
            ((fun _ : ℕ ↦ C₀) (n1 + (u.length + 1)) * Real.log p.N ^
              (fun _ : ℕ ↦ C₀) (n1 + (u.length + 1)) *
              L' ^ n1 * envScale p R i t * lamPow p (u.length + 1 + n1))
          = B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * L' ^ n1 * envScale p R i t *
            lamPow p (u.length + 1 + n1)) := by
            rfl
        _ ≤ B.nu κ p.N * l * (|C₀| * Lg ^ C₀ * L' ^ n1 * envScale p R i t *
            lamPow p (u.length + 1 + n1)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    exact Analysis.abs_iterPartial_le_of_cnorm_le
        (by have := hlam (u.length + 1 + n1); positivity) h2
      (u ++ [d]) (by simp) y
  have hUs : ∀ (d : Fin 2) (n2 : ℕ), ContDiff ℝ (⊤ : ℕ∞)
      (fun y ↦ iteratedDerivWithin n2 (fun s' ↦ B.U s' y d) (Icc B.tIn B.τ) t) := fun d n2 ↦
    timeRows_mul_fun_aux_xsmooth hab _ (hUd d) n2 t ht
  have hUodd : ∀ (d : Fin 2) (n2 : ℕ), Analysis.IsOdd
      (fun y ↦ iteratedDerivWithin n2 (fun s' ↦ B.U s' y d) (Icc B.tIn B.τ) t) := by
    intro d n2
    refine timeRows_rowOm_transport_aux_oddT (fun s' y ↦ B.U s' y d) (fun s' hs' ↦ ?_) n2 ht
    intro x; change B.U s' (-x) d = -(B.U s' x d)
    rw [hwf.oddU s' hs' x, PiLp.neg_apply]
  have hUb : ∀ (d : Fin 2), ∀ n2 ≤ n, ∀ k' ≤ p.M, Analysis.cnormOn (Metric.ball (0 : R2) 2) k'
      (fun y ↦ iteratedDerivWithin n2 (fun s' ↦ B.U s' y d) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K.P ^ (k' + 1) * L ^ n2) := by
    intro d n2 hn2 k' hk'
    exact hBT.dtU' n2 (hn2.trans hnj) t ht d k' (by nlinarith [Nat.zero_le p.m0, Nat.zero_le p.M])
  have hTay : ∀ (d : Fin 2), ∀ n2 ≤ n,
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ iteratedDerivWithin n2 (fun s' ↦ a d s' x) (Icc B.tIn B.τ) t) ∧
      ∀ (w : List (Fin 2)) (x : R2), ‖x‖ ≤ 2 * ℓ' →
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n2 (fun s' ↦ a d s' x) (Icc B.tIn B.τ) t) x| ≤
          KM' * L ^ n2 * ℓ' ^ (max (3 - w.length) 0) := by
    intro d n2 hn2
    have hfun : (fun x ↦ iteratedDerivWithin n2 (fun s' ↦ a d s' x) (Icc B.tIn B.τ) t) = fun x ↦
        Analysis.taylorTrunc p.M (fun y ↦
          iteratedDerivWithin n2 (fun s' ↦ B.U s' y d) (Icc B.tIn B.τ) t) x -
          Analysis.taylorTrunc 1 (fun y ↦
            iteratedDerivWithin n2 (fun s' ↦ B.U s' y d) (Icc B.tIn B.τ) t) x := by
      funext x
      have h1 : ContDiffWithinAt ℝ n2 (fun s'' ↦ Analysis.taylorTrunc p.M (fun y ↦ B.U s'' y d) x)
          (Icc B.tIn B.τ) t :=
        ((timeRows_mul_fun_aux_tslice hab _ (haM d).1 x) t ht).of_le (by exact_mod_cast le_top)
      have h2 : ContDiffWithinAt ℝ n2 (fun s'' ↦ Analysis.taylorTrunc 1 (fun y ↦ B.U s'' y d) x)
          (Icc B.tIn B.τ) t :=
        ((timeRows_mul_fun_aux_tslice hab _ (ha1 d).1 x) t ht).of_le (by exact_mod_cast le_top)
      change iteratedDerivWithin n2 ((fun s'' ↦ Analysis.taylorTrunc p.M (fun y ↦ B.U s'' y d) x) -
          fun s'' ↦ Analysis.taylorTrunc 1 (fun y ↦ B.U s'' y d) x) (Icc B.tIn B.τ) t = _
      rw [iteratedDerivWithin_sub ht hU h1 h2, (haM d).2 n2 t ht x, (ha1 d).2 n2 t ht x]
    rw [hfun]
    have hL0 : 0 ≤ L ^ n2 := by positivity
    have := timeRows_rowOm_transport_aux_taylorE p.M hM1 _ K.P (L ^ n2) K.P_one hL0
        (hUs d n2) (hUodd d n2)
      (hUb d n2 hn2) ℓ' hℓ'pos hℓ'1
    refine ⟨this.1, fun w x hx ↦ (this.2 w x hx).trans (le_of_eq ?_)⟩
    rw [hKM', hKM, hMeq]; ring
  set Mb : ℕ → ℝ := fun n1 ↦ B.nu κ p.N * l * A0 * L' ^ n1 * (KM' * L ^ (n - n1)) *
      (p.gammaStar ^ 3 * (lamPow p (k + n1) * p.N ^ (-(4 * p.β)))) with hMb
  have hMb0 : ∀ n1, 0 ≤ Mb n1 := fun n1 ↦ by
    have := hlam (k + n1); have : 0 < p.N ^ (-(4 * p.β)) := Real.rpow_pos_of_pos hNpos _; positivity
  have hprod : ∀ (d : Fin 2), ∀ n1 ≤ n, Analysis.cnorm k (fun x ↦
      iteratedDerivWithin n1 (fun s'' ↦ iteratedPartialDeriv [d] (gt s'') x) (Icc B.tIn B.τ) t *
        iteratedDerivWithin (n - n1) (fun s'' ↦ a d s'' x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (2 ^ k * Mb n1) := by
    intro d n1 hn1
    have hcomm :
        (fun x ↦ iteratedDerivWithin n1 (fun s'' ↦
          iteratedPartialDeriv [d] (gt s'') x) (Icc B.tIn B.τ) t) =
        iteratedPartialDeriv [d] (fun y ↦
          iteratedDerivWithin n1 (fun s' ↦ gt s' y) (Icc B.tIn B.τ) t) :=
      funext fun x ↦ timeRows_Xt_aux_comm hab [d] gt hgts n1 t ht x
    have hfg : (fun x ↦ iteratedDerivWithin n1 (fun s'' ↦ iteratedPartialDeriv [d] (gt s'') x)
        (Icc B.tIn B.τ) t *
        iteratedDerivWithin (n - n1) (fun s'' ↦ a d s'' x) (Icc B.tIn B.τ) t) = fun x ↦
        iteratedPartialDeriv [d] (fun y ↦
          iteratedDerivWithin n1 (fun s' ↦ gt s' y) (Icc B.tIn B.τ) t) x *
          (fun x ↦ iteratedDerivWithin (n - n1) (fun s' ↦ a d s' x) (Icc B.tIn B.τ) t) x := by
      funext x; rw [← hcomm]
    rw [hfg]
    have hgsm : ContDiff ℝ ∞ (fun y ↦
        iteratedDerivWithin n1 (fun s' ↦ gt s' y) (Icc B.tIn B.τ) t) :=
      timeRows_mul_fun_aux_xsmooth hab _ hgts n1 t ht
    obtain ⟨hTs, hTb⟩ := hTay d (n - n1) (by omega)
    refine cnorm_mul_le_of_tsupport_subset (Metric.closedBall (0 : R2) (2 * ℓ')) k _ _
      (fun b ↦ B.nu κ p.N * l * A0 * L' ^ n1 * lamPow p (b + 1 + n1))
      (fun b ↦ KM' * L ^ (n - n1) * ℓ' ^ (max (3 - b) 0))
      ((contDiff_top_iteratedPartialDeriv hgsm [d]).of_le (by exact_mod_cast le_top))
      (hTs.of_le (by exact_mod_cast le_top))
      ((tsupport_iteratedPartialDeriv_subset [d] _).trans (hGω_supp n1))
      (hAg n1 hn1 d)
      (fun v _ y hy ↦ hTb v y (by simpa using hy))
      (fun b ↦ by have := hlam (b + 1 + n1); positivity) (Mb n1) (hMb0 n1) ?_
    intro a' b hab'
    have hsc := transport_row_scale_le p.N p.β p.gammaStar hN1 p.β_pos hγ1 (k + n1)
        (a' + n1) b (by omega)
    have hlamdef : ∀ m : ℕ, lamPow p m = p.N ^ (2 * p.β * (m : ℝ)) := fun m ↦ rfl
    rw [hlamdef]
    have hcast : ((a' + 1 + n1 : ℕ) : ℝ) = ((a' + n1 + 1 : ℕ) : ℝ) := by push_cast; ring
    calc B.nu κ p.N * l * A0 * L' ^ n1 * p.N ^ (2 * p.β * ((a' + 1 + n1 : ℕ) : ℝ)) *
          (KM' * L ^ (n - n1) * ℓ' ^ (max (3 - b) 0))
        = (B.nu κ p.N * l * A0 * L' ^ n1 * (KM' * L ^ (n - n1))) *
            (p.N ^ (2 * p.β * ((a' + n1 + 1 : ℕ) : ℝ)) *
              (p.gammaStar * p.N ^ (-(2 * p.β))) ^ (max (3 - b) 0)) := by
          cas
      _ ≤ (B.nu κ p.N * l * A0 * L' ^ n1 * (KM' * L ^ (n - n1))) *
            (p.gammaStar ^ 3 * (p.N ^ (2 * p.β * ((k + n1 : ℕ) : ℝ)) * p.N ^ (-(4 * p.β)))) :=
          mul_le_mul_of_nonneg_left hsc (by positivity)
      _ = Mb n1 := by simp only [hMb, hlamdef]
  have hleib := timeRows_rowOm_transport_aux_leib hab (fun d t x ↦
      iteratedPartialDeriv [d] (gt t) x) a hGd has n k ht
    (fun n1 ↦ 2 ^ k * Mb n1) (fun n1 ↦ mul_nonneg (pow_nonneg zero_le_two k) (hMb0 n1)) hprod
  refine hleib.trans (ENNReal.ofReal_le_ofReal ?_)
  have hbook := timeRows_rowOm_transport_aux_book n k M₀ (B.nu κ p.N) l (envScale p R i t) KM K.P
      (p.gammaStar ^ 3) L L'
    Lg C₀ C (p.N ^ (-(4 * p.β))) (lamPow p) hν0 hl0 henvt hKM0 K.P_one (pow_nonneg hγpos.le 3) hlog
    (transport_row_gauge_le Lg C₀ Cg KM K.P p.gammaStar C (n + k) M₀ hlog hKM0
      K.P_one hG.P hγpos.le
      hG.gammaStar hC1 hC2) hL1 hLL' (fun a ↦ (hlam a).le) hlam_mono hNq0.le
  simp only [hMb, hA0, hKM'] at hbook ⊢
  exact hbook

end Layer
end BoussinesqBlowup
