/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Analysis.PolyFam
import BoussinesqBlowup.Analysis.PresentationCalculus
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import EulerBlowup.Layer.Recipe.RowsG5O12.QuadraticSources

/-!
# Rows O13 and O14 of the source table

We prove the rows O13 and O14 of the table of source bounds (`row_O13`, `row_O14`): the quadratic
stretching source of a piece has `C^m` envelopes through the Taylor polynomial of `1 / r` at the
node (`row_O13_aux_core`), and row O14 follows from banded derivative bounds `A λ ^ |u|` kept by
sums, products and axial derivatives. The envelopes of the partial sums and the rows G5 and O12
are in `EulerBlowup.Layer.Recipe.RowsG5O12.QuadraticSources`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The Taylor polynomial of `1 / r` at an admissible node is smooth with derivatives up to order
`n` bounded on the ball of radius 2 uniformly over nodes. -/
private theorem row_O13_aux_PM (g : RingGeom) (M n : ℕ) :
    ∃ KR : ℝ, 0 ≤ KR ∧ ∀ (B : NodeBackground g) (s : ℝ), g.NodeOK (B.xc s) →
      ContDiff ℝ ∞ (B.PMinvR M s) ∧
      ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ Metric.ball (0 : R2) 2,
        |iteratedPartialDeriv v (B.PMinvR M s) y| ≤ KR := by
  obtain ⟨Bq, hBq, hq⟩ := row_O4_s_pot_1_aux_radInv g M
  obtain ⟨CT, hCT, hT⟩ := Evolution.cnormOn_taylorTrunc_le M n 2
  refine ⟨CT * Bq, by positivity, fun B s hok ↦ ?_⟩
  obtain ⟨-, -, hfb⟩ := hq B s hok
  have h0S : (0 : R2) ∈ Metric.ball (0 : R2) (min 1 (g.r₀ / 16)) :=
    Metric.mem_ball_self (lt_min one_pos (by linarith [g.r₀_pos]))
  have hjets : ∀ a b : ℕ, a + b ≤ M → |Analysis.mixedPartial a b (fun x ↦ (B.rad s x)⁻¹) 0| ≤ Bq :=
    fun a b hab ↦ Evolution.abs_iterPartial_le_of_cnormOn hBq hfb _ (by simp; omega) 0 h0S
  have hPM : B.PMinvR M s = Analysis.taylorTrunc M (fun x ↦ (B.rad s x)⁻¹) := rfl
  refine ⟨?_, fun v hv y hy ↦ ?_⟩
  · rw [hPM, Analysis.taylorTrunc_eq_sum_monom]
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ Analysis.const_mul_monom_contDiff _ _ _
  · rw [hPM]
    exact Evolution.abs_iterPartial_le_of_cnormOn (by positivity) (hT _ Bq hBq hjets) v hv y hy

/-- The zero envelope satisfies the envelope hypotheses with size 0. -/
private theorem row_O13_aux_Ezero {rg : RingGeom} {g : R2 → ℝ} {ℓ' G lam Nl : ℝ} {imax : ℕ}
    (h : EnvHypRing rg g ℓ' G lam Nl imax) :
      EnvHypRing rg (fun _ : R2 ↦ (0 : ℝ)) ℓ' 0 lam Nl imax := by
  refine ⟨contDiff_const, ?_, le_rfl, h.r0inv_le_lam, h.lam_le, h.lam_ell, fun i _ ↦ ?_⟩
  · intro x hx; exfalso; simp [tsupport] at hx
  · rw [Analysis.cnorm_zero]; exact zero_le

/-- Sizes add when two envelopes satisfying the envelope hypotheses are added. -/
private theorem row_O13_aux_Eadd {rg : RingGeom} {f g : R2 → ℝ} {ℓ' Gf Gg lam Nl : ℝ} {imax : ℕ}
    (hf : EnvHypRing rg f ℓ' Gf lam Nl imax) (hg : EnvHypRing rg g ℓ' Gg lam Nl imax) :
    EnvHypRing rg (fun x ↦ f x + g x) ℓ' (Gf + Gg) lam Nl imax := by
  refine ⟨hf.smooth.add hg.smooth, ?_, add_nonneg hf.G0_nonneg hg.G0_nonneg,
      hf.r0inv_le_lam, hf.lam_le,
    hf.lam_ell, fun i hi ↦ ?_⟩
  · rw [show (fun x ↦ f x + g x) = f + g from rfl]
    exact (tsupport_add f g).trans (union_subset hf.supp hg.supp)
  · have hl0 : 0 ≤ lam ^ i := pow_nonneg ((inv_nonneg.2 rg.r₀_pos.le).trans hf.r0inv_le_lam) _
    calc Analysis.cnorm i (fun x ↦ f x + g x)
        ≤ Analysis.cnorm i f + Analysis.cnorm i g :=
          Analysis.cnorm_add_le (hf.smooth.of_le (by exact_mod_cast le_top))
            (hg.smooth.of_le (by exact_mod_cast le_top))
      _ ≤ ENNReal.ofReal (Gf * lam ^ i) + ENNReal.ofReal (Gg * lam ^ i) :=
        add_le_add (hf.bound i hi) (hg.bound i hi)
      _ = ENNReal.ofReal ((Gf + Gg) * lam ^ i) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hf.G0_nonneg hl0)
              (mul_nonneg hg.G0_nonneg hl0)]; ring_nf

/-- The coefficient of an envelope inherits its envelope hypotheses. -/
private theorem row_O13_aux_Ecoef {rg : RingGeom} (P : Analysis.Pres) (l : ℕ) (s : Fin 2) (t : ℝ)
    {ℓ' G lam Nl : ℝ} {imax : ℕ}
    (h : EnvHypRing rg (P.g l s t) ℓ' G lam Nl imax) :
      EnvHypRing rg (P.coef l s t) ℓ' G lam Nl imax := by
  rcases Analysis.coef_eq_g_or_eq_zero P l s t with hc | hc <;> rw [hc]
  · exact h
  · exact envHypRing_mono_size (row_O13_aux_Ezero h) h.G0_nonneg

/-- Envelope hypotheses for a finite sum of presentation envelopes, with the sizes summed. -/
private theorem row_O13_aux_Esum {rg : RingGeom} (F : ℕ → Layer.Pres2) (l : ℕ) (s : Fin 2) (t : ℝ)
    {ℓ' lam Nl : ℝ} {imax : ℕ}
    (Gf : ℕ → ℝ) {g0 : R2 → ℝ} {G0 : ℝ} (h0 : EnvHypRing rg g0 ℓ' G0 lam Nl imax)
    (hF : ∀ i, EnvHypRing rg ((F i).om.g l s t) ℓ' (Gf i) lam Nl imax) :
    ∀ n, EnvHypRing rg ((Layer.Pres2.sum F n).om.g l s t) ℓ'
      (∑ i ∈ Finset.range n, Gf i) lam Nl imax
  | 0 => by
      change EnvHypRing rg (fun _ : R2 ↦ (0 : ℝ)) ℓ' (∑ i ∈ Finset.range 0, Gf i) lam Nl imax
      simp only [Finset.range_zero, Finset.sum_empty]
      exact row_O13_aux_Ezero h0
  | n + 1 => by
      have ih := row_O13_aux_Esum F l s t Gf h0 hF n
      have e : (Layer.Pres2.sum F (n + 1)).om.g l s t =
          fun x ↦ (Layer.Pres2.sum F n).om.coef l s t x + (F n).om.coef l s t x := rfl
      rw [e, Finset.sum_range_succ]
      exact row_O13_aux_Eadd (row_O13_aux_Ecoef _ l s t ih) (row_O13_aux_Ecoef _ l s t (hF n))

/-- Multiplying an envelope by a smooth function with derivatives at most `K` on the ball of radius
`2 ℓ'` keeps the envelope hypotheses with size `2 ^ imax (imax + 1) K G`. -/
private theorem row_O13_aux_Esmul {rg : RingGeom} {g a : R2 → ℝ} {ℓ' G lam Nl K : ℝ} {imax : ℕ}
    (h : EnvHypRing rg g ℓ' G lam Nl imax) (ha : ContDiff ℝ ∞ a) (hK : 0 ≤ K) (hlam : 1 ≤ lam)
    (hab : ∀ v : List (Fin 2), v.length ≤ imax → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v a y| ≤ K) :
    EnvHypRing rg (fun x ↦ a x * g x) ℓ' (2 ^ imax * ((imax : ℝ) + 1) * K * G) lam Nl imax := by
  have hG := h.G0_nonneg
  refine ⟨ha.mul h.smooth, tsupport_mul_subset_right.trans h.supp, by positivity,
      h.r0inv_le_lam, h.lam_le,
    h.lam_ell, fun i hi ↦ ?_⟩
  have hcomm : (fun x ↦ a x * g x) = fun x ↦ g x * a x := funext fun x ↦ mul_comm _ _
  rw [hcomm]
  have hTb : ∀ v : List (Fin 2), v.length ≤ i → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v a y| ≤ K * lam ^ v.length := fun v hv y hy ↦
    (hab v (hv.trans hi) y hy).trans (le_mul_of_one_le_right hK (one_le_pow₀ hlam))
  have h1 := Layer.cnorm_mul_le_of_deriv_bound i g a ℓ' K lam h.smooth h.supp ha hK hlam hTb
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have heach : ∀ i' ∈ Finset.range (i + 1), Analysis.cn i' g * lam ^ (i - i') ≤ G * lam ^ i := by
    intro i' hi'
    have hi'' : i' ≤ i := by have := Finset.mem_range.mp hi'; omega
    calc Analysis.cn i' g * lam ^ (i - i') ≤ G * lam ^ i' * lam ^ (i - i') :=
          mul_le_mul_of_nonneg_right
            (Layer.cn_le_of_cnorm_le (by positivity) (h.bound i' (by omega)))
            (by positivity)
      _ = G * lam ^ i := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi'']
  have hsum := Finset.sum_le_sum heach
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hi1 : ((i : ℝ) + 1) ≤ (imax : ℝ) + 1 := by cas
  have h2i : (2 : ℝ) ^ i ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) hi
  have h22 : 2 ^ i * ((i : ℝ) + 1) ≤ 2 ^ imax * ((imax : ℝ) + 1) :=
    mul_le_mul h2i hi1 (by positivity) (by positivity)
  have hKGl : 0 ≤ K * G * lam ^ i := by positivity
  calc 2 ^ i * K * ∑ i' ∈ Finset.range (i + 1), Analysis.cn i' g * lam ^ (i - i')
      ≤ 2 ^ i * K * ((i + 1 : ℕ) * (G * lam ^ i)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 ^ i * ((i : ℝ) + 1)) * (K * G * lam ^ i) := by push_cast; ring
    _ ≤ (2 ^ imax * ((imax : ℝ) + 1)) * (K * G * lam ^ i) := mul_le_mul_of_nonneg_right h22 hKGl
    _ = 2 ^ imax * ((imax : ℝ) + 1) * K * G * lam ^ i := by ring

/-- A function factor on the second factor of a product of presentations pulls out. -/
private theorem row_O13_aux_mulSmul (U T : Analysis.Pres) (a : ℝ → R2 → ℝ) (l : ℕ) (s : Fin 2)
    (t : ℝ) (x : R2) :
    (Analysis.Pres.mul U (Analysis.Pres.smulFun a T)).g l s t x =
      a t x * (Analysis.Pres.mul U T).g l s t x := by
  simp only [Analysis.Pres.mul, Analysis.Pres.smulFun, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
  split_ifs <;> ring

/-- The same for the coefficients. -/
theorem row_O13_aux_mulSmulCoef (U T : Analysis.Pres) (a : ℝ → R2 → ℝ) (l : ℕ) (s : Fin 2)
    (t : ℝ) (x : R2) :
    (Analysis.Pres.mul U (Analysis.Pres.smulFun a T)).coef l s t x =
      a t x * (Analysis.Pres.mul U T).coef l s t x := by
  unfold Analysis.Pres.coef
  have hL : (Analysis.Pres.mul U (Analysis.Pres.smulFun a T)).L = (Analysis.Pres.mul U T).L := rfl
  rw [hL]
  split_ifs
  · exact row_O13_aux_mulSmul U T a l s t x
  · rw [mul_zero]

/-- Absorbing the constants of row O13 into `ν l C (log N) ^ C σ E λ ^ m N1`. -/
private theorem row_O13_aux_arith (ν N Lg E lamm Lb jr Cq C₀ Cg gC A0 C l σ N1 : ℝ) (e : ℕ)
    (hN : 0 < N) (hLg : 1 ≤ Lg) (hν0 : 0 ≤ ν) (hE : 0 ≤ E) (hlamm : 0 ≤ lamm)
    (hl : 1 ≤ l) (hCq : 0 ≤ Cq)
    (hLb0 : 0 ≤ Lb) (hjr : 0 ≤ jr) (hN1 : 0 ≤ N1) (hgC0 : 0 ≤ gC) (hσ0 : 0 ≤ σ)
    (hνN : ν / N ≤ σ) (hγCX : gC ^ e ≤ (2 : ℝ) ^ e * Lg ^ (Cg * (e : ℝ)))
    (hA0 : A0 = 128 * jr * Cq * 2 ^ e * (Lb + 1) ^ 3 * Lb * (C₀ ^ 2 + 1))
    (hC : A0 ≤ C) (hC0 : 0 ≤ C)
    (hLtot : Lg ^ C₀ * Lg ^ C₀ * Lg ^ (Cg * (e : ℝ)) ≤ Lg ^ C) :
    2 * (Cq * gC ^ e * ((Lb + 1) ^ 3 / N * lamm)) *
        (ν ^ 2 * Lb * (|C₀| * Lg ^ C₀ * E) * (jr * (|C₀| * Lg ^ C₀ * (64 * N1)))) ≤
      ν * l * (C * Lg ^ C * σ * E * lamm * N1) := by
  have hA00 : 0 ≤ A0 := by rw [hA0]; positivity
  calc 2 * (Cq * gC ^ e * ((Lb + 1) ^ 3 / N * lamm)) *
        (ν ^ 2 * Lb * (|C₀| * Lg ^ C₀ * E) * (jr * (|C₀| * Lg ^ C₀ * (64 * N1))))
      = ν * ((128 * jr * Cq * (Lb + 1) ^ 3 * Lb * |C₀| ^ 2) * gC ^ e *
        (Lg ^ C₀ * Lg ^ C₀) * E * lamm *
          N1 * (ν / N)) := by ring
    _ ≤ ν * ((128 * jr * Cq * (Lb + 1) ^ 3 * Lb * (C₀ ^ 2 + 1)) *
        ((2 : ℝ) ^ e * Lg ^ (Cg * (e : ℝ))) *
          (Lg ^ C₀ * Lg ^ C₀) * E * lamm * N1 * σ) := by
        rw [sq_abs]
        apply mul_le_mul_of_nonneg_left _ hν0
        have h4 : 128 * jr * Cq * (Lb + 1) ^ 3 * Lb * C₀ ^ 2 ≤
            128 * jr * Cq * (Lb + 1) ^ 3 * Lb * (C₀ ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have : 0 ≤ ν / N := div_nonneg hν0 hN.le
        gcongr
    _ = ν * 1 * (A0 * (Lg ^ C₀ * Lg ^ C₀ * Lg ^ (Cg * (e : ℝ))) * σ * E * lamm * N1) := by
      rw [hA0]; ring
    _ ≤ ν * l * (C * Lg ^ C * σ * E * lamm * N1) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hl hν0) _ (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ hN1
        apply mul_le_mul_of_nonneg_right _ hlamm
        apply mul_le_mul_of_nonneg_right _ hE
        apply mul_le_mul_of_nonneg_right _ hσ0
        exact mul_le_mul hC hLtot (by positivity) hC0

/-- Core bound of row O13: the quadratic stretching source of piece `j` has `C^m` envelopes at most
an explicit product of the stretching bound, the `1 / r` Taylor bound and the sizes of the pieces.
-/
private theorem row_O13_aux_core (Pr : Layer.Profiles) {κ : ℝ} {g : RingGeom} {B : NodeBackground g}
    (p : Layer.LayerParams)
    (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (m j : ℕ) (hj : 1 ≤ j) (t : ℝ)
    (Cq : ℝ) (hCq0 : 0 ≤ Cq) (eq : ℕ) (Lb : ℕ) (hLb : Lb = 2 ^ j)
    (hq : ∀ (xc : ℝ → R2) (Xt : ℝ → R2 → ℝ) (t : ℝ), g.NodeOK (xc t) → ∀ (γ CX ℓ' : ℝ),
      PhaseRegimeRing g (Xt t) p.M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (P Q : Analysis.Pres) (G1 G2 lam : ℝ), 0 ≤ G1 → 0 ≤ G2 →
      P.L ≤ Lb → Q.L ≤ Lb →
      (∀ s : Fin 2, P.g 0 s t = fun _ ↦ 0) → (∀ s : Fin 2, Q.g 0 s t = fun _ ↦ 0) →
      (∀ l : ℕ, 1 ≤ l → l ≤ P.L →
        ∀ s : Fin 2, EnvHypRing g (P.g l s t) ℓ' (G1 * l) lam (N * l) (m + 2 * p.M + 2)) →
      (∀ l : ℕ, 1 ≤ l → l ≤ Q.L →
        ∀ s : Fin 2, EnvHypRing g (Q.g l s t) ℓ' G2 lam (N * l) (m + 2 * p.M + 2)) →
      ∀ (l : ℕ) (s : Fin 2),
        ContDiff ℝ ∞ ((Analysis.Pres.mul (vMpres g xc p.M Xt N P 1) Q).g l s t) ∧
        Analysis.cnorm m ((Analysis.Pres.mul (vMpres g xc p.M Xt N P 1) Q).g l s t) ≤
          ENNReal.ofReal (Cq * (γ + CX) ^ eq * (G1 * G2 * ((Lb : ℝ) + 1) ^ 3 / N * lam ^ m)))
    (γ CX : ℝ) {ℓ' lam : ℝ} (hPh : PhaseRegimeRing g (R.X t) p.M γ CX ℓ') (hok : g.NodeOK (B.xc t))
    (hN1 : 1 ≤ p.N) (hν0 : 0 ≤ B.nu κ p.N)
    (a : ℝ → R2 → ℝ) (ha : ContDiff ℝ ∞ (a t)) (KR : ℝ) (hKR : 0 ≤ KR)
    (hab : ∀ v : List (Fin 2), v.length ≤ m + 2 * p.M + 2 → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (a t) y| ≤ KR)
    (W Wabs : ℕ → ℝ) (hW0 : ∀ i, 0 ≤ Wabs i) (hWle : ∀ i, max 0 (W i) ≤ Wabs i)
    (hEω : ∀ i, 1 ≤ i → i ≤ j → ∀ l' : ℕ, 1 ≤ l' → ∀ q : Fin 2,
      EnvHypRing g ((piece Pr p R Nprev i).om.g l' q t) ℓ'
          (max 0 (B.nu κ p.N * l' * W i)) lam (p.N * l')
        (m + 2 * p.M + 2))
    (l : ℕ) (s : Fin 2) :
    Analysis.cnorm m ((Analysis.Pres.add
        (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1)
          (Analysis.Pres.smulFun a (Layer.omToTrig (sumTo (pieceFam Pr p R Nprev j) j).om)))
        (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N
          (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om 1)
          (Analysis.Pres.smulFun a (Layer.omToTrig (pieceFam Pr p R Nprev j j).om)))).g l s t) ≤
      ENNReal.ofReal (2 * (Cq * (γ + CX) ^ eq * (((Lb : ℝ) + 1) ^ 3 / p.N * lam ^ m) *
          (2 ^ (m + 2 * p.M + 2) * (((m + 2 * p.M + 2 : ℕ) : ℝ) + 1) * KR)) *
        ((B.nu κ p.N) ^ 2 * Lb * Wabs j * ∑ i ∈ Finset.range j, Wabs (i + 1))) := by
  set Z := pieceFam Pr p R Nprev j
  have hZj : Z j = piece Pr p R Nprev j := (pjw_s_pot_6_auxdStable Pr p R Nprev j j).1 le_rfl
  have hZi : ∀ i, i ≤ j → Z i = piece Pr p R Nprev i :=
    fun i hi ↦ (pjw_s_pot_6_auxdStable Pr p R Nprev j i).1 hi
  have hZz : ∀ i, j < i → Z i = Layer.Pres2.zero :=
    fun i hi ↦ (pjw_s_pot_6_auxdStable Pr p R Nprev j i).2 hi
  set ν := B.nu κ p.N
  set KQ : ℝ := 2 ^ (m + 2 * p.M + 2) * (((m + 2 * p.M + 2 : ℕ) : ℝ) + 1) * KR with hKQ
  have hKQ0 : 0 ≤ KQ := by positivity
  set T1 := Layer.omToTrig (sumTo Z j).om
  set T2 := Layer.omToTrig (Z j).om
  set D1 := Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (Z j).om 1) (Analysis.Pres.smulFun a T1)
  set D2 := Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (sumTo Z (j - 1)).om 1)
      (Analysis.Pres.smulFun a T2)
  have hWνle : ∀ (i l' : ℕ), (l' : ℝ) ≤ Lb → max 0 (ν * l' * W i) ≤ ν * Lb * Wabs i := by
    intro i l' hl'
    refine max_le (by have := hW0 i; positivity) ?_
    have h1 : ν * l' * W i ≤ ν * l' * Wabs i :=
      mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (hWle i))
        (mul_nonneg hν0 (Nat.cast_nonneg l'))
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl' hν0) (hW0 i))
  have hWν1 : ∀ i, max 0 (ν * W i) ≤ ν * Wabs i := fun i ↦
    max_le (mul_nonneg hν0 (hW0 i))
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (hWle i)) hν0)
  have hmaxmul : ∀ (c : ℝ) (l' : ℕ), max 0 (ν * l' * c) = max 0 (ν * c) * l' := by
    intro c l'
    rw [max_mul_of_nonneg _ _ (Nat.cast_nonneg l'), zero_mul]; ring_nf
  have hRef : ∀ l' : ℕ, 1 ≤ l' → EnvHypRing g ((piece Pr p R Nprev j).om.g l' 0 t) ℓ'
      (max 0 (ν * l' * W j)) lam (p.N * l') (m + 2 * p.M + 2) :=
        fun l' hl' ↦ hEω j hj le_rfl l' hl' 0
  have hℓ := hPh.ℓ'_pos
  have hℓ1 : ℓ' ≤ 1 := hPh.ℓ'_le.trans (min_le_left _ _)
  have hlam1 : 1 ≤ lam := by
    have hE := hRef 1 le_rfl
    have hlampos : 0 < lam := lt_of_lt_of_le (inv_pos.2 g.r₀_pos) hE.r0inv_le_lam
    nlinarith only [hE.lam_ell, hℓ1, hlampos, hℓ]
  have hbandsF : ∀ i, (Z (i + 1)).th.L ≤ 2 ^ (i + 1) ∧ (Z (i + 1)).om.L ≤ 2 ^ (i + 1) := by
    intro i
    by_cases hi : i + 1 ≤ j
    · rw [hZi (i + 1) hi]
      obtain ⟨h1, h2, -⟩ := piece_bands_ring Pr p R Nprev (i + 1) (by omega)
      exact ⟨h1, h2⟩
    · rw [hZz (i + 1) (by omega)]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hLP1 : (Z j).om.L ≤ Lb := by rw [hZj, hLb]; exact (piece_bands_ring Pr p R Nprev j hj).2.1
  have hLS : ∀ n, n ≤ j → (sumTo Z n).om.L ≤ Lb := by
    intro n hn
    exact (Layer.piece_bands_auxLsum hbandsF n).2.trans
        (by rw [hLb]; exact Nat.pow_le_pow_right (by norm_num) hn)
  have hB0piece : ∀ i (q : Fin 2), (Z (i + 1)).om.g 0 q t = fun _ ↦ 0 := by
    intro i q
    by_cases hi : i + 1 ≤ j
    · rw [hZi (i + 1) hi]; exact (piece_bands_ring Pr p R Nprev (i + 1) (by omega)).2.2.2.2.2.1 q t
    · rw [hZz (i + 1) (by omega)]; rfl
  have hB0j : ∀ q : Fin 2, (Z j).om.g 0 q t = fun _ ↦ 0 := by
    intro q; rw [hZj]; exact (piece_bands_ring Pr p R Nprev j hj).2.2.2.2.2.1 q t
  have hB0S : ∀ n (q : Fin 2), (sumTo Z n).om.g 0 q t = fun _ ↦ 0 :=
    fun n q ↦ Layer.pres2_sum_om_harmonic_zero (fun i ↦ Z (i + 1)) t hB0piece n q
  have hB0T : ∀ (S : Analysis.Pres), (∀ q : Fin 2, S.g 0 q t = fun _ ↦ 0) →
      ∀ q : Fin 2, (Analysis.Pres.smulFun a (Layer.omToTrig S)).g 0 q t = fun _ ↦ 0 := by
    intro S h q
    funext x
    change a t x * (Layer.omToTrig S).g 0 q t x = 0
    by_cases hq0 : q = 0
    · simp [Layer.omToTrig, hq0, congrFun (h 1) x]
    · simp [Layer.omToTrig, hq0, congrFun (h 0) x]
  have hEF : ∀ i (l' : ℕ), 1 ≤ l' → ∀ q : Fin 2,
      EnvHypRing g ((Z (i + 1)).om.g l' q t) ℓ' (max 0 (ν * l' * W (i + 1))) lam (p.N * l')
        (m + 2 * p.M + 2) := by
    intro i l' hl' q
    by_cases hi : i + 1 ≤ j
    · rw [hZi (i + 1) hi]; exact hEω (i + 1) (by omega) hi l' hl' q
    · rw [hZz (i + 1) (by omega)]
      exact envHypRing_mono_size (row_O13_aux_Ezero (hRef l' hl'))
          (le_max_left _ _)
  have hsm : ∀ (S : Analysis.Pres) (l' : ℕ) (q : Fin 2) (G : ℝ),
      EnvHypRing g (S.g l' q t) ℓ' G lam (p.N * l') (m + 2 * p.M + 2) →
      EnvHypRing g ((Analysis.Pres.smulFun a S).g l' q t) ℓ' (KQ * G) lam (p.N * l')
        (m + 2 * p.M + 2) := by
    intro S l' q G h
    have h1 := row_O13_aux_Esmul h ha hKR hlam1 hab
    exact envHypRing_mono_size h1 (le_of_eq (by rw [hKQ]))
  have hP1 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (Z j).om.L → ∀ q : Fin 2,
      EnvHypRing g ((Z j).om.g l' q t) ℓ' (max 0 (ν * W j) * l') lam (p.N * l')
        (m + 2 * p.M + 2) := by
    grind
  have hQ1 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (Analysis.Pres.smulFun a T1).L → ∀ q : Fin 2,
      EnvHypRing g ((Analysis.Pres.smulFun a T1).g l' q t) ℓ'
        (KQ * ∑ i ∈ Finset.range j, ν * Lb * Wabs (i + 1)) lam (p.N * l') (m + 2 * p.M + 2) := by
    intro l' hl' hl'L q
    have hl'Lb : (l' : ℝ) ≤ Lb := by exact_mod_cast (le_trans hl'L (hLS j le_rfl))
    refine hsm T1 l' q _ (row_O12_aux_envOT (fun q' ↦ ?_) q)
    have hsum := row_O13_aux_Esum (fun i ↦ Z (i + 1)) l' q' t
      (fun i ↦ max 0 (ν * l' * W (i + 1))) (hRef l' hl') (fun i ↦ hEF i l' hl' q') j
    exact envHypRing_mono_size hsum (Finset.sum_le_sum fun i _ ↦
        hWνle (i + 1) l' hl'Lb)
  have hP2 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (sumTo Z (j - 1)).om.L → ∀ q : Fin 2,
      EnvHypRing g ((sumTo Z (j - 1)).om.g l' q t) ℓ'
        ((∑ i ∈ Finset.range (j - 1), max 0 (ν * W (i + 1))) * l') lam (p.N * l')
          (m + 2 * p.M + 2) := by
    intro l' hl' _ q
    have hsum := row_O13_aux_Esum (fun i ↦ Z (i + 1)) l' q t
      (fun i ↦ max 0 (ν * l' * W (i + 1))) (hRef l' hl') (fun i ↦ hEF i l' hl' q) (j - 1)
    rw [Finset.sum_mul]
    exact envHypRing_mono_size hsum
        (le_of_eq (Finset.sum_congr rfl fun i _ ↦ hmaxmul _ _))
  have hQ2 : ∀ l' : ℕ, 1 ≤ l' → l' ≤ (Analysis.Pres.smulFun a T2).L → ∀ q : Fin 2,
      EnvHypRing g ((Analysis.Pres.smulFun a T2).g l' q t) ℓ'
        (KQ * (ν * Lb * Wabs j)) lam (p.N * l')
        (m + 2 * p.M + 2) := by
    intro l' hl' hl'L q
    have hl'Lb : (l' : ℝ) ≤ Lb := by exact_mod_cast (le_trans hl'L hLP1)
    refine hsm T2 l' q _ (row_O12_aux_envOT (fun q' ↦ ?_) q)
    rw [hZj]
    exact envHypRing_mono_size (hEω j hj le_rfl l' hl' q') (hWνle j l' hl'Lb)
  have hG1 : 0 ≤ max 0 (ν * W j) := le_max_left _ _
  have hG2i : 0 ≤ ∑ i ∈ Finset.range j, ν * Lb * Wabs (i + 1) :=
    Finset.sum_nonneg fun i _ ↦ by have := hW0 (i + 1); positivity
  have hG2 : 0 ≤ KQ * ∑ i ∈ Finset.range j, ν * Lb * Wabs (i + 1) := mul_nonneg hKQ0 hG2i
  have hG1' : 0 ≤ ∑ i ∈ Finset.range (j - 1), max 0 (ν * W (i + 1)) :=
    Finset.sum_nonneg fun i _ ↦ le_max_left _ _
  have hG2'i : 0 ≤ ν * Lb * Wabs j := by have := hW0 j; positivity
  have hG2' : 0 ≤ KQ * (ν * Lb * Wabs j) := mul_nonneg hKQ0 hG2'i
  obtain ⟨hs1, hb1⟩ := hq B.xc R.X t hok γ CX ℓ' hPh p.N hN1 (Z j).om (Analysis.Pres.smulFun a T1)
    _ _ lam hG1 hG2 hLP1 (hLS j le_rfl) hB0j (hB0T _ (hB0S j)) hP1 hQ1 l s
  obtain ⟨hs2, hb2⟩ := hq B.xc R.X t hok γ CX ℓ' hPh p.N hN1 (sumTo Z (j - 1)).om
      (Analysis.Pres.smulFun a T2)
    _ _ lam hG1' hG2' (hLS (j - 1) (by omega)) hLP1 (hB0S (j - 1)) (hB0T _ hB0j) hP2 hQ2 l s
  have hadd := Layer.cnorm_pres_add_coef_le D1 D2 l s t m (hs1.of_le (by exact_mod_cast le_top))
    (hs2.of_le (by exact_mod_cast le_top))
  refine hadd.trans ?_
  set Φ : ℝ := Cq * (γ + CX) ^ eq * (((Lb : ℝ) + 1) ^ 3 / p.N * lam ^ m) * KQ with hΦ
  have hγ1 : 1 ≤ γ := hPh.one_le_γ
  have hCX := hPh.CX_pos
  have hΦ0 : 0 ≤ Φ := by rw [hΦ]; positivity
  set Sg : ℝ := ∑ i ∈ Finset.range j, Wabs (i + 1) with hSg
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun i _ ↦ hW0 _
  have hprod1 : max 0 (ν * W j) * ∑ i ∈ Finset.range j, ν * Lb * Wabs (i + 1) ≤
      ν ^ 2 * Lb * Wabs j * Sg := by
    rw [show ∑ i ∈ Finset.range j, ν * Lb * Wabs (i + 1) = ν * Lb * Sg by rw [hSg, Finset.mul_sum]]
    calc max 0 (ν * W j) * (ν * Lb * Sg) ≤ (ν * Wabs j) * (ν * Lb * Sg) :=
          mul_le_mul_of_nonneg_right (hWν1 j) (by positivity)
      _ = ν ^ 2 * Lb * Wabs j * Sg := by ring
  have hprod2 : (∑ i ∈ Finset.range (j - 1), max 0 (ν * W (i + 1))) * (ν * Lb * Wabs j) ≤
      ν ^ 2 * Lb * Wabs j * Sg := by
    have h1 : ∑ i ∈ Finset.range (j - 1), max 0 (ν * W (i + 1)) ≤ ν * Sg := by
      rw [hSg, Finset.mul_sum]
      calc ∑ i ∈ Finset.range (j - 1), max 0 (ν * W (i + 1))
          ≤ ∑ i ∈ Finset.range (j - 1), ν * Wabs (i + 1) := Finset.sum_le_sum fun i _ ↦ hWν1 (i + 1)
        _ ≤ ∑ i ∈ Finset.range j, ν * Wabs (i + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              (fun i _ _ ↦ mul_nonneg hν0 (hW0 _))
    calc (∑ i ∈ Finset.range (j - 1), max 0 (ν * W (i + 1))) * (ν * Lb * Wabs j)
        ≤ (ν * Sg) * (ν * Lb * Wabs j) :=
          mul_le_mul_of_nonneg_right h1 (by have := hW0 j; positivity)
      _ = ν ^ 2 * Lb * Wabs j * Sg := by ring
  calc Analysis.cnorm m (D1.g l s t) + Analysis.cnorm m (D2.g l s t)
      ≤ ENNReal.ofReal (Φ * (max 0 (ν * W j) * ∑ i ∈ Finset.range j, ν * Lb * Wabs (i + 1))) +
        ENNReal.ofReal
          (Φ * ((∑ i ∈ Finset.range (j - 1), max 0 (ν * W (i + 1))) * (ν * Lb * Wabs j))) := by
        refine add_le_add (hb1.trans (le_of_eq ?_)) (hb2.trans (le_of_eq ?_))
        · congr 1; rw [hΦ]; ring
        · congr 1; rw [hΦ]; ring
    _ = ENNReal.ofReal (Φ * (max 0 (ν * W j) * ∑ i ∈ Finset.range j, ν * Lb * Wabs (i + 1)) +
        Φ * ((∑ i ∈ Finset.range (j - 1), max 0 (ν * W (i + 1))) * (ν * Lb * Wabs j))) :=
        (ENNReal.ofReal_add (mul_nonneg hΦ0 (mul_nonneg hG1 hG2i))
          (mul_nonneg hΦ0 (mul_nonneg hG1' hG2'i))).symm
    _ ≤ ENNReal.ofReal (2 * Φ * (ν ^ 2 * Lb * Wabs j * Sg)) := by
        apply ENNReal.ofReal_le_ofReal
        have := add_le_add (mul_le_mul_of_nonneg_left hprod1 hΦ0)
            (mul_le_mul_of_nonneg_left hprod2 hΦ0)
        linarith

set_option maxHeartbeats 800000 in
-- 334719 heartbeats: 4 `nlinarith`, 8 `linarith`, 7 `positivity`; 188-line proof, 11-line statement
/-- Row O13 of the vorticity table: under the recipe hypotheses and envelope bounds on the pieces up
to `j` at order `m + 2 M + 3`, past a threshold in `N`, the quadratic stretching source of piece `j`
is smooth and row O13 holds with exponent `-1 + β`. -/
theorem row_O13 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞
          ((Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O13).g l q s)) ∧
        RowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s .O13
          (-1 + p.β) := by
  by_cases hβ0 : 0 < β
  swap
  · exact ⟨0, fun m j _ C₀ ↦ ⟨0, fun p hβ _ _ _ _ _ _ _ _ _ ↦ absurd (hβ ▸ p.β_pos) hβ0⟩⟩
  obtain ⟨Ne, hNe⟩ := row_G3_aux_envHyp g Pr β Cg
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  refine ⟨Ne, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨Lb, hLb⟩ : ∃ Lb : ℕ, Lb = 2 ^ j := ⟨_, rfl⟩
  choose Cq hCq0 eq hq using fun Mt ↦ row_O13_aux_stretch g m Mt Lb
  choose KR hKR0 hPMb using fun Mt ↦ row_O13_aux_PM g Mt (m + 2 * Mt + 2)
  obtain ⟨KQ, hKQ⟩ : ∃ KQ : ℝ, KQ = 2 ^ (m + 2 * M₀ + 2) * (((m + 2 * M₀ + 2 : ℕ) : ℝ) + 1) *
      KR M₀ := ⟨_, rfl⟩
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ,
      A0 = 128 * (j : ℝ) * (Cq M₀ * KQ) * 2 ^ (eq M₀) * ((Lb : ℝ) + 1) ^ 3 * Lb * (C₀ ^ 2 + 1) :=
        ⟨_, rfl⟩
  refine ⟨A0 + 2 * |C₀| + ((eq M₀ : ℝ) + 1) * |Cg| + 1, ?_⟩
  intro p hβ hN κ B R K Nprev hH hA hE t ht
  refine ⟨fun l q ↦ (src_rows_smooth_ring Pr β Cg p hβ R K Nprev hH j hj t ht).2 .O13 l q, ?_⟩
  unfold RowHoldsOmega
  intro l s
  have hsrc : Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O13 =
      Def46r.FtO_stretchQuad B R p.N (pieceFam Pr p R Nprev j) j := rfl
  rw [hsrc]
  unfold rowRhsOm
  have hG := hH.gauge
  obtain ⟨hNpos, hlog, _, _⟩ := Layer.gauge_basic_bounds p hG
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold Layer.LayerParams.M; rw [hβ]
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = A0 + 2 * |C₀| + ((eq M₀ : ℝ) + 1) * |Cg| + 1 := ⟨_, rfl⟩
  rw [← hCdef]
  obtain ⟨Lg, hLgdef⟩ : ∃ Lg : ℝ, Lg = Real.log p.N := ⟨_, rfl⟩
  rw [← hLgdef]
  rw [← hLgdef] at hlog
  have hLgpos : 0 < Lg := by linarith
  have hKQ0 : 0 ≤ KQ := by rw [hKQ]; have := hKR0 M₀; positivity
  have hA00 : 0 ≤ A0 := by rw [hA0]; have := hCq0 M₀; positivity
  have hC0 : 0 ≤ C := by have := abs_nonneg C₀; have := abs_nonneg Cg; rw [hCdef]; positivity
  have hAC : A0 ≤ C := by have := abs_nonneg C₀; have := abs_nonneg Cg; rw [hCdef]; nlinarith
  obtain ⟨hk0, _, _⟩ := hG.kappa
  obtain ⟨hA1, _⟩ := hG.Aflat
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hνpos : 0 < B.nu κ p.N := by cas
  have hσ : B.sigma κ = Real.sqrt (κ * B.Aflat) := rfl
  have hσ0 : 0 ≤ B.sigma κ := by rw [hσ]; exact Real.sqrt_nonneg _
  have hνσ : B.nu κ p.N / p.N ≤ B.sigma κ := by
    have e : p.N * Real.sqrt (κ / B.Aflat) / p.N = Real.sqrt (κ / B.Aflat) := by grind
    rw [hν, e, hσ]
    apply Real.sqrt_le_sqrt
    have h1 : κ / B.Aflat ≤ κ := div_le_self hk0.le hA1
    nlinarith
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : ∀ i, 0 ≤ envScale p R i t := fun i ↦ by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hlam : 0 < Layer.lamPow p m := Layer.lamPow_pos p m
  rcases Nat.eq_zero_or_pos l with hl0' | hlpos
  · subst hl0'
    have hz : (Def46r.FtO_stretchQuad B R p.N (pieceFam Pr p R Nprev j) j).g 0 s t =
        fun _ ↦ (0 : ℝ) := by
      rfl
    rw [hz, Analysis.cnorm_zero]
    exact bot_le
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
  set Z := pieceFam Pr p R Nprev j
  set aW : ℝ → R2 → ℝ := fun t x ↦ -B.PMinvR p.M t x
  have hcoef : (Def46r.FtO_stretchQuad B R p.N Z j).g l s t =
      (Analysis.Pres.add
        (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (Z j).om 1)
          (Analysis.Pres.smulFun aW (Layer.omToTrig (sumTo Z j).om)))
        (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (sumTo Z (j - 1)).om 1)
          (Analysis.Pres.smulFun aW (Layer.omToTrig (Z j).om)))).g l s t := by
    funext x
    change (if l = 0 then (0 : ℝ) else aW t x *
        ((Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (Z j).om 1)
          (Layer.omToTrig (sumTo Z j).om)).coef l s t x +
         (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (sumTo Z (j - 1)).om 1)
           (Layer.omToTrig (Z j).om)).coef l s t x)) =
      (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (Z j).om 1)
          (Analysis.Pres.smulFun aW (Layer.omToTrig (sumTo Z j).om))).coef l s t x +
        (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (sumTo Z (j - 1)).om 1)
          (Analysis.Pres.smulFun aW (Layer.omToTrig (Z j).om))).coef l s t x
    rw [ite_eq_right hlpos.ne', row_O13_aux_mulSmulCoef, row_O13_aux_mulSmulCoef]; ring
  rw [hcoef]
  have hPh := hH.phase t ht
  have hok := hH.wf.node_ok t ht
  have hℓ1 : p.gammaStar * p.ell ≤ 1 := hPh.ℓ'_le.trans (min_le_left _ _)
  obtain ⟨hPMs, hPMd⟩ := hPMb p.M B t hok
  have haWt : aW t = fun x ↦ (-1 : ℝ) * B.PMinvR p.M t x := by grind
  have haWs : ContDiff ℝ ∞ (aW t) := by rw [haWt]; exact contDiff_const.mul hPMs
  have hab : ∀ v : List (Fin 2), v.length ≤ m + 2 * p.M + 2 →
      ∀ y ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
        |iteratedPartialDeriv v (aW t) y| ≤ KR p.M := by
    intro v hv y hy
    have hy2 : y ∈ Metric.ball (0 : R2) 2 := Metric.ball_subset_ball (by linarith) hy
    rw [haWt, Analysis.iterPartial_const_mul]
    change |(-1 : ℝ) * iteratedPartialDeriv v (B.PMinvR p.M t) y| ≤ _
    rw [abs_mul, abs_neg, abs_one, one_mul]
    exact hPMd v hv y hy2
  obtain ⟨W, hWdef⟩ : ∃ W : ℕ → ℝ, W = fun i ↦ C₀ * Real.log p.N ^ C₀ * envScale p R i t := ⟨_, rfl⟩
  obtain ⟨Wabs, hWabs⟩ : ∃ Wabs : ℕ → ℝ, Wabs = fun i ↦
      |C₀| * Lg ^ C₀ * envScale p R i t := ⟨_, rfl⟩
  have hW0 : ∀ i, 0 ≤ Wabs i := fun i ↦ by
    have : 0 < Lg ^ C₀ := Real.rpow_pos_of_pos hLgpos _; have := henv i; rw [hWabs]; positivity
  have hWle : ∀ i, max 0 (W i) ≤ Wabs i := fun i ↦ by
    refine max_le (hW0 i) ?_
    rw [hWdef, hWabs, ← hLgdef]
    have : 0 ≤ Lg ^ C₀ * envScale p R i t := mul_nonneg (Real.rpow_nonneg hLgpos.le _) (henv i)
    calc C₀ * Lg ^ C₀ * envScale p R i t = C₀ * (Lg ^ C₀ * envScale p R i t) := by ring
      _ ≤ |C₀| * (Lg ^ C₀ * envScale p R i t) := mul_le_mul_of_nonneg_right (le_abs_self _) this
      _ = _ := by ring
  have hEω : ∀ i, 1 ≤ i → i ≤ j → ∀ l' : ℕ, 1 ≤ l' → ∀ q : Fin 2,
      EnvHypRing g ((piece Pr p R Nprev i).om.g l' q t) (p.gammaStar * p.ell)
        (max 0 (B.nu κ p.N * l' * W i))
        (p.N ^ (2 * p.β)) (p.N * l') (m + 2 * p.M + 2) := by
    intro i hi hij l' hl' q
    have h := (hNe p hβ hN R K Nprev hH C₀ i (m + 2 * p.M + 3) hi t ht
      (fun m' hm' ↦ hE i hi hij m' hm' t ht) l' hl' q).2
    rw [hWdef]
    exact row_G5_aux_envMono (by omega) h
  have hcore := row_O13_aux_core Pr p R Nprev m j hj t (Cq p.M) (hCq0 p.M) (eq p.M) Lb hLb
    (hq p.M) p.gammaStar K.CX hPh hok hN1 hνpos.le aW haWs (KR p.M) (hKR0 p.M) hab W Wabs
      hW0 hWle hEω l s
  refine hcore.trans (ENNReal.ofReal_le_ofReal ?_)
  have hEi : ∀ i, 1 ≤ i → envScale p R i t ≤ 64 * p.N ^ (-1 + p.β) := by
    intro i hi
    have h1 : p.N ^ (-(p.β * ((i : ℝ) - 1))) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hN1
      have : (1 : ℝ) ≤ i := by exact_mod_cast hi
      have := p.β_pos; nlinarith
    unfold envScale
    calc R.growth t * p.thetaSeed * p.N ^ (-(p.β * ((i : ℝ) - 1)))
        ≤ R.growth t * p.thetaSeed * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (hA t ht).1 hth.le)
      _ ≤ 64 * p.thetaPark := by
          rw [mul_one]
          have hθP : 0 ≤ p.thetaPark := show 0 ≤ p.N ^ (-1 + p.β) from Real.rpow_nonneg hNpos.le _
          linarith [(hA t ht).2, hθP]
      _ = 64 * p.N ^ (-1 + p.β) := rfl
  have hSgle : ∑ i ∈ Finset.range j, Wabs (i + 1) ≤
      (j : ℝ) * (|C₀| * Lg ^ C₀ * (64 * p.N ^ (-1 + p.β))) := by
    calc ∑ i ∈ Finset.range j, Wabs (i + 1) ≤ ∑ _i ∈ Finset.range j,
          |C₀| * Lg ^ C₀ * (64 * p.N ^ (-1 + p.β)) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [hWabs]
            exact mul_le_mul_of_nonneg_left (hEi (i + 1) (by omega))
              (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hLgpos.le _))
      _ = (j : ℝ) * (|C₀| * Lg ^ C₀ * (64 * p.N ^ (-1 + p.β))) := by simp
  have hΦ0 :
      0 ≤ 2 * (Cq p.M * (p.gammaStar + K.CX) ^ (eq p.M) *
        (((Lb : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ m) *
      (2 ^ (m + 2 * p.M + 2) * (((m + 2 * p.M + 2 : ℕ) : ℝ) + 1) * KR p.M)) * ((B.nu κ p.N) ^ 2 *
        Lb * Wabs j) := by
    have := hCq0 p.M; have := hW0 j; have := hPh.one_le_γ; have := K.CX_pos; have := hKR0 p.M
    have : 0 ≤ p.N ^ (2 * p.β) := Real.rpow_nonneg hNpos.le _
    positivity
  have step1 := mul_le_mul_of_nonneg_left hSgle hΦ0
  refine le_trans (le_of_eq (by ring)) (step1.trans ?_)
  have hCqe : Cq p.M = Cq M₀ ∧ eq p.M = eq M₀ := by rw [hMeq]; exact ⟨rfl, rfl⟩
  have hKQe : 2 ^ (m + 2 * p.M + 2) * (((m + 2 * p.M + 2 : ℕ) : ℝ) + 1) * KR p.M =
      KQ := by rw [hKQ, hMeq]
  rw [hCqe.1, hCqe.2, hKQe, hWabs]
  have hgauge : p.gauge Cg = Lg ^ Cg := by rw [hLgdef]; rfl
  have hγCX : (p.gammaStar + K.CX) ^ (eq M₀) ≤ (2 : ℝ) ^ (eq M₀) * Lg ^ (Cg * (eq M₀ : ℝ)) := by
    have hγg : p.gammaStar ≤ Lg ^ Cg := hgauge ▸ hG.gammaStar
    have hCXg : K.CX ≤ Lg ^ Cg := hgauge ▸ hG.CX
    calc (p.gammaStar + K.CX) ^ (eq M₀) ≤ (2 * Lg ^ Cg) ^ (eq M₀) :=
          pow_le_pow_left₀ (by linarith [hPh.one_le_γ, K.CX_pos]) (by linarith) _
      _ = 2 ^ (eq M₀) * Lg ^ (Cg * (eq M₀ : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast (Lg ^ Cg), ← Real.rpow_mul hLgpos.le]
  have hLtot : Lg ^ C₀ * Lg ^ C₀ * Lg ^ (Cg * (eq M₀ : ℝ)) ≤ Lg ^ C := by
    rw [← Real.rpow_add hLgpos, ← Real.rpow_add hLgpos]
    apply Real.rpow_le_rpow_of_exponent_le hlog
    have := le_abs_self C₀; have := le_abs_self Cg; have := abs_nonneg Cg
    have : Cg * (eq M₀ : ℝ) ≤ (eq M₀ : ℝ) * |Cg| := by nlinarith
    rw [hCdef]; linarith
  have hlamE : (p.N ^ (2 * p.β)) ^ m = Layer.lamPow p m := by
    unfold Layer.lamPow
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  rw [hlamE]
  have harith := row_O13_aux_arith (B.nu κ p.N) p.N Lg (envScale p R j t) (Layer.lamPow p m) Lb j
    (Cq M₀ * KQ) C₀ Cg (p.gammaStar + K.CX) A0 C l (B.sigma κ) (p.N ^ (-1 + p.β))
    (eq M₀) hNpos hlog hνpos.le (henv j) hlam.le hl1 (mul_nonneg (hCq0 M₀) hKQ0) (by positivity)
      (by positivity)
    (Real.rpow_nonneg hNpos.le _) (by linarith [hPh.one_le_γ, K.CX_pos]) hσ0
    hνσ hγCX hA0 hAC hC0 hLtot
  refine le_trans (le_of_eq ?_) harith
  simp only []
  ring

/-- The zero function satisfies every banded derivative bound. -/
private theorem row_O14_aux_zeroG (ℓ' lam A : ℝ) (k : ℕ) (hA : 0 ≤ A) (hlam : 0 ≤ lam) :
    (ContDiff ℝ ∞ (fun _ : R2 ↦ (0 : ℝ)) ∧ tsupport (fun _ : R2 ↦ (0 : ℝ)) ⊆
      Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ k → ∀ y, |iteratedPartialDeriv u (fun _ : R2 ↦ (0 : ℝ)) y| ≤
        A * lam ^ u.length) := by
  refine ⟨contDiff_const, ?_, fun u _ y ↦ ?_⟩
  · have : tsupport (fun _ : R2 ↦ (0 : ℝ)) = ∅ := by norm_num
    rw [this]; exact Set.empty_subset _
  · rw [Analysis.iterPartial_zero u]; simp only [abs_zero]; positivity

/-- Banded derivative bounds `A λ ^ |u|` add for sums of functions supported in the ball of radius
`ℓ'`. -/
private theorem row_O14_aux_addG {ℓ' lam A A' : ℝ} {k : ℕ} {f g : R2 → ℝ}
    (hf : (ContDiff ℝ ∞ f ∧ tsupport f ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ k → ∀ y, |iteratedPartialDeriv u f y| ≤ A * lam ^ u.length))
    (hg : (ContDiff ℝ ∞ g ∧ tsupport g ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ k → ∀ y, |iteratedPartialDeriv u g y| ≤ A' * lam ^ u.length)) :
    (ContDiff ℝ ∞ (fun x ↦ f x + g x) ∧ tsupport (fun x ↦ f x + g x) ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ k → ∀ y, |iteratedPartialDeriv u (fun x ↦ f x + g x) y| ≤
        (A + A') * lam ^ u.length) := by
  refine ⟨hf.1.add hg.1, ?_, fun u hu y ↦ ?_⟩
  · have hsub : Function.support (fun x ↦ f x + g x) ⊆ tsupport f ∪ tsupport g := fun x hx ↦ by
      by_contra h
      simp only [Set.mem_union, not_or] at h
      have h1 : f x = 0 := image_eq_zero_of_notMem_tsupport h.1
      have h2 : g x = 0 := image_eq_zero_of_notMem_tsupport h.2
      exact hx (by simp [h1, h2])
    exact (closure_minimal hsub ((isClosed_tsupport _).union (isClosed_tsupport _))).trans
      (Set.union_subset hf.2.1 hg.2.1)
  · have hfn : ContDiff ℝ (u.length : ℕ∞) f := hf.1.of_le (by exact_mod_cast le_top)
    have hgn : ContDiff ℝ (u.length : ℕ∞) g := hg.1.of_le (by exact_mod_cast le_top)
    rw [Analysis.iterPartial_add hfn hgn u le_rfl]
    have h1 := hf.2.2 u hu y
    have h2 := hg.2.2 u hu y
    calc |iteratedPartialDeriv u f y + iteratedPartialDeriv u g y|
        ≤ |iteratedPartialDeriv u f y| + |iteratedPartialDeriv u g y| := abs_add_le _ _
      _ ≤ A * lam ^ u.length + A' * lam ^ u.length := add_le_add h1 h2
      _ = (A + A') * lam ^ u.length := by ring

/-- Banded derivative bounds survive multiplication by a constant of size at most 1. -/
private theorem row_O14_aux_smulG {ℓ' lam A : ℝ} {k : ℕ} {f : R2 → ℝ} (c : ℝ) (hc : |c| ≤ 1)
    (hf : (ContDiff ℝ ∞ f ∧ tsupport f ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ k → ∀ y, |iteratedPartialDeriv u f y| ≤ A * lam ^ u.length)) :
    (ContDiff ℝ ∞ (fun x ↦ c * f x) ∧ tsupport (fun x ↦ c * f x) ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ k → ∀ y, |iteratedPartialDeriv u (fun x ↦ c * f x) y| ≤
        A * lam ^ u.length) := by
  refine ⟨contDiff_const.mul hf.1, ?_, fun u hu y ↦ ?_⟩
  · have hsub : Function.support (fun x ↦ c * f x) ⊆ Function.support f := fun x hx h0 ↦
      hx (by simp only [h0, mul_zero])
    exact (closure_mono hsub).trans hf.2.1
  · rw [Analysis.iterPartial_const_mul c f u]
    have h1 := hf.2.2 u hu y
    calc |c * iteratedPartialDeriv u f y| = |c| * |iteratedPartialDeriv u f y| := abs_mul _ _
      _ ≤ 1 * (A * lam ^ u.length) := mul_le_mul hc h1 (abs_nonneg _) zero_le_one
      _ = A * lam ^ u.length := one_mul _

/-- Banded derivative bounds for a finite sum, with the bound multiplied by the number of terms. -/
private theorem row_O14_aux_sumG {ℓ' lam A : ℝ} {k : ℕ} (hlam : 0 ≤ lam) (F : ℕ → R2 → ℝ) :
    ∀ n : ℕ, (∀ i < n, (ContDiff ℝ ∞ (F i) ∧ tsupport (F i) ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ k → ∀ y, |iteratedPartialDeriv u (F i) y| ≤
        A * lam ^ u.length)) →
      (ContDiff ℝ ∞ (fun x ↦ ∑ i ∈ Finset.range n, F i x) ∧
        tsupport (fun x ↦ ∑ i ∈ Finset.range n, F i x) ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ k →
      ∀ y, |iteratedPartialDeriv u (fun x ↦ ∑ i ∈ Finset.range n, F i x) y| ≤
      ((n : ℝ) * A) * lam ^ u.length) := by
  intro n
  induction n with
  | zero =>
      intro _
      have hz := row_O14_aux_zeroG ℓ' lam (((0 : ℕ) : ℝ) * A) k (by simp) hlam
      have hfun : (fun x : R2 ↦ ∑ i ∈ Finset.range 0, F i x) = fun _ ↦ (0 : ℝ) := by funext _; simp
      rw [hfun]; exact hz
  | succ n ih =>
      intro hF
      have hprev := ih fun i hi ↦ hF i (Nat.lt_succ_of_lt hi)
      have hlast := hF n (Nat.lt_succ_self n)
      have hsum := row_O14_aux_addG hprev hlast
      have hfun : (fun x ↦ ∑ i ∈ Finset.range (n + 1), F i x) =
          fun x ↦ (∑ i ∈ Finset.range n, F i x) + F n x := by
        funext x; rw [Finset.sum_range_succ]
      rw [hfun]
      refine ⟨hsum.1, hsum.2.1, fun u hu y ↦ ?_⟩
      have h := hsum.2.2 u hu y
      have hc : ((n : ℝ) * A + A) = (((n + 1 : ℕ) : ℝ) * A) := by push_cast; ring
      rw [← hc]; exact h

/-- Banded derivative bounds for a product, with constant `2 ^ k A Bc`. -/
private theorem row_O14_aux_prodG {ℓ' lam A Bc : ℝ} {k : ℕ} {g h : R2 → ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ Bc)
    (hlam : 1 ≤ lam)
    (hg : (ContDiff ℝ ∞ g ∧ tsupport g ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ k → ∀ y, |iteratedPartialDeriv u g y| ≤ A * lam ^ u.length))
    (hh : ContDiff ℝ ∞ h)
    (hhb : ∀ v : List (Fin 2), v.length ≤ k → ∀ y ∈ Metric.ball (0 : R2) ℓ',
      |iteratedPartialDeriv v h y| ≤ Bc * lam ^ v.length) :
    (ContDiff ℝ ∞ (fun x ↦ g x * h x) ∧ tsupport (fun x ↦ g x * h x) ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ k → ∀ y, |iteratedPartialDeriv u (fun x ↦ g x * h x) y| ≤
        (2 ^ k * A * Bc) * lam ^ u.length) := by
  have hsupp : tsupport (fun x ↦ g x * h x) ⊆ Metric.ball (0 : R2) ℓ' := by
    have hsub : Function.support (fun x ↦ g x * h x) ⊆ Function.support g := fun x hx h0 ↦
      hx (by simp only [h0, zero_mul])
    exact (closure_mono hsub).trans hg.2.1
  refine ⟨hg.1.mul hh, hsupp, fun u hu y ↦ ?_⟩
  by_cases hy : y ∈ Metric.ball (0 : R2) ℓ'
  · have hgn : ContDiff ℝ (u.length : ℕ∞) g := hg.1.of_le (by exact_mod_cast le_top)
    have hhn : ContDiff ℝ (u.length : ℕ∞) h := hh.of_le (by exact_mod_cast le_top)
    have key := Analysis.abs_iteratedPartialDeriv_mul_le_of_prod (Metric.ball (0 : R2) ℓ') u g h
        (A * Bc * lam ^ u.length) hgn hhn
      (fun u' v' huv x hx ↦ by
        have h1 := hg.2.2 u' (by omega) x
        have h2 := hhb v' (by omega) x hx
        calc |iteratedPartialDeriv u' g x| * |iteratedPartialDeriv v' h x|
            ≤ (A * lam ^ u'.length) * (Bc * lam ^ v'.length) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = A * Bc * lam ^ (u'.length + v'.length) := by rw [pow_add]; ring
          _ ≤ A * Bc * lam ^ u.length :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam huv) (by positivity)) y hy
    calc |iteratedPartialDeriv u (fun x ↦ g x * h x) y| ≤
          2 ^ u.length * (A * Bc * lam ^ u.length) := key
      _ ≤ 2 ^ k * (A * Bc * lam ^ u.length) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hu) (by positivity)
      _ = (2 ^ k * A * Bc) * lam ^ u.length := by ring
  · have hy' : y ∉ tsupport (iteratedPartialDeriv u (fun x ↦ g x * h x)) := fun hmem ↦
      hy (hsupp ((tsupport_iteratedPartialDeriv_subset u _) hmem))
    rw [image_eq_zero_of_notMem_tsupport hy', abs_zero]
    positivity

/-- An axial derivative costs one factor `λ` in a banded derivative bound. -/
private theorem row_O14_aux_pdG {ℓ' lam A : ℝ} {k : ℕ} {f : R2 → ℝ}
    (hf : (ContDiff ℝ ∞ f ∧ tsupport f ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ (k + 1) → ∀ y, |iteratedPartialDeriv u f y| ≤
        A * lam ^ u.length)) :
    (ContDiff ℝ ∞ (pd 0 f) ∧ tsupport (pd 0 f) ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ k → ∀ y, |iteratedPartialDeriv u (pd 0 f) y| ≤
        (A * lam) * lam ^ u.length) := by
  have hpd : pd 0 f = iteratedPartialDeriv [0] f := rfl
  rw [hpd]
  refine ⟨contDiff_top_iteratedPartialDeriv hf.1 [0],
      (tsupport_iteratedPartialDeriv_subset [0] _).trans hf.2.1,
    fun u hu y ↦ ?_⟩
  have h := hf.2.2 (u ++ [0]) (by simp; omega) y
  rw [Analysis.iterPartial_append] at h
  calc |iteratedPartialDeriv u (iteratedPartialDeriv [0] f) y| ≤ A * lam ^ (u ++ [0]).length := h
    _ = (A * lam) * lam ^ u.length := by
      rw [List.length_append, List.length_singleton, pow_succ]; ring

/-- A banded derivative bound gives the `C^k` bound `A λ ^ k`. -/
private theorem row_O14_aux_cnormG {lam A : ℝ} {k : ℕ} {f : R2 → ℝ} (hA : 0 ≤ A) (hlam : 1 ≤ lam)
    (hb : ∀ u : List (Fin 2), u.length ≤ k →
      ∀ y, |iteratedPartialDeriv u f y| ≤ A * lam ^ u.length) :
    Analysis.cnorm k f ≤ ENNReal.ofReal (A * lam ^ k) :=
  Analysis.cnorm_le_of_forall_le fun w hw x ↦
    (hb w hw x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam hw) hA)

/-- Banded derivative bounds pass from an envelope to its coefficient. -/
private theorem row_O14_aux_coefG (P : Analysis.Pres) (l : ℕ) (s : Fin 2) (t : ℝ)
    {ℓ' lam A : ℝ} {k : ℕ}
    (hA : 0 ≤ A) (hlam : 0 ≤ lam)
    (h : (ContDiff ℝ ∞ (P.g l s t) ∧ tsupport (P.g l s t) ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ k → ∀ y, |iteratedPartialDeriv u (P.g l s t) y| ≤
        A * lam ^ u.length)) :
    (ContDiff ℝ ∞ (P.coef l s t) ∧ tsupport (P.coef l s t) ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ k → ∀ y, |iteratedPartialDeriv u (P.coef l s t) y| ≤
        A * lam ^ u.length) := by
  by_cases hl : l ≤ P.L
  · have e : P.coef l s t = P.g l s t := by funext x; simp [Analysis.Pres.coef, hl]
    rw [e]; exact h
  · have e : P.coef l s t = fun _ ↦ (0 : ℝ) := by funext x; simp [Analysis.Pres.coef, hl]
    rw [e]; exact row_O14_aux_zeroG ℓ' lam A k hA hlam

/-- Banded derivative bounds for the envelopes of a product of presentations. -/
private theorem row_O14_aux_mulG (P Q : Analysis.Pres) (t : ℝ) {ℓ' lam A Bq : ℝ}
    {k : ℕ} (hA : 0 ≤ A)
    (hB : 0 ≤ Bq) (hlam : 1 ≤ lam)
    (hP : ∀ (l : ℕ) (a : Fin 2),
      (ContDiff ℝ ∞ (P.g l a t) ∧ tsupport (P.g l a t) ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ k → ∀ y, |iteratedPartialDeriv u (P.g l a t) y| ≤
        A * lam ^ u.length))
    (hQ : ∀ (l : ℕ) (b : Fin 2),
      (ContDiff ℝ ∞ (Q.g l b t) ∧ tsupport (Q.g l b t) ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ k → ∀ y, |iteratedPartialDeriv u (Q.g l b t) y| ≤
        Bq * lam ^ u.length)) :
    ∀ (l : ℕ) (s : Fin 2),
      (ContDiff ℝ ∞ ((Analysis.Pres.mul P Q).g l s t) ∧ tsupport ((Analysis.Pres.mul P Q).g l s t) ⊆
        Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ k →
      ∀ y, |iteratedPartialDeriv u ((Analysis.Pres.mul P Q).g l s t) y| ≤
      (((P.L : ℝ) + 1) * ((Q.L : ℝ) + 1) * (2 * (2 ^ k * A * Bq))) * lam ^ u.length) := by
  intro l s
  have hlam0 : 0 ≤ lam := zero_le_one.trans hlam
  have hQb : ∀ (l₂ : ℕ) (b : Fin 2), ∀ v : List (Fin 2), v.length ≤ k →
      ∀ y ∈ Metric.ball (0 : R2) ℓ',
      |iteratedPartialDeriv v (Q.g l₂ b t) y| ≤ Bq * lam ^ v.length := fun l₂ b v hv y _ ↦
          (hQ l₂ b).2.2 v hv y
  have hprod : ∀ (l₁ l₂ : ℕ) (a b : Fin 2),
      (ContDiff ℝ ∞ (fun x ↦ P.g l₁ a t x * Q.g l₂ b t x) ∧
        tsupport (fun x ↦ P.g l₁ a t x * Q.g l₂ b t x) ⊆ Metric.ball (0 : R2) ℓ' ∧
        ∀ u : List (Fin 2), u.length ≤ k → ∀ y,
          |iteratedPartialDeriv u (fun x ↦ P.g l₁ a t x * Q.g l₂ b t x) y| ≤
              (2 ^ k * A * Bq) * lam ^ u.length) :=
    fun l₁ l₂ a b ↦ row_O14_aux_prodG hA hB hlam (hP l₁ a) (hQ l₂ b).1 (hQb l₂ b)
  obtain ⟨α, hα⟩ : ∃ α : ℕ → ℕ → ℝ, α = fun l₁ l₂ ↦
      (if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) +
        (if ((l₁ : ℤ) - l₂).natAbs = l then ((((l₁ : ℤ) - l₂).sign : ℤ) : ℝ) / 2 else 0) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ → ℝ, β = fun l₁ l₂ ↦
      (if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) -
        (if ((l₁ : ℤ) - l₂).natAbs = l then ((((l₁ : ℤ) - l₂).sign : ℤ) : ℝ) / 2 else 0) := ⟨_, rfl⟩
  obtain ⟨α', hα'⟩ : ∃ α' : ℕ → ℕ → ℝ, α' = fun l₁ l₂ ↦
      (if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) +
        (if ((l₁ : ℤ) - l₂).natAbs = l then (1 : ℝ) / 2 else 0) := ⟨_, rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ β' : ℕ → ℕ → ℝ, β' = fun l₁ l₂ ↦
      -((if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) -
        (if ((l₁ : ℤ) - l₂).natAbs = l then (1 : ℝ) / 2 else 0)) := ⟨_, rfl⟩
  have hwα : ∀ l₁ l₂, |α l₁ l₂| ≤ 1 ∧ |β l₁ l₂| ≤ 1 := by
    intro l₁ l₂
    have h := Layer.abs_product_to_sum_weights_le (l₁ + l₂ = l) (((l₁ : ℤ) - l₂).natAbs = l) _
      (Layer.abs_int_sign_le_one ((l₁ : ℤ) - l₂))
    rw [hα, hβ]; exact h
  have hwα' : ∀ l₁ l₂, |α' l₁ l₂| ≤ 1 ∧ |β' l₁ l₂| ≤ 1 := by
    intro l₁ l₂
    have h := Layer.abs_product_to_sum_weights_le (l₁ + l₂ = l)
        (((l₁ : ℤ) - l₂).natAbs = l) (1 : ℝ)
      (by norm_num)
    rw [hα', hβ']
    refine ⟨by simpa using h.1, ?_⟩
    rw [abs_neg]; simpa using h.2
  obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  · have hfun : (Analysis.Pres.mul P Q).g l 0 t = fun x ↦ ∑ l₁ ∈ Finset.range (P.L + 1),
        ∑ l₂ ∈ Finset.range (Q.L + 1),
        (α l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 1 t x) + β l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 0 t x)) := by
      funext x
      simp only [Analysis.Pres.mul, Fin.isValue, ↓reduceIte]
      refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
      rw [hα, hβ]
      beta_reduce
      split_ifs <;> ring
    have hTb : ∀ l₁ l₂,
        (ContDiff ℝ ∞ (fun x ↦ α l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 1 t x) +
          β l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 0 t x)) ∧
          tsupport (fun x ↦ α l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 1 t x) +
            β l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 0 t x)) ⊆
            Metric.ball (0 : R2) ℓ' ∧
          ∀ u : List (Fin 2), u.length ≤ k → ∀ y,
            |iteratedPartialDeriv u (fun x ↦ α l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 1 t x) +
              β l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 0 t x)) y| ≤
                (2 * (2 ^ k * A * Bq)) * lam ^ u.length) := by
      intro l₁ l₂
      have h1 := row_O14_aux_smulG (α l₁ l₂) (hwα l₁ l₂).1 (hprod l₁ l₂ 0 1)
      have h2 := row_O14_aux_smulG (β l₁ l₂) (hwα l₁ l₂).2 (hprod l₁ l₂ 1 0)
      have h12 := row_O14_aux_addG h1 h2
      have e : (2 ^ k * A * Bq + 2 ^ k * A * Bq) = 2 * (2 ^ k * A * Bq) := by ring
      rw [e] at h12
      exact h12
    have hinner : ∀ l₁, l₁ < P.L + 1 →
        (ContDiff ℝ ∞ (fun x ↦ ∑ l₂ ∈ Finset.range (Q.L + 1),
            (α l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 1 t x) + β l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 0 t x))) ∧
          tsupport (fun x ↦ ∑ l₂ ∈ Finset.range (Q.L + 1),
            (α l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 1 t x) + β l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 0 t x))) ⊆
            Metric.ball (0 : R2) ℓ' ∧
          ∀ u : List (Fin 2), u.length ≤ k → ∀ y,
            |iteratedPartialDeriv u (fun x ↦ ∑ l₂ ∈ Finset.range (Q.L + 1),
              (α l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 1 t x) +
                β l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 0 t x))) y| ≤
              ((((Q.L + 1 : ℕ) : ℝ)) * (2 * (2 ^ k * A * Bq))) * lam ^ u.length) :=
      fun l₁ _ ↦ row_O14_aux_sumG hlam0 (fun l₂ x ↦
        α l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 1 t x) + β l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 0 t x)) (Q.L + 1)
        (fun l₂ _ ↦ hTb l₁ l₂)
    have houter := row_O14_aux_sumG hlam0 (fun l₁ x ↦ ∑ l₂ ∈ Finset.range (Q.L + 1),
        (α l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 1 t x) + β l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 0 t x)))
          (P.L + 1) hinner
    rw [hfun]
    refine ⟨houter.1, houter.2.1, fun u hu y ↦ (houter.2.2 u hu y).trans (le_of_eq ?_)⟩
    push_cast; ring
  · have hfun : (Analysis.Pres.mul P Q).g l 1 t = fun x ↦ ∑ l₁ ∈ Finset.range (P.L + 1),
        ∑ l₂ ∈ Finset.range (Q.L + 1),
        (α' l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 1 t x) + β' l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 0 t x)) := by
      funext x
      simp only [Analysis.Pres.mul, Fin.isValue, show ((1 : Fin 2) = 0) ↔
          False by decide, ↓reduceIte]
      refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
      rw [hα', hβ']
      beta_reduce
      split_ifs <;> ring
    have hTb : ∀ l₁ l₂,
        (ContDiff ℝ ∞ (fun x ↦ α' l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 1 t x) +
          β' l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 0 t x)) ∧
          tsupport (fun x ↦ α' l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 1 t x) +
            β' l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 0 t x)) ⊆
            Metric.ball (0 : R2) ℓ' ∧
          ∀ u : List (Fin 2), u.length ≤ k → ∀ y,
            |iteratedPartialDeriv u (fun x ↦ α' l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 1 t x) +
              β' l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 0 t x)) y| ≤
                (2 * (2 ^ k * A * Bq)) * lam ^ u.length) := by
      intro l₁ l₂
      have h1 := row_O14_aux_smulG (α' l₁ l₂) (hwα' l₁ l₂).1 (hprod l₁ l₂ 1 1)
      have h2 := row_O14_aux_smulG (β' l₁ l₂) (hwα' l₁ l₂).2 (hprod l₁ l₂ 0 0)
      have h12 := row_O14_aux_addG h1 h2
      have e : (2 ^ k * A * Bq + 2 ^ k * A * Bq) = 2 * (2 ^ k * A * Bq) := by ring
      rw [e] at h12
      exact h12
    have hinner : ∀ l₁, l₁ < P.L + 1 →
        (ContDiff ℝ ∞ (fun x ↦ ∑ l₂ ∈ Finset.range (Q.L + 1),
            (α' l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 1 t x) + β' l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 0 t x))) ∧
          tsupport (fun x ↦ ∑ l₂ ∈ Finset.range (Q.L + 1),
            (α' l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 1 t x) + β' l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 0 t x))) ⊆
            Metric.ball (0 : R2) ℓ' ∧
          ∀ u : List (Fin 2), u.length ≤ k → ∀ y,
            |iteratedPartialDeriv u (fun x ↦ ∑ l₂ ∈ Finset.range (Q.L + 1),
              (α' l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 1 t x) +
                β' l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 0 t x))) y| ≤
              ((((Q.L + 1 : ℕ) : ℝ)) * (2 * (2 ^ k * A * Bq))) * lam ^ u.length) :=
      fun l₁ _ ↦ row_O14_aux_sumG hlam0 (fun l₂ x ↦
        α' l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 1 t x) +
                β' l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 0 t x)) (Q.L + 1)
        (fun l₂ _ ↦ hTb l₁ l₂)
    have houter := row_O14_aux_sumG hlam0 (fun l₁ x ↦ ∑ l₂ ∈ Finset.range (Q.L + 1),
        (α' l₁ l₂ * (P.g l₁ 1 t x * Q.g l₂ 1 t x) + β' l₁ l₂ * (P.g l₁ 0 t x * Q.g l₂ 0 t x)))
          (P.L + 1) hinner
    rw [hfun]
    refine ⟨houter.1, houter.2.1, fun u hu y ↦ (houter.2.2 u hu y).trans (le_of_eq ?_)⟩
    push_cast; ring

/-- The Taylor polynomial of `1 / r³` at an admissible node is smooth with derivatives up to order
`m` bounded on the unit ball uniformly over nodes. -/
private theorem row_O14_aux_jetG (g : RingGeom) (M m : ℕ) : ∃ Jr : ℝ, 0 ≤ Jr ∧
    ∀ (B : NodeBackground g) (t : ℝ), g.NodeOK (B.xc t) →
    ContDiff ℝ ∞ (B.PMinvR3 M t) ∧
    ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) 1,
      |iteratedPartialDeriv v (B.PMinvR3 M t) y| ≤ Jr := by
  obtain ⟨Bq, hBq, hrad⟩ := rad_pow_inv_contDiffOn_and_cnormOn_le g 3 M
  obtain ⟨CT, hCT, hT⟩ := Evolution.cnormOn_taylorTrunc_le M m 1
  refine ⟨CT * Bq, by positivity, fun B t hok ↦ ?_⟩
  obtain ⟨-, -, hfb⟩ := hrad B t hok
  have h0S : (0 : R2) ∈ Metric.ball (0 : R2) (min 1 (g.r₀ / 16)) :=
    Metric.mem_ball_self (lt_min one_pos (by linarith [g.r₀_pos]))
  have hjets : ∀ a b : ℕ, a + b ≤ M →
      |Analysis.mixedPartial a b (fun x ↦ (B.rad t x ^ 3)⁻¹) 0| ≤ Bq :=
    fun a b hab ↦ Evolution.abs_iterPartial_le_of_cnormOn hBq hfb _ (by simp; omega) 0 h0S
  have hTm := hT (fun x ↦ (B.rad t x ^ 3)⁻¹) Bq hBq hjets
  have e : B.PMinvR3 M t = Analysis.taylorTrunc M (fun x ↦ (B.rad t x ^ 3)⁻¹) := rfl
  rw [e]
  refine ⟨?_, fun v hv y hy ↦ Evolution.abs_iterPartial_le_of_cnormOn (by positivity) hTm v hv y hy⟩
  rw [Analysis.taylorTrunc_eq_sum_monom]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ Analysis.const_mul_monom_contDiff _ _ _

/-- Any larger constant also gives banded derivative bounds. -/
private theorem row_O14_aux_monoG {ℓ' lam A A' : ℝ} {k : ℕ} {f : R2 → ℝ} (hAA' : A ≤ A')
    (hlam : 0 ≤ lam)
    (hf : (ContDiff ℝ ∞ f ∧ tsupport f ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ k → ∀ y, |iteratedPartialDeriv u f y| ≤ A * lam ^ u.length)) :
    (ContDiff ℝ ∞ f ∧ tsupport f ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ k → ∀ y, |iteratedPartialDeriv u f y| ≤ A' * lam ^ u.length) :=
  ⟨hf.1, hf.2.1, fun u hu y ↦
    (hf.2.2 u hu y).trans (mul_le_mul_of_nonneg_right hAA' (pow_nonneg hlam _))⟩

/-- `c ∂_z X` has derivatives at most `|c| (2 γ + CX) λ ^ |v|` on the ball of radius `2 ℓ'`. -/
private theorem row_O14_aux_XT (rg : RingGeom) (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (hX : PhaseRegimeRing rg X M γ CX ℓ') (c lam : ℝ) (hlam : 1 ≤ lam) :
    ContDiff ℝ ∞ (fun x ↦ c * pd 0 X x) ∧
    ∀ v : List (Fin 2), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦ c * pd 0 X x) y| ≤ |c| * (2 * γ + CX) * lam ^ v.length := by
  obtain ⟨hXs, hXb⟩ := abs_iteratedPartialDeriv_phase_le_ring rg X M γ CX ℓ' hX
  refine ⟨contDiff_const.mul (contDiff_top_iteratedPartialDeriv hXs [0]), fun v y hy ↦ ?_⟩
  have h1 : iteratedPartialDeriv v (fun x ↦ c * pd 0 X x) y =
      c * iteratedPartialDeriv (v ++ [0]) X y := by
    rw [show (fun x ↦ c * pd 0 X x) = fun x ↦ c * iteratedPartialDeriv [0] X x from rfl,
      Analysis.iterPartial_const_mul, ← Analysis.iterPartial_append]
  rw [h1, abs_mul]
  have h2 := hXb (v ++ [0]) (by simp) y hy
  have h3 : (1 : ℝ) ≤ lam ^ v.length := one_le_pow₀ hlam
  have hK : 0 ≤ 2 * γ + CX := by linarith [hX.one_le_γ, hX.CX_pos]
  calc |c| * |iteratedPartialDeriv (v ++ [0]) X y| ≤
        |c| * (2 * γ + CX) := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
    _ = |c| * (2 * γ + CX) * 1 := (mul_one _).symm
    _ ≤ |c| * (2 * γ + CX) * lam ^ v.length := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The piece family at stage `j` agrees with the pieces up to `j`. -/
theorem row_O14_aux_fam (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ} {rg : RingGeom}
    {B : NodeBackground rg}
    (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) :
    ∀ j i, i ≤ j → pieceFam Pr p R Nprev j i = piece Pr p R Nprev i := by
  intro j
  induction j with
  | zero => intro i hi; obtain rfl := Nat.le_zero.mp hi; rfl
  | succ j ih =>
      intro i hi
      rcases Nat.lt_or_eq_of_le hi with h | h
      · have h' : i ≤ j := Nat.lt_succ_iff.mp h
        simp only [pieceFam, ite_eq_left h', ih i h']
      · subst h; rfl

/-- The sum of the first `n` pieces has at most `2 ^ n` swirl modes. -/
private theorem row_O14_aux_sumBand (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ}
    {rg : RingGeom}
    {B : NodeBackground rg}
    (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (j : ℕ) :
    ∀ n ≤ j, (sumTo (pieceFam Pr p R Nprev j) n).th.L ≤ 2 ^ n := by
  intro n
  induction n with
  | zero => intro _; exact Nat.zero_le _
  | succ n ih =>
      intro hn
      change max (Layer.Pres2.sum (fun i ↦ pieceFam Pr p R Nprev j (i + 1)) n).th.L
          (pieceFam Pr p R Nprev j (n + 1)).th.L ≤ 2 ^ (n + 1)
      have h1 : (Layer.Pres2.sum (fun i ↦ pieceFam Pr p R Nprev j (i + 1)) n).th.L ≤ 2 ^ n :=
        ih (Nat.le_of_succ_le hn)
      have h2 : (pieceFam Pr p R Nprev j (n + 1)).th.L ≤ 2 ^ (n + 1) := by
        rw [row_O14_aux_fam Pr p R Nprev j (n + 1) hn]
        exact (piece_bands_ring Pr p R Nprev (n + 1) (Nat.succ_le_succ (Nat.zero_le _))).1
      exact max_le (h1.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))) h2

/-- Absorbing the constants of row O14 into `ν l C (log N) ^ C σ envScale λ ^ m θ`. -/
private theorem row_O14_aux_arith (m j : ℕ) (Jr C C₀ Cg Lg P κ N lp lam γ CX g1 gj ν σ th : ℝ)
    (hJr : 0 ≤ Jr)
    (hC1 : 2 ^ m * 2 ^ (m + 1) * 2 * 64 * 4 * 2 ^ m * ((2 : ℝ) ^ j + 1) ^ 2 *
      (2 * (j : ℝ)) * Jr * C₀ ^ 2 ≤ C)
    (hC2 : 2 * |C₀| + 2 * |Cg| ≤ C)
    (hLg : 1 ≤ Lg) (hP : P = Lg ^ Cg) (hP1 : 1 ≤ P) (hκ : P⁻¹ ≤ κ) (hνσ : ν * σ = N * κ)
    (hN : 1 ≤ N) (hlp : 1 ≤ lp) (hlamN : lam ≤ N) (hlam0 : 0 ≤ lam)
    (hγ1 : 1 ≤ γ) (hγ : γ ≤ P) (hCX0 : 0 < CX) (hCX : CX ≤ P)
    (hg1 : g1 ≤ 64 * th) (hth : 0 < th) (hgj : 0 ≤ gj) :
    2 ^ m *
      ((((2 : ℝ) ^ j + 1) ^ 2 *
        (2 * (2 ^ (m + 1) * ((|C₀| * Lg ^ C₀) * gj) * (2 * (j : ℝ) * ((|C₀| * Lg ^ C₀) * g1))))) *
      lam +
        2 ^ m * (((2 : ℝ) ^ j + 1) ^ 2 *
          (2 * (2 ^ (m + 1) * ((|C₀| * Lg ^ C₀) * gj) * (2 * (j : ℝ) * ((|C₀| * Lg ^ C₀) * g1))))) *
          (|N * lp| * (2 * γ + CX))) * Jr * lam ^ m ≤
      ν * lp * (C * Lg ^ C * σ * gj * lam ^ m * th) := by
  have hLg0 : 0 < Lg := by linarith
  have hP0 : 0 < P := by linarith
  have hc0 : 0 ≤ |C₀| * Lg ^ C₀ := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hLg0.le _)
  set c0 : ℝ := |C₀| * Lg ^ C₀
  set K₀ : ℝ := 2 ^ m * 2 ^ (m + 1) * 2 * 64 * 4 * 2 ^ m * ((2 : ℝ) ^ j + 1) ^ 2 *
      (2 * (j : ℝ)) * Jr with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hC0 : 0 ≤ C := le_trans (by positivity) hC2
  have hNlp : 0 ≤ N * lp := by positivity
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hinner : lam + 2 ^ m * (N * lp * (2 * γ + CX)) ≤ N * lp * (4 * 2 ^ m * P) := by
    have h1 : lam ≤ N * lp := hlamN.trans (le_mul_of_one_le_right (by linarith) hlp)
    have h2 : N * lp ≤ N * lp * (2 ^ m * P) :=
      le_mul_of_one_le_right hNlp (one_le_mul_of_one_le_of_one_le h2m hP1)
    have h3 : 2 * γ + CX ≤ 3 * P := by linarith
    have h4 : 2 ^ m * (N * lp * (2 * γ + CX)) ≤ 2 ^ m * (N * lp * (3 * P)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hNlp) (by positivity)
    nlinarith
  have hBW : ((2 : ℝ) ^ j + 1) ^ 2 * (2 * (2 ^ (m + 1) * (c0 * gj) * (2 * (j : ℝ) * (c0 * g1)))) ≤
      ((2 : ℝ) ^ j + 1) ^ 2 * 2 * 2 ^ (m + 1) * (2 * (j : ℝ)) * c0 ^ 2 * gj * (64 * th) := by
    have e : ((2 : ℝ) ^ j + 1) ^ 2 * (2 * (2 ^ (m + 1) * (c0 * gj) * (2 * (j : ℝ) * (c0 * g1)))) =
        (((2 : ℝ) ^ j + 1) ^ 2 * 2 * 2 ^ (m + 1) * (2 * (j : ℝ)) * c0 ^ 2 * gj) * g1 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hg1 (by positivity)
  have hE : c0 ^ 2 * P ^ 2 ≤ C₀ ^ 2 * Lg ^ C := by
    have e1 : c0 ^ 2 * P ^ 2 = C₀ ^ 2 * (Lg ^ C₀ * Lg ^ C₀ * (Lg ^ Cg * Lg ^ Cg)) := by grind
    have e2 : Lg ^ C₀ * Lg ^ C₀ * (Lg ^ Cg * Lg ^ Cg) = Lg ^ (C₀ + C₀ + (Cg + Cg)) := by cas
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_le hLg
    linarith [le_abs_self C₀, le_abs_self Cg]
  have hkey : K₀ * c0 ^ 2 * P ≤ P⁻¹ * (C * Lg ^ C) := by
    have hPne : P ≠ 0 := hP0.ne'
    have e : K₀ * c0 ^ 2 * P = P⁻¹ * (K₀ * (c0 ^ 2 * P ^ 2)) := by grind
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hP0.le)
    calc K₀ * (c0 ^ 2 * P ^ 2) ≤ K₀ * (C₀ ^ 2 * Lg ^ C) := mul_le_mul_of_nonneg_left hE hK₀0
      _ = (K₀ * C₀ ^ 2) * Lg ^ C := by ring
      _ ≤ C * Lg ^ C := mul_le_mul_of_nonneg_right (by rw [hK₀]; exact hC1)
          (Real.rpow_nonneg hLg0.le _)
  have hCL0 : 0 ≤ C * Lg ^ C := mul_nonneg hC0 (Real.rpow_nonneg hLg0.le _)
  rw [abs_of_nonneg hNlp]
  calc 2 ^ m * ((((2 : ℝ) ^ j + 1) ^ 2 *
      (2 * (2 ^ (m + 1) * (c0 * gj) * (2 * (j : ℝ) * (c0 * g1))))) * lam +
        2 ^ m * (((2 : ℝ) ^ j + 1) ^ 2 *
          (2 * (2 ^ (m + 1) * (c0 * gj) * (2 * (j : ℝ) * (c0 * g1))))) *
          (N * lp * (2 * γ + CX))) * Jr * lam ^ m
      = 2 ^ m * Jr * lam ^ m *
          ((((2 : ℝ) ^ j + 1) ^ 2 * (2 * (2 ^ (m + 1) * (c0 * gj) * (2 * (j : ℝ) * (c0 * g1))))) *
            (lam + 2 ^ m * (N * lp * (2 * γ + CX)))) := by ring
    _ ≤ 2 ^ m * Jr * lam ^ m *
          ((((2 : ℝ) ^ j + 1) ^ 2 * 2 * 2 ^ (m + 1) * (2 * (j : ℝ)) * c0 ^ 2 * gj * (64 * th)) *
            (N * lp * (4 * 2 ^ m * P))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hBW hinner (by positivity) (by positivity)
    _ = (K₀ * c0 ^ 2 * P) * (N * lp * gj * lam ^ m * th) := by rw [hK₀]; ring
    _ ≤ (P⁻¹ * (C * Lg ^ C)) * (N * lp * gj * lam ^ m * th) :=
        mul_le_mul_of_nonneg_right hkey (by positivity)
    _ ≤ (κ * (C * Lg ^ C)) * (N * lp * gj * lam ^ m * th) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ hCL0) (by positivity)
    _ = (N * κ) * (lp * (C * Lg ^ C) * gj * lam ^ m * th) := by ring
    _ = (ν * σ) * (lp * (C * Lg ^ C) * gj * lam ^ m * th) := by rw [hνσ]
    _ = ν * lp * (C * Lg ^ C * σ * gj * lam ^ m * th) := by ring

/-- Row O14 of the vorticity table: under the recipe hypotheses and envelope bounds on the pieces up
to `j` at order `m + 2 M + 3`, past a threshold in `N`, the quadratic torque source of piece `j` is
smooth and row O14 holds with exponent `-1 + β`. -/
theorem row_O14 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞
          ((Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O14).g l q s)) ∧
        RowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s .O14
          (-1 + p.β) := by
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  refine ⟨0, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨Jr, hJr0, hjet⟩ := row_O14_aux_jetG g Mβ m
  set K₀ : ℝ := 2 ^ m * 2 ^ (m + 1) * 2 * 64 * 4 * 2 ^ m * ((2 : ℝ) ^ j + 1) ^ 2 *
      (2 * (j : ℝ)) * Jr with hK₀
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  refine ⟨K₀ * (C₀ ^ 2 + 1) + 2 * |C₀| + 2 * |Cg| + 1, ?_⟩
  intro p hpβ _ κ B R K Nprev hS hA hjM hE t ht
  refine ⟨(src_rows_smooth_ring Pr β Cg p hpβ R K Nprev hS j hj t ht).2 RowOmega.O14, ?_⟩
  intro l' s
  set C : ℝ := K₀ * (C₀ ^ 2 + 1) + 2 * |C₀| + 2 * |Cg| + 1
  have hC1 : K₀ * C₀ ^ 2 ≤ C := by grind
  have hC2 : 2 * |C₀| + 2 * |Cg| ≤ C := by nlinarith
  have hpM : p.M = Mβ := by simp only [Layer.LayerParams.M, hpβ, hMβ]
  have hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg := hS.gauge
  obtain ⟨hNpos, hlog1, hgpos, hgauge1⟩ := Layer.gauge_basic_bounds p hG
  have hlog0 : 0 < Real.log p.N := by linarith
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  obtain ⟨hk0, hk1, hk2⟩ := hG.kappa
  obtain ⟨hA1, hA2⟩ := hG.Aflat
  have hApos : 0 < B.Aflat := by linarith
  have hνσ : B.nu κ p.N * B.sigma κ = p.N * κ := by
    change p.N * Real.sqrt (κ / B.Aflat) * Real.sqrt (κ * B.Aflat) = p.N * κ
    rw [Real.sqrt_div hk0.le, mul_assoc, div_mul_eq_mul_div, ← Real.sqrt_mul hk0.le,
      show κ * (κ * B.Aflat) = (κ * κ) * B.Aflat by ring, Real.sqrt_mul (mul_nonneg hk0.le hk0.le),
      Real.sqrt_mul_self hk0.le, mul_div_assoc, div_self (Real.sqrt_pos.2 hApos).ne', mul_one]
  have hν0 : 0 ≤ B.nu κ p.N := by
    change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hPhase : PhaseRegimeRing g (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) :=
    hS.phase t ht
  have hxc : g.NodeOK (B.xc t) := hS.wf.node_ok t ht
  set ℓ' : ℝ := p.gammaStar * p.ell with hℓ'
  have hℓ'pos : 0 < ℓ' := hPhase.ℓ'_pos
  have hℓ'1 : ℓ' ≤ 1 := hPhase.ℓ'_le.trans (min_le_left _ _)
  have hγ1 : 1 ≤ p.gammaStar := hPhase.one_le_γ
  have hγ0 : 0 < p.gammaStar := by linarith
  have h2γ : 0 ≤ 2 * p.gammaStar + K.CX := by linarith [hPhase.CX_pos]
  have hCX : 0 < K.CX := hPhase.CX_pos
  set lam : ℝ := p.N ^ (2 * p.β) with hlam
  have hlam1 : 1 ≤ lam := Real.one_le_rpow hN1 (by linarith [p.β_pos])
  have hlam0 : 0 ≤ lam := by linarith
  have hlamN : lam ≤ p.N := by
    calc lam = p.N ^ (2 * p.β) := rfl
      _ ≤ p.N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [p.β_le])
      _ = p.N := Real.rpow_one _
  have hlamPow : ∀ i : ℕ, Layer.lamPow p i = lam ^ i := by
    intro i
    change p.N ^ (2 * p.β * (i : ℝ)) = lam ^ i
    rw [hlam, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have hgr0 : 0 ≤ R.growth t := (hA t ht).1
  have henv0 : ∀ i, 0 ≤ envScale p R i t := fun i ↦ by
    unfold envScale; exact mul_nonneg (mul_nonneg hgr0 hth.le) (Real.rpow_nonneg hNpos.le _)
  have henv1 : ∀ i, 1 ≤ i → envScale p R i t ≤ envScale p R 1 t := fun i hi ↦
    (envScale_le_envScale_one_ring p R t hgr0 hN1 i hi).2
  have hΘ : 0 < p.N ^ (-1 + p.β) := Real.rpow_pos_of_pos hNpos _
  have hg1 : envScale p R 1 t ≤ 64 * p.N ^ (-1 + p.β) := by
    have h := (hA t ht).2
    have e : envScale p R 1 t = R.growth t * p.thetaSeed := by unfold envScale; norm_num
    have hθp : 0 ≤ p.thetaPark := hΘ.le
    rw [e]
    exact h.trans (by change _ ≤ 64 * p.thetaPark; linarith)
  set c0 : ℝ := |C₀| * Real.log p.N ^ C₀ with hc0def
  have hc0 : 0 ≤ c0 := by rw [hc0def]; positivity
  have hGBpiece : ∀ i, 1 ≤ i → i ≤ j → ∀ (l : ℕ) (q : Fin 2),
      ContDiff ℝ ∞ ((piece Pr p R Nprev i).th.g l q t) ∧
      tsupport ((piece Pr p R Nprev i).th.g l q t) ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ m + 1 → ∀ y,
        |iteratedPartialDeriv u ((piece Pr p R Nprev i).th.g l q t) y| ≤
            (c0 * envScale p R i t) * lam ^ u.length := by
    intro i hi hij l q
    have hsm := (piece_smooth_ring Pr β Cg p hpβ R K Nprev hS i hi t ht l q).1.1
    obtain ⟨hsupp1, hsupp2⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hS t ht
    refine ⟨hsm, (hsupp1 i hi l q).1.trans hsupp2, fun u hu y ↦ ?_⟩
    have h1 := (hE i hi hij u.length (by omega) t ht l q).1
    simp only [pieces] at h1
    have h2 : Analysis.cnorm u.length ((piece Pr p R Nprev i).th.g l q t) ≤
        ENNReal.ofReal (c0 * envScale p R i t * lam ^ u.length) := by
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hlamPow]
      have h0 : 0 ≤ Real.log p.N ^ C₀ * envScale p R i t * lam ^ u.length := by
        have := henv0 i; positivity
      calc C₀ * Real.log p.N ^ C₀ * envScale p R i t * lam ^ u.length
          = C₀ * (Real.log p.N ^ C₀ * envScale p R i t * lam ^ u.length) := by ring
        _ ≤ |C₀| * (Real.log p.N ^ C₀ * envScale p R i t * lam ^ u.length) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ = c0 * envScale p R i t * lam ^ u.length := by rw [hc0def]; ring
    exact Analysis.abs_iterPartial_le_of_cnorm_le (by have := henv0 i; positivity) h2 u le_rfl y
  set Z := pieceFam Pr p R Nprev j with hZ
  have hZi : ∀ i, i ≤ j → Z i = piece Pr p R Nprev i :=
    fun i hi ↦ row_O14_aux_fam Pr p R Nprev j i hi
  have hGBsum : ∀ n, n ≤ j → ∀ (l : ℕ) (q : Fin 2),
      ContDiff ℝ ∞ ((sumTo Z n).th.g l q t) ∧
      tsupport ((sumTo Z n).th.g l q t) ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ m + 1 → ∀ y,
        |iteratedPartialDeriv u ((sumTo Z n).th.g l q t) y| ≤
            ((n : ℝ) * (c0 * envScale p R 1 t)) * lam ^ u.length := by
    intro n hn l q
    have hfun : (sumTo Z n).th.g l q t = fun x ↦ ∑ i ∈ Finset.range n,
        (Z (i + 1)).th.coef l q t x := by
      funext x; exact (Layer.pres2_sum_coef (fun i ↦ Z (i + 1)) l q t x n).1
    rw [hfun]
    refine row_O14_aux_sumG hlam0 (fun i ↦ (Z (i + 1)).th.coef l q t) n (fun i hi ↦ ?_)
    rw [hZi (i + 1) (by omega)]
    refine row_O14_aux_coefG _ l q t (mul_nonneg hc0 (henv0 1)) hlam0 ?_
    obtain ⟨h1, h2, h3⟩ := hGBpiece (i + 1) (by omega) (by omega) l q
    exact ⟨h1, h2, fun u hu y ↦ (h3 u hu y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (henv1 (i + 1) (by omega)) hc0) (pow_nonneg hlam0 _))⟩
  set S : Analysis.Pres := Analysis.Pres.add (sumTo Z (j - 1)).th
      (sumTo Z j).th with hSdef
  set GS : ℝ := 2 * (j : ℝ) * (c0 * envScale p R 1 t) with hGS
  have hGS0 : 0 ≤ GS := by rw [hGS]; have := henv0 1; positivity
  have hGBS : ∀ (l : ℕ) (b : Fin 2),
      ContDiff ℝ ∞ (S.g l b t) ∧ tsupport (S.g l b t) ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ m + 1 → ∀ y, |iteratedPartialDeriv u (S.g l b t) y| ≤
        GS * lam ^ u.length := by
    intro l b
    have hfun : S.g l b t = fun x ↦ (sumTo Z (j - 1)).th.coef l b t x +
        (sumTo Z j).th.coef l b t x := rfl
    rw [hfun]
    have h1 := row_O14_aux_coefG _ l b t (by have := henv0 1; positivity) hlam0
        (hGBsum (j - 1) (Nat.sub_le _ _) l b)
    have h2 := row_O14_aux_coefG _ l b t (by have := henv0 1; positivity) hlam0
        (hGBsum j le_rfl l b)
    refine row_O14_aux_monoG ?_ hlam0 (row_O14_aux_addG h1 h2)
    have hj1 : ((j - 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j 1
    have hce : 0 ≤ c0 * envScale p R 1 t := mul_nonneg hc0 (henv0 1)
    have hjj := mul_le_mul_of_nonneg_right hj1 hce
    rw [hGS]; linarith
  have hZj : Z j = piece Pr p R Nprev j := hZi j le_rfl
  have hGBA : ∀ (l : ℕ) (a : Fin 2),
      ContDiff ℝ ∞ ((Z j).th.g l a t) ∧ tsupport ((Z j).th.g l a t) ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ m + 1 → ∀ y,
        |iteratedPartialDeriv u ((Z j).th.g l a t) y| ≤
            (c0 * envScale p R j t) * lam ^ u.length := by
    grind
  set W : Analysis.Pres := Analysis.Pres.mul (Z j).th S with hWdef
  have hW := row_O14_aux_mulG (Z j).th S t (mul_nonneg hc0 (henv0 j)) hGS0 hlam1 hGBA hGBS
  have hLA : ((Z j).th.L : ℝ) + 1 ≤ (2 : ℝ) ^ j + 1 := by
    have h := (piece_bands_ring Pr p R Nprev j hj).1
    rw [hZj]; exact_mod_cast Nat.succ_le_succ h
  have hLS : (S.L : ℝ) + 1 ≤ (2 : ℝ) ^ j + 1 := by
    have h1 := row_O14_aux_sumBand Pr p R Nprev j (j - 1) (Nat.sub_le _ _)
    have h2 := row_O14_aux_sumBand Pr p R Nprev j j le_rfl
    have h1' : (sumTo Z (j - 1)).th.L ≤ 2 ^ j :=
      h1.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
    have hSL : S.L = max (sumTo Z (j - 1)).th.L (sumTo Z j).th.L := rfl
    have h3 : S.L ≤ 2 ^ j := by rw [hSL]; exact max_le h1' h2
    exact_mod_cast Nat.succ_le_succ h3
  set BW : ℝ := ((2 : ℝ) ^ j + 1) ^ 2 * (2 * (2 ^ (m + 1) * (c0 * envScale p R j t) * GS)) with hBW
  have hBW0 : 0 ≤ BW := by rw [hBW]; have := henv0 j; positivity
  have hGBW : ∀ (l : ℕ) (q : Fin 2),
      ContDiff ℝ ∞ (W.g l q t) ∧ tsupport (W.g l q t) ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ m + 1 → ∀ y, |iteratedPartialDeriv u (W.g l q t) y| ≤
        BW * lam ^ u.length := by
    intro l q
    refine row_O14_aux_monoG ?_ hlam0 (hW l q)
    rw [hBW]
    have h0 : 0 ≤ 2 * (2 ^ (m + 1) * (c0 * envScale p R j t) * GS) := by have := henv0 j; positivity
    have hprod : (((Z j).th.L : ℝ) + 1) * ((S.L : ℝ) + 1) ≤ ((2 : ℝ) ^ j + 1) ^ 2 := by
      rw [sq]; exact mul_le_mul hLA hLS (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right hprod h0
  set V : Analysis.Pres := Layer.presGrad R.X p.N 0 W with hVdef
  have hsrc : (Def46r.FtO_bilinear B R p.N Z j).g l' s t =
      fun x ↦ if l' = 0 then (0 : ℝ) else -B.PMinvR3 p.M t x * V.g l' s t x := rfl
  change Analysis.cnorm m ((Def46r.FtO_bilinear B R p.N Z j).g l' s t) ≤
    ENNReal.ofReal (B.nu κ p.N * l' * (C * Real.log p.N ^ C * B.sigma κ * envScale p R j t *
      Layer.lamPow p m * p.N ^ (-1 + p.β)))
  rcases Nat.eq_zero_or_pos l' with hl0 | hlpos
  · subst hl0
    have hz : (Def46r.FtO_bilinear B R p.N Z j).g 0 s t = fun _ ↦ 0 := by rfl
    rw [hz, Analysis.cnorm_zero]; exact bot_le
  have hl' : l' ≠ 0 := Nat.pos_iff_ne_zero.mp hlpos
  obtain ⟨hTs, hTb⟩ := row_O14_aux_XT g (R.X t) p.M p.gammaStar K.CX ℓ' hPhase (p.N * l') lam hlam1
  have hs01 : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  obtain ⟨s₁, s₂, σ, hσ, hVfun⟩ : ∃ (s₁ s₂ : Fin 2) (σ : ℝ), |σ| ≤ 1 ∧
      V.g l' s t = fun x ↦ pd 0 (W.g l' s₁ t) x +
        σ * (W.g l' s₂ t x * (p.N * l' * pd 0 (R.X t) x)) := by
    rcases hs01 with rfl | rfl
    · refine ⟨0, 1, -1, by norm_num, ?_⟩
      funext x
      change (if (0 : Fin 2) = 0 then pd 0 (W.g l' 0 t) x - W.g l' 1 t x * (p.N * l' *
          pd 0 (R.X t) x)
        else pd 0 (W.g l' 1 t) x + W.g l' 0 t x * (p.N * l' * pd 0 (R.X t) x)) = _
      rw [ite_eq_left rfl]; ring
    · refine ⟨1, 0, 1, by norm_num, ?_⟩
      funext x
      change (if (1 : Fin 2) = 0 then pd 0 (W.g l' 0 t) x - W.g l' 1 t x * (p.N * l' *
          pd 0 (R.X t) x)
        else pd 0 (W.g l' 1 t) x + W.g l' 0 t x * (p.N * l' * pd 0 (R.X t) x)) = _
      rw [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]; ring
  have hGB1 := row_O14_aux_pdG (hGBW l' s₁)
  have hGB2 := row_O14_aux_prodG (k := m) hBW0 (mul_nonneg (abs_nonneg (p.N * l')) h2γ) hlam1
    ⟨(hGBW l' s₂).1, (hGBW l' s₂).2.1, fun u hu y ↦ (hGBW l' s₂).2.2 u (by omega) y⟩ hTs
    (fun v _ y hy ↦ hTb v y (Metric.ball_subset_ball (by linarith) hy))
  have hGB3 := row_O14_aux_smulG σ hσ hGB2
  have hGBV := row_O14_aux_addG hGB1 hGB3
  set BV : ℝ := BW * lam + 2 ^ m * BW * (|p.N * l'| * (2 * p.gammaStar + K.CX)) with hBV
  have hBV0 : 0 ≤ BV := by rw [hBV]; positivity
  have hGBV' : ContDiff ℝ ∞ (V.g l' s t) ∧ tsupport (V.g l' s t) ⊆ Metric.ball (0 : R2) ℓ' ∧
      ∀ u : List (Fin 2), u.length ≤ m → ∀ y, |iteratedPartialDeriv u (V.g l' s t) y| ≤
        BV * lam ^ u.length := by
    rw [hVfun]; exact hGBV
  obtain ⟨hPMs, hPMb⟩ := hjet B t hxc
  rw [← hpM] at hPMs hPMb
  have hGB4 := row_O14_aux_prodG (k := m) hBV0 hJr0 hlam1 hGBV' hPMs
    (fun v hv y hy ↦ (hPMb v hv y (Metric.ball_subset_ball hℓ'1 hy)).trans
      (le_mul_of_one_le_right hJr0 (one_le_pow₀ hlam1)))
  have hGB5 := row_O14_aux_smulG (-1 : ℝ) (by norm_num) hGB4
  have hsrcfun : (Def46r.FtO_bilinear B R p.N Z j).g l' s t = fun x ↦
      (-1) * (V.g l' s t x * B.PMinvR3 p.M t x) := by
    rw [hsrc]; funext x; rw [ite_eq_right hl']; ring
  rw [hsrcfun]
  refine (row_O14_aux_cnormG (by positivity) hlam1 hGB5.2.2).trans (ENNReal.ofReal_le_ofReal ?_)
  have hlp1 : (1 : ℝ) ≤ l' := by exact_mod_cast hlpos
  rw [hlamPow m]
  have key := row_O14_aux_arith m j Jr C C₀ Cg (Real.log p.N) (p.gauge Cg) κ p.N l' lam
      p.gammaStar K.CX
    (envScale p R 1 t) (envScale p R j t) (B.nu κ p.N) (B.sigma κ) (p.N ^ (-1 + p.β))
    hJr0 (by rw [hK₀] at hC1; exact hC1) hC2 hlog1 rfl hgauge1 hk2 hνσ hN1 hlp1 hlamN hlam0
    hγ1 hG.gammaStar hCX hG.CX hg1 hΘ (henv0 j)
  rw [hBV, hBW, hGS, hc0def]
  linarith [key]

end Layer
end Ring
end EulerBlowup
