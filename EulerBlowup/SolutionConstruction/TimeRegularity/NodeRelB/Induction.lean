/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.TowerData.CentreWeight

public import EulerBlowup.SolutionConstruction.TimeRegularity.NodeRelB.TowerStep

/-!
# The induction step for the node rows

Helpers for `nodeRel_deriv_bound`: the induction scheme for the node rows, which passes from order
`n` to `n + 1` with rows `(Kn S) (Kn R)^(j'-1)`, and the arithmetic of the step with `Λ = Kc R`.
The velocity of an older layer, switched on at its birth, has time rows near the moving node, and
its transport constants are bounded by explicit factors.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- The induction scheme for the node rows: a step from order `n` to `n + 1` with constants `G Kc`
gives rows `(Kn S) (Kn R)^(j'-1)` for one constant `Kn`. -/
theorem nodeRel_deriv_bound_s_pot_6_aux_coreW (T : Tower.TowerData g κc Pr)
    (Dom : ℕ → Set ℝ)
    (W : ℕ → ℕ → Prop)
    (hcover : ∀ m, 1 ≤ m → ∀ n (B : ℝ), (∀ k, W m k → ∀ s ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
        ‖iteratedDerivWithin n (T.nodeRel m) (Ici (T.pl.tIn m)) s‖ ≤ B) →
        ∀ t ∈ Dom m, ‖iteratedDerivWithin n (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ B)
    (hDom : ∀ m k, W m k → Ioo (T.pl.t k) (T.pl.t (k + 1)) ⊆ Dom m)
    (J : ℕ) (cap : ℕ → ℕ) (S R : ℕ → ℝ) (hS : ∀ m, 1 ≤ m → 0 ≤ S m) (hR : ∀ m, 1 ≤ m → 1 ≤ R m)
    (K₀ : ℝ) (hK₀ : 1 ≤ K₀) (G : ℝ → ℝ) (hG : ∀ K, 1 ≤ K → K ≤ G K)
    (hstep : ∀ Kc : ℝ, K₀ ≤ Kc → ∀ m, 1 ≤ m → ∀ n, n + 1 ≤ J → n + 1 ≤ cap m → ∀ k, W m k →
      (∀ l', 1 ≤ l' → l' ≤ n → ∀ t ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
        ‖iteratedDerivWithin l' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
          (Kc * S m) * (Kc * R m) ^ (l' - 1)) →
      ∀ s ∈ Ioo (T.pl.t k) (T.pl.t (k + 1)),
        ‖iteratedDerivWithin (n + 1) (T.nodeRel m) (Ici (T.pl.tIn m)) s‖ ≤
          (G Kc * S m) * (G Kc * R m) ^ n) :
    ∃ Kn : ℝ, K₀ ≤ Kn ∧ ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ J → j' ≤ cap m → ∀ t ∈ Dom m,
      ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * S m) * (Kn * R m) ^ (j' - 1) := by
  let K : ℕ → ℝ := fun n ↦ Nat.rec K₀ (fun _ Kp ↦ G Kp) n
  have hK0 : K 0 = K₀ := rfl
  have hKs : ∀ n, K (n + 1) = G (K n) := fun n ↦ rfl
  have hKK₀ : ∀ n, K₀ ≤ K n := by
    intro n; induction n with
    | zero => exact le_of_eq hK0.symm
    | succ n ih => rw [hKs]; exact ih.trans (hG _ (hK₀.trans ih))
  have hK1 : ∀ n, 1 ≤ K n := fun n ↦ hK₀.trans (hKK₀ n)
  have hKmono : ∀ n, K n ≤ K (n + 1) := fun n ↦ by rw [hKs]; exact hG _ (hK1 n)
  have hmonoK : ∀ {A B : ℝ}, 1 ≤ A → A ≤ B → ∀ m, 1 ≤ m → ∀ e : ℕ, (A * S m) * (A * R m) ^ e ≤
      (B * S m) * (B * R m) ^ e := by
    intro A B hA hAB m hm e
    have hS' := hS m hm; have hR' := hR m hm
    have h1 : A * S m ≤ B * S m := mul_le_mul_of_nonneg_right hAB hS'
    have h2 : (A * R m) ^ e ≤ (B * R m) ^ e :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hAB (zero_le_one.trans hR')) e
    exact mul_le_mul h1 h2 (by positivity) (by have := zero_le_one.trans (hA.trans hAB); positivity)
  have claim : ∀ n, ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n → j' ≤ J → j' ≤ cap m → ∀ t ∈ Dom m,
      ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (K n * S m) * (K n * R m) ^ (j' - 1) := by
    intro n
    induction n with
    | zero => intro m _ j' h1 h0; omega
    | succ n ih =>
      intro m hm j' hj1 hjn hjJ hjc t ht
      rcases Nat.lt_or_ge j' (n + 1) with hlt | hge
      · exact (ih m hm j' hj1 (by omega) hjJ hjc t ht).trans (hmonoK (hK1 n) (hKmono n) m hm _)
      · have hj' : j' = n + 1 := le_antisymm hjn hge
        subst hj'
        rw [hKs, show n + 1 - 1 = n from rfl]
        refine hcover m hm (n + 1) _ (fun k hk s hs ↦ ?_) t ht
        exact hstep (K n) (hKK₀ n) m hm n hjJ hjc k hk
          (fun l' h1 h2 t' ht' ↦ ih m hm l' h1 h2 (by omega) (by omega) t' (hDom m k hk ht')) s hs
  refine ⟨K J, hKK₀ J, fun m hm j' hj1 hjJ hjc t ht ↦ claim J m hm j' hj1 hjJ hjJ hjc t ht⟩

set_option maxHeartbeats 800000 in
-- 236428 heartbeats: 20 `positivity`, 18 `omega`, 4 `nlinarith`; 307-line proof, 16-line statement
/-- The arithmetic of the induction step: with `Λ = Kc R` and `Yα = S / R`, the tower step bound is
a constant times `S Λ^n`. -/
private theorem nodeRel_deriv_bound_s_pot_6_aux_arith (n m ks : ℕ) (hm : 1 ≤ m)
    {S R envU ρb Kc Sb D4 D3 CT Cb Kρ CE : ℝ}
    (hS : 0 ≤ S) (hR : 1 ≤ R) (henvR : envU ≤ R) (henv1 : 1 ≤ envU) (hKc : 1 ≤ Kc) (hSb : 1 ≤ Sb)
    (hSSb : S ≤ Sb)
    (hρb : 0 ≤ ρb) (hρS : ρb * envU ≤ Kρ * S) (hKρ : 0 ≤ Kρ) (hD4 : 0 ≤ D4) (hD3 : 0 ≤ D3)
    (hCT : 1 ≤ CT) (hCb : 0 ≤ Cb) (hCE : 0 ≤ CE)
    (Nl al : ℕ → ℝ) (hN1 : ∀ l, 1 ≤ Nl l) (ha0 : ∀ l, 0 ≤ al l)
    (hNS : ∀ l, 1 ≤ l → l < m → Nl l * S ≤ Sb)
    (hF4 : ∑ l ∈ Finset.Ico 1 m, al l * Nl l ≤ D4 * envU)
    (AT : ℕ → ℕ → ℕ → ℝ)
    (hAT : ∀ l, 1 ≤ l → l < m → ∀ p q, p ≤ n → q ≤ n + 1 → AT l p q ≤ al l * Nl l ^ q * CT)
    (hAT0' : ∀ p q, p ≤ n → q ≤ n + 1 → AT 0 p q ≤ Cb)
    (Est : ℕ → ℕ → ℝ) (X : ℝ) (hX : 0 ≤ X)
    (hEst : ∀ p q, p ≤ n → q ≤ 2 * n + 1 → max (Est p q) 0 ≤ CE) (hXE : X ≤ CE)
    (By : ℕ → ℝ) (hBy : ∑ l ∈ Finset.Ico m (ks + 2), By l ≤ D3 * S * R ^ n) :
    let Λ := Kc * R
    let Yα := S / R
    2 *
      (((n : ℝ) + 3) ^ n * (4 *
        ((((n : ℝ) + 3) ^ n * (max (Est n 1) 0 + ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
            max (Est p (1 + q)) 0 * X ^ q) * (max 1 X) ^ n)) * ρb +
          ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
            2 * ((((n : ℝ) + 3) ^ n * (max (Est p q) 0 +
            ∑ p' ∈ Finset.range p, ∑ q' ∈ Finset.Icc 1 (p - p'),
              max (Est p' (q + q')) 0 * X ^ q') * (max 1 X) ^ p)) * Yα ^ q) *
          (max 1 Yα) ^ n * Λ ^ n) +
      ∑ l ∈ Finset.range m, 2 * (((n : ℝ) + 3) ^ n * (4 * AT l n 1 * ρb +
          ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
            2 * AT l p q * Yα ^ q) * (max 1 Yα) ^ n * Λ ^ n) +
      ∑ l ∈ Finset.Ico m (ks + 2), By l ≤
    (2 * ((n : ℝ) + 3) ^ n * Sb ^ n *
      (((n : ℝ) + 3) ^ n * (CE + (n + 1) ^ 2 * CE * (max 1 CE) ^ n) * (max 1 CE) ^ n *
        (4 * Kρ + (n + 1) ^ 2 * 2 * Sb ^ n)) +
      2 * ((n : ℝ) + 3) ^ n * Sb ^ n * ((4 * Kρ + (n + 1) ^ 2 * 2 * Sb ^ n) * (Cb + CT * D4)) +
        D3) * S * (Kc * R) ^ n := by
  intro Λ Yα
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hΛdef : Λ = Kc * R := rfl
  have hYdef : Yα = S / R := rfl
  have hΛ1 : 1 ≤ Λ := by rw [hΛdef]; nlinarith
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ1
  have hY0 : 0 ≤ Yα := div_nonneg hS hR0.le
  have hYS : Yα ≤ S := div_le_self hS hR
  have hYSb : Yα ≤ Sb := hYS.trans hSSb
  have hSb0 : 0 ≤ Sb := zero_le_one.trans hSb
  have hM : max 1 Yα ≤ Sb := max_le hSb hYSb
  have hM0 : 0 ≤ max 1 Yα := zero_le_one.trans (le_max_left _ _)
  have hMn : (max 1 Yα) ^ n ≤ Sb ^ n := pow_le_pow_left₀ hM0 hM n
  have hc1 : (1 : ℝ) ≤ ((n : ℝ) + 3) ^ n :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hc0 : (0 : ℝ) ≤ ((n : ℝ) + 3) ^ n := zero_le_one.trans hc1
  have hCE' : 1 ≤ max 1 CE := le_max_left _ _
  have hρKS : ρb ≤ Kρ * S := le_trans (by nlinarith [hρb, henv1]) hρS
  have hYq : ∀ q, 1 ≤ q → q ≤ n → Yα ^ q ≤ Yα * Sb ^ n := by
    intro q hq1 hqn
    calc Yα ^ q = Yα * Yα ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
      _ ≤ Yα * Sb ^ (q - 1) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY0 hYSb _) hY0
      _ ≤ Yα * Sb ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hSb (by omega)) hY0
  have hdouble : ∀ (f : ℕ → ℕ → ℝ) (B : ℝ), 0 ≤ B →
      (∀ p ∈ Finset.range n, ∀ q ∈ Finset.Icc 1 (n - p), f p q ≤ B) →
      ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p), f p q ≤ ((n : ℝ) + 1) ^ 2 * B := by
    intro f B hB hf
    have hin : ∀ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p), f p q ≤ ((n : ℝ) + 1) * B := by
      intro p hp
      refine (Finset.sum_le_card_nsmul _ _ B (fun q hq ↦ hf p hp q hq)).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hB
      have : ((Finset.Icc 1 (n - p)).card : ℝ) = ((n - p : ℕ) : ℝ) := by simp
      rw [this]; have : ((n - p : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n p
      linarith
    refine (Finset.sum_le_card_nsmul _ _ _ hin).trans ?_
    rw [nsmul_eq_mul, Finset.card_range]
    have hB' : 0 ≤ ((n : ℝ) + 1) * B := by positivity
    nlinarith
  set stE : ℝ := ((n : ℝ) + 3) ^ n * (CE + ((n : ℝ) + 1) ^ 2 * CE * (max 1 CE) ^ n) *
      (max 1 CE) ^ n with hstE
  have hMX : max 1 X ≤ max 1 CE := max_le_max le_rfl hXE
  have hMX0 : 0 ≤ max 1 X := zero_le_one.trans (le_max_left _ _)
  have hXpow : ∀ q ≤ n, X ^ q ≤ (max 1 CE) ^ n := fun q hq ↦
    (pow_le_pow_left₀ hX ((le_max_right 1 X).trans hMX) q).trans (pow_le_pow_right₀ hCE' hq)
  have hstA : ∀ (p k : ℕ), p ≤ n → k ≤ n + 1 →
      ((n : ℝ) + 3) ^ n * (max (Est p k) 0 + ∑ p' ∈ Finset.range p, ∑ q' ∈ Finset.Icc 1 (p - p'),
      max (Est p' (k + q')) 0 * X ^ q') * (max 1 X) ^ p ≤ stE := by
    intro p k hp hkn
    have hinner : ∑ p' ∈ Finset.range p, ∑ q' ∈ Finset.Icc 1 (p - p'),
        max (Est p' (k + q')) 0 * X ^ q' ≤
        ((n : ℝ) + 1) ^ 2 * CE * (max 1 CE) ^ n := by
      have h1 : ∑ p' ∈ Finset.range p, ∑ q' ∈ Finset.Icc 1 (p - p'),
          max (Est p' (k + q')) 0 * X ^ q' ≤
          ∑ p' ∈ Finset.range n, ∑ q' ∈ Finset.Icc 1 (n - p'),
            max (Est p' (k + q')) 0 * X ^ q' := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hp) (fun _ _ _ ↦
            Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (le_max_right _ _) (pow_nonneg hX _)) |>.trans
            (Finset.sum_le_sum fun p' _ ↦ ?_)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (by omega))
          (fun _ _ _ ↦ mul_nonneg (le_max_right _ _) (pow_nonneg hX _))
      refine h1.trans ((hdouble (fun p' q' ↦ max (Est p' (k + q')) 0 * X ^ q') (CE * (max 1 CE) ^ n)
          (by positivity)
        (fun p' hp' q' hq' ↦ mul_le_mul (hEst _ _ (by have := Finset.mem_range.1 hp'; omega)
          (by have := (Finset.mem_Icc.1 hq').2; have := Finset.mem_range.1 hp'; omega))
          (hXpow q' (by have := (Finset.mem_Icc.1 hq').2; omega)) (pow_nonneg hX _) hCE)).trans
        (le_of_eq (by ring)))
    rw [hstE]
    have hp1 : (max 1 X) ^ p ≤ (max 1 CE) ^ n :=
      (pow_le_pow_left₀ hMX0 hMX p).trans (pow_le_pow_right₀ hCE' hp)
    have := hEst p k hp (by omega)
    gcongr
  have hSt :
      2 *
      (((n : ℝ) + 3) ^ n * (4 *
        ((((n : ℝ) + 3) ^ n * (max (Est n 1) 0 + ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
            max (Est p (1 + q)) 0 * X ^ q) * (max 1 X) ^ n)) * ρb +
          ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
            2 * ((((n : ℝ) + 3) ^ n * (max (Est p q) 0 +
            ∑ p' ∈ Finset.range p, ∑ q' ∈ Finset.Icc 1 (p - p'),
              max (Est p' (q + q')) 0 * X ^ q') * (max 1 X) ^ p)) * Yα ^ q) *
          (max 1 Yα) ^ n * Λ ^ n) ≤
      2 * ((n : ℝ) + 3) ^ n * Sb ^ n * (stE * (4 * Kρ + ((n : ℝ) + 1) ^ 2 * 2 * Sb ^ n)) * S *
        (Kc * R) ^ n := by
    have h1 : ((n : ℝ) + 3) ^ n * (max (Est n 1) 0 + ∑ p ∈ Finset.range n,
        ∑ q ∈ Finset.Icc 1 (n - p),
            max (Est p (1 + q)) 0 * X ^ q) * (max 1 X) ^ n ≤ stE := hstA n 1 le_rfl (by omega)
    have h2 : ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
        2 * ((((n : ℝ) + 3) ^ n * (max (Est p q) 0 +
            ∑ p' ∈ Finset.range p, ∑ q' ∈ Finset.Icc 1 (p - p'),
              max (Est p' (q + q')) 0 * X ^ q') * (max 1 X) ^ p)) * Yα ^ q ≤
        ((n : ℝ) + 1) ^ 2 * (2 * stE * (Yα * Sb ^ n)) :=
      hdouble _ _ (by positivity) fun p hp q hq ↦ by
        have hpn : p ≤ n := (Finset.mem_range.1 hp).le
        have hq' := Finset.mem_Icc.1 hq
        calc 2 * ((((n : ℝ) + 3) ^ n * (max (Est p q) 0 + ∑ p' ∈ Finset.range p,
            ∑ q' ∈ Finset.Icc 1 (p - p'),
              max (Est p' (q + q')) 0 * X ^ q') * (max 1 X) ^ p)) * Yα ^ q
            ≤ 2 * stE * Yα ^ q := mul_le_mul_of_nonneg_right (by linarith [hstA p q hpn (by omega)])
              (pow_nonneg hY0 _)
          _ ≤ 2 * stE * (Yα * Sb ^ n) :=
            mul_le_mul_of_nonneg_left (hYq q hq'.1 (by omega)) (by positivity)
    have hbr :
        4 *
        ((((n : ℝ) + 3) ^ n * (max (Est n 1) 0 + ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
            max (Est p (1 + q)) 0 * X ^ q) * (max 1 X) ^ n)) * ρb +
          ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
            2 * ((((n : ℝ) + 3) ^ n * (max (Est p q) 0 +
            ∑ p' ∈ Finset.range p, ∑ q' ∈ Finset.Icc 1 (p - p'),
              max (Est p' (q + q')) 0 * X ^ q') * (max 1 X) ^ p)) * Yα ^ q ≤
        stE * (4 * Kρ + ((n : ℝ) + 1) ^ 2 * 2 * Sb ^ n) * S := by
      have e1 :
          4 *
          ((((n : ℝ) + 3) ^ n * (max (Est n 1) 0 + ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
            max (Est p (1 + q)) 0 * X ^ q) * (max 1 X) ^ n)) * ρb ≤ 4 * stE * (Kρ * S) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hρKS hρb (by positivity)
      have e2 : ((n : ℝ) + 1) ^ 2 * (2 * stE * (Yα * Sb ^ n)) ≤
          ((n : ℝ) + 1) ^ 2 * (2 * stE * (S * Sb ^ n)) := by
        gcongr
      calc _ ≤ 4 * stE * (Kρ * S) + ((n : ℝ) + 1) ^ 2 * (2 * stE * (S * Sb ^ n)) := add_le_add
            e1 (h2.trans e2)
        _ = stE * (4 * Kρ + ((n : ℝ) + 1) ^ 2 * 2 * Sb ^ n) * S := by ring
    have hbr0 : 0 ≤ stE * (4 * Kρ + ((n : ℝ) + 1) ^ 2 * 2 * Sb ^ n) * S := by positivity
    calc _ = 2 * (((n : ℝ) + 3) ^ n *
        (4 *
          ((((n : ℝ) + 3) ^ n * (max (Est n 1) 0 + ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
            max (Est p (1 + q)) 0 * X ^ q) * (max 1 X) ^ n)) * ρb +
          ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
            2 * ((((n : ℝ) + 3) ^ n * (max (Est p q) 0 +
            ∑ p' ∈ Finset.range p, ∑ q' ∈ Finset.Icc 1 (p - p'),
              max (Est p' (q + q')) 0 * X ^ q') * (max 1 X) ^ p)) * Yα ^ q)) *
          (max 1 Yα) ^ n * Λ ^ n := by ring
      _ ≤ 2 * (((n : ℝ) + 3) ^ n * (stE * (4 * Kρ + ((n : ℝ) + 1) ^ 2 * 2 * Sb ^ n) * S)) * Sb ^
          n * Λ ^ n := by
          have hΛn0 : 0 ≤ Λ ^ n := pow_nonneg hΛ0.le n
          refine mul_le_mul (mul_le_mul
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbr hc0) (by norm_num)) hMn
            (pow_nonneg hM0 n) (by positivity)) le_rfl hΛn0 (by positivity)
      _ = 2 * ((n : ℝ) + 3) ^ n * Sb ^ n * (stE * (4 * Kρ + ((n : ℝ) + 1) ^ 2 * 2 * Sb ^ n)) * S *
          (Kc * R) ^ n := by
          linarith
  set W : ℝ := 4 * ρb + ((n : ℝ) + 1) ^ 2 * 2 * (S / R) * Sb ^ n with hW
  have hW0 : 0 ≤ W := by positivity
  have hWenv : W * envU ≤ (4 * Kρ + ((n : ℝ) + 1) ^ 2 * 2 * Sb ^ n) * S := by
    have h1 : S / R * envU ≤ S := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hR0]; exact mul_le_mul_of_nonneg_left henvR hS
    have h2 : ρb * envU ≤ Kρ * S := hρS
    have : W * envU = 4 * (ρb * envU) + ((n : ℝ) + 1) ^ 2 * 2 * Sb ^ n * (S / R * envU) := by
      rw [hW]; ring
    rw [this]
    have h3 :=
      mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * 2 * Sb ^ n)
    nlinarith [h2, h3]
  have hNY : ∀ l, 1 ≤ l → l < m → ∀ q, 1 ≤ q → q ≤ n + 1 → Nl l ^ q * Yα ^ q ≤
      Nl l * (S / R) * Sb ^ n := by
    intro l hl hlm q hq1 hqn
    have hNY1 : Nl l * Yα ≤ Sb := by
      calc Nl l * Yα ≤ Nl l * S := mul_le_mul_of_nonneg_left hYS (zero_le_one.trans (hN1 l))
        _ ≤ Sb := hNS l hl hlm
    have hNY0 : 0 ≤ Nl l * Yα := mul_nonneg (zero_le_one.trans (hN1 l)) hY0
    rw [← mul_pow]
    calc (Nl l * Yα) ^ q = (Nl l * Yα) * (Nl l * Yα) ^
          (q - 1) := by rw [← pow_succ']; congr 1; omega
      _ ≤ (Nl l * Yα) * Sb ^ (q - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNY0 hNY1 _) hNY0
      _ ≤ (Nl l * Yα) * Sb ^ n := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hSb (by omega)) hNY0
      _ = Nl l * (S / R) * Sb ^ n := by rw [hYdef]
  have hAfvL : ∀ l, 1 ≤ l → l < m → ∀ p q, p ≤ n → q ≤ n + 1 →
      AT l p q ≤ al l * Nl l ^ q * CT := hAT
  have hBRl : ∀ l ∈ Finset.Ico 1 m, 2 * (((n : ℝ) + 3) ^ n * (4 * AT l n 1 * ρb +
      ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
        2 * AT l p q * Yα ^ q) * (max 1 Yα) ^ n * Λ ^ n) ≤
      2 * ((n : ℝ) + 3) ^ n * CT * W * Sb ^ n * Λ ^ n * (al l * Nl l) := by
    intro l hl
    obtain ⟨hl1, hlm⟩ := Finset.mem_Ico.1 hl
    have hN0 : 0 ≤ Nl l := zero_le_one.trans (hN1 l)
    have e1 : 4 * AT l n 1 * ρb ≤ 4 * (al l * Nl l * CT) * ρb := by
      have := hAfvL l hl1 hlm n 1 le_rfl (by omega); rw [pow_one] at this
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num)) hρb
    have e2 : ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p), 2 * AT l p q * Yα ^ q ≤
        ((n : ℝ) + 1) ^ 2 * (2 * (al l * CT) * (Nl l * (S / R) * Sb ^ n)) :=
      hdouble _ _
        (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (ha0 l) ((zero_le_one.trans hCT))))
          (mul_nonneg (mul_nonneg hN0 (div_nonneg hS hR0.le)) (pow_nonneg hSb0 _)))
            fun p hp q hq ↦ by
        have hpn : p ≤ n := (Finset.mem_range.1 hp).le
        have hq' := Finset.mem_Icc.1 hq
        calc 2 * AT l p q * Yα ^ q ≤ 2 * (al l * Nl l ^ q * CT) * Yα ^ q :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hAfvL l hl1 hlm p q hpn (by omega)) (by norm_num))
                (pow_nonneg hY0 _)
          _ = 2 * (al l * CT) * (Nl l ^ q * Yα ^ q) := by ring
          _ ≤ 2 * (al l * CT) * (Nl l * (S / R) * Sb ^ n) :=
              mul_le_mul_of_nonneg_left (hNY l hl1 hlm q hq'.1 (by omega))
                (mul_nonneg (by norm_num) (mul_nonneg (ha0 l) ((zero_le_one.trans hCT))))
    have hbr : 4 * AT l n 1 * ρb + ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
        2 * AT l p q * Yα ^ q ≤
        CT * W * (al l * Nl l) := by linarith
    have hbr0 : 0 ≤ CT * W * (al l * Nl l) :=
      mul_nonneg (mul_nonneg ((zero_le_one.trans hCT)) hW0) (mul_nonneg (ha0 l) hN0)
    have hΛn0 : 0 ≤ Λ ^ n := pow_nonneg hΛ0.le n
    calc _ = 2 * (((n : ℝ) + 3) ^ n * (4 * AT l n 1 * ρb +
          ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
            2 * AT l p q * Yα ^ q)) * (max 1 Yα) ^ n * Λ ^ n := by ring
      _ ≤ 2 * (((n : ℝ) + 3) ^ n * (CT * W * (al l * Nl l))) * Sb ^ n * Λ ^ n :=
          mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hbr hc0) (by norm_num)) hMn
            (pow_nonneg hM0 n) (by positivity)) le_rfl hΛn0 (by positivity)
      _ = 2 * ((n : ℝ) + 3) ^ n * CT * W * Sb ^ n * Λ ^ n * (al l * Nl l) := by ring
  have hBR0 : 2 * (((n : ℝ) + 3) ^ n * (4 * AT 0 n 1 * ρb +
      ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
        2 * AT 0 p q * Yα ^ q) * (max 1 Yα) ^ n * Λ ^ n) ≤
      2 * ((n : ℝ) + 3) ^ n * Sb ^ n * ((4 * Kρ + ((n : ℝ) + 1) ^ 2 * 2 * Sb ^ n) * Cb) * S *
        (Kc * R) ^ n := by
    have hA0 : ∀ p q, p ≤ n → q ≤ n + 1 → AT 0 p q ≤ Cb := hAT0'
    have e1 : 4 * AT 0 n 1 * ρb ≤ 4 * Cb * (Kρ * S) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hA0 n 1 le_rfl (by omega)) (by norm_num)) hρKS hρb
        (by positivity)
    have e2 : ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p), 2 * AT 0 p q * Yα ^ q ≤
        ((n : ℝ) + 1) ^ 2 * (2 * Cb * (S * Sb ^ n)) :=
      hdouble _ _ (by positivity) fun p hp q hq ↦ by
        have hpn : p ≤ n := (Finset.mem_range.1 hp).le
        have hq' := Finset.mem_Icc.1 hq
        calc 2 * AT 0 p q * Yα ^ q ≤ 2 * Cb * Yα ^ q :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hA0 p q hpn (by omega)) (by norm_num))
                (pow_nonneg hY0 _)
          _ ≤ 2 * Cb * (Yα * Sb ^ n) :=
            mul_le_mul_of_nonneg_left (hYq q hq'.1 (by omega)) (by positivity)
          _ ≤ 2 * Cb * (S * Sb ^ n) := by gcongr
    have hbr : 4 * AT 0 n 1 * ρb + ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
        2 * AT 0 p q * Yα ^ q ≤
        (4 * Kρ + ((n : ℝ) + 1) ^ 2 * 2 * Sb ^ n) * Cb * S := by linarith
    have hΛn0 : 0 ≤ Λ ^ n := pow_nonneg hΛ0.le n
    calc _ = 2 * (((n : ℝ) + 3) ^ n * (4 * AT 0 n 1 * ρb +
          ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
            2 * AT 0 p q * Yα ^ q)) * (max 1 Yα) ^ n * Λ ^ n := by ring
      _ ≤ 2 * (((n : ℝ) + 3) ^ n * ((4 * Kρ + ((n : ℝ) + 1) ^ 2 * 2 * Sb ^ n) * Cb * S)) *
          Sb ^ n * Λ ^ n :=
          mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hbr hc0) (by norm_num)) hMn
            (pow_nonneg hM0 n) (by positivity)) le_rfl hΛn0 (by positivity)
      _ = 2 * ((n : ℝ) + 3) ^ n * Sb ^ n * ((4 * Kρ + ((n : ℝ) + 1) ^ 2 * 2 * Sb ^ n) * Cb) * S *
          (Kc * R) ^ n := by rw [hΛdef]; ring
  have hOld : ∑ l ∈ Finset.range m, 2 * (((n : ℝ) + 3) ^ n * (4 * AT l n 1 * ρb +
      ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
        2 * AT l p q * Yα ^ q) * (max 1 Yα) ^ n * Λ ^ n) ≤
      2 * ((n : ℝ) + 3) ^ n * Sb ^ n *
        ((4 * Kρ + ((n : ℝ) + 1) ^ 2 * 2 * Sb ^ n) * (Cb + CT * D4)) * S * (Kc * R) ^ n := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
    have hIco : ∑ l ∈ Finset.Ico (0 + 1) m, 2 * (((n : ℝ) + 3) ^ n * (4 * AT l n 1 * ρb +
        ∑ p ∈ Finset.range n, ∑ q ∈ Finset.Icc 1 (n - p),
          2 * AT l p q * Yα ^ q) * (max 1 Yα) ^ n * Λ ^ n) ≤
        2 * ((n : ℝ) + 3) ^ n * CT * W * Sb ^ n * Λ ^ n * (D4 * envU) := by
      rw [zero_add]
      refine (Finset.sum_le_sum hBRl).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hF4 (by positivity)
    have hfin : 2 * ((n : ℝ) + 3) ^ n * CT * W * Sb ^ n * Λ ^ n * (D4 * envU) ≤
        2 * ((n : ℝ) + 3) ^ n * Sb ^ n * ((4 * Kρ + ((n : ℝ) + 1) ^ 2 * 2 * Sb ^ n) * (CT * D4)) *
          S * (Kc * R) ^ n := by
      have : 2 * ((n : ℝ) + 3) ^ n * CT * W * Sb ^ n * Λ ^ n * (D4 * envU) =
          2 * ((n : ℝ) + 3) ^ n * Sb ^ n * (CT * D4) * (Kc * R) ^ n * (W * envU) := by
            rw [hΛdef]; ring
      rw [this]
      have h0 : 0 ≤ 2 * ((n : ℝ) + 3) ^ n * Sb ^ n * (CT * D4) * (Kc * R) ^ n := by positivity
      calc _ ≤ 2 * ((n : ℝ) + 3) ^ n * Sb ^ n * (CT * D4) * (Kc * R) ^ n *
            ((4 * Kρ + ((n : ℝ) + 1) ^ 2 * 2 * Sb ^ n) * S) :=
            mul_le_mul_of_nonneg_left hWenv h0
        _ = _ := by ring
    have := add_le_add hBR0 (hIco.trans hfin)
    refine this.trans (le_of_eq ?_)
    ring
  have hY : ∑ l ∈ Finset.Ico m (ks + 2), By l ≤ D3 * S * (Kc * R) ^ n := by
    refine hBy.trans ?_
    rw [mul_pow]
    have : D3 * S * R ^ n ≤ D3 * S * (Kc ^ n * R ^ n) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (pow_nonneg hR0.le _) (one_le_pow₀ hKc))
        (by positivity)
    exact this
  have htot := add_le_add (add_le_add hSt hOld) hY
  refine htot.trans (le_of_eq ?_)
  ring

/-- Time rows of an older layer velocity, switched on at its birth, near the moving node. -/
theorem nodeRel_deriv_bound_s_pot_6_aux_olderRows (T : Tower.TowerData g κc Pr)
    (l : ℕ) (c : Fin 2)
    {tk tk1 : ℝ} (htk0 : 0 ≤ tk)
    (htIn : T.pl.tIn l < tk)
    (hjoint : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn l ≤ z.1 then T.pl.uL l z.1 z.2 c else 0)
      (Icc tk tk1 ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)))
    (hαl : ContDiffOn ℝ ∞ (T.nodeRel l) (Icc tk tk1))
    (hρl : ∀ u ∈ Icc tk tk1, ‖T.nodeRel l u‖ ≤ 9 / 64 * g.r₀)
    (P : ℕ) (Afv : ℕ → ℕ → ℝ)
    (hfv : ∀ p ≤ P, ∀ k : ℕ, ∀ t ∈ Ioo tk tk1, Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k
      (SolutionConstruction.Designed.dtj p (fun τ y ↦
        if T.pl.tIn l ≤ τ then T.pl.uL l τ (T.nodeRel l τ + y) c else 0) t) ≤
        ENNReal.ofReal (Afv p k))
    {Y₀ Λ : ℝ} (hY₀ : 0 ≤ Y₀) (hΛ : 1 ≤ Λ)
    (hα₀r : ∀ l', 1 ≤ l' → l' ≤ P →
      ∀ t ∈ Ioo tk tk1, ‖iteratedDerivWithin l' (T.nodeRel l) (Ici (T.pl.tIn l)) t‖ ≤ Y₀ * Λ ^ l')
      (kTop : ℕ) :
    ∀ a b, tk < a → a < b → b < tk1 → ∀ p ≤ P, ∀ k ≤ kTop, ∀ t ∈ Icc a b,
      Analysis.cnormOn (Metric.ball (0 : R2) (g.r₀ / 3)) k
        (fun x ↦ iteratedDerivWithin p (fun s ↦
          (if T.pl.tIn l ≤ s then T.pl.uL l s x c else 0)) (Icc a b) t) ≤
        ENNReal.ofReal ((((P : ℝ) + 3) ^ P * (max (Afv p k / Λ ^ p) 0 + ∑ p' ∈ Finset.range p,
          ∑ q ∈ Finset.Icc 1 (p - p'),
            max (Afv p' (k + q) / Λ ^ p') 0 * Y₀ ^ q) * (max 1 Y₀) ^ p) * Λ ^ p) := by
  intro a b hka hab hbk p hp k hk t ht
  have hr := g.r₀_pos
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  set gN : ℝ → R2 → ℝ := fun τ y ↦
      if T.pl.tIn l ≤ τ then T.pl.uL l τ (T.nodeRel l τ + y) c else 0 with hgN
  set V : Set R2 := Metric.ball (0 : R2) (g.r₀ / 2) with hVdef
  have hV : IsOpen V := Metric.isOpen_ball
  have hVhp : V ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := fun y hy ↦ by
    have := PiLp.norm_apply_le y 1; rw [Real.norm_eq_abs] at this
    change -(3 * g.r₀ / 4) < y 1
    linarith [(abs_lt.1 (lt_of_le_of_lt this (mem_ball_zero_iff.1 hy))).1]
  have hgNs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gN z.1 z.2) (Icc tk tk1 ×ˢ V) := by
    have hmap : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, T.nodeRel l z.1 + z.2) : ℝ × R2))
        (Icc tk tk1 ×ˢ V) :=
      contDiffOn_fst.prodMk
        ((hαl.comp contDiffOn_fst (fun z hz ↦ (Set.mem_prod.1 hz).1)).add contDiffOn_snd)
    refine (hjoint.comp hmap ?_).congr (fun z _ ↦ by simp only [hgN]; rfl)
    intro z hz
    obtain ⟨hz1, hz2⟩ := Set.mem_prod.1 hz
    refine ⟨hz1, ?_⟩
    change -(3 * g.r₀ / 4) < (T.nodeRel l z.1 + z.2) 1
    have h1 : |z.2 1| < g.r₀ / 2 := by
      have := PiLp.norm_apply_le z.2 1
      rw [Real.norm_eq_abs] at this
      exact lt_of_le_of_lt this (mem_ball_zero_iff.1 hz2)
    have h2 : |T.nodeRel l z.1 1| ≤ 9 / 64 * g.r₀ := by
      have := PiLp.norm_apply_le (T.nodeRel l z.1) 1
      rw [Real.norm_eq_abs] at this
      exact this.trans (hρl z.1 hz1)
    simp only [PiLp.add_apply]; linarith [(abs_lt.1 h1).1, (abs_le.1 h2).1]
  have hα₀ : ContDiffOn ℝ ∞ (fun s ↦ -T.nodeRel l s) (Ioo tk tk1) :=
    (hαl.mono Ioo_subset_Icc_self).neg
  have hRV : ∀ s ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) (g.r₀ / 3), x + -T.nodeRel l s ∈ V := by
    intro s hs x hx
    rw [hVdef, mem_ball_zero_iff]
    calc ‖x + -T.nodeRel l s‖ ≤ ‖x‖ + ‖-T.nodeRel l s‖ := norm_add_le _ _
      _ < g.r₀ / 3 + 9 / 64 * g.r₀ := by
          rw [norm_neg]
          exact add_lt_add_of_lt_of_le (mem_ball_zero_iff.1 hx) (hρl s
            ⟨hka.le.trans hs.1, hs.2.trans hbk.le⟩)
      _ ≤ g.r₀ / 2 := by linarith
  have hfr : ∀ p' ≤ P, ∀ k' : ℕ, ∀ t' ∈ Icc a b,
      Analysis.cnormOn V k' (SolutionConstruction.Designed.dtj p' gN t') ≤
      ENNReal.ofReal (Afv p' k' / Λ ^ p' * Λ ^ p') := by
    intro p' hp' k' t' ht'
    rw [div_mul_cancel₀ _ (pow_pos hΛ0 p').ne']
    exact (Analysis.cnormOn_mono_set hVhp k' _).trans
        (hfv p' hp' k' t' ⟨hka.trans_le ht'.1, lt_of_le_of_lt ht'.2 hbk⟩)
  have hα₀r' : ∀ l', 1 ≤ l' → l' ≤ P →
      ∀ t' ∈ Icc a b, ‖iteratedDerivWithin l' (fun s ↦ -T.nodeRel l s) (Ici (T.pl.tIn l)) t'‖ ≤
      Y₀ * Λ ^ l' := by
    intro l' h1 h2 t' ht'
    rw [show (fun s ↦ -T.nodeRel l s) = -(T.nodeRel l) from rfl, iteratedDerivWithin_neg, norm_neg]
    exact hα₀r l' h1 h2 t' ⟨hka.trans_le ht'.1, lt_of_le_of_lt ht'.2 hbk⟩
  have h := nodeRel_deriv_bound_s_pot_6_aux_shiftRows gN V hV (fun s ↦ -T.nodeRel l s) hab hka hbk
      (htk0.trans hka.le) (htIn.trans hka)
    hgNs hα₀ hRV P (fun p' k' ↦ Afv p' k' / Λ ^ p') hY₀ hΛ hfr hα₀r' kTop p hp k hk t ht
  have e : (fun x ↦ iteratedDerivWithin p (fun s ↦ gN s (-T.nodeRel l s + x)) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin p (fun s ↦ if T.pl.tIn l ≤ s then T.pl.uL l s x c else 0)
        (Icc a b) t := by
    cas
  rwa [e] at h

/-- Bound on the older layer transport constants by `acf vt N^k` times explicit factors. -/
private theorem nodeRel_deriv_bound_s_pot_6_aux_ATbound (n : ℕ) {acf vt Nl Ll Λ CL Y₀ Yb0 Yb1 : ℝ}
    (hacf : 0 ≤ acf) (hvt : 0 ≤ vt) (hN : 1 ≤ Nl)
    (hL : 0 ≤ Ll) (hΛ : 1 ≤ Λ) (hCL : 1 ≤ CL) (hLN : Ll * Nl ≤ CL * Λ) (hY₀ : 0 ≤ Y₀)
    (hYb0 : Y₀ ≤ Yb0) (hYb1 : Nl * Y₀ ≤ Yb1)
    (Afv : ℕ → ℕ → ℝ) (hAfv : ∀ p k, p + k ≤ 2 * n + 1 → Afv p k ≤ acf * Ll ^ p * vt * Nl ^ (p + k))
    (p k : ℕ) (hp : p ≤ n) (hk : p + k ≤ 2 * n + 1) :
    ((n : ℝ) + 3) ^ n * (max (Afv p k / Λ ^ p) 0 + ∑ p' ∈ Finset.range p,
      ∑ q ∈ Finset.Icc 1 (p - p'),
        max (Afv p' (k + q) / Λ ^ p') 0 * Y₀ ^ q) * (max 1 Y₀) ^ p ≤
      acf * vt * Nl ^ k * (((n : ℝ) + 3) ^ n * CL ^ n *
        (1 + ((n : ℝ) + 1) ^ 2 * (max 1 Yb1) ^ n) * (max 1 Yb0) ^ n) := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hN0 : 0 ≤ Nl := zero_le_one.trans hN
  have hc0 : (0 : ℝ) ≤ ((n : ℝ) + 3) ^ n := by positivity
  have hbase : ∀ p' k', p' ≤ n → p' + k' ≤ 2 * n + 1 → max (Afv p' k' / Λ ^ p') 0 ≤
      acf * vt * Nl ^ k' * CL ^ n := by
    intro p' k' hp' hk'
    refine max_le ?_ (by positivity)
    rw [div_le_iff₀ (pow_pos hΛ0 p')]
    have hLp : Ll ^ p' * Nl ^ p' ≤ (CL * Λ) ^ p' := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hL hN0) hLN p'
    calc Afv p' k' ≤ acf * Ll ^ p' * vt * Nl ^ (p' + k') := hAfv p' k' hk'
      _ = acf * vt * Nl ^ k' * (Ll ^ p' * Nl ^ p') := by rw [pow_add]; ring
      _ ≤ acf * vt * Nl ^ k' * (CL * Λ) ^ p' := mul_le_mul_of_nonneg_left hLp (by positivity)
      _ = acf * vt * Nl ^ k' * (CL ^ p' * Λ ^ p') := by rw [mul_pow]
      _ ≤ acf * vt * Nl ^ k' * (CL ^ n * Λ ^ p') := by
          refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hCL hp') (pow_nonneg hΛ0.le _))
              (by positivity)
      _ = acf * vt * Nl ^ k' * CL ^ n * Λ ^ p' := by ring
  have hM1 : 1 ≤ max 1 Yb1 := le_max_left _ _
  have hM0 : 1 ≤ max 1 Yb0 := le_max_left _ _
  have hNY : ∀ q ≤ n, Nl ^ q * Y₀ ^ q ≤ (max 1 Yb1) ^ n := fun q hq ↦ by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg hN0 hY₀) (hYb1.trans (le_max_right _ _)) q).trans
        (pow_le_pow_right₀ hM1 hq)
  have hinner : ∑ p' ∈ Finset.range p, ∑ q ∈ Finset.Icc 1 (p - p'),
      max (Afv p' (k + q) / Λ ^ p') 0 * Y₀ ^ q ≤
      ((n : ℝ) + 1) ^ 2 * (acf * vt * Nl ^ k * CL ^ n * (max 1 Yb1) ^ n) := by
    have hterm : ∀ p' ∈ Finset.range p, ∀ q ∈ Finset.Icc 1 (p - p'),
        max (Afv p' (k + q) / Λ ^ p') 0 * Y₀ ^ q ≤
          acf * vt * Nl ^ k * CL ^ n * (max 1 Yb1) ^ n := by
      intro p' hp' q hq
      have hp'p : p' < p := Finset.mem_range.1 hp'
      have hq' := Finset.mem_Icc.1 hq
      calc max (Afv p' (k + q) / Λ ^ p') 0 * Y₀ ^ q ≤ (acf * vt * Nl ^ (k + q) * CL ^ n) * Y₀ ^ q :=
            mul_le_mul_of_nonneg_right (hbase p' (k + q) (by omega) (by omega)) (pow_nonneg hY₀ _)
        _ = acf * vt * Nl ^ k * CL ^ n * (Nl ^ q * Y₀ ^ q) := by rw [pow_add]; ring
        _ ≤ acf * vt * Nl ^ k * CL ^ n * (max 1 Yb1) ^ n :=
          mul_le_mul_of_nonneg_left (hNY q (by omega)) (by positivity)
    have h1 : ∀ p' ∈ Finset.range p, ∑ q ∈ Finset.Icc 1 (p - p'),
        max (Afv p' (k + q) / Λ ^ p') 0 * Y₀ ^ q ≤
        ((n : ℝ) + 1) * (acf * vt * Nl ^ k * CL ^ n * (max 1 Yb1) ^ n) := by
      intro p' hp'
      refine (Finset.sum_le_card_nsmul _ _ _ (hterm p' hp')).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : ((Finset.Icc 1 (p - p')).card : ℝ) = ((p - p' : ℕ) : ℝ) := by simp
      rw [this]; have : ((p - p' : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le p p').trans hp
      linarith
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul, Finset.card_range]
    have hpn : (p : ℝ) ≤ n := by exact_mod_cast hp
    calc (p : ℝ) * (((n : ℝ) + 1) * (acf * vt * Nl ^ k * CL ^ n * (max 1 Yb1) ^ n))
        ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * (acf * vt * Nl ^ k * CL ^ n * (max 1 Yb1) ^ n)) :=
          mul_le_mul_of_nonneg_right (hpn.trans (by linarith)) (by positivity)
      _ = _ := by ring
  have hout : (max 1 Y₀) ^ p ≤ (max 1 Yb0) ^ n :=
    (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le_max le_rfl hYb0) p).trans
      (pow_le_pow_right₀ hM0 hp)
  have hfirst := hbase p k hp hk
  calc ((n : ℝ) + 3) ^ n * (max (Afv p k / Λ ^ p) 0 + ∑ p' ∈ Finset.range p,
      ∑ q ∈ Finset.Icc 1 (p - p'),
        max (Afv p' (k + q) / Λ ^ p') 0 * Y₀ ^ q) * (max 1 Y₀) ^ p
      ≤ ((n : ℝ) + 3) ^ n * (acf * vt * Nl ^ k * CL ^ n + ((n : ℝ) + 1) ^ 2 *
        (acf * vt * Nl ^ k * CL ^ n * (max 1 Yb1) ^ n)) *
          (max 1 Yb0) ^ n := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hfirst hinner) hc0) hout
            (by positivity) (by positivity)
    _ = acf * vt * Nl ^ k * (((n : ℝ) + 3) ^ n * CL ^ n *
        (1 + ((n : ℝ) + 1) ^ 2 * (max 1 Yb1) ^ n) * (max 1 Yb0) ^ n) := by ring

set_option maxHeartbeats 800000 in
-- 233784 heartbeats: 23 `omega`, 12 `simp`, 12 `linarith`; 292-line proof, 66-line statement
/-- The induction step for the node rows: rows `(Kin S) (Kin R)^(l'-1)` up to order `n` give the row
of order `n + 1` with an explicit constant. -/
theorem nodeRel_deriv_bound_s_pot_6_aux_stepW (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (j : ℕ)
    (hsm : StrictMono T.pl.t) (ht0 : T.pl.t 0 = 0) (htT : ∀ k, T.pl.t k < T.pl.Tstar)
    (hone : ∀ n, 1 ≤ T.pl.N n)
    (hlog1 : ∀ m, 1 ≤ m → 1 ≤ Real.log (T.pl.N m))
    (m ks : ℕ) (hm : 1 ≤ m) (hmks : m ≤ ks + 1) {s : ℝ} (hs : s ∈ Ioo (T.pl.t ks) (T.pl.t (ks + 1)))
    (n : ℕ) (hn : n ≤ j + 1)
    (L Ls Ls' Lv Lv' : ℕ → ℝ)
    (hL0 : ∀ l, 1 ≤ l → 0 ≤ L l) (hLs0 : ∀ l, 1 ≤ l → 0 ≤ Ls l) (hLv0 : ∀ l, 1 ≤ l → 0 ≤ Lv l)
    (hLTR : ∀ l, 1 ≤ l → LayerTimeRowsRing Cr Cg K hK χ₀ hχ T j l (L l) (Ls l)
      (Ls' l) (Lv l) (Lv' l))
    (Cb : ℕ → ℕ → ℝ) (Cbm : ℝ) (hCb0 : ∀ p k', 0 ≤ Cb p k')
    (hCbm : ∀ p k', p ≤ j + 1 → k' ≤ j + 2 → Cb p k' ≤ Cbm)
    (hbase : ∀ j' ≤ j + 1, ∀ k' : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ i : Fin 2,
      Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (3 * g.r₀ / 4)) k'
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal (Cb j' k'))
    (Est : ℕ → ℕ → ℝ) (CE : ℝ) (hCE : 0 ≤ CE) (hEst : ∀ p q, p ≤ j + 1 → q ≤ 2 * j + 3 →
      max (Est p q) 0 ≤ CE)
    (hsteer : ∀ j' ≤ j + 1, ∀ k' : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ i : Fin 2,
      Analysis.cnorm k' (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal (Est j' k'))
    (X : ℝ) (hX : 0 ≤ X) (hXE : X ≤ CE)
    (hxrows : ∀ l, 1 ≤ l → l ≤ j + 1 → ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin l T.xc (Ici 0) t‖ ≤ X)
    (E : ℕ → ℝ) (hE0 : ∀ l, 1 ≤ l → 0 ≤ E l)
    (hcwtS : ∀ l, 1 ≤ l → ContDiffOn ℝ ∞ (T.cwt l) (Ico 0 T.pl.Tstar))
    (Kρ : ℝ) (hKρ : 0 ≤ Kρ) (hρm : ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ‖T.nodeRel m t‖ ≤ Kρ * T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m)
    (hρ964 : ∀ l, 1 ≤ l → l ≤ ks + 1 → ∀ u ∈ Icc (T.pl.t ks) (T.pl.t (ks + 1)),
      ‖T.nodeRel l u‖ ≤ 9 / 64 * g.r₀)
    (Y₀ : ℕ → ℝ) (Yb0 Yb1 : ℝ) (hY₀ : ∀ l, 0 ≤ Y₀ l) (hYb0 : ∀ l, 1 ≤ l → l < m → Y₀ l ≤ Yb0)
    (hYb1 : ∀ l, 1 ≤ l → l < m → T.pl.N l * Y₀ l ≤ Yb1)
    {S R envU Kin Sb D4 D3 CL : ℝ} (hS : 0 ≤ S) (hR : 1 ≤ R) (henvR : envU ≤ R) (henv1 : 1 ≤ envU)
    (hKin : 1 ≤ Kin)
    (hSb : 1 ≤ Sb) (hSSb : S ≤ Sb) (hD4 : 0 ≤ D4) (hD3 : 0 ≤ D3) (hCL : 1 ≤ CL)
    (hSenv : envU * (T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m) ≤ S)
    (hNS : ∀ l, 1 ≤ l → l < m → T.pl.N l * S ≤ Sb)
    (hLN : ∀ l, 1 ≤ l → l < m → L l * T.pl.N l ≤ CL * R)
    (hF4 : ∑ l ∈ Finset.Ico 1 m, (∑ n' ∈ Finset.range (2 * j + 5),
        CfR Cr K hK χ₀ hχ T l n' * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l n') * (T.pl.nu l *
          (T.pl.P l).thetaPark * T.pl.N l) ≤ D4 * envU)
    (hnuθ : ∀ l, 1 ≤ l → 0 ≤ T.pl.nu l * (T.pl.P l).thetaPark)
    (hCf0 : ∀ l n', 0 ≤ CfR Cr K hK χ₀ hχ T l n')
    (hα₀ : ∀ l, 1 ≤ l → l < m → ∀ l', 1 ≤ l' → l' ≤ n → ∀ t ∈ Ioo (T.pl.t ks) (T.pl.t (ks + 1)),
      ‖iteratedDerivWithin l' (T.nodeRel l) (Ici (T.pl.tIn l)) t‖ ≤ Y₀ l * (Kin * R) ^ l')
    (hαrows : ∀ l', 1 ≤ l' → l' ≤ n → ∀ t ∈ Ioo (T.pl.t ks) (T.pl.t (ks + 1)),
      ‖iteratedDerivWithin l' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kin * S) * (Kin * R) ^ (l' - 1))
    (hguard : ∀ l, m ≤ l → l ≤ ks + 1 → j ≤ (T.pl.P l).m0)
    (hBy : ∑ l ∈ Finset.Ico m (ks + 2),
      (if l = ks + 1 then Ls' l ^ (n + 1) * Lv' l else (Ls l + E l) ^ n * Lv l) ≤ D3 * S * R ^ n) :
    ‖iteratedDerivWithin (n + 1) (T.nodeRel m) (Ici (T.pl.tIn m)) s‖ ≤
      (2 * ((n : ℝ) + 3) ^ n * Sb ^ n *
        (((n : ℝ) + 3) ^ n * (CE + (n + 1) ^ 2 * CE * (max 1 CE) ^ n) * (max 1 CE) ^ n *
          (4 * (Kρ + 1) + (n + 1) ^ 2 * 2 * Sb ^ n)) +
        2 * ((n : ℝ) + 3) ^ n * Sb ^ n * ((4 * (Kρ + 1) + (n + 1) ^ 2 * 2 * Sb ^ n) *
          (Cbm + (((n : ℝ) + 3) ^ n * CL ^ n *
            (1 + ((n : ℝ) + 1) ^ 2 * (max 1 Yb1) ^ n) * (max 1 Yb0) ^ n) * D4)) + D3) *
        S * (Kin * R) ^ n := by
  set k : ℕ := max ks 1
  have hk1 : 1 ≤ k := le_max_right _ _
  have hksk : ks ≤ k := le_max_left _ _
  obtain ⟨hD, hrun⟩ := hT.run k hk1
  have hNK : T.NodeKinematics k (T.pl.t (k + 1)) := hrun.nodeKin
  have htk0 : 0 ≤ T.pl.t ks := by rw [← ht0]; exact hsm.monotone (Nat.zero_le _)
  have hkk : T.pl.t (ks + 1) ≤ T.pl.t (k + 1) := hsm.monotone (by omega)
  have htT' : T.pl.t (ks + 1) < T.pl.Tstar := htT _
  have htks : T.pl.t ks < T.pl.t (ks + 1) := hsm (by omega)
  have hr := g.r₀_pos
  have hsT : ∀ u ∈ Ioo (T.pl.t ks) (T.pl.t (ks + 1)), u ∈ Ico 0 T.pl.Tstar :=
    fun u hu ↦ ⟨htk0.trans hu.1.le, hu.2.trans htT'⟩
  have hsTc : ∀ u ∈ Icc (T.pl.t ks) (T.pl.t (ks + 1)), u ∈ Ico 0 T.pl.Tstar :=
    fun u hu ↦ ⟨htk0.trans hu.1, lt_of_le_of_lt hu.2 htT'⟩
  have htInm : T.pl.tIn m ≤ T.pl.t ks := by
    change T.pl.t (m - 1) ≤ T.pl.t ks; exact hsm.monotone (by omega)
  have hreg : T.RunRegular k (T.pl.t (k + 1)) := hT.reg k
  obtain ⟨thr4, Kc', hKc', hNring⟩ := hΘ.nring
  have hnear0 := (node_near_ring NStar Cr Cg thr4 Kc' hKc' hNring hΘ.cg T hT).2
  have hnear : ∀ t ∈ Ico 0 T.pl.Tstar, ‖T.xc t‖ ≤ 1e-7 * g.r₀ := fun t ht ↦ (hnear0 t ht).1
  have hg1 : 1 ≤ T.gaugeL Cg m := by
    change 1 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β); unfold Layer.LayerParams.gauge
    have hNm : T.pl.N m = (T.pl.P m).N := by
      unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have h1 : 1 ≤ Real.log (T.pl.P m).N := by rw [← hNm]; exact hlog1 m hm
    exact Real.one_le_rpow h1 (hΘ.cg _ (T.pl.P m).β_pos).le
  have hNg0 : 0 < T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m :=
    mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hone m)) _) (zero_lt_one.trans_le hg1)
  set ρb : ℝ := min ((Kρ + 1) * (T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m)) (g.r₀ / 7)
  have hρb0 : 0 < ρb := lt_min (mul_pos (by linarith) hNg0) (by positivity)
  have hρbR : 2 * ρb ≤ g.r₀ / 3 := by
    have := min_le_right ((Kρ + 1) * (T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m)) (g.r₀ / 7)
    linarith
  have hρbK : ρb ≤ (Kρ + 1) * (T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m) := min_le_left _ _
  have hRf : (0 : ℝ) < g.r₀ / 3 := by positivity
  have hRf2 : g.r₀ / 3 ≤ g.r₀ / 2 := by linarith
  have hαρ : ∀ u ∈ Icc (T.pl.t ks) (T.pl.t (ks + 1)), ‖T.nodeRel m u‖ < ρb := by
    intro u hu
    refine lt_min ?_ ?_
    · have h1 := hρm u (hsTc u hu) (htInm.trans hu.1)
      calc ‖T.nodeRel m u‖ ≤ Kρ * T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m := h1
        _ < (Kρ + 1) * (T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m) := by nlinarith
    · have := hρ964 m hm hmks u hu; linarith
  have hxcS := hΘ.xc
  have hnodeS := hΘ.node m
  have hvs : ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 z.2 c)
      (Icc 0 (T.pl.t (k + 1)) ×ˢ Layer.halfPlaneN g 0) := by
    intro c
    have h := (contDiffOn_euclidean.1 hreg.vSt) c
    exact h.mono fun z hz ↦ ⟨⟨(Set.mem_prod.1 hz).1.1, (Set.mem_prod.1 hz).1.2.trans (by linarith)⟩,
        (Set.mem_prod.1 hz).2⟩
  have hst := hrun.steering
  have hsteer0 : ∀ u ∈ Icc 0 (T.pl.t (k + 1)), T.vSt u (T.xc u) = 0 := by
    intro u hu
    have huT : u ∈ Ico 0 T.pl.Tstar := ⟨hu.1, lt_of_le_of_lt hu.2 (htT _)⟩
    have hx : ‖T.xc u‖ ≤ g.r₀ / 2 := (hnear u huT).trans (by linarith)
    rw [(hst.2 u hu).1]
    exact (ReducedSystem.vSt_eq_rotation_near_node g η hst.1 T.xc T.pl.ψ u hx).2.1
  have hballH : Metric.ball (0 : R2) (g.r₀ / 3) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) := fun y hy ↦ by
    have := PiLp.norm_apply_le y 1; rw [Real.norm_eq_abs] at this
    change -(3 * g.r₀ / 4) < y 1
    linarith [(abs_lt.1 (lt_of_le_of_lt this (mem_ball_zero_iff.1 hy))).1]
  have hcutH : ∀ l, 1 ≤ l → l ≤ ks + 1 →
      ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        if T.pl.tIn l ≤ z.1 then T.pl.uL l z.1 z.2 c else 0)
      (Icc (T.pl.t ks) (T.pl.t (ks + 1)) ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    intro l hl hlk c
    obtain ⟨-, -, hU⟩ := fanBridge_layer_cut NStar Cr Cg thr4 Kc' hKc' hNring hΘ.cg K hK
        χ₀ hχ η hΘ.cutR
      T hT hΘ l hl (k + 1) (by omega) (by omega)
    exact (hU c).mono (Set.prod_mono (fun u hu ↦ (hu.2.trans hkk : u ≤ T.pl.t (k + 1))) subset_rfl)
  have hcutS : ∀ l, l < m →
      ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        if T.pl.tIn l ≤ z.1 then T.pl.uL l z.1 z.2 c else 0)
      (Icc (T.pl.t ks) (T.pl.t (ks + 1)) ×ˢ Metric.ball (0 : R2) (g.r₀ / 3)) := by
    intro l hlm c
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0
      obtain ⟨-, -, hU⟩ := fanBridge_base_jointSmooth NStar Cr Cg K hK χ₀ hχ η T hT
          (T.pl.t (ks + 1)) (lt_of_le_of_lt htk0 htks) htT'
      refine ((hU c).mono (Set.prod_mono
        (fun u hu ↦ ⟨htk0.trans (And.left hu), And.right hu⟩) hballH)).congr
          fun z hz ↦ ?_
      have hz0 : 0 ≤ z.1 := htk0.trans (Set.mem_prod.1 hz).1.1
      have : T.pl.tIn 0 ≤ z.1 := by
        change T.pl.t (0 - 1) ≤ z.1; simp only [Nat.zero_sub]; rw [ht0]; exact hz0
      simp [ite_eq_left this]
    · exact (hcutH l hpos (by omega) c).mono (Set.prod_mono subset_rfl hballH)
  have hyoungS : ∀ l ∈ Finset.Ico m (ks + 2),
      ContDiffOn ℝ ∞ (fun u ↦ T.cwt l u • T.pl.uL l u 0) (Ioo (T.pl.t ks) (T.pl.t (ks + 1))) := by
    intro l hl
    obtain ⟨hml, hlk⟩ := Finset.mem_Ico.1 hl
    have hl1 : 1 ≤ l := hm.trans hml
    have h1 : ContDiffOn ℝ ∞ (T.cwt l) (Ioo (T.pl.t ks) (T.pl.t (ks + 1))) :=
      (hcwtS l hl1).mono fun u hu ↦ hsT u hu
    have h2 := node_deriv_bound_s_pot_6_aux_hUL_layer NStar Cr Cg K hK χ₀ hχ η T hT hΘ l hl1
        k hk1 (by omega)
    exact h1.smul (h2.mono fun u hu ↦
        ⟨lt_of_le_of_lt (show T.pl.t (l - 1) ≤ T.pl.t ks from hsm.monotone (by omega))
          hu.1, hu.2.trans_le hkk⟩)
  have hw : ∀ l, 1 ≤ l → l ≤ ks → ∀ u ∈ Ioo (T.pl.t ks) (T.pl.t (ks + 1)), T.cwt l u = 1 :=
    fun l hl hlk u hu ↦
    cwt_old_eq_one_ring NStar Cr Cg K hK χ₀ hχ η T hT l hl u
      ((hsm.monotone hlk).trans hu.1.le) (hsT u hu).2
  have hw0 : ∀ u, T.cwt 0 u = 1 := fun u ↦ T.cwt_zero_eq u
  set Λ : ℝ := Kin * R with hΛdef
  have hΛ1 : 1 ≤ Λ := by rw [hΛdef]; nlinarith
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ1
  have hRΛ : R ≤ Λ := by rw [hΛdef]; nlinarith
  set Afv : ℕ → ℕ → ℕ → ℝ :=
    fun l p k' ↦ CfR Cr K hK χ₀ hχ T l (p + k') * Real.log (T.pl.N l) ^
        CfR Cr K hK χ₀ hχ T l (p + k') *
    L l ^ p * T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l ^ ((p + k' : ℕ) : ℝ) with hAfvdef
  set AT : ℕ → ℕ → ℕ → ℝ := fun l p k' ↦ if l = 0 then Cb p k' / Λ ^ p else
    ((n : ℝ) + 3) ^ n * (max (Afv l p k' / Λ ^ p) 0 + ∑ p' ∈ Finset.range p,
        ∑ q ∈ Finset.Icc 1 (p - p'),
      max (Afv l p' (k' + q) / Λ ^ p') 0 * Y₀ l ^ q) * (max 1 (Y₀ l)) ^ p with hATdef
  have hAT0 : ∀ l p k', 0 ≤ AT l p k' := by
    intro l p k'
    simp only [hATdef]
    split_ifs
    · exact div_nonneg (hCb0 p k') (pow_nonneg hΛ0.le _)
    · refine mul_nonneg (mul_nonneg (by positivity) (add_nonneg (le_max_right _ _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (le_max_right _ _) (pow_nonneg (hY₀ l) _)))) ?_
      exact pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hballS : ∀ t ∈ Ico 0 T.pl.Tstar, Metric.ball (0 : R2) (g.r₀ / 3) ⊆
      Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro t ht x hx
    refine ⟨?_, hballH hx⟩
    have hx1 : |x 1| < g.r₀ / 3 := by
      have := PiLp.norm_apply_le x 1
      rw [Real.norm_eq_abs] at this
      exact lt_of_le_of_lt this (mem_ball_zero_iff.1 hx)
    have hc1 : |T.xc t 1| ≤ 1e-7 * g.r₀ := by
      have := PiLp.norm_apply_le (T.xc t) 1
      rw [Real.norm_eq_abs] at this
      exact this.trans (hnear t ht)
    change 0 < g.radN (T.xc t) x
    have h1 := (abs_lt.1 hx1).1; have h2 := (abs_le.1 hc1).1
    simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr, PiLp.add_apply]; nlinarith [hr]
  have hfvT : ∀ l, l < m → ∀ c : Fin 2, ∀ a' b' : ℝ, T.pl.t ks < a' → a' < b' →
      b' < T.pl.t (ks + 1) →
      ∀ p ≤ n, ∀ k' ≤ n + 1, ∀ t ∈ Icc a' b',
        Analysis.cnormOn (Metric.ball (0 : R2) (g.r₀ / 3)) k'
          (fun x ↦ iteratedDerivWithin p (fun s ↦
            (if T.pl.tIn l ≤ s then T.pl.uL l s x c else 0)) (Icc a' b') t) ≤
          ENNReal.ofReal (AT l p k' * Λ ^ p) := by
    intro l hlm c a' b' hka hab hbk p hp k' hk' t ht
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0
      have hslice : ∀ x ∈ Metric.ball (0 : R2) (g.r₀ / 3),
          ContDiffOn ℝ ∞ (fun u ↦ (if T.pl.tIn 0 ≤ u then T.pl.uL 0 u x c else 0))
          (Ioo (T.pl.t ks) (T.pl.t (ks + 1))) := fun x hx ↦
        ((hcutS 0 hlm c).comp (contDiffOn_id.prodMk contDiffOn_const) (fun u hu ↦
          ⟨⟨(And.left hu).le, (And.right hu).le⟩, hx⟩)).mono subset_rfl
      have := nodeRel_deriv_bound_s_pot_6_aux_fieldRows (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y c else 0) hab htk0 hka hbk
        (S := fun t ↦ Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (3 * g.r₀ / 4))
        (fun t ht ↦ hballS t (hsTc t ⟨hka.le.trans ht.1, (lt_of_le_of_lt ht.2 hbk).le⟩))
          hslice (Cb) n
        (fun p hp k' t ht ↦ hbase p (hp.trans hn) k' t
          (hsTc t ⟨hka.le.trans ht.1, (lt_of_le_of_lt ht.2 hbk).le⟩) c) hΛ0 p hp k' t ht
      simpa [hATdef] using this
    · have hl1 : 1 ≤ l := hpos
      have hlks : l ≤ ks := by omega
      have htInl : T.pl.tIn l < T.pl.t ks := by
        change T.pl.t (l - 1) < T.pl.t ks; exact hsm (by omega)
      have hαl : ContDiffOn ℝ ∞ (T.nodeRel l) (Icc (T.pl.t ks) (T.pl.t (ks + 1))) :=
        ((hΘ.node l).mono
          fun u hu ↦ ⟨htInl.le.trans (And.left hu), lt_of_le_of_lt (And.right hu) htT'⟩).sub
          (hxcS.mono fun u hu ↦ hsTc u hu)
      have h := nodeRel_deriv_bound_s_pot_6_aux_olderRows T l c htk0 htInl
          (hcutH l hl1 (by omega) c) hαl
        (hρ964 l hl1 (by omega)) n (Afv l)
        (fun p hp k' t ht ↦ by
          have := (hLTR l hl1).fieldV p (hp.trans hn) k' t (hsT t ht) (htInl.trans ht.1) c
          simpa [hAfvdef] using this)
        (hY₀ l) hΛ1 (fun l' h1 h2 t ht ↦ hα₀ l hl1 hlm l' h1 h2 t ht) (n + 1) a' b' hka hab hbk
              p hp k' hk' t ht
      have hl0 : l ≠ 0 := by omega
      simpa [hATdef, hl0] using h
  have hyoung : ∀ l ∈ Finset.Ico m (ks + 2),
      ‖iteratedDerivWithin n (fun u ↦ T.cwt l u • T.pl.uL l u 0) (Ici 0) s‖ ≤
      (if l = ks + 1 then Ls' l ^ (n + 1) * Lv' l else (Ls l + E l) ^ n * Lv l) := by
    intro l hl
    obtain ⟨hml, hlk⟩ := Finset.mem_Ico.1 hl
    have hl1 : 1 ≤ l := hm.trans hml
    have htIn : T.pl.tIn l < s :=
      lt_of_le_of_lt (show T.pl.t (l - 1) ≤ T.pl.t ks from hsm.monotone (by omega)) hs.1
    have hnv := (hLTR l hl1).nodeVel (hguard l hml (by omega)) n hn s (hsT s hs) htIn
    have hLsE : Ls l ^ n ≤ (Ls l + E l) ^ n :=
      pow_le_pow_left₀ (hLs0 l hl1) (by linarith [hE0 l hl1]) n
    by_cases hlive : l = ks + 1
    · rw [ite_eq_left hlive]
      have hslt : s < T.pl.t l := by rw [hlive]; exact hs.2
      exact hnv.2 hslt
    · rw [ite_eq_right hlive]
      have hle : T.pl.t l ≤ s := (hsm.monotone (show l ≤ ks by omega)).trans hs.1.le
      exact (hnv.1 hle).trans (mul_le_mul_of_nonneg_right hLsE (hLv0 l hl1))
  have hYα0 : 0 ≤ S / R := div_nonneg hS (zero_le_one.trans hR)
  have hαrows' : ∀ l', 1 ≤ l' → l' ≤ n → ∀ t ∈ Ioo (T.pl.t ks) (T.pl.t (ks + 1)),
      ‖iteratedDerivWithin l' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ S / R * Λ ^ l' := by
    intro l' h1 h2 t ht
    refine (hαrows l' h1 h2 t ht).trans (le_of_eq ?_)
    have hR0 : R ≠ 0 := by positivity
    obtain ⟨q, rfl⟩ : ∃ q, l' = q + 1 := ⟨l' - 1, by omega⟩
    rw [Nat.add_sub_cancel, hΛdef, pow_succ, mul_pow]
    field_simp
  have hTS := nodeRel_deriv_bound_s_pot_6_aux_towerStep T k ks m hksk hm hmks hNK hsm ht0 (htT _) hs
      n hnear hρb0 hRf2 hρbR hαρ
    hYα0 hΛ1 hxcS hnodeS hvs hsteer0 hcutS hyoungS hw hw0 AT hAT0 hfvT Est
    (fun p hp k' t ht c ↦ hsteer p (hp.trans hn) k' t ht c) X hX (fun l h1 h2 t ht ↦
      hxrows l h1 (h2.trans hn) t ht)
    (fun l ↦ if l = ks + 1 then Ls' l ^ (n + 1) * Lv' l else (Ls l + E l) ^ n * Lv l) hyoung hαrows'
  refine hTS.trans ?_
  set acf : ℕ → ℝ := fun l ↦ ∑ n' ∈ Finset.range (2 * j + 5),
      CfR Cr K hK χ₀ hχ T l n' * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l n' with hacf
  have hlg0 : ∀ l, 1 ≤ l → 0 ≤ Real.log (T.pl.N l) := fun l hl ↦ zero_le_one.trans (hlog1 l hl)
  have hacf0 : ∀ l, 1 ≤ l → 0 ≤ acf l := fun l hl ↦
    Finset.sum_nonneg fun n' _ ↦ mul_nonneg (hCf0 l n') (Real.rpow_nonneg (hlg0 l hl) _)
  set al : ℕ → ℝ := fun l ↦ if 1 ≤ l then acf l * (T.pl.nu l * (T.pl.P l).thetaPark) else 0 with hal
  have hal0 : ∀ l, 0 ≤ al l := by
    intro l; simp only [hal]; split_ifs with h
    · exact mul_nonneg (hacf0 l h) (hnuθ l h)
    · exact le_rfl
  set CT : ℝ := ((n : ℝ) + 3) ^ n * CL ^ n * (1 + ((n : ℝ) + 1) ^ 2 * (max 1 Yb1) ^ n) *
      (max 1 Yb0) ^ n with hCTdef
  have hCT1 : 1 ≤ CT := by
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 3) ^ n :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have h2 : (1 : ℝ) ≤ CL ^ n := one_le_pow₀ hCL
    have h3 : (1 : ℝ) ≤ 1 + ((n : ℝ) + 1) ^ 2 * (max 1 Yb1) ^ n := by
      have : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * (max 1 Yb1) ^ n := by positivity
      linarith
    have h4 : (1 : ℝ) ≤ (max 1 Yb0) ^ n := one_le_pow₀ (le_max_left _ _)
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
      _ ≤ CT := by rw [hCTdef]; gcongr
  have hF4' : ∑ l ∈ Finset.Ico 1 m, al l * T.pl.N l ≤ D4 * envU := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l hl ↦ ?_)) hF4
    have hl1 : 1 ≤ l := (Finset.mem_Ico.1 hl).1
    simp only [hal, ite_eq_left hl1, hacf]; ring
  have hATb : ∀ l, 1 ≤ l → l < m → ∀ p q, p ≤ n → q ≤ n + 1 →
      AT l p q ≤ al l * T.pl.N l ^ q * CT := by
    intro l hl hlm p q hp hq
    have hl0 : l ≠ 0 := by omega
    have hAfv : ∀ p' k', p' + k' ≤ 2 * n + 1 →
        Afv l p' k' ≤ acf l * L l ^ p' * (T.pl.nu l * (T.pl.P l).thetaPark) * T.pl.N l ^
        (p' + k') := by
      intro p' k' hpk
      have hmem : p' + k' ∈ Finset.range (2 * j + 5) := Finset.mem_range.2 (by omega)
      have hone_le : CfR Cr K hK χ₀ hχ T l (p' + k') * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l
          (p' + k') ≤ acf l :=
        Finset.single_le_sum (f := fun n' ↦
          CfR Cr K hK χ₀ hχ T l n' * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l n')
          (fun n' _ ↦ mul_nonneg (hCf0 l n') (Real.rpow_nonneg (hlg0 l hl) _)) hmem
      have hNpow : T.pl.N l ^ ((p' + k' : ℕ) : ℝ) = T.pl.N l ^ (p' + k') := Real.rpow_natCast _ _
      simp only [hAfvdef, hNpow]
      have h0 : 0 ≤ L l ^ p' * (T.pl.nu l * (T.pl.P l).thetaPark) * T.pl.N l ^ (p' + k') :=
        mul_nonneg (mul_nonneg (pow_nonneg (hL0 l hl) _) (hnuθ l hl))
          (pow_nonneg (zero_le_one.trans (hone l)) _)
      calc _ = (CfR Cr K hK χ₀ hχ T l (p' + k') * Real.log (T.pl.N l) ^
            CfR Cr K hK χ₀ hχ T l (p' + k')) *
            (L l ^ p' * (T.pl.nu l * (T.pl.P l).thetaPark) * T.pl.N l ^ (p' + k')) := by ring
        _ ≤ acf l * (L l ^ p' * (T.pl.nu l * (T.pl.P l).thetaPark) * T.pl.N l ^ (p' + k')) :=
          mul_le_mul_of_nonneg_right hone_le h0
        _ = _ := by ring
    have hb := nodeRel_deriv_bound_s_pot_6_aux_ATbound n (hacf0 l hl) (hnuθ l hl) (hone l)
        (hL0 l hl) hΛ1 hCL
      ((hLN l hl hlm).trans (mul_le_mul_of_nonneg_left hRΛ (zero_le_one.trans hCL))) (hY₀ l)
        (hYb0 l hl hlm) (hYb1 l hl hlm)
      (Afv l) hAfv p q hp (by omega)
    simp only [hATdef, ite_eq_right hl0, hal, ite_eq_left hl, hCTdef]
    calc _ ≤ acf l * (T.pl.nu l * (T.pl.P l).thetaPark) * T.pl.N l ^ q *
          (((n : ℝ) + 3) ^ n * CL ^ n *
            (1 + ((n : ℝ) + 1) ^ 2 * (max 1 Yb1) ^ n) * (max 1 Yb0) ^ n) := hb
      _ = _ := by ring
  have hAT0' : ∀ p q, p ≤ n → q ≤ n + 1 → AT 0 p q ≤ Cbm := by
    intro p q hp hq
    simp only [hATdef, ite_eq_left rfl]
    exact (div_le_self (hCb0 p q) (one_le_pow₀ hΛ1)).trans (hCbm p q (hp.trans hn) (by omega))
  have hρS : ρb * envU ≤ (Kρ + 1) * S := by
    calc ρb * envU ≤ (Kρ + 1) * (T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m) * envU :=
          mul_le_mul_of_nonneg_right hρbK (zero_le_one.trans henv1)
      _ = (Kρ + 1) * (envU * (T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m)) := by ring
      _ ≤ (Kρ + 1) * S := mul_le_mul_of_nonneg_left hSenv (by linarith)
  have hA := nodeRel_deriv_bound_s_pot_6_aux_arith n m ks hm hS hR henvR henv1 hKin hSb hSSb hρb0.le
      hρS (by linarith) hD4 hD3 hCT1
    ((hCb0 0 0).trans (hCbm 0 0 (Nat.zero_le _) (Nat.zero_le _))) hCE T.pl.N al hone hal0 hNS hF4'
      AT hATb hAT0' Est X hX
    (fun p q hp hq ↦ hEst p q (hp.trans hn) (by omega)) hXE
    (fun l ↦ if l = ks + 1 then Ls' l ^ (n + 1) * Lv' l else (Ls l + E l) ^ n * Lv l) hBy
  exact hA

end SolutionConstruction
end Ring
end EulerBlowup
