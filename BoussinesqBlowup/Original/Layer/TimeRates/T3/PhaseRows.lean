/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Layer.TimeRates.T3.PhaseRows.Amplitudes

/-!
# Time rows of the quadratic pair products

Bounds the time derivatives of the pair products `W · (∇h + σ h' c₂ ∇X)` of the quadratic term by
Leibniz sums of the rows of their factors (`timeRows_quad_pres_aux_core`). It also gives the time
rows of `q * ∂ᵢ X` with the frozen rate (`PhaseRows0.frozen_Frows`) and of `N ^ 2 |∇ φ_l| ^ 2 Q`
for a kernel family `Q` (`PhaseRows0.gradSq_mul_kernel_rows`). The time rows of envelopes, phases,
reciprocals and oscillating products are in `BoussinesqBlowup.Layer.TimeRates.T3.PhaseRows.Leibniz`,
and the time rows of the amplitudes `parA` are in
`BoussinesqBlowup.Layer.TimeRates.T3.PhaseRows.Amplitudes`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- The Leibniz bound of a pair product `W · (∇h + σ h' c₂ ∇X)` of the quadratic term, with
`|σ| ≤ 1` and envelopes `h`, `h'` supported in the ball of radius `ℓ'`. When `W · ∇X = Wp · ∇X`, the
product is jointly smooth and its derivatives are at most the Leibniz sum of the rows `Bw` of `W`
against the rows `G λ` of `∇h`, plus `c₂` times the Leibniz sum of the rows `G` of `h'` against
those of `Wp · ∇X`, built from the rows `Bp` of `Wp` and `cX R ^ n` of `∇X`. -/
theorem timeRows_quad_pres_aux_core {a b : ℝ} (hab : a < b) {ℓ' : ℝ} (hℓ : 0 < ℓ') (m n : ℕ)
    (lam : ℝ) (hlam : 1 ≤ lam)
    (W Wp : Fin 2 → ℝ → R2 → ℝ) (h h' X : ℝ → R2 → ℝ) (σ c₂ : ℝ) (hσ : |σ| ≤ 1) (hc₂ : 0 ≤ c₂)
    (hWs : ∀ k, EnvSmooth (Icc a b) (W k)) (hWps : ∀ k, EnvSmooth (Icc a b) (Wp k))
    (hhs : EnvSmooth (Icc a b) h) (hh's : EnvSmooth (Icc a b) h') (hXs : EnvSmooth (Icc a b) X)
    (hsupp : ∀ s ∈ Icc a b, tsupport (h s) ⊆ Metric.ball (0 : R2) ℓ' ∧
      tsupport (h' s) ⊆ Metric.ball (0 : R2) ℓ')
    (hpar : ∀ s ∈ Icc a b, ∀ x : R2,
      W 0 s x * pd 0 (X s) x + W 1 s x * pd 1 (X s) x = Wp 0 s x * pd 0 (X s) x +
        Wp 1 s x * pd 1 (X s) x)
    (t : ℝ) (ht : t ∈ Icc a b) (Bw Bp G : ℕ → ℝ) (cX R : ℝ)
    (hBw0 : ∀ i ≤ n, 0 ≤ Bw i) (hBp0 : ∀ i ≤ n, 0 ≤ Bp i) (hG0 : ∀ i ≤ n, 0 ≤ G i)
    (hcX : 0 ≤ cX) (hR : 0 ≤ R)
    (hWb : ∀ n' ≤ n, ∀ (k : Fin 2) (v : List (Fin 2)), v.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ W k s x) (Icc a b) t) y| ≤
          Bw n' * lam ^ v.length)
    (hWpb : ∀ n' ≤ n, ∀ (k : Fin 2) (v : List (Fin 2)), v.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ Wp k s x) (Icc a b) t) y| ≤
          Bp n' * lam ^ v.length)
    (hhb : ∀ n' ≤ n, ∀ (v : List (Fin 2)), v.length ≤ m + 1 → ∀ y : R2,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ h s x) (Icc a b) t) y| ≤
          G n' * lam ^ v.length)
    (hh'b : ∀ n' ≤ n, ∀ (v : List (Fin 2)), v.length ≤ m + 1 → ∀ y : R2,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ h' s x) (Icc a b) t) y| ≤
          G n' * lam ^ v.length)
    (hXb : ∀ n' ≤ n, ∀ (k : Fin 2) (v : List (Fin 2)), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin n' (fun s ↦ pd k (X s) x) (Icc a b) t) y| ≤
        cX * R ^ n' * lam ^ v.length) :
    EnvSmooth (Icc a b) (fun s x ↦ W 0 s x * (pd 0 (h s) x + σ * (h' s x * (c₂ * pd 0 (X s) x))) +
        W 1 s x * (pd 1 (h s) x + σ * (h' s x * (c₂ * pd 1 (X s) x)))) ∧
    ∀ w : List (Fin 2), w.length ≤ m → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
          (fun s ↦ W 0 s x * (pd 0 (h s) x + σ * (h' s x * (c₂ * pd 0 (X s) x))) +
            W 1 s x * (pd 1 (h s) x + σ * (h' s x * (c₂ * pd 1 (X s) x)))) (Icc a b) t) y| ≤
        (2 * (2 ^ m * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Bw i * (G (n - i) * lam)) +
          c₂ * (2 ^ m * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * G j *
            (2 * (2 ^ m * ∑ i ∈ Finset.range (n - j + 1),
              ((n - j).choose i : ℝ) * Bp i * (cX * R ^ (n - j - i)))))) *
          lam ^ w.length := by
  have hlam0 : 0 ≤ lam := by linarith
  have hS : IsOpen (Metric.ball (0 : R2) (2 * ℓ')) := Metric.isOpen_ball
  have hpdh : ∀ k, EnvSmooth (Icc a b) (fun s x ↦ pd k (h s) x) :=
    fun k ↦ timeRows_recip_aux_pd h hhs k
  have hpdX : ∀ k, EnvSmooth (Icc a b) (fun s x ↦ pd k (X s) x) :=
    fun k ↦ timeRows_recip_aux_pd X hXs k
  set F : ℝ → R2 → ℝ := fun s x ↦ W 0 s x * (pd 0 (h s) x + σ * (h' s x * (c₂ * pd 0 (X s) x))) +
    W 1 s x * (pd 1 (h s) x + σ * (h' s x * (c₂ * pd 1 (X s) x))) with hF
  set T : Fin 2 → ℝ → R2 → ℝ := fun k s x ↦ W k s x * pd k (h s) x
  set I : Fin 2 → ℝ → R2 → ℝ := fun k s x ↦ Wp k s x * pd k (X s) x
  set J : ℝ → R2 → ℝ := fun s x ↦ h' s x * (1 * I 0 s x + 1 * I 1 s x)
  set F' : ℝ → R2 → ℝ := fun s x ↦ 1 * (1 * T 0 s x + 1 * T 1 s x) + (σ * c₂) * J s x
  have hFF' : ∀ s ∈ Icc a b, ∀ x : R2, F s x = F' s x := by grind
  have hFs : EnvSmooth (Icc a b) F :=
    ((hWs 0).mul ((hpdh 0).add
      (contDiffOn_const.mul (hh's.mul (contDiffOn_const.mul (hpdX 0)))))).add
      ((hWs 1).mul ((hpdh 1).add (contDiffOn_const.mul (hh's.mul (contDiffOn_const.mul (hpdX 1))))))
  refine ⟨hFs, ?_⟩
  obtain ⟨AT, hAT⟩ : ∃ AT : ℝ, AT = 2 ^ m * ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * Bw i * (G (n - i) * lam) :=
    ⟨_, rfl⟩
  have hsumT0 : 0 ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Bw i * (G (n - i) * lam) :=
    Finset.sum_nonneg fun i hi ↦ by
      have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      exact mul_nonneg (mul_nonneg (by positivity) (hBw0 i hi'))
          (mul_nonneg (hG0 _ (Nat.sub_le _ _)) hlam0)
  have hTb : ∀ k, ∀ w : List (Fin 2), w.length ≤ m → ∀ y ∈ (univ : Set R2),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ T k s x) (Icc a b) t) y| ≤
          AT * lam ^ w.length := by
    intro k w hw y _
    have hpdb : ∀ n' ≤ n, ∀ v : List (Fin 2), v.length ≤ m → ∀ z ∈ (univ : Set R2),
        |iteratedPartialDeriv v (fun x ↦
            iteratedDerivWithin n' (fun s ↦ pd k (h s) x) (Icc a b) t) z| ≤
          (G n' * lam) * lam ^ v.length := by
      intro n' hn' v hv z _
      rw [show (fun x ↦ iteratedDerivWithin n' (fun s ↦ pd k (h s) x) (Icc a b) t) =
          fun x ↦ iteratedDerivWithin n' (fun s ↦ iteratedPartialDeriv [k] (h s) x)
            (Icc a b) t from rfl,
        timeRows_parA_aux_appw hab n' t ht v [k] h hhs z]
      have hb := hhb n' hn' (v ++ [k]) (by simp; omega) z
      calc _ ≤ G n' * lam ^ (v ++ [k]).length := hb
        _ = (G n' * lam) * lam ^ v.length := by
          rw [List.length_append, List.length_singleton, pow_succ]; ring
    have key := timeRows_quad_pres_aux_leib2 hab isOpen_univ (W k) (fun s x ↦ pd k (h s) x)
        (hWs k) (hpdh k) n m
      Bw (fun i ↦ G i * lam) lam t ht (fun n' hn' v hv z _ ↦ hWb n' hn' k v hv z) hpdb w
        hw y (mem_univ _)
    refine key.trans ?_
    have h2 : (2 : ℝ) ^ w.length ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hw
    rw [hAT]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hsumT0) (pow_nonneg hlam0 _)
  obtain ⟨AI, hAI⟩ : ∃ AI : ℕ → ℝ, AI = fun n' ↦ 2 ^ m * ∑ i ∈ Finset.range (n' + 1),
      (n'.choose i : ℝ) * Bp i * (cX * R ^ (n' - i)) := ⟨_, rfl⟩
  have hAI0 : ∀ n' ≤ n, 0 ≤ AI n' := fun n' hn' ↦ by
    rw [hAI]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi ↦ by
      have hi' : i ≤ n' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      exact mul_nonneg (mul_nonneg (by positivity) (hBp0 i (hi'.trans hn'))) (by positivity))
  have hIb : ∀ k, ∀ n' ≤ n, ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin n' (fun s ↦ I k s x) (Icc a b) t) y| ≤
          AI n' * lam ^ v.length := by
    intro k n' hn' v hv y hy
    have key := timeRows_quad_pres_aux_leib2 hab hS (Wp k) (fun s x ↦ pd k (X s) x)
        (hWps k) (hpdX k) n' m
      Bp (fun i ↦ cX * R ^ i) lam t ht (fun n'' hn'' v' hv' z _ ↦
        hWpb n'' (hn''.trans hn') k v' hv' z)
      (fun n'' hn'' v' _ z hz ↦ hXb n'' (hn''.trans hn') k v' z hz) v hv y hy
    refine key.trans ?_
    rw [hAI]
    have h2 : (2 : ℝ) ^ v.length ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hv
    have hs0 : 0 ≤ ∑ i ∈ Finset.range (n' + 1), (n'.choose i : ℝ) * Bp i * (cX * R ^ (n' - i)) :=
      Finset.sum_nonneg fun i hi ↦ by
        have hi' : i ≤ n' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        exact mul_nonneg (mul_nonneg (by positivity) (hBp0 i (hi'.trans hn'))) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hs0) (pow_nonneg hlam0 _)
  have hIIs : EnvSmooth (Icc a b) (fun s x ↦ 1 * I 0 s x + 1 * I 1 s x) :=
    (timeRows_quad_pres_aux_lin2 hab (S := Metric.ball (0 : R2) (2 * ℓ')) (I 0) (I 1)
      ((hWps 0).mul (hpdX 0))
      ((hWps 1).mul (hpdX 1)) 1 1 n m (AI n) (AI n) lam t ht (hIb 0 n le_rfl) (hIb 1 n le_rfl)).1
  have hIIb : ∀ n' ≤ n, ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin n' (fun s ↦ 1 * I 0 s x + 1 * I 1 s x) (Icc a b) t) y| ≤
        (2 * AI n') * lam ^ v.length := by
    intro n' hn' v hv y hy
    have h2 :=
      (timeRows_quad_pres_aux_lin2 hab (S := Metric.ball (0 : R2) (2 * ℓ')) (I 0) (I 1)
          ((hWps 0).mul (hpdX 0))
      ((hWps 1).mul (hpdX 1)) 1 1 n' m (AI n') (AI n') lam t ht (hIb 0 n' hn')
        (hIb 1 n' hn')).2 v hv y hy
    refine h2.trans (le_of_eq ?_)
    rw [abs_one]; ring
  have hJs : EnvSmooth (Icc a b) J := hh's.mul hIIs
  obtain ⟨AJ, hAJ⟩ : ∃ AJ : ℝ, AJ = 2 ^ m * ∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℝ) * G j * (2 * AI (n - j)) :=
    ⟨_, rfl⟩
  have hsumJ0 : 0 ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * G j * (2 * AI (n - j)) :=
    Finset.sum_nonneg fun j hj ↦ by
      have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      exact mul_nonneg (mul_nonneg (by positivity) (hG0 j hj'))
          (mul_nonneg (by norm_num) (hAI0 _ (Nat.sub_le _ _)))
  have hJb : ∀ w : List (Fin 2), w.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ J s x) (Icc a b) t) y| ≤
          AJ * lam ^ w.length := by
    intro w hw y hy
    have key := timeRows_quad_pres_aux_leib2 hab hS h' (fun s x ↦
        1 * I 0 s x + 1 * I 1 s x) hh's hIIs n m
      G (fun n' ↦ 2 * AI n') lam t ht (fun n' hn' v hv z _ ↦
        hh'b n' hn' v (by omega) z) hIIb w hw y hy
    refine key.trans ?_
    have h2 : (2 : ℝ) ^ w.length ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hw
    rw [hAJ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hsumJ0) (pow_nonneg hlam0 _)
  have hTT := timeRows_quad_pres_aux_lin2 hab (S := Metric.ball (0 : R2) (2 * ℓ')) (T 0) (T 1)
    ((hWs 0).mul (hpdh 0)) ((hWs 1).mul (hpdh 1)) 1 1 n m AT AT lam t ht
    (fun w hw y _ ↦ hTb 0 w hw y (mem_univ _)) (fun w hw y _ ↦ hTb 1 w hw y (mem_univ _))
  have hF'b := timeRows_quad_pres_aux_lin2 hab (S := Metric.ball (0 : R2) (2 * ℓ')) _ J hTT.1
      hJs 1 (σ * c₂) n m
    (|1| * AT + |1| * AT) AJ lam t ht hTT.2 hJb
  have hFd : (fun x ↦ iteratedDerivWithin n (fun s ↦ F s x) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ F' s x) (Icc a b) t := by
    funext x; exact iteratedDerivWithin_congr (fun s hs ↦ hFF' s hs x) ht
  intro w hw y
  have hAT0 : 0 ≤ AT := by rw [hAT]; exact mul_nonneg (by positivity) hsumT0
  have hAJ0 : 0 ≤ AJ := by rw [hAJ]; exact mul_nonneg (by positivity) hsumJ0
  have hσc : |σ * c₂| ≤ c₂ := by rw [abs_mul, abs_of_nonneg hc₂]; exact mul_le_of_le_one_left hc₂ hσ
  have hcoef : |1| * (|1| * AT + |1| * AT) + |σ * c₂| * AJ ≤ 2 * AT + c₂ * AJ := by
    rw [abs_one]
    nlinarith [mul_le_mul_of_nonneg_right hσc hAJ0]
  have hrhs0 : 0 ≤ (2 * AT + c₂ * AJ) * lam ^ w.length :=
    mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hAT0) (mul_nonneg hc₂ hAJ0))
      (pow_nonneg hlam0 _)
  change |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ F s x) (Icc a b) t) y| ≤ _
  by_cases hy : y ∈ Metric.ball (0 : R2) (2 * ℓ')
  · have key : |iteratedPartialDeriv w (fun x ↦
        iteratedDerivWithin n (fun s ↦ F s x) (Icc a b) t) y| ≤
        (2 * AT + c₂ * AJ) * lam ^ w.length := by
      rw [hFd]
      exact (hF'b.2 w hw y hy).trans (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hlam0 _))
    rw [hAT, hAJ] at key
    simp only [hAI] at key
    exact key
  · have hF0 : ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' → F s x = 0 := by
      intro s hs x hx
      have h1 : ∀ k, pd k (h s) x = 0 :=
        fun k ↦ lerayQ_ker_auxPdZero (h s) x (fun hx' ↦ hx ((hsupp s hs).1 hx')) k
      have h2 : h' s x = 0 := image_eq_zero_of_notMem_tsupport (fun hx' ↦ hx ((hsupp s hs).2 hx'))
      simp only [hF, h1, h2]; ring
    rw [timeRows_parA_aux_offV F ℓ' hℓ hF0 n t ht w y fun h ↦
        hy (Metric.ball_subset_ball (by linarith) h), abs_zero]
    rw [hAT, hAJ] at hrhs0
    simp only [hAI] at hrhs0
    exact hrhs0

/-- Time rows of `q * ∂ᵢ X` with the frozen rate `Θ ^ n`. -/
theorem PhaseRows0.frozen_Frows (jm m : ℕ) : ∃ KF : ℝ, 0 ≤ KF ∧ ∃ eF : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      PhaseRows0 X a b γ CX ℓ' → PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      ∀ (q : ℝ → R2 → ℝ), EnvSmooth (Icc a b) q →
      (∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), q t y * gradSq (X t) y = 1) →
      (∀ t ∈ Icc a b, ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), |q t y| ≤ 9) →
      ∀ (i : Fin 2), ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ m →
        ∀ y ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n (fun s ↦ q s x * pd i (X s) x) (Icc a b) t) y| ≤
          KF * (2 * γ + CX + Ξ₀) ^ eF * μ ^ w.length * Θ ^ n := by
  obtain ⟨Q, hQ, e, hrec⟩ := timeRows_recip jm m
  refine ⟨2 ^ jm * 2 ^ m * Q * (9 * 2 ^ (m + 1) * 2 ^ jm) ^ e, by positivity, 2 * e + 1, ?_⟩
  intro a b hab X γ CX ℓ' Ξ₀ μ Θ hX hXr q hq hprod hq9 i n hn t ht w hw y hy
  have hXs := hXr.1
  have hΞ := hXr.2.1
  have hμ := hXr.2.2.1
  have hΘ := hXr.2.2.2.1
  have hγ := hX.one_le_γ
  have hCX := hX.CX_pos
  have hℓ := hX.ℓ'_pos
  have hBc1 : 1 ≤ 2 * γ + CX + Ξ₀ := by linarith
  have hVS : Metric.ball (0 : R2) (3 / 2 * ℓ') ⊆ Metric.ball 0 (2 * ℓ') :=
    Metric.ball_subset_ball (by linarith)
  obtain ⟨hgsS, hgsR⟩ := PhaseRows0.frozen_rowsGs hab X γ CX ℓ' Ξ₀ μ Θ jm hX hXr
  set B : ℝ := 9 * 2 ^ (m + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2 with hBdef
  have hB9 : 9 ≤ B := by
    have h1 : (1 : ℝ) ≤ 2 ^ (m + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (by norm_num)))
        (one_le_pow₀ hBc1)
    have : B = 9 * (2 ^ (m + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2) := by rw [hBdef]; ring
    rw [this]; nlinarith
  have hB1 : 1 ≤ B := by linarith
  have hfB : ∀ n' ≤ jm, ∀ t' ∈ Icc a b, ∀ w' : List (Fin 2), w'.length ≤ m →
      ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'),
      |iteratedPartialDeriv w' (fun x ↦
          iteratedDerivWithin n' (fun s ↦ gradSq (X s) x) (Icc a b) t') z| ≤
        B * μ ^ w'.length * Θ ^ n' := by
    intro n' hn' t' ht' w' hw' z hz
    refine (hgsR n' hn' t' ht' w' z (hVS hz)).trans ?_
    have h2w : (2 : ℝ) ^ (w'.length + 1) ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2n : (2 : ℝ) ^ n' ≤ 2 ^ jm := pow_le_pow_right₀ (by norm_num) hn'
    have hrest : 0 ≤ μ ^ w'.length * Θ ^ n' := by positivity
    calc 2 ^ (w'.length + 1) * 2 ^ n' * (2 * γ + CX + Ξ₀) ^ 2 * μ ^ w'.length * Θ ^ n'
        = (2 ^ (w'.length + 1) * 2 ^ n') * (2 * γ + CX + Ξ₀) ^ 2 *
          (μ ^ w'.length * Θ ^ n') := by ring
      _ ≤ (2 ^ (m + 1) * 2 ^ jm) * (2 * γ + CX + Ξ₀) ^ 2 * (μ ^ w'.length * Θ ^ n') := by gcongr
      _ ≤ B * (μ ^ w'.length * Θ ^ n') := by nlinarith
      _ = B * μ ^ w'.length * Θ ^ n' := by ring
  have hqB : ∀ t' ∈ Icc a b, ∀ z ∈ Metric.ball (0 : R2) (3 / 2 * ℓ'), |q t' z| ≤ B :=
    fun t' ht' z hz ↦ (hq9 t' ht' z hz).trans hB9
  have hqrows := hrec hab q (fun s x ↦ gradSq (X s) x) (Metric.ball (0 : R2) (3 / 2 * ℓ')) B μ Θ
      Metric.isOpen_ball
    hq hgsS hB1 hμ hΘ hprod hqB hfB
  have hProws := PhaseRows0.frozen_rowsP hab X γ CX ℓ' Ξ₀ μ Θ jm hX hXr i
  have hleib := timeRows_recip_aux_leib hab Metric.isOpen_ball q (fun s x ↦ pd i (X s) x) hq
    (timeRows_recip_aux_pd X hXs i) n m (Q * B ^ e) (2 * γ + CX + Ξ₀) μ Θ
    t ht (fun n' hn' v hv z hz ↦ hqrows n' (hn'.trans hn) t ht v hv z hz)
    (fun n' hn' v _ z hz ↦ hProws n' (hn'.trans hn) t ht v z (hVS hz)) w hw y hy
  refine hleib.trans ?_
  have h2w : (2 : ℝ) ^ w.length ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hw
  have h2n : (2 : ℝ) ^ n ≤ 2 ^ jm := pow_le_pow_right₀ (by norm_num) hn
  have hBe : B ^ e = (9 * 2 ^ (m + 1) * 2 ^ jm) ^ e * (2 * γ + CX + Ξ₀) ^ (2 * e) := by
    rw [hBdef, mul_pow, ← pow_mul]
  calc 2 ^ n * 2 ^ w.length * (Q * B ^ e) * (2 * γ + CX + Ξ₀) * μ ^ w.length * Θ ^ n
      = (2 ^ n * 2 ^ w.length) *
        (Q * ((9 * 2 ^ (m + 1) * 2 ^ jm) ^ e * (2 * γ + CX + Ξ₀) ^ (2 * e))) *
          (2 * γ + CX + Ξ₀) * (μ ^ w.length * Θ ^ n) := by rw [hBe]; ring
    _ ≤ (2 ^ jm * 2 ^ m) * (Q * ((9 * 2 ^ (m + 1) * 2 ^ jm) ^ e * (2 * γ + CX + Ξ₀) ^ (2 * e))) *
          (2 * γ + CX + Ξ₀) * (μ ^ w.length * Θ ^ n) := by gcongr
    _ = 2 ^ jm * 2 ^ m * Q * (9 * 2 ^ (m + 1) * 2 ^ jm) ^ e * (2 * γ + CX + Ξ₀) ^ (2 * e + 1) *
          μ ^ w.length * Θ ^ n := by rw [pow_succ]; ring

/-- Time rows of `N ^ 2 |∇ φ_l| ^ 2 Q` for a kernel family `Q` whose real and imaginary parts are
smooth, vanish off the support of `g` and have the order rows `CC Bc ^ EE`, when the phase `X`
satisfies `PhaseRows0`. -/
theorem PhaseRows0.gradSq_mul_kernel_rows {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ)
    {γ CX ℓ' Ξ₀ μ Θ : ℝ} {jm imax K : ℕ}
    (hX0 : PhaseRows0 X a b γ CX ℓ') (hXr : PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ)
    {N : ℝ} (hN : 1 ≤ N)
    {l : ℕ} (hl : 1 ≤ l) {g : ℝ → R2 → ℝ} {G : ℕ → ℝ → ℝ} {lam : ℝ}
    (hg : EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax)
    (hμlam : μ ≤ lam) (Q : ℝ → R2 → ℂ) (huks : EnvSmooth (Icc a b) (fun s x ↦ (Q s x).re))
    (hvks : EnvSmooth (Icc a b) (fun s x ↦ (Q s x).im))
    (hsuppk : ∀ s ∈ Icc a b, tsupport (fun x ↦ (Q s x).re) ⊆ tsupport (g s) ∧
      tsupport (fun x ↦ (Q s x).im) ⊆ tsupport (g s))
    {CC Bc : ℝ} {EE : ℕ} (hCC0 : 0 ≤ CC) (hBc : 0 ≤ Bc) (hsq : (2 * γ + CX + Ξ₀) ^ 2 ≤ 4 * Bc ^ 2)
    (IH : ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length + 2 * (K + 1) ≤ imax →
      ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ (Q s x).re) (Icc a b) t) y| ≤
        CC * Bc ^ EE * (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (K + 1)) *
          lam ^ w.length ∧
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ (Q s x).im) (Icc a b) t) y| ≤
        CC * Bc ^ EE * (phaseConv G (μ * Θ) n t / (N * l) ^ 2 * (lam / (N * l)) ^ (K + 1)) *
          lam ^ w.length) :
    EnvSmooth (Icc a b) (fun s x ↦ N ^ 2 * gradSq (phiL l (X s)) x * (Q s x).re) ∧
      EnvSmooth (Icc a b) (fun s x ↦ N ^ 2 * gradSq (phiL l (X s)) x * (Q s x).im) ∧
      (∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' →
        N ^ 2 * gradSq (phiL l (X s)) x * (Q s x).re = 0 ∧
        N ^ 2 * gradSq (phiL l (X s)) x * (Q s x).im = 0) ∧
      ∀ n ≤ jm, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length + 2 * (K + 1) ≤ imax →
          ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
            (fun s ↦ N ^ 2 * gradSq (phiL l (X s)) x * (Q s x).re) (Icc a b) t) y| ≤
          (2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * CC * (2 ^ (imax + 1) * 2 ^ jm * 4)) * Bc ^
            (EE + 2) * (phaseConv G (μ * Θ) n t * (lam / (N * l)) ^ (K + 1)) * lam ^ w.length ∧
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
            (fun s ↦ N ^ 2 * gradSq (phiL l (X s)) x * (Q s x).im) (Icc a b) t) y| ≤
          (2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * CC * (2 ^ (imax + 1) * 2 ^ jm * 4)) * Bc ^
            (EE + 2) * (phaseConv G (μ * Θ) n t * (lam / (N * l)) ^ (K + 1)) * lam ^ w.length := by
  set Cf : ℝ := 2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) * CC * (2 ^ (imax + 1) * 2 ^ jm * 4)
  obtain ⟨_, hlam1, _, _, hG0, _, _⟩ := timeRows_parA_aux_grows hab hg
  have hXs := hXr.1
  have hΞ := hXr.2.1
  have hμ := hXr.2.2.1
  have hΘ := hXr.2.2.2.1
  have hγ := hX0.one_le_γ
  have hCX := hX0.CX_pos
  have hR0 : 0 ≤ μ * Θ := by nlinarith
  have hgsl := fun s hs ↦ timeRows_parA_aux_gslice hg s hs
  set uk : ℝ → R2 → ℝ := fun s x ↦ (Q s x).re
  set vk : ℝ → R2 → ℝ := fun s x ↦ (Q s x).im
  set gsl : ℝ → R2 → ℝ := fun s x ↦ N ^ 2 * gradSq (phiL l (X s)) x with hgsl_def
  have hXl : EnvSmooth (Icc a b) (fun s ↦ phiL l (X s)) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (l : ℝ) * X z.1 z.2) (Icc a b ×ˢ univ)
    exact contDiffOn_const.mul hXs
  have hp0 := timeRows_recip_aux_pd _ hXl 0
  have hp1 := timeRows_recip_aux_pd _ hXl 1
  have hgslE : EnvSmooth (Icc a b) gsl := by
    have hsum : EnvSmooth (Icc a b) (fun s x ↦ pd 0 (phiL l (X s)) x * pd 0 (phiL l (X s)) x +
        pd 1 (phiL l (X s)) x * pd 1 (phiL l (X s)) x) := (hp0.mul hp0).add (hp1.mul hp1)
    have heq : gsl = fun s x ↦ N ^ 2 * (pd 0 (phiL l (X s)) x * pd 0 (phiL l (X s)) x +
        pd 1 (phiL l (X s)) x * pd 1 (phiL l (X s)) x) := by
      funext s x; simp only [hgsl_def]; unfold gradSq; ring
    rw [heq]; exact contDiffOn_const.mul hsum
  have hphi : ∀ s ∈ Icc a b, ∀ z : R2,
      (∀ j : Fin 2, pd j (phiL l (X s)) z = (l : ℝ) * pd j (X s) z) := fun s hs z ↦
    (timeRows_parA_aux_phiL l (X s) ((hX0.phase0 s hs).1.differentiable (by simp)) z).1
  set S : Set R2 := Metric.ball (0 : R2) (2 * ℓ')
  have hSo : IsOpen S := Metric.isOpen_ball
  have hid : ∀ s ∈ Icc a b, ∀ x ∈ S, gsl s x = (N ^ 2 * (l : ℝ) ^ 2) * gradSq (X s) x := by
    intro s hs x _
    simp only [hgsl_def]; unfold gradSq; rw [(hphi s hs x) 0, (hphi s hs x) 1]; ring
  obtain ⟨-, hgsrows⟩ := PhaseRows0.rows_gs hab X γ CX ℓ' Ξ₀ μ Θ jm hX0 hXr
  have hoff : ∀ s ∈ Icc a b, ∀ x : R2, x ∉ Metric.ball (0 : R2) ℓ' → uk s x = 0 ∧ vk s x = 0 := by
    intro s hs x hx
    obtain ⟨hre, him⟩ := hsuppk s hs
    have hxg : x ∉ tsupport (g s) := fun h ↦ hx ((hgsl s hs).2 h)
    exact ⟨image_eq_zero_of_notMem_tsupport (fun h ↦ hxg (hre h)),
        image_eq_zero_of_notMem_tsupport (fun h ↦ hxg (him h))⟩
  refine ⟨hgslE.mul huks, hgslE.mul hvks, fun s hs x hx ↦ ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hoff s hs x hx
    exact ⟨by rw [show (Q s x).re = uk s x from rfl, h1, mul_zero],
      by rw [show (Q s x).im = vk s x from rfl, h2, mul_zero]⟩
  intro n hn t ht w hw y hy
  have hGn : ∀ i ≤ n, 0 ≤ G i t := fun i hi ↦ hG0 i (hi.trans hn) t ht
  have hPC : ∀ i ≤ n, 0 ≤ phaseConv G (μ * Θ) i t := fun i hi ↦
    Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hGn j ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hi)) (pow_nonneg hR0 _)
  set A : ℝ := CC * Bc ^ EE / (N * l) ^ 2 * (lam / (N * l)) ^ (K + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  set Wc : ℝ := N ^ 2 * (l : ℝ) ^ 2 * (2 ^ (w.length + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2) with hWc
  have hWc0 : 0 ≤ Wc := by positivity
  have hgsb : ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ gsl s x) (Icc a b) t) z| ≤
        Wc * (μ * Θ) ^ i * lam ^ v.length := by
    intro i hi v hv z hz
    rw [timeRows_parA_aux_onV hSo _ _ hid i t ht v z hz, timeRows_parA_aux_cmul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ N ^ 2 * (l : ℝ) ^ 2)]
    have h := hgsrows i (hi.trans hn) t ht v z hz
    have h2v : (2 : ℝ) ^ (v.length + 1) ≤ 2 ^ (w.length + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2i : (2 : ℝ) ^ i ≤ 2 ^ jm := pow_le_pow_right₀ (by norm_num) (hi.trans hn)
    have hμv : μ ^ v.length ≤ lam ^ v.length := pow_le_pow_left₀ (by linarith) hμlam _
    calc N ^ 2 * (l : ℝ) ^ 2 * |iteratedPartialDeriv v (fun x ↦
          iteratedDerivWithin i (fun s ↦ gradSq (X s) x) (Icc a b) t) z|
        ≤ N ^ 2 * (l : ℝ) ^ 2 * (2 ^ (v.length + 1) * 2 ^ i * (2 * γ + CX + Ξ₀) ^ 2 * μ ^
          v.length * (μ * Θ) ^ i) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ N ^ 2 * (l : ℝ) ^ 2 * (2 ^ (w.length + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2 * lam ^
          v.length * (μ * Θ) ^ i) := by
          gcongr
      _ = Wc * (μ * Θ) ^ i * lam ^ v.length := by rw [hWc]; ring
  have key : ∀ (F : ℝ → R2 → ℝ), EnvSmooth (Icc a b) F →
      (∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
        |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc a b) t) z| ≤
          A * phaseConv G (μ * Θ) i t * lam ^ v.length) →
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n (fun s ↦ gsl s x * F s x) (Icc a b) t) y| ≤
        Cf * Bc ^ (EE + 2) * (phaseConv G (μ * Θ) n t * (lam / (N * l)) ^ (K + 1)) *
          lam ^ w.length := by
    intro F hFs hFb
    have hfe : (fun x ↦ iteratedDerivWithin n (fun s ↦ gsl s x * F s x) (Icc a b) t) =
        fun x ↦ iteratedDerivWithin n (fun s ↦ F s x * gsl s x) (Icc a b) t := by grind
    rw [hfe]
    have hL := timeRows_quad_pres_aux_leib2 hab hSo F gsl hFs hgslE n w.length
      (fun i ↦ A * phaseConv G (μ * Θ) i t) (fun i ↦ Wc * (μ * Θ) ^ i) lam
      t ht
      (fun i hi v hv z hz ↦ hFb i hi v hv z hz)
        (fun i hi v hv z hz ↦ hgsb i hi v hv z hz) w le_rfl y hy
    have hconv := timeRows_parA_aux_convGeo n (fun i ↦ A * phaseConv G (μ * Θ) i t)
        (fun i ↦ Wc * (μ * Θ) ^ i)
      G A Wc (μ * Θ) t hGn hA0 hWc0 hR0 (fun i _ ↦ le_rfl) (fun i _ ↦ le_rfl)
      (fun i hi ↦ mul_nonneg hA0 (hPC i hi)) (fun i _ ↦ by positivity)
    refine hL.trans ?_
    have h1 : (2 : ℝ) ^ w.length ≤ 2 ^ imax := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : ((n : ℝ) + 1) * 2 ^ n ≤ ((jm : ℝ) + 1) * 2 ^ jm :=
      mul_le_mul (by exact_mod_cast Nat.succ_le_succ hn) (pow_le_pow_right₀ (by norm_num) hn)
        (by positivity) (by positivity)
    have h3 : Wc * A ≤ CC * (2 ^ (imax + 1) * 2 ^ jm * 4) * Bc ^ (EE + 2) *
        (lam / (N * l)) ^ (K + 1) := by
      have h2w : (2 : ℝ) ^ (w.length + 1) ≤ 2 ^ (imax + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have heq : Wc * A = (2 ^ (w.length + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2) * (CC * Bc ^ EE) *
          (lam / (N * l)) ^ (K + 1) * (N ^ 2 * (l : ℝ) ^ 2 / (N * l) ^ 2) := by rw [hWc, hA]; ring
      have hone : N ^ 2 * (l : ℝ) ^ 2 / (N * l) ^ 2 = 1 := by rw [mul_pow]; field_simp
      rw [heq, hone, mul_one]
      calc 2 ^ (w.length + 1) * 2 ^ jm * (2 * γ + CX + Ξ₀) ^ 2 * (CC * Bc ^ EE) *
            (lam / (N * l)) ^ (K + 1)
          ≤ 2 ^ (imax + 1) * 2 ^ jm * (4 * Bc ^ 2) * (CC * Bc ^ EE) *
            (lam / (N * l)) ^ (K + 1) := by
            gcongr
        _ = CC * (2 ^ (imax + 1) * 2 ^ jm * 4) * Bc ^ (EE + 2) * (lam / (N * l)) ^
            (K + 1) := by ring
    have hPCn := hPC n le_rfl
    calc 2 ^ w.length * (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (A * phaseConv G (μ * Θ) i t) * (Wc * (μ * Θ) ^ (n - i))) *
          lam ^ w.length
        ≤ 2 ^ w.length * (((n : ℝ) + 1) * 2 ^ n * A * Wc * phaseConv G (μ * Θ) n t) *
          lam ^ w.length := by
          gcongr
      _ ≤ 2 ^ imax * (((n : ℝ) + 1) * 2 ^ n * A * Wc * phaseConv G (μ * Θ) n t) *
          lam ^ w.length := by
          have h0 : 0 ≤ ((n : ℝ) + 1) * 2 ^ n * A * Wc * phaseConv G (μ * Θ) n t := by
            have := hPCn; positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h0) (by positivity)
      _ = 2 ^ imax * (((n : ℝ) + 1) * 2 ^ n) * (Wc * A) * phaseConv G (μ * Θ) n t * lam ^
          w.length := by ring
      _ ≤ 2 ^ imax * (((jm : ℝ) + 1) * 2 ^ jm) *
          (CC * (2 ^ (imax + 1) * 2 ^ jm * 4) * Bc ^ (EE + 2) *
          (lam / (N * l)) ^ (K + 1)) * phaseConv G (μ * Θ) n t * lam ^ w.length := by
          gcongr
      _ = Cf * Bc ^ (EE + 2) * (phaseConv G (μ * Θ) n t * (lam / (N * l)) ^ (K + 1)) *
          lam ^ w.length := by
          linarith
  have hub : ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ uk s x) (Icc a b) t) z| ≤
        A * phaseConv G (μ * Θ) i t * lam ^ v.length := fun i hi v hv z hz ↦
    (IH i (hi.trans hn) t ht v (by omega) z hz).1.trans (le_of_eq (by rw [hA]; ring))
  have hvb : ∀ i ≤ n, ∀ v : List (Fin 2), v.length ≤ w.length → ∀ z ∈ S,
      |iteratedPartialDeriv v (fun x ↦ iteratedDerivWithin i (fun s ↦ vk s x) (Icc a b) t) z| ≤
        A * phaseConv G (μ * Θ) i t * lam ^ v.length := fun i hi v hv z hz ↦
    (IH i (hi.trans hn) t ht v (by omega) z hz).2.trans (le_of_eq (by rw [hA]; ring))
  exact ⟨key uk huks hub, key vk hvks hvb⟩

end Layer
end BoussinesqBlowup
