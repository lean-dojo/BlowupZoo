/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Layer.Iteration.ExactEquation
import PDE.FDeriv.PartialDeriv.Support

public import BoussinesqBlowup.Original.Layer.Force.InsertionLeak.Insertion
import BoussinesqBlowup.Original.Lit.PotentialTheory

/-!
# The leak terms

Proves part (d) of Lemma 4.8, the bounds on the leak terms and the brace term of the good force of
a piece (`cnorm_leak_brace_le`). The velocity error of a vorticity presentation against its local
expansion (`exists_velCnorm_biotSavart_realOm_sub_uMfun_le`) advects a smooth function, and the
envelope bounds of the pieces (`exists_envBoundUpTo_uniform`, `exists_piece_cnorm_targets`) bound
what it advects; the gauge powers are then absorbed so that both the temperature and the velocity
force terms are at most `N ^ (-2)`. The velocity norm, the piece sizes and part (a) are in
`BoussinesqBlowup.Layer.Force.InsertionLeak.Insertion`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE
variable {κ : ℝ} {M : ℕ} {B : Background}

/-- The local velocity `uK` of a packet is smooth, componentwise and as a field. -/
theorem contDiff_uK (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) (ϑ : ℝ) :
    (∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ uK N (phiL l X) ϑ g K x i)) ∧
      ContDiff ℝ ∞ (uK N (phiL l X) ϑ g K) := by
  have hψ := contDiff_psiK X M γ CX ℓ' h N hN l hl g hg hsupp K ϑ
  have hpd : ∀ j : Fin 2, ContDiff ℝ ∞ (pd j (psiK N (phiL l X) ϑ g K)) := by
    intro j
    have : pd j (psiK N (phiL l X) ϑ g K) = iteratedPartialDeriv [j] (psiK N (phiL l X) ϑ g K) := by
      rfl
    rw [this]; exact contDiff_top_iteratedPartialDeriv hψ [j]
  have h0 : (fun x ↦ uK N (phiL l X) ϑ g K x 0) = fun x ↦ -pd 1 (psiK N (phiL l X) ϑ g K) x := by
    funext x; exact (perpGrad_apply _ x).1
  have h1 : (fun x ↦ uK N (phiL l X) ϑ g K x 1) = fun x ↦ pd 0 (psiK N (phiL l X) ϑ g K) x := by
    funext x; exact (perpGrad_apply _ x).2
  have hc : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ uK N (phiL l X) ϑ g K x i) :=
    Fin.forall_fin_two.mpr ⟨by rw [h0]; exact (hpd 1).neg, by rw [h1]; exact hpd 0⟩
  refine ⟨hc, ?_⟩
  exact contDiff_euclidean.mpr hc

/-- A packet with a smooth envelope supported in the ball of radius `ℓ'` is smooth with compact
support in that ball. -/
theorem contDiff_packet_tsupport_subset (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (l : ℕ) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ')
    (ϑ : ℝ) :
    ContDiff ℝ ∞ (packet N l X ϑ g) ∧ tsupport (packet N l X ϑ g) ⊆ Metric.ball (0 : R2) ℓ' ∧
      HasCompactSupport (packet N l X ϑ g) := by
  have hX := contDiff_of_phaseHyp X M γ CX ℓ' h
  have hsm : ContDiff ℝ ∞ (packet N l X ϑ g) := by
    unfold packet phaseΦ phiL
    exact hg.mul (Real.contDiff_cos.comp (by fun_prop))
  have hts : tsupport (packet N l X ϑ g) ⊆ tsupport g := by
    apply tsupport_subset_tsupport_of_eq_zero
    intro y hy
    unfold packet
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hts' := hts.trans hsupp
  refine ⟨hsm, hts', ?_⟩
  exact (isCompact_closedBall (0 : R2) ℓ').of_isClosed_subset (isClosed_tsupport _)
    (hts'.trans Metric.ball_subset_closedBall)

/-- The Biot–Savart law is additive on finite sums of smooth compactly supported functions, and the
sum has compact support. -/
theorem biotSavart_sum_range (F : ℕ → R2 → ℝ) :
    ∀ n : ℕ, (∀ i < n, ContDiff ℝ ∞ (F i) ∧ HasCompactSupport (F i)) →
      HasCompactSupport (fun x ↦ ∑ i ∈ Finset.range n, F i x) ∧
      biotSavart (fun x ↦ ∑ i ∈ Finset.range n, F i x) =
        fun x ↦ ∑ i ∈ Finset.range n, biotSavart (F i) x
  | 0, _ => by
      simp only [Finset.range_zero, Finset.sum_empty]
      exact ⟨HasCompactSupport.zero, biotSavart_zero⟩
  | n + 1, hF => by
      obtain ⟨hc, hbs⟩ := biotSavart_sum_range F n fun i hi ↦ hF i (by omega)
      have hsm : ContDiff ℝ ∞ (fun x ↦ ∑ i ∈ Finset.range n, F i x) :=
        ContDiff.sum fun i hi ↦ (hF i (by simp only [Finset.mem_range] at hi; omega)).1
      obtain ⟨hn1, hn2⟩ := hF n (by omega)
      have hfun : (fun x ↦ ∑ i ∈ Finset.range (n + 1), F i x) =
          fun x ↦ (∑ i ∈ Finset.range n, F i x) + F n x := by
        funext x; rw [Finset.sum_range_succ]
      rw [hfun]
      refine ⟨hc.add hn2, ?_⟩
      rw [biotSavart_add _ _ hsm hc hn1 hn2, hbs]
      funext x; rw [Finset.sum_range_succ]

/-- `velCnorm` of a finite sum of smooth fields is at most the sum. -/
theorem velCnorm_sum_range_le (m : ℕ) (V : ℕ → R2 → R2) :
    ∀ n : ℕ, (∀ i < n, ContDiff ℝ ∞ (V i)) →
      velCnorm m (fun x ↦ ∑ i ∈ Finset.range n, V i x) ≤ ∑ i ∈ Finset.range n,
        velCnorm m (V i) := by
  intro n hV
  have hcomp : ∀ i < n, ∀ k : Fin 2, ContDiff ℝ m (fun x ↦ V i x k) := fun i hi k ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k).contDiff.comp (hV i hi)).of_le
      (by exact_mod_cast le_top)
  have hk : ∀ k : Fin 2, (fun x ↦ (∑ i ∈ Finset.range n, V i x) k) =
      fun x ↦ ∑ i ∈ Finset.range n, V i x k := by norm_num
  unfold velCnorm
  rw [hk 0, hk 1]
  calc Analysis.cnorm m (fun x ↦ ∑ i ∈ Finset.range n, V i x 0) +
        Analysis.cnorm m (fun x ↦ ∑ i ∈ Finset.range n, V i x 1)
      ≤ (∑ i ∈ Finset.range n, Analysis.cnorm m (fun x ↦ V i x 0)) +
          ∑ i ∈ Finset.range n, Analysis.cnorm m (fun x ↦ V i x 1) :=
        add_le_add (Analysis.cnorm_finset_sum_le m (fun i x ↦ V i x 0) n (fun i hi ↦ hcomp i hi 0))
          (Analysis.cnorm_finset_sum_le m (fun i x ↦ V i x 1) n (fun i hi ↦ hcomp i hi 1))
    _ = ∑ i ∈ Finset.range n, velCnorm m (V i) := by
        unfold velCnorm; rw [← Finset.sum_add_distrib]

/-- `velCnorm` of a sum of two smooth fields is at most the sum. -/
theorem velCnorm_add_le (m : ℕ) (V W : R2 → R2) (hV : ContDiff ℝ ∞ V)
    (hW : ContDiff ℝ ∞ W) :
    velCnorm m (fun x ↦ V x + W x) ≤ velCnorm m V + velCnorm m W := by
  have h := velCnorm_sum_range_le m (fun i ↦ if i = 0 then V else W) 2 (by grind)
  simpa [Finset.sum_range_succ] using h

/-- `a + b ≤ 2 max a b` in the extended nonnegative reals. -/
private theorem add_le_two_mul_max (a b : ℝ≥0∞) : a + b ≤ 2 * max a b := by
  rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)

/-- A finite sum of functions supported in `T` is supported in `T`. -/
theorem tsupport_finset_sum_subset {ι : Type*} (s : Finset ι) (f : ι → R2 → ℝ) (T : Set R2)
    (h : ∀ i ∈ s, tsupport (f i) ⊆ T) : tsupport (fun x ↦ ∑ i ∈ s, f i x) ⊆ T := by
  intro x hx
  have hsub : Function.support (fun x ↦ ∑ i ∈ s, f i x) ⊆ ⋃ i ∈ (s : Set ι),
      Function.support (f i) := by
    intro y hy
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    exact Set.mem_biUnion hi hne
  have hcl : closure (Function.support (fun x ↦ ∑ i ∈ s, f i x)) ⊆
      ⋃ i ∈ (s : Set ι), closure (Function.support (f i)) := by
    rw [← s.finite_toSet.closure_biUnion]
    exact closure_mono hsub
  have hx' := hcl hx
  simp only [Set.mem_iUnion] at hx'
  obtain ⟨i, hi, hxi⟩ := hx'
  exact h i hi hxi

/-- The exact velocity of a vorticity presentation minus its local expansion `uMfun`. Under envelope
hypotheses on every harmonic, the realised vorticity is smooth with compact support in the ball of
radius `ℓ'`, the difference is smooth, and its velocity norm is at most
`4 (L + 1) C (γ + CX) ^ e G0 (2 N (L + 1)) ^ m (λ/N) ^ (M + 1)`. -/
theorem exists_velCnorm_biotSavart_realOm_sub_uMfun_le (m M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : ℝ → R2 → ℝ) (t : ℝ) (γ CX ℓ' : ℝ), PhaseHyp (X t) M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (Q : Pres2) (G0 lam : ℝ), 0 ≤ G0 → 0 ≤ lam →
      (∀ q : Fin 2, Q.om.g 0 q t = fun _ ↦ 0) →
      (∀ l, 1 ≤ l → l ≤ Q.om.L →
        ∀ q : Fin 2, EnvHyp (Q.om.g l q t) ℓ' G0 lam (N * l) (m + 2 * M + 2)) →
      ContDiff ℝ ∞ (Pres2.realOm X N Q t) ∧ HasCompactSupport (Pres2.realOm X N Q t) ∧
      tsupport (Pres2.realOm X N Q t) ⊆ Metric.ball (0 : R2) ℓ' ∧
      ContDiff ℝ ∞ (fun x ↦ biotSavart (Pres2.realOm X N Q t) x - uMfun M X N Q.om t x) ∧
      velCnorm m (fun x ↦ biotSavart (Pres2.realOm X N Q t) x - uMfun M X N Q.om t x) ≤
        ENNReal.ofReal (4 * ((Q.om.L : ℝ) + 1) * (C * (γ + CX) ^ e *
          (G0 * (2 * N * ((Q.om.L : ℝ) + 1)) ^ m * (lam / N) ^ (M + 1)))) := by
  have hP := Lit.potential_theory_R2
  obtain ⟨C, hC0, e, hsize⟩ := exists_cnormV_biotSavart_packet_sub_uK_le (m + 2 * M + 2)
  refine ⟨C, hC0, e, ?_⟩
  intro X t γ CX ℓ' hPh N hN Q G0 lam hG0 hlam hzero hEnv
  set L := Q.om.L with hL
  have hγ : 0 ≤ γ + CX := by linarith [hPh.one_le_γ, hPh.CX_pos]
  have hN0 : 0 < N := by linarith
  set Fl : ℕ → R2 → ℝ := fun l x ↦
      ∑ q : Fin 2, packet N l (X t) (Analysis.slotPhase q) (Q.om.g l q t) x
    with hFl
  have hpk : ∀ l, 1 ≤ l → l ≤ L → ∀ q : Fin 2,
      ContDiff ℝ ∞ (packet N l (X t) (Analysis.slotPhase q) (Q.om.g l q t)) ∧
      tsupport (packet N l (X t) (Analysis.slotPhase q) (Q.om.g l q t)) ⊆ Metric.ball (0 : R2) ℓ' ∧
      HasCompactSupport (packet N l (X t) (Analysis.slotPhase q) (Q.om.g l q t)) := by
    intro l hl1 hlL q
    exact contDiff_packet_tsupport_subset (X t) M γ CX ℓ' hPh N l _ (hEnv l hl1 hlL q).smooth
      (hEnv l hl1 hlL q).supp _
  have hpk0 : ∀ q : Fin 2, packet N 0 (X t) (Analysis.slotPhase q) (Q.om.g 0 q t) = fun _ ↦ 0 := by
    intro q; funext x; simp [packet, hzero q]
  have hFl0 : Fl 0 = fun _ ↦ 0 := by
    funext x; simp [hFl, hpk0]
  have hFl2 : ∀ l, Fl l = fun x ↦ packet N l (X t) (Analysis.slotPhase 0) (Q.om.g l 0 t) x +
      packet N l (X t) (Analysis.slotPhase 1) (Q.om.g l 1 t) x := by
    intro l; funext x; simp [hFl, Fin.sum_univ_two]
  have hFl_reg : ∀ l < L + 1, ContDiff ℝ ∞ (Fl l) ∧ HasCompactSupport (Fl l) := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hFl0]; exact ⟨contDiff_const, HasCompactSupport.zero⟩
    · have hlL : l ≤ L := by omega
      rw [hFl2 l]
      exact ⟨(hpk l hpos hlL 0).1.add (hpk l hpos hlL 1).1,
        (hpk l hpos hlL 0).2.2.add (hpk l hpos hlL 1).2.2⟩
  have hFl_ts : ∀ l < L + 1, tsupport (Fl l) ⊆ Metric.ball (0 : R2) ℓ' := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hFl0]; intro x hx; simp at hx
    · have hlL : l ≤ L := by omega
      exact tsupport_finset_sum_subset Finset.univ _ _ (fun q _ ↦ (hpk l hpos hlL q).2.1)
  have hreal : Pres2.realOm X N Q t = fun x ↦ ∑ l ∈ Finset.range (L + 1), Fl l x := by
    funext x
    simp only [Pres2.realOm, hFl, packet, phaseΦ, phiL, Pres2.phase, ← hL, mul_assoc]
  obtain ⟨hcpt, hbs⟩ := biotSavart_sum_range Fl (L + 1) hFl_reg
  have hsm : ContDiff ℝ ∞ (fun x ↦ ∑ l ∈ Finset.range (L + 1), Fl l x) :=
    ContDiff.sum fun l hl ↦ (hFl_reg l (Finset.mem_range.mp hl)).1
  have hts : tsupport (fun x ↦ ∑ l ∈ Finset.range (L + 1), Fl l x) ⊆ Metric.ball (0 : R2) ℓ' :=
    tsupport_finset_sum_subset _ _ _ (fun l hl ↦ hFl_ts l (Finset.mem_range.mp hl))
  have hreal_sm : ContDiff ℝ ∞ (Pres2.realOm X N Q t) := by rw [hreal]; exact hsm
  have hreal_ts : tsupport (Pres2.realOm X N Q t) ⊆ Metric.ball (0 : R2) ℓ' := by
    rw [hreal]; exact hts
  have hreal_c : HasCompactSupport (Pres2.realOm X N Q t) := by rw [hreal]; exact hcpt
  set V : ℕ → R2 → R2 := fun l x ↦ biotSavart (Fl l) x -
      ∑ q : Fin 2, uK N (phiL l (X t)) (Analysis.slotPhase q) (Q.om.g l q t) M x with hV
  have hD : (fun x ↦ biotSavart (Pres2.realOm X N Q t) x - uMfun M X N Q.om t x) =
      fun x ↦ ∑ l ∈ Finset.range (L + 1), V l x := by
    funext x
    rw [hreal, hbs]
    simp only [hV, uMfun, ← hL, Finset.sum_sub_distrib]
    rfl
  have huK_sm : ∀ l, 1 ≤ l → l ≤ L → ∀ q : Fin 2,
      ContDiff ℝ ∞ (uK N (phiL l (X t)) (Analysis.slotPhase q) (Q.om.g l q t) M) := by
    intro l hl1 hlL q
    exact (contDiff_uK (X t) M γ CX ℓ' hPh N hN l hl1 _ (hEnv l hl1 hlL q).smooth
      (hEnv l hl1 hlL q).supp M _).2
  have hV0 : V 0 = fun _ ↦ 0 := by
    funext x
    simp [hV, hFl0, biotSavart_zero, hzero, uK_zero_envelope]
  have hV_sm : ∀ l < L + 1, ContDiff ℝ ∞ (V l) := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hV0]; exact contDiff_const
    · have hlL : l ≤ L := by omega
      have hb : ContDiff ℝ ∞ (biotSavart (Fl l)) :=
        biotSavart_contDiff hP _ (hFl_reg l hl).1 (hFl_reg l hl).2
      simp only [hV]
      apply hb.sub
      exact ContDiff.sum fun q _ ↦ huK_sm l hpos hlL q
  have hDsm : ContDiff ℝ ∞ (fun x ↦
      biotSavart (Pres2.realOm X N Q t) x - uMfun M X N Q.om t x) := by
    rw [hD]; exact ContDiff.sum fun l hl ↦ hV_sm l (Finset.mem_range.mp hl)
  refine ⟨hreal_sm, hreal_c, hreal_ts, hDsm, ?_⟩
  set Bmax := C * (γ + CX) ^ e * (G0 * (2 * N * ((L : ℝ) + 1)) ^ m * (lam / N) ^ (M + 1)) with hBmax
  have hVl : ∀ l < L + 1, velCnorm m (V l) ≤ ENNReal.ofReal (4 * Bmax) := by
    intro l hl
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hV0]
      have : velCnorm m (fun _ : R2 ↦ (0 : R2)) = 0 := by
        unfold velCnorm
        have h00 : (fun _ : R2 ↦ (0 : R2) 0) = fun _ ↦ 0 := by funext _; rfl
        have h01 : (fun _ : R2 ↦ (0 : R2) 1) = fun _ ↦ 0 := by funext _; rfl
        rw [h00, h01, Analysis.cnorm_zero, add_zero]
      rw [this]; exact bot_le
    · have hlL : l ≤ L := by omega
      have hW : ∀ q : Fin 2, velCnorm m (fun x ↦
          biotSavart (packet N l (X t) (Analysis.slotPhase q) (Q.om.g l q t)) x
          - uK N (phiL l (X t)) (Analysis.slotPhase q) (Q.om.g l q t) M x) ≤
            ENNReal.ofReal (2 * Bmax) := by
        intro q
        have hs := hsize (X t) M γ CX ℓ' hPh N hN l hpos (Q.om.g l q t) G0 lam (hEnv l hpos hlL q)
          m M (Analysis.slotPhase q) (le_refl _)
        have hBl : C * (γ + CX) ^ e * (G0 * (2 * N * l) ^ m * (lam / (N * l)) ^ (M + 1)) ≤
            Bmax := by
          have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hpos
          have hlL' : (l : ℝ) ≤ (L : ℝ) + 1 := by
            have : (l : ℝ) ≤ L := by exact_mod_cast hlL
            linarith
          have h1 : (2 * N * l) ^ m ≤ (2 * N * ((L : ℝ) + 1)) ^ m :=
            pow_le_pow_left₀ (by positivity) (by nlinarith) m
          have h2 : lam / (N * l) ≤ lam / N := by
            apply div_le_div_of_nonneg_left hlam hN0; nlinarith
          have h3 : (lam / (N * l)) ^ (M + 1) ≤ (lam / N) ^ (M + 1) :=
            pow_le_pow_left₀ (by positivity) h2 (M + 1)
          rw [hBmax]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hG0) h3 (by positivity) (by positivity)
        unfold velCnorm
        calc _ ≤ 2 * cnormV m (fun x ↦
            biotSavart (packet N l (X t) (Analysis.slotPhase q) (Q.om.g l q t)) x
              - uK N (phiL l (X t)) (Analysis.slotPhase q) (Q.om.g l q t) M
                x) := add_le_two_mul_max _ _
          _ ≤ 2 * ENNReal.ofReal (C * (γ + CX) ^ e *
              (G0 * (2 * N * l) ^ m * (lam / (N * l)) ^ (M + 1))) :=
              mul_le_mul_right hs 2
          _ ≤ 2 * ENNReal.ofReal Bmax := mul_le_mul_right (ENNReal.ofReal_le_ofReal hBl) 2
          _ = ENNReal.ofReal (2 * Bmax) := by norm_num
      have hVsplit : V l = fun x ↦
          (biotSavart (packet N l (X t) (Analysis.slotPhase 0) (Q.om.g l 0 t)) x
            - uK N (phiL l (X t)) (Analysis.slotPhase 0) (Q.om.g l 0 t) M x) +
          (biotSavart (packet N l (X t) (Analysis.slotPhase 1) (Q.om.g l 1 t)) x
            - uK N (phiL l (X t)) (Analysis.slotPhase 1) (Q.om.g l 1 t) M x) := by
        have hadd := biotSavart_add _ _ (hpk l hpos hlL 0).1 (hpk l hpos hlL 0).2.2
          (hpk l hpos hlL 1).1 (hpk l hpos hlL 1).2.2
        funext x
        simp only [hV, hFl2 l, Fin.sum_univ_two, hadd]
        exact add_sub_add_comm _ _ _ _
      rw [hVsplit]
      have hWsm : ∀ q : Fin 2, ContDiff ℝ ∞ (fun x ↦
          biotSavart (packet N l (X t) (Analysis.slotPhase q) (Q.om.g l q t)) x
          - uK N (phiL l (X t)) (Analysis.slotPhase q) (Q.om.g l q t) M x) := by
        intro q
        exact (biotSavart_contDiff hP _ (hpk l hpos hlL q).1 (hpk l hpos hlL q).2.2).sub
            (huK_sm l hpos hlL q)
      calc _ ≤ _ := velCnorm_add_le m _ _ (hWsm 0) (hWsm 1)
        _ ≤ ENNReal.ofReal (2 * Bmax) + ENNReal.ofReal (2 * Bmax) := add_le_add (hW 0) (hW 1)
        _ = ENNReal.ofReal (4 * Bmax) := by cas
  have hVsum := velCnorm_sum_range_le m V (L + 1) hV_sm
  calc velCnorm m (fun x ↦ biotSavart (Pres2.realOm X N Q t) x - uMfun M X N Q.om t x)
      = velCnorm m (fun x ↦ ∑ l ∈ Finset.range (L + 1), V l x) := by rw [hD]
    _ ≤ ∑ l ∈ Finset.range (L + 1), velCnorm m (V l) := hVsum
    _ ≤ ∑ l ∈ Finset.range (L + 1), ENNReal.ofReal (4 * Bmax) :=
        Finset.sum_le_sum fun l hl ↦ hVl l (Finset.mem_range.mp hl)
    _ = ENNReal.ofReal (4 * ((L : ℝ) + 1) * Bmax) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; push_cast; ring

/-- Choosing one constant for finitely many indices: a property monotone in `C` that holds with some
`C` for each `j` holds with one `C` for all `j ≤ n`. -/
theorem exists_uniform_const (P : ℝ → ℕ → Prop) (hmono : ∀ C C' j, C ≤ C' → P C j → P C' j)
    (h : ∀ j, ∃ C, P C j) : ∀ n, ∃ C, ∀ j ≤ n, P C j := by
  intro n
  induction n with
  | zero => obtain ⟨C, hC⟩ := h 0; exact ⟨C, fun j hj ↦ by rw [Nat.le_zero.mp hj]; exact hC⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C', hC'⟩ := h (n + 1)
    refine ⟨max C C', fun j hj ↦ ?_⟩
    rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · exact hmono C _ j (le_max_left _ _) (hC j (by omega))
    · have : j = n + 1 := by omega
      subst this; exact hmono C' _ _ (le_max_right _ _) hC'

/-- `C^n` bound for an advection: `‖u · ∇g‖_(C^n) ≤ 2 · 2 ^ n A B` when `‖u_i‖_(C^n) ≤ A` and
`‖g‖_(C^(n+1)) ≤ B`. -/
private theorem cnorm_advect_le (n : ℕ) (u : R2 → R2) (g : R2 → ℝ) (A B : ℝ)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hu : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ u x i)) (hg : ContDiff ℝ ∞ g)
    (huA : ∀ i : Fin 2, Analysis.cnorm n (fun x ↦ u x i) ≤ ENNReal.ofReal A)
    (hgB : Analysis.cnorm (n + 1) g ≤ ENNReal.ofReal B) :
    ContDiff ℝ ∞ (advect u g) ∧ Analysis.cnorm n (advect u g) ≤
      ENNReal.ofReal (2 * (2 ^ n * A * B)) := by
  have hpd : ∀ i : Fin 2, pd i g = iteratedPartialDeriv [i] g := by
    intro i; rfl
  have hpd_sm : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i g) := by
    intro i; rw [hpd i]; exact contDiff_top_iteratedPartialDeriv hg [i]
  have hpd_bd : ∀ i : Fin 2, ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ (Set.univ : Set R2),
      |iteratedPartialDeriv v (pd i g) y| ≤ B := by
    intro i v hv y _
    rw [hpd i, ← Analysis.iterPartial_append]
    exact Analysis.abs_iterPartial_le_of_cnorm_le hB0 hgB (v ++ [i]) (by simp; omega) y
  have hu_bd : ∀ i : Fin 2, ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ (Set.univ : Set R2),
      |iteratedPartialDeriv v (fun x ↦ u x i) y| ≤ A := by
    intro i v hv y _
    exact Analysis.abs_iterPartial_le_of_cnorm_le hA0 (huA i) v hv y
  have hprod : ∀ i : Fin 2, ∀ w : List (Fin 2), w.length ≤ n → ∀ y,
      |iteratedPartialDeriv w (fun x ↦ u x i * pd i g x) y| ≤ 2 ^ n * A * B := by
    intro i w hw y
    exact abs_iteratedPartialDeriv_mul_le Set.univ n (fun x ↦ u x i) (pd i g) A B (hu i) (hpd_sm i)
      (hu_bd i) (hpd_bd i) w hw y (Set.mem_univ _)
  have hsm_i : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ u x i * pd i g x) := fun i ↦ (hu i).mul (hpd_sm i)
  have hadv : advect u g = fun x ↦ u x 0 * pd 0 g x + u x 1 * pd 1 g x := by rfl
  have hsm : ContDiff ℝ ∞ (advect u g) := by rw [hadv]; exact (hsm_i 0).add (hsm_i 1)
  refine ⟨hsm, ?_⟩
  rw [hadv]
  apply Analysis.cnorm_le_of_forall_le
  intro w hw x
  rw [Analysis.iterPartial_add ((hsm_i 0).of_le (by exact_mod_cast le_top))
    ((hsm_i 1).of_le (by exact_mod_cast le_top)) w hw]
  have h0 := hprod 0 w hw x
  have h1 := hprod 1 w hw x
  calc |iteratedPartialDeriv w (fun x ↦ u x 0 * pd 0 g x) x +
        iteratedPartialDeriv w (fun x ↦ u x 1 * pd 1 g x) x|
      ≤ |iteratedPartialDeriv w (fun x ↦ u x 0 * pd 0 g x) x| +
        |iteratedPartialDeriv w (fun x ↦ u x 1 * pd 1 g x) x| :=
        abs_add_le _ _
    _ ≤ 2 ^ n * A * B + 2 ^ n * A * B := add_le_add h0 h1
    _ = 2 * (2 ^ n * A * B) := by ring

/-- One part `P` of a presentation, realised against a smooth function `φ` of the phases, is smooth
and supported in the ball of radius `ℓ'` when its coefficients are. -/
private theorem contDiff_tsupport_realPart (X : ℝ → R2 → ℝ) (t : ℝ) (hX : ContDiff ℝ ∞ (X t))
    (N ℓ' : ℝ) (P : Analysis.Pres) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hP : ∀ l ≤ P.L, ∀ q : Fin 2, ContDiff ℝ ∞ (P.g l q t) ∧
      tsupport (P.g l q t) ⊆ Metric.ball (0 : R2) ℓ') :
    ContDiff ℝ ∞ (fun x ↦ ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
        P.g l q t x * φ (Pres2.phase X N l q t x)) ∧
      tsupport (fun x ↦ ∑ l ∈ Finset.range (P.L + 1), ∑ q : Fin 2,
        P.g l q t x * φ (Pres2.phase X N l q t x)) ⊆ Metric.ball (0 : R2) ℓ' := by
  have hph : ∀ l (q : Fin 2), ContDiff ℝ ∞ (fun x ↦ Pres2.phase X N l q t x) := by
    intro l q; unfold Pres2.phase; fun_prop
  have hmul_ts : ∀ (g h : R2 → ℝ), tsupport (fun x ↦ g x * h x) ⊆ tsupport g := by
    intro g h
    apply tsupport_subset_tsupport_of_eq_zero
    intro y hy; rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hterm : ∀ l ∈ Finset.range (P.L + 1), ∀ q : Fin 2,
      ContDiff ℝ ∞ (fun x ↦ P.g l q t x * φ (Pres2.phase X N l q t x)) ∧
      tsupport (fun x ↦ P.g l q t x * φ (Pres2.phase X N l q t x)) ⊆
        Metric.ball (0 : R2) ℓ' := by
    intro l hl q
    have hlL : l ≤ P.L := by simp at hl; omega
    exact ⟨(hP l hlL q).1.mul (hφ.comp (hph l q)), (hmul_ts _ _).trans (hP l hlL q).2⟩
  exact ⟨ContDiff.sum fun l hl ↦ ContDiff.sum fun q _ ↦ (hterm l hl q).1,
    tsupport_finset_sum_subset _ _ _ fun l hl ↦
      tsupport_finset_sum_subset _ _ _ fun q _ ↦ (hterm l hl q).2⟩

/-- A presentation with smooth coefficients supported in the ball of radius `ℓ'` has smooth realised
temperature and vorticity supported in that ball, with compact support. -/
theorem contDiff_realTh_realOm (X : ℝ → R2 → ℝ) (t : ℝ) (hX : ContDiff ℝ ∞ (X t))
    (N : ℝ) (Q : Pres2)
    (ℓ' : ℝ)
    (hth : ∀ l ≤ Q.th.L, ∀ q : Fin 2, ContDiff ℝ ∞ (Q.th.g l q t) ∧
      tsupport (Q.th.g l q t) ⊆ Metric.ball (0 : R2) ℓ')
    (hom : ∀ l ≤ Q.om.L, ∀ q : Fin 2, ContDiff ℝ ∞ (Q.om.g l q t) ∧
      tsupport (Q.om.g l q t) ⊆ Metric.ball (0 : R2) ℓ') :
    (ContDiff ℝ ∞ (Pres2.realTh X N Q t) ∧ tsupport (Pres2.realTh X N Q t) ⊆
      Metric.ball (0 : R2) ℓ' ∧
      HasCompactSupport (Pres2.realTh X N Q t)) ∧
    (ContDiff ℝ ∞ (Pres2.realOm X N Q t) ∧ tsupport (Pres2.realOm X N Q t) ⊆
      Metric.ball (0 : R2) ℓ' ∧
      HasCompactSupport (Pres2.realOm X N Q t)) := by
  have hcpt : ∀ {f : R2 → ℝ}, tsupport f ⊆ Metric.ball (0 : R2) ℓ' → HasCompactSupport f := fun hs ↦
    (isCompact_closedBall (0 : R2) ℓ').of_isClosed_subset (isClosed_tsupport _)
      (hs.trans Metric.ball_subset_closedBall)
  obtain ⟨hθs, hθt⟩ := contDiff_tsupport_realPart X t hX N ℓ' Q.th Real.contDiff_sin hth
  obtain ⟨hωs, hωt⟩ := contDiff_tsupport_realPart X t hX N ℓ' Q.om Real.contDiff_cos hom
  exact ⟨⟨hθs, hθt, hcpt hθt⟩, hωs, hωt, hcpt hωt⟩

/-- The velocity error of `exists_velCnorm_biotSavart_realOm_sub_uMfun_le` advecting a function `g`
with `‖g‖_(C^(m+1)) ≤ T` gives a smooth compactly supported term bounded in `C^m` by a constant
times the velocity error bound times `T`. -/
private theorem exists_cnorm_leak_term_le (m M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : ℝ → R2 → ℝ) (t : ℝ) (γ CX ℓ' : ℝ), PhaseHyp (X t) M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (Q : Pres2) (G0 lam : ℝ), 0 ≤ G0 → 0 ≤ lam →
      (∀ q : Fin 2, Q.om.g 0 q t = fun _ ↦ 0) →
      (∀ l, 1 ≤ l → l ≤ Q.om.L →
        ∀ q : Fin 2, EnvHyp (Q.om.g l q t) ℓ' G0 lam (N * l) (m + 2 * M + 2)) →
      ∀ (g : R2 → ℝ) (T : ℝ), ContDiff ℝ ∞ g → 0 ≤ T → Analysis.cnorm (m + 1) g ≤ ENNReal.ofReal T →
        ContDiff ℝ ∞ (advect (fun y ↦
          biotSavart (Pres2.realOm X N Q t) y - uMfun M X N Q.om t y) g) ∧
        tsupport (advect (fun y ↦ biotSavart (Pres2.realOm X N Q t) y - uMfun M X N Q.om t y) g) ⊆
          tsupport g ∧
        Analysis.cnorm m (advect (fun y ↦
          biotSavart (Pres2.realOm X N Q t) y - uMfun M X N Q.om t y) g) ≤
          ENNReal.ofReal (2 * (2 ^ m * (4 * ((Q.om.L : ℝ) + 1) * (C * (γ + CX) ^ e *
            (G0 * (2 * N * ((Q.om.L : ℝ) + 1)) ^ m * (lam / N) ^ (M + 1)))) * T)) := by
  obtain ⟨C, hC0, e, hU⟩ := exists_velCnorm_biotSavart_realOm_sub_uMfun_le m M
  refine ⟨C, hC0, e, ?_⟩
  intro X t γ CX ℓ' hPh N hN Q G0 lam hG0 hlam hzero hEnv g T hg hT hgT
  obtain ⟨-, -, -, hDsm, hDb⟩ := hU X t γ CX ℓ' hPh N hN Q G0 lam hG0 hlam hzero hEnv
  have hγ : 0 ≤ γ + CX := by linarith [hPh.one_le_γ, hPh.CX_pos]
  set Ub := 4 * ((Q.om.L : ℝ) + 1) * (C * (γ + CX) ^ e *
    (G0 * (2 * N * ((Q.om.L : ℝ) + 1)) ^ m * (lam / N) ^ (M + 1)))
  have hUb0 : 0 ≤ Ub := by positivity
  set D : R2 → R2 := fun y ↦ biotSavart (Pres2.realOm X N Q t) y - uMfun M X N Q.om t y
  have hcomp_sm : ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ D x i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp hDsm
  have hcomp_bd : ∀ i : Fin 2, Analysis.cnorm m (fun x ↦ D x i) ≤ ENNReal.ofReal Ub := by
    intro i
    have hle : Analysis.cnorm m (fun x ↦ D x i) ≤ velCnorm m D := by
      unfold velCnorm
      fin_cases i
      · exact le_self_add
      · exact le_add_self
    exact hle.trans hDb
  obtain ⟨hsm, hbd⟩ := cnorm_advect_le m D g Ub T hUb0 hT hcomp_sm hg hcomp_bd hgT
  refine ⟨hsm, ?_, hbd⟩
  apply tsupport_subset_tsupport_of_eq_zero
  intro y hy
  have h0 : ∀ i : Fin 2, pd i g y = 0 := by
    intro i
    have hsub : tsupport (∂[i] g) ⊆ tsupport g := PDE.tsupport_partialDeriv_subset i
    have : y ∉ tsupport (∂[i] g) := fun h ↦ hy (hsub h)
    have := image_eq_zero_of_notMem_tsupport this
    exact this
  simp [advect, h0]

/-- The velocity force norm of the advection term of `exists_cnorm_leak_term_le`, when `g` is
supported in a ball of radius `ρ`. -/
private theorem exists_velCnorm_leak_term_le (m M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : ℝ → R2 → ℝ) (t : ℝ) (γ CX ℓ' : ℝ), PhaseHyp (X t) M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (Q : Pres2) (G0 lam : ℝ), 0 ≤ G0 → 0 ≤ lam →
      (∀ q : Fin 2, Q.om.g 0 q t = fun _ ↦ 0) →
      (∀ l, 1 ≤ l → l ≤ Q.om.L →
        ∀ q : Fin 2, EnvHyp (Q.om.g l q t) ℓ' G0 lam (N * l) (m + 2 * M + 2)) →
      ∀ (g : R2 → ℝ) (T ρ : ℝ), ContDiff ℝ ∞ g → 0 ≤ T → Analysis.cnorm (m + 1) g ≤
        ENNReal.ofReal T →
        0 < ρ → tsupport g ⊆ Metric.ball (0 : R2) ρ →
        velCnorm m
          (biotSavart (advect (fun y ↦
            biotSavart (Pres2.realOm X N Q t) y - uMfun M X N Q.om t y) g)) ≤
          ENNReal.ofReal (2 * (2 * ρ * (2 * (2 ^ m * (4 * ((Q.om.L : ℝ) + 1) * (C * (γ + CX) ^ e *
            (G0 * (2 * N * ((Q.om.L : ℝ) + 1)) ^ m * (lam / N) ^ (M + 1)))) * T)))) := by
  obtain ⟨C, hC0, e, hcore⟩ := exists_cnorm_leak_term_le m M
  refine ⟨C, hC0, e, ?_⟩
  intro X t γ CX ℓ' hPh N hN Q G0 lam hG0 hlam hzero hEnv g T ρ hg hT hgT hρ hgs
  obtain ⟨hsm, hts, hbd⟩ := hcore X t γ CX ℓ' hPh N hN Q G0 lam hG0 hlam hzero hEnv g T hg hT hgT
  have hγ : 0 ≤ γ + CX := by linarith [hPh.one_le_γ, hPh.CX_pos]
  have hpos : 0 ≤ 2 * (2 ^ m * (4 * ((Q.om.L : ℝ) + 1) * (C * (γ + CX) ^ e *
      (G0 * (2 * N * ((Q.om.L : ℝ) + 1)) ^ m * (lam / N) ^ (M + 1)))) * T) := by positivity
  exact velCnorm_biotSavart_le _ hsm ρ hρ (hts.trans hgs) m _ hpos hbd

/-- `C L ^ C s ≤ max C 1 L ^ (max C 1) s` for `L ≥ 1`, `s ≥ 0`. -/
theorem mul_rpow_mul_le_max_one (C L s : ℝ) (hL : 1 ≤ L) (hs : 0 ≤ s) :
    C * L ^ C * s ≤ max C 1 * L ^ (max C 1) * s := by
  have hL0 : 0 < L := by linarith
  rcases le_or_gt C 0 with hC | _
  · have h1 : C * L ^ C * s ≤ 0 := by
      have : 0 ≤ L ^ C * s := mul_nonneg (Real.rpow_nonneg hL0.le C) hs
      nlinarith
    have h2 : 0 ≤ max C 1 * L ^ (max C 1) * s := by positivity
    linarith
  · rcases le_or_gt C 1 with hC1 | hC1
    · rw [max_eq_right hC1]
      have hLC : L ^ C ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hC1
      have : C * L ^ C ≤ 1 * L ^ (1 : ℝ) :=
        mul_le_mul hC1 hLC (Real.rpow_nonneg hL0.le C) zero_le_one
      exact mul_le_mul_of_nonneg_right this hs
    · rw [max_eq_left hC1.le]

/-- `C L ^ C s` is monotone in `C ≥ 1` for `L ≥ 1`, `s ≥ 0`. -/
theorem mul_rpow_mul_mono_of_one_le (C C' L s : ℝ) (hC : 1 ≤ C) (hCC : C ≤ C')
    (hL : 1 ≤ L) (hs : 0 ≤ s) :
    C * L ^ C * s ≤ C' * L ^ C' * s := by
  have hL0 : 0 < L := by linarith
  apply mul_le_mul_of_nonneg_right _ hs
  exact mul_le_mul hCC (Real.rpow_le_rpow_of_exponent_le hL hCC) (Real.rpow_nonneg hL0.le C)
    (by linarith)

/-- The envelope bound `EnvBoundAt` of a piece is monotone in its constant once that constant is at
least 1. -/
private theorem envBoundAt_mono_of_max_one_le (Pr : Profiles) (p : LayerParams) {κ : ℝ}
    {B : Background} (R : RecipeKin κ p.M B) (Nprev C C' : ℝ) (i m : ℕ) (t : ℝ)
    (hlog : 1 ≤ Real.log p.N) (hsc : 0 ≤ envScale p R i t) (hν : 0 ≤ B.nu κ p.N)
    (hC' : max C 1 ≤ C')
    (h : EnvBoundAt Pr p R Nprev C i m t) : EnvBoundAt Pr p R Nprev C' i m t := by
  intro l q
  obtain ⟨h1, h2⟩ := h l q
  have hs : 0 ≤ envScale p R i t * lamPow p m := mul_nonneg hsc (lamPow_pos p m).le
  have key : C * Real.log p.N ^ C * (envScale p R i t * lamPow p m) ≤
      C' * Real.log p.N ^ C' * (envScale p R i t * lamPow p m) :=
    (mul_rpow_mul_le_max_one C _ _ hlog hs).trans
      (mul_rpow_mul_mono_of_one_le _ _ _ _ (le_max_right _ _) hC' hlog hs)
  have key' : C * Real.log p.N ^ C * envScale p R i t * lamPow p m ≤
      C' * Real.log p.N ^ C' * envScale p R i t * lamPow p m := by linarith
  constructor
  · exact h1.trans (ENNReal.ofReal_le_ofReal key')
  · exact h2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left key' (mul_nonneg hν (Nat.cast_nonneg l))))

/-- Above a threshold, for each `jmax` and order `mtop` one constant `C₀ ≥ 1` gives the envelope
bounds `EnvBoundUpTo` of every piece `1 ≤ j ≤ jmax`. -/
theorem exists_envBoundUpTo_uniform (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (jmax mtop : ℕ), ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ jmax → EnvBoundUpTo Pr p R Nprev C₀ j mtop := by
  obtain ⟨Nthr, henv⟩ := exists_envBoundAt Pr β Cg
  refine ⟨Nthr, ?_⟩
  intro jmax mtop
  let P : ℝ → ℕ → Prop := fun C n ↦ 1 ≤ C ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt Pr p R Nprev C (n / (mtop + 1) + 1) (n % (mtop + 1)) t
  have hmono : ∀ C C' n, C ≤ C' → P C n → P C' n := by
    intro C C' n hCC ⟨hC1, hPC⟩
    refine ⟨le_trans hC1 hCC, ?_⟩
    intro p hpβ hpN κ B R K Nprev hG hS hA t ht
    have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
    have hsc : 0 ≤ envScale p R (n / (mtop + 1) + 1) t := by
      unfold envScale
      exact mul_nonneg (mul_nonneg (hA t ht).1 p.thetaSeed_pos.le) (by positivity)
    have hν := (piece_size_om_aux_nu p B K Nprev Cg hG).1
    exact envBoundAt_mono_of_max_one_le Pr p R Nprev C C' _ _ t hlog hsc hν
      (by rw [max_eq_left hC1]; exact hCC) (hPC p hpβ hpN R K Nprev hG hS hA t ht)
  have hex : ∀ n, ∃ C, P C n := by
    intro n
    obtain ⟨C, hC⟩ := henv (n % (mtop + 1)) (n / (mtop + 1) + 1) (Nat.le_add_left 1 _)
    refine ⟨max C 1, le_max_right _ _, ?_⟩
    intro p hpβ hpN κ B R K Nprev hG hS hA t ht
    have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
    have hsc : 0 ≤ envScale p R (n / (mtop + 1) + 1) t := by
      unfold envScale
      exact mul_nonneg (mul_nonneg (hA t ht).1 p.thetaSeed_pos.le) (by positivity)
    have hν := (piece_size_om_aux_nu p B K Nprev Cg hG).1
    exact envBoundAt_mono_of_max_one_le Pr p R Nprev C _ _ _ t hlog hsc hν le_rfl
      (hC p hpβ hpN R K Nprev hG hS hA t ht)
  obtain ⟨C₀, hC₀⟩ := exists_uniform_const P hmono hex ((jmax + 1) * (mtop + 1))
  have hC₀1 : 1 ≤ C₀ := (hC₀ 0 (Nat.zero_le _)).1
  refine ⟨C₀, hC₀1, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hS hA j _ hjm i hi1 hij m' hm' s hs
  have hn : (i - 1) * (mtop + 1) + m' ≤ (jmax + 1) * (mtop + 1) := by
    have : i - 1 ≤ jmax := by omega
    nlinarith
  have key := (hC₀ ((i - 1) * (mtop + 1) + m') hn).2 p hpβ hpN R K Nprev hG hS hA s hs
  have hdiv : ((i - 1) * (mtop + 1) + m') / (mtop + 1) + 1 = i := by
    rw [Nat.add_comm ((i-1) * (mtop+1)) m', Nat.add_mul_div_right _ _ (by omega : 0 < mtop + 1),
      Nat.div_eq_of_lt (by omega : m' < mtop + 1)]
    omega
  have hmod : ((i - 1) * (mtop + 1) + m') % (mtop + 1) = m' := by cas
  rw [hdiv, hmod] at key
  exact key

/-- Above a threshold, for each `k` and `jmax` one constant `T ≥ 1` bounds, for every piece
`1 ≤ j ≤ jmax`, the realised temperature and vorticity: smooth, supported in the ball of radius
`γ* ℓ`, with `C^k` norms at most `T (log N) ^ T` times their natural sizes. -/
theorem exists_piece_cnorm_targets (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (k jmax : ℕ), ∃ T : ℝ, 1 ≤ T ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ jmax → ∀ t ∈ Icc B.tIn B.τ,
        (ContDiff ℝ ∞ (Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ∧
          tsupport (Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ)))) ∧
        (ContDiff ℝ ∞ (Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ∧
          tsupport (Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * p.N ^ (p.β + k))) ∧
        (ContDiff ℝ ∞ (Pres2.realTh R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev j) j) t) ∧
          tsupport (Pres2.realTh R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev j) j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Pres2.realTh R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev j) j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ)))) ∧
        (ContDiff ℝ ∞ (Pres2.realOm R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev j) j) t) ∧
          tsupport (Pres2.realOm R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev j) j) t) ⊆
            Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
          Analysis.cnorm k (Pres2.realOm R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev j) j) t) ≤
            ENNReal.ofReal (T * Real.log p.N ^ T * p.N ^ (p.β + k))) := by
  obtain ⟨N₁, hth⟩ := piece_size_th Pr β Cg
  obtain ⟨N₂, hom⟩ := piece_size_om Pr β Cg
  obtain ⟨N₃, hsmooth⟩ := piece_smooth Pr β Cg
  obtain ⟨N₄, hphase⟩ := phaseHyp_of_gaugeHyp β Cg
  refine ⟨max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro k jmax
  let P : ℝ → ℕ → Prop := fun C n ↦ 1 ≤ C ∧ ∀ (p : LayerParams), p.β = β →
      max (max N₁ N₂) (max N₃ N₄) ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (Pres2.realTh R.X p.N (piece Pr p R Nprev (n + 1)) t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ))) ∧
        Analysis.cnorm k (Pres2.realOm R.X p.N (piece Pr p R Nprev (n + 1)) t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * p.N ^ (p.β + k))
  have hlog_of : ∀ {p : LayerParams} {κ : ℝ} {B : Background} {K : S4Const} {Nprev : ℝ},
      GaugeHyp κ p B K Nprev Cg → 1 ≤ Real.log p.N := by
    intro p κ B K Nprev hG
    have := Real.log_le_log (Real.exp_pos 1) hG.N_ge
    rwa [Real.log_exp] at this
  have hmono : ∀ C C' n, C ≤ C' → P C n → P C' n := by
    intro C C' n hCC ⟨hC1, hPC⟩
    refine ⟨le_trans hC1 hCC, ?_⟩
    intro p hpβ hpN κ B R K Nprev hG hS hA t ht
    obtain ⟨h1, h2⟩ := hPC p hpβ hpN R K Nprev hG hS hA t ht
    have hlog := hlog_of hG
    exact ⟨h1.trans (ENNReal.ofReal_le_ofReal (mul_rpow_mul_mono_of_one_le C C' _ _ hC1 hCC hlog
        (by positivity))),
      h2.trans (ENNReal.ofReal_le_ofReal (mul_rpow_mul_mono_of_one_le C C' _ _ hC1 hCC hlog
        (by positivity)))⟩
  have hex : ∀ n, ∃ C, P C n := by
    intro n
    obtain ⟨C1, hC1⟩ := hth k (n + 1) (Nat.le_add_left 1 n)
    obtain ⟨C2, hC2⟩ := hom k (n + 1) (Nat.le_add_left 1 n)
    refine ⟨max (max C1 C2) 1, le_max_right _ _, ?_⟩
    intro p hpβ hpN κ B R K Nprev hG hS hA t ht
    have hN1 : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpN
    have hN2 : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpN
    have hlog := hlog_of hG
    have hN0 := p.N_pos.le
    have hNge1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
    have hdrop : p.N ^ (-(2 * p.β * (((n + 1 : ℕ) : ℝ) - 1))) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hNge1
      have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
      have hb := p.β_pos
      nlinarith
    have h1 := hC1 p hpβ hN1 R K Nprev hG hS hA t ht
    have h2 := hC2 p hpβ hN2 R K Nprev hG hS hA t ht
    constructor
    · refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hs : 0 ≤ p.N ^ (-1 + p.β) * p.N ^ (k : ℝ) :=
        mul_nonneg (Real.rpow_nonneg hN0 _) (Real.rpow_nonneg hN0 _)
      calc C1 * Real.log p.N ^ C1 * p.N ^ (-1 + p.β) * p.N ^ (k : ℝ) * p.N ^
            (-(2 * p.β * (((n + 1 : ℕ) : ℝ) - 1)))
          ≤ max C1 1 * Real.log p.N ^ (max C1 1) * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ)) * 1 := by
            have := mul_rpow_mul_le_max_one C1 _ _ hlog hs
            have h0 : 0 ≤ max C1 1 * Real.log p.N ^ (max C1 1) *
                (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ)) :=
              mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_right _ _))
                (Real.rpow_nonneg (by linarith) _)) hs
            calc _ = (C1 * Real.log p.N ^ C1 * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ))) *
                  p.N ^ (-(2 * p.β * (((n + 1 : ℕ) : ℝ) - 1))) := by ring
              _ ≤ _ := mul_le_mul this hdrop (Real.rpow_nonneg hN0 _) h0
        _ ≤ max (max C1 C2) 1 * Real.log p.N ^ (max (max C1 C2) 1) *
            (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ)) := by
            rw [mul_one]
            exact mul_rpow_mul_mono_of_one_le _ _ _ _ (le_max_right _ _)
              (max_le_max (le_max_left _ _) le_rfl) hlog hs
    · refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
      have hs : 0 ≤ p.N ^ (p.β + k) := Real.rpow_nonneg hN0 _
      calc C2 * Real.log p.N ^ C2 * p.N ^ (p.β + k) * p.N ^ (-(2 * p.β * (((n + 1 : ℕ) : ℝ) - 1)))
          ≤ max C2 1 * Real.log p.N ^ (max C2 1) * p.N ^ (p.β + k) * 1 := by
            have := mul_rpow_mul_le_max_one C2 _ _ hlog hs
            have h0 : 0 ≤ max C2 1 * Real.log p.N ^ (max C2 1) * p.N ^ (p.β + k) :=
              mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_right _ _))
                (Real.rpow_nonneg (by linarith) _)) hs
            exact mul_le_mul this hdrop (Real.rpow_nonneg hN0 _) h0
        _ ≤ max (max C1 C2) 1 * Real.log p.N ^ (max (max C1 C2) 1) * p.N ^ (p.β + k) := by
            rw [mul_one]
            exact mul_rpow_mul_mono_of_one_le _ _ _ _ (le_max_right _ _)
              (max_le_max (le_max_right _ _) le_rfl) hlog hs
  obtain ⟨C, hC⟩ := exists_uniform_const P hmono hex jmax
  have hC1 : 1 ≤ C := (hC 0 (Nat.zero_le _)).1
  refine ⟨((jmax : ℝ) + 1) * C, by nlinarith, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hS hA j hj1 hjm t ht
  have hN3 : N₃ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpN
  have hN4 : N₄ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpN
  have hlog := hlog_of hG
  have hPh := hphase p hpβ hN4 R K Nprev hG hS t ht
  have hXs := contDiff_of_phaseHyp (R.X t) p.M p.gammaStar K.CX _ hPh
  obtain ⟨hsuppAll, hseed⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS t ht
  have hreg : ∀ i, 1 ≤ i →
      (ContDiff ℝ ∞ (Pres2.realTh R.X p.N (piece Pr p R Nprev i) t) ∧
        tsupport (Pres2.realTh R.X p.N (piece Pr p R Nprev i) t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        HasCompactSupport (Pres2.realTh R.X p.N (piece Pr p R Nprev i) t)) ∧
      (ContDiff ℝ ∞ (Pres2.realOm R.X p.N (piece Pr p R Nprev i) t) ∧
        tsupport (Pres2.realOm R.X p.N (piece Pr p R Nprev i) t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        HasCompactSupport (Pres2.realOm R.X p.N (piece Pr p R Nprev i) t)) := by
    intro i hi
    apply contDiff_realTh_realOm R.X t hXs p.N (piece Pr p R Nprev i) (p.gammaStar * p.ell)
    · intro l _ q
      exact ⟨(hsmooth p hpβ hN3 R K Nprev hG hS i hi t ht l q).1.1,
        ((hsuppAll i hi l q).1).trans hseed⟩
    · intro l _ q
      exact ⟨(hsmooth p hpβ hN3 R K Nprev hG hS i hi t ht l q).2.1.1,
        ((hsuppAll i hi l q).2.1).trans hseed⟩
  have hsize : ∀ i, 1 ≤ i → i ≤ jmax + 1 →
      Analysis.cnorm k (Pres2.realTh R.X p.N (piece Pr p R Nprev i) t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * (p.N ^ (-1 + p.β) * p.N ^ (k : ℝ))) ∧
      Analysis.cnorm k (Pres2.realOm R.X p.N (piece Pr p R Nprev i) t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * p.N ^ (p.β + k)) := by
    intro i hi1 hi2
    have := (hC (i - 1) (by omega)).2 p hpβ hpN R K Nprev hG hS hA t ht
    rwa [Nat.sub_add_cancel hi1] at this
  have hsT : 0 ≤ p.N ^ (-1 + p.β) * p.N ^ (k : ℝ) := by positivity
  have hsO : 0 ≤ p.N ^ (p.β + k) := by positivity
  have hCT : C ≤ ((jmax : ℝ) + 1) * C := by nlinarith
  have hjT : ∀ s : ℝ, 0 ≤ s → (j : ℝ) * (C * Real.log p.N ^ C * s) ≤
      ((jmax : ℝ) + 1) * C * Real.log p.N ^ (((jmax : ℝ) + 1) * C) * s := by
    intro s hs
    have hj' : (j : ℝ) ≤ (jmax : ℝ) + 1 := by
      have : (j : ℝ) ≤ jmax := by exact_mod_cast hjm
      linarith
    have h1 : Real.log p.N ^ C ≤ Real.log p.N ^ (((jmax : ℝ) + 1) * C) :=
      Real.rpow_le_rpow_of_exponent_le hlog hCT
    have h2 : 0 ≤ C * Real.log p.N ^ C * s :=
      mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)) hs
    calc (j : ℝ) * (C * Real.log p.N ^ C * s) ≤ ((jmax : ℝ) + 1) * (C * Real.log p.N ^ C * s) :=
          mul_le_mul_of_nonneg_right hj' h2
      _ = ((jmax : ℝ) + 1) * C * Real.log p.N ^ C * s := by ring
      _ ≤ ((jmax : ℝ) + 1) * C * Real.log p.N ^ (((jmax : ℝ) + 1) * C) * s := by
          apply mul_le_mul_of_nonneg_right _ hs
          exact mul_le_mul_of_nonneg_left h1 (by nlinarith)
  have h1T : ∀ s : ℝ, 0 ≤ s → C * Real.log p.N ^ C * s ≤
      ((jmax : ℝ) + 1) * C * Real.log p.N ^ (((jmax : ℝ) + 1) * C) * s := by
    intro s hs
    have := hjT s hs
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have h2 : 0 ≤ C * Real.log p.N ^ C * s :=
      mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)) hs
    nlinarith
  have hsumTh : Pres2.realTh R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev j) j) t =
      fun x ↦ ∑ i ∈ Finset.range j, Pres2.realTh R.X p.N (piece Pr p R Nprev (i + 1)) t x := by
    funext x
    unfold Def46.sumTo
    rw [realPres2_linear_aux_thsum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [((pieceFam_stable Pr p R Nprev j (i + 1)).1 (by simp at hi; omega))]
  have hsumOm : Pres2.realOm R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev j) j) t =
      fun x ↦ ∑ i ∈ Finset.range j, Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) t x := by
    funext x
    unfold Def46.sumTo
    rw [realPres2_linear_aux_omsum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [((pieceFam_stable Pr p R Nprev j (i + 1)).1 (by simp at hi; omega))]
  have hkle : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  -- A sum of `j` smooth functions supported in the ball, each of `C^k` norm at most
  -- `C (log N)^C b`, is smooth, supported in the ball and of `C^k` norm at most `T (log N)^T b`.
  have hsumBound : ∀ (F : ℕ → R2 → ℝ) (b : ℝ), 0 ≤ b →
      (∀ i, ContDiff ℝ ∞ (F i) ∧ tsupport (F i) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell)) →
      (∀ i < j, Analysis.cnorm k (F i) ≤ ENNReal.ofReal (C * Real.log p.N ^ C * b)) →
      ContDiff ℝ ∞ (fun x ↦ ∑ i ∈ Finset.range j, F i x) ∧
        tsupport (fun x ↦ ∑ i ∈ Finset.range j, F i x) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        Analysis.cnorm k (fun x ↦ ∑ i ∈ Finset.range j, F i x) ≤
          ENNReal.ofReal (((jmax : ℝ) + 1) * C * Real.log p.N ^ (((jmax : ℝ) + 1) * C) * b) := by
    intro F b hb hF hFb
    refine ⟨ContDiff.sum fun i _ ↦ (hF i).1,
      tsupport_finset_sum_subset _ _ _ fun i _ ↦ (hF i).2, ?_⟩
    calc _ ≤ ∑ i ∈ Finset.range j, Analysis.cnorm k (F i) :=
          Analysis.cnorm_finset_sum_le k F j fun i _ ↦ (hF i).1.of_le hkle
      _ ≤ ∑ _ ∈ Finset.range j, ENNReal.ofReal (C * Real.log p.N ^ C * b) :=
          Finset.sum_le_sum fun i hi ↦ hFb i (Finset.mem_range.1 hi)
      _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg j)]
          exact ENNReal.ofReal_le_ofReal (hjT _ hb)
  refine ⟨⟨(hreg j hj1).1.1, (hreg j hj1).1.2.1, (hsize j hj1 (by omega)).1.trans
      (ENNReal.ofReal_le_ofReal (h1T _ hsT))⟩,
    ⟨(hreg j hj1).2.1, (hreg j hj1).2.2.1, (hsize j hj1 (by omega)).2.trans
      (ENNReal.ofReal_le_ofReal (h1T _ hsO))⟩, ?_, ?_⟩
  · rw [hsumTh]
    exact hsumBound (fun i ↦ Pres2.realTh R.X p.N (piece Pr p R Nprev (i + 1)) t) _ hsT
      (fun i ↦ ⟨(hreg (i + 1) (Nat.le_add_left 1 i)).1.1,
        (hreg (i + 1) (Nat.le_add_left 1 i)).1.2.1⟩)
      fun i hi ↦ (hsize (i + 1) (Nat.le_add_left 1 i) (by omega)).1
  · rw [hsumOm]
    exact hsumBound (fun i ↦ Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) t) _ hsO
      (fun i ↦ ⟨(hreg (i + 1) (Nat.le_add_left 1 i)).2.1,
        (hreg (i + 1) (Nat.le_add_left 1 i)).2.2.1⟩)
      fun i hi ↦ (hsize (i + 1) (Nat.le_add_left 1 i) (by omega)).2

/-- For `0 < β ≤ 1/80`, `m₀ ≤ 1/(8β)` and `M + 1 ≥ 1/β²`, the exponent
`2m₀ + 1 + 2β - (1 - 2β)(M + 1)` is at most `-3`. -/
theorem two_m0_add_one_sub_le (β : ℝ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 80) (m0 M : ℕ)
    (hm0 : (m0 : ℝ) ≤ 1 / (8 * β)) (hM : 1 / β ^ 2 ≤ (M : ℝ) + 1) :
    2 * (m0 : ℝ) + 1 + 2 * β - (1 - 2 * β) * ((M : ℝ) + 1) ≤ -3 := by
  have h12 : 0 < 1 - 2 * β := by linarith
  have hM' : (1 - 2 * β) * (1 / β ^ 2) ≤ (1 - 2 * β) * ((M : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hM h12.le
  have hkey : 2 * (1 / (8 * β)) + 4 + 2 * β ≤ (1 - 2 * β) * (1 / β ^ 2) := by
    rw [ge_iff_le.symm.eq] at *
    have hb2 : 0 < β ^ 2 := by positivity
    rw [show (1 - 2 * β) * (1 / β ^ 2) = (1 - 2 * β) / β ^ 2 by ring, ge_iff_le, le_div_iff₀ hb2]
    have : (2 * (1 / (8 * β)) + 4 + 2 * β) * β ^ 2 = β / 4 + 4 * β ^ 2 + 2 * β ^ 3 := by grind
    rw [this]
    nlinarith [hβ0, hβ, sq_nonneg β, mul_pos hβ0 hβ0]
  linarith

/-- Arithmetic for the final steps of `cnorm_leak_brace_le`: the product of the velocity error bound
and the size of what it advects is at most a gauge power times `N ^ (-3)`. -/
theorem leak_term_arith (β : ℝ) (hβ0 : 0 < β) (hβ : β ≤ 1 / 80) (m0 M ed : ℕ)
    (hm0 : (m0 : ℝ) ≤ 1 / (8 * β)) (hM : 1 / β ^ 2 ≤ (M : ℝ) + 1)
    (N G Γ Cd C₀ T γ CX Lr G0 lam Tg ν ϑ Lc : ℝ)
    (hN : 1 ≤ N) (hG : 1 ≤ G) (hΓ : 1 ≤ Γ) (hCd : 0 ≤ Cd) (hC₀ : 1 ≤ C₀) (hT : 1 ≤ T) (hLc : 0 ≤ Lc)
    (hγ : 0 ≤ γ) (hγΓ : γ ≤ Γ) (hCX : 0 ≤ CX) (hCXΓ : CX ≤ Γ)
    (hLr0 : 0 ≤ Lr) (hLr : Lr + 1 ≤ 2 ^ (M + 1))
    (hν : ν ≤ N * Γ) (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ ≤ 2 * N ^ (-1 + β))
    (hG00 : 0 ≤ G0) (hG0 : G0 ≤ ν * Lc * (C₀ * G ^ C₀) * ϑ)
    (hlam : lam = N ^ (2 * β))
    (hTg0 : 0 ≤ Tg) (hTg : Tg ≤ T * G ^ T * N ^ (β + m0 + 1)) :
    2 * (2 ^ m0 * (4 * (Lr + 1) * (Cd * (γ + CX) ^ ed *
        (G0 * (2 * N * (Lr + 1)) ^ m0 * (lam / N) ^ (M + 1)))) * Tg) ≤
      (2 * 2 ^ m0 * 4 * 2 ^ (M + 1) * Cd * 2 ^ ed * Lc * C₀ * 2 * (2 * 2 ^ (M + 1)) ^ m0 * T) *
        (Γ ^ (ed + 1) * G ^ (C₀ + T)) * N ^ (-3 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hexpo := two_m0_add_one_sub_le β hβ0 hβ m0 M hm0 hM
  have h1 : (γ + CX) ^ ed ≤ (2 * Γ) ^ ed := pow_le_pow_left₀ (by linarith) (by linarith) ed
  have hν' : ν ≤ N ^ (1 : ℝ) * Γ := by rwa [Real.rpow_one]
  have h2 : G0 ≤ (N ^ (1 : ℝ) * Γ) * Lc * (C₀ * G ^ C₀) * (2 * N ^ (-1 + β)) := by
    refine hG0.trans ?_
    have : 0 ≤ C₀ * G ^ C₀ := mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
    gcongr
  have h3 : (2 * N * (Lr + 1)) ^ m0 ≤ (2 * 2 ^ (M + 1)) ^ m0 * N ^ (m0 : ℝ) := by
    rw [Real.rpow_natCast, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  have h4 : (lam / N) ^ (M + 1) = N ^ ((2 * β - 1) * ((M : ℝ) + 1)) := by
    rw [hlam, ← Real.rpow_sub_one hN0.ne', ← Nat.cast_add_one, ← Real.rpow_mul_natCast hN0.le]
  have hΓ0 : 0 ≤ Γ := by linarith
  have hGpos : 0 < G := by linarith
  set E := 2 * (m0 : ℝ) + 1 + 2 * β - (1 - 2 * β) * ((M : ℝ) + 1) with hE
  have hNE : N ^ E ≤ N ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN hexpo
  have hNprod : N ^ (1 : ℝ) * N ^ (-1 + β) * N ^ (m0 : ℝ) * N ^ ((2 * β - 1) * ((M : ℝ) + 1)) *
      N ^ (β + m0 + 1)
      = N ^ E := by
    rw [hE, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 1; ring
  calc 2 * (2 ^ m0 * (4 * (Lr + 1) * (Cd * (γ + CX) ^ ed *
          (G0 * (2 * N * (Lr + 1)) ^ m0 * (lam / N) ^ (M + 1)))) * Tg)
      ≤ 2 * (2 ^ m0 * (4 * 2 ^ (M + 1) * (Cd * (2 * Γ) ^ ed *
          (((N ^ (1 : ℝ) * Γ) * Lc * (C₀ * G ^ C₀) * (2 * N ^ (-1 + β))) *
            ((2 * 2 ^ (M + 1)) ^ m0 * N ^ (m0 : ℝ)) *
            N ^ ((2 * β - 1) * ((M : ℝ) + 1))))) * (T * G ^ T * N ^ (β + m0 + 1))) := by
        rw [h4]
        have : 0 ≤ C₀ * G ^ C₀ := mul_nonneg (by linarith) (Real.rpow_nonneg hGpos.le _)
        gcongr
    _ = (2 * 2 ^ m0 * 4 * 2 ^ (M + 1) * Cd * 2 ^ ed * Lc * C₀ * 2 * (2 * 2 ^ (M + 1)) ^ m0 * T) *
          (Γ ^ (ed + 1) * G ^ (C₀ + T)) *
          (N ^ (1 : ℝ) * N ^ (-1 + β) * N ^ (m0 : ℝ) * N ^
            ((2 * β - 1) * ((M : ℝ) + 1)) * N ^ (β + m0 + 1)) := by
        rw [mul_pow, pow_succ, Real.rpow_add hGpos]; ring
    _ ≤ _ := by
        rw [hNprod]
        apply mul_le_mul_of_nonneg_left hNE
        have : 0 ≤ Γ ^ (ed + 1) * G ^ (C₀ + T) :=
          mul_nonneg (pow_nonneg hΓ0 _) (Real.rpow_nonneg hGpos.le _)
        positivity

/-- `Γ ^ n G ^ c ≤ G ^ (max Cg 0 n + c)` when `Γ ≤ G ^ max Cg 0` and `G ≥ 1`. -/
theorem pow_mul_rpow_le_rpow (Γ G Cg c : ℝ) (n : ℕ) (hΓ0 : 0 ≤ Γ)
    (hΓG : Γ ≤ G ^ max Cg 0) (hG : 1 ≤ G) :
    Γ ^ n * G ^ c ≤ G ^ (max Cg 0 * (n : ℝ) + c) := by
  rw [Real.rpow_add (by linarith), Real.rpow_mul (by linarith)]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by linarith) _)
  calc Γ ^ n ≤ (G ^ max Cg 0) ^ n := pow_le_pow_left₀ hΓ0 hΓG _
    _ = (G ^ max Cg 0) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm

/-- A background constant `P ≤ Γ ≤ G ^ max Cg 0` satisfies `P ^ k ≤ T' G ^ T' x` for `T'` large and
`x ≥ 1`. -/
theorem pow_le_mul_rpow_mul (P Γ G T' Cg x : ℝ) (k : ℕ) (hP1 : 1 ≤ P) (hPΓ : P ≤ Γ)
    (hΓG : Γ ≤ G ^ max Cg 0) (hG : 1 ≤ G) (hT' : max Cg 0 * (k : ℝ) + 1 ≤ T')
    (hT'1 : 1 ≤ T') (hx : 1 ≤ x) :
    P ^ k ≤ T' * G ^ T' * x := by
  have hΓ0 : 0 ≤ Γ := by linarith
  have h1 : P ^ k ≤ G ^ T' := by
    have := pow_mul_rpow_le_rpow Γ G Cg 0 k hΓ0 hΓG hG
    rw [Real.rpow_zero, mul_one, add_zero] at this
    calc P ^ k ≤ Γ ^ k := pow_le_pow_left₀ (by linarith) hPΓ _
      _ ≤ G ^ (max Cg 0 * (k : ℝ)) := this
      _ ≤ G ^ T' := Real.rpow_le_rpow_of_exponent_le hG (by linarith)
  have hGT : 0 ≤ G ^ T' := Real.rpow_nonneg (by linarith) _
  calc P ^ k ≤ G ^ T' := h1
    _ = 1 * G ^ T' * 1 := by ring
    _ ≤ T' * G ^ T' * x := mul_le_mul (mul_le_mul_of_nonneg_right hT'1 hGT) hx zero_le_one
        (mul_nonneg (by linarith) hGT)

/-- A bound `A Γ ^ n G ^ c N ^ (-3)` gives `N ^ (-2)` once the absorbed gauge factor is below
`N`. -/
theorem le_rpow_neg_two_of_absorb (A Y Γ G Cg c N : ℝ) (n : ℕ) (hA : 0 ≤ A) (hΓ0 : 0 ≤ Γ)
    (hΓG : Γ ≤ G ^ max Cg 0) (hG : 1 ≤ G) (hN : 0 < N)
    (hY : Y ≤ A * (Γ ^ n * G ^ c) * N ^ (-3 : ℝ))
    (habs : A * G ^ (max Cg 0 * (n : ℝ) + c) * N ^ (-3 : ℝ) ≤ N ^ (-(2 : ℝ))) :
      Y ≤ N ^ (-(2 : ℝ)) := by
  refine hY.trans (le_trans ?_ habs)
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN.le _)
  exact mul_le_mul_of_nonneg_left (pow_mul_rpow_le_rpow Γ G Cg c n hΓ0 hΓG hG) hA

/-- The same absorption for the velocity force norm, with the extra factor `4ρ` of
`velCnorm_biotSavart_le`. -/
private theorem lemma48_d_aux_finω (A Y Γ G Cg c N ρ : ℝ) (n : ℕ) (hA : 0 ≤ A) (hΓ0 : 0 ≤ Γ)
    (hΓG : Γ ≤ G ^ max Cg 0) (hG : 1 ≤ G) (hN : 0 < N) (hY0 : 0 ≤ Y) (hρ : ρ ≤ 2 * Γ)
    (hY : Y ≤ A * (Γ ^ n * G ^ c) * N ^ (-3 : ℝ))
    (habs : (8 * A) * G ^ (max Cg 0 * ((n + 1 : ℕ) : ℝ) + c) * N ^ (-3 : ℝ) ≤ N ^ (-(2 : ℝ))) :
    2 * (2 * ρ * Y) ≤ N ^ (-(2 : ℝ)) := by
  have h1 : 2 * (2 * ρ * Y) ≤ (8 * A) * (Γ ^ (n + 1) * G ^ c) * N ^ (-3 : ℝ) := by
    calc 2 * (2 * ρ * Y) ≤ 2 * (2 * (2 * Γ) * (A * (Γ ^ n * G ^ c) * N ^ (-3 : ℝ))) := by gcongr
      _ = (8 * A) * (Γ ^ (n + 1) * G ^ c) * N ^ (-3 : ℝ) := by ring
  exact le_rpow_neg_two_of_absorb (8 * A) _ Γ G Cg c N (n + 1) (by linarith) hΓ0 hΓG hG hN h1 habs

/-- For every `A` and `a`, `A (log N) ^ a N ^ (-3) ≤ N ^ (-2)` for all large `N`. -/
theorem exists_log_rpow_mul_le (A a : ℝ) : ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → 1 ≤ N →
    A * Real.log N ^ a * N ^ (-3 : ℝ) ≤ N ^ (-(2 : ℝ)) := by
  obtain ⟨N₀, h⟩ := polylog_absorb A a 1 one_pos
  refine ⟨N₀, fun N hN hN1 ↦ ?_⟩
  have hN0 : 0 < N := by linarith
  calc A * Real.log N ^ a * N ^ (-3 : ℝ) ≤ N ^ (1 : ℝ) * N ^ (-3 : ℝ) :=
        mul_le_mul_of_nonneg_right (h N hN) (Real.rpow_nonneg hN0.le _)
    _ = N ^ (-(2 : ℝ)) := by rw [← Real.rpow_add hN0]; norm_num

/-- The orders of a layer: `m₀ = ⌊1/(8β)⌋ - 10`, `M = ⌈1/β²⌉`, so `m₀ ≤ 1/(8β)` and
`1/β² ≤ M + 1`. -/
theorem layerParams_orders (p : LayerParams) :
    p.m0 = Nat.floor (1 / (8 * p.β)) - 10 ∧ p.M = Nat.ceil (1 / p.β ^ 2) ∧
    ((p.m0 : ℝ) ≤ 1 / (8 * p.β)) ∧ (1 / p.β ^ 2 ≤ (p.M : ℝ) + 1) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have h1 : ((Nat.floor (1 / (8 * p.β)) - 10 : ℕ) : ℝ) ≤ (Nat.floor (1 / (8 * p.β)) : ℝ) := by
      norm_num
    have h2 : (Nat.floor (1 / (8 * p.β)) : ℝ) ≤ 1 / (8 * p.β) :=
      Nat.floor_le (by have := p.β_pos; positivity)
    exact h1.trans h2
  · have := Nat.le_ceil (1 / p.β ^ 2)
    change 1 / p.β ^ 2 ≤ ((Nat.ceil (1 / p.β ^ 2) : ℕ) : ℝ) + 1
    linarith

/-- Under `AmpBound`, the envelope scale of piece `j ≥ 1` is nonnegative, at most `growth θ_seed`,
equal to it for `j = 1`, and `growth θ_seed ≤ 2 N ^ (-1 + β)`. -/
theorem envScale_bounds (p : LayerParams) {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B)
    (hA : AmpBound p R) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (j : ℕ) (hj : 1 ≤ j) (hN1 : 1 ≤ p.N) :
    0 ≤ envScale p R j t ∧ envScale p R j t ≤ R.growth t * p.thetaSeed ∧
      envScale p R 1 t = R.growth t * p.thetaSeed ∧ 0 ≤ R.growth t * p.thetaSeed ∧
      R.growth t * p.thetaSeed ≤ 2 * p.N ^ (-1 + p.β) := by
  have hϑ0 : 0 ≤ R.growth t * p.thetaSeed := mul_nonneg (hA t ht).1 p.thetaSeed_pos.le
  have hx : p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hN1
    have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have h2 := p.β_pos
    have : 0 ≤ 2 * p.β * ((j : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  refine ⟨?_, ?_, ?_, hϑ0, (hA t ht).2⟩
  · unfold envScale; exact mul_nonneg hϑ0 (by positivity)
  · unfold envScale
    calc R.growth t * p.thetaSeed * p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) ≤
          R.growth t * p.thetaSeed * 1 :=
        mul_le_mul_of_nonneg_left hx hϑ0
      _ = _ := mul_one _
  · unfold envScale
    rw [show ((1 : ℕ) : ℝ) - 1 = 0 by norm_num, mul_zero, neg_zero, Real.rpow_zero, mul_one]

/-- Above a threshold, the vorticity of piece `j`, `1 ≤ j ≤ M`, has no harmonic 0, at most
`2 ^ (M + 1)` harmonics, and envelope hypotheses on each harmonic, from the bounds
`EnvBoundUpTo`. -/
theorem piece_vorticity_envHyp (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (C₀ : ℝ), 1 ≤ C₀ → ∀ (j mtop : ℕ), 1 ≤ j → j ≤ p.M → EnvBoundUpTo Pr p R Nprev C₀ j mtop →
      ∀ t ∈ Icc B.tIn B.τ,
        ((∀ q : Fin 2, (pieceFam Pr p R Nprev j j).om.g 0 q t = fun _ ↦ 0) ∧
          ((pieceFam Pr p R Nprev j j).om.L : ℝ) + 1 ≤ 2 ^ (p.M + 1) ∧
          ∀ l, 1 ≤ l → l ≤ (pieceFam Pr p R Nprev j j).om.L → ∀ q : Fin 2,
            EnvHyp ((pieceFam Pr p R Nprev j j).om.g l q t) (p.gammaStar * p.ell)
              (B.nu κ p.N * (((p.M : ℝ) + 1) * 2 ^ p.M) * (C₀ * Real.log p.N ^ C₀) *
                (R.growth t * p.thetaSeed))
              (p.N ^ (2 * p.β)) (p.N * l) mtop) ∧
        ((∀ q : Fin 2, (Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g 0 q t = fun _ ↦ 0) ∧
          ((Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.L : ℝ) + 1 ≤ 2 ^ (p.M + 1) ∧
          ∀ l, 1 ≤ l → l ≤ (Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.L → ∀ q : Fin 2,
            EnvHyp ((Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l q t)
              (p.gammaStar * p.ell)
              (B.nu κ p.N * (((p.M : ℝ) + 1) * 2 ^ p.M) * (C₀ * Real.log p.N ^ C₀) *
                (R.growth t * p.thetaSeed))
              (p.N ^ (2 * p.β)) (p.N * l) mtop) := by
  obtain ⟨N₂, henvH⟩ := envHyp_of_envBoundUpTo Pr β Cg
  obtain ⟨N₇, hsumTo⟩ := sumTo_envHyp Pr β Cg
  refine ⟨max N₂ N₇, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hS hA C₀ hC₀1 j mtop hj1 hjM hUp t ht
  have hN2 : N₂ ≤ p.N := le_trans (le_max_left _ _) hpN
  have hN7 : N₇ ≤ p.N := le_trans (le_max_right _ _) hpN
  have hN1' : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  obtain ⟨hν0, -⟩ := piece_size_om_aux_nu p B K Nprev Cg hG
  obtain ⟨hes0, hesj, hes1, hϑ0, -⟩ := envScale_bounds p R hA t ht j hj1 hN1'
  have hCG : 0 ≤ C₀ * Real.log p.N ^ C₀ :=
    mul_nonneg (le_trans zero_le_one hC₀1) (Real.rpow_nonneg (le_trans zero_le_one hlog) _)
  have hLc0 : (0 : ℝ) ≤ ((p.M : ℝ) + 1) * 2 ^ p.M := by positivity
  have hG0c0 : 0 ≤ B.nu κ p.N * (((p.M : ℝ) + 1) * 2 ^ p.M) * (C₀ * Real.log p.N ^ C₀) *
      (R.growth t * p.thetaSeed) := mul_nonneg (mul_nonneg (mul_nonneg hν0 hLc0) hCG) hϑ0
  have hZj : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j :=
    (pieceFam_stable Pr p R Nprev j j).1 le_rfl
  obtain ⟨-, hLom, -, -, -, hz_om, -, -⟩ := piece_bands Pr p R Nprev j hj1
  have h2M : ((2 ^ p.M : ℕ) : ℝ) = (2 : ℝ) ^ p.M := by push_cast; ring
  have hpow_j : ((2 ^ j : ℕ) : ℝ) ≤ (2 : ℝ) ^ p.M := by
    rw [← h2M]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) hjM
  have h2Lc : (2 : ℝ) ^ p.M ≤ ((p.M : ℝ) + 1) * 2 ^ p.M := by norm_num
  have h2pow : (2 : ℝ) ^ p.M + 1 ≤ 2 ^ (p.M + 1) := by
    rw [pow_succ]; have : (1 : ℝ) ≤ 2 ^ p.M := one_le_pow₀ (by norm_num); linarith
  have hLr : ((piece Pr p R Nprev j).om.L : ℝ) ≤ 2 ^ p.M :=
    le_trans (by exact_mod_cast hLom) hpow_j
  constructor
  · rw [hZj]
    refine ⟨fun q ↦ hz_om q t, le_trans (by linarith) h2pow, ?_⟩
    intro l hl1 hlL q
    have h := (henvH p hpβ hN2 R K Nprev hG hS C₀ j mtop hUp j hj1 le_rfl t ht l hl1 q).2
    apply envHyp_mono_size h
    apply max_le hG0c0
    have hlr : (l : ℝ) ≤ ((p.M : ℝ) + 1) * 2 ^ p.M :=
      le_trans (le_trans (by exact_mod_cast hlL) hLr) h2Lc
    calc B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R j t)
        = B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀) * envScale p R j t := by ring
      _ ≤ B.nu κ p.N * (((p.M : ℝ) + 1) * 2 ^ p.M) * (C₀ * Real.log p.N ^ C₀) *
          (R.growth t * p.thetaSeed) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlr hν0) hCG) hesj hes0
            (mul_nonneg (mul_nonneg hν0 hLc0) hCG)
  · obtain ⟨hz0S, hLS, hEnvS0⟩ := hsumTo p hpβ hN7 R K Nprev hG hS hA C₀ j mtop hUp (j - 1)
        (Nat.sub_le j 1) t ht
    have hLrS : ((Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.L : ℝ) ≤ 2 ^ p.M := by
      have h1 : ((Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.L : ℝ) ≤
          ((2 ^ (j - 1) : ℕ) : ℝ) := by
        exact_mod_cast hLS.2
      have h2 : ((2 ^ (j - 1) : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.sub_le j 1)
      exact h1.trans (h2.trans hpow_j)
    refine ⟨fun q ↦ (hz0S q).2, le_trans (by linarith) h2pow, ?_⟩
    intro l hl1 hlL q
    have h := (hEnvS0 l hl1 q).2
    apply envHyp_mono_size h
    rw [max_eq_right hCG, hes1]
    have hjl : ((j - 1 : ℕ) : ℝ) * (l : ℝ) ≤ ((p.M : ℝ) + 1) * 2 ^ p.M := by
      have h1 : ((j - 1 : ℕ) : ℝ) ≤ (p.M : ℝ) + 1 := by
        have : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
        have : (j : ℝ) ≤ p.M := by exact_mod_cast hjM
        linarith
      have h2 : (l : ℝ) ≤ 2 ^ p.M := le_trans (by exact_mod_cast hlL) hLrS
      exact mul_le_mul h1 h2 (Nat.cast_nonneg l) (by linarith [Nat.cast_nonneg (α := ℝ) p.M])
    calc B.nu κ p.N * (((j - 1 : ℕ) : ℝ) *
          (C₀ * Real.log p.N ^ C₀ * (R.growth t * p.thetaSeed))) * l
        = B.nu κ p.N * ((((j - 1 : ℕ) : ℝ)) * l) * (C₀ * Real.log p.N ^ C₀) *
          (R.growth t * p.thetaSeed) := by
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hjl hν0) hCG) hϑ0

/-- Final temperature estimate of `cnorm_leak_brace_le`: the velocity error of a vorticity
presentation advecting `g` is at most `N ^ (-2)` in `C^m`, under the envelope hypotheses at scale
`λ = N ^ (2β)` and the gauge bounds. -/
private theorem lemma48_d_aux_finalθ (mβ Mβ : ℕ) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∃ ed : ℕ,
    ∀ (X : ℝ → R2 → ℝ) (t : ℝ) (γ CX ℓ' : ℝ), PhaseHyp (X t) Mβ γ CX ℓ' →
    ∀ (N βr : ℝ), 1 ≤ N → ∀ (Q : Pres2) (G0 : ℝ), 0 ≤ G0 →
      (∀ q : Fin 2, Q.om.g 0 q t = fun _ ↦ 0) →
      (∀ l, 1 ≤ l → l ≤ Q.om.L →
        ∀ q : Fin 2, EnvHyp (Q.om.g l q t) ℓ' G0 (N ^ (2 * βr)) (N * l) (mβ + 2 * Mβ + 2)) →
      ∀ (g : R2 → ℝ) (Tg : ℝ), ContDiff ℝ ∞ g → 0 ≤ Tg → Analysis.cnorm (mβ + 1) g ≤
        ENNReal.ofReal Tg →
      ∀ (G Γ C₀ T' Lc ν ϑ Cg : ℝ), 0 < βr → βr ≤ 1 / 80 → (mβ : ℝ) ≤ 1 / (8 * βr) →
      1 / βr ^ 2 ≤ (Mβ : ℝ) + 1 →
        1 ≤ G → 1 ≤ Γ → Γ ≤ G ^ max Cg 0 → 1 ≤ C₀ → 1 ≤ T' → 0 ≤ Lc → 0 ≤ γ → γ ≤ Γ →
        0 ≤ CX → CX ≤ Γ →
        (Q.om.L : ℝ) + 1 ≤ 2 ^ (Mβ + 1) → 0 ≤ ν → ν ≤ N * Γ → 0 ≤ ϑ → ϑ ≤ 2 * N ^ (-1 + βr) →
        G0 ≤ ν * Lc * (C₀ * G ^ C₀) * ϑ → Tg ≤ T' * G ^ T' * N ^ (βr + mβ + 1) →
        (2 * 2 ^ mβ * 4 * 2 ^ (Mβ + 1) * Cd * 2 ^ ed * Lc * C₀ * 2 * (2 * 2 ^ (Mβ + 1)) ^ mβ * T') *
            G ^ (max Cg 0 * ((ed + 1 : ℕ) : ℝ) + (C₀ + T')) * N ^ (-3 : ℝ) ≤ N ^ (-(2 : ℝ)) →
        Analysis.cnorm mβ (advect (fun y ↦
          biotSavart (Pres2.realOm X N Q t) y - uMfun Mβ X N Q.om t y) g) ≤
          ENNReal.ofReal (N ^ (-(2 : ℝ))) := by
  obtain ⟨Cd, hCd0, ed, hcore⟩ := exists_cnorm_leak_term_le mβ Mβ
  refine ⟨Cd, hCd0, ed, ?_⟩
  intro X t γ CX ℓ' hPh N βr hN Q G0 hG0 hzero hEnv g Tg hg hTg0 hgb G Γ C₀ T' Lc ν ϑ
      Cg hβ0 hβ hm0 hM
    hG1 hΓ1 hΓG hC₀ hT' hLc hγ0 hγΓ hCX0 hCXΓ hLr _ hν hϑ0 hϑ hG0le hTgle habs
  have hN0 : 0 < N := by linarith
  have hlam0 : 0 ≤ N ^ (2 * βr) := Real.rpow_nonneg hN0.le _
  have h := (hcore X t γ CX ℓ' hPh N hN Q G0 _ hG0 hlam0 hzero hEnv g Tg hg hTg0 hgb).2.2
  have h1 := leak_term_arith βr hβ0 hβ mβ Mβ ed hm0 hM N G Γ Cd C₀ T' γ CX (Q.om.L) G0
      (N ^ (2 * βr)) Tg
    ν ϑ Lc hN hG1 hΓ1 hCd0 hC₀ hT' hLc hγ0 hγΓ hCX0 hCXΓ (Nat.cast_nonneg _) hLr hν hϑ0 hϑ hG0
      hG0le rfl hTg0 hTgle
  have hA0 : 0 ≤ 2 * 2 ^ mβ * 4 * 2 ^ (Mβ + 1) * Cd * 2 ^ ed * Lc * C₀ * 2 *
      (2 * 2 ^ (Mβ + 1)) ^ mβ * T' := by
    positivity
  exact h.trans (ENNReal.ofReal_le_ofReal
    (le_rpow_neg_two_of_absorb _ _ Γ G Cg (C₀ + T') N (ed + 1) hA0
      (by linarith) hΓG hG1 hN0 h1 habs))

/-- Final vorticity estimate of `cnorm_leak_brace_le`: the same advection term, for `g` supported in
a ball of radius `ρ ≤ 2Γ`, has velocity force norm at most `N ^ (-2)`. -/
private theorem lemma48_d_aux_finalω (mβ Mβ : ℕ) :
    ∃ Cd : ℝ, 0 ≤ Cd ∧ ∃ ed : ℕ,
    ∀ (X : ℝ → R2 → ℝ) (t : ℝ) (γ CX ℓ' : ℝ), PhaseHyp (X t) Mβ γ CX ℓ' →
    ∀ (N βr : ℝ), 1 ≤ N → ∀ (Q : Pres2) (G0 : ℝ), 0 ≤ G0 →
      (∀ q : Fin 2, Q.om.g 0 q t = fun _ ↦ 0) →
      (∀ l, 1 ≤ l → l ≤ Q.om.L →
        ∀ q : Fin 2, EnvHyp (Q.om.g l q t) ℓ' G0 (N ^ (2 * βr)) (N * l) (mβ + 2 * Mβ + 2)) →
      ∀ (g : R2 → ℝ) (Tg ρ : ℝ), ContDiff ℝ ∞ g → 0 ≤ Tg → Analysis.cnorm (mβ + 1) g ≤
        ENNReal.ofReal Tg →
        0 < ρ → tsupport g ⊆ Metric.ball (0 : R2) ρ →
      ∀ (G Γ C₀ T' Lc ν ϑ Cg : ℝ), 0 < βr → βr ≤ 1 / 80 → (mβ : ℝ) ≤ 1 / (8 * βr) →
      1 / βr ^ 2 ≤ (Mβ : ℝ) + 1 →
        1 ≤ G → 1 ≤ Γ → Γ ≤ G ^ max Cg 0 → 1 ≤ C₀ → 1 ≤ T' → 0 ≤ Lc → 0 ≤ γ → γ ≤ Γ →
        0 ≤ CX → CX ≤ Γ →
        (Q.om.L : ℝ) + 1 ≤ 2 ^ (Mβ + 1) → 0 ≤ ν → ν ≤ N * Γ → 0 ≤ ϑ → ϑ ≤ 2 * N ^ (-1 + βr) →
        G0 ≤ ν * Lc * (C₀ * G ^ C₀) * ϑ → Tg ≤ T' * G ^ T' * N ^ (βr + mβ + 1) → ρ ≤ 2 * Γ →
        (8 * (2 * 2 ^ mβ * 4 * 2 ^ (Mβ + 1) * Cd * 2 ^ ed * Lc * C₀ * 2 *
          (2 * 2 ^ (Mβ + 1)) ^ mβ * T')) *
            G ^ (max Cg 0 * ((ed + 1 + 1 : ℕ) : ℝ) + (C₀ + T')) * N ^ (-3 : ℝ) ≤ N ^ (-(2 : ℝ)) →
        velCnorm mβ
          (biotSavart (advect (fun y ↦
            biotSavart (Pres2.realOm X N Q t) y - uMfun Mβ X N Q.om t y) g)) ≤
          ENNReal.ofReal (N ^ (-(2 : ℝ))) := by
  obtain ⟨Cd, hCd0, ed, hcoreO⟩ := exists_velCnorm_leak_term_le mβ Mβ
  refine ⟨Cd, hCd0, ed, ?_⟩
  intro X t γ CX ℓ' hPh N βr hN Q G0 hG0 hzero hEnv g Tg ρ hg hTg0 hgb hρ hgs G Γ C₀ T' Lc ν ϑ
      Cg hβ0 hβ hm0 hM
    hG1 hΓ1 hΓG hC₀ hT' hLc hγ0 hγΓ hCX0 hCXΓ hLr _ hν hϑ0 hϑ hG0le hTgle hρΓ habs
  have hN0 : 0 < N := by linarith
  have hlam0 : 0 ≤ N ^ (2 * βr) := Real.rpow_nonneg hN0.le _
  have h := hcoreO X t γ CX ℓ' hPh N hN Q G0 _ hG0 hlam0 hzero hEnv g Tg ρ hg hTg0 hgb hρ hgs
  have h1 := leak_term_arith βr hβ0 hβ mβ Mβ ed hm0 hM N G Γ Cd C₀ T' γ CX (Q.om.L) G0
      (N ^ (2 * βr)) Tg
    ν ϑ Lc hN hG1 hΓ1 hCd0 hC₀ hT' hLc hγ0 hγΓ hCX0 hCXΓ (Nat.cast_nonneg _) hLr hν hϑ0 hϑ hG0
      hG0le rfl hTg0 hTgle
  have hA0 : 0 ≤ 2 * 2 ^ mβ * 4 * 2 ^ (Mβ + 1) * Cd * 2 ^ ed * Lc * C₀ * 2 *
      (2 * 2 ^ (Mβ + 1)) ^ mβ * T' := by
    positivity
  have hY0 : 0 ≤ 2 * (2 ^ mβ * (4 * ((Q.om.L : ℝ) + 1) * (Cd * (γ + CX) ^ ed *
      (G0 * (2 * N * ((Q.om.L : ℝ) + 1)) ^ mβ * (N ^ (2 * βr) / N) ^ (Mβ + 1)))) * Tg) := by
    positivity
  exact h.trans (ENNReal.ofReal_le_ofReal
    (lemma48_d_aux_finω _ _ Γ G Cg (C₀ + T') N ρ (ed + 1) hA0 (by linarith) hΓG
      hG1 hN0 hY0 hρΓ h1 habs))

/-- Lemma 4.8(d), the leak and brace terms. Above a threshold, for every piece `1 ≤ j ≤ M` and time
of the stage, the two leak terms of the temperature force and the advection of the background
temperature by the velocity error of piece `j` are at most `N ^ (-2)` in `C^m₀`, and the matching
vorticity terms have velocity force norm at most `N ^ (-2)`. -/
theorem cnorm_leak_brace_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Def46.FgTh_leakSelf R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        Analysis.cnorm p.m0 (Def46.FgTh_leakOlder R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        Analysis.cnorm p.m0 (advect (fun y ↦ Def46.uEx R p.N ((pieceFam Pr p R Nprev j) j) t y -
          Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t y)
            (B.Th t)) ≤ ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        velCnorm p.m0 (biotSavart (Def46.FgOm_leakSelf R p.N (pieceFam Pr p R Nprev j) j t)) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        velCnorm p.m0 (biotSavart (Def46.FgOm_leakOlder R p.N (pieceFam Pr p R Nprev j) j t)) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) ∧
        velCnorm p.m0 (biotSavart (advect
            (fun y ↦ Def46.uEx R p.N ((pieceFam Pr p R Nprev j) j) t y -
              Def46.uMf R p.N ((pieceFam Pr p R Nprev j) j) t y) (B.Om t))) ≤
          ENNReal.ofReal (p.N ^ (-(2 : ℝ))) := by
  classical
  by_cases hP0 : PotentialTheoryR2
  swap
  · exact ⟨0, fun p _ _ κ B R K Nprev _ _ _ _ hP ↦ absurd hP hP0⟩
  obtain ⟨mβ, hmβ⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ m : ℕ, m = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨Lc, hLc⟩ : ∃ x : ℝ, x = ((Mβ : ℝ) + 1) * 2 ^ Mβ := ⟨_, rfl⟩
  have hLc0 : 0 ≤ Lc := by rw [hLc]; positivity
  obtain ⟨Cd, _, ed, hfinθ⟩ := lemma48_d_aux_finalθ mβ Mβ
  obtain ⟨Cd', _, ed', hfinω⟩ := lemma48_d_aux_finalω mβ Mβ
  obtain ⟨N₁, hphase⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨N₂, henvs⟩ := piece_vorticity_envHyp Pr β Cg
  obtain ⟨N₃, hupto⟩ := exists_envBoundUpTo_uniform Pr β Cg
  obtain ⟨C₀, hC₀1, hC₀⟩ := hupto Mβ (mβ + 2 * Mβ + 2)
  obtain ⟨N₄, htar⟩ := exists_piece_cnorm_targets Pr β Cg
  obtain ⟨T, hT1, hT⟩ := htar (mβ + 1) Mβ
  obtain ⟨T', hT'⟩ : ∃ T' : ℝ, T' = max T (max Cg 0 * ((mβ : ℝ) + 2) + 1) := ⟨_, rfl⟩
  have hT'1 : 1 ≤ T' := hT' ▸ le_trans hT1 (le_max_left _ _)
  have hTT' : T ≤ T' := hT' ▸ le_max_left _ _
  obtain ⟨N₅, habsθ⟩ := exists_log_rpow_mul_le
    (2 * 2 ^ mβ * 4 * 2 ^ (Mβ + 1) * Cd * 2 ^ ed * Lc * C₀ * 2 * (2 * 2 ^ (Mβ + 1)) ^ mβ * T')
    (max Cg 0 * ((ed + 1 : ℕ) : ℝ) + (C₀ + T'))
  obtain ⟨N₆, habsω⟩ := exists_log_rpow_mul_le
    (8 * (2 * 2 ^ mβ * 4 * 2 ^ (Mβ + 1) * Cd' * 2 ^ ed' * Lc * C₀ * 2 *
      (2 * 2 ^ (Mβ + 1)) ^ mβ * T'))
    (max Cg 0 * ((ed' + 1 + 1 : ℕ) : ℝ) + (C₀ + T'))
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ N₆), ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hS hGl hA _ j hj1 hjM t ht
  have hNa : max (max N₁ N₂) (max N₃ N₄) ≤ p.N := le_trans (le_max_left _ _) hpN
  have hNb : max N₅ N₆ ≤ p.N := le_trans (le_max_right _ _) hpN
  have hN1 : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNa
  have hN2 : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNa
  have hN3 : N₃ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNa
  have hN4 : N₄ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hNa
  have hN5 : N₅ ≤ p.N := le_trans (le_max_left _ _) hNb
  have hN6 : N₆ ≤ p.N := le_trans (le_max_right _ _) hNb
  obtain ⟨hm0e, hMe, hm0le, hMle⟩ := layerParams_orders p
  have hm0 : p.m0 = mβ := by rw [hm0e, hpβ, hmβ]
  have hM : p.M = Mβ := by rw [hMe, hpβ, hMβ]
  have hm0le' : (mβ : ℝ) ≤ 1 / (8 * p.β) := hm0 ▸ hm0le
  have hMle' : 1 / p.β ^ 2 ≤ (Mβ : ℝ) + 1 := hM ▸ hMle
  have hjM' : j ≤ Mβ := hM ▸ hjM
  have hLcEq : ((p.M : ℝ) + 1) * 2 ^ p.M = Lc := by rw [hLc, hM]
  have h2eq : (2 : ℝ) ^ (p.M + 1) = 2 ^ (Mβ + 1) := by rw [hM]
  have hNpos := p.N_pos
  have hN1' : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hΓ1 : 1 ≤ p.gauge Cg := le_trans hG.Aflat.1 hG.Aflat.2
  have hΓG : p.gauge Cg ≤ Real.log p.N ^ (max Cg 0) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
  have hγpos : 0 < p.gammaStar := by
    unfold LayerParams.gammaStar; exact div_pos (by norm_num) hG.psi0_pos
  obtain ⟨hν0, hνle⟩ := piece_size_om_aux_nu p B K Nprev Cg hG
  have hell1 : p.ell ≤ 1 := by
    unfold LayerParams.ell
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1' (by have := p.β_pos; linarith)
  have hellpos := p.ell_pos
  have hρ0 : 0 < p.gammaStar * p.ell := mul_pos hγpos hellpos
  have hρΓ : p.gammaStar * p.ell ≤ 2 * p.gauge Cg := by
    calc p.gammaStar * p.ell ≤ p.gammaStar * 1 := mul_le_mul_of_nonneg_left hell1 hγpos.le
      _ ≤ 2 * p.gauge Cg := by rw [mul_one]; linarith [hG.gammaStar]
  obtain ⟨-, -, -, hϑ0, hϑle⟩ := envScale_bounds p R hA t ht j hj1 hN1'
  have hPh0 := hphase p hpβ hN1 R K Nprev hG hS t ht
  have hPh : PhaseHyp (R.X t) Mβ p.gammaStar K.CX (p.gammaStar * p.ell) :=
    (congrArg (fun n ↦ PhaseHyp (R.X t) n p.gammaStar K.CX (p.gammaStar * p.ell)) hM).mp hPh0
  have hUp := hC₀ p hpβ hN3 R K Nprev hG hS hA j hj1 hjM'
  obtain ⟨⟨hzZ, hLZ, hEnvZ⟩, ⟨hzS, hLS, hEnvS⟩⟩ :=
    henvs p hpβ hN2 R K Nprev hG hS hA C₀ hC₀1 j (mβ + 2 * Mβ + 2) hj1 hjM hUp t ht
  have hLZ' := hLZ.trans (le_of_eq h2eq)
  have hLS' := hLS.trans (le_of_eq h2eq)
  have hG0le : B.nu κ p.N * (((p.M : ℝ) + 1) * 2 ^ p.M) * (C₀ * Real.log p.N ^ C₀) *
      (R.growth t * p.thetaSeed)
      ≤ B.nu κ p.N * Lc * (C₀ * Real.log p.N ^ C₀) * (R.growth t * p.thetaSeed) := by rw [hLcEq]
  have hCG : 0 ≤ C₀ * Real.log p.N ^ C₀ :=
    mul_nonneg (le_trans zero_le_one hC₀1) (Real.rpow_nonneg (le_trans zero_le_one hlog) _)
  have hG00 : 0 ≤ B.nu κ p.N * (((p.M : ℝ) + 1) * 2 ^ p.M) * (C₀ * Real.log p.N ^ C₀) *
      (R.growth t * p.thetaSeed) := mul_nonneg (mul_nonneg (mul_nonneg hν0 (by positivity)) hCG) hϑ0
  obtain ⟨⟨hTh_sm, _, hTh_bd⟩, ⟨hOm_sm, hOm_ts, hOm_bd⟩, ⟨hSTh_sm, _, hSTh_bd⟩,
    ⟨hSOm_sm, hSOm_ts, hSOm_bd⟩⟩ := hT p hpβ hN4 R K Nprev hG hS hA j hj1 hjM' t ht
  have hZj : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j :=
    (pieceFam_stable Pr p R Nprev j j).1 le_rfl
  have hGpos : 0 < Real.log p.N := lt_of_lt_of_le zero_lt_one hlog
  have hGT' : 0 ≤ Real.log p.N ^ T' := Real.rpow_nonneg hGpos.le _
  have hNe1 : 1 ≤ p.N ^ (p.β + mβ + 1) := Real.one_le_rpow hN1' (by have := p.β_pos; positivity)
  have hTg0 : 0 ≤ T' * Real.log p.N ^ T' * p.N ^ (p.β + mβ + 1) :=
    mul_nonneg (mul_nonneg (le_trans zero_le_one hT'1) hGT') (le_trans zero_le_one hNe1)
  have hNβ : p.N ^ (-1 + p.β) * p.N ^ (((mβ + 1 : ℕ) : ℝ)) ≤ p.N ^ (p.β + mβ + 1) := by
    rw [← Real.rpow_add hNpos]; push_cast
    apply Real.rpow_le_rpow_of_exponent_le hN1'; linarith
  have hGT : Real.log p.N ^ T ≤ Real.log p.N ^ T' := Real.rpow_le_rpow_of_exponent_le hlog hTT'
  have hTGT : T * Real.log p.N ^ T ≤ T' * Real.log p.N ^ T' :=
    mul_le_mul hTT' hGT (Real.rpow_nonneg hGpos.le _) (le_trans zero_le_one hT'1)
  have hTgTh : T * Real.log p.N ^ T * (p.N ^ (-1 + p.β) * p.N ^ (((mβ + 1 : ℕ) : ℝ))) ≤
      T' * Real.log p.N ^ T' * p.N ^ (p.β + mβ + 1) :=
    mul_le_mul hTGT hNβ (mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _))
      (mul_nonneg (le_trans zero_le_one hT'1) hGT')
  have hTgOm : T * Real.log p.N ^ T * p.N ^ (p.β + ((mβ + 1 : ℕ) : ℝ)) ≤
      T' * Real.log p.N ^ T' * p.N ^ (p.β + mβ + 1) := by
    have : p.N ^ (p.β + ((mβ + 1 : ℕ) : ℝ)) = p.N ^ (p.β + mβ + 1) := by push_cast; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right hTGT (Real.rpow_nonneg hNpos.le _)
  have hkmax : mβ + 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by omega
  have hT'k : max Cg 0 * ((mβ + 1 + 1 : ℕ) : ℝ) + 1 ≤ T' := by
    have : ((mβ + 1 + 1 : ℕ) : ℝ) = (mβ : ℝ) + 2 := by push_cast; ring
    rw [this, hT']; exact le_max_right _ _
  have hBg : K.P ^ (mβ + 1 + 1) ≤ T' * Real.log p.N ^ T' * p.N ^ (p.β + mβ + 1) :=
    pow_le_mul_rpow_mul K.P (p.gauge Cg) (Real.log p.N) T' Cg _ (mβ + 1 + 1) K.P_one hG.P hΓG
      hlog hT'k hT'1 hNe1
  have hBTh_bd := (hGl.thGlobal t ht (mβ + 1) hkmax).trans (ENNReal.ofReal_le_ofReal hBg)
  have hBOm_bd := (hGl.omGlobal t ht (mβ + 1) hkmax).trans (ENNReal.ofReal_le_ofReal hBg)
  have hOmts : tsupport (B.Om t) ⊆ Metric.ball (0 : R2) (K.P + 1) :=
    (hGl.omSupp t ht).trans (Metric.closedBall_subset_ball (by linarith))
  have hρP0 : 0 < K.P + 1 := by linarith [K.P_one]
  have hρPΓ : K.P + 1 ≤ 2 * p.gauge Cg := by linarith [hG.P]
  have huD : ∀ Q : Pres2, (fun y ↦ Def46.uEx R p.N Q t y - Def46.uMf R p.N Q t y) =
      fun y ↦ biotSavart (Pres2.realOm R.X p.N Q t) y - uMfun Mβ R.X p.N Q.om t y := by
    intro Q
    have huM : uMfun p.M R.X p.N Q.om t = uMfun Mβ R.X p.N Q.om t :=
      congrArg (fun n ↦ uMfun n R.X p.N Q.om t) hM
    funext y
    change biotSavart (Pres2.realOm R.X p.N Q t) y - uMfun p.M R.X p.N Q.om t y = _
    rw [huM]
  rw [hm0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Analysis.cnorm mβ (advect (fun y ↦ Def46.uEx R p.N (pieceFam Pr p R Nprev j j) t y -
      Def46.uMf R p.N (pieceFam Pr p R Nprev j j) t y)
      (Pres2.realTh R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev j) j) t)) ≤ _
    rw [huD]
    exact hfinθ R.X t _ _ _ hPh p.N p.β hN1' _ _ hG00 hzZ hEnvZ _ _ hSTh_sm hTg0
      (hSTh_bd.trans (ENNReal.ofReal_le_ofReal hTgTh)) _ _ C₀ T' Lc _ _ Cg p.β_pos
        p.β_le hm0le' hMle'
      hlog hΓ1 hΓG hC₀1 hT'1 hLc0 hγpos.le hG.gammaStar K.CX_pos.le hG.CX hLZ' hν0 hνle hϑ0
        hϑle hG0le le_rfl
      (habsθ p.N hN5 hN1')
  · change Analysis.cnorm mβ (advect (fun y ↦
        Def46.uEx R p.N (Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)) t y -
      Def46.uMf R p.N (Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)) t y)
      (Pres2.realTh R.X p.N (pieceFam Pr p R Nprev j j) t)) ≤ _
    rw [huD, hZj]
    exact hfinθ R.X t _ _ _ hPh p.N p.β hN1' _ _ hG00 hzS hEnvS _ _ hTh_sm hTg0
      (hTh_bd.trans (ENNReal.ofReal_le_ofReal hTgTh)) _ _ C₀ T' Lc _ _ Cg p.β_pos
        p.β_le hm0le' hMle'
      hlog hΓ1 hΓG hC₀1 hT'1 hLc0 hγpos.le hG.gammaStar K.CX_pos.le hG.CX hLS' hν0 hνle hϑ0
        hϑle hG0le le_rfl
      (habsθ p.N hN5 hN1')
  · rw [huD]
    exact hfinθ R.X t _ _ _ hPh p.N p.β hN1' _ _ hG00 hzZ hEnvZ _ _
      (brace_split_aux_Th B hS.wf t ht) hTg0 hBTh_bd _ _ C₀ T' Lc _ _ Cg p.β_pos p.β_le hm0le' hMle'
      hlog hΓ1 hΓG hC₀1 hT'1 hLc0 hγpos.le hG.gammaStar K.CX_pos.le hG.CX hLZ' hν0 hνle hϑ0
        hϑle hG0le le_rfl
      (habsθ p.N hN5 hN1')
  · change velCnorm mβ (biotSavart
        (advect (fun y ↦ Def46.uEx R p.N (pieceFam Pr p R Nprev j j) t y -
      Def46.uMf R p.N (pieceFam Pr p R Nprev j j) t y)
      (Pres2.realOm R.X p.N (Def46.sumTo (pieceFam Pr p R Nprev j) j) t))) ≤ _
    rw [huD]
    exact hfinω R.X t _ _ _ hPh p.N p.β hN1' _ _ hG00 hzZ hEnvZ _ _ _ hSOm_sm hTg0
      (hSOm_bd.trans (ENNReal.ofReal_le_ofReal hTgOm)) hρ0 hSOm_ts _ _ C₀ T' Lc _ _ Cg
        p.β_pos p.β_le hm0le'
      hMle' hlog hΓ1 hΓG hC₀1 hT'1 hLc0 hγpos.le hG.gammaStar K.CX_pos.le hG.CX hLZ' hν0
        hνle hϑ0 hϑle hG0le
      le_rfl hρΓ (habsω p.N hN6 hN1')
  · change velCnorm mβ (biotSavart
        (advect (fun y ↦ Def46.uEx R p.N (Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)) t y -
      Def46.uMf R p.N (Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)) t y)
      (Pres2.realOm R.X p.N (pieceFam Pr p R Nprev j j) t))) ≤ _
    rw [huD, hZj]
    exact hfinω R.X t _ _ _ hPh p.N p.β hN1' _ _ hG00 hzS hEnvS _ _ _ hOm_sm hTg0
      (hOm_bd.trans (ENNReal.ofReal_le_ofReal hTgOm)) hρ0 hOm_ts _ _ C₀ T' Lc _ _ Cg
        p.β_pos p.β_le hm0le'
      hMle' hlog hΓ1 hΓG hC₀1 hT'1 hLc0 hγpos.le hG.gammaStar K.CX_pos.le hG.CX hLS' hν0
        hνle hϑ0 hϑle hG0le
      le_rfl hρΓ (habsω p.N hN6 hN1')
  · rw [huD]
    exact hfinω R.X t _ _ _ hPh p.N p.β hN1' _ _ hG00 hzZ hEnvZ _ _ _
      (brace_split_aux_Om B hS.wf t ht) hTg0 hBOm_bd hρP0 hOmts _ _ C₀ T' Lc _ _ Cg
        p.β_pos p.β_le hm0le'
      hMle' hlog hΓ1 hΓG hC₀1 hT'1 hLc0 hγpos.le hG.gammaStar K.CX_pos.le hG.CX hLZ' hν0
        hνle hϑ0 hϑle hG0le
      le_rfl hρPΓ (habsω p.N hN6 hN1')

end Layer
end BoussinesqBlowup
