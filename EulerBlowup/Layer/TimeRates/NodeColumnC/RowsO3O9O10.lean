/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Layer.Recipe.NodeColumn.PieceBounds
import EulerBlowup.Layer.Recipe.RowsO3O11.Advection

import EulerBlowup.Layer.TimeRates.NodePieces
import EulerBlowup.Layer.TimeRates.RowsO1O14
public import EulerBlowup.Layer.TimeRates.RowsO7O9O10
import CAS.CEGA

/-!
# Time rows at the node of rows O3, O9 and O10

Helpers for `timeRows_nodeColumn_ring`: the time rows at the node of rows O3, O9 and O10 of piece
`j`, each of the form `ν l C (log N) ^ C (L + b σ) ^ j' envScale 1 N ^ (-1 + β)`
(`timeRows_nodeColumn_ring_s_for_2_aux_O3`, `timeRows_nodeColumn_ring_s_for_2_aux_O9`,
`timeRows_nodeColumn_ring_s_for_2_aux_O10`). Row O9 at the node is `-κ_C` times the axial
derivative of the swirl envelope of piece `j` (`timeRows_nodeColumn_ring_s_for_2_aux_O9pt`), and
the constants of row O3 are bounded uniformly in the order
(`timeRows_nodeColumn_ring_s_for_2_aux_O3const`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

variable {g : RingGeom}

/-- Iterated derivatives within a subwindow `[t₁, b]` agree with those within `[a, b]` for a smooth
function. -/
theorem timeRows_nodeColumn_ring_s_for_2_aux_restrict {f : ℝ → ℝ}
    {a t₁ b : ℝ} (ht₁ : a ≤ t₁)
    (ht₁b : t₁ < b)
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) (n : ℕ) :
    ∀ t ∈ Icc t₁ b, iteratedDerivWithin n f (Icc t₁ b) t = iteratedDerivWithin n f (Icc a b) t := by
  intro t ht
  have hsub : Icc t₁ b ⊆ Icc a b := Icc_subset_Icc_left ht₁
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc ht₁b)
      (uniqueDiffOn_Icc (lt_of_le_of_lt ht₁ ht₁b))
      (hf.of_le (by exact_mod_cast le_top)) ht,
    ← iteratedDerivWithin_eq_iteratedFDerivWithin]

/-- Time rows at the node of row O10 of piece `j`:
`ν l C (log N) ^ C (L + b σ) ^ j' envScale 1 N ^ (-1 + β)`. -/
theorem timeRows_nodeColumn_ring_s_for_2_aux_O10 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (j : ℕ), 1 ≤ j → j ≤ p.M → ∀ (l : ℕ) (q : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ (Def46r.FtO_gzNodal B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0)
          (Icc t₁ B.τ) ∧
        ∀ j' ≤ i, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (fun s ↦
            (Def46r.FtO_gzNodal B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ B.τ) t| ≤
          B.nu κ p.N * l *
            (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' *
              envScale p R 1 t * p.N ^ (-1 + p.β)) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨c, hc2, N₁, _, hP⟩ := nodeRows_piece_ring g Pr β Cg hCg
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  have hgzAll := fun n ↦ trow_O10_aux_gz (g := g) n
  choose Czf hCzf0 hgzf using hgzAll
  set Cz : ℝ := ∑ n ∈ Finset.range (m0β + 1), Czf n
  have hCz0 : 0 ≤ Cz := Finset.sum_nonneg fun n _ ↦ hCzf0 n
  have hCzle : ∀ n ≤ m0β, Czf n ≤ Cz := fun n hn ↦
    Finset.single_le_sum (f := Czf) (fun k _ ↦ hCzf0 k) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  set A₀ : ℝ := 3 * c ^ 6 * Cz * c * Layer.rowG c m0β * c ^ m0β with hA₀
  have hc0 : 0 ≤ c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hA₀0 : 0 ≤ A₀ := by rw [hA₀]; unfold Layer.rowG; positivity
  refine ⟨A₀ + c + 3 * Cg + 1, by linarith, max N₁ (Real.exp 1), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT him0 _ t₁ bbar ht₁ ht₁τ hbrows j hj hjM l q
  have hN₁ : N₁ ≤ p.N := le_trans (le_max_left _ _) hpN
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := by linarith
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar0 : 0 ≤ bbar := by
    have h := hbrows 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hLr : L ≤ L + bbar * B.sigma κ := by nlinarith
  have hLr0 : 0 ≤ L + bbar * B.sigma κ := hL0.trans hLr
  have hwf := hH.wf
  have hNp0 : 0 < Nprev := lt_of_lt_of_le one_pos hG.Nprev.1
  have ht₁a : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp0]) ht₁
  have hm0 : p.m0 = m0β := by simp [Layer.LayerParams.m0, hm0β, hpβ]
  have him : i ≤ m0β := hm0 ▸ him0
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    have hz : (fun s ↦ (Def46r.FtO_gzNodal B R p.N (pieceFam Pr p R Nprev j) j).g 0 q s 0) =
        fun _ ↦ 0 := by
      funext s
      change -B.gz s * (pieceFam Pr p R Nprev j j).th.g 0 q s 0 = 0
      rw [show pieceFam Pr p R Nprev j j = piece Pr p R Nprev j from rfl,
          (piece_bands_ring Pr p R Nprev j hj).2.2.2.2.1 q s]
      simp
    rw [hz]
    refine ⟨contDiffOn_const, fun j' _ t _ ↦ ?_⟩
    rw [iteratedDerivWithin_const]
    simp
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
  obtain ⟨hgzs, hgzb⟩ := hgzf i p K i L hwf hBT le_rfl
  have hgzW : Layer.FunTimeRows (Icc t₁ B.τ) (fun s ↦ -B.gz s) i (fun a ↦
      Cz * K.P ^ 2 * L ^ a) := by
    refine ⟨(hgzs.neg).mono (Icc_subset_Icc_left ht₁a), fun a ha s hs ↦ ?_⟩
    rw [show (fun s ↦ -B.gz s) = -B.gz from rfl, iteratedDerivWithin_neg, norm_neg,
        Real.norm_eq_abs,
      timeRows_nodeColumn_ring_s_for_2_aux_restrict ht₁a ht₁τ hgzs a s hs]
    refine (hgzb a ha s (Icc_subset_Icc_left ht₁a hs)).trans ?_
    have : 0 ≤ K.P ^ 2 * L ^ a := by positivity
    nlinarith [hCzle i him]
  have hTa := Layer.nodeRows_time hgzW 0
  have hTb :=
    ((hP p hpβ hN₁ R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hbrows j hj hjM
        l q 0 (Nat.zero_le _)).1).1
  have hΘ0 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hes0 : ∀ s ∈ Icc t₁ B.τ, 0 ≤ envScale p R j s := fun s hs ↦ by
    have := (hA s (Icc_subset_Icc_left ht₁a hs)).1; unfold envScale; positivity
  obtain ⟨Λ, hΛ⟩ : ∃ x : ℝ, x = c * Real.log p.N ^ c * Layer.lamPow p 1 := ⟨_, rfl⟩
  obtain ⟨Rr, hRr⟩ : ∃ x : ℝ, x = c * (L + bbar * B.sigma κ) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; unfold Layer.lamPow; positivity
  have hLR : L ≤ Rr := by rw [hRr]; nlinarith [hLr, hLr0]
  have hR0 : 0 ≤ Rr := hL0.trans hLR
  obtain ⟨af, haf⟩ : ∃ f : ℝ → ℝ, f = fun _ ↦ Cz * K.P ^ 2 := ⟨_, rfl⟩
  obtain ⟨ag, hag⟩ : ∃ f : ℝ → ℝ, f = fun tt ↦ c * Real.log p.N ^ c * |envScale p R j tt| :=
    ⟨_, rfl⟩
  have haf0 : ∀ tt, 0 ≤ af tt := fun tt ↦ by rw [haf]; positivity
  have hag0 : ∀ tt, 0 ≤ ag tt := fun tt ↦ by rw [hag]; positivity
  have hTa3 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ -B.gz t) i 0
      (fun jj m tt ↦ af tt * (0 : ℝ) ^ m * (Layer.rowG c jj * Rr ^ jj)) := by
    refine Layer.nodeRows_mono hTa le_rfl le_rfl fun jj _ m hm tt _ ↦ ?_
    have hm0' : m = 0 := Nat.le_zero.mp hm
    subst hm0'
    change (if (0 : ℕ) = 0 then Cz * K.P ^ 2 * L ^ jj else 0) ≤
        af tt * (0 : ℝ) ^ 0 * (Layer.rowG c jj * Rr ^ jj)
    rw [ite_eq_left rfl, pow_zero, mul_one, haf]
    have h1 : (1 : ℝ) ≤ Layer.rowG c jj := by unfold Layer.rowG; exact one_le_pow₀ hc1
    have h2 : L ^ jj ≤ Rr ^ jj := pow_le_pow_left₀ hL0 hLR jj
    have h0 : 0 ≤ Cz * K.P ^ 2 := by positivity
    have h3 : 0 ≤ L ^ jj := pow_nonneg hL0 _
    calc Cz * K.P ^ 2 * L ^ jj = (Cz * K.P ^ 2) * (1 * L ^ jj) := by ring
      _ ≤ (Cz * K.P ^ 2) * (Layer.rowG c jj * Rr ^ jj) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h3 (by linarith)) h0
      _ = (fun _ : ℝ ↦ Cz * K.P ^ 2) tt * (Layer.rowG c jj * Rr ^ jj) := rfl
  have hTbT : Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev j).th.g l q) (i + 1) 0
      (fun jj m tt ↦ (c * Real.log p.N ^ c * envScale p R j tt) *
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
        (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj)) := hTb
  have hTb3 : Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev j).th.g l q) i 0
      (fun jj m tt ↦ ag tt * Λ ^ m * (Layer.rowG c jj * Rr ^ jj)) := by
    refine Layer.nodeRows_mono hTbT (Nat.le_succ i) le_rfl fun jj _ m _ tt _ ↦ ?_
    rw [hag, hΛ, hRr]
    change _ ≤ (c * Real.log p.N ^ c * |envScale p R j tt|) *
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
        (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj)
    have he : envScale p R j tt ≤ |envScale p R j tt| := le_abs_self _
    have h0 : 0 ≤ (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
        (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj) := by
      unfold Layer.rowG Layer.lamPow; positivity
    have h1 : 0 ≤ c * Real.log p.N ^ c := by positivity
    calc c * Real.log p.N ^ c * envScale p R j tt * (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj)
        = (c * Real.log p.N ^ c * envScale p R j tt) *
          ((c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj)) := by ring
      _ ≤ (c * Real.log p.N ^ c * |envScale p R j tt|) *
          ((c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he h1) h0
      _ = _ := by ring
  have hprod := Layer.nodeRows_parT_step_aux_mul ht₁τ hc2 haf0 hag0 le_rfl hΛ0 hΛ0
      le_rfl hR0 hTa3 hTb3
  have hfun :
      (fun s ↦ iteratedPartialDeriv [] (fun x ↦ -B.gz s * (piece Pr p R Nprev j).th.g l q s x) 0) =
      fun s ↦ (Def46r.FtO_gzNodal B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0 := by rfl
  refine ⟨?_, fun j' hj' t ht ↦ ?_⟩
  · have hsm := Layer.nodeRows_smooth ht₁τ hprod []
    rw [hfun] at hsm
    exact hsm
  have hj'm : j' ≤ m0β := hj'.trans him
  have hrow := hprod.2 [] (by simp) j' hj' t ht
  rw [hfun] at hrow
  refine hrow.trans ?_
  clear hrow hfun hprod hTa3 hTb3 hTbT hTb hTa hgzW hP hgzf
  change 3 * c ^ 6 * (af t * ag t) * (2 * Λ) ^ (0 : ℕ) * (Layer.rowG c j' * Rr ^ j') ≤ _
  rw [haf, hag, pow_zero, mul_one]
  change 3 * c ^ 6 * ((Cz * K.P ^ 2) * (c * Real.log p.N ^ c * |envScale p R j t|)) *
      (Layer.rowG c j' * Rr ^ j') ≤ _
  rw [abs_of_nonneg (hes0 t ht), hRr]
  obtain ⟨-, hesle⟩ := envScale_le_envScale_one_ring p R t
      (hA t (Icc_subset_Icc_left ht₁a ht)).1 hN1 j hj
  have hes1 : 0 ≤ envScale p R 1 t :=
    (envScale_le_envScale_one_ring p R t
        (hA t (Icc_subset_Icc_left ht₁a ht)).1 hN1 1 le_rfl).1
  have hPg : K.P ^ 2 ≤ Real.log p.N ^ (2 * Cg) := by
    have h := hG.P; unfold Layer.LayerParams.gauge at h
    calc K.P ^ 2 ≤ (Real.log p.N ^ Cg) ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hP1) h 2
      _ = Real.log p.N ^ (2 * Cg) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]; ring_nf
  have hrowG : Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j' ≤
      Layer.rowG c m0β * c ^ m0β * (L + bbar * B.sigma κ) ^ j' := by
    rw [mul_pow]
    have h1 : Layer.rowG c j' ≤ Layer.rowG c m0β := by
      unfold Layer.rowG; exact pow_le_pow_right₀ hc1 (Nat.pow_le_pow_left (by omega) 2)
    have h2 : c ^ j' ≤ c ^ m0β := pow_le_pow_right₀ hc1 hj'm
    have h3 : 0 ≤ (L + bbar * B.sigma κ) ^ j' := pow_nonneg hLr0 _
    calc Layer.rowG c j' * (c ^ j' * (L + bbar * B.sigma κ) ^ j') =
          (Layer.rowG c j' * c ^ j') * (L + bbar * B.sigma κ) ^ j' := by ring
      _ ≤ (Layer.rowG c m0β * c ^ m0β) * (L + bbar * B.sigma κ) ^ j' :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (pow_nonneg hc0 _) (by unfold Layer.rowG; positivity)) h3
  have hν := trow_O14_s_cyl_1_aux_nuGauge p hG
  have hν0 : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hgauge : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hkey : (1 : ℝ) ≤ B.nu κ p.N * l * (Real.log p.N ^ Cg * p.N ^ (-1 + p.β)) := by
    have h1 : p.N ≤ B.nu κ p.N * l * Real.log p.N ^ Cg := by
      calc p.N ≤ B.nu κ p.N * p.gauge Cg := hν
        _ = B.nu κ p.N * 1 * Real.log p.N ^ Cg := by rw [hgauge]; ring
        _ ≤ B.nu κ p.N * l * Real.log p.N ^ Cg := by gcongr
    have h2 : (1 : ℝ) ≤ p.N * p.N ^ (-1 + p.β) := by
      rw [← Real.rpow_one_add' hNpos.le (by linarith [p.β_pos]),
          show (1 : ℝ) + (-1 + p.β) = p.β by ring]
      exact Real.one_le_rpow hN1 p.β_pos.le
    calc (1 : ℝ) ≤ p.N * p.N ^ (-1 + p.β) := h2
      _ ≤ (B.nu κ p.N * l * Real.log p.N ^ Cg) * p.N ^ (-1 + p.β) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)
      _ = _ := by ring
  have hlogpow : Real.log p.N ^ c * Real.log p.N ^ (2 * Cg) * Real.log p.N ^ Cg ≤
      Real.log p.N ^ (A₀ + c + 3 * Cg + 1) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
  have hA₀le : A₀ ≤ A₀ + c + 3 * Cg + 1 := by linarith
  have hX0 : 0 ≤ (L + bbar * B.sigma κ) ^ j' := pow_nonneg hLr0 _
  have hR0' : 0 ≤ c * (L + bbar * B.sigma κ) := by positivity
  have hlc0 : 0 ≤ Real.log p.N ^ c := by positivity
  have hl2 : 0 ≤ Real.log p.N ^ (2 * Cg) := by positivity
  have hN0 : 0 ≤ p.N ^ (-1 + p.β) := Real.rpow_nonneg hNpos.le _
  have h1 : Cz * K.P ^ 2 * (c * Real.log p.N ^ c * envScale p R j t) ≤
      Cz * Real.log p.N ^ (2 * Cg) * (c * Real.log p.N ^ c * envScale p R 1 t) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hPg hCz0)
      (mul_le_mul_of_nonneg_left hesle (mul_nonneg hc0 hlc0))
      (mul_nonneg (mul_nonneg hc0 hlc0) (hes0 t ht)) (mul_nonneg hCz0 hl2)
  have h2 : 3 * c ^ 6 * (Cz * K.P ^ 2 * (c * Real.log p.N ^ c * envScale p R j t)) *
      (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')
      ≤ 3 * c ^ 6 * (Cz * Real.log p.N ^ (2 * Cg) * (c * Real.log p.N ^ c * envScale p R 1 t)) *
          (Layer.rowG c m0β * c ^ m0β * (L + bbar * B.sigma κ) ^ j') :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hrowG
      (mul_nonneg (by unfold Layer.rowG; positivity) (pow_nonneg hR0' _))
      (mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg hCz0 hl2) (mul_nonneg (mul_nonneg hc0 hlc0) hes1)))
  refine h2.trans ?_
  have h3 : 3 * c ^ 6 * (Cz * Real.log p.N ^ (2 * Cg) * (c * Real.log p.N ^ c * envScale p R 1 t)) *
          (Layer.rowG c m0β * c ^ m0β * (L + bbar * B.sigma κ) ^ j')
      = (A₀ * envScale p R 1 t * (L + bbar * B.sigma κ) ^ j') *
        (Real.log p.N ^ c * Real.log p.N ^ (2 * Cg)) * 1 := by
    linarith
  rw [h3]
  have h4 : (A₀ * envScale p R 1 t * (L + bbar * B.sigma κ) ^ j') *
      (Real.log p.N ^ c * Real.log p.N ^ (2 * Cg)) * 1 ≤
      ((A₀ + c + 3 * Cg + 1) * envScale p R 1 t * (L + bbar * B.sigma κ) ^ j') *
        (Real.log p.N ^ c * Real.log p.N ^ (2 * Cg)) *
        (B.nu κ p.N * l * (Real.log p.N ^ Cg * p.N ^ (-1 + p.β))) :=
    mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA₀le hes1) hX0)
      (mul_nonneg hlc0 hl2)) hkey zero_le_one
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hes1) hX0) (mul_nonneg hlc0 hl2))
  refine h4.trans ?_
  have h6 : ((A₀ + c + 3 * Cg + 1) * envScale p R 1 t * (L + bbar * B.sigma κ) ^ j') *
      (Real.log p.N ^ c * Real.log p.N ^ (2 * Cg)) *
        (B.nu κ p.N * l * (Real.log p.N ^ Cg * p.N ^ (-1 + p.β))) =
      B.nu κ p.N * l * ((A₀ + c + 3 * Cg + 1) *
        (Real.log p.N ^ c * Real.log p.N ^ (2 * Cg) * Real.log p.N ^ Cg) *
        (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^ (-1 + p.β)) := by ring
  rw [h6]
  · have h0 : 0 ≤ (A₀ + c + 3 * Cg + 1) := by linarith
    have h5 : (A₀ + c + 3 * Cg + 1) *
        (Real.log p.N ^ c * Real.log p.N ^ (2 * Cg) * Real.log p.N ^ Cg) ≤
        (A₀ + c + 3 * Cg + 1) * Real.log p.N ^ (A₀ + c + 3 * Cg + 1) :=
          mul_le_mul_of_nonneg_left hlogpow h0
    have hνl : 0 ≤ B.nu κ p.N * l := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h5 hX0) hes1) hN0) hνl

/-- Row O9 at the node: `-κ_C` times the axial derivative of the swirl envelope of piece `j`. -/
private theorem timeRows_nodeColumn_ring_s_for_2_aux_O9pt {κ : ℝ} {M : ℕ} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ)
    (Z : ℕ → Layer.Pres2) (j l : ℕ) (q : Fin 2) (s : ℝ) :
    (Def46r.FtO_torqueEnv B R N Z j).g l q s 0 = -B.kappaC s * pd 0 ((Z j).th.g l q s) 0 := by
  have hT0 : B.PMkappa M s 0 = B.kappaC s := by
    have h := Analysis.D3_1_jet M (B.kappaEffN s) 0 0
    have h1 : Analysis.taylorTrunc M (B.kappaEffN s) 0 = B.kappaEffN s 0 := by cas
    change Analysis.taylorTrunc M (B.kappaEffN s) 0 = B.kappaC s
    rw [h1]
    change 2 * B.Th s 0 / (g.radN (B.xc s) 0) ^ 3 = 2 * B.GamC s / B.rc s ^ 3
    have hr : g.radN (B.xc s) 0 = B.rc s := by
      change g.rad (B.xc s + 0) = g.rad (B.xc s); rw [add_zero]
    rw [hr]; rfl
  change (∑ q' : Fin 2, Layer.requad q' (-(B.PMkappa M s 0 * pd 0 ((Z j).th.g l q' s) 0)) 0 q) = _
  rw [Fin.sum_univ_two, hT0]
  fin_cases q <;> simp [Layer.requad]

/-- Time rows at the node of row O9 of piece `j`:
`ν l C (log N) ^ C (L + b σ) ^ j' envScale 1 N ^ (-1 + β)`. -/
theorem timeRows_nodeColumn_ring_s_for_2_aux_O9 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (j : ℕ), 1 ≤ j → j ≤ p.M → ∀ (l : ℕ) (q : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦
          (Def46r.FtO_torqueEnv B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ B.τ) ∧
        ∀ j' ≤ i, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (fun s ↦
            (Def46r.FtO_torqueEnv B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ B.τ) t| ≤
          B.nu κ p.N * l *
            (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' *
              envScale p R 1 t * p.N ^ (-1 + p.β)) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨c, hc2, N₁, _, hP⟩ := nodeRows_piece_ring g Pr β Cg hCg
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  obtain ⟨Cz, hCzdef⟩ : ∃ x : ℝ, x = 1 := ⟨_, rfl⟩
  have hCz0 : 0 ≤ Cz := by rw [hCzdef]; norm_num
  set A₀ : ℝ := 3 * c ^ 6 * Cz * c * c * Layer.rowG c m0β * c ^ m0β with hA₀
  have hc0 : 0 ≤ c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hA₀0 : 0 ≤ A₀ := by rw [hA₀]; unfold Layer.rowG; positivity
  refine ⟨A₀ + 2 * c + 3 * Cg + 1, by linarith, max N₁ (Real.exp 1), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT him0 _ t₁ bbar ht₁ ht₁τ hbrows j hj hjM l q
  have hN₁ : N₁ ≤ p.N := le_trans (le_max_left _ _) hpN
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := by linarith
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar0 : 0 ≤ bbar := by
    have h := hbrows 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hLr : L ≤ L + bbar * B.sigma κ := by nlinarith
  have hLr0 : 0 ≤ L + bbar * B.sigma κ := hL0.trans hLr
  have hNp0 : 0 < Nprev := lt_of_lt_of_le one_pos hG.Nprev.1
  have ht₁a : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp0]) ht₁
  have hm0 : p.m0 = m0β := by simp [Layer.LayerParams.m0, hm0β, hpβ]
  have him : i ≤ m0β := hm0 ▸ him0
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    have hz : (fun s ↦ (Def46r.FtO_torqueEnv B R p.N (pieceFam Pr p R Nprev j) j).g 0 q s 0) =
        fun _ ↦ 0 := by
      funext s
      rw [timeRows_nodeColumn_ring_s_for_2_aux_O9pt,
        show pieceFam Pr p R Nprev j j = piece Pr p R Nprev j from rfl,
          (piece_bands_ring Pr p R Nprev j hj).2.2.2.2.1 q s]
      simp [pd]
    rw [hz]
    refine ⟨contDiffOn_const, fun j' _ t _ ↦ ?_⟩
    rw [iteratedDerivWithin_const]
    simp
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
  rcases Nat.lt_or_ge j 2 with hj1 | hj2
  · have hj1' : j = 1 := by omega
    subst hj1'
    have hz : (fun s ↦ (Def46r.FtO_torqueEnv B R p.N (pieceFam Pr p R Nprev 1) 1).g l q s 0) =
        fun _ ↦ 0 := by
      funext s; exact node_column_ring_s_for_2_aux_O9one Pr p R Nprev l q s
    rw [hz]
    refine ⟨contDiffOn_const, fun j' _ t ht ↦ ?_⟩
    have hgr := (hA t (Icc_subset_Icc_left ht₁a ht)).1
    have hΘ : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    have hν0 : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
    have hes1 : 0 ≤ envScale p R 1 t := by unfold envScale; positivity
    have hrhs : 0 ≤ B.nu κ p.N * l *
        ((A₀ + 2 * c + 3 * Cg + 1) * Real.log p.N ^ (A₀ + 2 * c + 3 * Cg + 1) *
          (L + bbar * B.sigma κ) ^ j' *
          envScale p R 1 t * p.N ^ (-1 + p.β)) := by positivity
    rw [iteratedDerivWithin_const]
    simpa using hrhs
  have hgzW : Layer.FunTimeRows (Icc t₁ B.τ) (fun s ↦ -B.kappaC s) i (fun a ↦
      Cz * K.P ^ 2 * L ^ a) := by
    refine ⟨(hBT.smoothKappaC.neg).mono (Icc_subset_Icc_left ht₁a), fun a ha s hs ↦ ?_⟩
    rw [show (fun s ↦ -B.kappaC s) = -B.kappaC from rfl, iteratedDerivWithin_neg, norm_neg,
        Real.norm_eq_abs,
      timeRows_nodeColumn_ring_s_for_2_aux_restrict ht₁a ht₁τ hBT.smoothKappaC a s hs]
    refine (hBT.dtKappaC a ha s (Icc_subset_Icc_left ht₁a hs)).trans ?_
    rw [hCzdef, one_mul]
    have : 0 ≤ L ^ a := pow_nonneg hL0 _
    exact mul_le_mul_of_nonneg_right (by nlinarith [hP1]) this
  have hTa := Layer.nodeRows_time hgzW 0
  have hTb0 :=
    ((hP p hpβ hN₁ R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hbrows j hj
        hjM l q 1 (by omega)).2 hj2).1
  rw [min_self] at hTb0
  have hTb := Layer.nodeRows_pd ht₁τ hTb0 0
  have hΘ0 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hes0 : ∀ s ∈ Icc t₁ B.τ, 0 ≤ envScale p R (j - 1) s := fun s hs ↦ by
    have := (hA s (Icc_subset_Icc_left ht₁a hs)).1; unfold envScale; positivity
  have hlamN : p.N ^ (-(2 * p.β)) * Layer.lamPow p 1 = 1 := by
    unfold Layer.lamPow; rw [← Real.rpow_add hNpos]; norm_num
  obtain ⟨Λ, hΛ⟩ : ∃ x : ℝ, x = c * Real.log p.N ^ c * Layer.lamPow p 1 := ⟨_, rfl⟩
  obtain ⟨Rr, hRr⟩ : ∃ x : ℝ, x = c * (L + bbar * B.sigma κ) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; unfold Layer.lamPow; positivity
  have hLR : L ≤ Rr := by rw [hRr]; nlinarith [hLr, hLr0]
  have hR0 : 0 ≤ Rr := hL0.trans hLR
  obtain ⟨af, haf⟩ : ∃ f : ℝ → ℝ, f = fun _ ↦ Cz * K.P ^ 2 := ⟨_, rfl⟩
  obtain ⟨ag, hag⟩ : ∃ f : ℝ → ℝ, f = fun tt ↦
      c * Real.log p.N ^ c * (c * Real.log p.N ^ c * |envScale p R (j - 1) tt|) := ⟨_, rfl⟩
  have haf0 : ∀ tt, 0 ≤ af tt := fun tt ↦ by rw [haf]; positivity
  have hag0 : ∀ tt, 0 ≤ ag tt := fun tt ↦ by rw [hag]; positivity
  have hTa3 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ -B.kappaC t) i 0
      (fun jj m tt ↦ af tt * (0 : ℝ) ^ m * (Layer.rowG c jj * Rr ^ jj)) := by
    refine Layer.nodeRows_mono hTa le_rfl le_rfl fun jj _ m hm tt _ ↦ ?_
    have hm0' : m = 0 := Nat.le_zero.mp hm
    subst hm0'
    change (if (0 : ℕ) = 0 then Cz * K.P ^ 2 * L ^ jj else 0) ≤
        af tt * (0 : ℝ) ^ 0 * (Layer.rowG c jj * Rr ^ jj)
    rw [ite_eq_left rfl, pow_zero, mul_one, haf]
    have h1 : (1 : ℝ) ≤ Layer.rowG c jj := by unfold Layer.rowG; exact one_le_pow₀ hc1
    have h2 : L ^ jj ≤ Rr ^ jj := pow_le_pow_left₀ hL0 hLR jj
    have h0 : 0 ≤ Cz * K.P ^ 2 := by positivity
    have h3 : 0 ≤ L ^ jj := pow_nonneg hL0 _
    calc Cz * K.P ^ 2 * L ^ jj = (Cz * K.P ^ 2) * (1 * L ^ jj) := by ring
      _ ≤ (Cz * K.P ^ 2) * (Layer.rowG c jj * Rr ^ jj) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h3 (by linarith)) h0
      _ = (fun _ : ℝ ↦ Cz * K.P ^ 2) tt * (Layer.rowG c jj * Rr ^ jj) := rfl
  have hTbT : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
      pd 0 ((piece Pr p R Nprev j).th.g l q t) x) (i + 1) 0
      (fun jj m tt ↦ (c * Real.log p.N ^ c * (envScale p R (j - 1) tt * p.N ^ (-(2 * p.β)))) *
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ (m + 1) *
          (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj)) := hTb
  have hTb3 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
      pd 0 ((piece Pr p R Nprev j).th.g l q t) x) i 0
      (fun jj m tt ↦ ag tt * Λ ^ m * (Layer.rowG c jj * Rr ^ jj)) := by
    refine Layer.nodeRows_mono hTbT (Nat.le_succ i) le_rfl fun jj _ m _ tt _ ↦ ?_
    rw [hag, hΛ, hRr]
    change _ ≤ (c * Real.log p.N ^ c * (c * Real.log p.N ^ c * |envScale p R (j - 1) tt|)) *
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
        (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj)
    have he : envScale p R (j - 1) tt ≤ |envScale p R (j - 1) tt| := le_abs_self _
    have h0 : 0 ≤ (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
        (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj) := by
      unfold Layer.rowG Layer.lamPow; positivity
    have h1 : 0 ≤ c * Real.log p.N ^ c := by positivity
    calc c * Real.log p.N ^ c * (envScale p R (j - 1) tt * p.N ^ (-(2 * p.β))) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ (m + 1) *
          (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj)
        = (c * Real.log p.N ^ c *
          (c * Real.log p.N ^ c * (envScale p R (j - 1) tt *
            (p.N ^ (-(2 * p.β)) * Layer.lamPow p 1)))) *
            ((c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj)) := by ring
      _ = (c * Real.log p.N ^ c * (c * Real.log p.N ^ c * envScale p R (j - 1) tt)) *
            ((c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj)) := by
          grind
      _ ≤ (c * Real.log p.N ^ c * (c * Real.log p.N ^ c * |envScale p R (j - 1) tt|)) *
            ((c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he h1) h1) h0
      _ = _ := by ring
  have hprod := Layer.nodeRows_parT_step_aux_mul ht₁τ hc2 haf0 hag0 le_rfl hΛ0 hΛ0
      le_rfl hR0 hTa3 hTb3
  have hfun :
      (fun s ↦ iteratedPartialDeriv [] (fun x ↦
        -B.kappaC s * pd 0 ((piece Pr p R Nprev j).th.g l q s) x) 0) =
      fun s ↦ (Def46r.FtO_torqueEnv B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0 := by
    funext s
    rw [timeRows_nodeColumn_ring_s_for_2_aux_O9pt]
    simp only [iteratedPartialDeriv_word]
    rfl
  refine ⟨?_, fun j' hj' t ht ↦ ?_⟩
  · have hsm := Layer.nodeRows_smooth ht₁τ hprod []
    rw [hfun] at hsm
    exact hsm
  have hj'm : j' ≤ m0β := hj'.trans him
  have hrow := hprod.2 [] (by simp) j' hj' t ht
  rw [hfun] at hrow
  refine hrow.trans ?_
  clear hrow hfun hprod hTa3 hTb3 hTbT hTb hTb0 hTa hgzW hP
  change 3 * c ^ 6 * (af t * ag t) * (2 * Λ) ^ (0 : ℕ) * (Layer.rowG c j' * Rr ^ j') ≤ _
  rw [haf, hag, pow_zero, mul_one]
  change 3 * c ^ 6 * ((Cz * K.P ^ 2) *
      (c * Real.log p.N ^ c * (c * Real.log p.N ^ c * |envScale p R (j - 1) t|))) *
      (Layer.rowG c j' * Rr ^ j') ≤ _
  rw [abs_of_nonneg (hes0 t ht), hRr]
  obtain ⟨-, hesle⟩ := envScale_le_envScale_one_ring p R t
      (hA t (Icc_subset_Icc_left ht₁a ht)).1 hN1 (j - 1) (by omega)
  have hes1 : 0 ≤ envScale p R 1 t :=
    (envScale_le_envScale_one_ring p R t
        (hA t (Icc_subset_Icc_left ht₁a ht)).1 hN1 1 le_rfl).1
  have hPg : K.P ^ 2 ≤ Real.log p.N ^ (2 * Cg) := by
    have h := hG.P; unfold Layer.LayerParams.gauge at h
    calc K.P ^ 2 ≤ (Real.log p.N ^ Cg) ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hP1) h 2
      _ = Real.log p.N ^ (2 * Cg) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]; ring_nf
  have hrowG : Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j' ≤
      Layer.rowG c m0β * c ^ m0β * (L + bbar * B.sigma κ) ^ j' := by
    rw [mul_pow]
    have h1 : Layer.rowG c j' ≤ Layer.rowG c m0β := by
      unfold Layer.rowG; exact pow_le_pow_right₀ hc1 (Nat.pow_le_pow_left (by omega) 2)
    have h2 : c ^ j' ≤ c ^ m0β := pow_le_pow_right₀ hc1 hj'm
    have h3 : 0 ≤ (L + bbar * B.sigma κ) ^ j' := pow_nonneg hLr0 _
    calc Layer.rowG c j' * (c ^ j' * (L + bbar * B.sigma κ) ^ j') =
          (Layer.rowG c j' * c ^ j') * (L + bbar * B.sigma κ) ^ j' := by ring
      _ ≤ (Layer.rowG c m0β * c ^ m0β) * (L + bbar * B.sigma κ) ^ j' :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (pow_nonneg hc0 _) (by unfold Layer.rowG; positivity)) h3
  have hν := trow_O14_s_cyl_1_aux_nuGauge p hG
  have hν0 : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hgauge : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hkey : (1 : ℝ) ≤ B.nu κ p.N * l * (Real.log p.N ^ Cg * p.N ^ (-1 + p.β)) := by
    have h1 : p.N ≤ B.nu κ p.N * l * Real.log p.N ^ Cg := by
      calc p.N ≤ B.nu κ p.N * p.gauge Cg := hν
        _ = B.nu κ p.N * 1 * Real.log p.N ^ Cg := by rw [hgauge]; ring
        _ ≤ B.nu κ p.N * l * Real.log p.N ^ Cg := by gcongr
    have h2 : (1 : ℝ) ≤ p.N * p.N ^ (-1 + p.β) := by
      rw [← Real.rpow_one_add' hNpos.le (by linarith [p.β_pos]),
          show (1 : ℝ) + (-1 + p.β) = p.β by ring]
      exact Real.one_le_rpow hN1 p.β_pos.le
    calc (1 : ℝ) ≤ p.N * p.N ^ (-1 + p.β) := h2
      _ ≤ (B.nu κ p.N * l * Real.log p.N ^ Cg) * p.N ^ (-1 + p.β) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)
      _ = _ := by ring
  have hlogpow : Real.log p.N ^ c * Real.log p.N ^ c * Real.log p.N ^ (2 * Cg) * Real.log p.N ^ Cg ≤
      Real.log p.N ^ (A₀ + 2 * c + 3 * Cg + 1) := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
  have hA₀le : A₀ ≤ A₀ + 2 * c + 3 * Cg + 1 := by linarith
  have hX0 : 0 ≤ (L + bbar * B.sigma κ) ^ j' := pow_nonneg hLr0 _
  have hR0' : 0 ≤ c * (L + bbar * B.sigma κ) := by positivity
  have hlc0 : 0 ≤ Real.log p.N ^ c := by positivity
  have hl2 : 0 ≤ Real.log p.N ^ (2 * Cg) := by positivity
  have hN0 : 0 ≤ p.N ^ (-1 + p.β) := Real.rpow_nonneg hNpos.le _
  have h1 :
      Cz * K.P ^ 2 * (c * Real.log p.N ^ c * (c * Real.log p.N ^ c * envScale p R (j - 1) t)) ≤
      Cz * Real.log p.N ^ (2 * Cg) *
        (c * Real.log p.N ^ c * (c * Real.log p.N ^ c * envScale p R 1 t)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hPg hCz0)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hesle (mul_nonneg hc0 hlc0))
        (mul_nonneg hc0 hlc0))
      (mul_nonneg (mul_nonneg hc0 hlc0) (mul_nonneg (mul_nonneg hc0 hlc0) (hes0 t ht)))
        (mul_nonneg hCz0 hl2)
  have h2 :
      3 * c ^ 6 * (Cz * K.P ^ 2 *
        (c * Real.log p.N ^ c * (c * Real.log p.N ^ c * envScale p R (j - 1) t))) *
        (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')
      ≤ 3 * c ^ 6 * (Cz * Real.log p.N ^ (2 * Cg) *
        (c * Real.log p.N ^ c * (c * Real.log p.N ^ c * envScale p R 1 t))) *
          (Layer.rowG c m0β * c ^ m0β * (L + bbar * B.sigma κ) ^ j') :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hrowG
      (mul_nonneg (by unfold Layer.rowG; positivity) (pow_nonneg hR0' _))
      (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hCz0 hl2)
        (mul_nonneg (mul_nonneg hc0 hlc0) (mul_nonneg (mul_nonneg hc0 hlc0) hes1))))
  refine h2.trans ?_
  have h3 :
      3 * c ^ 6 * (Cz * Real.log p.N ^ (2 * Cg) *
        (c * Real.log p.N ^ c * (c * Real.log p.N ^ c * envScale p R 1 t))) *
          (Layer.rowG c m0β * c ^ m0β * (L + bbar * B.sigma κ) ^ j')
      = (A₀ * envScale p R 1 t * (L + bbar * B.sigma κ) ^ j') *
        (Real.log p.N ^ c * Real.log p.N ^ c * Real.log p.N ^ (2 * Cg)) * 1 := by
    linarith
  rw [h3]
  have h4 : (A₀ * envScale p R 1 t * (L + bbar * B.sigma κ) ^ j') *
      (Real.log p.N ^ c * Real.log p.N ^ c * Real.log p.N ^ (2 * Cg)) * 1 ≤
      ((A₀ + 2 * c + 3 * Cg + 1) * envScale p R 1 t * (L + bbar * B.sigma κ) ^ j') *
        (Real.log p.N ^ c * Real.log p.N ^ c * Real.log p.N ^ (2 * Cg)) *
        (B.nu κ p.N * l * (Real.log p.N ^ Cg * p.N ^ (-1 + p.β))) :=
    mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA₀le hes1) hX0)
      (mul_nonneg (mul_nonneg hlc0 hlc0) hl2)) hkey zero_le_one
      (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hes1) hX0)
        (mul_nonneg (mul_nonneg hlc0 hlc0) hl2))
  refine h4.trans ?_
  have h6 : ((A₀ + 2 * c + 3 * Cg + 1) * envScale p R 1 t * (L + bbar * B.sigma κ) ^ j') *
      (Real.log p.N ^ c * Real.log p.N ^ c * Real.log p.N ^ (2 * Cg)) *
        (B.nu κ p.N * l * (Real.log p.N ^ Cg * p.N ^ (-1 + p.β))) =
      B.nu κ p.N * l * ((A₀ + 2 * c + 3 * Cg + 1) *
        (Real.log p.N ^ c * Real.log p.N ^ c * Real.log p.N ^ (2 * Cg) * Real.log p.N ^ Cg) *
        (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^ (-1 + p.β)) := by ring
  rw [h6]
  · have h0 : 0 ≤ (A₀ + 2 * c + 3 * Cg + 1) := by linarith
    have h5 : (A₀ + 2 * c + 3 * Cg + 1) *
        (Real.log p.N ^ c * Real.log p.N ^ c * Real.log p.N ^ (2 * Cg) * Real.log p.N ^ Cg) ≤
        (A₀ + 2 * c + 3 * Cg + 1) * Real.log p.N ^ (A₀ + 2 * c + 3 * Cg + 1) :=
          mul_le_mul_of_nonneg_left hlogpow h0
    have hνl : 0 ≤ B.nu κ p.N * l := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h5 hX0) hes1) hN0) hνl

/-- A constant `G` that bounds the time-row constants of row O3 at the node uniformly in the order.
-/
private theorem timeRows_nodeColumn_ring_s_for_2_aux_O3const (m0 : ℕ) (r₀ : ℝ) (hr0 : 0 < r₀) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (i : ℕ), i ≤ m0 → ∀ (F P : ℝ), 1 ≤ F → 1 ≤ P →
      let Fr : ℝ := (7 * r₀ / 8)⁻¹ * ((|r₀| + (r₀ / 8 + 1)) / (7 * r₀ / 8)) ^ i * Layer.rowG 2 i
      let Fc : ℝ := 2 ^ i * F * ((1 / 2 : ℝ)⁻¹ *
        (2 ^ (i + 1) * F * F / (1 / 2)) ^ i * Layer.rowG 2 i)
      2 ^ i * P ^ 2 * Fc + 2 ^ i * P ^ 2 * Fc + |(-1 : ℝ)| * (2 ^ i * (2 ^ i * P * Fr) * Fc) ≤
        G * P ^ 2 * F ^ (2 * m0 + 1) := by
  set q : ℝ := (|r₀| + (r₀ / 8 + 1)) / (7 * r₀ / 8) with hq
  have hq1 : 1 ≤ q := by
    rw [hq, le_div_iff₀ (by positivity)]
    have := abs_nonneg r₀
    have : r₀ ≤ |r₀| := le_abs_self r₀
    linarith
  set Frm : ℝ := (7 * r₀ / 8)⁻¹ * q ^ m0 * Layer.rowG 2 m0 with hFrm
  have hFrm0 : 0 ≤ Frm := by rw [hFrm]; unfold Layer.rowG; positivity
  set G2 : ℝ := 2 ^ m0 * (2 * (((2 : ℝ) ^ (m0 + 1) * 2) ^ m0)) * Layer.rowG 2 m0 with hG2
  have hG20 : 0 ≤ G2 := by rw [hG2]; unfold Layer.rowG; positivity
  refine ⟨(2 ^ m0 + 2 ^ m0 + 2 ^ m0 * 2 ^ m0 * Frm) * G2, by positivity, fun i hi F P hF hP ↦ ?_⟩
  intro Fr Fc
  have hF0 : 0 ≤ F := by linarith
  have hP0 : 0 ≤ P := by linarith
  have h2i : (2 : ℝ) ^ i ≤ 2 ^ m0 := pow_le_pow_right₀ (by norm_num) hi
  have hrg : Layer.rowG 2 i ≤ Layer.rowG 2 m0 := by
    unfold Layer.rowG; exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
  have hrg0 : 0 ≤ Layer.rowG 2 i := by unfold Layer.rowG; positivity
  have hFr : Fr ≤ Frm := by
    change (7 * r₀ / 8)⁻¹ * q ^ i * Layer.rowG 2 i ≤ (7 * r₀ / 8)⁻¹ * q ^ m0 * Layer.rowG 2 m0
    have : q ^ i ≤ q ^ m0 := pow_le_pow_right₀ hq1 hi
    have h7 : 0 ≤ (7 * r₀ / 8)⁻¹ := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left this h7) hrg hrg0 (by positivity)
  have hFr0 : 0 ≤ Fr := by change 0 ≤ (7 * r₀ / 8)⁻¹ * q ^ i * Layer.rowG 2 i; positivity
  have hFc : Fc ≤ G2 * F ^ (2 * m0 + 1) := by
    change 2 ^ i * F * ((1 / 2 : ℝ)⁻¹ * (2 ^ (i + 1) * F * F / (1 / 2)) ^ i * Layer.rowG 2 i) ≤ _
    have hb : (2 ^ (i + 1) * F * F / (1 / 2) : ℝ) = (2 ^ (i + 1) * 2) * F ^ 2 := by ring
    rw [hb, mul_pow, show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num]
    have h1 : ((2 : ℝ) ^ (i + 1) * 2) ^ i ≤ (2 ^ (m0 + 1) * 2) ^ m0 := by
      calc ((2 : ℝ) ^ (i + 1) * 2) ^ i ≤ (2 ^ (m0 + 1) * 2) ^ i := by
            apply pow_le_pow_left₀ (by positivity)
            have : (2 : ℝ) ^ (i + 1) ≤ 2 ^ (m0 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            nlinarith
        _ ≤ (2 ^ (m0 + 1) * 2) ^ m0 := pow_le_pow_right₀ (by
            have : (1 : ℝ) ≤ 2 ^ (m0 + 1) := one_le_pow₀ (by norm_num)
            nlinarith) hi
    have h2 : (F ^ 2) ^ i ≤ F ^ (2 * m0) := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hF (by omega)
    calc 2 ^ i * F * (2 * (((2 : ℝ) ^ (i + 1) * 2) ^ i * (F ^ 2) ^ i) * Layer.rowG 2 i)
        = (2 ^ i * (2 * ((2 ^ (i + 1) * 2) ^ i)) * Layer.rowG 2 i) * (F * (F ^ 2) ^ i) := by ring
      _ ≤ (2 ^ m0 * (2 * ((2 ^ (m0 + 1) * 2) ^ m0)) * Layer.rowG 2 m0) * (F * F ^ (2 * m0)) := by
          apply mul_le_mul (mul_le_mul
              (mul_le_mul h2i (by nlinarith [h1]) (by positivity) (by positivity)) hrg
              hrg0 (by positivity))
            (mul_le_mul_of_nonneg_left h2 hF0) (by positivity) (by positivity)
      _ = G2 * F ^ (2 * m0 + 1) := by rw [hG2]; ring
  have hFc0 : 0 ≤ Fc := by positivity
  rw [abs_neg, abs_one, one_mul]
  have hP2 : P ≤ P ^ 2 := by nlinarith
  have hT1 : 2 ^ i * P ^ 2 * Fc ≤ 2 ^ m0 * P ^ 2 * (G2 * F ^ (2 * m0 + 1)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h2i (by positivity)) hFc hFc0 (by positivity)
  have hT3 : 2 ^ i * (2 ^ i * P * Fr) * Fc ≤
      2 ^ m0 * (2 ^ m0 * P ^ 2 * Frm) * (G2 * F ^ (2 * m0 + 1)) :=
    mul_le_mul (mul_le_mul h2i
      (mul_le_mul (mul_le_mul h2i hP2 hP0 (by positivity)) hFr hFr0 (by positivity))
      (by positivity) (by positivity)) hFc hFc0 (by positivity)
  calc 2 ^ i * P ^ 2 * Fc + 2 ^ i * P ^ 2 * Fc + 2 ^ i * (2 ^ i * P * Fr) * Fc
      ≤ 2 ^ m0 * P ^ 2 * (G2 * F ^ (2 * m0 + 1)) + 2 ^ m0 * P ^ 2 * (G2 * F ^ (2 * m0 + 1)) +
          2 ^ m0 * (2 ^ m0 * P ^ 2 * Frm) * (G2 * F ^ (2 * m0 + 1)) :=
            add_le_add (add_le_add hT1 hT1) hT3
    _ = (2 ^ m0 + 2 ^ m0 + 2 ^ m0 * 2 ^ m0 * Frm) * G2 * P ^ 2 * F ^ (2 * m0 + 1) := by ring

/-- Time rows at the node of row O3 of piece `j`:
`ν l C (log N) ^ C (L + b σ) ^ j' envScale 1 N ^ (-1 + β)`. -/
theorem timeRows_nodeColumn_ring_s_for_2_aux_O3 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (j : ℕ), 1 ≤ j → j ≤ p.M → ∀ (l : ℕ) (q : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ (Def46r.FtO_Hline B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0)
          (Icc t₁ B.τ) ∧
        ∀ j' ≤ i, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (fun s ↦
            (Def46r.FtO_Hline B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ B.τ) t| ≤
          B.nu κ p.N * l *
            (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' *
              envScale p R 1 t * p.N ^ (-1 + p.β)) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨c, hc2, N₁, _, hP⟩ := nodeRows_piece_ring g Pr β Cg hCg
  obtain ⟨m0β, hm0β⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  have hr0 : 0 < g.r₀ := g.r₀_pos
  obtain ⟨G, hG0, hGb⟩ := timeRows_nodeColumn_ring_s_for_2_aux_O3const m0β g.r₀ hr0
  obtain ⟨G₁, hG₁⟩ : ∃ x : ℝ, x = Layer.rowG 18 (m0β + 1) := ⟨_, rfl⟩
  have hG₁1 : 1 ≤ G₁ := by rw [hG₁]; unfold Layer.rowG; exact one_le_pow₀ (by norm_num)
  obtain ⟨A₀, hA₀⟩ : ∃ x : ℝ, x = 3 * c ^ 6 * (G * G₁ ^ (2 * m0β + 1)) * c * Layer.rowG c m0β * c ^
      m0β := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hA₀0 : 0 ≤ A₀ := by rw [hA₀]; unfold Layer.rowG; positivity
  obtain ⟨E, hE⟩ : ∃ x : ℝ, x = Cg * (2 * m0β + 3) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  refine ⟨A₀ + c + E + 1, by linarith, max N₁ (Real.exp 1), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT him0 _ t₁ bbar ht₁ ht₁τ hbrows j hj hjM l q
  have hN₁ : N₁ ≤ p.N := le_trans (le_max_left _ _) hpN
  have hGg := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hGg.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hGg.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := by linarith
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := by linarith
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar0 : 0 ≤ bbar := by
    have h := hbrows 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hLLtot : L ≤ L + bbar * B.sigma κ := by nlinarith
  have hLtot0 : 0 ≤ L + bbar * B.sigma κ := hL0.trans hLLtot
  have hwf := hH.wf
  have hτ : B.tIn < B.τ := hwf.tIn_lt
  have hNp0 : 0 < Nprev := lt_of_lt_of_le one_pos hGg.Nprev.1
  have ht₁a : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp0]) ht₁
  have hm0 : p.m0 = m0β := by rw [hm0β]; simp [Layer.LayerParams.m0, hpβ]
  have him : i ≤ m0β := hm0 ▸ him0
  have hG1 : 1 ≤ p.gauge Cg := hP1.trans hGg.P
  have hν0 : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hgauge : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hξ : Layer.FunTimeRows (Icc B.tIn B.τ) (fun s ↦ R.xiN s) i (fun a ↦
      (G₁ * p.gauge Cg) * L ^ a) := by
    have h := timeRows_kin_ring_s_unq_4_aux_xi p R K Nprev Cg hH i L hBT
    refine ⟨h.1, fun a ha t ht ↦ (h.2 a (ha.trans (Nat.le_succ i)) t ht).trans ?_⟩
    have h1 : Layer.rowG 18 a ≤ G₁ := by
      rw [hG₁]; unfold Layer.rowG; exact pow_le_pow_right₀ (by norm_num)
          (Nat.pow_le_pow_left (by omega) 2)
    have : 0 ≤ p.gauge Cg * L ^ a := by positivity
    nlinarith
  have hF0 : 0 ≤ G₁ * p.gauge Cg := by positivity
  have hF1 : 1 ≤ G₁ * p.gauge Cg := one_le_mul_of_one_le_of_one_le hG₁1 hG1
  have hlow : ∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ :=
    fun t ht ↦ (hH.stretch t ht).1
  have hcoef := fun mcomp ↦
      trow_O3_s_unq_1_aux_coef hτ (fun s ↦ R.xiN s) i (G₁ * p.gauge Cg) L hF0 hL0 hξ hlow mcomp
  obtain ⟨Fc, hFc⟩ : ∃ cc : ℝ, cc =
      2 ^ i * (G₁ * p.gauge Cg) *
      ((1 / 2 : ℝ)⁻¹ * (2 ^ (i + 1) * (G₁ * p.gauge Cg) * (G₁ * p.gauge Cg) / (1 / 2)) ^ i *
    Layer.rowG 2 i) := ⟨_, rfl⟩
  have hFc0 : 0 ≤ Fc := by rw [hFc]; unfold Layer.rowG; positivity
  have hc' : ∀ mcomp : Fin 2, Layer.FunTimeRows (Icc B.tIn B.τ) (fun t ↦
      Layer.perp (R.xiN t) mcomp * (‖R.xiN t‖ ^ 2)⁻¹) i
      (fun a ↦ Fc * L ^ a) := by intro mcomp; rw [hFc]; exact hcoef mcomp
  have hwin : 1 ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by nlinarith
  obtain ⟨hH0, hOm⟩ := trow_O3_s_unq_1_aux_Hrows p B K i L hwf hBT 0
  obtain ⟨hH1, -⟩ := trow_O3_s_unq_1_aux_Hrows p B K i L hwf hBT 1
  obtain ⟨Fr, hFr⟩ : ∃ cc : ℝ, cc =
      (7 * g.r₀ / 8)⁻¹ * ((|g.r₀| + (g.r₀ / 8 + 1)) / (7 * g.r₀ / 8)) ^ i * Layer.rowG 2 i :=
        ⟨_, rfl⟩
  have hFr0 : 0 ≤ Fr := by rw [hFr]; unfold Layer.rowG; positivity
  have hrc := trow_O3_s_unq_1_aux_rcInv p B K i L hwf hBT
  rw [← hFr] at hrc
  have h1 := trow_O3_s_unq_1_aux_mul hτ _ _ i (K.P ^ 2) Fc L (by positivity) hFc0 hL0 hH0 (hc' 0)
  have h2 := trow_O3_s_unq_1_aux_mul hτ _ _ i (K.P ^ 2) Fc L (by positivity) hFc0 hL0 hH1 (hc' 1)
  have h3a := trow_O3_s_unq_1_aux_mul hτ _ _ i K.P Fr L hP0 hFr0 hL0 hOm hrc
  have h3b := trow_O3_s_unq_1_aux_mul hτ _ _ i _ Fc L (by positivity) hFc0 hL0 h3a (hc' 1)
  have h3 := trow_O3_s_unq_1_aux_smul hτ _ i _ L (-1) h3b
  have h12 := trow_O3_s_unq_1_aux_add hτ _ _ i _ _ L h1 h2
  have hK' := trow_O3_s_unq_1_aux_add hτ _ _ i _ _ L h12 h3
  obtain ⟨FK, hFKdef⟩ : ∃ cc : ℝ, cc = 2 ^ i * K.P ^ 2 * Fc + 2 ^ i * K.P ^ 2 * Fc +
      |(-1 : ℝ)| * (2 ^ i * (2 ^ i * K.P * Fr) * Fc) := ⟨_, rfl⟩
  have hFK0 : 0 ≤ FK := by rw [hFKdef]; positivity
  obtain ⟨K', hK'def⟩ : ∃ f : ℝ → ℝ, f = fun s ↦
      B.H s 0 * (Layer.perp (R.xiN s) 0 * (‖R.xiN s‖ ^ 2)⁻¹) +
      B.H s 1 * (Layer.perp (R.xiN s) 1 * (‖R.xiN s‖ ^ 2)⁻¹) +
      (-1) * (B.OmC s * (B.rc s)⁻¹ * (Layer.perp (R.xiN s) 1 * (‖R.xiN s‖ ^ 2)⁻¹)) := ⟨_, rfl⟩
  have hK'rows : Layer.FunTimeRows (Icc B.tIn B.τ) K' i (fun a ↦ FK * L ^ a) := by
    rw [hK'def, hFKdef]; exact hK'
  have hFKle : FK ≤ (G * G₁ ^ (2 * m0β + 1)) * Real.log p.N ^ E := by
    have h := hGb i him (G₁ * p.gauge Cg) K.P hF1 hP1
    simp only [] at h
    rw [← hFr, ← hFc, ← hFKdef] at h
    refine h.trans ?_
    have hPg : K.P ^ 2 ≤ (Real.log p.N ^ Cg) ^ 2 := pow_le_pow_left₀ hP0 (hgauge ▸ hGg.P) 2
    rw [mul_pow, hgauge]
    calc G * K.P ^ 2 * (G₁ ^ (2 * m0β + 1) * (Real.log p.N ^ Cg) ^ (2 * m0β + 1))
        ≤ G * (Real.log p.N ^ Cg) ^ 2 *
          (G₁ ^ (2 * m0β + 1) * (Real.log p.N ^ Cg) ^ (2 * m0β + 1)) := by gcongr
      _ = (G * G₁ ^ (2 * m0β + 1)) *
          ((Real.log p.N ^ Cg) ^ 2 * (Real.log p.N ^ Cg) ^ (2 * m0β + 1)) := by ring
      _ = (G * G₁ ^ (2 * m0β + 1)) * Real.log p.N ^ E := by
          have hpw : ∀ n : ℕ, (Real.log p.N ^ Cg) ^ n = Real.log p.N ^ (Cg * n) := fun n ↦ by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
          rw [← pow_add, hpw, hE]; push_cast; ring_nf
  obtain ⟨cl, hcdef⟩ : ∃ cc : ℝ, cc = ((l : ℝ) * p.N)⁻¹ := ⟨_, rfl⟩
  have hcl0 : 0 ≤ cl := by rw [hcdef]; positivity
  have hcle : cl ≤ p.N⁻¹ := by
    rcases Nat.eq_zero_or_pos l with hl0 | hlpos
    · rw [hcdef, hl0]; simp only [CharP.cast_eq_zero, zero_mul, inv_zero, inv_nonneg]; positivity
    · rw [hcdef, mul_inv]
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
      calc (l : ℝ)⁻¹ * p.N⁻¹ ≤ 1 * p.N⁻¹ := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hl1)
            (by positivity)
        _ = p.N⁻¹ := one_mul _
  obtain ⟨Kf, hKfdef⟩ : ∃ f : ℝ → ℝ, f = fun s ↦
      if l ≤ (piece Pr p R Nprev j).om.L then cl * K' s else 0 := ⟨_, rfl⟩
  have hrow : ∀ s x, (Def46r.FtO_Hline B R p.N (pieceFam Pr p R Nprev j) j).g l q s x =
      Kf s * (piece Pr p R Nprev j).om.g l q s x := by
    intro s x
    rw [row_O3_s_unq_1_aux_Hline, hKfdef]
    have hpc : (pieceFam Pr p R Nprev j j) = piece Pr p R Nprev j := rfl
    rw [hpc]
    split_ifs with hl
    · rcases Nat.eq_zero_or_pos l with hl0 | hlpos
      · subst hl0
        have hz := (piece_bands_ring Pr p R Nprev j hj).2.2.2.2.2.1 q s
        rw [hz]; simp
      · have hcpos : 0 < (l : ℝ) * p.N := by positivity
        have hxi : R.xi p.N s = p.N • R.xiN s := rfl
        have hsm : ((l : ℝ) • R.xi p.N s) = ((l : ℝ) * p.N) • R.xiN s := by rw [hxi, smul_smul]
        rw [hsm, trow_O3_s_unq_1_aux_coefScale _ hcpos,
            trow_O3_s_unq_1_aux_coefScale _ hcpos, hK'def, hcdef]
        simp only [div_eq_mul_inv]
        ring
    · simp
  have hKfs : ContDiffOn ℝ ∞ Kf (Icc B.tIn B.τ) := by
    rw [hKfdef]; split_ifs
    · exact contDiffOn_const.mul hK'rows.1
    · exact contDiffOn_const
  have hKfrows : ∀ a ≤ i, ∀ t ∈ Icc B.tIn B.τ, |iteratedDerivWithin a Kf (Icc B.tIn B.τ) t| ≤
      FK * p.N⁻¹ * L ^ a := by
    intro a ha t ht
    rw [hKfdef]
    split_ifs with hl
    · have h := (trow_O3_s_unq_1_aux_smul hτ K' i FK L cl hK'rows).2 a ha t ht
      rw [Real.norm_eq_abs] at h
      refine h.trans ?_
      rw [abs_of_nonneg hcl0]
      have : 0 ≤ L ^ a := pow_nonneg hL0 _
      calc cl * FK * L ^ a ≤ p.N⁻¹ * FK * L ^ a := by gcongr
        _ = FK * p.N⁻¹ * L ^ a := by ring
    · rw [iteratedDerivWithin_const]
      split_ifs <;> simp only [abs_zero] <;> positivity
  have hKfW : Layer.FunTimeRows (Icc t₁ B.τ) Kf i (fun a ↦ FK * p.N⁻¹ * L ^ a) := by
    refine ⟨hKfs.mono (Icc_subset_Icc_left ht₁a), fun a ha s hs ↦ ?_⟩
    rw [Real.norm_eq_abs, timeRows_nodeColumn_ring_s_for_2_aux_restrict ht₁a ht₁τ hKfs a s hs]
    exact hKfrows a ha s (Icc_subset_Icc_left ht₁a hs)
  have hTa := Layer.nodeRows_time hKfW 0
  have hTb :=
    ((hP p hpβ hN₁ R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hbrows j hj hjM
        l q 0 (Nat.zero_le _)).1).2
  have hΘ0 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hes0 : ∀ s ∈ Icc t₁ B.τ, 0 ≤ envScale p R j s := fun s hs ↦ by
    have := (hA s (Icc_subset_Icc_left ht₁a hs)).1; unfold envScale; positivity
  obtain ⟨Λ, hΛ⟩ : ∃ x : ℝ, x = c * Real.log p.N ^ c * Layer.lamPow p 1 := ⟨_, rfl⟩
  obtain ⟨Rr, hRr⟩ : ∃ x : ℝ, x = c * (L + bbar * B.sigma κ) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; unfold Layer.lamPow; positivity
  have hLR : L ≤ Rr := by
    rw [hRr]
    calc L = 1 * L := (one_mul L).symm
      _ ≤ c * (L + bbar * B.sigma κ) := mul_le_mul hc1 hLLtot hL0 hc0
  have hR0 : 0 ≤ Rr := hL0.trans hLR
  obtain ⟨af, haf⟩ : ∃ f : ℝ → ℝ, f = fun _ ↦ FK * p.N⁻¹ := ⟨_, rfl⟩
  obtain ⟨ag, hag⟩ : ∃ f : ℝ → ℝ, f = fun tt ↦
      |B.nu κ p.N * l| * (c * Real.log p.N ^ c * |envScale p R j tt|) := ⟨_, rfl⟩
  have haf0 : ∀ tt, 0 ≤ af tt := fun tt ↦ by rw [haf]; positivity
  have hag0 : ∀ tt, 0 ≤ ag tt := fun tt ↦ by rw [hag]; positivity
  have hTa3 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ Kf t) i 0
      (fun jj m tt ↦ af tt * (0 : ℝ) ^ m * (Layer.rowG c jj * Rr ^ jj)) := by
    refine Layer.nodeRows_mono hTa le_rfl le_rfl fun jj _ m hm tt _ ↦ ?_
    have hm0' : m = 0 := Nat.le_zero.mp hm
    subst hm0'
    change (if (0 : ℕ) = 0 then FK * p.N⁻¹ * L ^ jj else 0) ≤
        af tt * (0 : ℝ) ^ 0 * (Layer.rowG c jj * Rr ^ jj)
    rw [ite_eq_left rfl, pow_zero, mul_one, haf]
    have h1 : (1 : ℝ) ≤ Layer.rowG c jj := by unfold Layer.rowG; exact one_le_pow₀ hc1
    have h2 : L ^ jj ≤ Rr ^ jj := pow_le_pow_left₀ hL0 hLR jj
    have h0 : 0 ≤ FK * p.N⁻¹ := by positivity
    have h3 : 0 ≤ L ^ jj := pow_nonneg hL0 _
    calc FK * p.N⁻¹ * L ^ jj = (FK * p.N⁻¹) * (1 * L ^ jj) := by ring
      _ ≤ (FK * p.N⁻¹) * (Layer.rowG c jj * Rr ^ jj) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 h3 (by linarith)) h0
      _ = (fun _ : ℝ ↦ FK * p.N⁻¹) tt * (Layer.rowG c jj * Rr ^ jj) := rfl
  have hTbT : Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev j).om.g l q) (i + 1) 0
      (fun jj m tt ↦ |B.nu κ p.N * l| *
        ((c * Real.log p.N ^ c * envScale p R j tt) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
        (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj))) := hTb
  have hTb3 : Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev j).om.g l q) i 0
      (fun jj m tt ↦ ag tt * Λ ^ m * (Layer.rowG c jj * Rr ^ jj)) := by
    refine Layer.nodeRows_mono hTbT (Nat.le_succ i) le_rfl fun jj _ m _ tt _ ↦ ?_
    rw [hag, hΛ, hRr]
    change _ ≤ |B.nu κ p.N * l| * (c * Real.log p.N ^ c * |envScale p R j tt|) *
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
        (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj)
    have he : envScale p R j tt ≤ |envScale p R j tt| := le_abs_self _
    have h0 : 0 ≤ (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
        (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj) := by
      unfold Layer.rowG Layer.lamPow; positivity
    have h1 : 0 ≤ c * Real.log p.N ^ c := by positivity
    have hn : 0 ≤ |B.nu κ p.N * l| := abs_nonneg _
    calc |B.nu κ p.N * l| * ((c * Real.log p.N ^ c * envScale p R j tt) *
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj))
        = (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * envScale p R j tt)) *
          ((c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj)) := by ring
      _ ≤ (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * |envScale p R j tt|)) *
          ((c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c jj * (c * (L + bbar * B.sigma κ)) ^ jj)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he h1) hn) h0
      _ = _ := by ring
  have hprod := Layer.nodeRows_parT_step_aux_mul ht₁τ hc2 haf0 hag0 le_rfl hΛ0 hΛ0
      le_rfl hR0 hTa3 hTb3
  have hfun :
      (fun s ↦ iteratedPartialDeriv [] (fun x ↦ Kf s * (piece Pr p R Nprev j).om.g l q s x) 0) =
      fun s ↦ (Def46r.FtO_Hline B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0 := by
    funext s
    rw [hrow]
    simp only [iteratedPartialDeriv_word]
  refine ⟨?_, fun j' hj' t ht ↦ ?_⟩
  · have hsm := Layer.nodeRows_smooth ht₁τ hprod []
    rw [hfun] at hsm
    exact hsm
  have hj'm : j' ≤ m0β := hj'.trans him
  have hrowT := hprod.2 [] (by simp) j' hj' t ht
  rw [hfun] at hrowT
  refine hrowT.trans ?_
  clear hrowT hfun hprod hTa3 hTb3 hTbT hTb hTa hKfW hP hKfrows hKfs hrow hK'rows hK' h12 h3 h3b h3a
      h2 h1 hc' hcoef hξ hrc hH0 hH1 hOm hKfdef hK'def hcle hcdef hGb hlow hbrows hBT
  change 3 * c ^ 6 * (af t * ag t) * (2 * Λ) ^ (0 : ℕ) * (Layer.rowG c j' * Rr ^ j') ≤ _
  rw [haf, hag, pow_zero, mul_one]
  change 3 * c ^ 6 * ((FK * p.N⁻¹) *
      (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * |envScale p R j t|))) *
      (Layer.rowG c j' * Rr ^ j') ≤ _
  rw [abs_of_nonneg (hes0 t ht), abs_of_nonneg (mul_nonneg hν0 (Nat.cast_nonneg l)), hRr]
  obtain ⟨-, hesle⟩ := envScale_le_envScale_one_ring p R t
      (hA t (Icc_subset_Icc_left ht₁a ht)).1 hN1 j hj
  have hes1 : 0 ≤ envScale p R 1 t :=
    (envScale_le_envScale_one_ring p R t
        (hA t (Icc_subset_Icc_left ht₁a ht)).1 hN1 1 le_rfl).1
  have hrowG : Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j' ≤
      Layer.rowG c m0β * c ^ m0β * (L + bbar * B.sigma κ) ^ j' := by
    rw [mul_pow]
    have h1 : Layer.rowG c j' ≤ Layer.rowG c m0β := by
      unfold Layer.rowG; exact pow_le_pow_right₀ hc1 (Nat.pow_le_pow_left (by omega) 2)
    have h2 : c ^ j' ≤ c ^ m0β := pow_le_pow_right₀ hc1 hj'm
    have h3 : 0 ≤ (L + bbar * B.sigma κ) ^ j' := pow_nonneg hLtot0 _
    calc Layer.rowG c j' * (c ^ j' * (L + bbar * B.sigma κ) ^ j') =
          (Layer.rowG c j' * c ^ j') * (L + bbar * B.sigma κ) ^ j' := by ring
      _ ≤ (Layer.rowG c m0β * c ^ m0β) * (L + bbar * B.sigma κ) ^ j' :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (pow_nonneg hc0 _) (by unfold Layer.rowG; exact pow_nonneg hc0 _)) h3
  have hNinv : p.N⁻¹ ≤ p.N ^ (-1 + p.β) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (le_add_of_nonneg_right p.β_pos.le)
  have hX0 : 0 ≤ (L + bbar * B.sigma κ) ^ j' := pow_nonneg hLtot0 _
  have hlc0 : 0 ≤ Real.log p.N ^ c := Real.rpow_nonneg hlog0 _
  have hlE : 0 ≤ Real.log p.N ^ E := Real.rpow_nonneg hlog0 _
  have hN0 : 0 ≤ p.N ^ (-1 + p.β) := Real.rpow_nonneg hNpos.le _
  have hνl : 0 ≤ B.nu κ p.N * l := mul_nonneg hν0 (Nat.cast_nonneg l)
  have hGG : 0 ≤ G * G₁ ^ (2 * m0β + 1) := mul_nonneg hG0 (pow_nonneg (zero_le_one.trans hG₁1) _)
  have h3c6 : 0 ≤ 3 * c ^ 6 := by positivity
  have hNi0 : 0 ≤ p.N⁻¹ := inv_nonneg.2 hNpos.le
  have h1 : FK * p.N⁻¹ * (B.nu κ p.N * l * (c * Real.log p.N ^ c * envScale p R j t)) ≤
      ((G * G₁ ^ (2 * m0β + 1)) * Real.log p.N ^ E) * p.N ^ (-1 + p.β) *
        (B.nu κ p.N * l * (c * Real.log p.N ^ c * envScale p R 1 t)) :=
    mul_le_mul (mul_le_mul hFKle hNinv hNi0 (mul_nonneg hGG hlE))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hesle (mul_nonneg hc0 hlc0)) hνl)
      (mul_nonneg hνl (mul_nonneg (mul_nonneg hc0 hlc0) (hes0 t ht)))
        (mul_nonneg (mul_nonneg hGG hlE) hN0)
  have h2 :
      3 * c ^ 6 * (FK * p.N⁻¹ * (B.nu κ p.N * l * (c * Real.log p.N ^ c * envScale p R j t))) *
      (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j')
      ≤ 3 * c ^ 6 * (((G * G₁ ^ (2 * m0β + 1)) * Real.log p.N ^ E) * p.N ^ (-1 + p.β) *
          (B.nu κ p.N * l * (c * Real.log p.N ^ c * envScale p R 1 t))) *
            (Layer.rowG c m0β * c ^ m0β *
            (L + bbar * B.sigma κ) ^ j') :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 h3c6) hrowG
      (mul_nonneg (by unfold Layer.rowG; exact pow_nonneg hc0 _)
        (pow_nonneg (mul_nonneg hc0 hLtot0) _))
      (mul_nonneg h3c6 (mul_nonneg (mul_nonneg (mul_nonneg hGG hlE) hN0)
        (mul_nonneg hνl (mul_nonneg (mul_nonneg hc0 hlc0) hes1))))
  refine h2.trans ?_
  have h3 : 3 * c ^ 6 * (((G * G₁ ^ (2 * m0β + 1)) * Real.log p.N ^ E) * p.N ^ (-1 + p.β) *
          (B.nu κ p.N * l * (c * Real.log p.N ^ c * envScale p R 1 t))) *
            (Layer.rowG c m0β * c ^ m0β *
            (L + bbar * B.sigma κ) ^ j')
      = B.nu κ p.N * l * (A₀ * (Real.log p.N ^ c * Real.log p.N ^ E) * (L + bbar * B.sigma κ) ^ j' *
        envScale p R 1 t * p.N ^ (-1 + p.β)) := by
    grind
  rw [h3]
  have hlogpow : Real.log p.N ^ c * Real.log p.N ^ E ≤ Real.log p.N ^ (A₀ + c + E + 1) := by
    rw [← Real.rpow_add (lt_of_lt_of_le one_pos hlog1)]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith only [hA₀0])
  have hA₀le : A₀ ≤ A₀ + c + E + 1 := by linarith only [hc0, hE0]
  exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hA₀le hlogpow (mul_nonneg hlc0 hlE) (by linarith only [hA₀0, hc0, hE0]))
      hX0) hes1) hN0) hνl

end Layer
end Ring
end EulerBlowup
