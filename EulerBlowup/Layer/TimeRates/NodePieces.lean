/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.TimeRates.NodesB.PieceRows
import EulerBlowup.Layer.Recipe.Tables
import EulerBlowup.Layer.TimeRates.NodeForceO

public import EulerBlowup.Layer.TimeRates.NodePieces.DuhamelRows

/-!
# Node rows of the pieces

Strong node rows of order at most 1 for each piece, from the strong source bound `SrcBoundAtExp`
(`nodeRows_piece_ring_s_pot_0_aux_strong`), give the node rows of every piece past a threshold in
`N` (`nodeRows_piece_ring`) and the time rows of the node jets (`timeRows_nodeJets_ring`). The node
rows of the Duhamel step, of the main and the next piece and the induction over the pieces are in
`EulerBlowup.Layer.TimeRates.NodePieces.DuhamelRows`.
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

/-- The strong source bound `SrcBoundAtExp` with exponent `-2β` for every recipe source, past a
threshold in `N`. -/
private theorem nodeRows_piece_ring_s_pot_0_aux_srcStrong (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (m n : ℕ), 1 ≤ n → ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → n ≤ p.M →
      ∀ t ∈ Icc B.tIn B.τ, SrcBoundAtExp (recipeH Pr p R Nprev) p κ B R C n m t (-(2 * p.β)) := by
  obtain ⟨N₁, hT⟩ := tablesHoldStrong_of_rows g Pr β Cg
  obtain ⟨N₂, hE⟩ := envBound_recipe_ring g Pr β Cg hCg
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun m n _ ↦ ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set M₀ : ℕ := Nat.ceil (1 / β ^ 2)
  refine ⟨max N₁ N₂, fun m n hn ↦ ?_⟩
  have hEC : ∀ i : ℕ, ∀ m' : ℕ, ∃ C : ℝ, 1 ≤ i → ∀ (p : Layer.LayerParams), p.β = β → N₂ ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → i ≤ p.M + 1 →
      ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt (pieces Pr p R Nprev) p κ B R C i m' t := by
    intro i m'
    by_cases hi : 1 ≤ i
    · obtain ⟨C, hC⟩ := hE m' i hi
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose Ce hCe using hEC
  set C₀ : ℝ := (∑ i ∈ Finset.range (M₀ + 2), ∑ m' ∈ Finset.range (m + 2 * M₀ + 4), |Ce i m'|) +
      1 with hC₀
  have hC₀ge : ∀ i ≤ M₀ + 1, ∀ m' ≤ m + 2 * M₀ + 3, |Ce i m'| ≤ C₀ := by
    intro i hi m' hm'
    have h1 : |Ce i m'| ≤ ∑ m'' ∈ Finset.range (m + 2 * M₀ + 4), |Ce i m''| :=
      Finset.single_le_sum (f := fun m'' ↦ |Ce i m''|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    have h2 : ∑ m'' ∈ Finset.range (m + 2 * M₀ + 4), |Ce i m''| ≤
        ∑ i' ∈ Finset.range (M₀ + 2), ∑ m'' ∈ Finset.range (m + 2 * M₀ + 4), |Ce i' m''| :=
      Finset.single_le_sum (f := fun i' ↦ ∑ m'' ∈ Finset.range (m + 2 * M₀ + 4), |Ce i' m''|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2 (by omega))
    rw [hC₀]; linarith
  have hC₀0 : 0 ≤ C₀ := by positivity
  obtain ⟨C, hC⟩ := hT m n hn C₀
  refine ⟨C, fun p hpβ hpN κ B R K Nprev hH hA hnM t ht ↦ ?_⟩
  have hN1 : N₁ ≤ p.N := (le_max_left _ _).trans hpN
  have hN2 : N₂ ≤ p.N := (le_max_right _ _).trans hpN
  have hM : p.M = M₀ := by
    change Nat.ceil (1 / p.β ^ 2) = M₀
    rw [hpβ]
  have hG := hH.gauge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hNpos : 0 < p.N := p.N_pos
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have hν : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; positivity
  have hgood : IsRecipeLayer g Pr Cg p (recipeLayer Pr p R Nprev K.CR' K.Tera) :=
    ⟨κ, B, R, K, Nprev, K.CR', K.Tera, hH, rfl⟩
  have hI := recipe_iterHyp Pr β Cg hCg p hpβ R K Nprev hH hA
  have hEnv : EnvBoundUpTo (recipeLayer Pr p R Nprev K.CR' K.Tera).Z p
      (recipeLayer Pr p R Nprev K.CR' K.Tera).κ
      (recipeLayer Pr p R Nprev K.CR' K.Tera).B (recipeLayer Pr p R Nprev K.CR' K.Tera).R C₀ n
        (m + 2 * p.M + 3) := by
    intro i hi1 hin m' hm' s hs
    have h := hCe i m' hi1 p hpβ hN2 R K Nprev hH hA (by omega) s hs
    have henv : 0 ≤ envScale p R i s := by
      unfold envScale; exact mul_nonneg (mul_nonneg (hH.growth_pos s hs).le hth.le)
          (Real.rpow_nonneg hNpos.le _)
    exact envBound_recipe_ring_s_unq_1_aux_mono _ p κ B R _ _ i m' s h
      ((le_abs_self _).trans (hC₀ge i (by omega) m' (by rw [hM] at hm'; omega))) hC₀0 hlog henv hν
  exact hC p hpβ hN1 _ hgood hI hnM hEnv t ht

/-- Strong node rows of order at most 1 for piece `k + 1`, with the gain `N ^ (-2β)` over
`envScale k`. -/
private theorem nodeRows_piece_ring_s_pot_0_aux_strong (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (k : ℕ), 1 ≤ k → k + 1 ≤ p.M → ∀ (l : ℕ) (q : Fin 2) (mt : ℕ), mt ≤
        2 * p.M + 3 + (p.M - (k + 1)) * (2 * p.M + 2) →
        Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev (k + 1)).th.g l q) (i + 1) (min mt 1)
            (fun j m t ↦ (c * Real.log p.N ^ c * (envScale p R k t * p.N ^ (-(2 * p.β)))) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
                (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
          Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev (k + 1)).om.g l q) (i + 1) (min mt 1)
            (fun j m t ↦ |B.nu κ p.N * l| *
              ((c * Real.log p.N ^ c * (envScale p R k t * p.N ^ (-(2 * p.β)))) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
                (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨2, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  by_cases hβ80 : β ≤ 1 / 80
  swap
  · exact ⟨2, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_le) hβ80⟩
  set M₀ : ℕ := Nat.ceil (1 / β ^ 2)
  have hM₀1 : 1 ≤ M₀ := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  obtain ⟨cn, hcn2, Nn, hIH⟩ := nodeRows_piece_ring_s_pot_0_aux_all g Pr β Cg hCg M₀ hM₀1
  obtain ⟨k₀, hk₀, c₀, _, N₀, hFt⟩ := nodeRowsFt_all_ring g Pr β Cg
  have hJS := piece_jointSmooth_ring Pr β Cg
  obtain ⟨Cx, Cb, -, -, Nab, hABr⟩ := timeRows_kin_ring g β Cg hCg
  obtain ⟨Ns, hsrc⟩ := nodeRows_piece_ring_s_pot_0_aux_srcStrong g Pr β Cg hCg
  have hsrcC : ∀ (m k : ℕ), ∃ C : ℝ, 1 ≤ k → ∀ (p : Layer.LayerParams), p.β = β → Ns ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → k ≤ p.M →
      ∀ t ∈ Icc B.tIn B.τ, SrcBoundAtExp (recipeH Pr p R Nprev) p κ B R C k m t (-(2 * p.β)) := by
    intro m k
    by_cases hk : 1 ≤ k
    · obtain ⟨C, hC⟩ := hsrc m k hk
      exact ⟨C, fun _ ↦ hC⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose Cs hCs using hsrcC
  set mtop : ℕ := 2 * M₀ + 3 + M₀ * (2 * M₀ + 2) with hmtop
  set Cg' : ℝ := max Cg 0
  have hCg'0 : 0 ≤ Cg' := le_max_right _ _
  have hCgCg' : Cg ≤ Cg' := le_max_left _ _
  set Cst : ℝ := (∑ k ∈ Finset.range (M₀ + 1), (|Cs 0 k| + |Cs 1 k|)) + 1 + Cg' with hCst
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range (M₀ + 1), (|Cs 0 k| + |Cs 1 k|) :=
    Finset.sum_nonneg fun k _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hCst1 : 1 ≤ Cst := by rw [hCst]; linarith
  have hCsle : ∀ m ≤ 1, ∀ k ≤ M₀, |Cs m k| + Cg' ≤ Cst := by
    intro m hm k hk
    have h := Finset.single_le_sum (f := fun k ↦ |Cs 0 k| + |Cs 1 k|) (fun _ _ ↦
        add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    have h01 : |Cs m k| ≤ |Cs 0 k| + |Cs 1 k| := by
      interval_cases m
      · linarith [abs_nonneg (Cs 1 k)]
      · linarith [abs_nonneg (Cs 0 k)]
    rw [hCst]; linarith
  set c : ℝ := max cn c₀
  have hcnc : cn ≤ c := le_max_left _ _
  have hc0c : c₀ ≤ c := le_max_right _ _
  have hc1 : 1 ≤ c := by linarith
  set c' : ℝ := c ^ k₀ with hc'
  have hc'1 : 1 ≤ c' := one_le_pow₀ hc1
  have hcc' : c ≤ c' := by rw [hc']; exact le_self_pow₀ hc1 (by omega)
  have hc'2 : 2 ≤ c' := le_trans (hcn2.trans hcnc) hcc'
  set cnext : ℝ := (4 * (mtop : ℝ) + 5) * (6 * c' + 4 * Cst + 4 * Cg' + 8 + cn) with hcnext
  have hinner : 6 * c' + 4 * Cst + 4 * Cg' + 8 + cn ≤ cnext := by nlinarith
  have hcnext2 : 2 ≤ cnext := by linarith
  obtain ⟨Nc, hNc⟩ := Layer.nodeRows_piece_aux_polylog c β hc1 hβ hβ80
  refine ⟨cnext, hcnext2, max (max (max Nn N₀) (max Nab Ns)) Nc, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB k hk hkM l q mt _
  have hpN' : max (max Nn N₀) (max Nab Ns) ≤ p.N := (le_max_left _ _).trans hpN
  have hNcN : Nc ≤ p.N := (le_max_right _ _).trans hpN
  have hNn : Nn ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN'
  have hN0 : N₀ ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN'
  have hNab : Nab ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hpN'
  have hNs : Ns ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hpN'
  have hG := hH.gauge
  have hwf := hH.wf
  have hab := hwf.tIn_lt
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 < Real.log p.N := by linarith
  have hL1 : 1 ≤ L := K.P_one.trans hPL
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hB 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  have hΘ0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have hlam : 0 ≤ Layer.lamPow p 1 := (Layer.lamPow_pos p 1).le
  have henv0 : ∀ k t, t ∈ Icc t₁ B.τ → 0 ≤ envScale p R k t := by
    intro k t ht; unfold envScale
    exact mul_nonneg (mul_nonneg (hH.growth_pos t (hera ht)).le hth.le)
        (Real.rpow_nonneg hNpos.le _)
  have hM : p.M = M₀ := by
    change Nat.ceil (1 / p.β ^ 2) = M₀
    rw [hpβ]
  have hN20 : 0 ≤ p.N ^ (-(2 * p.β)) := Real.rpow_nonneg hNpos.le _
  set mt₁ : ℕ := min mt 1
  have hmt₁1 : mt₁ ≤ 1 := min_le_right _ _
  have hmt' : mt₁ ≤ mtop := by rw [hmtop]; omega
  have hbud : ∀ n'', n'' ≤ k → mt₁ + 2 * p.M + 2 ≤ 2 * p.M + 3 + (p.M - n'') * (2 * p.M + 2) := by
    intro n'' _; omega
  have hZ : ∀ n'', 1 ≤ n'' → n'' ≤ k → ∀ (l' : ℕ) (q' : Fin 2),
      Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n'').th.g l' q') i (mt₁ + 2 * p.M + 2)
          (fun j m t ↦ (c * Real.log p.N ^ c * envScale p R n'' t) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n'').om.g l' q') i (mt₁ + 2 * p.M + 2)
          (fun j m t ↦ |B.nu κ p.N * l'| * ((c * Real.log p.N ^ c * envScale p R n'' t) *
            (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j))) := by
    intro n'' h1 h2 l' q'
    have h := hIH p hpβ hNn R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB (by omega) n'' h1
        (by omega) l' q'
      (mt₁ + 2 * p.M + 2) (hbud n'' h2)
    refine ⟨Layer.nodeRows_mono h.1 (Nat.le_succ i) le_rfl fun j _ m _ t ht ↦ ?_,
      Layer.nodeRows_mono h.2 (Nat.le_succ i) le_rfl fun j _ m _ t ht ↦ ?_⟩
    · exact Layer.nodeRows_piece_aux_mono (by linarith) hcnc hlog (henv0 n'' t ht) hlam hΘ0 j m
    · exact mul_le_mul_of_nonneg_left
          (Layer.nodeRows_piece_aux_mono (by linarith) hcnc hlog (henv0 n'' t ht) hlam hΘ0 j m)
        (abs_nonneg _)
  have hΛN : c * Real.log p.N ^ c * Layer.lamPow p 1 ≤ p.N := by
    have h := hNc p.N hNcN
    unfold Layer.lamPow; rwa [hpβ, show 2 * β * ((1 : ℕ) : ℝ) = 2 * β by simp]
  have hmtM : mt₁ ≤ 2 * p.M + 3 + p.M * (2 * p.M + 2) := by rw [hM]; exact hmt'
  have hsrcRows0 :=
    (hFt p hpβ hN0 R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB c hc0c hΛN k hk
        (by omega) mt₁ hmtM
    hZ l q).2
  have hminmin : min mt₁ 1 = mt₁ := min_eq_left hmt₁1
  rw [hminmin] at hsrcRows0
  have hpiece := nodeRows_piece_ring_s_pot_0_aux_pieceSucc Pr p R Nprev k hk
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = c' * Real.log p.N ^ c' * Layer.lamPow p 1 := ⟨_, rfl⟩
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℝ, A₀ = c' * Real.log p.N ^ c' := ⟨_, rfl⟩
  have hA₀0 : 0 ≤ A₀ := by rw [hA₀]; positivity
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  set E : ℝ → ℝ := fun t ↦ envScale p R k t * p.N ^ (-(2 * p.β))
  have hE0 : ∀ t ∈ Icc t₁ B.τ, 0 ≤ E t := fun t ht ↦ mul_nonneg (henv0 k t ht) hN20
  have haHeq : ∀ t ∈ Icc t₁ B.τ, A₀ * max (E t) 0 = A₀ * E t := fun t ht ↦ by
    rw [max_eq_left (hE0 t ht)]
  have hHθ : Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Layer.Pres2.neg (Ftilde Pr p R Nprev k)).th.g l q) i mt₁
      (fun j m t ↦ (A₀ * max (E t) 0) * Λ ^ m *
        (Layer.rowG c' j * (c' * (L + bbar * B.sigma κ)) ^ j)) := by
    have h := Layer.nodeRows_presNeg ht₁τ (Ftilde Pr p R Nprev k).th l q hsrcRows0.1
    refine Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t ht ↦ le_of_eq ?_
    rw [haHeq t ht, hA₀, hΛ]
  have hHω : Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Layer.Pres2.neg (Ftilde Pr p R Nprev k)).om.g l q) i mt₁
      (fun j m t ↦ ((|B.nu κ p.N * l| + p.N) * (A₀ * max (E t) 0)) * Λ ^ m *
        (Layer.rowG c' j * (c' * (L + bbar * B.sigma κ)) ^ j)) := by
    have h := Layer.nodeRows_presNeg ht₁τ (Ftilde Pr p R Nprev k).om l q hsrcRows0.2
    refine Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t ht ↦ le_of_eq ?_
    rw [haHeq t ht, hA₀, hΛ]; ring
  have hJ := fun l' q' ↦ hJS p hpβ R K Nprev hH k hk l' q'
  have hthH : ∀ (l' : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (Layer.Pres2.neg (Ftilde Pr p R Nprev k)).th.g l' sl z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) := fun l' sl ↦ (hJ l' sl).2.2.1.neg
  have homH : ∀ (l' : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (Layer.Pres2.neg (Ftilde Pr p R Nprev k)).om.g l' sl z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) := fun l' sl ↦ (hJ l' sl).2.2.2.neg
  have hABs := (hABr p hpβ hNab R K Nprev hH hA i L hBT).2.1
  have hσG : B.sigma κ ≤ Real.log p.N ^ Cg' := by
    have hAf := hG.Aflat; have hκ := hG.kappa
    have hG1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
    have h1 : κ * B.Aflat ≤ p.gauge Cg ^ 2 := by
      rw [sq]; exact mul_le_mul hκ.2.1 hAf.2 (by linarith [hAf.1]) (by linarith [hG1])
    have h2 : B.sigma κ ≤ p.gauge Cg := by
      unfold Layer.Background.sigma
      calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg ^ 2) := Real.sqrt_le_sqrt h1
        _ = p.gauge Cg := Real.sqrt_sq (by linarith)
    refine h2.trans ?_
    unfold Layer.LayerParams.gauge
    exact Real.rpow_le_rpow_of_exponent_le hlog hCgCg'
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ → ℝ, S = fun m ↦ Cst * Real.log p.N ^ Cst * p.thetaSeed *
      p.N ^ (-(p.β * ((k : ℝ) - 1))) * Layer.lamPow p m * p.N ^ (-(2 * p.β)) := ⟨_, rfl⟩
  have hlamm0 : ∀ m, 0 ≤ Layer.lamPow p m := fun m ↦ (Layer.lamPow_pos p m).le
  have hS0 : ∀ m, 0 ≤ S m := fun m ↦ by
    rw [hSdef]; have := hlamm0 m; have : 0 ≤ Real.log p.N ^ Cst := Real.rpow_nonneg hlog0.le _
    have : 0 ≤ p.N ^ (-(p.β * ((k : ℝ) - 1))) := Real.rpow_nonneg hNpos.le _
    positivity
  have hsrcPt : ∀ s ∈ Icc B.tIn B.τ, ∀ m ≤ mt₁,
      Cs m k * Real.log p.N ^ Cs m k * B.sigma κ * envScale p R k s * Layer.lamPow p m *
        p.N ^ (-(2 * p.β)) ≤
        R.growth s * S m := by
    intro s hs m hm
    have hm1 : m ≤ 1 := hm.trans hmt₁1
    have hkM0 : k ≤ M₀ := by rw [← hM]; omega
    have hgr : 0 ≤ R.growth s := (hH.growth_pos s hs).le
    have hkey : Cs m k * Real.log p.N ^ Cs m k * B.sigma κ ≤ Cst * Real.log p.N ^ Cst := by
      have h1 : Cs m k * Real.log p.N ^ Cs m k ≤ |Cs m k| * Real.log p.N ^ |Cs m k| :=
        Layer.nodeRows_piece_aux_CLC hlog le_rfl
      have h2 : |Cs m k| * Real.log p.N ^ |Cs m k| * Real.log p.N ^ Cg' =
          |Cs m k| * Real.log p.N ^ (|Cs m k| + Cg') := by
        rw [mul_assoc, ← Real.rpow_add hlog0]
      have h3 : |Cs m k| * Real.log p.N ^ (|Cs m k| + Cg') ≤ Cst * Real.log p.N ^ Cst :=
        mul_le_mul (by linarith [hCsle m hm1 k hkM0, abs_nonneg (Cs m k)])
          (Real.rpow_le_rpow_of_exponent_le hlog (hCsle m hm1 k hkM0))
          (Real.rpow_nonneg hlog0.le _) (by linarith)
      have h0 : 0 ≤ |Cs m k| * Real.log p.N ^ |Cs m k| :=
        mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hlog0.le _)
      calc Cs m k * Real.log p.N ^ Cs m k * B.sigma κ ≤
            (|Cs m k| * Real.log p.N ^ |Cs m k|) * Real.log p.N ^ Cg' :=
            mul_le_mul h1 hσG hσ h0
        _ = |Cs m k| * Real.log p.N ^ (|Cs m k| + Cg') := h2
        _ ≤ Cst * Real.log p.N ^ Cst := h3
    have h0 : 0 ≤ R.growth s * p.thetaSeed * p.N ^ (-(p.β * ((k : ℝ) - 1))) *
        Layer.lamPow p m * p.N ^
        (-(2 * p.β)) := by
      have := hlamm0 m; have : 0 ≤ p.N ^ (-(p.β * ((k : ℝ) - 1))) :=
        Real.rpow_nonneg hNpos.le _; positivity
    unfold envScale
    rw [hSdef]
    calc Cs m k * Real.log p.N ^ Cs m k * B.sigma κ *
          (R.growth s * p.thetaSeed * p.N ^ (-(p.β * ((k : ℝ) - 1)))) *
          Layer.lamPow p m * p.N ^ (-(2 * p.β))
        = (Cs m k * Real.log p.N ^ Cs m k * B.sigma κ) *
          (R.growth s * p.thetaSeed * p.N ^ (-(p.β * ((k : ℝ) - 1))) *
          Layer.lamPow p m * p.N ^ (-(2 * p.β))) := by ring
      _ ≤ (Cst * Real.log p.N ^ Cst) * (R.growth s * p.thetaSeed * p.N ^ (-(p.β * ((k : ℝ) - 1))) *
          Layer.lamPow p m *
          p.N ^ (-(2 * p.β))) := mul_le_mul_of_nonneg_right hkey h0
      _ = _ := by ring
  have hSθ : ∀ s ∈ Icc B.tIn B.τ, ∀ v : List (Fin 2), v.length ≤ mt₁ →
      |iteratedPartialDeriv v ((Layer.Pres2.neg (Ftilde Pr p R Nprev k)).th.coef l q s) 0| ≤
          R.growth s * S v.length := by
    intro s hs v hv
    have hsb := (hCs v.length k hk p hpβ hNs R K Nprev hH hA (by omega) s hs l q).1
    have h := duhamelStep_ring_margin_s_for_3_auxCoef
        (Layer.Pres2.neg (Ftilde Pr p R Nprev k)).th l q
        s v.length hsb v le_rfl 0
    exact h.trans (max_le (hsrcPt s hs v.length hv) (mul_nonneg (hH.growth_pos s hs).le (hS0 _)))
  have hSω : ∀ s ∈ Icc B.tIn B.τ, ∀ v : List (Fin 2), v.length ≤ mt₁ →
      |iteratedPartialDeriv v ((Layer.Pres2.neg (Ftilde Pr p R Nprev k)).om.coef l q s) 0| ≤
        R.growth s * (|B.nu κ p.N * l| * S v.length) := by
    intro s hs v hv
    have hsb := (hCs v.length k hk p hpβ hNs R K Nprev hH hA (by omega) s hs l q).2
    have h := duhamelStep_ring_margin_s_for_3_auxCoef
        (Layer.Pres2.neg (Ftilde Pr p R Nprev k)).om l q
        s v.length hsb v le_rfl 0
    refine h.trans (max_le ?_
        (by have := (hH.growth_pos s hs).le; have := hS0 v.length; positivity))
    have h1 := hsrcPt s hs v.length hv
    have hν : B.nu κ p.N * l ≤ |B.nu κ p.N * l| := le_abs_self _
    have hν0 : 0 ≤ B.nu κ p.N * l := by
      have : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; positivity
      positivity
    have hgS : 0 ≤ R.growth s * S v.length := mul_nonneg (hH.growth_pos s hs).le (hS0 v.length)
    calc B.nu κ p.N * l * (Cs v.length k * Real.log p.N ^ Cs v.length k * B.sigma κ *
        envScale p R k s *
          Layer.lamPow p v.length * p.N ^ (-(2 * p.β)))
        ≤ B.nu κ p.N * l * (R.growth s * S v.length) := mul_le_mul_of_nonneg_left h1 hν0
      _ ≤ |B.nu κ p.N * l| * (R.growth s * S v.length) := mul_le_mul_of_nonneg_right hν hgS
      _ = _ := by ring
  have hσabs : |B.sigma κ| = B.sigma κ := abs_of_nonneg hσ
  have hΘle : L + bbar * |B.sigma κ| + K.P ≤ c' * (L + bbar * B.sigma κ) := by
    rw [hσabs]
    have h2 : 2 * (L + bbar * B.sigma κ) ≤ c' * (L + bbar * B.sigma κ) :=
      mul_le_mul_of_nonneg_right hc'2 hΘ0
    have h3 : 0 ≤ bbar * B.sigma κ := mul_nonneg hbbar hσ
    linarith
  have hΘ1' : 1 ≤ L + bbar * B.sigma κ :=
    le_trans hL1 (le_add_of_nonneg_right (mul_nonneg hbbar hσ))
  have hΘ1 : 1 ≤ c' * (L + bbar * B.sigma κ) := one_le_mul_of_one_le_of_one_le hc'1 hΘ1'
  have haH'0 : ∀ t, 0 ≤ A₀ * max (E t) 0 := fun t ↦ by positivity
  have haHω0 : ∀ t, 0 ≤ (|B.nu κ p.N * l| + p.N) * (A₀ * max (E t) 0) := fun t ↦ by positivity
  have hSω0 : ∀ m, 0 ≤ |B.nu κ p.N * l| * S m := fun m ↦ by have := hS0 m; positivity
  have hNP := nodeRows_nextPiece_ring p R K hH hA hBT hABs ht₁' ht₁τ hbbar hB p.N
      (Layer.Pres2.neg (Ftilde Pr p R Nprev k))
    hthH homH l q mt₁ hc'2 hΛ0 hΘle hΘ1 haH'0 haHω0 hHθ hHω hS0 hSω0 hSθ hSω
  rw [hpiece]
  have hG1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hG0 : 0 ≤ p.gauge Cg := zero_le_one.trans hG1
  have htIn : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hab.le⟩
  have hg1 : R.growth B.tIn = 1 := by
    change (R.Rhat B.tIn B.tIn (e 0)) 0 = 1
    rw [R.prop.init B.tIn htIn]; simp [e]
  have hCR1 : 1 ≤ K.CR' := by
    have h := hH.propagator B.tIn htIn B.tIn htIn le_rfl
    rw [hg1, mul_one, mul_one, R.prop.init B.tIn htIn, ContinuousLinearMap.norm_id] at h
    exact h
  have hCRabs : |K.CR'| ≤ p.gauge Cg := by rw [abs_of_pos (by linarith)]; exact hG.CR'
  have hγ0' : 0 ≤ p.gammaStar := by
    unfold Layer.LayerParams.gammaStar; exact div_nonneg (by norm_num) hG.psi0_pos.le
  have hνG : B.nu κ p.N * l ≠ 0 → p.N ≤ p.gauge Cg * |B.nu κ p.N * l| := by
    intro hl
    have hl1 : (1 : ℝ) ≤ l := by
      have : l ≠ 0 := by rintro rfl; simp at hl
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    have hA1 := hG.Aflat.1
    have hAG := hG.Aflat.2
    have hκG := hG.kappa.2.2
    have hκ0 := hG.kappa.1
    have hsq : (p.gauge Cg)⁻¹ ≤ Real.sqrt (κ / B.Aflat) := by
      have h1 : ((p.gauge Cg) ^ 2)⁻¹ ≤ κ / B.Aflat := by
        rw [le_div_iff₀ (by linarith)]
        calc (p.gauge Cg ^ 2)⁻¹ * B.Aflat ≤
              (p.gauge Cg ^ 2)⁻¹ * p.gauge Cg := mul_le_mul_of_nonneg_left hAG (by positivity)
          _ = (p.gauge Cg)⁻¹ := by field_simp
          _ ≤ κ := hκG
      calc (p.gauge Cg)⁻¹ = Real.sqrt (((p.gauge Cg) ^ 2)⁻¹) := by rw [Real.sqrt_inv,
          Real.sqrt_sq hG0]
        _ ≤ Real.sqrt (κ / B.Aflat) := Real.sqrt_le_sqrt h1
    have hν : p.N * (p.gauge Cg)⁻¹ ≤ B.nu κ p.N := by
      change p.N * (p.gauge Cg)⁻¹ ≤ p.N * Real.sqrt (κ / B.Aflat)
      exact mul_le_mul_of_nonneg_left hsq hNpos.le
    have hν0 : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
    rw [abs_of_nonneg (by positivity)]
    calc p.N = (p.N * (p.gauge Cg)⁻¹) * p.gauge Cg * 1 := by field_simp
      _ ≤ B.nu κ p.N * p.gauge Cg * l := by gcongr
      _ = p.gauge Cg * (B.nu κ p.N * l) := by ring
  have hSm : ∀ (m : ℕ) (t : ℝ), R.growth t * S m =
      Cst * Real.log p.N ^ Cst * (envScale p R k t * p.N ^ (-(2 * p.β))) *
      Layer.lamPow p 1 ^ m := by
    intro m t
    have hlm : Layer.lamPow p m = Layer.lamPow p 1 ^ m := by
      unfold Layer.lamPow; rw [← Real.rpow_mul_natCast hNpos.le]; ring_nf
    rw [hSdef]; unfold envScale; simp only; rw [hlm]; ring
  have hfinal : ∀ (j m : ℕ), m ≤ mt₁ → ∀ t ∈ Icc t₁ B.τ,
      (K.Tera * (|K.CR'| * R.growth t * (2 * p.gammaStar) ^ m *
        (S m + |B.nu κ p.N * l|⁻¹ * (|B.nu κ p.N * l| * S m))) +
          (A₀ * max (E t) 0 + |B.nu κ p.N * l|⁻¹ *
            ((|B.nu κ p.N * l| + p.N) * (A₀ * max (E t) 0))) * Λ ^ m) *
        Layer.rowG c' j * ((4 * ((mt₁ : ℝ) + 1) + 1) * (c' * (L + bbar * B.sigma κ))) ^ j ≤
      (cnext * Real.log p.N ^ cnext * E t) * (cnext * Real.log p.N ^ cnext * Layer.lamPow p 1) ^ m *
        (Layer.rowG cnext j * (cnext * (L + bbar * B.sigma κ)) ^ j) := by
    intro j m _ t ht
    rw [haHeq t ht, hA₀, hΛ]
    exact Layer.nodeRows_piece_aux_final (Cg := Cg)
        (mtop := mtop) hlog rfl hG1 hG.Tera hCRabs hγ0' hG.gammaStar
      (hH.growth_pos t (hera ht)).le (hE0 t ht) le_rfl (hSm m t) (hS0 m) hlam hνG
      hc'1 hCst1 hCgCg' hCg'0 (by linarith)
        (by rw [hcnext]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hmt' hΘ0
  refine ⟨Layer.nodeRows_mono hNP.1 le_rfl le_rfl fun j _ m hm t ht ↦ hfinal j m hm t ht,
    Layer.nodeRows_mono hNP.2 le_rfl le_rfl fun j _ m hm t ht ↦ ?_⟩
  exact mul_le_mul_of_nonneg_left (hfinal j m hm t ht) (abs_nonneg _)

/-- Node rows of the pieces: past a threshold in `N`, after `t₁` every piece `n` has node time rows
of order at most 1 with constant `c (log N) ^ c envScale (n - 1) N ^ (-2β)`, times `|ν l|` for the
vorticity. -/
theorem nodeRows_piece_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, c ≤ Real.log Nthr ∧ ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ) (q : Fin 2) (mt : ℕ), mt ≤
        2 * p.M + 3 + (p.M - n) * (2 * p.M + 2) →
        (Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).th.g l q) (i + 1) mt
            (fun j m t ↦ (c * Real.log p.N ^ c * envScale p R n t) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
          Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).om.g l q) (i + 1) mt
            (fun j m t ↦ |B.nu κ p.N * l| * ((c * Real.log p.N ^ c * envScale p R n t) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
                (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)))) ∧
        (2 ≤ n →
          Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).th.g l q) (i + 1) (min mt 1)
            (fun j m t ↦ (c * Real.log p.N ^ c * (envScale p R (n - 1) t * p.N ^ (-(2 * p.β)))) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
              (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
          Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).om.g l q) (i + 1) (min mt 1)
            (fun j m t ↦ |B.nu κ p.N * l| *
              ((c * Real.log p.N ^ c * (envScale p R (n - 1) t * p.N ^ (-(2 * p.β)))) *
              (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
                (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨2, le_rfl, Real.exp 2, by rw [Real.log_exp], fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  set M₀ : ℕ := Nat.ceil (1 / β ^ 2)
  have hM₀1 : 1 ≤ M₀ := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  obtain ⟨c₁, hc₁, N₁, h⟩ := nodeRows_piece_ring_s_pot_0_aux_all g Pr β Cg hCg M₀ hM₀1
  obtain ⟨c₂, hc₂, N₂, hs⟩ := nodeRows_piece_ring_s_pot_0_aux_strong g Pr β Cg hCg
  set c : ℝ := max c₁ c₂
  have hc2 : 2 ≤ c := hc₁.trans (le_max_left _ _)
  refine ⟨c, hc2, max (max N₁ N₂) (Real.exp c), ?_, ?_⟩
  · have : Real.exp c ≤ max (max N₁ N₂) (Real.exp c) := le_max_right _ _
    calc c = Real.log (Real.exp c) := (Real.log_exp c).symm
      _ ≤ Real.log (max (max N₁ N₂) (Real.exp c)) := Real.log_le_log (Real.exp_pos c) this
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB n hn1 hnM l q mt hmt
  have hN1 : N₁ ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN
  have hN2 : N₂ ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN
  have hM : p.M = M₀ := by
    change Nat.ceil (1 / p.β ^ 2) = M₀
    rw [hpβ]
  have hG := hH.gauge
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hL1 : 1 ≤ L := K.P_one.trans hPL
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hB 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  have hΘ0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have hlam : 0 ≤ Layer.lamPow p 1 := (Layer.lamPow_pos p 1).le
  have henv0 : ∀ k t, t ∈ Icc t₁ B.τ → 0 ≤ envScale p R k t := by
    intro k t ht; unfold envScale
    exact mul_nonneg (mul_nonneg (hH.growth_pos t (hera ht)).le hth.le)
        (Real.rpow_nonneg hNpos.le _)
  constructor
  · have h0 := h p hpβ hN1 R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB (hM ▸ le_rfl) n hn1
        (hM ▸ hnM) l q mt hmt
    refine ⟨Layer.nodeRows_mono h0.1 le_rfl le_rfl fun j _ m _ t ht ↦
        ?_, Layer.nodeRows_mono h0.2 le_rfl le_rfl fun j _ m _ t ht ↦ ?_⟩
    · exact Layer.nodeRows_piece_aux_mono (by linarith) (le_max_left _ _) hlog
          (henv0 n t ht) hlam hΘ0 j m
    · exact mul_le_mul_of_nonneg_left (Layer.nodeRows_piece_aux_mono (by linarith) (le_max_left _ _)
          hlog (henv0 n t ht) hlam hΘ0 j m)
        (abs_nonneg _)
  · intro h2n
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk : 1 ≤ k := by omega
    have h0 := hs p hpβ hN2 R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB k hk hnM l q mt hmt
    have hE0 : ∀ t ∈ Icc t₁ B.τ, 0 ≤ envScale p R k t * p.N ^ (-(2 * p.β)) :=
      fun t ht ↦ mul_nonneg (henv0 k t ht) (Real.rpow_nonneg hNpos.le _)
    simp only [Nat.add_sub_cancel]
    refine ⟨Layer.nodeRows_mono h0.1 le_rfl le_rfl fun j _ m _ t ht ↦
        ?_, Layer.nodeRows_mono h0.2 le_rfl le_rfl fun j _ m _ t ht ↦ ?_⟩
    · exact Layer.nodeRows_piece_aux_mono (by linarith) (le_max_right _ _) hlog
          (hE0 t ht) hlam hΘ0 j m
    · exact mul_le_mul_of_nonneg_left
          (Layer.nodeRows_piece_aux_mono (by linarith) (le_max_right _ _)
          hlog (hE0 t ht) hlam hΘ0 j m)
        (abs_nonneg _)

/-- Time rows of the node jets of the pieces: the `j'`-th time derivatives of the jets of order
`|w|` at the node are at most
`rowG c j' (log N) ^ c (L + b σ) ^ j' envScale (n - 1) λ ^ |w| N ^ (-2β)`, times `ν l` for the
vorticity. -/
theorem timeRows_nodeJets_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ Nthr : ℝ, c ≤ Real.log Nthr ∧ ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ) (q : Fin 2) (w : List (Fin 2)),
        w.length ≤ 2 * p.M + 3 →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        (|iteratedDerivWithin j' (fun s ↦
          iteratedPartialDeriv w ((piece Pr p R Nprev n).th.g l q s) 0) (Icc t₁ B.τ) t| ≤
          Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
            (envScale p R n t * Layer.lamPow p w.length) ∧
        |iteratedDerivWithin j' (fun s ↦
            iteratedPartialDeriv w ((piece Pr p R Nprev n).om.g l q s) 0) (Icc t₁ B.τ) t| ≤
          B.nu κ p.N * l * (Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
            (envScale p R n t * Layer.lamPow p w.length))) ∧
        (2 ≤ n → w.length ≤ 1 →
          |iteratedDerivWithin j' (fun s ↦
              iteratedPartialDeriv w ((piece Pr p R Nprev n).th.g l q s) 0) (Icc t₁ B.τ) t| ≤
            Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
              (envScale p R (n - 1) t * Layer.lamPow p w.length * p.N ^ (-(2 * p.β))) ∧
          |iteratedDerivWithin j' (fun s ↦
              iteratedPartialDeriv w ((piece Pr p R Nprev n).om.g l q s) 0) (Icc t₁ B.τ) t| ≤
            B.nu κ p.N * l * (Layer.rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
              (envScale p R (n - 1) t * Layer.lamPow p w.length * p.N ^ (-(2 * p.β))))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, Real.exp 1, by rw [Real.log_exp], fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  set M₀ : ℕ := Nat.ceil (1 / β ^ 2)
  obtain ⟨c, hc2, Nthr, _, hP⟩ := nodeRows_piece_ring g Pr β Cg hCg
  set k : ℕ := 2 * M₀ + 6 with hk
  set cs : ℝ := c ^ k with hcs
  have hc1 : 1 ≤ c := by linarith
  have hcs1 : 1 ≤ cs := one_le_pow₀ hc1
  refine ⟨cs, hcs1, max Nthr (Real.exp cs), ?_, ?_⟩
  · calc cs = Real.log (Real.exp cs) := (Real.log_exp cs).symm
      _ ≤ Real.log (max Nthr (Real.exp cs)) := Real.log_le_log (Real.exp_pos cs) (le_max_right _ _)
  intro p hpβ hpN κ B R K Nprev hS hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB n hn1 hnM l q w hw j' hj' t ht
  have hG := hS.gauge
  have hpN' : Nthr ≤ p.N := (le_max_left _ _).trans hpN
  have hM : p.M = M₀ := by
    change Nat.ceil (1 / p.β ^ 2) = M₀
    rw [hpβ]
  have hmt : 2 * p.M + 3 ≤ 2 * p.M + 3 + (p.M - n) * (2 * p.M + 2) := Nat.le_add_right _ _
  obtain ⟨⟨hθ, hω⟩, hstrong⟩ :=
    hP p hpβ hpN' R K Nprev hS hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB n hn1 hnM l q (2 * p.M + 3) hmt
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 < Real.log p.N := by linarith
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hthS : 0 < p.thetaSeed := p.thetaSeed_pos
  have henvAll : ∀ n', 0 ≤ envScale p R n' t := fun n' ↦ by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t (hera ht)).1 hthS.le) (Real.rpow_nonneg hNpos.le _)
  have hν0 : 0 ≤ B.nu κ p.N := by
    change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hL1 : 1 ≤ L := K.P_one.trans hBT.planar.P_le
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hB 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  have hΘ0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hlamm : Layer.lamPow p 1 ^ w.length = Layer.lamPow p w.length := by
    unfold Layer.lamPow; rw [← Real.rpow_mul_natCast hNpos.le]; ring_nf
  have hlam0 : 0 ≤ Layer.lamPow p 1 := (Layer.lamPow_pos p 1).le
  have hm : w.length ≤ 2 * M₀ + 3 := by rw [← hM]; exact hw
  have hkey : ∀ E : ℝ, 0 ≤ E →
      (c * Real.log p.N ^ c * E) * (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ w.length *
      (Layer.rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j') ≤
      Layer.rowG cs j' * Real.log p.N ^ cs * (L + bbar * B.sigma κ) ^ j' *
        (E * Layer.lamPow p w.length) := by
    intro E henv
    rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast hlog0.le, ← hlamm]
    have hrow : c * c ^ w.length * c ^ j' * Layer.rowG c j' ≤ Layer.rowG cs j' := by
      unfold Layer.rowG
      rw [hcs, ← pow_mul, ← pow_succ', ← pow_add, ← pow_add]
      refine pow_le_pow_right₀ hc1 ?_
      have h4 : 4 ≤ (j' + 2) ^ 2 := by nlinarith
      have hj : j' ≤ (j' + 2) ^ 2 := by nlinarith
      nlinarith
    have hexp : Real.log p.N ^ c * Real.log p.N ^ (c * (w.length : ℕ)) ≤ Real.log p.N ^ cs := by
      rw [← Real.rpow_add hlog0]
      refine Real.rpow_le_rpow_of_exponent_le hlog ?_
      have hm' : (w.length : ℝ) ≤ 2 * M₀ + 3 := by exact_mod_cast hm
      have hc0 : 0 ≤ c := by linarith
      calc c + c * (w.length : ℝ) = c * (1 + w.length) := by ring
        _ ≤ c * (2 * M₀ + 4) := mul_le_mul_of_nonneg_left (by linarith) hc0
        _ ≤ c ^ k := by
            rw [hk, show 2 * M₀ + 6 = (2 * M₀ + 5) + 1 by omega, pow_succ]
            have h2 : (2 : ℝ) * M₀ + 4 ≤ 2 ^ (2 * M₀ + 5) := by
              have : ((2 * M₀ + 5 : ℕ) : ℝ) ≤ 2 ^ (2 * M₀ + 5) := by
                exact_mod_cast (Nat.lt_two_pow_self).le
              push_cast at this; linarith
            have h3 : (2 : ℝ) ^ (2 * M₀ + 5) ≤ c ^ (2 * M₀ + 5) :=
              pow_le_pow_left₀ (by norm_num) hc2 _
            nlinarith [pow_nonneg hc0 (2 * M₀ + 5)]
        _ = cs := by rw [hcs]
    have h0e : 0 ≤ E * Layer.lamPow p 1 ^ w.length := by positivity
    have hL0 : 0 ≤ Real.log p.N ^ c := Real.rpow_nonneg hlog0.le _
    have hLm : 0 ≤ Real.log p.N ^ (c * (w.length : ℕ)) := Real.rpow_nonneg hlog0.le _
    calc c * Real.log p.N ^ c * E *
          (c ^ w.length * Real.log p.N ^ (c * (w.length : ℕ)) * Layer.lamPow p 1 ^ w.length) *
          (Layer.rowG c j' * (c ^ j' * (L + bbar * B.sigma κ) ^ j'))
        = (c * c ^ w.length * c ^ j' * Layer.rowG c j') *
          (Real.log p.N ^ c * Real.log p.N ^ (c * (w.length : ℕ))) *
          (L + bbar * B.sigma κ) ^ j' * (E * Layer.lamPow p 1 ^ w.length) := by ring
      _ ≤ Layer.rowG cs j' * Real.log p.N ^ cs * (L + bbar * B.sigma κ) ^ j' *
          (E * Layer.lamPow p 1 ^ w.length) := by
          have hrs0 : 0 ≤ Layer.rowG cs j' := by unfold Layer.rowG; positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul hrow hexp (mul_nonneg hL0 hLm) hrs0) (pow_nonneg hΘ0 _)) h0e
  refine ⟨⟨(hθ.2 w hw j' hj' t ht).trans (hkey _ (henvAll n)), (hω.2 w hw j' hj' t ht).trans ?_⟩,
      fun hn2 hw1 ↦ ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hkey _ (henvAll n)) (by positivity)
  · obtain ⟨hθs, hωs⟩ := hstrong hn2
    have hw1' : w.length ≤ min (2 * p.M + 3) 1 := by rw [Nat.min_eq_right (by omega)]; exact hw1
    have hE0 : 0 ≤ envScale p R (n - 1) t * p.N ^ (-(2 * p.β)) :=
      mul_nonneg (henvAll _) (Real.rpow_nonneg hNpos.le _)
    have hk2 := hkey _ hE0
    have hre : envScale p R (n - 1) t * p.N ^ (-(2 * p.β)) * Layer.lamPow p w.length =
        envScale p R (n - 1) t * Layer.lamPow p w.length * p.N ^ (-(2 * p.β)) := by ring
    rw [hre] at hk2
    refine ⟨(hθs.2 w hw1' j' hj' t ht).trans hk2, (hωs.2 w hw1' j' hj' t ht).trans ?_⟩
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hk2 (by positivity)

end Layer
end Ring
end EulerBlowup
