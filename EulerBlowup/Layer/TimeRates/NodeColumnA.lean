/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Layer.Recipe.RowsG5O12.QuadraticSources
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows
import EulerBlowup.Layer.TimeRates.NodePieces

public import EulerBlowup.Layer.TimeRates.NodeColumnA.BeyondFrozen

/-!
# Time rows of the node column, row O14

Helpers for `timeRows_nodeColumn_ring`: row O14 at the node. Unfolded through the planar sum
`Layer.Def46.sumTo`, row O14 of piece `j` has node time rows from those of its factors, at most
`ν l C (log N) ^ C (L + b σ) ^ j' envScale 1 N ^ (-1 + β)`
(`timeRows_nodeColumn_ring_s_unq_2_aux_O14`). The node rows of the packet velocity parts are in
`EulerBlowup.Layer.TimeRates.NodeColumnA.VelocityParts`, and the closed packages of the
beyond-frozen velocity in `EulerBlowup.Layer.TimeRates.NodeColumnA.BeyondFrozen`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer
variable {g : RingGeom}

/-- Row O14 unfolded through the planar sum `Layer.Def46.sumTo`. -/
private theorem timeRows_nodeColumn_ring_s_unq_2_aux_O14pt {g : RingGeom} {κ : ℝ} {M : ℕ}
    {B : NodeBackground g} (R : NodeRecipeKin κ M B) (N : ℝ)
    (Z : ℕ → Layer.Pres2) (j l : ℕ) (q : Fin 2) :
    (Def46r.FtO_bilinear B R N Z j).g l q =
      (Analysis.Pres.Ppos (Analysis.Pres.smulFun (fun t x ↦ -B.PMinvR3 M t x)
        (Layer.presGrad R.X N 0 (Analysis.Pres.mul (Z j).th
          (Analysis.Pres.add (Layer.Def46.sumTo Z (j - 1)).th (Layer.Def46.sumTo Z j).th))))).g l
            q := rfl

/-- The sum of the first `n ≤ j` pieces has at most `2 ^ n` swirl modes. -/
private theorem timeRows_nodeColumn_ring_s_unq_2_aux_Lsum {g : RingGeom} (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (j : ℕ) :
    ∀ n, n ≤ j → (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) n).th.L ≤ 2 ^ n
  | 0, _ => Nat.zero_le _
  | n + 1, hn => by
      have ih := timeRows_nodeColumn_ring_s_unq_2_aux_Lsum Pr p R Nprev j n (by omega)
      have hp : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
      have hZ : pieceFam Pr p R Nprev j (n + 1) = piece Pr p R Nprev (n + 1) :=
        (pjw_s_pot_6_auxdStable Pr p R Nprev j (n + 1)).1 hn
      change max (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) n).th.L
          ((pieceFam Pr p R Nprev j (n + 1)).th.L) ≤ 2 ^ (n + 1)
      rw [hZ]
      exact max_le (ih.trans hp) (piece_bands_ring Pr p R Nprev (n + 1) (by omega)).1

/-- Node time rows of row O14 of piece `j` from those of its factors. -/
private theorem timeRows_nodeColumn_ring_s_unq_2_aux_O14rows (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ c₁ : ℝ, 2 ≤ c₁ ∧ ∃ c : ℝ, c₁ ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (j : ℕ), 1 ≤ j → j ≤ p.M → ∀ (l : ℕ) (q : Fin 2),
        Layer.NodeTimeRows (Icc t₁ B.τ)
          ((Def46r.FtO_bilinear B R p.N (pieceFam Pr p R Nprev j) j).g l q) i 0
          (fun jj m t ↦
            (3 * c ^ 6 * ((9 * c ^ 12 * ((7 * g.r₀ / 8)⁻¹) ^ 3) *
              ((2 * (((pieceFam Pr p R Nprev j j).th.L : ℝ) + 1) *
              (((Analysis.Pres.add (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) j).th).L : ℝ) + 1) *
              (3 * c₁ ^ 6 * ((c₁ * Real.log p.N ^ c₁ * |envScale p R 1 t|) *
                ((2 * (p.M : ℝ) + 1) * (c₁ * Real.log p.N ^ c₁ * |envScale p R 1 t|))))) * (2 *
                (c₁ * Real.log p.N ^ c₁ * Layer.lamPow p 1) + 3 * c ^ 6 * p.N * l * ‖R.xiN t‖)))) *
            (2 * (2 * (2 * (c₁ * Real.log p.N ^ c₁ * Layer.lamPow p 1) + 2 * p.gauge Cg ^ 2 * K.P) +
              8 * (36 * c ^ 12 * max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹) * 4 ^ p.M *
                K.P))) ^ m * (Layer.rowG c jj *
              ((c₁ * (L + bbar * B.sigma κ) + (L + K.P ^ 2) +
                3 * c ^ 6 * (max 1 ((g.r₀ + g.R₀ / 2 + 2) * (7 * g.r₀ / 8)⁻¹) +
                  ((7 * g.r₀ / 8)⁻¹) ^ 3 + 1) * K.P * max L 1) +
              3 * c ^ 6 * max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹) * max L 1) ^
              jj)) := by
  obtain ⟨c₁, hc₁, N₁, -, hP⟩ := nodeRows_piece_ring g Pr β Cg hCg
  obtain ⟨c₂, hc₂, N₂, hX⟩ := nodeRows_dX_recipe_split_ring g β Cg
  obtain ⟨cg, hcg⟩ : ∃ x : ℝ, x = max 1 ((g.r₀ + g.R₀ / 2 + 2) * (7 * g.r₀ / 8)⁻¹) +
      ((7 * g.r₀ / 8)⁻¹) ^ 3 + 1 := ⟨_, rfl⟩
  have hr0 := g.r₀_pos
  have hcg1 : 1 ≤ cg := by cas
  obtain ⟨c, hc⟩ : ∃ x : ℝ, x = 10 ^ 6 * (max c₁ c₂) ^ 40 * cg ^ 4 := ⟨_, rfl⟩
  have hc12 : 2 ≤ max c₁ c₂ := hc₁.trans (le_max_left _ _)
  have hcc₁ : c₁ ≤ c := by
    rw [hc]
    have h1 : c₁ ≤ max c₁ c₂ := le_max_left _ _
    have h2 : max c₁ c₂ ≤ (max c₁ c₂) ^ 40 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : (1 : ℝ) ≤ cg ^ 4 := one_le_pow₀ hcg1
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ max c₁ c₂ by linarith) 40]
  have hcc₂ : c₂ ≤ c := by
    rw [hc]
    have h1 : c₂ ≤ max c₁ c₂ := le_max_right _ _
    have h2 : max c₁ c₂ ≤ (max c₁ c₂) ^ 40 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : (1 : ℝ) ≤ cg ^ 4 := one_le_pow₀ hcg1
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ max c₁ c₂ by linarith) 40]
  have hc2 : 2 ≤ c := hc₁.trans hcc₁
  refine ⟨c₁, hc₁, c, hcc₁, max (max N₁ N₂) (Real.exp 1), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hbrows j hj hjM l q
  have hN₁ : N₁ ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hpN
  have hN₂ : N₂ ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hpN
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar0 : 0 ≤ bbar := by
    have h := hbrows 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hwf := hH.wf
  have hNp0 : 0 < Nprev := lt_of_lt_of_le one_pos hG.Nprev.1
  have ht₁a : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp0]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁a
  have hG1 : 1 ≤ p.gauge Cg := by unfold Layer.LayerParams.gauge; exact Real.one_le_rpow hlog1 hCg
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 := Xt_le_gauge_ring g Cg p R K Nprev hH
  have hMX1 : 1 ≤ p.gauge Cg ^ 2 := one_le_pow₀ hG1
  have hlam0 : 0 ≤ Layer.lamPow p 1 := by unfold Layer.lamPow; positivity
  have hrow₁ : ∀ j, Layer.rowG c₁ j ≤ Layer.rowG c j :=
    fun j ↦ Layer.timeRows_solOp_aux_rowG_mono (by linarith) hcc₁ j
  have hrow₂ : ∀ j, Layer.rowG c₂ j ≤ Layer.rowG c j :=
    fun j ↦ Layer.timeRows_solOp_aux_rowG_mono (by linarith) hcc₂ j
  obtain ⟨a₁, ha₁⟩ : ∃ f : ℝ → ℝ, f = fun t ↦ c₁ * Real.log p.N ^ c₁ * |envScale p R 1 t| :=
    ⟨_, rfl⟩
  obtain ⟨Λ₁, hΛ₁⟩ : ∃ x : ℝ, x = c₁ * Real.log p.N ^ c₁ * Layer.lamPow p 1 := ⟨_, rfl⟩
  obtain ⟨R₁, hR₁⟩ : ∃ x : ℝ, x = c₁ * (L + bbar * B.sigma κ) := ⟨_, rfl⟩
  have ha₁0 : ∀ t, 0 ≤ a₁ t := fun t ↦ by rw [ha₁]; positivity
  have hΛ₁0 : 0 ≤ Λ₁ := by rw [hΛ₁]; positivity
  have hR₁0 : 0 ≤ R₁ := by rw [hR₁]; positivity
  have hmt1 : ∀ n, (1 : ℕ) ≤ 2 * p.M + 3 + (p.M - n) * (2 * p.M + 2) := fun n ↦ by omega
  have hPc : ∀ n, 1 ≤ n → n ≤ p.M → ∀ (l' : ℕ) (q' : Fin 2),
      Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).th.g l' q') (i + 1) 1
        (fun jj m t ↦ a₁ t * Λ₁ ^ m * (Layer.rowG c₁ jj * R₁ ^ jj)) := by
    intro n hn1 hnM l' q'
    have h :=
      ((hP p hpβ hN₁ R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hbrows n hn1
          hnM l' q' 1 (hmt1 n)).1).1
    refine Layer.nodeRows_mono h le_rfl le_rfl fun jj _ m _ t ht ↦ ?_
    rw [ha₁, hΛ₁, hR₁]
    obtain ⟨_, henle⟩ := envScale_le_envScale_one_ring p R t (hA t (hera ht)).1 hN1 n hn1
    have hle : envScale p R n t ≤ |envScale p R 1 t| := henle.trans (le_abs_self _)
    have h0 : 0 ≤ (c₁ * Real.log p.N ^ c₁ * Layer.lamPow p 1) ^ m *
        (Layer.rowG c₁ jj * (c₁ * (L + bbar * B.sigma κ)) ^ jj) := by
      unfold Layer.rowG; positivity
    have h1 : 0 ≤ c₁ * Real.log p.N ^ c₁ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hle h1]
  have hZ : ∀ (n : ℕ) (l' : ℕ) (q' : Fin 2),
      Layer.NodeTimeRows (Icc t₁ B.τ) ((pieceFam Pr p R Nprev j (n + 1)).th.g l' q') (i + 1) 1
        (fun jj m t ↦ a₁ t * Λ₁ ^ m * (Layer.rowG c₁ jj * R₁ ^ jj)) := by
    intro n l' q'
    rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · rw [(pjw_s_pot_6_auxdStable Pr p R Nprev j (n + 1)).2 hlt]
      refine Layer.nodeRows_mono (Layer.nodeRows_sum_aux_zero (Icc t₁ B.τ) (i + 1) 1) le_rfl le_rfl
          fun jj _ m _ t _ ↦ ?_
      show (0 : ℝ) ≤ _
      have := ha₁0 t; unfold Layer.rowG; positivity
    · rw [(pjw_s_pot_6_auxdStable Pr p R Nprev j (n + 1)).1 hge]
      exact hPc (n + 1) (by omega) (by omega) l' q'
  have hS : ∀ n, n ≤ j → ∀ (l' : ℕ) (q' : Fin 2),
      Layer.NodeTimeRows (Icc t₁ B.τ)
        ((Layer.Def46.sumTo (pieceFam Pr p R Nprev j) n).th.g l' q') (i + 1) 1
        (fun jj m t ↦ (n * a₁ t) * Λ₁ ^ m * (Layer.rowG c₁ jj * R₁ ^ jj)) := by
    intro n _ l' q'
    have h := Layer.nodeRows_pres2Sum_th ht₁τ (fun i0 ↦ pieceFam Pr p R Nprev j (i0 + 1)) l' q'
        (fun i0 ↦ hZ i0 l' q') n
    refine Layer.nodeRows_mono h le_rfl le_rfl fun jj _ m _ t _ ↦ le_of_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  obtain ⟨aQ, haQ⟩ : ∃ f : ℝ → ℝ, f = fun t ↦ (2 * (p.M : ℝ) + 1) * a₁ t := ⟨_, rfl⟩
  have haQ0 : ∀ t, 0 ≤ aQ t := fun t ↦ by rw [haQ]; have := ha₁0 t; positivity
  have hQ : ∀ (l' : ℕ) (q' : Fin 2),
      Layer.NodeTimeRows (Icc t₁ B.τ)
        ((Analysis.Pres.add (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) j).th).g l' q')
        (i + 1) 1 (fun jj m t ↦ aQ t * Λ₁ ^ m * (Layer.rowG c₁ jj * R₁ ^ jj)) := by
    intro l' q'
    have h := Layer.nodeRows_presAdd ht₁τ _ _ l' q' (hS (j - 1) (by omega) l' q')
        (hS j le_rfl l' q')
    refine Layer.nodeRows_mono h le_rfl le_rfl fun jj _ m _ t _ ↦ ?_
    rw [haQ]
    have h0 : 0 ≤ a₁ t * (Λ₁ ^ m * (Layer.rowG c₁ jj * R₁ ^ jj)) := by
      have := ha₁0 t; unfold Layer.rowG; positivity
    have hj1 : ((j - 1 : ℕ) : ℝ) ≤ p.M := by exact_mod_cast (show j - 1 ≤ p.M by omega)
    have hj2 : ((j : ℕ) : ℝ) ≤ p.M := by exact_mod_cast hjM
    nlinarith
  have hZj : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j :=
    (pjw_s_pot_6_auxdStable Pr p R Nprev j j).1 le_rfl
  have hPj : ∀ (l₁ : ℕ) (q₁ : Fin 2),
      Layer.NodeTimeRows (Icc t₁ B.τ) ((pieceFam Pr p R Nprev j j).th.g l₁ q₁) (i + 1) 1
      (fun jj m t ↦ a₁ t * Λ₁ ^ m * (Layer.rowG c₁ jj * R₁ ^ jj)) := by grind
  have hPQ := fun s' : Fin 2 ↦ Layer.nodeRows_presMul ht₁τ hc₁ (pieceFam Pr p R Nprev j j).th
    (Analysis.Pres.add (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
      (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) j).th) l s'
    (jm := i + 1) (mt := 1) ha₁0 haQ0 hΛ₁0 le_rfl hΛ₁0 le_rfl hR₁0 le_rfl hR₁0 le_rfl hPj hQ
  obtain ⟨-, -, -, -, hdX⟩ :=
    hX p hpβ hN₂ R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hbrows (p.gauge Cg ^ 2) hMX hMX1
  obtain ⟨aX, haX⟩ : ∃ f : ℝ → ℝ, f = fun t ↦ ‖R.xiN t‖ := ⟨_, rfl⟩
  obtain ⟨Λ₂, hΛ₂⟩ : ∃ x : ℝ, x = 2 * p.gauge Cg ^ 2 * K.P := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ x : ℝ, x = L + K.P ^ 2 := ⟨_, rfl⟩
  have haX0 : ∀ t, 0 ≤ aX t := fun t ↦ by rw [haX]; positivity
  have hΛ₂0 : 0 ≤ Λ₂ := by rw [hΛ₂]; positivity
  have hR₂0 : 0 ≤ R₂ := by rw [hR₂]; positivity
  obtain ⟨Λ, hΛ⟩ : ∃ x : ℝ, x = 2 * Λ₁ + Λ₂ := ⟨_, rfl⟩
  obtain ⟨Rr, hRr⟩ : ∃ x : ℝ, x = R₁ + R₂ + 3 * c ^ 6 * cg * K.P * max L 1 := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have hcgP : 0 ≤ 3 * c ^ 6 * cg * K.P * max L 1 := by positivity
  have hRr0 : 0 ≤ Rr := by rw [hRr]; linarith
  have hX0 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd 0 (R.X t) x) (i + 1) 0
      (fun jj m t ↦ aX t * Λ₂ ^ m * (Layer.rowG c jj * R₂ ^ jj)) := by
    refine Layer.nodeRows_mono (hdX 0 0) le_rfl le_rfl fun jj _ m _ t _ ↦ ?_
    rw [haX, hΛ₂, hR₂]
    have h0 : 0 ≤ ‖R.xiN t‖ * (2 * p.gauge Cg ^ 2 * K.P) ^ m := by positivity
    have h1 : 0 ≤ (L + K.P ^ 2) ^ jj := by positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hrow₂ jj) h1) h0
  obtain ⟨aPQ, haPQ⟩ : ∃ f : ℝ → ℝ, f = fun t ↦
      2 * (((pieceFam Pr p R Nprev j j).th.L : ℝ) + 1) *
        (((Analysis.Pres.add (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) j).th).L : ℝ) + 1) *
        (3 * c₁ ^ 6 * (a₁ t * aQ t)) := ⟨_, rfl⟩
  have haPQ0 : ∀ t, 0 ≤ aPQ t := fun t ↦ by rw [haPQ]; have := ha₁0 t; have := haQ0 t; positivity
  have hPQc : ∀ s' : Fin 2, Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Analysis.Pres.mul (pieceFam Pr p R Nprev j j).th
        (Analysis.Pres.add (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) j).th)).g l s')
      (i + 1) (0 + 1) (fun jj m t ↦ aPQ t * (2 * Λ₁) ^ m * (Layer.rowG c jj * R₁ ^ jj)) := by
    intro s'
    refine Layer.nodeRows_mono (hPQ s') le_rfl le_rfl fun jj _ m _ t _ ↦ ?_
    rw [haPQ]
    have h0 : 0 ≤ 2 * (((pieceFam Pr p R Nprev j j).th.L : ℝ) + 1) *
        (((Analysis.Pres.add (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) j).th).L : ℝ) + 1) *
        (3 * c₁ ^ 6 * (a₁ t * aQ t)) * (2 * Λ₁) ^ m := by have := ha₁0 t; have := haQ0 t; positivity
    have h1 : 0 ≤ R₁ ^ jj := pow_nonneg hR₁0 _
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hrow₁ jj) h1) h0
  have hΛ1' : 0 ≤ 2 * Λ₁ := by positivity
  have hΛ1Λ : 2 * Λ₁ ≤ Λ := by rw [hΛ]; linarith
  have hΛ2Λ : Λ₂ ≤ Λ := by rw [hΛ]; linarith
  have hR1R : R₁ ≤ Rr := by rw [hRr]; linarith
  have hR2R : R₂ ≤ Rr := by rw [hRr]; linarith
  have hGrad : Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Layer.presGrad R.X p.N 0 (Analysis.Pres.mul (pieceFam Pr p R Nprev j j).th
        (Analysis.Pres.add (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) j).th))).g l q)
      (i + 1) 0 (fun jj m t ↦ (aPQ t * (2 * Λ₁ + 3 * c ^ 6 * p.N * l * aX t)) * (2 * Λ) ^ m *
        (Layer.rowG c jj * Rr ^ jj)) :=
    Layer.nodeRows_presGrad ht₁τ hc2 R.X hNpos.le 0 _ l q haPQ0 haX0 hΛ1' hΛ1Λ hΛ₂0
      hΛ2Λ hR₁0 hR1R hR₂0
      hR2R (hPQc 0) (hPQc 1) hX0
  have hPM := (trow_O11_s_cyl_2_aux_n_PMfamRows hBT hwf hc2 0).1
  have hPMw : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ -B.PMinvR3 p.M t x) i 0
      (fun jj m _ ↦ (9 * c ^ 12 * ((7 * g.r₀ / 8)⁻¹) ^ 3) * (8 * (36 * c ^ 12 *
        max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹) * 4 ^ p.M * K.P)) ^ m *
        (Layer.rowG c jj * (3 * c ^ 6 *
          max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹) * max L 1) ^ jj)) :=
    Layer.nodeRows_sum_aux_neg ht₁τ (Layer.nodeRows_restrict ht₁τ ht₁a le_rfl hPM)
  obtain ⟨aW, haW⟩ : ∃ x : ℝ, x = 9 * c ^ 12 * ((7 * g.r₀ / 8)⁻¹) ^ 3 := ⟨_, rfl⟩
  obtain ⟨ΛW, hΛW⟩ : ∃ x : ℝ, x =
      8 * (36 * c ^ 12 * max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹) * 4 ^ p.M * K.P) :=
    ⟨_, rfl⟩
  obtain ⟨RW, hRW⟩ : ∃ x : ℝ, x =
      3 * c ^ 6 * max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹) * max L 1 := ⟨_, rfl⟩
  have haW0 : 0 ≤ aW := by rw [haW]; positivity
  have hΛW0 : 0 ≤ ΛW := by rw [hΛW]; positivity
  have hRW0 : 0 ≤ RW := by rw [hRW]; positivity
  have hPMw' : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ -B.PMinvR3 p.M t x) i 0
      (fun jj m _ ↦ aW * ΛW ^ m * (Layer.rowG c jj * RW ^ jj)) := by
    rw [haW, hΛW, hRW]; exact hPMw
  obtain ⟨ΛT, hΛT⟩ : ∃ x : ℝ, x = 2 * Λ + ΛW := ⟨_, rfl⟩
  obtain ⟨RT, hRT⟩ : ∃ x : ℝ, x = Rr + RW := ⟨_, rfl⟩
  have hGrad' : Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Layer.presGrad R.X p.N 0 (Analysis.Pres.mul (pieceFam Pr p R Nprev j j).th
        (Analysis.Pres.add (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) j).th))).g l q)
      i 0 (fun jj m t ↦ (aPQ t * (2 * Λ₁ + 3 * c ^ 6 * p.N * l * aX t)) * (2 * Λ) ^ m *
        (Layer.rowG c jj * Rr ^ jj)) :=
    Layer.nodeRows_mono hGrad (Nat.le_succ i) le_rfl fun _ _ _ _ _ _ ↦ le_rfl
  have haG0 : ∀ t, 0 ≤ aPQ t * (2 * Λ₁ + 3 * c ^ 6 * p.N * l * aX t) := fun t ↦ by
    have := haPQ0 t; have := haX0 t; positivity
  have h2Λ0 : 0 ≤ 2 * Λ := by positivity
  have hΛWT : ΛW ≤ ΛT := by rw [hΛT]; linarith
  have hΛΛT : 2 * Λ ≤ ΛT := by rw [hΛT]; linarith
  have hRWT : RW ≤ RT := by rw [hRT]; linarith
  have hRrT : Rr ≤ RT := by rw [hRT]; linarith
  have hW := Layer.nodeRows_smulFun ht₁τ hc2 (fun t x ↦ -B.PMinvR3 p.M t x) _ l q (jm := i)
      (mt := 0)
    (fun _ ↦ haW0) haG0 hΛW0 hΛWT h2Λ0 hΛΛT hRW0 hRWT hRr0 hRrT hPMw' hGrad'
  have hPos := Layer.nodeRows_Ppos _ l q hW
  have hfin : Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Def46r.FtO_bilinear B R p.N (pieceFam Pr p R Nprev j) j).g l q) i 0
      (fun jj m t ↦ (3 * c ^ 6 * (aW * (aPQ t * (2 * Λ₁ + 3 * c ^ 6 * p.N * l * aX t)))) *
        (2 * ΛT) ^ m *
        (Layer.rowG c jj * RT ^ jj)) := by
    rw [timeRows_nodeColumn_ring_s_unq_2_aux_O14pt]; exact hPos
  rw [hΛT, hΛ, hΛW, hΛ₂, hΛ₁, haW, haPQ, haQ, ha₁, haX, hRT, hRr, hRW, hR₁, hR₂, hcg] at hfin
  beta_reduce at hfin
  exact hfin

/-- Time rows at the node of row O14 of piece `j`:
`ν l C (log N) ^ C (L + b σ) ^ j' envScale 1 N ^ (-1 + β)`. -/
theorem timeRows_nodeColumn_ring_s_unq_2_aux_O14 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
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
        ContDiffOn ℝ ∞ (fun s ↦ (Def46r.FtO_bilinear B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0)
          (Icc t₁ B.τ) ∧
        ∀ j' ≤ i, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (fun s ↦
            (Def46r.FtO_bilinear B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ B.τ) t| ≤
          B.nu κ p.N * l *
            (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' *
              envScale p R 1 t * p.N ^ (-1 + p.β)) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨m0β, hm0β⟩ : ∃ n : ℕ, n = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ n : ℕ, n = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁, c, hcc₁, N₀, hRows⟩ := timeRows_nodeColumn_ring_s_unq_2_aux_O14rows g Pr β Cg hCg
  obtain ⟨cg, hcg⟩ : ∃ x : ℝ, x = max 1 ((g.r₀ + g.R₀ / 2 + 2) * (7 * g.r₀ / 8)⁻¹) +
      ((7 * g.r₀ / 8)⁻¹) ^ 3 + 1 := ⟨_, rfl⟩
  have hr0 := g.r₀_pos
  have hcg1 : 1 ≤ cg := by cas
  have hc0 : 0 ≤ c := by linarith
  have hc1 : 1 ≤ c := by linarith
  have hc₁0 : 0 ≤ c₁ := by linarith
  have hcg0 : 0 ≤ cg := by linarith
  obtain ⟨D, hD⟩ : ∃ x : ℝ, x = 2 * ((c₁ + 1 + 6 * c ^ 6 * cg) * 2) := ⟨_, rfl⟩
  obtain ⟨Q0, hQ0⟩ : ∃ x : ℝ, x = 2 * ((2 : ℝ) ^ Mβ + 1) * ((2 : ℝ) ^ (Mβ + 1) + 1) * (3 * c₁ ^ 6) *
      (c₁ * c₁ * (2 * (Mβ : ℝ) + 1)) := ⟨_, rfl⟩
  obtain ⟨A₀, hA₀⟩ : ∃ x : ℝ, x = 3 * c ^ 6 * (9 * c ^ 12 * cg) * Q0 * (2 * c₁ + 3 * c ^ 6) * 32 *
      Layer.rowG c m0β * D ^ m0β + 1 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hD]; nlinarith [hcg0, hc0, pow_nonneg hc0 6]
  have hrowGm : 0 ≤ Layer.rowG c m0β := by unfold Layer.rowG; exact pow_nonneg hc0 _
  have hDm : (0 : ℝ) ≤ D ^ m0β := pow_nonneg (by linarith) _
  have hQ00 : 0 ≤ Q0 := by cas
  have hA₀1 : 1 ≤ A₀ := by cas
  refine ⟨A₀ + 2 * c₁ + c + 2 * Cg * m0β + 3 * Cg + 1,
      by linarith [hc0, show (0 : ℝ) ≤ 2 * Cg * m0β by positivity],
    max N₀ (Real.exp 1), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT him0 _ t₁ bbar ht₁ ht₁τ hbrows j hj hjM l q
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hN₀ : N₀ ≤ p.N := le_trans (le_max_left _ _) hpN
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := by linarith
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar0 : 0 ≤ bbar := by
    have h := hbrows 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hNp0 : 0 < Nprev := lt_of_lt_of_le one_pos hG.Nprev.1
  have ht₁a : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp0]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁a
  have hlam0 : 0 ≤ Layer.lamPow p 1 := by unfold Layer.lamPow; positivity
  have hZj : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j :=
    (pjw_s_pot_6_auxdStable Pr p R Nprev j j).1 le_rfl
  obtain ⟨a₁, ha₁⟩ : ∃ f : ℝ → ℝ, f = fun t ↦ c₁ * Real.log p.N ^ c₁ * |envScale p R 1 t| :=
    ⟨_, rfl⟩
  obtain ⟨aQ, haQ⟩ : ∃ f : ℝ → ℝ, f = fun t ↦ (2 * (p.M : ℝ) + 1) * a₁ t := ⟨_, rfl⟩
  obtain ⟨aPQ, haPQ⟩ : ∃ f : ℝ → ℝ, f = fun t ↦
      2 * (((pieceFam Pr p R Nprev j j).th.L : ℝ) + 1) *
        (((Analysis.Pres.add (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) j).th).L : ℝ) + 1) *
        (3 * c₁ ^ 6 * (a₁ t * aQ t)) := ⟨_, rfl⟩
  obtain ⟨Λ₁, hΛ₁⟩ : ∃ x : ℝ, x = c₁ * Real.log p.N ^ c₁ * Layer.lamPow p 1 := ⟨_, rfl⟩
  obtain ⟨aX, haX⟩ : ∃ f : ℝ → ℝ, f = fun t ↦ ‖R.xiN t‖ := ⟨_, rfl⟩
  obtain ⟨aW, haW⟩ : ∃ x : ℝ, x = 9 * c ^ 12 * ((7 * g.r₀ / 8)⁻¹) ^ 3 := ⟨_, rfl⟩
  obtain ⟨RT, hRT⟩ : ∃ x : ℝ, x =
      (c₁ * (L + bbar * B.sigma κ) + (L + K.P ^ 2) + 3 * c ^ 6 * cg * K.P * max L 1) +
      3 * c ^ 6 * max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹) * max L 1 := ⟨_, rfl⟩
  have ha₁0 : ∀ t, 0 ≤ a₁ t := fun t ↦ by rw [ha₁]; positivity
  have haQ0 : ∀ t, 0 ≤ aQ t := fun t ↦ by rw [haQ]; have := ha₁0 t; positivity
  have haPQ0 : ∀ t, 0 ≤ aPQ t := fun t ↦ by rw [haPQ]; have := ha₁0 t; have := haQ0 t; positivity
  have hΛ₁0 : 0 ≤ Λ₁ := by rw [hΛ₁]; positivity
  have haX0 : ∀ t, 0 ≤ aX t := fun t ↦ by rw [haX]; positivity
  have haW0 : 0 ≤ aW := by rw [haW]; positivity
  have hRT0 : 0 ≤ RT := by cas
  have hfin := hRows p hpβ hN₀ R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hbrows j hj hjM l q
  rw [← hcg] at hfin
  have hsm : ContDiffOn ℝ ∞ (fun s ↦
      (Def46r.FtO_bilinear B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ B.τ) := by
    have h := Layer.nodeRows_smooth ht₁τ hfin []
    simpa [iteratedPartialDeriv_word] using h
  refine ⟨hsm, fun j' hj' t ht ↦ ?_⟩
  have hrow := hfin.2 [] (by simp) j' hj' t ht
  have hLP : ((pieceFam Pr p R Nprev j j).th.L : ℝ) ≤ (2 : ℝ) ^ Mβ := by
    rw [hZj]
    have h1 := (piece_bands_ring Pr p R Nprev j hj).1
    have hM : p.M = Mβ := by simp [Layer.LayerParams.M, hMβ, hpβ]
    have h2 : (2 : ℕ) ^ j ≤ 2 ^ Mβ := Nat.pow_le_pow_right (by norm_num) (hM ▸ hjM)
    exact_mod_cast h1.trans h2
  have hLQ :
      (((Analysis.Pres.add (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
        (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) j).th).L : ℝ)) ≤ (2 : ℝ) ^ (Mβ + 1) := by
    have hM : p.M = Mβ := by simp [Layer.LayerParams.M, hMβ, hpβ]
    have h1 := timeRows_nodeColumn_ring_s_unq_2_aux_Lsum Pr p R Nprev j (j - 1) (by omega)
    have h2 := timeRows_nodeColumn_ring_s_unq_2_aux_Lsum Pr p R Nprev j j le_rfl
    have h3 : (2 : ℕ) ^ (j - 1) ≤ 2 ^ (Mβ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : (2 : ℕ) ^ j ≤ 2 ^ (Mβ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    change ((max (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).th.L
        (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) j).th.L : ℕ) : ℝ) ≤ 2 ^ (Mβ + 1)
    exact_mod_cast max_le (h1.trans h3) (h2.trans h4)
  clear hsm hRows
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    have hz : (fun s ↦ (Def46r.FtO_bilinear B R p.N (pieceFam Pr p R Nprev j) j).g 0 q s 0) =
        fun _ ↦ 0 := by
      rfl
    rw [hz, iteratedDerivWithin_const]; simp
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
  have hgr : 0 ≤ R.growth t := (hA t (hera ht)).1
  have hes0 : 0 ≤ envScale p R 1 t :=
    (envScale_le_envScale_one_ring p R t hgr hN1 1 le_rfl).1
  have hes : envScale p R 1 t = R.growth t * p.thetaSeed := by unfold envScale; simp
  have habs : |envScale p R 1 t| = envScale p R 1 t := abs_of_nonneg hes0
  have hξG : ‖R.xiN t‖ ≤ p.gauge Cg := by
    have h1 := (hH.stretch t (hera ht)).2
    have h2 : (6.5 : ℝ) / p.psi0 ≤ 10 / p.psi0 :=
      div_le_div_of_nonneg_right (by norm_num) hG.psi0_pos.le
    exact h1.trans (h2.trans hG.gammaStar)
  have hlamN : Layer.lamPow p 1 ≤ p.N := by
    unfold Layer.lamPow
    have := Real.rpow_le_rpow_of_exponent_le hN1 (show 2 * p.β * ((1 : ℕ):ℝ) ≤
        1 by push_cast; linarith [p.β_le])
    rwa [Real.rpow_one] at this
  have hPg : K.P ≤ Real.log p.N ^ Cg := hG.P
  have hgauge : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hm0 : p.m0 = m0β := by simp [Layer.LayerParams.m0, hm0β, hpβ]
  have hj'm : j' ≤ m0β := hm0 ▸ (hj'.trans him0)
  have hν : p.N ≤ B.nu κ p.N * p.gauge Cg := by
    obtain ⟨hk0, _, hk2⟩ := hG.kappa
    obtain ⟨hA1, hAg⟩ := hG.Aflat
    have hg0 : 0 < p.gauge Cg := by linarith
    have hA0 : 0 < B.Aflat := by linarith
    have hνe : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
    rw [hνe]
    have hsq : 1 ≤ Real.sqrt (κ / B.Aflat) * p.gauge Cg := by
      have h1 : (p.gauge Cg)⁻¹ * (p.gauge Cg)⁻¹ ≤ κ / B.Aflat := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hk2 (inv_anti₀ hA0 hAg) (inv_nonneg.2 hg0.le) hk0.le
      have h2 : Real.sqrt ((p.gauge Cg)⁻¹ * (p.gauge Cg)⁻¹) ≤ Real.sqrt (κ / B.Aflat) :=
        Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul_self (inv_nonneg.2 hg0.le)] at h2
      calc (1 : ℝ) = (p.gauge Cg)⁻¹ * p.gauge Cg := (inv_mul_cancel₀ hg0.ne').symm
        _ ≤ Real.sqrt (κ / B.Aflat) * p.gauge Cg := mul_le_mul_of_nonneg_right h2 hg0.le
    calc p.N = p.N * 1 := (mul_one _).symm
      _ ≤ p.N * (Real.sqrt (κ / B.Aflat) * p.gauge Cg) := mul_le_mul_of_nonneg_left hsq hNpos.le
      _ = p.N * Real.sqrt (κ / B.Aflat) * p.gauge Cg := by ring
  have hν0 : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hrow' : |iteratedDerivWithin j' (fun s ↦
      (Def46r.FtO_bilinear B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ B.τ) t| ≤
      3 * c ^ 6 * (aW * (aPQ t * (2 * Λ₁ + 3 * c ^ 6 * p.N * l * aX t))) *
        (Layer.rowG c j' * RT ^ j') := by
    have h := hrow
    simp only [iteratedPartialDeriv_word, List.length_nil, pow_zero, mul_one] at h
    rw [haW, haPQ, haQ, ha₁, hΛ₁, haX, hRT]
    beta_reduce
    exact h
  clear hrow
  have hGpos : 0 < Real.log p.N := by linarith
  have hδcg : ((7 * g.r₀ / 8)⁻¹) ^ 3 ≤ cg := by grind
  have F1 : aW ≤ 9 * c ^ 12 * cg := by
    rw [haW]; exact mul_le_mul_of_nonneg_left hδcg (by positivity)
  have hG2 : Real.log p.N ^ c₁ * Real.log p.N ^ c₁ = Real.log p.N ^ (2 * c₁) := by
    rw [← Real.rpow_add hGpos]; ring_nf
  have F2 : aPQ t ≤ Q0 * Real.log p.N ^ (2 * c₁) * envScale p R 1 t ^ 2 := by
    rw [haPQ, haQ, ha₁, hQ0]
    beta_reduce
    rw [habs]
    have h1 : (2 : ℝ) * (((pieceFam Pr p R Nprev j j).th.L : ℝ) + 1) ≤ 2 * ((2 : ℝ) ^ Mβ + 1) := by
      linarith
    have h2 :
        (((Analysis.Pres.add (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) j).th).L : ℝ) + 1)
        ≤ (2 : ℝ) ^ (Mβ + 1) + 1 := by linarith
    have heq :
        3 * c₁ ^ 6 * (c₁ * Real.log p.N ^ c₁ * envScale p R 1 t *
          ((2 * (p.M : ℝ) + 1) * (c₁ * Real.log p.N ^ c₁ * envScale p R 1 t)))
        = (3 * c₁ ^ 6) * (c₁ * c₁ * (2 * (p.M : ℝ) + 1)) * (Real.log p.N ^ c₁ * Real.log p.N ^ c₁) *
          envScale p R 1 t ^ 2 := by ring
    have hMn : p.M = Mβ := by simp [Layer.LayerParams.M, hMβ, hpβ]
    have hM : (p.M : ℝ) = Mβ := by rw [hMn]
    rw [heq, hG2, hM]
    have hX0 : 0 ≤ (3 * c₁ ^ 6) * (c₁ * c₁ * (2 * (Mβ : ℝ) + 1)) * Real.log p.N ^ (2 * c₁) *
        envScale p R 1 t ^ 2 := by positivity
    have hL0' :
        0 ≤
        (((Analysis.Pres.add (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) j).th).L : ℝ) + 1) := by positivity
    calc 2 * (((pieceFam Pr p R Nprev j j).th.L : ℝ) + 1) *
          ((((Analysis.Pres.add (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
            (Layer.Def46.sumTo (pieceFam Pr p R Nprev j) j).th).L : ℝ) + 1)) *
          ((3 * c₁ ^ 6) * (c₁ * c₁ * (2 * (Mβ : ℝ) + 1)) * Real.log p.N ^ (2 * c₁) *
            envScale p R 1 t ^ 2)
        ≤ 2 * ((2 : ℝ) ^ Mβ + 1) * ((2 : ℝ) ^ (Mβ + 1) + 1) *
          ((3 * c₁ ^ 6) * (c₁ * c₁ * (2 * (Mβ : ℝ) + 1)) * Real.log p.N ^ (2 * c₁) *
            envScale p R 1 t ^ 2) :=
          mul_le_mul (mul_le_mul h1 h2 hL0' (by positivity)) le_rfl hX0 (by positivity)
      _ = _ := by ring
  have F3 : 2 * Λ₁ + 3 * c ^ 6 * p.N * l * aX t ≤
      (2 * c₁ + 3 * c ^ 6) * Real.log p.N ^ (c₁ + Cg) * p.N * l := by
    rw [hΛ₁, haX]
    have hg1 : Real.log p.N ^ c₁ ≤ Real.log p.N ^ (c₁ + Cg) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    have hg2 : Real.log p.N ^ Cg ≤ Real.log p.N ^ (c₁ + Cg) :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
    have h1 : c₁ * Real.log p.N ^ c₁ * Layer.lamPow p 1 ≤
        c₁ * Real.log p.N ^ (c₁ + Cg) * (p.N * l) := by
      have : Layer.lamPow p 1 ≤ p.N * l := hlamN.trans (le_mul_of_one_le_right hNpos.le hl1)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hg1 hc₁0) this hlam0 (by positivity)
    have h2 : 3 * c ^ 6 * p.N * l * ‖R.xiN t‖ ≤ 3 * c ^ 6 * p.N * l * Real.log p.N ^ (c₁ + Cg) :=
      mul_le_mul_of_nonneg_left (hξG.trans (by rw [hgauge]; exact hg2)) (by positivity)
    calc 2 * (c₁ * Real.log p.N ^ c₁ * Layer.lamPow p 1) + 3 * c ^ 6 * p.N * ↑l * ‖R.xiN t‖
        ≤ 2 * (c₁ * Real.log p.N ^ (c₁ + Cg) * (p.N * l)) + 3 * c ^ 6 * p.N * l * Real.log p.N ^
          (c₁ + Cg) := by linarith
      _ = _ := by ring
  have F4 : Layer.rowG c j' ≤ Layer.rowG c m0β := by
    unfold Layer.rowG; exact pow_le_pow_right₀ hc1 (Nat.pow_le_pow_left (by omega) 2)
  have hκ' : max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹) ≤ cg * K.P := by
    have hδ0 : 0 ≤ (7 * g.r₀ / 8)⁻¹ := by positivity
    have hgeom : 0 ≤ g.r₀ + g.R₀ / 2 := by have := g.R₀_pos; positivity
    have h1 : (g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹ ≤
        (g.r₀ + g.R₀ / 2 + 2) * (7 * g.r₀ / 8)⁻¹ * K.P := by
      have hk : g.r₀ + g.R₀ / 2 + K.P + 1 ≤ (g.r₀ + g.R₀ / 2 + 2) * K.P := by
        have hnn : 0 ≤ (g.r₀ + g.R₀ / 2 + 1) * (K.P - 1) := mul_nonneg (by linarith) (by linarith)
        linarith
      have := mul_le_mul_of_nonneg_right hk hδ0
      calc (g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹ ≤
            (g.r₀ + g.R₀ / 2 + 2) * K.P * (7 * g.r₀ / 8)⁻¹ := this
        _ = _ := by ring
    have h2 : (g.r₀ + g.R₀ / 2 + 2) * (7 * g.r₀ / 8)⁻¹ ≤ cg := by
      rw [hcg]; have := le_max_right (1 : ℝ) ((g.r₀ + g.R₀ / 2 + 2) * (7 * g.r₀ / 8)⁻¹); have :
          0 ≤ ((7 * g.r₀ / 8)⁻¹) ^ 3 := by positivity
      linarith
    refine max_le (one_le_mul_of_one_le_of_one_le hcg1 hP1) (h1.trans ?_)
    exact mul_le_mul_of_nonneg_right h2 (by linarith)
  have hmaxL1 : max L 1 = L := max_eq_left hL1
  have hbs0 : 0 ≤ bbar * B.sigma κ := mul_nonneg hbbar0 hσ0
  have hLr : L ≤ L + bbar * B.sigma κ := by linarith only [hbs0]
  have hLr0 : 0 ≤ L + bbar * B.sigma κ := hL0.trans hLr
  have hRTle : RT ≤ D * K.P ^ 2 * (L + bbar * B.sigma κ) := by
    rw [hRT, hmaxL1, hD]
    have hS1 : 1 ≤ L + bbar * B.sigma κ := hL1.trans hLr
    have hP21 : 1 ≤ K.P ^ 2 := one_le_pow₀ hP1
    have hPP2 : K.P ≤ K.P ^ 2 := by nlinarith only [hP1]
    have hP2S : 0 ≤ K.P ^ 2 * (L + bbar * B.sigma κ) := mul_nonneg (by positivity) hLr0
    have hc6 : 0 ≤ c ^ 6 := pow_nonneg hc0 6
    have t1 : c₁ * (L + bbar * B.sigma κ) ≤ c₁ * (K.P ^ 2 * (L + bbar * B.sigma κ)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hLr0 hP21) hc₁0
    have t2 : L + K.P ^ 2 ≤ 2 * (K.P ^ 2 * (L + bbar * B.sigma κ)) := by
      have a1 : L ≤ K.P ^ 2 * (L + bbar * B.sigma κ) := hLr.trans (le_mul_of_one_le_left hLr0 hP21)
      have a2 : K.P ^ 2 ≤ K.P ^ 2 * (L + bbar * B.sigma κ) :=
        le_mul_of_one_le_right (by positivity) hS1
      linarith only [a1, a2]
    have t3 : 3 * c ^ 6 * cg * K.P * L ≤ 3 * c ^ 6 * cg * (K.P ^ 2 * (L + bbar * B.sigma κ)) := by
      have a : K.P * L ≤ K.P ^ 2 * (L + bbar * B.sigma κ) := mul_le_mul hPP2 hLr hL0 (by positivity)
      have := mul_le_mul_of_nonneg_left a (show 0 ≤ 3 * c ^ 6 * cg by positivity)
      linarith only [this]
    have t4 : 3 * c ^ 6 * max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹) * L ≤
        3 * c ^ 6 * cg * (K.P ^ 2 * (L + bbar * B.sigma κ)) := by
      have a : max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹) * L ≤ (cg * K.P) * L :=
        mul_le_mul_of_nonneg_right hκ' hL0
      have b : (cg * K.P) * L ≤ cg * (K.P ^ 2 * (L + bbar * B.sigma κ)) := by
        have := mul_le_mul hPP2 hLr hL0 (by positivity)
        have := mul_le_mul_of_nonneg_left this hcg0
        linarith only [this]
      have := mul_le_mul_of_nonneg_left (a.trans b) (show 0 ≤ 3 * c ^ 6 by positivity)
      linarith only [this]
    have hsum : c₁ * (L + bbar * B.sigma κ) + (L + K.P ^ 2) + 3 * c ^ 6 * cg * K.P * L +
        3 * c ^ 6 * max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹) * L ≤
        (c₁ + 2 + 6 * c ^ 6 * cg) * (K.P ^ 2 * (L + bbar * B.sigma κ)) := by
          linarith only [t1, t2, t3, t4]
    have hcoef : (c₁ + 2 + 6 * c ^ 6 * cg) * (K.P ^ 2 * (L + bbar * B.sigma κ)) ≤
        2 * ((c₁ + 1 + 6 * c ^ 6 * cg) * 2) * K.P ^ 2 * (L + bbar * B.sigma κ) := by
      have : (c₁ + 2 + 6 * c ^ 6 * cg) ≤ 2 * ((c₁ + 1 + 6 * c ^ 6 * cg) * 2) := by
        nlinarith only [hc₁0, hc6, hcg0]
      have := mul_le_mul_of_nonneg_right this hP2S
      linarith only [this]
    linarith only [hsum, hcoef]
  have hPg' : K.P ^ 2 ≤ Real.log p.N ^ (2 * Cg) := by
    calc K.P ^ 2 ≤ (Real.log p.N ^ Cg) ^ 2 := pow_le_pow_left₀ (by linarith) hPg 2
      _ = Real.log p.N ^ (2 * Cg) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]; ring_nf
  have F5 : RT ^ j' ≤ D ^ m0β * Real.log p.N ^ (2 * Cg * m0β) * (L + bbar * B.sigma κ) ^ j' := by
    have h1 : RT ^ j' ≤ (D * Real.log p.N ^ (2 * Cg) * (L + bbar * B.sigma κ)) ^ j' :=
      pow_le_pow_left₀ hRT0 (hRTle.trans (by
        have := mul_le_mul_of_nonneg_left hPg' (by linarith : 0 ≤ D)
        exact mul_le_mul_of_nonneg_right this hLr0)) j'
    rw [mul_pow, mul_pow] at h1
    refine h1.trans ?_
    have hD' : D ^ j' ≤ D ^ m0β := pow_le_pow_right₀ hD1 hj'm
    have hG' : (Real.log p.N ^ (2 * Cg)) ^ j' ≤ Real.log p.N ^ (2 * Cg * m0β) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
      refine Real.rpow_le_rpow_of_exponent_le hlog1 ?_
      have hjr : (j' : ℝ) ≤ m0β := by exact_mod_cast hj'm
      have := mul_le_mul_of_nonneg_left hjr (show 0 ≤ 2 * Cg by positivity)
      linarith only [this]
    have h0 : 0 ≤ (L + bbar * B.sigma κ) ^ j' := pow_nonneg hLr0 _
    exact mul_le_mul_of_nonneg_right (mul_le_mul hD' hG' (by positivity) (by positivity)) h0
  have F6 : envScale p R 1 t * p.N ≤ 32 * (B.nu κ p.N * p.gauge Cg * p.N ^ (-1 + p.β)) := by
    have h1 : envScale p R 1 t ≤ 32 * p.thetaPark := by rw [hes]; exact (hA t (hera ht)).2
    have h2 : p.thetaPark * p.N = p.N * p.N ^ (-1 + p.β) := by
      unfold Layer.LayerParams.thetaPark; ring
    have h3 : p.N * p.N ^ (-1 + p.β) ≤ B.nu κ p.N * p.gauge Cg * p.N ^ (-1 + p.β) :=
      mul_le_mul_of_nonneg_right hν (Real.rpow_nonneg hNpos.le _)
    have h4 := mul_le_mul_of_nonneg_right h1 hNpos.le
    calc envScale p R 1 t * p.N ≤ 32 * p.thetaPark * p.N := h4
      _ = 32 * (p.N * p.N ^ (-1 + p.β)) := by rw [mul_assoc, h2]
      _ ≤ 32 * (B.nu κ p.N * p.gauge Cg * p.N ^ (-1 + p.β)) := by linarith only [h3]
  clear * - hrow' F1 F2 F3 F4 F5 F6 hes0 haPQ0 haX0 hΛ₁0 hc0 hc₁0 hcg0 hQ0 hA₀ hA₀1 hcc₁ hCg hlog0
      hlog1 hGpos hNpos hLr0 hRT0 hgauge hD1 hν0 hl1 haW0
  have hN0' : 0 ≤ p.N ^ (-1 + p.β) := Real.rpow_nonneg hNpos.le _
  have hlgA : 0 ≤ Real.log p.N ^ (2 * c₁) := Real.rpow_nonneg hlog0 _
  have hlgB : 0 ≤ Real.log p.N ^ (c₁ + Cg) := Real.rpow_nonneg hlog0 _
  have hlgC : 0 ≤ Real.log p.N ^ (2 * Cg * m0β) := Real.rpow_nonneg hlog0 _
  have hg0 : 0 ≤ p.gauge Cg := by rw [hgauge]; exact Real.rpow_nonneg hlog0 _
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hc6 : 0 ≤ c ^ 6 := pow_nonneg hc0 6
  have h3c6 : 0 ≤ 3 * c ^ 6 := mul_nonneg (by norm_num) hc6
  have h9 : 0 ≤ 9 * c ^ 12 * cg := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc0 12)) hcg0
  have h23 : 0 ≤ 2 * c₁ + 3 * c ^ 6 := by linarith only [hc₁0, hc6]
  have hrowGm : 0 ≤ Layer.rowG c m0β := by unfold Layer.rowG; exact pow_nonneg hc0 _
  have hrowG0' : 0 ≤ Layer.rowG c j' := by unfold Layer.rowG; exact pow_nonneg hc0 _
  have hDm : 0 ≤ D ^ m0β := pow_nonneg (by linarith only [hD1]) _
  have hQ00 : 0 ≤ Q0 := by cas
  have hSj : 0 ≤ (L + bbar * B.sigma κ) ^ j' := pow_nonneg hLr0 _
  have hF3r0 : 0 ≤ (2 * c₁ + 3 * c ^ 6) * Real.log p.N ^ (c₁ + Cg) * p.N * l :=
    mul_nonneg (mul_nonneg (mul_nonneg h23 hlgB) hNpos.le) hl0
  have hF2r0 : 0 ≤ Q0 * Real.log p.N ^ (2 * c₁) * envScale p R 1 t ^ 2 :=
    mul_nonneg (mul_nonneg hQ00 hlgA) (sq_nonneg _)
  have hfac0 : 0 ≤ 2 * Λ₁ + 3 * c ^ 6 * p.N * l * aX t :=
    add_nonneg (mul_nonneg zero_le_two hΛ₁0)
      (mul_nonneg (mul_nonneg (mul_nonneg h3c6 hNpos.le) hl0) (haX0 t))
  have step1 : 3 * c ^ 6 * (aW * (aPQ t * (2 * Λ₁ + 3 * c ^ 6 * p.N * l * aX t))) *
      (Layer.rowG c j' * RT ^ j') ≤
      3 * c ^ 6 * ((9 * c ^ 12 * cg) * ((Q0 * Real.log p.N ^ (2 * c₁) * envScale p R 1 t ^ 2) *
        ((2 * c₁ + 3 * c ^ 6) * Real.log p.N ^ (c₁ + Cg) * p.N * l))) *
        (Layer.rowG c m0β * (D ^ m0β * Real.log p.N ^ (2 * Cg * m0β) *
          (L + bbar * B.sigma κ) ^ j')) := by
    have i1 : aPQ t * (2 * Λ₁ + 3 * c ^ 6 * p.N * l * aX t) ≤
        (Q0 * Real.log p.N ^ (2 * c₁) * envScale p R 1 t ^ 2) *
          ((2 * c₁ + 3 * c ^ 6) * Real.log p.N ^ (c₁ + Cg) * p.N * l) :=
      mul_le_mul F2 F3 hfac0 hF2r0
    have i2 : aW * (aPQ t * (2 * Λ₁ + 3 * c ^ 6 * p.N * l * aX t)) ≤
        (9 * c ^ 12 * cg) * ((Q0 * Real.log p.N ^ (2 * c₁) * envScale p R 1 t ^ 2) *
          ((2 * c₁ + 3 * c ^ 6) * Real.log p.N ^ (c₁ + Cg) * p.N * l)) :=
      mul_le_mul F1 i1 (mul_nonneg (haPQ0 t) hfac0) h9
    have i3 : Layer.rowG c j' * RT ^ j' ≤
        Layer.rowG c m0β * (D ^ m0β * Real.log p.N ^ (2 * Cg * m0β) *
          (L + bbar * B.sigma κ) ^ j') :=
      mul_le_mul F4 F5 (pow_nonneg hRT0 _) hrowGm
    exact mul_le_mul (mul_le_mul_of_nonneg_left i2 h3c6) i3 (mul_nonneg hrowG0' (pow_nonneg hRT0 _))
      (mul_nonneg h3c6 (mul_nonneg h9 (mul_nonneg hF2r0 hF3r0)))
  have step2 :
      3 * c ^ 6 * ((9 * c ^ 12 * cg) * ((Q0 * Real.log p.N ^ (2 * c₁) * envScale p R 1 t ^ 2) *
        ((2 * c₁ + 3 * c ^ 6) * Real.log p.N ^ (c₁ + Cg) * p.N * l))) *
        (Layer.rowG c m0β * (D ^ m0β * Real.log p.N ^ (2 * Cg * m0β) *
          (L + bbar * B.sigma κ) ^ j')) =
      (3 * c ^ 6 * (9 * c ^ 12 * cg) * Q0 * (2 * c₁ + 3 * c ^ 6) * Layer.rowG c m0β * D ^ m0β) *
        (Real.log p.N ^ (2 * c₁) * Real.log p.N ^ (c₁ + Cg) * Real.log p.N ^ (2 * Cg * m0β)) *
        (envScale p R 1 t * (envScale p R 1 t * p.N)) * l * (L + bbar * B.sigma κ) ^ j' := by ring
  have hK10 : 0 ≤ 3 * c ^ 6 * (9 * c ^ 12 * cg) * Q0 * (2 * c₁ + 3 * c ^ 6) *
      Layer.rowG c m0β * D ^ m0β :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h3c6 h9) hQ00) h23) hrowGm) hDm
  have hLG : 0 ≤ Real.log p.N ^ (2 * c₁) * Real.log p.N ^ (c₁ + Cg) * Real.log p.N ^
      (2 * Cg * m0β) :=
    mul_nonneg (mul_nonneg hlgA hlgB) hlgC
  have step3 : (3 * c ^ 6 * (9 * c ^ 12 * cg) * Q0 * (2 * c₁ + 3 * c ^ 6) *
      Layer.rowG c m0β * D ^ m0β) *
        (Real.log p.N ^ (2 * c₁) * Real.log p.N ^ (c₁ + Cg) * Real.log p.N ^ (2 * Cg * m0β)) *
        (envScale p R 1 t * (envScale p R 1 t * p.N)) * l * (L + bbar * B.sigma κ) ^ j' ≤
      (3 * c ^ 6 * (9 * c ^ 12 * cg) * Q0 * (2 * c₁ + 3 * c ^ 6) * Layer.rowG c m0β * D ^ m0β) *
        (Real.log p.N ^ (2 * c₁) * Real.log p.N ^ (c₁ + Cg) * Real.log p.N ^ (2 * Cg * m0β)) *
        (envScale p R 1 t * (32 * (B.nu κ p.N * p.gauge Cg * p.N ^ (-1 + p.β)))) * l *
          (L + bbar * B.sigma κ) ^ j' := by
    have a := mul_le_mul_of_nonneg_left F6 hes0
    have b := mul_le_mul_of_nonneg_left a (mul_nonneg hK10 hLG)
    have d := mul_le_mul_of_nonneg_right b hl0
    exact mul_le_mul_of_nonneg_right d hSj
  have hCtot0 : 0 ≤ A₀ + 2 * c₁ + c + 2 * Cg * m0β + 3 * Cg + 1 := by positivity
  have hlgprod : Real.log p.N ^ (2 * c₁) * Real.log p.N ^ (c₁ + Cg) * Real.log p.N ^
      (2 * Cg * m0β) * p.gauge Cg ≤
      Real.log p.N ^ (A₀ + 2 * c₁ + c + 2 * Cg * m0β + 3 * Cg + 1) := by
    rw [hgauge, ← Real.rpow_add hGpos, ← Real.rpow_add hGpos, ← Real.rpow_add hGpos]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith only [hcc₁, hA₀1, hCg])
  have hconst : (3 * c ^ 6 * (9 * c ^ 12 * cg) * Q0 * (2 * c₁ + 3 * c ^ 6) *
      Layer.rowG c m0β * D ^ m0β) * 32 ≤
      A₀ + 2 * c₁ + c + 2 * Cg * m0β + 3 * Cg + 1 := by
    have heqA : (3 * c ^ 6 * (9 * c ^ 12 * cg) * Q0 * (2 * c₁ + 3 * c ^ 6) *
        Layer.rowG c m0β * D ^ m0β) * 32 = A₀ - 1 := by
      linarith
    have : (0 : ℝ) ≤ 2 * Cg * m0β := mul_nonneg (mul_nonneg zero_le_two hCg) (Nat.cast_nonneg _)
    linarith only [heqA, hc₁0, hc0, hCg, this]
  have hW0 : 0 ≤ B.nu κ p.N * l *
      ((L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^ (-1 + p.β)) :=
    mul_nonneg (mul_nonneg hν0 hl0) (mul_nonneg (mul_nonneg hSj hes0) hN0')
  have hfinal : (3 * c ^ 6 * (9 * c ^ 12 * cg) * Q0 * (2 * c₁ + 3 * c ^ 6) *
      Layer.rowG c m0β * D ^ m0β) *
        (Real.log p.N ^ (2 * c₁) * Real.log p.N ^ (c₁ + Cg) * Real.log p.N ^ (2 * Cg * m0β)) *
        (envScale p R 1 t * (32 * (B.nu κ p.N * p.gauge Cg * p.N ^ (-1 + p.β)))) * l *
          (L + bbar * B.sigma κ) ^ j' ≤
      B.nu κ p.N * l * ((A₀ + 2 * c₁ + c + 2 * Cg * m0β + 3 * Cg + 1) *
        Real.log p.N ^ (A₀ + 2 * c₁ + c + 2 * Cg * m0β + 3 * Cg + 1) * (L + bbar * B.sigma κ) ^ j' *
          envScale p R 1 t * p.N ^ (-1 + p.β)) := by
    have heq : (3 * c ^ 6 * (9 * c ^ 12 * cg) * Q0 * (2 * c₁ + 3 * c ^ 6) *
        Layer.rowG c m0β * D ^ m0β) *
        (Real.log p.N ^ (2 * c₁) * Real.log p.N ^ (c₁ + Cg) * Real.log p.N ^ (2 * Cg * m0β)) *
        (envScale p R 1 t * (32 * (B.nu κ p.N * p.gauge Cg * p.N ^ (-1 + p.β)))) * l *
          (L + bbar * B.sigma κ) ^ j' =
        ((3 * c ^ 6 * (9 * c ^ 12 * cg) * Q0 * (2 * c₁ + 3 * c ^ 6) *
          Layer.rowG c m0β * D ^ m0β) * 32) *
        (Real.log p.N ^ (2 * c₁) * Real.log p.N ^ (c₁ + Cg) * Real.log p.N ^
          (2 * Cg * m0β) * p.gauge Cg) *
        (B.nu κ p.N * l * ((L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^ (-1 + p.β))) := by
          ring
    rw [heq]
    have h1 := mul_le_mul hconst hlgprod (mul_nonneg hLG hg0) hCtot0
    have h2 := mul_le_mul_of_nonneg_right h1 hW0
    refine h2.trans (le_of_eq ?_)
    ring
  exact hrow'.trans (step1.trans (step2.le.trans (step3.trans hfinal)))

end Layer
end Ring
end EulerBlowup
