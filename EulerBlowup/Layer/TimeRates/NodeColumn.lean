/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Layer.Recipe.NodeColumnG4
import EulerBlowup.Layer.TimeRates.NodeColumnB
import EulerBlowup.Layer.TimeRates.NodePieces.DuhamelRows
import Mathlib.Analysis.Calculus.ContDiff.WithLp

public import EulerBlowup.Layer.TimeRates.NodeColumn.SlotRows

/-!
# Time rows of the node column

The node column of the recipe has time rows (`timeRows_nodeColumn_ring`), from the condition on row
G4 at the node and the time rows of rows G4 and G5 of each piece
(`timeRows_nodeColumn_ring_s_pot_0_aux_G4`, `timeRows_nodeColumn_ring_s_pot_0_aux_G5`) and of the
force left at the node (`timeRows_nodeColumn_ring_s_pot_0_aux_static`). The product and bracket
rows are in `EulerBlowup.Layer.TimeRates.NodeColumn.ProductRows`, and the slot rows with the
conditions on rows K3 and G5 in `EulerBlowup.Layer.TimeRates.NodeColumn.SlotRows`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {g : RingGeom}

/-- Row G4 at the node, under its time-row hypotheses: smooth after `t₁` with time derivatives at
most `C (log N) ^ C (L + b σ) ^ j' envScale 1 N ^ (-1 + β)`. -/
private theorem timeRows_nodeColumn_ring_s_cyl_1_aux_G4cond (g : RingGeom) (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg)
    (Cw CG : ℝ) (hCw : 1 ≤ Cw) (hCG : 1 ≤ CG) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β = β →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ → 0 ≤ bbar →
      ∀ (j : ℕ), 1 ≤ j → j ≤ p.M → ∀ (l : ℕ),
      (∀ (q k : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ wSRing g (B.xc s) p.N l (R.X s)
          ((piece Pr p R Nprev j).om.g l q s) p.M 0 k) (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ wCRing g (B.xc s) p.N l (R.X s)
          ((piece Pr p R Nprev j).om.g l q s) p.M 0 k) (Icc t₁ B.τ) ∧
        ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦
              wSRing g (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev j).om.g l q s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cw * Real.log p.N ^ Cw * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) * p.N ^ p.β / p.N ^ 2 ∧
          |iteratedDerivWithin a (fun s ↦
              wCRing g (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev j).om.g l q s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cw * Real.log p.N ^ Cw * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) * p.N ^ p.β / p.N ^ 2) →
      (∀ m : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ Layer.Background.G B.toBackground s m) (Icc t₁ B.τ) ∧
        ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ,
                  |iteratedDerivWithin a (fun s ↦ Layer.Background.G B.toBackground s m)
                  (Icc t₁ B.τ) t| ≤
          CG * Real.log p.N ^ CG * L ^ a) →
      ∀ (q : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ (Def46r.FtG_frozen B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0)
                  (Icc t₁ B.τ) ∧
        ∀ j' ≤ i, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin j' (fun s ↦
              (Def46r.FtG_frozen B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ B.τ) t| ≤
            C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^
              (-1 + p.β) := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, fun p hpβ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10
  obtain ⟨Cbig, hCbig⟩ : ∃ Cbig : ℝ, Cbig = 8 * (2 : ℝ) ^ m0β * Cw * CG + (Cw + CG + Cg) + 1 :=
    ⟨_, rfl⟩
  have hCbig1 : 1 ≤ Cbig := by cas
  refine ⟨Cbig, hCbig1, ?_⟩
  intro p hpβ κ B R K Nprev hH hA i L hi hL t₁ bbar ht₁ ht₁τ hbbar j _ _ l HW HG q
  have hGa := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hGa.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hlog1 : 1 ≤ Real.log p.N := hGa.one_le_log_N
  have hNp1 : 1 ≤ Nprev := hGa.Nprev.1
  have hL1 : 1 ≤ L := hNp1.trans hL
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  set ρ : ℝ := L + bbar * B.sigma κ with hρ
  have hLρ : L ≤ ρ := by rw [hρ]; nlinarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hab : t₁ < B.τ := ht₁τ
  have hΘ0 : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : ∀ t ∈ Icc t₁ B.τ, 0 ≤ envScale p R 1 t := by
    intro t ht
    have ht' : t ∈ Icc B.tIn B.τ :=
      ⟨le_trans (by linarith [inv_pos.2 (lt_of_lt_of_le one_pos hNp1)]) ht.1, ht.2⟩
    unfold envScale; exact mul_nonneg (mul_nonneg (hA t ht').1 hΘ0.le) (Real.rpow_nonneg hNpos.le _)
  have hm0 : p.m0 = m0β := by change Nat.floor (1 / (8 * p.β)) - 10 = m0β; rw [hpβ]
  have hZj : (pieceFam Pr p R Nprev j j).om = (piece Pr p R Nprev j).om := by rfl
  obtain ⟨Gl, hGdef⟩ : ∃ G : ℝ, G = Real.log p.N := ⟨_, rfl⟩
  have hlog1' : 1 ≤ Gl := by rw [hGdef]; exact hlog1
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun t ↦ max 0 (envScale p R 1 t) := ⟨_, rfl⟩
  have hEeq : ∀ t ∈ Icc t₁ B.τ, E t = envScale p R 1 t := fun t ht ↦ by
    rw [hE]; exact max_eq_right (henv t ht)
  obtain ⟨Aw, hAw⟩ : ∃ f : ℝ → ℝ, f = fun t ↦
      |B.nu κ p.N| * (Cw * Gl ^ Cw * E t) * p.N ^ p.β / p.N ^ 2 := ⟨_, rfl⟩
  obtain ⟨AG, hAG⟩ : ∃ f : ℝ → ℝ, f = fun _ ↦ CG * Gl ^ CG := ⟨_, rfl⟩
  have hAG0 : ∀ t, 0 ≤ AG t := fun t ↦ by rw [hAG]; positivity
  have hw : ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun t ↦ ∑ q' : Fin 2, Layer.requad q'
        ((wSRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l q' t) p.M 0) k)
        ((wCRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l q' t) p.M 0) k)
          q) (Icc t₁ B.τ) ∧
      ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ, |iteratedDerivWithin a (fun t ↦ ∑ q' : Fin 2, Layer.requad q'
        ((wSRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l q' t) p.M 0) k)
        ((wCRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l q' t) p.M 0) k) q) (Icc t₁
          B.τ) t| ≤ 2 * (Aw t * ρ ^ a) := by
    intro k
    have h := timeRows_nodeColumn_ring_s_cyl_3_aux_requad_rows hab
      (fun q' t ↦ (wSRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l q' t) p.M 0) k)
      (fun q' t ↦ (wCRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l q' t) p.M 0) k) q
        i (fun a t ↦ Aw t * ρ ^ a)
      (fun q' ↦ ⟨(HW q' k).1, fun a ha t ht ↦
        ((HW q' k).2.2 a ha t ht).1.trans
        (le_of_eq (by rw [hAw]; simp only []; rw [hEeq t ht, hGdef]; ring))⟩)
      (fun q' ↦ ⟨(HW q' k).2.1, fun a ha t ht ↦
        ((HW q' k).2.2 a ha t ht).2.trans
        (le_of_eq (by rw [hAw]; simp only []; rw [hEeq t ht, hGdef]; ring))⟩)
    exact h
  have hGm : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun t ↦
      Layer.Background.G B.toBackground t m) (Icc t₁ B.τ) ∧
      ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin a (fun t ↦ Layer.Background.G B.toBackground t m)
        (Icc t₁ B.τ) t| ≤ AG t * ρ ^ a := by
    intro m
    refine ⟨(HG m).1, fun a ha t ht ↦ ((HG m).2 a ha t ht).trans ?_⟩
    rw [hAG]; simp only []; rw [hGdef]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hLρ a) (by positivity)
  have hprod : ∀ m : Fin 2,
      ContDiffOn ℝ ∞ (fun t ↦ Layer.Background.G B.toBackground t m * ∑ q' : Fin 2, Layer.requad q'
        ((wSRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l q' t) p.M 0) m)
        ((wCRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l q' t) p.M 0) m)
          q) (Icc t₁ B.τ) ∧
      ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin a (fun t ↦
          Layer.Background.G B.toBackground t m * ∑ q' : Fin 2, Layer.requad q'
        ((wSRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l q' t) p.M 0) m)
        ((wCRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l q' t) p.M 0) m) q)
          (Icc t₁ B.τ) t| ≤
        (2 : ℝ) ^ a * (AG t * (2 * Aw t)) * ρ ^ a := by
    intro m
    exact timeRows_nodeColumn_ring_s_cyl_3_aux_prod_geom hab _ _ i AG (fun t ↦ 2 * Aw t) ρ hAG0 hρ0
        (hGm m).1 (hw m).1 (hGm m).2
      (fun a ha t ht ↦ ((hw m).2 a ha t ht).trans (le_of_eq (by ring)))
  have hsum := timeRows_nodeColumn_ring_s_cyl_3_aux_sum_rows hab (Finset.univ : Finset (Fin 2))
      (fun m t ↦ Layer.Background.G B.toBackground t m *
      ∑ q' : Fin 2, Layer.requad q'
        ((wSRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l q' t) p.M 0) m)
        ((wCRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l q' t) p.M 0) m) q) i
      (fun _ a t ↦ (2 : ℝ) ^ a * (AG t * (2 * Aw t)) * ρ ^ a) (fun m _ ↦ (hprod m).1)
        (fun m _ ↦ (hprod m).2)
  have hcol : (fun s ↦ (Def46r.FtG_frozen B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) =
      fun s ↦
        if l ≤ (piece Pr p R Nprev j).om.L then ∑ m : Fin 2, Layer.Background.G B.toBackground s m *
        ∑ q' : Fin 2, Layer.requad q'
          ((wSRing g (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev j).om.g l q' s) p.M 0) m)
          ((wCRing g (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev j).om.g l q' s) p.M 0) m)
            q else 0 := by
    funext s
    rw [timeRows_nodeColumn_ring_s_cyl_1_aux_G4_eq R p.N (pieceFam Pr p R Nprev j) j l q s, hZj]
  rw [hcol]
  by_cases hlL : l ≤ (piece Pr p R Nprev j).om.L
  · simp only [ite_eq_left hlL]
    refine ⟨hsum.1, fun j' hj' t ht ↦ (hsum.2 j' hj' t ht).trans ?_⟩
    clear hsum hprod hw hGm HW HG hcol
    rw [Fin.sum_univ_two]
    have hEt : E t = envScale p R 1 t := hEeq t ht
    have henvt := henv t ht
    rw [hAG, hAw]; simp only []
    rw [hEt]
    have h2k : (2 : ℝ) ^ j' ≤ 2 ^ m0β := pow_le_pow_right₀ (by norm_num) (hj'.trans (hm0 ▸ hi))
    have hGpow : Gl ^ CG * Gl ^ Cw * Gl ^ Cg ≤ Gl ^ Cbig := by
      have hGpos : 0 < Gl := by linarith only [hlog1']
      rw [← Real.rpow_add hGpos, ← Real.rpow_add hGpos]
      refine Real.rpow_le_rpow_of_exponent_le hlog1' ?_
      rw [hCbig]
      have : 0 ≤ 8 * (2 : ℝ) ^ m0β * Cw * CG := by positivity
      linarith
    have h8 : (2 : ℝ) ^ j' * (CG * Cw) * 4 ≤ 8 * 2 ^ m0β * Cw * CG + (Cw + CG + Cg) + 1 := by
      have hcc : 1 ≤ CG * Cw := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h2k (le_trans zero_le_one hcc), hCw, hCG]
    have hν0 : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
    have hνG : |B.nu κ p.N| ≤ p.N * Gl ^ Cg := by
      rw [abs_of_nonneg hν0]
      change p.N * Real.sqrt (κ / B.Aflat) ≤ p.N * Gl ^ Cg
      obtain ⟨hk0, hk1, -⟩ := hGa.kappa
      obtain ⟨hA1, -⟩ := hGa.Aflat
      have hg1 : 1 ≤ p.gauge Cg := hGa.Nprev.1.trans hGa.Nprev.2
      have h1 : κ / B.Aflat ≤ p.gauge Cg := (div_le_self hk0.le hA1).trans hk1
      have hgG : p.gauge Cg = Gl ^ Cg := by rw [hGdef]; rfl
      have h2 : Real.sqrt (κ / B.Aflat) ≤ Gl ^ Cg := by
        rw [← hgG]
        calc Real.sqrt (κ / B.Aflat) ≤ Real.sqrt (p.gauge Cg) := Real.sqrt_le_sqrt h1
          _ ≤ p.gauge Cg := by
              rw [Real.sqrt_le_left (le_trans zero_le_one hg1)]; nlinarith only [hg1]
      exact mul_le_mul_of_nonneg_left h2 hNpos.le
    have hNβ : p.N ^ p.β / p.N ^ 2 * p.N = p.N ^ (-1 + p.β) := by cas
    have hkey : |B.nu κ p.N| * p.N ^ p.β / p.N ^ 2 ≤ Gl ^ Cg * p.N ^ (-1 + p.β) := by
      rw [← hNβ]
      have : |B.nu κ p.N| * p.N ^ p.β / p.N ^ 2 = |B.nu κ p.N| * (p.N ^ p.β / p.N ^ 2) := by ring
      rw [this]
      calc |B.nu κ p.N| * (p.N ^ p.β / p.N ^ 2) ≤ (p.N * Gl ^ Cg) * (p.N ^ p.β / p.N ^ 2) :=
            mul_le_mul_of_nonneg_right hνG (by positivity)
        _ = Gl ^ Cg * (p.N ^ p.β / p.N ^ 2 * p.N) := by ring
    have hrest : 0 ≤ envScale p R 1 t * ρ ^ j' := by positivity
    calc (2 : ℝ) ^ j' * (CG * Gl ^ CG *
          (2 * (|B.nu κ p.N| * (Cw * Gl ^ Cw * envScale p R 1 t) * p.N ^ p.β / p.N ^ 2))) * ρ ^ j' +
          (2 : ℝ) ^ j' * (CG * Gl ^ CG *
            (2 * (|B.nu κ p.N| * (Cw * Gl ^ Cw * envScale p R 1 t) * p.N ^ p.β / p.N ^ 2))) * ρ ^ j'
        = ((2 : ℝ) ^ j' * (CG * Cw) * 4) * (Gl ^ CG * Gl ^ Cw) *
          (|B.nu κ p.N| * p.N ^ p.β / p.N ^ 2) * (envScale p R 1 t * ρ ^ j') := by ring
      _ ≤ (8 * 2 ^ m0β * Cw * CG + (Cw + CG + Cg) + 1) * (Gl ^ CG * Gl ^ Cw) *
          (Gl ^ Cg * p.N ^ (-1 + p.β)) * (envScale p R 1 t * ρ ^ j') := by
          apply mul_le_mul_of_nonneg_right _ hrest
          exact mul_le_mul (mul_le_mul_of_nonneg_right h8 (by positivity)) hkey (by positivity)
              (by positivity)
      _ = Cbig * (Gl ^ CG * Gl ^ Cw * Gl ^ Cg) *
          (envScale p R 1 t * p.N ^ (-1 + p.β) * ρ ^ j') := by rw [hCbig]; ring
      _ ≤ Cbig * Gl ^ Cbig * (envScale p R 1 t * p.N ^ (-1 + p.β) * ρ ^ j') := by
          have : 0 ≤ envScale p R 1 t * p.N ^ (-1 + p.β) * ρ ^ j' := by positivity
          exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hGpow (le_trans zero_le_one hCbig1)) this
      _ = Cbig * Real.log p.N ^ Cbig * (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^
          (-1 + p.β) := by rw [hGdef, hρ]; ring
  · simp only [ite_eq_right hlL]
    refine ⟨contDiffOn_const, fun j' _ t ht ↦ ?_⟩
    rw [iteratedDerivWithin_const]
    have := henv t ht
    simp only [ite_self, abs_zero, ge_iff_le]
    positivity

/-- Time rows at the node of rows G4 and G5 of piece `j`, both at most
`C (log N) ^ C (L + b σ) ^ j' envScale 1 N ^ (-1 + β)`. -/
private theorem timeRows_nodeColumn_ring_s_cyl_1_aux_K1 (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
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
        ContDiffOn ℝ ∞ (fun s ↦ (Def46r.FtG_frozen B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0)
          (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ (Def46r.FtG_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0)
          (Icc t₁ B.τ) ∧
        ∀ j' ≤ i, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (fun s ↦
            (Def46r.FtG_frozen B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ B.τ) t| ≤
          C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^ (-1 + p.β) ∧
        |iteratedDerivWithin j' (fun s ↦
            (Def46r.FtG_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ B.τ) t| ≤
          C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^
            (-1 + p.β) := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 0, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2)
  obtain ⟨Lb, hLbdef⟩ : ∃ Lb : ℝ, Lb = (2 : ℝ) ^ Mβ := ⟨_, rfl⟩
  have hLb0 : 0 ≤ Lb := by rw [hLbdef]; positivity
  obtain ⟨Cv, hCv, Nv, HVf⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_F12final g Pr β Cg hCg
  obtain ⟨Cp, hCp, Np, HJp⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_pieceJets g Pr β Cg hCg
  obtain ⟨Cs, _, Ns, HJs⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_sumToJets g Pr β Cg hCg
  obtain ⟨Cx, hCx, Nx, HXf⟩ := timeRows_nodeColumn_ring_s_unq_1_aux_dXnode g β Cg
  obtain ⟨Cw, hCw, Nw, HWf⟩ := timeRows_nodeColumn_ring_s_asm_3_aux_wSCclosed g Pr β Cg hCg
  obtain ⟨Cq, hCqdef⟩ : ∃ Cq : ℝ, Cq = max Cp Cs := ⟨_, rfl⟩
  have hCq : 1 ≤ Cq := hCp.trans (by rw [hCqdef]; exact le_max_left _ _)
  obtain ⟨CG, hCGdef⟩ : ∃ CG : ℝ, CG = 2 * Cg + 4 := ⟨_, rfl⟩
  have hCG : 1 ≤ CG := by rw [hCGdef]; linarith
  obtain ⟨C5, _, H5⟩ := timeRows_nodeColumn_ring_s_cyl_1_aux_G5cond g Pr β Cg hCg Cv Cq Cx Lb
      hCv hCq hCx hLb0
  obtain ⟨C4, hC4, H4⟩ := timeRows_nodeColumn_ring_s_cyl_1_aux_G4cond g Pr β Cg hCg Cw CG hCw hCG
  refine ⟨max C4 C5, hC4.trans (le_max_left _ _), max (max (max Nv Np) (max Ns Nx)) Nw, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT hi hL t₁ bbar ht₁ ht₁τ hbb j hj hjM l q
  have hNv : Nv ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hpN
  have hNp : Np ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hpN
  have hNs : Ns ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hpN
  have hNx : Nx ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hpN
  have hNw : Nw ≤ p.N := le_trans (le_max_right _ _) hpN
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hNp1 : 1 ≤ Nprev := hG.Nprev.1
  have hab : t₁ < B.τ := ht₁τ
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 (lt_of_lt_of_le one_pos hNp1)]) ht₁
  have hbbar : 0 ≤ bbar := by
    have h := hbb 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 hab.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hM : p.M = Mβ := by change Nat.ceil (1 / p.β ^ 2) = Mβ; rw [hpβ]
  have henv : ∀ t ∈ Icc t₁ B.τ, 0 ≤ envScale p R 1 t := by
    intro t ht
    have hΘ0 : 0 < p.thetaSeed := p.thetaSeed_pos
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ⟨ht₁'.trans ht.1, ht.2⟩).1 hΘ0.le)
     (Real.rpow_nonneg hNpos.le _)
  have hLsum : ∀ n : ℕ, (sumTo (pieceFam Pr p R Nprev j) n).th.L ≤ 2 ^ p.M ∧
      (sumTo (pieceFam Pr p R Nprev j) n).om.L ≤ 2 ^ p.M := by
    intro n
    induction n with
    | zero => simp [sumTo, Layer.Pres2.sum, Layer.Pres2.zero, Analysis.Pres.zero]
    | succ n ih =>
      change (Analysis.Pres.add (Layer.Pres2.sum (fun i ↦ pieceFam Pr p R Nprev j (i + 1)) n).th
          (pieceFam Pr p R Nprev j (n + 1)).th).L ≤ 2 ^ p.M ∧
        (Analysis.Pres.add (Layer.Pres2.sum (fun i ↦ pieceFam Pr p R Nprev j (i + 1)) n).om
          (pieceFam Pr p R Nprev j (n + 1)).om).L ≤ 2 ^ p.M
      simp only [Analysis.Pres.add]
      have hpc : (pieceFam Pr p R Nprev j (n + 1)).th.L ≤ 2 ^ p.M ∧
          (pieceFam Pr p R Nprev j (n + 1)).om.L ≤ 2 ^ p.M := by
        rcases Nat.lt_or_ge j (n + 1) with hlt | hge
        · rw [(pjw_s_pot_6_auxdStable Pr p R Nprev j (n + 1)).2 hlt]
          simp [Layer.Pres2.zero, Analysis.Pres.zero]
        · rw [(pjw_s_pot_6_auxdStable Pr p R Nprev j (n + 1)).1 hge]
          obtain ⟨h1, h2, -⟩ := piece_bands_ring Pr p R Nprev (n + 1) (by omega)
          exact ⟨h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega)),
              h2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
      exact ⟨max_le ih.1 hpc.1, max_le ih.2 hpc.2⟩
  have hcast : ((2 ^ p.M : ℕ) : ℝ) = Lb := by rw [hLbdef, hM]; push_cast; rfl
  have hLbN : ∀ n : ℕ, n ≤ 2 ^ p.M → (n : ℝ) ≤ Lb := fun n hn ↦ by rw [← hcast]; exact_mod_cast hn
  obtain ⟨hb1, hb2, -⟩ := piece_bands_ring Pr p R Nprev j hj
  have hLb1 : ((piece Pr p R Nprev j).om.L : ℝ) ≤ Lb :=
    hLbN _ (hb2.trans (Nat.pow_le_pow_right (by norm_num) hjM))
  have hLb3 : ((piece Pr p R Nprev j).th.L : ℝ) ≤ Lb :=
    hLbN _ (hb1.trans (Nat.pow_le_pow_right (by norm_num) hjM))
  have hLb2 : ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.L : ℝ) ≤ Lb :=
    hLbN _ (hLsum (j - 1)).2
  have hLb4 : ((sumTo (pieceFam Pr p R Nprev j) j).th.L : ℝ) ≤ Lb := hLbN _ (hLsum j).1
  have HV := HVf p hpβ hNv R K Nprev hH hA i L hBT hi hL t₁ bbar ht₁ ht₁τ hbb j hj hjM
  have hCpq : Cp * Real.log p.N ^ Cp ≤ Cq * Real.log p.N ^ Cq :=
    mul_le_mul (by rw [hCqdef]; exact le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hlog1 (by rw [hCqdef]; exact le_max_left _ _))
      (Real.rpow_nonneg hlog0 _) (le_trans zero_le_one hCq)
  have hCsq : Cs * Real.log p.N ^ Cs ≤ Cq * Real.log p.N ^ Cq :=
    mul_le_mul (by rw [hCqdef]; exact le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_le hlog1 (by rw [hCqdef]; exact le_max_right _ _))
      (Real.rpow_nonneg hlog0 _) (le_trans zero_le_one hCq)
  have HQ :
      ∀ Q ∈ ({(piece Pr p R Nprev j).th, (sumTo (pieceFam Pr p R Nprev j) j).th} : Set
        Analysis.Pres),
      ∀ l₂ ∈ Finset.range (Q.L + 1), ∀ (q' m : Fin 2),
      ContDiffOn ℝ ∞ (fun s ↦ Q.g l₂ q' s 0) (Icc t₁ B.τ) ∧
      ContDiffOn ℝ ∞ (fun s ↦ pd m (Q.g l₂ q' s) 0) (Icc t₁ B.τ) ∧
      ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin a (fun s ↦ Q.g l₂ q' s 0) (Icc t₁ B.τ) t| ≤
            Cq * Real.log p.N ^ Cq * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t ∧
        |iteratedDerivWithin a (fun s ↦ pd m (Q.g l₂ q' s) 0) (Icc t₁ B.τ) t| ≤
            Cq * Real.log p.N ^ Cq * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t := by
    intro Q hQ l₂ _ q' m
    have hρa : ∀ a : ℕ, ∀ t ∈ Icc t₁ B.τ, 0 ≤ (L + bbar * B.sigma κ) ^ a * envScale p R 1 t :=
      fun a t ht ↦ by
      have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
      have hL1 : 1 ≤ L := hNp1.trans hL
      have := henv t ht; positivity
    rcases hQ with rfl | hQ2
    · obtain ⟨-, hth⟩ := HJp p hpβ hNp R K Nprev hH hA i L hBT hi hL t₁ bbar ht₁ ht₁τ hbb
          j hj hjM l₂ q' m
      refine ⟨hth.1, hth.2.1, fun a ha t ht ↦ ?_⟩
      obtain ⟨b1, b2⟩ := hth.2.2 a (by omega) t ht
      have e : Cp * Real.log p.N ^ Cp * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t ≤
          Cq * Real.log p.N ^ Cq * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t := by
        have := hρa a t ht
        calc _ = Cp * Real.log p.N ^ Cp * ((L + bbar * B.sigma κ) ^ a * envScale p R 1 t) := by ring
          _ ≤ Cq * Real.log p.N ^ Cq * ((L + bbar * B.sigma κ) ^ a * envScale p R 1 t) :=
            mul_le_mul_of_nonneg_right hCpq this
          _ = _ := by ring
      exact ⟨b1.trans e, b2.trans e⟩
    · rw [Set.mem_singleton_iff] at hQ2
      subst hQ2
      obtain ⟨-, hth⟩ := HJs p hpβ hNs R K Nprev hH hA i L hBT hi hL t₁ bbar ht₁ ht₁τ hbb j hj hjM
          j le_rfl l₂ q' m
      refine ⟨hth.1, hth.2.1, fun a ha t ht ↦ ?_⟩
      obtain ⟨b1, b2⟩ := hth.2.2 a (by omega) t ht
      have e : Cs * Real.log p.N ^ Cs * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t ≤
          Cq * Real.log p.N ^ Cq * (L + bbar * B.sigma κ) ^ a * envScale p R 1 t := by
        have := hρa a t ht
        calc _ = Cs * Real.log p.N ^ Cs * ((L + bbar * B.sigma κ) ^ a * envScale p R 1 t) := by ring
          _ ≤ Cq * Real.log p.N ^ Cq * ((L + bbar * B.sigma κ) ^ a * envScale p R 1 t) :=
            mul_le_mul_of_nonneg_right hCsq this
          _ = _ := by ring
      exact ⟨b1.trans e, b2.trans e⟩
  have HX : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ pd m (R.X s) 0) (Icc t₁ B.τ) ∧
      ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ, |iteratedDerivWithin a (fun s ↦ pd m (R.X s) 0) (Icc t₁ B.τ) t| ≤
        Cx * Real.log p.N ^ Cx * L ^ a := by
    intro m
    obtain ⟨c1, b1⟩ := HXf p hpβ hNx R K Nprev hH hA i L hBT hi hL t₁ bbar ht₁ ht₁τ hbb m
    exact ⟨c1, fun a ha t ht ↦ b1 a (by omega) t ht⟩
  have HG : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun s ↦
      Layer.Background.G B.toBackground s m) (Icc t₁ B.τ) ∧
      ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin a (fun s ↦ Layer.Background.G B.toBackground s m)
        (Icc t₁ B.τ) t| ≤
        CG * Real.log p.N ^ CG * L ^ a := by
    intro m
    have hsm : ContDiffOn ℝ ∞ (fun s ↦ Layer.Background.G B.toBackground s) (Icc B.tIn B.τ) :=
      hBT.planar.smoothG
    have hcomp : (fun s ↦ Layer.Background.G B.toBackground s m) =
        (EuclideanSpace.proj m : R2 →L[ℝ] ℝ) ∘ (fun s ↦ Layer.Background.G B.toBackground s) := rfl
    have hsmm : ContDiffOn ℝ ∞ (fun s ↦ Layer.Background.G B.toBackground s m) (Icc B.tIn B.τ) := by
      fun_prop
    refine ⟨hsmm.mono (Icc_subset_Icc_left ht₁'), fun a ha t ht ↦ ?_⟩
    have ht' : t ∈ Icc B.tIn B.τ := ⟨ht₁'.trans ht.1, ht.2⟩
    rw [Layer.timeRows_solOp_aux_sub ht₁' hab hsmm a ht]
    have hUera : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc (lt_of_le_of_lt ht₁' hab)
    have hent : iteratedDerivWithin a (fun s ↦ Layer.Background.G B.toBackground s m)
        (Icc B.tIn B.τ) t =
        (EuclideanSpace.proj m : R2 →L[ℝ] ℝ)
          (iteratedDerivWithin a (fun s ↦
            Layer.Background.G B.toBackground s) (Icc B.tIn B.τ) t) := by
      rw [hcomp, iteratedDerivWithin_eq_iteratedFDerivWithin,
        ContinuousLinearMap.iteratedFDerivWithin_comp_left _
          ((hsm t ht').of_le
            (by exact_mod_cast le_top : ((a : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))) hUera ht'
          (i := a) le_rfl,
        iteratedDerivWithin_eq_iteratedFDerivWithin]
      rfl
    rw [hent]
    have h1 : |(EuclideanSpace.proj m : R2 →L[ℝ] ℝ)
        (iteratedDerivWithin a (fun s ↦ Layer.Background.G B.toBackground s) (Icc B.tIn B.τ) t)| ≤
        ‖iteratedDerivWithin a (fun s ↦ Layer.Background.G B.toBackground s)
          (Icc B.tIn B.τ) t‖ := by
      have :=
        PiLp.norm_apply_le (iteratedDerivWithin a (fun s ↦
            Layer.Background.G B.toBackground s) (Icc B.tIn B.τ) t) m
      rwa [Real.norm_eq_abs] at this
    refine h1.trans ((hBT.planar.dtG' a ha t ht').trans ?_)
    have hPg : K.P ≤ Real.log p.N ^ Cg := hG.P
    have hP1 : 1 ≤ K.P := K.P_one
    have hP2 : K.P ^ 2 ≤ Real.log p.N ^ (2 * Cg) := by
      have h := pow_le_pow_left₀ (le_trans zero_le_one hP1) hPg 2
      have e : (Real.log p.N ^ Cg) ^ 2 = Real.log p.N ^ (2 * Cg) := by
        rw [← Real.rpow_natCast (Real.log p.N ^ Cg) 2, ← Real.rpow_mul hlog0]; norm_num; ring_nf
      rwa [e] at h
    have hlg : Real.log p.N ^ (2 * Cg) ≤ Real.log p.N ^ CG :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (by rw [hCGdef]; linarith)
    have hL0 : 0 ≤ L ^ a := pow_nonneg (le_trans zero_le_one (hNp1.trans hL)) _
    have h4 : (4 : ℝ) ≤ CG := by rw [hCGdef]; linarith
    calc 4 * K.P ^ 2 * L ^ a ≤ CG * Real.log p.N ^ CG * L ^ a := by
          apply mul_le_mul_of_nonneg_right _ hL0
          exact mul_le_mul h4 (hP2.trans hlg) (by positivity) (by linarith)
      _ = _ := rfl
  have h5 := H5 p hpβ R K Nprev hH hA i L hi hL t₁ bbar ht₁ ht₁τ hbbar j hj hjM hLb1 hLb2 hLb3
      hLb4 HV HQ HX l q
  have hrpow : ∀ _ : ℝ, 0 ≤ p.N ^ (-1 + p.β) := fun _ ↦ Real.rpow_nonneg hNpos.le _
  have hup5 : ∀ (j' : ℕ) t, t ∈ Icc t₁ B.τ →
      C5 * Real.log p.N ^ C5 * (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^ (-1 + p.β) ≤
      max C4 C5 * Real.log p.N ^ max C4 C5 * (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^
        (-1 + p.β) := by
    intro j' t ht
    have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
    have hL1 : 1 ≤ L := hNp1.trans hL
    have : 0 ≤ (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^ (-1 + p.β) := by
      have := henv t ht; have := hrpow t; positivity
    have hc : C5 * Real.log p.N ^ C5 ≤ max C4 C5 * Real.log p.N ^ max C4 C5 :=
      mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _))
        (Real.rpow_nonneg hlog0 _)
        (le_trans zero_le_one (hC4.trans (le_max_left _ _)))
    calc _ = C5 * Real.log p.N ^ C5 *
          ((L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^ (-1 + p.β)) := by ring
      _ ≤ max C4 C5 * Real.log p.N ^ max C4 C5 *
          ((L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^ (-1 + p.β)) :=
          mul_le_mul_of_nonneg_right hc this
      _ = _ := by ring
  have hup4 : ∀ (j' : ℕ) t, t ∈ Icc t₁ B.τ →
      C4 * Real.log p.N ^ C4 * (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^ (-1 + p.β) ≤
      max C4 C5 * Real.log p.N ^ max C4 C5 * (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^
        (-1 + p.β) := by
    intro j' t ht
    have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
    have hL1 : 1 ≤ L := hNp1.trans hL
    have : 0 ≤ (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^ (-1 + p.β) := by
      have := henv t ht; have := hrpow t; positivity
    have hc : C4 * Real.log p.N ^ C4 ≤ max C4 C5 * Real.log p.N ^ max C4 C5 :=
      mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left _ _))
        (Real.rpow_nonneg hlog0 _)
        (le_trans zero_le_one (hC4.trans (le_max_left _ _)))
    calc _ = C4 * Real.log p.N ^ C4 *
          ((L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^ (-1 + p.β)) := by ring
      _ ≤ max C4 C5 * Real.log p.N ^ max C4 C5 *
          ((L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^ (-1 + p.β)) :=
          mul_le_mul_of_nonneg_right hc this
      _ = _ := by ring
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    have hz : (fun s ↦ (Def46r.FtG_frozen B R p.N (pieceFam Pr p R Nprev j) j).g 0 q s 0) =
        fun _ ↦ (0 : ℝ) := by
      funext s
      rw [timeRows_nodeColumn_ring_s_cyl_1_aux_G4_eq]
      split_ifs with h
      · refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hw0 :
            ∀ q' : Fin 2,
            (wSRing g (B.xc s) p.N 0 (R.X s)
              ((pieceFam Pr p R Nprev j j).om.g 0 q' s) p.M 0) m = 0 ∧
            (wCRing g (B.xc s) p.N 0 (R.X s) ((pieceFam Pr p R Nprev j j).om.g 0 q' s) p.M 0)
              m = 0 := by
          intro q'
          obtain ⟨hS, hC⟩ := node_column_ring_s_asm_3_aux_w_l0 g (B.xc s) p.N (R.X s)
              ((pieceFam Pr p R Nprev j j).om.g 0 q' s) p.M
          exact ⟨by rw [hS]; rfl, by rw [hC]; rfl⟩
        rw [Finset.sum_eq_zero (fun q' _ ↦ by
          rw [(hw0 q').1, (hw0 q').2]; simp [Layer.requad]), mul_zero]
      · rfl
    rw [hz]
    refine ⟨contDiffOn_const, h5.1, fun j' hj' t ht ↦ ⟨?_, (h5.2 j' hj' t ht).trans (hup5 j' t ht)⟩⟩
    rw [iteratedDerivWithin_const]
    have := henv t ht; have := hrpow t
    have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
    have hL1 : 1 ≤ L := hNp1.trans hL
    have : 0 ≤ max C4 C5 := le_trans zero_le_one (hC4.trans (le_max_left _ _))
    simp only [ite_self, abs_zero, ge_iff_le]
    positivity
  · have HW : ∀ (q' k : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ wSRing g (B.xc s) p.N l (R.X s)
          ((piece Pr p R Nprev j).om.g l q' s) p.M 0 k) (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ wCRing g (B.xc s) p.N l (R.X s)
          ((piece Pr p R Nprev j).om.g l q' s) p.M 0 k) (Icc t₁ B.τ) ∧
        ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦
              wSRing g (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev j).om.g l q' s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cw * Real.log p.N ^ Cw * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) * p.N ^ p.β / p.N ^ 2 ∧
          |iteratedDerivWithin a (fun s ↦
              wCRing g (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev j).om.g l q' s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cw * Real.log p.N ^ Cw * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) * p.N ^ p.β / p.N ^ 2 :=
      fun q' k ↦ HWf p hpβ hNw R K Nprev hH hA i L hBT hi hL t₁ bbar ht₁ ht₁τ hbb j hj
                  hjM l hlpos q' k
    have h4 := H4 p hpβ R K Nprev hH hA i L hi hL t₁ bbar ht₁ ht₁τ hbbar j hj hjM l HW HG q
    exact ⟨h4.1, h5.1, fun j' hj' t ht ↦
        ⟨(h4.2 j' hj' t ht).trans (hup4 j' t ht), (h5.2 j' hj' t ht).trans (hup5 j' t ht)⟩⟩

/-- Time rows at the node of row G4 of piece `j`, at most
`C (log N) ^ C (L + b σ) ^ j' envScale 1 N ^ (-1 + β)`. -/
private theorem timeRows_nodeColumn_ring_s_pot_0_aux_G4 (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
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
        ContDiffOn ℝ ∞ (fun s ↦ (Def46r.FtG_frozen B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0)
          (Icc t₁ B.τ) ∧
        ∀ j' ≤ i, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (fun s ↦
            (Def46r.FtG_frozen B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ B.τ) t| ≤
          C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^
            (-1 + p.β) := by
  obtain ⟨C, hC, Nthr, h⟩ := timeRows_nodeColumn_ring_s_cyl_1_aux_K1 g Pr β Cg hCg
  refine ⟨C, hC, Nthr, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT hi hNL t₁ bbar ht₁ ht₁τ hB j hj1 hjM l q
  obtain ⟨hF, _, hrows⟩ := h p hpβ hpN R K Nprev hH hA i L hBT hi hNL t₁ bbar ht₁ ht₁τ
      hB j hj1 hjM l q
  exact ⟨hF, fun j' hj' t ht ↦ (hrows j' hj' t ht).1⟩

/-- Time rows at the node of row G5 of piece `j`, at most
`C (log N) ^ C (L + b σ) ^ j' envScale 1 N ^ (-1 + β)`. -/
private theorem timeRows_nodeColumn_ring_s_pot_0_aux_G5 (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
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
        ContDiffOn ℝ ∞ (fun s ↦ (Def46r.FtG_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0)
          (Icc t₁ B.τ) ∧
        ∀ j' ≤ i, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (fun s ↦
            (Def46r.FtG_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ B.τ) t| ≤
          C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^
            (-1 + p.β) := by
  obtain ⟨C, hC, Nthr, h⟩ := timeRows_nodeColumn_ring_s_cyl_1_aux_K1 g Pr β Cg hCg
  refine ⟨C, hC, Nthr, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT hi hNL t₁ bbar ht₁ ht₁τ hB j hj1 hjM l q
  obtain ⟨_, hQ, hrows⟩ := h p hpβ hpN R K Nprev hH hA i L hBT hi hNL t₁ bbar ht₁ ht₁τ
      hB j hj1 hjM l q
  exact ⟨hQ, fun j' hj' t ht ↦ (hrows j' hj' t ht).2⟩

/-- The force left by piece `j` at the node is at most
`Crow (log N) ^ Crow θ_seed growth N ^ (-1 + β)`, times `ν l` for the vorticity. -/
private theorem timeRows_nodeColumn_ring_s_pot_0_aux_static (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Crow : ℝ, 0 ≤ Crow ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (j : ℕ), 1 ≤ j → j ≤ p.M → ∀ s ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        |(Ftilde Pr p R Nprev j).th.g l q s 0| ≤ Crow * Real.log p.N ^ Crow * p.thetaSeed *
            R.growth s * p.N ^ (-1 + p.β) ∧
        |(Ftilde Pr p R Nprev j).om.g l q s 0| ≤
          B.nu κ p.N * l * (Crow * Real.log p.N ^ Crow * p.thetaSeed *
            R.growth s * p.N ^ (-1 + p.β)) := by
  classical
  obtain ⟨N₁, C₁, hC₁, hsup⟩ := node_column_ring_s_for_2_aux_rowsSup g Pr β Cg hCg
  obtain ⟨N₂, C₂, hC₂, hO9⟩ := node_column_ring_s_for_2_aux_rowO9 g Pr β Cg hCg
  obtain ⟨N₃, C₃, hC₃, hO12⟩ := node_column_ring_s_for_2_aux_rowO12 g Pr β Cg hCg
  obtain ⟨N₄, C₄, hC₄, hG5⟩ := node_column_ring_s_cyl_1_aux_rowG5 g Pr β Cg hCg
  obtain ⟨N₅, C₅, hC₅, hG4⟩ := node_column_ring_s_asm_3_aux_rowG4 g Pr β Cg hCg
  obtain ⟨Crow, hCrow⟩ : ∃ Crow : ℝ, Crow = 2 * (5 * C₁ + C₂ + C₃) + C₄ + C₅ := ⟨_, rfl⟩
  have hCrow0 : 0 ≤ Crow := by rw [hCrow]; positivity
  refine ⟨Crow, hCrow0, max (max (max N₁ N₂) (max N₃ N₄)) N₅, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA j hj1 hjM s hs' l q
  have hN₁ : N₁ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hpN
  have hN₂ : N₂ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hpN
  have hN₃ : N₃ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hpN
  have hN₄ : N₄ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hpN
  have hN₅ : N₅ ≤ p.N := le_trans (le_max_right _ _) hpN
  obtain ⟨hNpos, _, hlog1, -⟩ := node_column_ring_s_asm_5_aux_common_gauge hH hCg
  have hM1 : 1 ≤ p.M := le_trans hj1 hjM
  have hν : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hΘ : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hgr : 0 ≤ R.growth s := (hA s hs').1
  have hNa : 0 ≤ p.N ^ (-1 + p.β) := Real.rpow_nonneg hNpos.le _
  refine ⟨?_, ?_⟩
  · rw [(node_column_ring_s_for_2_aux_FtildeAbs Pr p R Nprev j l q s 0).1]
    refine (node_column_ring_s_for_2_aux_sumG0 R p.N _ j l q s
      (node_column_ring_s_cyl_2_aux_G1 R p.N _ j l q s)
      (node_column_ring_s_cyl_2_aux_G3 R hM1 p.N _ j l q s)).trans ?_
    have h5 := hG5 p hpβ hN₄ R K Nprev hH hA j hj1 hjM s hs' l q
    have h4 := hG4 p hpβ hN₅ R K Nprev hH hA j hj1 hjM s hs' l q
    have hU : 0 ≤ Real.log p.N ^ Crow * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β) := by positivity
    have e4 := node_column_ring_s_asm_5_aux_common_up hlog1 (show C₄ ≤
        Crow by rw [hCrow]; linarith) hC₄ hΘ hgr hNa
    have e5 := node_column_ring_s_asm_5_aux_common_up hlog1 (show C₅ ≤
        Crow by rw [hCrow]; linarith) hC₅ hΘ hgr hNa
    have hsum : C₄ + C₅ ≤ Crow := by rw [hCrow]; linarith
    have hprod := mul_le_mul_of_nonneg_right hsum hU
    linarith [h5.trans e4, h4.trans e5, hprod]
  · refine (node_column_ring_s_for_2_aux_FtildeAbs Pr p R Nprev j l q s 0).2.trans ?_
    have hrow : ∀ q' : Fin 2, |(Def46r.FtOTrig B R p.N (pieceFam Pr p R Nprev j) j).g l q' s 0| ≤
        B.nu κ p.N * l * ((5 * C₁ + C₂ + C₃) * Real.log p.N ^ Crow * p.thetaSeed *
          R.growth s * p.N ^ (-1 + p.β)) := by
      intro q'
      refine (node_column_ring_s_for_2_aux_sumO0 R p.N _ j l q' s
        (node_column_ring_s_cyl_2_aux_O1 R p.N _ j l q' s)
        (node_column_ring_s_cyl_2_aux_O5 R p.N _ j l q' s hH.wf hs')
        (node_column_ring_s_cyl_2_aux_O7 R p.N _ j l q' s)
        (node_column_ring_s_cyl_2_aux_O8 R p.N _ j l q' s)
        (node_column_ring_s_cyl_2_aux_O11 R p.N _ j l q' s)).trans ?_
      obtain ⟨a3, a4, a10, a13, a14⟩ := hsup p hpβ hN₁ R K Nprev hH hA j hj1 hjM s hs' l q'
      have a9 := hO9 p hpβ hN₂ R K Nprev hH hA j hj1 hjM s hs' l q'
      have a12 := hO12 p hpβ hN₃ R K Nprev hH hA j hj1 hjM s hs' l q'
      have hνl : 0 ≤ B.nu κ p.N * l := mul_nonneg hν (Nat.cast_nonneg l)
      have up : ∀ Ci : ℝ, 0 ≤ Ci → Ci ≤ Crow →
          B.nu κ p.N * l * (Ci * Real.log p.N ^ Ci * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)) ≤
            B.nu κ p.N * l * (Ci * Real.log p.N ^ Crow * p.thetaSeed *
              R.growth s * p.N ^ (-1 + p.β)) := by
        intro Ci h0 hle
        apply mul_le_mul_of_nonneg_left _ hνl
        exact node_column_ring_s_asm_5_aux_common_up hlog1 hle h0 hΘ hgr hNa
      have c1 : C₁ ≤ Crow := by rw [hCrow]; linarith
      have c2 : C₂ ≤ Crow := by rw [hCrow]; linarith
      have c3 : C₃ ≤ Crow := by rw [hCrow]; linarith
      have b3 := a3.trans (up C₁ hC₁ c1)
      have b4 := a4.trans (up C₁ hC₁ c1)
      have b10 := a10.trans (up C₁ hC₁ c1)
      have b13 := a13.trans (up C₁ hC₁ c1)
      have b14 := a14.trans (up C₁ hC₁ c1)
      have b9 := a9.trans (up C₂ hC₂ c2)
      have b12 := a12.trans (up C₃ hC₃ c3)
      have hW : 0 ≤ B.nu κ p.N * l *
          (Real.log p.N ^ Crow * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)) := by
        positivity
      linarith [b3, b4, b10, b13, b14, b9, b12, hW]
    have h0 := hrow 0
    have h1 := hrow 1
    have hW : 0 ≤ B.nu κ p.N * l *
        (Real.log p.N ^ Crow * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)) := by
      positivity
    have hc : 2 * (5 * C₁ + C₂ + C₃) ≤ Crow := by rw [hCrow]; linarith
    have hprod := mul_le_mul_of_nonneg_right hc hW
    nlinarith [h0, h1, hprod, hW]

/-- `|ν|⁻¹ (ν x) ≤ x` for `ν, x ≥ 0`. -/
private theorem timeRows_nodeColumn_ring_s_pot_0_aux_nuCancel (ν x : ℝ) (hν : 0 ≤ ν)
    (hx : 0 ≤ x) : |ν|⁻¹ * (ν * x) ≤ x := by
  rcases eq_or_lt_of_le hν with h | h
  · rw [← h]; simp [hx]
  · rw [abs_of_pos h, ← mul_assoc, inv_mul_cancel₀ h.ne', one_mul]

/-- Arithmetic putting a time-row bound into the profile form `Cb lg ^ Cb E Na rowG 2 j Θ ^ j`. -/
private theorem timeRows_nodeColumn_ring_s_pot_0_aux_toProfile (w Ci Cb lg X Θ E Na : ℝ) (j : ℕ)
    (hlg : 1 ≤ lg) (hCi : 0 ≤ Ci) (hw : 0 ≤ w)
    (hCb : w * Ci ≤ Cb) (hCiCb : Ci ≤ Cb) (hX0 : 0 ≤ X) (hXΘ : X ≤ Θ) (hE : 0 ≤ E) (hNa : 0 ≤ Na) :
    w * (Ci * lg ^ Ci * X ^ j * E * Na) ≤ (Cb * lg ^ Cb * E * Na) * (Layer.rowG 2 j * Θ ^ j) := by
  have hlgC : lg ^ Ci ≤ lg ^ Cb := Real.rpow_le_rpow_of_exponent_le hlg hCiCb
  have hXj : X ^ j ≤ Θ ^ j := pow_le_pow_left₀ hX0 hXΘ j
  have hrow : 1 ≤ Layer.rowG 2 j := by unfold Layer.rowG; exact one_le_pow₀ (by norm_num)
  have h1 : w * (Ci * lg ^ Ci * X ^ j * E * Na) = (w * Ci) * lg ^ Ci * (X ^ j * (E * Na)) := by ring
  have h2 : (Cb * lg ^ Cb * E * Na) * (Layer.rowG 2 j * Θ ^ j) =
      Cb * lg ^ Cb * (Layer.rowG 2 j * Θ ^ j * (E * Na)) := by ring
  rw [h1, h2]
  have hlg0 : 0 ≤ lg ^ Ci := Real.rpow_nonneg (by linarith) _
  have hA : (w * Ci) * lg ^ Ci ≤ Cb * lg ^ Cb :=
    mul_le_mul hCb hlgC hlg0 (le_trans (mul_nonneg hw hCi) hCb)
  have hB : X ^ j * (E * Na) ≤ Layer.rowG 2 j * Θ ^ j * (E * Na) := by
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hE hNa)
    calc X ^ j = 1 * X ^ j := (one_mul _).symm
      _ ≤ Layer.rowG 2 j * Θ ^ j := mul_le_mul hrow hXj (pow_nonneg hX0 _) (by linarith)
  exact mul_le_mul hA hB (by positivity) (le_trans (mul_nonneg (mul_nonneg hw hCi) hlg0) hA)

/-- Domination `Ci lg ^ Ci Y ≤ Cm lg ^ Cm Y`. -/
private theorem timeRows_nodeColumn_ring_s_pot_0_aux_dom (Ci Cm lg Y : ℝ)
    (hlg : 1 ≤ lg) (h0 : 0 ≤ Ci)
    (hle : Ci ≤ Cm) (hY : 0 ≤ Y) :
    Ci * lg ^ Ci * Y ≤ Cm * lg ^ Cm * Y := by
  have h1 : lg ^ Ci ≤ lg ^ Cm := Real.rpow_le_rpow_of_exponent_le hlg hle
  have h2 : 0 ≤ lg ^ Ci := Real.rpow_nonneg (by linarith) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul hle h1 h2 (h0.trans hle)) hY

/-- A sum of fourteen terms each at most `Bd` is at most `14 Bd`. -/
private theorem timeRows_nodeColumn_ring_s_pot_0_aux_sum14
    (x Bd a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 : ℝ)
    (hx : x ≤ (a1 + a2 + a3 + a4 + a5 + a6 + a7) + (b1 + b2 + b3 + b4 + b5 + b6 + b7))
    (h1 : a1 ≤ Bd) (h2 : a2 ≤ Bd) (h3 : a3 ≤ Bd) (h4 : a4 ≤ Bd) (h5 : a5 ≤ Bd)
    (h6 : a6 ≤ Bd) (h7 : a7 ≤ Bd)
    (g1 : b1 ≤ Bd) (g2 : b2 ≤ Bd) (g3 : b3 ≤ Bd) (g4 : b4 ≤ Bd) (g5 : b5 ≤ Bd) (g6 : b6 ≤ Bd)
    (g7 : b7 ≤ Bd) :
    x ≤ 14 * Bd := by linarith

set_option maxHeartbeats 800000 in
-- 315008 heartbeats: 22 `linarith`, 10 `positivity`; 372-line proof, 16-line statement
/-- Time rows of the node column: past a threshold in `N`, after `t₁` the `j'`-th time derivatives
of the swirl and vorticity envelopes of piece `n` at the node are at most
`C (log N) ^ C (L + b σ) ^ j' envScale 1 N ^ (-1 + β)`, times `ν l` for the vorticity. -/
theorem timeRows_nodeColumn_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (n : ℕ), 2 ≤ n → n ≤ p.M → ∀ (l : ℕ) (q : Fin 2), ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (fun s ↦ (piece Pr p R Nprev n).th.g l q s 0) (Icc t₁ B.τ) t| ≤
          C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^ (-1 + p.β) ∧
        |iteratedDerivWithin j' (fun s ↦ (piece Pr p R Nprev n).om.g l q s 0) (Icc t₁ B.τ) t| ≤
          B.nu κ p.N * l *
            (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ j' *
              envScale p R 1 t * p.N ^ (-1 + p.β)) := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨CG4, hCG4, NG4, hKG4⟩ := timeRows_nodeColumn_ring_s_pot_0_aux_G4 g Pr β Cg hCg
  obtain ⟨CG5, hCG5, NG5, hKG5⟩ := timeRows_nodeColumn_ring_s_pot_0_aux_G5 g Pr β Cg hCg
  obtain ⟨CO3, hCO3, NO3, hKO3⟩ := timeRows_nodeColumn_ring_s_for_2_aux_O3 g Pr β Cg hCg
  obtain ⟨CO4, hCO4, NO4, hKO4⟩ := timeRows_nodeColumn_ring_s_for_2_aux_O4 g Pr β Cg hCg
  obtain ⟨CO9, hCO9, NO9, hKO9⟩ := timeRows_nodeColumn_ring_s_for_2_aux_O9 g Pr β Cg hCg
  obtain ⟨CO10, hCO10, NO10, hKO10⟩ := timeRows_nodeColumn_ring_s_for_2_aux_O10 g Pr β Cg hCg
  obtain ⟨CO12, hCO12, NO12, hKO12⟩ := timeRows_nodeColumn_ring_s_cyl_3_aux_K3 g Pr β Cg hCg
  obtain ⟨CO13, hCO13, NO13, hKO13⟩ := timeRows_nodeColumn_ring_s_for_2_aux_O13 g Pr β Cg hCg
  obtain ⟨CO14, hCO14, NO14, hKO14⟩ := timeRows_nodeColumn_ring_s_unq_2_aux_O14 g Pr β Cg hCg
  obtain ⟨Crow, hCrow0, Ns, hSt⟩ := timeRows_nodeColumn_ring_s_pot_0_aux_static g Pr β Cg hCg
  obtain ⟨Cx, Cb, -, -, Nab, hABr⟩ := timeRows_kin_ring g β Cg hCg
  have hJS := piece_jointSmooth_ring Pr β Cg
  obtain ⟨C1, hC1def⟩ : ∃ x : ℝ, x = CG4 + CG5 := ⟨_, rfl⟩
  obtain ⟨Cm, hCmdef⟩ : ∃ x : ℝ, x = CO3 + CO4 + CO9 + CO10 + CO12 + CO13 + CO14 := ⟨_, rfl⟩
  have hC10 : 0 ≤ C1 := by rw [hC1def]; linarith
  have hCm0 : 0 ≤ Cm := by rw [hCmdef]; linarith
  obtain ⟨Cbig, hCbig⟩ : ∃ x : ℝ, x = Crow + 2 * C1 + 14 * Cm := ⟨_, rfl⟩
  have hCbig0 : 0 ≤ Cbig := by rw [hCbig]; positivity
  have hCrowle : Crow ≤ Cbig := by rw [hCbig]; linarith
  set m₀ : ℕ := Nat.floor (1 / (8 * β)) - 10
  obtain ⟨C, hCdef⟩ : ∃ x : ℝ, x =
      max (4 * Cbig * (2 : ℝ) ^ ((m₀ + 3) ^ 2) * (5 * ((2 : ℝ) + 1)) ^ (m₀ + 1)) (2 * Cg + Cbig) :=
    ⟨_, rfl⟩
  refine ⟨max C 1, le_max_right _ _,
      max (max (max (max NG4 NG5) (max NO3 NO4)) (max (max NO9 NO10) (max NO12 NO13)))
      (max (max NO14 Ns) Nab), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT hi hNL t₁ bbar ht₁ ht₁τ hB n hn2 hnM l q j' hj' t ht
  have hA8 : max (max (max NG4 NG5) (max NO3 NO4)) (max (max NO9 NO10) (max NO12 NO13)) ≤ p.N :=
    (le_max_left _ _).trans hpN
  have hB3 : max (max NO14 Ns) Nab ≤ p.N := (le_max_right _ _).trans hpN
  have hA4 : max (max NG4 NG5) (max NO3 NO4) ≤ p.N := (le_max_left _ _).trans hA8
  have hA4' : max (max NO9 NO10) (max NO12 NO13) ≤ p.N := (le_max_right _ _).trans hA8
  have hNG4 : NG4 ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hA4
  have hNG5 : NG5 ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hA4
  have hNO3 : NO3 ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hA4
  have hNO4 : NO4 ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hA4
  have hNO9 : NO9 ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hA4'
  have hNO10 : NO10 ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hA4'
  have hNO12 : NO12 ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hA4'
  have hNO13 : NO13 ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hA4'
  have hNO14 : NO14 ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hB3
  have hNs : Ns ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hB3
  have hNab : Nab ≤ p.N := (le_max_right _ _).trans hB3
  have hG := hH.gauge
  have hwf := hH.wf
  have hab := hwf.tIn_lt
  obtain ⟨hNpos, _, hlog1, _, -, -, hCRG, hTeraG, -⟩ :=
    node_column_ring_s_asm_5_aux_common_gauge hH hCg
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hL1 : 1 ≤ L := K.P_one.trans hPL
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hB 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  have hbσ : 0 ≤ bbar * B.sigma κ := mul_nonneg hbbar hσ
  have hX0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have hNa : 0 ≤ p.N ^ (-1 + p.β) := Real.rpow_nonneg hNpos.le _
  have hν : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hνl : 0 ≤ B.nu κ p.N * l := mul_nonneg hν (Nat.cast_nonneg l)
  have hm0 : p.m0 = m₀ := by change Nat.floor (1 / (8 * p.β)) - 10 = m₀; rw [hpβ]
  have henv0 : ∀ t ∈ Icc t₁ B.τ, 0 ≤ envScale p R 1 t := by
    intro t ht; unfold envScale
    exact mul_nonneg (mul_nonneg (hH.growth_pos t (hera ht)).le hth.le)
        (Real.rpow_nonneg hNpos.le _)
  have hE : envScale p R 1 t = R.growth t * p.thetaSeed := by
    unfold envScale; simp
  have hgr : 0 ≤ R.growth t := (hH.growth_pos t (hera ht)).le
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hmM : m ≤ p.M := by omega
  have hM1 : 1 ≤ p.M := hm1.trans hmM
  have hKG4' := fun q' ↦ hKG4 p hpβ hNG4 R K Nprev hH hA i L hBT hi hNL t₁ bbar ht₁ ht₁τ
      hB m hm1 hmM l q'
  have hKG5' := fun q' ↦ hKG5 p hpβ hNG5 R K Nprev hH hA i L hBT hi hNL t₁ bbar ht₁ ht₁τ
      hB m hm1 hmM l q'
  have hKO3' := fun q' ↦ hKO3 p hpβ hNO3 R K Nprev hH hA i L hBT hi hNL t₁ bbar ht₁ ht₁τ
      hB m hm1 hmM l q'
  have hKO4' := fun q' ↦ hKO4 p hpβ hNO4 R K Nprev hH hA i L hBT hi hNL t₁ bbar ht₁ ht₁τ
      hB m hm1 hmM l q'
  have hKO9' := fun q' ↦ hKO9 p hpβ hNO9 R K Nprev hH hA i L hBT hi hNL t₁ bbar ht₁ ht₁τ
      hB m hm1 hmM l q'
  have hKO10' := fun q' ↦ hKO10 p hpβ hNO10 R K Nprev hH hA i L hBT hi hNL t₁ bbar ht₁ ht₁τ
      hB m hm1 hmM l q'
  have hKO12' := fun q' ↦ hKO12 p hpβ hNO12 R K Nprev hH hA i L hBT hi hNL t₁ bbar ht₁ ht₁τ
      hB m hm1 hmM l q'
  have hKO13' := fun q' ↦ hKO13 p hpβ hNO13 R K Nprev hH hA i L hBT hi hNL t₁ bbar ht₁ ht₁τ
      hB m hm1 hmM l q'
  have hKO14' := fun q' ↦ hKO14 p hpβ hNO14 R K Nprev hH hA i L hBT hi hNL t₁ bbar ht₁ ht₁τ
      hB m hm1 hmM l q'
  obtain ⟨Θ, hΘdef⟩ : ∃ x : ℝ, x = L + bbar * B.sigma κ + K.P := ⟨_, rfl⟩
  have hXΘ : L + bbar * B.sigma κ ≤ Θ := by rw [hΘdef]; linarith
  have hΘ0 : 0 ≤ Θ := hX0.trans hXΘ
  have hΘ1 : 1 ≤ Θ := by linarith
  have hσabs : |B.sigma κ| = B.sigma κ := abs_of_nonneg hσ
  have hΘle : L + bbar * |B.sigma κ| + K.P ≤ Θ := by rw [hσabs, hΘdef]
  have hΘup : Θ ≤ ((2 : ℝ) + 1) * (L + bbar * B.sigma κ) := by rw [hΘdef]; nlinarith
  obtain ⟨U, hUdef⟩ : ∃ U : ℝ → ℝ, U = fun t ↦
      Cbig * Real.log p.N ^ Cbig * max (envScale p R 1 t) 0 * p.N ^ (-1 + p.β) := ⟨_, rfl⟩
  have hU0 : ∀ t, 0 ≤ U t := fun t ↦ by rw [hUdef]; positivity
  have hUeq : ∀ s ∈ Icc t₁ B.τ, U s = Cbig * Real.log p.N ^ Cbig * envScale p R 1 s * p.N ^
      (-1 + p.β) := by
    intro s hs; rw [hUdef]; simp only [max_eq_left (henv0 s hs)]
  have hCm1 : C1 ≤ Cbig ∧ 2 * C1 ≤ Cbig := by rw [hCbig]; constructor <;> linarith
  have hCm2 : Cm ≤ Cbig ∧ 14 * Cm ≤ Cbig := by rw [hCbig]; constructor <;> linarith
  have hHθ0 : Layer.NodeTimeRows (Icc t₁ B.τ) ((Ftilde Pr p R Nprev m).th.g l q) i 0
      (fun k m' t ↦ U t * (1 : ℝ) ^ m' * (Layer.rowG 2 k * Θ ^ k)) := by
    refine ⟨⟨1, one_pos, ((hJS p hpβ R K Nprev hH m hm1 l q).2.2.1).mono
        (Set.prod_mono hera (Set.subset_univ _))⟩, ?_⟩
    intro w hw k hk s hs
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hw)
    change |iteratedDerivWithin k (fun s ↦ (Ftilde Pr p R Nprev m).th.g l q s 0) (Icc t₁ B.τ) s| ≤ _
    obtain ⟨hsmF, hrowF⟩ := hKG4' q
    obtain ⟨hsmQ, hrowQ⟩ := hKG5' q
    have hsum :=
      (timeRows_nodeColumn_ring_s_unq_4_aux_sumTh Pr p R Nprev hM1 m l q ht₁τ hsmQ hsmF).2 k s hs
    have hF := hrowF k hk s hs
    have hQ := hrowQ k hk s hs
    have hY : 0 ≤ (L + bbar * B.sigma κ) ^ k * envScale p R 1 s * p.N ^ (-1 + p.β) := by
      have := henv0 s hs; positivity
    have hdomG : ∀ Ci : ℝ, 1 ≤ Ci → Ci ≤ C1 →
        Ci * Real.log p.N ^ Ci * (L + bbar * B.sigma κ) ^ k * envScale p R 1 s * p.N ^ (-1 + p.β) ≤
        C1 * Real.log p.N ^ C1 * (L + bbar * B.sigma κ) ^ k * envScale p R 1 s * p.N ^
          (-1 + p.β) := by
      intro Ci h1 hle
      have := timeRows_nodeColumn_ring_s_pot_0_aux_dom Ci C1 (Real.log p.N) _ hlog1
          (by linarith) hle hY
      calc Ci * Real.log p.N ^ Ci * (L + bbar * B.sigma κ) ^ k * envScale p R 1 s * p.N ^ (-1 + p.β)
          = Ci * Real.log p.N ^ Ci *
            ((L + bbar * B.sigma κ) ^ k * envScale p R 1 s * p.N ^ (-1 + p.β)) := by ring
        _ ≤ C1 * Real.log p.N ^ C1 *
            ((L + bbar * B.sigma κ) ^ k * envScale p R 1 s * p.N ^ (-1 + p.β)) := this
        _ = _ := by ring
    have dF := hdomG CG4 hCG4 (by rw [hC1def]; linarith)
    have dQ := hdomG CG5 hCG5 (by rw [hC1def]; linarith)
    have hpro := timeRows_nodeColumn_ring_s_pot_0_aux_toProfile 2 C1 Cbig (Real.log p.N)
        (L + bbar * B.sigma κ) Θ
      (envScale p R 1 s) (p.N ^ (-1 + p.β)) k hlog1 hC10 (by norm_num) hCm1.2 hCm1.1 hX0 hXΘ
        (henv0 s hs) hNa
    change _ ≤ U s * (1 : ℝ) ^ ([] : List (Fin 2)).length * (Layer.rowG 2 k * Θ ^ k)
    rw [List.length_nil, pow_zero, mul_one, hUeq s hs]
    linarith [hsum, hF.trans dF, hQ.trans dQ, hpro]
  have hHω0 : Layer.NodeTimeRows (Icc t₁ B.τ) ((Ftilde Pr p R Nprev m).om.g l q) i 0
      (fun k m' t ↦ (B.nu κ p.N * l * U t) * (1 : ℝ) ^ m' * (Layer.rowG 2 k * Θ ^ k)) := by
    refine ⟨⟨1, one_pos, ((hJS p hpβ R K Nprev hH m hm1 l q).2.2.2).mono
        (Set.prod_mono hera (Set.subset_univ _))⟩, ?_⟩
    intro w hw k hk s hs
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hw)
    change |iteratedDerivWithin k (fun s ↦ (Ftilde Pr p R Nprev m).om.g l q s 0) (Icc t₁ B.τ) s| ≤ _
    have hsum := (timeRows_nodeColumn_ring_s_unq_4_aux_sumOm Pr p R Nprev hwf m l q ht₁τ hera
      (fun q' ↦ (hKO12' q').1) (fun q' ↦ (hKO13' q').1) (fun q' ↦ (hKO3' q').1)
        (fun q' ↦ (hKO4' q').1)
      (fun q' ↦ (hKO9' q').1) (fun q' ↦ (hKO10' q').1) (fun q' ↦ (hKO14' q').1)).2 k s hs
    rw [Fin.sum_univ_two] at hsum
    have hY : 0 ≤ (L + bbar * B.sigma κ) ^ k * envScale p R 1 s * p.N ^ (-1 + p.β) := by
      have := henv0 s hs; positivity
    have hdomK : ∀ Ci : ℝ, 1 ≤ Ci → Ci ≤ Cm →
        B.nu κ p.N * l * (Ci * Real.log p.N ^ Ci * (L + bbar * B.sigma κ) ^ k *
          envScale p R 1 s * p.N ^ (-1 + p.β)) ≤
        B.nu κ p.N * l * (Cm * Real.log p.N ^ Cm * (L + bbar * B.sigma κ) ^ k *
          envScale p R 1 s * p.N ^ (-1 + p.β)) := by
      intro Ci h1 hle
      refine mul_le_mul_of_nonneg_left ?_ hνl
      have := timeRows_nodeColumn_ring_s_pot_0_aux_dom Ci Cm (Real.log p.N) _ hlog1
          (by linarith) hle hY
      calc Ci * Real.log p.N ^ Ci * (L + bbar * B.sigma κ) ^ k * envScale p R 1 s * p.N ^ (-1 + p.β)
          = Ci * Real.log p.N ^ Ci *
            ((L + bbar * B.sigma κ) ^ k * envScale p R 1 s * p.N ^ (-1 + p.β)) := by ring
        _ ≤ Cm * Real.log p.N ^ Cm *
            ((L + bbar * B.sigma κ) ^ k * envScale p R 1 s * p.N ^ (-1 + p.β)) := this
        _ = _ := by ring
    have hpro := timeRows_nodeColumn_ring_s_pot_0_aux_toProfile 14 Cm Cbig (Real.log p.N)
        (L + bbar * B.sigma κ) Θ
      (envScale p R 1 s) (p.N ^ (-1 + p.β)) k hlog1 hCm0 (by norm_num) hCm2.2 hCm2.1 hX0 hXΘ
        (henv0 s hs) hNa
    have hpro' := mul_le_mul_of_nonneg_left hpro hνl
    have a12 := (hKO12' 0).2 k hk s hs
    have b12 := (hKO12' 1).2 k hk s hs
    have a3 := (hKO3' 0).2 k hk s hs
    have b3 := (hKO3' 1).2 k hk s hs
    have a4 := (hKO4' 0).2 k hk s hs
    have b4 := (hKO4' 1).2 k hk s hs
    have a9 := (hKO9' 0).2 k hk s hs
    have b9 := (hKO9' 1).2 k hk s hs
    have a10 := (hKO10' 0).2 k hk s hs
    have b10 := (hKO10' 1).2 k hk s hs
    have a13 := (hKO13' 0).2 k hk s hs
    have b13 := (hKO13' 1).2 k hk s hs
    have a14 := (hKO14' 0).2 k hk s hs
    have b14 := (hKO14' 1).2 k hk s hs
    have c3 : CO3 ≤ Cm := by rw [hCmdef]; linarith
    have c4 : CO4 ≤ Cm := by rw [hCmdef]; linarith
    have c9 : CO9 ≤ Cm := by rw [hCmdef]; linarith
    have c10 : CO10 ≤ Cm := by rw [hCmdef]; linarith
    have c12 : CO12 ≤ Cm := by rw [hCmdef]; linarith
    have c13 : CO13 ≤ Cm := by rw [hCmdef]; linarith
    have c14 : CO14 ≤ Cm := by rw [hCmdef]; linarith
    change _ ≤ B.nu κ p.N * l * U s * (1 : ℝ) ^ ([] : List (Fin 2)).length *
        (Layer.rowG 2 k * Θ ^ k)
    rw [List.length_nil, pow_zero, mul_one, hUeq s hs]
    have h14 := timeRows_nodeColumn_ring_s_pot_0_aux_sum14 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsum
      (a12.trans (hdomK CO12 hCO12 c12)) (a13.trans (hdomK CO13 hCO13 c13))
        (a3.trans (hdomK CO3 hCO3 c3)) (a4.trans (hdomK CO4 hCO4 c4))
      (a9.trans (hdomK CO9 hCO9 c9)) (a10.trans (hdomK CO10 hCO10 c10))
        (a14.trans (hdomK CO14 hCO14 c14))
      (b12.trans (hdomK CO12 hCO12 c12)) (b13.trans (hdomK CO13 hCO13 c13))
        (b3.trans (hdomK CO3 hCO3 c3)) (b4.trans (hdomK CO4 hCO4 c4))
      (b9.trans (hdomK CO9 hCO9 c9)) (b10.trans (hdomK CO10 hCO10 c10))
        (b14.trans (hdomK CO14 hCO14 c14))
    have hre :
        14 * (B.nu κ p.N * l * (Cm * Real.log p.N ^ Cm * (L + bbar * B.sigma κ) ^ k *
          envScale p R 1 s * p.N ^ (-1 + p.β)))
        = B.nu κ p.N * l * (14 * (Cm * Real.log p.N ^ Cm * (L + bbar * B.sigma κ) ^ k *
          envScale p R 1 s * p.N ^ (-1 + p.β))) := by ring
    rw [hre] at h14
    have hfin := h14.trans hpro'
    linarith [hfin]
  have hHθ : Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Layer.Pres2.neg (Ftilde Pr p R Nprev m)).th.g l q) i 0
      (fun k m' t ↦ U t * (1 : ℝ) ^ m' * (Layer.rowG 2 k * Θ ^ k)) :=
    Layer.nodeRows_presNeg ht₁τ (Ftilde Pr p R Nprev m).th l q hHθ0
  have hHω : Layer.NodeTimeRows (Icc t₁ B.τ)
      ((Layer.Pres2.neg (Ftilde Pr p R Nprev m)).om.g l q) i 0
      (fun k m' t ↦ (B.nu κ p.N * l * U t) * (1 : ℝ) ^ m' * (Layer.rowG 2 k * Θ ^ k)) :=
    Layer.nodeRows_presNeg ht₁τ (Ftilde Pr p R Nprev m).om l q hHω0
  clear hHθ0 hHω0
  have hJ := fun l' q' ↦ hJS p hpβ R K Nprev hH m hm1 l' q'
  have hthH : ∀ (l' : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (Layer.Pres2.neg (Ftilde Pr p R Nprev m)).th.g l' sl z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) := fun l' sl ↦ (hJ l' sl).2.2.1.neg
  have homH : ∀ (l' : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (Layer.Pres2.neg (Ftilde Pr p R Nprev m)).om.g l' sl z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) := fun l' sl ↦ (hJ l' sl).2.2.2.neg
  have hABs := (hABr p hpβ hNab R K Nprev hH hA i L hBT).2.1
  obtain ⟨S0, hS0def⟩ : ∃ x : ℝ, x = Cbig * Real.log p.N ^ Cbig * p.thetaSeed * p.N ^ (-1 + p.β) :=
    ⟨_, rfl⟩
  have hS00 : 0 ≤ S0 := by rw [hS0def]; positivity
  have hstat : ∀ s ∈ Icc B.tIn B.τ,
      |(Ftilde Pr p R Nprev m).th.g l q s 0| ≤ R.growth s * S0 ∧
      |(Ftilde Pr p R Nprev m).om.g l q s 0| ≤ R.growth s * (B.nu κ p.N * l * S0) := by
    intro s hs
    obtain ⟨h1, h2⟩ := hSt p hpβ hNs R K Nprev hH hA m hm1 hmM s hs l q
    have hgs : 0 ≤ R.growth s := (hH.growth_pos s hs).le
    have hY : 0 ≤ p.thetaSeed * R.growth s * p.N ^ (-1 + p.β) := by positivity
    have hd := timeRows_nodeColumn_ring_s_pot_0_aux_dom Crow Cbig (Real.log p.N) _ hlog1
        hCrow0 hCrowle hY
    have e1 : Crow * Real.log p.N ^ Crow * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β) =
        Crow * Real.log p.N ^ Crow * (p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)) := by ring
    have e2 : R.growth s * S0 =
        Cbig * Real.log p.N ^ Cbig * (p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)) := by
      rw [hS0def]; ring
    rw [e1] at h1 h2
    refine ⟨by rw [e2]; exact h1.trans hd, ?_⟩
    calc |(Ftilde Pr p R Nprev m).om.g l q s 0| ≤
          B.nu κ p.N * l * (Crow * Real.log p.N ^ Crow *
            (p.thetaSeed * R.growth s * p.N ^ (-1 + p.β))) := h2
      _ ≤ B.nu κ p.N * l * (Cbig * Real.log p.N ^ Cbig *
          (p.thetaSeed * R.growth s * p.N ^ (-1 + p.β))) :=
          mul_le_mul_of_nonneg_left hd hνl
      _ = R.growth s * (B.nu κ p.N * l * S0) := by rw [hS0def]; ring
  have hSθ : ∀ s ∈ Icc B.tIn B.τ, ∀ v : List (Fin 2), v.length ≤ 0 →
      |iteratedPartialDeriv v ((Layer.Pres2.neg (Ftilde Pr p R Nprev m)).th.coef l q s) 0| ≤
          R.growth s * (fun _ : ℕ ↦ S0) v.length := by
    intro s hs v hv
    obtain rfl : v = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hv)
    change |((Layer.Pres2.neg (Ftilde Pr p R Nprev m)).th.coef l q s) 0| ≤ R.growth s * S0
    by_cases hl : l ≤ (Ftilde Pr p R Nprev m).th.L
    · have e1 : (Layer.Pres2.neg (Ftilde Pr p R Nprev m)).th.coef l q s 0 =
          -((Ftilde Pr p R Nprev m).th.g l q s 0) := by
        simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
      rw [e1, abs_neg]; exact (hstat s hs).1
    · have e1 : (Layer.Pres2.neg (Ftilde Pr p R Nprev m)).th.coef l q s 0 = 0 := by
        simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
      rw [e1, abs_zero]; exact mul_nonneg (hH.growth_pos s hs).le hS00
  have hSω : ∀ s ∈ Icc B.tIn B.τ, ∀ v : List (Fin 2), v.length ≤ 0 →
      |iteratedPartialDeriv v ((Layer.Pres2.neg (Ftilde Pr p R Nprev m)).om.coef l q s) 0| ≤
        R.growth s * (fun _ : ℕ ↦ B.nu κ p.N * l * S0) v.length := by
    intro s hs v hv
    obtain rfl : v = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hv)
    change |((Layer.Pres2.neg (Ftilde Pr p R Nprev m)).om.coef l q s) 0| ≤
        R.growth s * (B.nu κ p.N * l * S0)
    by_cases hl : l ≤ (Ftilde Pr p R Nprev m).om.L
    · have e1 : (Layer.Pres2.neg (Ftilde Pr p R Nprev m)).om.coef l q s 0 =
          -((Ftilde Pr p R Nprev m).om.g l q s 0) := by
        simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
      rw [e1, abs_neg]; exact (hstat s hs).2
    · have e1 : (Layer.Pres2.neg (Ftilde Pr p R Nprev m)).om.coef l q s 0 = 0 := by
        simp [Layer.Pres2.neg, Analysis.Pres.neg, Analysis.Pres.coef, hl]
      rw [e1, abs_zero]; exact mul_nonneg (hH.growth_pos s hs).le (mul_nonneg hνl hS00)
  have hUω0 : ∀ t, 0 ≤ B.nu κ p.N * l * U t := fun t ↦ mul_nonneg hνl (hU0 t)
  have hNP := nodeRows_nextPiece_ring p R K hH hA hBT hABs ht₁' ht₁τ hbbar hB p.N
      (Layer.Pres2.neg (Ftilde Pr p R Nprev m))
    hthH homH l q 0 (c := 2) (Λ := 1) (by norm_num) zero_le_one hΘle hΘ1 hU0 hUω0 hHθ
      hHω (fun _ ↦ hS00)
    (fun _ ↦ mul_nonneg hνl hS00) hSθ hSω
  clear hHθ hHω hSθ hSω hthH homH
  have hpiece := nodeRows_piece_ring_s_pot_0_aux_pieceSucc Pr p R Nprev m hm1
  rw [hpiece]
  obtain ⟨hrθ, hrω⟩ := hNP
  have hθrow := hrθ.2 [] le_rfl j' hj' t ht
  have hωrow := hrω.2 [] le_rfl j' hj' t ht
  clear hrθ hrω
  have hθrow' : |iteratedDerivWithin j' (fun s ↦
      (duhamel R p.N (Layer.Pres2.neg (Ftilde Pr p R Nprev m))).th.g l q s 0) (Icc t₁ B.τ) t| ≤
      (K.Tera * (|K.CR'| * R.growth t * (2 * p.gammaStar) ^ 0 *
        (S0 + |B.nu κ p.N * l|⁻¹ * (B.nu κ p.N * l * S0))) +
          (U t + |B.nu κ p.N * l|⁻¹ * (B.nu κ p.N * l * U t)) * (1 : ℝ) ^ 0) * Layer.rowG 2 j' *
        ((4 * (((0 : ℕ) : ℝ) + 1) + 1) * Θ) ^ j' := hθrow
  have hωrow' : |iteratedDerivWithin j' (fun s ↦
      (duhamel R p.N (Layer.Pres2.neg (Ftilde Pr p R Nprev m))).om.g l q s 0) (Icc t₁ B.τ) t| ≤
      |B.nu κ p.N * l| *
          ((K.Tera * (|K.CR'| * R.growth t * (2 * p.gammaStar) ^ 0 *
            (S0 + |B.nu κ p.N * l|⁻¹ * (B.nu κ p.N * l * S0))) +
          (U t + |B.nu κ p.N * l|⁻¹ * (B.nu κ p.N * l * U t)) * (1 : ℝ) ^ 0) * Layer.rowG 2 j' *
        ((4 * (((0 : ℕ) : ℝ) + 1) + 1) * Θ) ^ j') := hωrow
  clear hθrow hωrow
  have hCRabs : |K.CR'| ≤ p.gauge Cg := by
    have htIn : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hab.le⟩
    have hg1 : R.growth B.tIn = 1 := by
      change (R.Rhat B.tIn B.tIn (e 0)) 0 = 1
      rw [R.prop.init B.tIn htIn]; simp [e]
    have hCR1 : 1 ≤ K.CR' := by
      have h := hH.propagator B.tIn htIn B.tIn htIn le_rfl
      rw [hg1, mul_one, mul_one, R.prop.init B.tIn htIn, ContinuousLinearMap.norm_id] at h
      exact h
    rw [abs_of_pos (by linarith)]; exact hCRG
  have hj'm : j' ≤ m₀ + 1 := by rw [← hm0]; omega
  have hUt := hUeq t ht
  have hEnn := henv0 t ht
  have hSb : R.growth t * S0 ≤ Cbig * Real.log p.N ^ Cbig * envScale p R 1 t * p.N ^
      (-1 + p.β) := by
    rw [hS0def, hE]; apply le_of_eq; ring
  have hSωb : |B.nu κ p.N * l|⁻¹ * (R.growth t * (B.nu κ p.N * l * S0)) ≤
      Cbig * Real.log p.N ^ Cbig * envScale p R 1 t * p.N ^ (-1 + p.β) := by
    rw [show R.growth t * (B.nu κ p.N * l * S0) = B.nu κ p.N * l * (R.growth t * S0) by ring]
    exact (timeRows_nodeColumn_ring_s_pot_0_aux_nuCancel _ _ hνl (mul_nonneg hgr hS00)).trans hSb
  have haHb : U t ≤ Cbig * Real.log p.N ^ Cbig * envScale p R 1 t * p.N ^ (-1 + p.β) := le_of_eq hUt
  have haHωb : |B.nu κ p.N * l|⁻¹ * (B.nu κ p.N * l * U t) ≤
      Cbig * Real.log p.N ^ Cbig * envScale p R 1 t * p.N ^ (-1 + p.β) :=
    (timeRows_nodeColumn_ring_s_pot_0_aux_nuCancel _ _ hνl (hU0 t)).trans haHb
  have hCF := timeRows_nodeColumn_ring_s_unq_4_aux_closedForm p K Cg 2 Cbig hCg (by norm_num) hCbig0
      hlog1 hTeraG hCRabs
    (γpow := (2 * p.gammaStar) ^ 0) (Λpow := (1 : ℝ) ^ 0)
      (A := 4 * (((0 : ℕ) : ℝ) + 1) + 1) (Θ := Θ)
    hL1 hbσ hgr hS00 (mul_nonneg hνl hS00) (hU0 t) (inv_nonneg.2 (abs_nonneg _))
      (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hΘ0 hΘup hEnn hSb hSωb haHb
      haHωb m₀ j' hj'm
  rw [← hCdef] at hCF
  have hC0 : 0 ≤ C := by rw [hCdef]; exact le_trans (by positivity) (le_max_right _ _)
  have hY : 0 ≤ (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^ (-1 + p.β) := by positivity
  have hup := timeRows_nodeColumn_ring_s_pot_0_aux_dom C (max C 1) (Real.log p.N) _ hlog1 hC0
      (le_max_left _ _) hY
  have e3 : ∀ D : ℝ, D * Real.log p.N ^ D * (L + bbar * B.sigma κ) ^ j' * envScale p R 1 t *
      p.N ^ (-1 + p.β) =
      D * Real.log p.N ^ D * ((L + bbar * B.sigma κ) ^ j' * envScale p R 1 t * p.N ^ (-1 + p.β)) :=
        fun D ↦ by ring
  rw [e3 C] at hCF
  rw [e3 (max C 1)]
  refine ⟨hθrow'.trans (hCF.trans hup), hωrow'.trans ?_⟩
  have hfin := mul_le_mul_of_nonneg_left (hCF.trans hup) (abs_nonneg (B.nu κ p.N * l))
  rw [abs_of_nonneg hνl] at hfin ⊢
  exact hfin

end Layer
end Ring
end EulerBlowup
