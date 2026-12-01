/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Layer.TimeRates.NodeColumnB.NodeRows

/-!
# Time rows of the node column, forces at the node

Helpers for `timeRows_nodeColumn_ring`: the swirl force of a piece at the node is at most rows G4
and G5 in each time derivative (`timeRows_nodeColumn_ring_s_unq_4_aux_sumTh`), and the vorticity
force is at most the sum of the rows that survive there
(`timeRows_nodeColumn_ring_s_unq_4_aux_sumOm`). The node jets of the pieces are in
`EulerBlowup.Layer.TimeRates.NodeColumnB.Jets`, their node rows and the closed form of the
bound in `EulerBlowup.Layer.TimeRates.NodeColumnB.NodeRows`.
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

/-- Time derivatives at the node of a sum of presentations are at most the sum. -/
private theorem timeRows_nodeColumn_ring_s_unq_4_aux_addD (P Q : Analysis.Pres) (l : ℕ) (q : Fin 2)
    {a b : ℝ} (hab : a < b)
    (hP : ContDiffOn ℝ ∞ (fun s ↦ P.g l q s 0) (Icc a b))
    (hQ : ContDiffOn ℝ ∞ (fun s ↦ Q.g l q s 0) (Icc a b)) :
    ContDiffOn ℝ ∞ (fun s ↦ (Analysis.Pres.add P Q).g l q s 0) (Icc a b) ∧
    ∀ (j' : ℕ), ∀ t ∈ Icc a b,
      |iteratedDerivWithin j' (fun s ↦ (Analysis.Pres.add P Q).g l q s 0) (Icc a b) t| ≤
      |iteratedDerivWithin j' (fun s ↦ P.g l q s 0) (Icc a b) t| +
          |iteratedDerivWithin j' (fun s ↦ Q.g l q s 0) (Icc a b) t| := by
  set cP : ℝ := if l ≤ P.L then 1 else 0 with hcP
  set cQ : ℝ := if l ≤ Q.L then 1 else 0 with hcQ
  have e : (fun s ↦ (Analysis.Pres.add P Q).g l q s 0) = fun s ↦
      cP * P.g l q s 0 + cQ * Q.g l q s 0 := by
    funext s
    change P.coef l q s 0 + Q.coef l q s 0 = _
    unfold Analysis.Pres.coef
    rw [hcP, hcQ]; split_ifs <;> simp
  have hcP1 : |cP| ≤ 1 := by rw [hcP]; split_ifs <;> simp
  have hcQ1 : |cQ| ≤ 1 := by rw [hcQ]; split_ifs <;> simp
  have hU := uniqueDiffOn_Icc hab
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  refine ⟨by
      rw [e]; exact ((contDiffOn_const (c := cP)).mul hP).add ((contDiffOn_const (c := cQ)).mul hQ),
    fun j' t ht ↦ ?_⟩
  rw [e]
  have hf : ContDiffWithinAt ℝ (j' : ℕ∞) (fun s ↦ cP * P.g l q s 0) (Icc a b) t :=
    (((contDiffOn_const (c := cP)).mul hP) t ht).of_le (hle j')
  have hg : ContDiffWithinAt ℝ (j' : ℕ∞) (fun s ↦ cQ * Q.g l q s 0) (Icc a b) t :=
    (((contDiffOn_const (c := cQ)).mul hQ) t ht).of_le (hle j')
  rw [iteratedDerivWithin_fun_add ht hU hf hg,
    show (fun s ↦ cP * P.g l q s 0) = fun s ↦ cP * (fun s ↦ P.g l q s 0) s from rfl,
    iteratedDerivWithin_const_mul ht hU cP ((hP t ht).of_le (hle j')),
    show (fun s ↦ cQ * Q.g l q s 0) = fun s ↦ cQ * (fun s ↦ Q.g l q s 0) s from rfl,
    iteratedDerivWithin_const_mul ht hU cQ ((hQ t ht).of_le (hle j'))]
  calc |cP * iteratedDerivWithin j' (fun s ↦ P.g l q s 0) (Icc a b) t +
        cQ * iteratedDerivWithin j' (fun s ↦ Q.g l q s 0) (Icc a b) t|
      ≤ |cP| * |iteratedDerivWithin j' (fun s ↦ P.g l q s 0) (Icc a b) t| +
        |cQ| * |iteratedDerivWithin j' (fun s ↦ Q.g l q s 0) (Icc a b) t| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 * |iteratedDerivWithin j' (fun s ↦ P.g l q s 0) (Icc a b) t| +
        1 * |iteratedDerivWithin j' (fun s ↦ Q.g l q s 0) (Icc a b) t| :=
        add_le_add (mul_le_mul_of_nonneg_right hcP1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hcQ1 (abs_nonneg _))
    _ = _ := by ring

/-- The swirl force of piece `j` at the node is at most rows G4 and G5 in each time derivative. -/
theorem timeRows_nodeColumn_ring_s_unq_4_aux_sumTh (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (hM : 1 ≤ p.M) (j l : ℕ) (q : Fin 2)
    {t₁ τ : ℝ} (hτ : t₁ < τ)
    (hquad : ContDiffOn ℝ ∞ (fun s ↦
      (Def46r.FtG_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ τ))
    (hfrozen : ContDiffOn ℝ ∞ (fun s ↦
      (Def46r.FtG_frozen B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ τ)) :
    ContDiffOn ℝ ∞ (fun s ↦ (Ftilde Pr p R Nprev j).th.g l q s 0) (Icc t₁ τ) ∧
    ∀ (j' : ℕ), ∀ t ∈ Icc t₁ τ,
      |iteratedDerivWithin j' (fun s ↦ (Ftilde Pr p R Nprev j).th.g l q s 0) (Icc t₁ τ) t| ≤
        |iteratedDerivWithin j' (fun s ↦
            (Def46r.FtG_frozen B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ τ) t| +
        |iteratedDerivWithin j' (fun s ↦
            (Def46r.FtG_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0) (Icc t₁ τ) t| := by
  set Z := pieceFam Pr p R Nprev j
  have hth : (fun s ↦ (Ftilde Pr p R Nprev j).th.g l q s 0) = fun s ↦
      (Def46r.FtG B R p.N Z j).g l q s 0 := rfl
  have htay0 : (fun s ↦ (Def46r.FtG_taylor B R p.N Z j).g l q s 0) = fun _ ↦ (0 : ℝ) :=
    funext fun s ↦ node_column_ring_s_cyl_2_aux_G3 R hM p.N Z j l q s
  have htr0 : (fun s ↦ (Def46r.FtG_transport B R p.N Z j).g l q s 0) = fun _ ↦ (0 : ℝ) :=
    funext fun s ↦ node_column_ring_s_cyl_2_aux_G1 R p.N Z j l q s
  have htay : ContDiffOn ℝ ∞ (fun s ↦ (Def46r.FtG_taylor B R p.N Z j).g l q s 0) (Icc t₁ τ) := by
    rw [htay0]; exact contDiffOn_const
  have htr : ContDiffOn ℝ ∞ (fun s ↦ (Def46r.FtG_transport B R p.N Z j).g l q s 0) (Icc t₁ τ) := by
    rw [htr0]; exact contDiffOn_const
  have hz : ∀ j' t, iteratedDerivWithin j' (fun _ : ℝ ↦ (0 : ℝ)) (Icc t₁ τ) t = 0 := fun j' t ↦ by
    norm_num
  obtain ⟨h1c, h1⟩ := timeRows_nodeColumn_ring_s_unq_4_aux_addD _ _ l q hτ hquad htay
  obtain ⟨h2c, h2⟩ := timeRows_nodeColumn_ring_s_unq_4_aux_addD _ _ l q hτ h1c hfrozen
  obtain ⟨h3c, h3⟩ := timeRows_nodeColumn_ring_s_unq_4_aux_addD _ _ l q hτ h2c htr
  refine ⟨by rw [hth]; exact h3c, fun j' t ht ↦ ?_⟩
  rw [hth]
  have e1 := h3 j' t ht; have e2 := h2 j' t ht; have e3 := h1 j' t ht
  rw [htr0, hz] at e1; rw [htay0, hz] at e3
  change |iteratedDerivWithin j' (fun s ↦
      (Analysis.Pres.add (Analysis.Pres.add
        (Analysis.Pres.add (Def46r.FtG_quad B R p.N Z j) (Def46r.FtG_taylor B R p.N Z j))
    (Def46r.FtG_frozen B R p.N Z j)) (Def46r.FtG_transport B R p.N Z j)).g l q s 0)
      (Icc t₁ τ) t| ≤ _
  rw [abs_zero] at e1 e3
  linarith

/-- The vorticity force of piece `j` at the node is at most the sum of the rows that survive there
in each time derivative. -/
theorem timeRows_nodeColumn_ring_s_unq_4_aux_sumOm (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (hW : B.WellFormed) (j l : ℕ) (q : Fin 2) {t₁ τ : ℝ}
    (hτ : t₁ < τ) (hJ : Icc t₁ τ ⊆ Icc B.tIn B.τ)
    (hq : ∀ q' : Fin 2, ContDiffOn ℝ ∞ (fun s ↦
      (Def46r.FtO_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q' s 0) (Icc t₁ τ))
    (hsq : ∀ q' : Fin 2, ContDiffOn ℝ ∞ (fun s ↦
      (Def46r.FtO_stretchQuad B R p.N (pieceFam Pr p R Nprev j) j).g l q' s 0) (Icc t₁ τ))
    (hH : ∀ q' : Fin 2, ContDiffOn ℝ ∞ (fun s ↦
      (Def46r.FtO_Hline B R p.N (pieceFam Pr p R Nprev j) j).g l q' s 0) (Icc t₁ τ))
    (hadv : ∀ q' : Fin 2, ContDiffOn ℝ ∞ (fun s ↦
      (Def46r.FtO_advTaylor B R p.N (pieceFam Pr p R Nprev j) j).g l q' s 0) (Icc t₁ τ))
    (hte : ∀ q' : Fin 2, ContDiffOn ℝ ∞ (fun s ↦
      (Def46r.FtO_torqueEnv B R p.N (pieceFam Pr p R Nprev j) j).g l q' s 0) (Icc t₁ τ))
    (hgz : ∀ q' : Fin 2, ContDiffOn ℝ ∞ (fun s ↦
      (Def46r.FtO_gzNodal B R p.N (pieceFam Pr p R Nprev j) j).g l q' s 0) (Icc t₁ τ))
    (hbil : ∀ q' : Fin 2, ContDiffOn ℝ ∞ (fun s ↦
      (Def46r.FtO_bilinear B R p.N (pieceFam Pr p R Nprev j) j).g l q' s 0) (Icc t₁ τ)) :
    ContDiffOn ℝ ∞ (fun s ↦ (Ftilde Pr p R Nprev j).om.g l q s 0) (Icc t₁ τ) ∧
    ∀ (j' : ℕ), ∀ t ∈ Icc t₁ τ,
      |iteratedDerivWithin j' (fun s ↦ (Ftilde Pr p R Nprev j).om.g l q s 0) (Icc t₁ τ) t| ≤
        ∑ q' : Fin 2,
          (|iteratedDerivWithin j' (fun s ↦
            (Def46r.FtO_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q' s 0) (Icc t₁ τ) t| +
           |iteratedDerivWithin j' (fun s ↦
               (Def46r.FtO_stretchQuad B R p.N (pieceFam Pr p R Nprev j) j).g l q' s 0)
               (Icc t₁ τ) t| +
           |iteratedDerivWithin j' (fun s ↦
               (Def46r.FtO_Hline B R p.N (pieceFam Pr p R Nprev j) j).g l q' s 0) (Icc t₁ τ) t| +
           |iteratedDerivWithin j' (fun s ↦
               (Def46r.FtO_advTaylor B R p.N (pieceFam Pr p R Nprev j) j).g l q' s 0)
               (Icc t₁ τ) t| +
           |iteratedDerivWithin j' (fun s ↦
               (Def46r.FtO_torqueEnv B R p.N (pieceFam Pr p R Nprev j) j).g l q' s 0)
               (Icc t₁ τ) t| +
           |iteratedDerivWithin j' (fun s ↦
               (Def46r.FtO_gzNodal B R p.N (pieceFam Pr p R Nprev j) j).g l q' s 0) (Icc t₁ τ) t| +
           |iteratedDerivWithin j' (fun s ↦
               (Def46r.FtO_bilinear B R p.N (pieceFam Pr p R Nprev j) j).g l q' s 0)
               (Icc t₁ τ) t|) := by
  set Z := pieceFam Pr p R Nprev j
  have hz : ∀ j' t, iteratedDerivWithin j' (fun _ : ℝ ↦ (0 : ℝ)) (Icc t₁ τ) t = 0 := fun j' t ↦ by
    norm_num
  have htrig : ∀ q' : Fin 2,
      ContDiffOn ℝ ∞ (fun s ↦ (Def46r.FtOTrig B R p.N Z j).g l q' s 0) (Icc t₁ τ) ∧
      ∀ (j' : ℕ), ∀ t ∈ Icc t₁ τ,
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtOTrig B R p.N Z j).g l q' s 0) (Icc t₁ τ) t| ≤
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_quad B R p.N Z j).g l q' s 0) (Icc t₁ τ) t| +
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_stretchQuad B R p.N Z j).g l q' s 0)
            (Icc t₁ τ) t| +
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_Hline B R p.N Z j).g l q' s 0) (Icc t₁ τ) t| +
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_advTaylor B R p.N Z j).g l q' s 0)
            (Icc t₁ τ) t| +
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_torqueEnv B R p.N Z j).g l q' s 0)
            (Icc t₁ τ) t| +
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_gzNodal B R p.N Z j).g l q' s 0)
            (Icc t₁ τ) t| +
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_bilinear B R p.N Z j).g l q' s 0)
            (Icc t₁ τ) t| := by
    intro q'
    have hO1 : (fun s ↦ (Def46r.FtO_transport B R p.N Z j).g l q' s 0) = fun _ ↦ (0 : ℝ) :=
      funext fun s ↦ node_column_ring_s_cyl_2_aux_O1 R p.N Z j l q' s
    have hO7 : (fun s ↦ (Def46r.FtO_torqueJet B R p.N Z j).g l q' s 0) = fun _ ↦ (0 : ℝ) :=
      funext fun s ↦ node_column_ring_s_cyl_2_aux_O7 R p.N Z j l q' s
    have hO8 : (fun s ↦ (Def46r.FtO_torqueCurv B R p.N Z j).g l q' s 0) = fun _ ↦ (0 : ℝ) :=
      funext fun s ↦ node_column_ring_s_cyl_2_aux_O8 R p.N Z j l q' s
    have hO11 : (fun s ↦ (Def46r.FtO_gzTaylor B R p.N Z j).g l q' s 0) = fun _ ↦ (0 : ℝ) :=
      funext fun s ↦ node_column_ring_s_cyl_2_aux_O11 R p.N Z j l q' s
    have hO5 : Set.EqOn (fun s ↦ (Def46r.FtO_stretchV B R p.N Z j).g l q' s 0)
        (fun _ ↦ (0 : ℝ)) (Icc t₁ τ) :=
      fun s hs ↦ node_column_ring_s_cyl_2_aux_O5 R p.N Z j l q' s hW (hJ hs)
    have cO1 : ContDiffOn ℝ ∞ (fun s ↦ (Def46r.FtO_transport B R p.N Z j).g l q' s 0)
        (Icc t₁ τ) := by rw [hO1]; exact contDiffOn_const
    have cO7 : ContDiffOn ℝ ∞ (fun s ↦ (Def46r.FtO_torqueJet B R p.N Z j).g l q' s 0)
        (Icc t₁ τ) := by rw [hO7]; exact contDiffOn_const
    have cO8 : ContDiffOn ℝ ∞ (fun s ↦ (Def46r.FtO_torqueCurv B R p.N Z j).g l q' s 0)
        (Icc t₁ τ) := by rw [hO8]; exact contDiffOn_const
    have cO11 : ContDiffOn ℝ ∞ (fun s ↦ (Def46r.FtO_gzTaylor B R p.N Z j).g l q' s 0)
        (Icc t₁ τ) := by rw [hO11]; exact contDiffOn_const
    have cO5 : ContDiffOn ℝ ∞ (fun s ↦ (Def46r.FtO_stretchV B R p.N Z j).g l q' s 0) (Icc t₁ τ) :=
      contDiffOn_const.congr hO5
    have zO5 : ∀ j', ∀ t ∈ Icc t₁ τ,
        iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_stretchV B R p.N Z j).g l q' s 0)
        (Icc t₁ τ) t = 0 :=
      fun j' t ht ↦ by rw [iteratedDerivWithin_congr hO5 ht, hz]
    obtain ⟨c1, b1⟩ := timeRows_nodeColumn_ring_s_unq_4_aux_addD _ _ l q' hτ (hq q') (hsq q')
    obtain ⟨c2, b2⟩ := timeRows_nodeColumn_ring_s_unq_4_aux_addD _ _ l q' hτ c1 (hH q')
    obtain ⟨c3, b3⟩ := timeRows_nodeColumn_ring_s_unq_4_aux_addD _ _ l q' hτ c2 (hadv q')
    obtain ⟨c4, b4⟩ := timeRows_nodeColumn_ring_s_unq_4_aux_addD _ _ l q' hτ c3 cO1
    obtain ⟨c5, b5⟩ := timeRows_nodeColumn_ring_s_unq_4_aux_addD _ _ l q' hτ c4 cO5
    obtain ⟨c6, b6⟩ := timeRows_nodeColumn_ring_s_unq_4_aux_addD _ _ l q' hτ c5 cO7
    obtain ⟨c7, b7⟩ := timeRows_nodeColumn_ring_s_unq_4_aux_addD _ _ l q' hτ c6 cO8
    obtain ⟨c8, b8⟩ := timeRows_nodeColumn_ring_s_unq_4_aux_addD _ _ l q' hτ c7 (hte q')
    obtain ⟨c9, b9⟩ := timeRows_nodeColumn_ring_s_unq_4_aux_addD _ _ l q' hτ c8 (hgz q')
    obtain ⟨c10, b10⟩ := timeRows_nodeColumn_ring_s_unq_4_aux_addD _ _ l q' hτ c9 cO11
    obtain ⟨c11, b11⟩ := timeRows_nodeColumn_ring_s_unq_4_aux_addD _ _ l q' hτ c10 (hbil q')
    refine ⟨c11, fun j' t ht ↦ ?_⟩
    have e1 := b1 j' t ht
    have e2 := b2 j' t ht
    have e3 := b3 j' t ht
    have e4 := b4 j' t ht
    have e5 := b5 j' t ht
    have e6 := b6 j' t ht
    have e7 := b7 j' t ht
    have e8 := b8 j' t ht
    have e9 := b9 j' t ht
    have e10 := b10 j' t ht
    have e11 := b11 j' t ht
    rw [hO1, hz, abs_zero] at e4
    rw [zO5 j' t ht, abs_zero] at e5
    rw [hO7, hz, abs_zero] at e6
    rw [hO8, hz, abs_zero] at e7
    rw [hO11, hz, abs_zero] at e10
    change |iteratedDerivWithin j' (fun s ↦ (Def46r.FtOTrig B R p.N Z j).g l q' s 0)
        (Icc t₁ τ) t| ≤ _
    unfold Def46r.FtOTrig
    linarith
  rcases (show q = 0 ∨ q = 1 by omega) with hq0 | hq1
  · have hom : (fun s ↦ (Ftilde Pr p R Nprev j).om.g l q s 0) = fun s ↦
        (Def46r.FtOTrig B R p.N Z j).g l 1 s 0 := by
      funext s; subst hq0; rfl
    refine ⟨by rw [hom]; exact (htrig 1).1, fun j' t ht ↦ ?_⟩
    rw [hom, Fin.sum_univ_two]
    have h1 := (htrig 1).2 j' t ht
    have h0 : 0 ≤ |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_quad B R p.N Z j).g l 0 s 0)
        (Icc t₁ τ) t| +
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_stretchQuad B R p.N Z j).g l 0 s 0)
            (Icc t₁ τ) t| +
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_Hline B R p.N Z j).g l 0 s 0) (Icc t₁ τ) t| +
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_advTaylor B R p.N Z j).g l 0 s 0)
            (Icc t₁ τ) t| +
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_torqueEnv B R p.N Z j).g l 0 s 0)
            (Icc t₁ τ) t| +
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_gzNodal B R p.N Z j).g l 0 s 0) (Icc t₁ τ) t| +
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_bilinear B R p.N Z j).g l 0 s 0) (Icc t₁ τ)
            t| := by positivity
    linarith
  · have hom : (fun s ↦ (Ftilde Pr p R Nprev j).om.g l q s 0) = fun s ↦
        -(Def46r.FtOTrig B R p.N Z j).g l 0 s 0 := by
      funext s; subst hq1; rfl
    refine ⟨by rw [hom]; exact (htrig 0).1.neg, fun j' t ht ↦ ?_⟩
    rw [hom, Fin.sum_univ_two, show (fun s ↦ -(Def46r.FtOTrig B R p.N Z j).g l 0 s 0) =
        -(fun s ↦ (Def46r.FtOTrig B R p.N Z j).g l 0 s 0) from rfl,
      iteratedDerivWithin_neg, abs_neg]
    have h1 := (htrig 0).2 j' t ht
    have h0 : 0 ≤ |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_quad B R p.N Z j).g l 1 s 0)
        (Icc t₁ τ) t| +
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_stretchQuad B R p.N Z j).g l 1 s 0)
            (Icc t₁ τ) t| +
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_Hline B R p.N Z j).g l 1 s 0) (Icc t₁ τ) t| +
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_advTaylor B R p.N Z j).g l 1 s 0)
            (Icc t₁ τ) t| +
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_torqueEnv B R p.N Z j).g l 1 s 0)
            (Icc t₁ τ) t| +
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_gzNodal B R p.N Z j).g l 1 s 0) (Icc t₁ τ) t| +
        |iteratedDerivWithin j' (fun s ↦ (Def46r.FtO_bilinear B R p.N Z j).g l 1 s 0) (Icc t₁ τ)
            t| := by positivity
    linarith

end Layer
end Ring
end EulerBlowup
