/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Layer.Recipe.NodeColumn.PieceBounds

/-!
# Node column bounds: row O12, row G5 and the window W3

The node bounds of the sums of the pieces and of the phase gradient
(`node_column_ring_s_for_2_aux_pkSum`, `node_column_ring_s_for_2_aux_pkX`), row O12 at the node
(`node_column_ring_s_for_2_aux_rowO12`), the row G5 read at the node
(`node_column_ring_s_cyl_1_aux_rowG5`), and the estimates on the window W3, which bound the
parallel velocity parts of the earlier pieces at the node (`node_column_ring_s_asm_4_aux_W3`,
`node_column_ring_s_asm_4_aux_W3final`). The velocity parts, the Duhamel envelopes and the skeleton
of the bound are in `EulerBlowup.Layer.Recipe.NodeColumn.Skeleton`, and rows O9, O13, O14 and
the node bounds of each piece are in `EulerBlowup.Layer.Recipe.NodeColumn.PieceBounds`.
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
variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- The same node bounds for the sums of the pieces. -/
private theorem node_column_ring_s_for_2_aux_pkSum (rg : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr Cs : ℝ, 0 ≤ Cs ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ n ≤ j, ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        (Differentiable ℝ ((sumTo (pieceFam Pr p R Nprev j) n).th.g l q t) ∧
          Differentiable ℝ ((sumTo (pieceFam Pr p R Nprev j) n).om.g l q t)) ∧
        |(sumTo (pieceFam Pr p R Nprev j) n).th.g l q t 0| ≤
            Cs * Real.log p.N ^ Cs * envScale p R 1 t ∧
        |(sumTo (pieceFam Pr p R Nprev j) n).om.g l q t 0| ≤
          B.nu κ p.N * l * (Cs * Real.log p.N ^ Cs * envScale p R 1 t) ∧
        ∀ m : Fin 2,
          |pd m ((sumTo (pieceFam Pr p R Nprev j) n).th.g l q t) 0| ≤
              Cs * Real.log p.N ^ Cs * envScale p R 1 t ∧
          |pd m ((sumTo (pieceFam Pr p R Nprev j) n).om.g l q t) 0| ≤
            B.nu κ p.N * l * (Cs * Real.log p.N ^ Cs * envScale p R 1 t) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, 0, le_rfl, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  obtain ⟨Nq, Cq, hCq0, hQ⟩ := node_column_ring_s_for_2_aux_pkPiece rg Pr β Cg hCg
  refine ⟨Nq, (Mβ + 1) * (Cq + 1), by positivity,
      fun p hpβ hpN κ B R K Nprev hH hA j _ hjM n hn t ht l q ↦ ?_⟩
  have hG := hH.gauge
  have hM : p.M = Mβ := by simp [Layer.LayerParams.M, hMβ, hpβ]
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hν : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hνl : 0 ≤ B.nu κ p.N * l := mul_nonneg hν (Nat.cast_nonneg l)
  have hgr : 0 ≤ R.growth t := (hA t ht).1
  have hes1 : 0 ≤ envScale p R 1 t :=
    (envScale_le_envScale_one_ring p R t hgr hN1 1 le_rfl).1
  have hstab := pjw_s_pot_6_auxdStable Pr p R Nprev j
  have hmem : ∀ i : ℕ,
      (Differentiable ℝ ((pieceFam Pr p R Nprev j (i + 1)).th.g l q t) ∧
        Differentiable ℝ ((pieceFam Pr p R Nprev j (i + 1)).om.g l q t)) ∧
      |(pieceFam Pr p R Nprev j (i + 1)).th.g l q t 0| ≤ Cq * Real.log p.N ^ Cq * envScale p R 1 t ∧
      |(pieceFam Pr p R Nprev j (i + 1)).om.g l q t 0| ≤
          B.nu κ p.N * l * (Cq * Real.log p.N ^ Cq * envScale p R 1 t) ∧
      ∀ m : Fin 2, |pd m ((pieceFam Pr p R Nprev j (i + 1)).th.g l q t) 0| ≤
          Cq * Real.log p.N ^ Cq * envScale p R 1 t ∧
        |pd m ((pieceFam Pr p R Nprev j (i + 1)).om.g l q t) 0| ≤
            B.nu κ p.N * l * (Cq * Real.log p.N ^ Cq * envScale p R 1 t) := by
    intro i
    rcases le_or_gt (i + 1) j with h | h
    · rw [(hstab (i + 1)).1 h]
      exact hQ p hpβ hpN R K Nprev hH hA (i + 1) (by omega) (by omega) t ht l q
    · rw [(hstab (i + 1)).2 h]
      have hz : ∀ m : Fin 2, pd m (fun _ : R2 ↦ (0 : ℝ)) 0 = 0 := fun m ↦ by simp [pd]
      refine ⟨⟨differentiable_const _, differentiable_const _⟩, ?_, ?_, fun m ↦ ⟨?_, ?_⟩⟩ <;>
        simp only [Layer.Pres2.zero, Analysis.Pres.zero, abs_zero] <;>
          first | positivity | (rw [hz]; rw [abs_zero]; positivity)
  have hp0 : pieceFam Pr p R Nprev j 0 = Layer.Pres2.zero := by
    rw [(hstab 0).1 (Nat.zero_le _)]; simp [piece, pieceFam]
  have hdθ : ∀ i, Differentiable ℝ ((pieceFam Pr p R Nprev j i).th.g l q t) := by
    intro i; rcases i with _ | i
    · rw [hp0]; exact differentiable_const _
    · exact (hmem i).1.1
  have hdω : ∀ i, Differentiable ℝ ((pieceFam Pr p R Nprev j i).om.g l q t) := by
    intro i; rcases i with _ | i
    · rw [hp0]; exact differentiable_const _
    · exact (hmem i).1.2
  have hsumθ := node_column_ring_s_cyl_2_aux_sumTo_th_abs (pieceFam Pr p R Nprev j) l q t 0 n
  have hsumω := node_column_ring_s_cyl_2_aux_sumTo_om_abs (pieceFam Pr p R Nprev j) l q t 0 n
  have hnM : n ≤ Mβ := by omega
  have hn1 : (n : ℝ) ≤ Mβ + 1 := by exact_mod_cast Nat.le_succ_of_le hnM
  have hCC : Cq * Real.log p.N ^ Cq ≤ (Cq + 1) * Real.log p.N ^ ((Mβ + 1) * (Cq + 1)) := by
    refine mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hlog1 ?_)
        (Real.rpow_nonneg hlog0 _) (by linarith)
    have : (1 : ℝ) ≤ Mβ + 1 := by have := (Nat.cast_nonneg Mβ : (0 : ℝ) ≤ Mβ); linarith
    nlinarith
  have hunit : (n : ℝ) * (Cq * Real.log p.N ^ Cq * envScale p R 1 t) ≤
      (Mβ + 1) * (Cq + 1) * Real.log p.N ^ ((Mβ + 1) * (Cq + 1)) * envScale p R 1 t := by
    calc (n : ℝ) * (Cq * Real.log p.N ^ Cq * envScale p R 1 t) =
          n * (Cq * Real.log p.N ^ Cq) * envScale p R 1 t := by ring
      _ ≤ (Mβ + 1) * ((Cq + 1) * Real.log p.N ^ ((Mβ + 1) * (Cq + 1))) * envScale p R 1 t := by
          have : 0 ≤ Cq * Real.log p.N ^ Cq := by
            have : 0 ≤ Real.log p.N ^ Cq := Real.rpow_nonneg hlog0 _; positivity
          gcongr
      _ = _ := by ring
  have hsum_le : ∀ (f : ℕ → ℝ) (X : ℝ), (∀ i, f i ≤ X) → ∑ i ∈ Finset.range n, f i ≤ n * X := by
    intro f X hf
    calc ∑ i ∈ Finset.range n, f i ≤ ∑ _ ∈ Finset.range n, X := Finset.sum_le_sum fun i _ ↦ hf i
      _ = n * X := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine ⟨?_, ?_, ?_, fun m ↦ ⟨?_, ?_⟩⟩
  · exact ⟨(node_column_ring_s_cyl_2_aux_sumTo_th_pd_abs (pieceFam Pr p R Nprev j) l q t 0 hdθ n).1,
      (node_column_ring_s_cyl_2_aux_sumTo_om_pd_abs (pieceFam Pr p R Nprev j) l q t 0 hdω n).1⟩
  · exact hsumθ.trans ((hsum_le _ _ fun i ↦ (hmem i).2.1).trans hunit)
  · refine hsumω.trans ((hsum_le _ _ fun i ↦ (hmem i).2.2.1).trans ?_)
    calc (n : ℝ) * (B.nu κ p.N * l * (Cq * Real.log p.N ^ Cq * envScale p R 1 t))
        = B.nu κ p.N * l * (n * (Cq * Real.log p.N ^ Cq * envScale p R 1 t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hunit hνl
  · exact (node_column_ring_s_cyl_2_aux_sumTo_th_pd_abs
        (pieceFam Pr p R Nprev j) l q t m hdθ n).2.trans
      ((hsum_le _ _ fun i ↦ ((hmem i).2.2.2 m).1).trans hunit)
  · refine (node_column_ring_s_cyl_2_aux_sumTo_om_pd_abs
        (pieceFam Pr p R Nprev j) l q t m hdω n).2.trans
      ((hsum_le _ _ fun i ↦ ((hmem i).2.2.2 m).2).trans ?_)
    calc (n : ℝ) * (B.nu κ p.N * l * (Cq * Real.log p.N ^ Cq * envScale p R 1 t))
        = B.nu κ p.N * l * (n * (Cq * Real.log p.N ^ Cq * envScale p R 1 t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hunit hνl

/-- The phase gradient at the node is at most `γ*`, `γ*` is at most the gauge, and the pieces and
their sums have the expected bands. -/
private theorem node_column_ring_s_for_2_aux_pkX (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {rg : RingGeom}
    {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) {Nprev Cg : ℝ}
    (hH : RecipeHyp p R K Nprev Cg)
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    (∀ m : Fin 2, |pd m (R.X t) 0| ≤ p.gammaStar) ∧ p.gammaStar ≤ p.gauge Cg ∧
    ∀ j, 1 ≤ j → ((piece Pr p R Nprev j).th.L ≤ 2 ^ j ∧ (piece Pr p R Nprev j).om.L ≤ 2 ^ j) ∧
      ∀ n ≤ j, (sumTo (pieceFam Pr p R Nprev j) n).th.L ≤ 2 ^ n ∧
        (sumTo (pieceFam Pr p R Nprev j) n).om.L ≤ 2 ^ n := by
  have hG := hH.gauge
  have hP := hH.phase t ht
  refine ⟨fun m ↦ ?_, hG.gammaStar, fun j hj ↦ ⟨?_, fun n _ ↦ ?_⟩⟩
  · have h1 : |pd m (R.X t) 0| ≤ gradSize (R.X t) 0 := by
      unfold pd gradSize
      have h := (fderiv ℝ (R.X t) 0).le_opNorm (e m)
      have he : ‖(e m : R2)‖ = 1 := by simp [e]
      rw [he, mul_one, Real.norm_eq_abs] at h
      exact h
    exact h1.trans hP.hx.grad_upper
  · obtain ⟨h1, h2, -⟩ := piece_bands_ring Pr p R Nprev j hj
    exact ⟨h1, h2⟩
  · have hstab := pjw_s_pot_6_auxdStable Pr p R Nprev j
    have hF : ∀ i, ((fun i ↦ pieceFam Pr p R Nprev j (i + 1)) i).th.L ≤ 2 ^ (i + 1) ∧
        ((fun i ↦ pieceFam Pr p R Nprev j (i + 1)) i).om.L ≤ 2 ^ (i + 1) := by
      intro i
      rcases le_or_gt (i + 1) j with h | h
      · simp only []; rw [(hstab (i + 1)).1 h]
        obtain ⟨h1, h2, -⟩ := piece_bands_ring Pr p R Nprev (i + 1) (by omega)
        exact ⟨h1, h2⟩
      · simp only []; rw [(hstab (i + 1)).2 h]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    exact Layer.piece_bands_auxLsum hF n

/-- Conversion to trigonometric form at the node at most adds the two slot sizes, also for first
derivatives. -/
private theorem node_column_ring_s_for_2_aux_omToTrig_abs (Q : Analysis.Pres) (l : ℕ) (s : Fin 2)
    (t : ℝ) (m : Fin 2) :
    |(Layer.omToTrig Q).g l s t 0| ≤ |Q.g l 0 t 0| + |Q.g l 1 t 0| ∧
    |pd m ((Layer.omToTrig Q).g l s t) 0| ≤ |pd m (Q.g l 0 t) 0| + |pd m (Q.g l 1 t) 0| := by
  unfold Layer.omToTrig
  dsimp only
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte]
    constructor
    · rw [abs_neg]; exact le_add_of_nonneg_left (abs_nonneg _)
    · have : pd m (fun x ↦ -Q.g l 1 t x) 0 = -pd m (Q.g l 1 t) 0 := by
        unfold pd; rw [show (fun x ↦ -Q.g l 1 t x) = -(Q.g l 1 t) from rfl, fderiv_neg]; rfl
      rw [this, abs_neg]; exact le_add_of_nonneg_left (abs_nonneg _)
  · simp only [hs, ↓reduceIte]
    exact ⟨le_add_of_nonneg_right (abs_nonneg _), le_add_of_nonneg_right (abs_nonneg _)⟩

/-- Row O12 at the node is at most `192 (Lb + 1)³ A³ g² (ν' / N) μ'`. -/
private theorem node_column_ring_s_for_2_aux_O12_point {κ : ℝ} {M : ℕ} {rg : RingGeom}
    {B : NodeBackground rg}
    (R : NodeRecipeKin κ M B) (N : ℝ) (Z : ℕ → Layer.Pres2) (j l : ℕ)
    (s : Fin 2) (t : ℝ) (A 𝔤 Lb ν' μ' : ℝ) (hA : 1 ≤ A) (h𝔤 : 0 ≤ 𝔤) (hN : 1 ≤ N)
    (hν : 0 ≤ ν') (hμ : 0 ≤ μ')
    (hL1 : ((Z j).om.L : ℝ) ≤ Lb) (hL2 : ((sumTo Z j).om.L : ℝ) ≤ Lb)
    (hL3 : ((sumTo Z (j - 1)).om.L : ℝ) ≤ Lb)
    (hpar1 : ∀ l₁ ∈ Finset.range ((Z j).om.L + 1), ∀ (q m : Fin 2),
      |vParSRing rg (B.xc t) N l₁ (R.X t) ((Z j).om.g l₁ q t) M 0 m| +
        |vParCRing rg (B.xc t) N l₁ (R.X t) ((Z j).om.g l₁ q t) M 0 m| ≤ ν' * (A * 𝔤) / N)
    (hperp1 : ∀ l₁ ∈ Finset.range ((Z j).om.L + 1), ∀ (q m : Fin 2),
      |vPerpSRing rg (B.xc t) N l₁ (R.X t) ((Z j).om.g l₁ q t) M 0 m| +
        |vPerpCRing rg (B.xc t) N l₁ (R.X t) ((Z j).om.g l₁ q t) M 0 m| ≤ ν' * (A * 𝔤) / N ^ 2)
    (hpar2 : ∀ l₁ ∈ Finset.range ((sumTo Z (j - 1)).om.L + 1), ∀ (q m : Fin 2),
      |vParSRing rg (B.xc t) N l₁ (R.X t) ((sumTo Z (j - 1)).om.g l₁ q t) M 0 m| +
        |vParCRing rg (B.xc t) N l₁ (R.X t) ((sumTo Z (j - 1)).om.g l₁ q t) M 0 m| ≤
            ν' * (A * 𝔤) / N)
    (hperp2 : ∀ l₁ ∈ Finset.range ((sumTo Z (j - 1)).om.L + 1), ∀ (q m : Fin 2),
      |vPerpSRing rg (B.xc t) N l₁ (R.X t) ((sumTo Z (j - 1)).om.g l₁ q t) M 0 m| +
        |vPerpCRing rg (B.xc t) N l₁ (R.X t) ((sumTo Z (j - 1)).om.g l₁ q t) M 0 m| ≤
          ν' * (A * 𝔤) / N ^ 2)
    (hQd1 : ∀ l₂ ∈ Finset.range ((sumTo Z j).om.L + 1), ∀ (q m : Fin 2),
      2 * |pd m ((sumTo Z j).om.g l₂ q t) 0| ≤ μ' * (A * 𝔤))
    (hQ01 : ∀ l₂ ∈ Finset.range ((sumTo Z j).om.L + 1), ∀ (q : Fin 2),
      2 * |(sumTo Z j).om.g l₂ q t 0| ≤ μ' * (A * 𝔤))
    (hQd2 : ∀ l₂ ∈ Finset.range ((Z j).om.L + 1), ∀ (q m : Fin 2),
            2 * |pd m ((Z j).om.g l₂ q t) 0| ≤ μ' * (A * 𝔤))
    (hQ02 : ∀ l₂ ∈ Finset.range ((Z j).om.L + 1), ∀ (q : Fin 2),
            2 * |(Z j).om.g l₂ q t 0| ≤ μ' * (A * 𝔤))
    (hX : ∀ (m : Fin 2), |pd m (R.X t) 0| ≤ A) :
    |(Def46r.FtO_quad B R N Z j).g l s t 0| ≤
        192 * (Lb + 1) ^ 3 * A ^ 3 * 𝔤 ^ 2 * (ν' / N) * μ' := by
  have hT := fun (Q : Analysis.Pres) (l₂ : ℕ) (s' : Fin 2) (m : Fin 2) ↦
      node_column_ring_s_for_2_aux_omToTrig_abs Q l₂ s' t m
  have hQd1' : ∀ l₂ ∈ Finset.range ((Layer.omToTrig (sumTo Z j).om).L + 1), ∀ (s' m : Fin 2),
      |pd m ((Layer.omToTrig (sumTo Z j).om).g l₂ s' t) 0| ≤ μ' * (A * 𝔤) := by
    intro l₂ hl₂ s' m
    have h := (hT (sumTo Z j).om l₂ s' m).2
    linarith [hQd1 l₂ hl₂ 0 m, hQd1 l₂ hl₂ 1 m,
        abs_nonneg (pd m ((sumTo Z j).om.g l₂ 0 t) 0),
      abs_nonneg (pd m ((sumTo Z j).om.g l₂ 1 t) 0)]
  have hQ01' : ∀ l₂ ∈ Finset.range ((Layer.omToTrig (sumTo Z j).om).L + 1), ∀ (s' : Fin 2),
      |(Layer.omToTrig (sumTo Z j).om).g l₂ s' t 0| ≤ μ' * (A * 𝔤) := by
    intro l₂ hl₂ s'
    have h := (hT (sumTo Z j).om l₂ s' 0).1
    linarith [hQ01 l₂ hl₂ 0, hQ01 l₂ hl₂ 1, abs_nonneg ((sumTo Z j).om.g l₂ 0 t 0),
      abs_nonneg ((sumTo Z j).om.g l₂ 1 t 0)]
  have hQd2' : ∀ l₂ ∈ Finset.range ((Layer.omToTrig (Z j).om).L + 1), ∀ (s' m : Fin 2),
      |pd m ((Layer.omToTrig (Z j).om).g l₂ s' t) 0| ≤ μ' * (A * 𝔤) := by
    intro l₂ hl₂ s' m
    have h := (hT (Z j).om l₂ s' m).2
    linarith [hQd2 l₂ hl₂ 0 m, hQd2 l₂ hl₂ 1 m, abs_nonneg (pd m ((Z j).om.g l₂ 0 t) 0),
        abs_nonneg (pd m ((Z j).om.g l₂ 1 t) 0)]
  have hQ02' : ∀ l₂ ∈ Finset.range ((Layer.omToTrig (Z j).om).L + 1), ∀ (s' : Fin 2),
      |(Layer.omToTrig (Z j).om).g l₂ s' t 0| ≤ μ' * (A * 𝔤) := by
    intro l₂ hl₂ s'
    have h := (hT (Z j).om l₂ s' 0).1
    linarith [hQ02 l₂ hl₂ 0, hQ02 l₂ hl₂ 1, abs_nonneg ((Z j).om.g l₂ 0 t 0),
        abs_nonneg ((Z j).om.g l₂ 1 t 0)]
  have hLQ1 : ((Layer.omToTrig (sumTo Z j).om).L : ℝ) ≤ Lb := hL2
  have hLQ2 : ((Layer.omToTrig (Z j).om).L : ℝ) ≤ Lb := hL1
  have b1 := node_column_ring_s_cyl_2_aux_quad_close_mu B.xc R.X N M (Z j).om
      (Layer.omToTrig (sumTo Z j).om)
    t l s A 𝔤 Lb ν' μ' hA h𝔤 hN hν hμ hL1 hLQ1 hpar1 hperp1 hQd1' hQ01' hX
  have b2 := node_column_ring_s_cyl_2_aux_quad_close_mu B.xc R.X N M (sumTo Z (j - 1)).om
      (Layer.omToTrig (Z j).om)
    t l s A 𝔤 Lb ν' μ' hA h𝔤 hN hν hμ hL3 hLQ2 hpar2 hperp2 hQd2' hQ02' hX
  have h := node_column_ring_s_cyl_2_aux_O12 R N Z j l s t _ _ b1 b2
  linarith

/-- That bound with the layer sizes put in, absorbed into `ν` times a power of `log N` times
`θ_seed growth N ^ (-1 + β)`. -/
private theorem node_column_ring_s_for_2_aux_O12_absorb (p : Layer.LayerParams) (Cg Cw Lb ν gr : ℝ)
    (hCg : 0 ≤ Cg) (hCw : 1 ≤ Cw)
    (hLb : 0 ≤ Lb) (hlog : 1 ≤ Real.log p.N) (hN : 1 ≤ p.N) (hgr : 0 ≤ gr)
    (hamp : gr * p.thetaSeed ≤ 64 * p.thetaPark) (hnu : 0 ≤ ν ∧ ν ≤ p.N * p.gauge Cg) :
    192 * (Lb + 1) ^ 3 * (Cw * Real.log p.N ^ Cw) ^ 3 * (gr * p.thetaSeed) ^ 2 * (ν / p.N) *
      (ν * (Lb + 1)) ≤
      ν * ((12288 * (Lb + 1) ^ 4 * Cw ^ 3 + 3 * Cw + Cg) * Real.log p.N ^
        (12288 * (Lb + 1) ^ 4 * Cw ^ 3 + 3 * Cw + Cg) *
        p.thetaSeed * gr * p.N ^ (-1 + p.β)) := by
  obtain ⟨hν0, hνN⟩ := hnu
  have hNpos : 0 < p.N := by linarith
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hΘ : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hg0 : 0 ≤ gr * p.thetaSeed := mul_nonneg hgr hΘ
  have hpark : p.thetaPark = p.N ^ (-1 + p.β) := rfl
  have hq : ν / p.N ≤ Real.log p.N ^ Cg := by
    rw [div_le_iff₀ hNpos]; unfold Layer.LayerParams.gauge at hνN; linarith
  have hL3 : (Cw * Real.log p.N ^ Cw) ^ 3 = Cw ^ 3 * Real.log p.N ^ (3 * Cw) := by
    rw [mul_pow, ← Real.rpow_natCast (Real.log p.N ^ Cw), ← Real.rpow_mul hlog0]; ring_nf
  have hsq : (gr * p.thetaSeed) ^ 2 ≤ (gr * p.thetaSeed) * (64 * p.thetaPark) := by nlinarith
  have hLL : Real.log p.N ^ (3 * Cw) * Real.log p.N ^ Cg = Real.log p.N ^ (3 * Cw + Cg) :=
    (Real.rpow_add (by linarith) _ _).symm
  have hLC0 : 0 ≤ (Lb + 1) ^ 4 * Cw ^ 3 := by positivity
  have hLmono : Real.log p.N ^ (3 * Cw + Cg) ≤
      Real.log p.N ^ (12288 * (Lb + 1) ^ 4 * Cw ^ 3 + 3 * Cw + Cg) :=
    Real.rpow_le_rpow_of_exponent_le hlog (by nlinarith)
  have hpk0 : 0 ≤ p.N ^ (-1 + p.β) := Real.rpow_nonneg hNpos.le _
  calc 192 * (Lb + 1) ^ 3 * (Cw * Real.log p.N ^ Cw) ^ 3 * (gr * p.thetaSeed) ^ 2 *
        (ν / p.N) * (ν * (Lb + 1))
      = ν * ((192 * (Lb + 1) ^ 4 * Cw ^ 3) * Real.log p.N ^ (3 * Cw) *
        (gr * p.thetaSeed) ^ 2 * (ν / p.N)) := by
        grind
    _ ≤ ν * ((192 * (Lb + 1) ^ 4 * Cw ^ 3) * Real.log p.N ^ (3 * Cw) *
        ((gr * p.thetaSeed) * (64 * p.thetaPark)) *
          Real.log p.N ^ Cg) := by
        have : 0 ≤ Real.log p.N ^ (3 * Cw) := Real.rpow_nonneg hlog0 _
        have : 0 ≤ p.thetaPark := by rw [hpark]; exact hpk0
        gcongr
    _ = ν * ((12288 * (Lb + 1) ^ 4 * Cw ^ 3) * (Real.log p.N ^ (3 * Cw) * Real.log p.N ^ Cg) *
        p.thetaSeed * gr *
          p.N ^ (-1 + p.β)) := by rw [hpark]; ring
    _ ≤ ν * ((12288 * (Lb + 1) ^ 4 * Cw ^ 3 + 3 * Cw + Cg) *
          Real.log p.N ^ (12288 * (Lb + 1) ^ 4 * Cw ^ 3 + 3 * Cw + Cg) * p.thetaSeed * gr * p.N ^
            (-1 + p.β)) := by
        rw [hLL]
        have : 0 ≤ Real.log p.N ^ (12288 * (Lb + 1) ^ 4 * Cw ^ 3 + 3 * Cw + Cg) :=
          Real.rpow_nonneg hlog0 _
        gcongr
        nlinarith

/-- The four parts of the packet velocity of the zero envelope vanish. -/
private theorem node_column_ring_s_asm_4_aux_vzero (rg : RingGeom) (xc : R2) (N : ℝ) (l : ℕ)
    (X : R2 → ℝ) (K : ℕ)
    (x : R2) (m : Fin 2) :
    vParSRing rg xc N l X (fun _ ↦ (0 : ℝ)) K x m = 0 ∧
    vParCRing rg xc N l X (fun _ ↦ (0 : ℝ)) K x m = 0 ∧
    vPerpSRing rg xc N l X (fun _ ↦ (0 : ℝ)) K x m = 0 ∧
    vPerpCRing rg xc N l X (fun _ ↦ (0 : ℝ)) K x m = 0 := by
  have haR : ∀ k y, aRing rg xc N (Layer.phiL l X) (fun _ ↦ (0 : ℝ)) k y = 0 := by
    intro k
    induction k with
    | zero => intro y; simp [aRing]
    | succ k ih =>
        intro y
        have hz : aRing rg xc N (Layer.phiL l X) (fun _ ↦ (0 : ℝ)) k = fun _ ↦ 0 := funext ih
        have h1 : ∀ i z, Layer.pdC i (aRing rg xc N (Layer.phiL l X) (fun _ ↦ (0 : ℝ)) k) z =
            0 := fun i z ↦ by
          change fderiv ℝ (aRing rg xc N (Layer.phiL l X) (fun _ ↦ (0 : ℝ)) k) z (e i) = 0
          rw [hz]; simp
        have h1f : ∀ i, Layer.pdC i (aRing rg xc N (Layer.phiL l X) (fun _ ↦ (0 : ℝ)) k) =
            fun _ ↦ 0 :=
          fun i ↦ funext (h1 i)
        have h2 :
            ∀ i j z, Layer.pdC i (Layer.pdC j (aRing rg xc N (Layer.phiL l X) (fun _ ↦ (0 : ℝ)) k))
              z = 0 :=
          fun i j z ↦ by grind
        simp [aRing, TLop, Layer.parT, Layer.lapC, ih y, h1 0 y, h1 1 y, h2 0 0 y, h2 1 1 y]
  have hA : ∀ y, ARing rg xc N (Layer.phiL l X) (fun _ ↦ (0 : ℝ)) K y = 0 := fun y ↦ by
    unfold ARing; exact Finset.sum_eq_zero fun k _ ↦ haR k y
  have hAf : (fun y ↦ (ARing rg xc N (Layer.phiL l X) (fun _ ↦ (0 : ℝ)) K y).re) = fun _ ↦ 0 :=
    funext fun y ↦ by
    cas
  have hAf' : (fun y ↦ (ARing rg xc N (Layer.phiL l X) (fun _ ↦ (0 : ℝ)) K y).im) = fun _ ↦ 0 :=
    funext fun y ↦ by
    cas
  unfold vParSRing vParCRing vPerpSRing vPerpCRing perpGrad pd
  rw [hAf, hAf', hA x]
  simp

/-- Core of the window W3 estimate: the parallel velocity parts at the node are at most
`Cv (γ + CX) ^ ev ν U / N` and the perpendicular parts at most `Cv (γ + CX) ^ ev ν (U + Un) / N²`.
-/
private theorem node_column_ring_s_asm_4_aux_W3core (rg : RingGeom) (imax : ℕ) :
    ∃ Cv : ℝ, 0 ≤ Cv ∧ ∃ ev : ℕ,
    ∀ (xc : R2), rg.NodeOK xc → ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ),
      PhaseRegimeRing rg X M γ CX ℓ' →
    ∀ (Kd : ℕ), 2 * Kd + 2 ≤ imax →
    ∀ (N : ℝ), 1 ≤ N → ∀ (lam : ℝ), 0 ≤ lam → lam ^ 2 ≤ N →
    ∀ (P : Analysis.Pres) (t : ℝ) (ν U Un : ℝ), 0 ≤ ν → 0 ≤ U → 0 ≤ Un →
      (∀ q : Fin 2, P.g 0 q t = fun _ ↦ 0) →
      (∀ l₁ : ℕ, 1 ≤ l₁ → ∀ q : Fin 2, ∃ G0 : ℝ, G0 ≤ ν * l₁ * U ∧
        EnvHypRing rg (P.g l₁ q t) ℓ' G0 lam (N * l₁) imax) →
      (∀ l₁ : ℕ, 1 ≤ l₁ → ∀ q : Fin 2,
        |P.g l₁ q t 0| * (1 + hessSize X) + (|pd 0 (P.g l₁ q t) 0| + |pd 1 (P.g l₁ q t) 0|) ≤
            ν * l₁ * Un) →
      ∀ (l₁ : ℕ) (q m : Fin 2),
        |vParSRing rg xc N l₁ X (P.g l₁ q t) Kd 0 m| +
            |vParCRing rg xc N l₁ X (P.g l₁ q t) Kd 0 m| ≤
          Cv * (γ + CX) ^ ev * (ν * U) / N ∧
        |vPerpSRing rg xc N l₁ X (P.g l₁ q t) Kd 0 m| +
            |vPerpCRing rg xc N l₁ X (P.g l₁ q t) Kd 0 m| ≤
          Cv * (γ + CX) ^ ev * (ν * (U + Un)) / N ^ 2 := by
  obtain ⟨C, hC0, e, hN2⟩ := node_column_ring_s_cyl_1_aux_N2 rg imax
  refine ⟨C, hC0, e, ?_⟩
  intro xc hxc X M γ CX ℓ' hP Kd hKd N hN lam _ hlamN P t ν U Un hν hU hUn h0 hE hnode l₁ q m
  have hγ1 := hP.one_le_γ
  have hCX := hP.CX_pos
  have hN0 : 0 < N := by linarith
  have hK0 : 0 ≤ C * (γ + CX) ^ e := by positivity
  rcases Nat.eq_zero_or_pos l₁ with rfl | hl1
  · rw [h0 q]
    obtain ⟨h1, h2, h3, h4⟩ := node_column_ring_s_asm_4_aux_vzero rg xc N 0 X Kd 0 m
    rw [h1, h2, h3, h4, abs_zero, add_zero]
    exact ⟨by positivity, by positivity⟩
  obtain ⟨G0, hG0le, hEnv⟩ := hE l₁ hl1 q
  obtain ⟨hperp, hpar⟩ := hN2 xc hxc X M γ CX ℓ' hP N hN l₁ hl1 (P.g l₁ q t) G0 lam hEnv Kd hKd m
  have hl1' : (1 : ℝ) ≤ l₁ := by exact_mod_cast hl1
  have hl0 : (0 : ℝ) < l₁ := by linarith
  have hNl : 0 < N * l₁ := mul_pos hN0 hl0
  constructor
  · refine hpar.trans ?_
    rw [mul_div_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    rw [div_le_div_iff₀ hNl hN0]
    calc G0 * N ≤ ν * l₁ * U * N := mul_le_mul_of_nonneg_right hG0le hN0.le
      _ = ν * U * (N * l₁) := by ring
  · refine hperp.trans ?_
    have hnd := hnode l₁ hl1 q
    have h1 :
        (|P.g l₁ q t 0| * (1 + hessSize X) + (|pd 0 (P.g l₁ q t) 0| + |pd 1 (P.g l₁ q t) 0|)) /
        (N * l₁) ^ 2
        ≤ ν * Un / N ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (|P.g l₁ q t 0| * (1 + hessSize X) +
            (|pd 0 (P.g l₁ q t) 0| + |pd 1 (P.g l₁ q t) 0|)) * N ^ 2
          ≤ ν * l₁ * Un * N ^ 2 := mul_le_mul_of_nonneg_right hnd (by positivity)
        _ ≤ ν * l₁ * Un * N ^ 2 * l₁ := le_mul_of_one_le_right (by positivity) hl1'
        _ = ν * Un * (N * l₁) ^ 2 := by ring
    have h2 : G0 * lam ^ 2 / (N * l₁) ^ 3 ≤ ν * U / N ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc G0 * lam ^ 2 * N ^ 2 ≤ (ν * l₁ * U) * N * N ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul hG0le hlamN (by positivity) (by positivity))
              (by positivity)
        _ = ν * U * N ^ 3 * l₁ := by ring
        _ ≤ ν * U * N ^ 3 * l₁ ^ 3 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc (l₁ : ℝ) = l₁ * 1 * 1 := by ring
              _ ≤ l₁ * l₁ * l₁ := by gcongr
              _ = (l₁ : ℝ) ^ 3 := by ring
        _ = ν * U * (N * l₁) ^ 3 := by ring
    calc C * (γ + CX) ^ e * ((|P.g l₁ q t 0| * (1 + hessSize X) +
        (|pd 0 (P.g l₁ q t) 0| + |pd 1 (P.g l₁ q t) 0|)) /
          (N * l₁) ^ 2 + G0 * lam ^ 2 / (N * l₁) ^ 3)
        ≤ C * (γ + CX) ^ e * (ν * Un / N ^ 2 + ν * U / N ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK0
      _ = C * (γ + CX) ^ e * (ν * (U + Un)) / N ^ 2 := by ring

/-- Monotonicity `K L ^ a ≤ K' L ^ a'` for `L ≥ 1`. -/
theorem node_column_ring_s_asm_4_aux_KlogK {L K K' a a' : ℝ} (hL : 1 ≤ L) (hK : 0 ≤ K)
    (hKK : K ≤ K') (haa : a ≤ a') :
    K * L ^ a ≤ K' * L ^ a' :=
  mul_le_mul hKK (Real.rpow_le_rpow_of_exponent_le hL haa)
    (Real.rpow_nonneg (by linarith) _) (hK.trans hKK)

/-- The W3 estimate for the earlier pieces: their parallel velocity parts at the node are at most
`ν Cw (log N) ^ Cw envScale 1 / N` and their perpendicular parts at most
`ν Cw (log N) ^ Cw (1 + Aq) envScale 1 / N²`. -/
private theorem node_column_ring_s_asm_4_aux_W3 (rg : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr Cw : ℝ, 0 ≤ Cw ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        ∀ (Aq : ℝ), 0 ≤ Aq →
      ((∀ l : ℕ, 1 ≤ l → ∀ q : Fin 2,
          |(piece Pr p R Nprev j).om.g l q t 0| ≤ B.nu κ p.N * l * (Aq * envScale p R 1 t) ∧
          ∀ m : Fin 2, |pd m ((piece Pr p R Nprev j).om.g l q t) 0| ≤
              B.nu κ p.N * l * (Aq * envScale p R 1 t)) →
        ∀ (l₁ : ℕ) (q m : Fin 2),
          |vParSRing rg (B.xc t) p.N l₁ (R.X t) ((piece Pr p R Nprev j).om.g l₁ q t) p.M 0 m| +
            |vParCRing rg (B.xc t) p.N l₁ (R.X t) ((piece Pr p R Nprev j).om.g l₁ q t) p.M 0 m| ≤
            B.nu κ p.N * (Cw * Real.log p.N ^ Cw * envScale p R 1 t) / p.N ∧
          |vPerpSRing rg (B.xc t) p.N l₁ (R.X t) ((piece Pr p R Nprev j).om.g l₁ q t) p.M 0 m| +
            |vPerpCRing rg (B.xc t) p.N l₁ (R.X t) ((piece Pr p R Nprev j).om.g l₁ q t) p.M 0 m| ≤
            B.nu κ p.N * (Cw * Real.log p.N ^ Cw * (1 + Aq) * envScale p R 1 t) / p.N ^ 2) ∧
      ((∀ l : ℕ, 1 ≤ l → ∀ q : Fin 2,
          |(sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l q t 0| ≤
              B.nu κ p.N * l * (Aq * envScale p R 1 t) ∧
          ∀ m : Fin 2, |pd m ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l q t) 0| ≤
            B.nu κ p.N * l * (Aq * envScale p R 1 t)) →
        ∀ (l₁ : ℕ) (q m : Fin 2),
          |vParSRing rg (B.xc t) p.N l₁ (R.X t)
              ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l₁ q t) p.M 0 m| +
            |vParCRing rg (B.xc t) p.N l₁ (R.X t)
                ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l₁ q t) p.M 0 m| ≤
            B.nu κ p.N * (Cw * Real.log p.N ^ Cw * envScale p R 1 t) / p.N ∧
          |vPerpSRing rg (B.xc t) p.N l₁ (R.X t)
              ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l₁ q t) p.M 0 m| +
            |vPerpCRing rg (B.xc t) p.N l₁ (R.X t)
                ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l₁ q t) p.M 0 m| ≤
            B.nu κ p.N * (Cw * Real.log p.N ^ Cw * (1 + Aq) * envScale p R 1 t) / p.N ^ 2) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, 0, le_rfl, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  obtain ⟨Cv, hCv, ev, hcore⟩ := node_column_ring_s_asm_4_aux_W3core rg (0 + 2 * Mβ + 3)
  obtain ⟨N₀, C₀, hC₀, hUp⟩ := node_column_ring_s_for_2_aux_envUpTo rg Pr β Cg hCg
  obtain ⟨N₁, hEH⟩ := envHyp_of_envBound_ring rg Pr β Cg
  obtain ⟨N₂, hST⟩ := sumTo_envHyp_ring rg Pr β Cg
  set Cw : ℝ := Cv * 2 ^ ev * ((Mβ : ℝ) + 1) * (C₀ + 1) * 16 + Cg * ev + C₀ + Cg + 1 with hCw
  have hCw0 : 0 ≤ Cw := by positivity
  refine ⟨max N₀ (max N₁ N₂), Cw, hCw0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA j hj hjM t ht Aq hAq
  have hN₀ : N₀ ≤ p.N := (le_max_left _ _).trans hpN
  have hN₁ : N₁ ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hpN
  have hN₂ : N₂ ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hpN
  have hpM : p.M = Mβ := by simp only [Layer.LayerParams.M, hpβ, hMβ]
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hxc : rg.NodeOK (B.xc t) := hH.wf.node_ok t ht
  have hP : PhaseRegimeRing rg (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) := hH.phase t ht
  have hKd : 2 * p.M + 2 ≤ 0 + 2 * Mβ + 3 := by omega
  have himx : 0 + 2 * p.M + 3 = 0 + 2 * Mβ + 3 := by rw [hpM]
  have hγ1 := hP.one_le_γ
  have hCX := hP.CX_pos
  have hlam0 : 0 ≤ p.N ^ (2 * p.β) := Real.rpow_nonneg hNpos.le _
  have hlamN : (p.N ^ (2 * p.β)) ^ 2 ≤ p.N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    conv_rhs => rw [← Real.rpow_one p.N]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith [p.β_le])
  have hν : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; positivity
  have hseed : 0 < p.thetaSeed := p.thetaSeed_pos
  have hg1 : 0 ≤ envScale p R 1 t := by
    unfold envScale; have := (hA t ht).1; positivity
  have hesle : ∀ i : ℕ, 1 ≤ i → envScale p R i t ≤ envScale p R 1 t := by
    intro i hi
    unfold envScale
    have h1 : p.N ^ (-(p.β * ((i : ℝ) - 1))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by
        have : (1 : ℝ) ≤ i := by exact_mod_cast hi
        have := p.β_pos; nlinarith)
    have h2 : p.N ^ (-(p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by simp
    rw [h2, mul_one]
    have := (hA t ht).1
    calc R.growth t * p.thetaSeed * p.N ^ (-(p.β * ((i : ℝ) - 1)))
        ≤ R.growth t * p.thetaSeed * 1 := by gcongr
      _ = _ := mul_one _
  have hC₀P : 0 ≤ C₀ * Real.log p.N ^ C₀ := by positivity
  have hUp := hUp p hpβ hN₀ R K Nprev hH hA j hj (by omega)
  have hEHp := (hEH p hpβ hN₁ R K Nprev hH C₀ j (0 + 2 * p.M + 3) hUp).1
  have hSTp := hST p hpβ hN₂ R K Nprev hH hA C₀ j (0 + 2 * p.M + 3) hUp (j - 1) (by omega) t ht
  have hγC : p.gammaStar + K.CX ≤ 2 * Real.log p.N ^ Cg := by
    have h1 := hG.gammaStar; have h2 := hG.CX
    unfold Layer.LayerParams.gauge at h1 h2; linarith
  have hγCpow : (p.gammaStar + K.CX) ^ ev ≤ 2 ^ ev * Real.log p.N ^ (Cg * ev) := by
    calc (p.gammaStar + K.CX) ^ ev ≤ (2 * Real.log p.N ^ Cg) ^ ev :=
          pow_le_pow_left₀ (by linarith) hγC ev
      _ = 2 ^ ev * Real.log p.N ^ (Cg * ev) := by
          rw [mul_pow, ← Real.rpow_natCast (Real.log p.N ^ Cg), ← Real.rpow_mul hlog0]
  have hhess : hessSize (R.X t) ≤ 4 * K.CX :=
    node_column_ring_s_cyl_2_aux_hess (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hP.hx
      hP.ℓ'_pos hCX.le
  have h34 : 3 + 4 * K.CX ≤ 7 * Real.log p.N ^ Cg := by
    have h2 := hG.CX; unfold Layer.LayerParams.gauge at h2
    have : 1 ≤ Real.log p.N ^ Cg := Real.one_le_rpow hlog1 hCg
    linarith
  have hnode_of : ∀ (P : Analysis.Pres),
      (∀ l : ℕ, 1 ≤ l → ∀ q : Fin 2, |P.g l q t 0| ≤ B.nu κ p.N * l * (Aq * envScale p R 1 t) ∧
        ∀ m : Fin 2, |pd m (P.g l q t) 0| ≤ B.nu κ p.N * l * (Aq * envScale p R 1 t)) →
      ∀ l : ℕ, 1 ≤ l → ∀ q : Fin 2,
        |P.g l q t 0| * (1 + hessSize (R.X t)) + (|pd 0 (P.g l q t) 0| + |pd 1 (P.g l q t) 0|) ≤
          B.nu κ p.N * l * (Aq * envScale p R 1 t * (3 + 4 * K.CX)) := by
    intro P hP' l hl q
    obtain ⟨h0, hd⟩ := hP' l hl q
    have hh0 : 0 ≤ hessSize (R.X t) := by
      unfold hessSize; exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _
    have hV : 0 ≤ B.nu κ p.N * l * (Aq * envScale p R 1 t) := by positivity
    calc |P.g l q t 0| * (1 + hessSize (R.X t)) + (|pd 0 (P.g l q t) 0| + |pd 1 (P.g l q t) 0|)
        ≤ B.nu κ p.N * l * (Aq * envScale p R 1 t) * (1 + 4 * K.CX) +
            (B.nu κ p.N * l * (Aq * envScale p R 1 t) + B.nu κ p.N * l * (Aq * envScale p R 1 t)) :=
          add_le_add (mul_le_mul h0 (by linarith) (by positivity) hV) (add_le_add (hd 0) (hd 1))
      _ = B.nu κ p.N * l * (Aq * envScale p R 1 t * (3 + 4 * K.CX)) := by ring
  have hpar_fin : ∀ U : ℝ, 0 ≤ U →
      U ≤ ((Mβ : ℝ) + 1) * (C₀ * Real.log p.N ^ C₀) * envScale p R 1 t →
      Cv * (p.gammaStar + K.CX) ^ ev * (B.nu κ p.N * U) / p.N ≤
        B.nu κ p.N * (Cw * Real.log p.N ^ Cw * envScale p R 1 t) / p.N := by
    intro U hU0 hU
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    have h1 : Cv * (p.gammaStar + K.CX) ^ ev * (B.nu κ p.N * U) ≤
        Cv * (2 ^ ev * Real.log p.N ^ (Cg * ev)) *
          (B.nu κ p.N * (((Mβ : ℝ) + 1) * (C₀ * Real.log p.N ^ C₀) * envScale p R 1 t)) := by
      gcongr
    refine h1.trans ?_
    have h2 : Cv * (2 ^ ev * Real.log p.N ^ (Cg * ev)) *
        (B.nu κ p.N * (((Mβ : ℝ) + 1) * (C₀ * Real.log p.N ^ C₀) * envScale p R 1 t)) =
        B.nu κ p.N * ((Cv * 2 ^ ev * ((Mβ : ℝ) + 1) * C₀) * Real.log p.N ^
          (Cg * ev + C₀) * envScale p R 1 t) := by
      rw [Real.rpow_add (by linarith)]; ring
    rw [h2]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hg1) hν
    refine node_column_ring_s_asm_4_aux_KlogK hlog1 (by positivity) ?_ ?_
    · rw [hCw]
      have hX := mul_nonneg (mul_nonneg hCv (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ev))
          (by positivity : (0 : ℝ) ≤ (Mβ : ℝ) + 1)
      have h1 : Cv * 2 ^ ev * ((Mβ : ℝ) + 1) * C₀ ≤
          Cv * 2 ^ ev * ((Mβ : ℝ) + 1) * (C₀ + 1) * 16 := by
        nlinarith only [hX, hC₀]
      have h2 : 0 ≤ Cg * ev := by positivity
      linarith only [h1, h2, hC₀, hCg]
    · rw [hCw]
      have h1 :=
        mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg hCv (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ev))
        (by positivity : (0 : ℝ) ≤ (Mβ : ℝ) + 1)) (by linarith : (0 : ℝ) ≤ C₀ + 1))
          (by norm_num : (0 : ℝ) ≤ 16)
      linarith only [h1, hCg]
  have hperp_fin : ∀ U : ℝ, 0 ≤ U →
      U ≤ ((Mβ : ℝ) + 1) * (C₀ * Real.log p.N ^ C₀) * envScale p R 1 t →
      Cv * (p.gammaStar + K.CX) ^ ev * (B.nu κ p.N * (U + Aq * envScale p R 1 t * (3 + 4 * K.CX))) /
        p.N ^ 2 ≤
        B.nu κ p.N * (Cw * Real.log p.N ^ Cw * (1 + Aq) * envScale p R 1 t) / p.N ^ 2 := by
    intro U hU0 hU
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hsum : U + Aq * envScale p R 1 t * (3 + 4 * K.CX) ≤
        (1 + Aq) * ((((Mβ : ℝ) + 1) * (C₀ + 1) * 16) * Real.log p.N ^ (C₀ + Cg)) *
          envScale p R 1 t := by
      have hLC : 1 ≤ Real.log p.N ^ C₀ := Real.one_le_rpow hlog1 hC₀
      have hLg : 1 ≤ Real.log p.N ^ Cg := Real.one_le_rpow hlog1 hCg
      have hL2 : Real.log p.N ^ (C₀ + Cg) = Real.log p.N ^ C₀ * Real.log p.N ^ Cg :=
        Real.rpow_add (by linarith) _ _
      rw [hL2]
      have hM0 : (1 : ℝ) ≤ (Mβ : ℝ) + 1 := by have := (Nat.cast_nonneg Mβ : (0 : ℝ) ≤ Mβ); linarith
      have k1 : C₀ ≤ 8 * (C₀ + 1) * (1 + Aq) * Real.log p.N ^ Cg := by
        have h1 : (1 : ℝ) ≤ (1 + Aq) * Real.log p.N ^ Cg :=
          one_le_mul_of_one_le_of_one_le (by linarith) hLg
        have h2 : 0 ≤ (C₀ + 1) * ((1 + Aq) * Real.log p.N ^ Cg - 1) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith only [h2, hC₀]
      have k2 : 7 * Aq ≤ 8 * (1 + Aq) * (((Mβ : ℝ) + 1) * (C₀ + 1) * Real.log p.N ^ C₀) := by
        have h1 : (1 : ℝ) ≤ ((Mβ : ℝ) + 1) * (C₀ + 1) * Real.log p.N ^ C₀ :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM0 (by linarith)) hLC
        have h2 : 0 ≤ (1 + Aq) * (((Mβ : ℝ) + 1) * (C₀ + 1) * Real.log p.N ^ C₀ - 1) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith only [h2, hAq]
      have a1 :
          U ≤ (1 + Aq) * ((((Mβ : ℝ) + 1) * (C₀ + 1) * 8) *
            (Real.log p.N ^ C₀ * Real.log p.N ^ Cg)) *
          envScale p R 1 t := by
        refine hU.trans ?_
        calc ((Mβ : ℝ) + 1) * (C₀ * Real.log p.N ^ C₀) * envScale p R 1 t
            = (((Mβ : ℝ) + 1) * Real.log p.N ^ C₀ * envScale p R 1 t) * C₀ := by ring
          _ ≤ (((Mβ : ℝ) + 1) * Real.log p.N ^ C₀ * envScale p R 1 t) *
              (8 * (C₀ + 1) * (1 + Aq) * Real.log p.N ^ Cg) :=
              mul_le_mul_of_nonneg_left k1 (by positivity)
          _ = _ := by ring
      have a2 : Aq * envScale p R 1 t * (3 + 4 * K.CX) ≤
          (1 + Aq) * ((((Mβ : ℝ) + 1) * (C₀ + 1) * 8) * (Real.log p.N ^ C₀ * Real.log p.N ^ Cg)) *
            envScale p R 1 t := by
        calc Aq * envScale p R 1 t * (3 + 4 * K.CX) ≤
              Aq * envScale p R 1 t * (7 * Real.log p.N ^ Cg) :=
              mul_le_mul_of_nonneg_left h34 (by positivity)
          _ = (7 * Aq) * (Real.log p.N ^ Cg * envScale p R 1 t) := by ring
          _ ≤ (8 * (1 + Aq) * (((Mβ : ℝ) + 1) * (C₀ + 1) * Real.log p.N ^ C₀)) *
              (Real.log p.N ^ Cg * envScale p R 1 t) :=
              mul_le_mul_of_nonneg_right k2 (by positivity)
          _ = _ := by ring
      have e :
          (1 + Aq) * ((((Mβ : ℝ) + 1) * (C₀ + 1) * 16) * (Real.log p.N ^ C₀ * Real.log p.N ^ Cg)) *
          envScale p R 1 t =
          (1 + Aq) * ((((Mβ : ℝ) + 1) * (C₀ + 1) * 8) * (Real.log p.N ^ C₀ * Real.log p.N ^ Cg)) *
            envScale p R 1 t +
          (1 + Aq) * ((((Mβ : ℝ) + 1) * (C₀ + 1) * 8) * (Real.log p.N ^ C₀ * Real.log p.N ^ Cg)) *
            envScale p R 1 t := by
        linarith
      rw [e]; exact add_le_add a1 a2
    have h1 : Cv * (p.gammaStar + K.CX) ^ ev *
        (B.nu κ p.N * (U + Aq * envScale p R 1 t * (3 + 4 * K.CX))) ≤
        Cv * (2 ^ ev * Real.log p.N ^ (Cg * ev)) *
          (B.nu κ p.N * ((1 + Aq) *
            ((((Mβ : ℝ) + 1) * (C₀ + 1) * 16) * Real.log p.N ^ (C₀ + Cg)) * envScale p R 1 t)) := by
      have : 0 ≤ U + Aq * envScale p R 1 t * (3 + 4 * K.CX) := by positivity
      gcongr
    refine h1.trans ?_
    have h2 : Cv * (2 ^ ev * Real.log p.N ^ (Cg * ev)) *
        (B.nu κ p.N * ((1 + Aq) *
          ((((Mβ : ℝ) + 1) * (C₀ + 1) * 16) * Real.log p.N ^ (C₀ + Cg)) * envScale p R 1 t)) =
        B.nu κ p.N * ((Cv * 2 ^ ev * ((Mβ : ℝ) + 1) * (C₀ + 1) * 16) * Real.log p.N ^
          (Cg * ev + (C₀ + Cg)) *
          (1 + Aq) * envScale p R 1 t) := by
      rw [Real.rpow_add (by linarith) (Cg * ev)]; ring
    rw [h2]
    refine mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hg1) hν
    refine node_column_ring_s_asm_4_aux_KlogK hlog1 (by positivity) ?_ ?_
    · rw [hCw]; have h1 : 0 ≤ Cg * ev := by positivity
      linarith only [h1, hC₀, hCg]
    · rw [hCw]
      have h1 :=
        mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg hCv (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ev))
        (by positivity : (0 : ℝ) ≤ (Mβ : ℝ) + 1)) (by linarith : (0 : ℝ) ≤ C₀ + 1))
          (by norm_num : (0 : ℝ) ≤ 16)
      linarith only [h1]
  constructor
  · intro hpk l₁ q m
    have h0 : ∀ q : Fin 2, (piece Pr p R Nprev j).om.g 0 q t = fun _ ↦ 0 :=
      fun q ↦ (piece_bands_ring Pr p R Nprev j hj).2.2.2.2.2.1 q t
    have hE : ∀ l : ℕ, 1 ≤ l → ∀ q : Fin 2, ∃ G0 : ℝ, G0 ≤
        B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R 1 t) ∧
        EnvHypRing rg ((piece Pr p R Nprev j).om.g l q t) (p.gammaStar * p.ell) G0
          (p.N ^ (2 * p.β)) (p.N * l)
          (0 + 2 * Mβ + 3) := by
      intro l hl q
      refine ⟨_, ?_, himx ▸ (hEHp j hj le_rfl t ht l hl q).2⟩
      refine max_le (by positivity) ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hesle j hj) hC₀P) (by positivity)
    have hc := hcore (B.xc t) hxc (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hP
        p.M hKd p.N hN1
      (p.N ^ (2 * p.β)) hlam0 hlamN (piece Pr p R Nprev j).om t (B.nu κ p.N)
        (C₀ * Real.log p.N ^ C₀ * envScale p R 1 t)
      (Aq * envScale p R 1 t * (3 + 4 * K.CX)) hν (by positivity) (by positivity) h0 hE
        (hnode_of _ hpk) l₁ q m
    have hUle : C₀ * Real.log p.N ^ C₀ * envScale p R 1 t ≤
        ((Mβ : ℝ) + 1) * (C₀ * Real.log p.N ^ C₀) * envScale p R 1 t := by
      have h0 : 0 ≤ C₀ * Real.log p.N ^ C₀ * envScale p R 1 t := by positivity
      nlinarith only [mul_nonneg (Nat.cast_nonneg Mβ) h0, h0]
    exact ⟨hc.1.trans (hpar_fin _ (by positivity) hUle),
        hc.2.trans (hperp_fin _ (by positivity) hUle)⟩
  · intro hpk l₁ q m
    obtain ⟨h0', -, hE'⟩ := hSTp
    have h0 : ∀ q : Fin 2, (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g 0 q t =
        fun _ ↦ 0 :=
      fun q ↦ (h0' q).2
    have hE : ∀ l : ℕ, 1 ≤ l → ∀ q : Fin 2, ∃ G0 : ℝ,
        G0 ≤ B.nu κ p.N * l * ((Mβ : ℝ) * (C₀ * Real.log p.N ^ C₀) * envScale p R 1 t) ∧
        EnvHypRing rg ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l q t)
          (p.gammaStar * p.ell) G0
          (p.N ^ (2 * p.β)) (p.N * l) (0 + 2 * Mβ + 3) := by
      intro l hl q
      refine ⟨_, ?_, himx ▸ (hE' l hl q).2⟩
      have hmax : max 0 (C₀ * Real.log p.N ^ C₀) = C₀ * Real.log p.N ^ C₀ := max_eq_right hC₀P
      rw [hmax]
      have hj' : ((j - 1 : ℕ) : ℝ) ≤ (Mβ : ℝ) := by
        have : j - 1 ≤ Mβ := by omega
        exact_mod_cast this
      have : (B.nu κ p.N * (((j - 1 : ℕ) : ℝ) * (C₀ * Real.log p.N ^ C₀ * envScale p R 1 t))) * l ≤
          B.nu κ p.N * l * ((Mβ : ℝ) * (C₀ * Real.log p.N ^ C₀) * envScale p R 1 t) := by
        calc (B.nu κ p.N * (((j - 1 : ℕ) : ℝ) * (C₀ * Real.log p.N ^ C₀ * envScale p R 1 t))) * l
            = B.nu κ p.N * l * (((j - 1 : ℕ) : ℝ) *
              (C₀ * Real.log p.N ^ C₀) * envScale p R 1 t) := by ring
          _ ≤ _ := by gcongr
      exact this
    have hc := hcore (B.xc t) hxc (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hP
        p.M hKd p.N hN1
      (p.N ^ (2 * p.β)) hlam0 hlamN
        (sumTo (pieceFam Pr p R Nprev j) (j - 1)).om t (B.nu κ p.N)
      ((Mβ : ℝ) * (C₀ * Real.log p.N ^ C₀) * envScale p R 1 t)
      (Aq * envScale p R 1 t * (3 + 4 * K.CX)) hν (by positivity) (by positivity) h0 hE
        (hnode_of _ hpk) l₁ q m
    have hUle : (Mβ : ℝ) * (C₀ * Real.log p.N ^ C₀) * envScale p R 1 t ≤
        ((Mβ : ℝ) + 1) * (C₀ * Real.log p.N ^ C₀) * envScale p R 1 t := by
      have h0 : 0 ≤ C₀ * Real.log p.N ^ C₀ * envScale p R 1 t := by positivity
      nlinarith only [h0]
    exact ⟨hc.1.trans (hpar_fin _ (by positivity) hUle),
        hc.2.trans (hperp_fin _ (by positivity) hUle)⟩

/-- The W3 estimate with the factor `1 + Aq` absorbed into the constant. -/
private theorem node_column_ring_s_asm_4_aux_W3final (rg : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr Cw : ℝ, 0 ≤ Cw ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
      (∀ l₁ ∈ Finset.range ((piece Pr p R Nprev j).om.L + 1), ∀ (q m : Fin 2),
          |vParSRing rg (B.xc t) p.N l₁ (R.X t) ((piece Pr p R Nprev j).om.g l₁ q t) p.M 0 m| +
            |vParCRing rg (B.xc t) p.N l₁ (R.X t) ((piece Pr p R Nprev j).om.g l₁ q t) p.M 0 m| ≤
            B.nu κ p.N * ((Cw * Real.log p.N ^ Cw) * envScale p R 1 t) / p.N ∧
          |vPerpSRing rg (B.xc t) p.N l₁ (R.X t) ((piece Pr p R Nprev j).om.g l₁ q t) p.M 0 m| +
            |vPerpCRing rg (B.xc t) p.N l₁ (R.X t) ((piece Pr p R Nprev j).om.g l₁ q t) p.M 0 m| ≤
            B.nu κ p.N * ((Cw * Real.log p.N ^ Cw) * envScale p R 1 t) / p.N ^ 2) ∧
      (∀ l₁ ∈ Finset.range ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.L + 1),
                ∀ (q m : Fin 2),
          |vParSRing rg (B.xc t) p.N l₁ (R.X t)
              ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l₁ q t) p.M 0 m| +
            |vParCRing rg (B.xc t) p.N l₁ (R.X t)
                ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l₁ q t) p.M 0 m| ≤
            B.nu κ p.N * ((Cw * Real.log p.N ^ Cw) * envScale p R 1 t) / p.N ∧
          |vPerpSRing rg (B.xc t) p.N l₁ (R.X t)
              ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l₁ q t) p.M 0 m| +
            |vPerpCRing rg (B.xc t) p.N l₁ (R.X t)
                ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l₁ q t) p.M 0 m| ≤
            B.nu κ p.N * ((Cw * Real.log p.N ^ Cw) * envScale p R 1 t) / p.N ^ 2) := by
  obtain ⟨N₀, Cw₀, hCw₀, hW⟩ := node_column_ring_s_asm_4_aux_W3 rg Pr β Cg hCg
  obtain ⟨N₁, Cq, hCq, hpk⟩ := node_column_ring_s_for_2_aux_pkPiece rg Pr β Cg hCg
  obtain ⟨N₂, Cs, hCs, hps⟩ := node_column_ring_s_for_2_aux_pkSum rg Pr β Cg hCg
  set Cw : ℝ := Cw₀ * (1 + Cq + Cs) + Cw₀ + Cq + Cs with hCw
  refine ⟨max N₀ (max N₁ N₂), Cw, by positivity, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA j hj hjM t ht
  have hN₀ : N₀ ≤ p.N := (le_max_left _ _).trans hpN
  have hN₁ : N₁ ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hpN
  have hN₂ : N₂ ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hpN
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hν : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; positivity
  have hg1 : 0 ≤ envScale p R 1 t := by
    unfold envScale; have := (hA t ht).1
    have : 0 < p.thetaSeed := p.thetaSeed_pos
    positivity
  have hcmp0 : Cw₀ * Real.log p.N ^ Cw₀ ≤ Cw * Real.log p.N ^ Cw :=
    node_column_ring_s_asm_4_aux_KlogK hlog1 hCw₀ (by rw [hCw]; nlinarith only [hCw₀, hCq, hCs])
      (by rw [hCw]; nlinarith only [hCw₀, hCq, hCs])
  have hcmp : ∀ A : ℝ, 0 ≤ A → A ≤ Cq + Cs →
      Cw₀ * Real.log p.N ^ Cw₀ * (1 + A * Real.log p.N ^ A) ≤ Cw * Real.log p.N ^ Cw := by
    intro A hA0 hAle
    have hLA : 1 ≤ Real.log p.N ^ A := Real.one_le_rpow hlog1 hA0
    have h1 : 1 + A * Real.log p.N ^ A ≤ (1 + A) * Real.log p.N ^ A := by nlinarith only [hLA, hA0]
    have h2 : Cw₀ * Real.log p.N ^ Cw₀ * (1 + A * Real.log p.N ^ A) ≤
        (Cw₀ * (1 + A)) * Real.log p.N ^ (Cw₀ + A) := by
      rw [Real.rpow_add (by linarith)]
      have : 0 ≤ Cw₀ * Real.log p.N ^ Cw₀ := by positivity
      calc Cw₀ * Real.log p.N ^ Cw₀ * (1 + A * Real.log p.N ^ A)
          ≤ Cw₀ * Real.log p.N ^ Cw₀ * ((1 + A) * Real.log p.N ^ A) :=
            mul_le_mul_of_nonneg_left h1 this
        _ = (Cw₀ * (1 + A)) * (Real.log p.N ^ Cw₀ * Real.log p.N ^ A) := by ring
    refine h2.trans (node_column_ring_s_asm_4_aux_KlogK hlog1 (by positivity) ?_ ?_)
    · rw [hCw]; nlinarith only [hCw₀, hCq, hCs, hA0, hAle]
    · rw [hCw]; nlinarith only [hCw₀, hCq, hCs, hA0, hAle]
  have hWp := hW p hpβ hN₀ R K Nprev hH hA j hj hjM t ht
  constructor
  · intro l₁ _ q m
    have hAq : 0 ≤ Cq * Real.log p.N ^ Cq := by positivity
    have hyp : ∀ l : ℕ, 1 ≤ l → ∀ q : Fin 2,
        |(piece Pr p R Nprev j).om.g l q t 0| ≤
            B.nu κ p.N * l * (Cq * Real.log p.N ^ Cq * envScale p R 1 t) ∧
        ∀ m : Fin 2, |pd m ((piece Pr p R Nprev j).om.g l q t) 0| ≤
          B.nu κ p.N * l * (Cq * Real.log p.N ^ Cq * envScale p R 1 t) := by
      intro l _ q
      have h := hpk p hpβ hN₁ R K Nprev hH hA j hj hjM t ht l q
      exact ⟨h.2.2.1, fun m ↦ (h.2.2.2 m).2⟩
    obtain ⟨h1, h2⟩ := (hWp (Cq * Real.log p.N ^ Cq) hAq).1 hyp l₁ q m
    constructor
    · refine h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcmp0 hg1) hν) hNpos.le)
    · refine h2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hν) (by positivity))
      exact mul_le_mul_of_nonneg_right (hcmp Cq hCq (by linarith)) hg1
  · intro l₁ _ q m
    have hAs : 0 ≤ Cs * Real.log p.N ^ Cs := by positivity
    have hyp : ∀ l : ℕ, 1 ≤ l → ∀ q : Fin 2,
        |(sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l q t 0| ≤
          B.nu κ p.N * l * (Cs * Real.log p.N ^ Cs * envScale p R 1 t) ∧
        ∀ m : Fin 2, |pd m ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l q t) 0| ≤
          B.nu κ p.N * l * (Cs * Real.log p.N ^ Cs * envScale p R 1 t) := by
      intro l _ q
      have h := hps p hpβ hN₂ R K Nprev hH hA j hj hjM (j - 1) (by omega) t ht l q
      exact ⟨h.2.2.1, fun m ↦ (h.2.2.2 m).2⟩
    obtain ⟨h1, h2⟩ := (hWp (Cs * Real.log p.N ^ Cs) hAs).2 hyp l₁ q m
    constructor
    · refine h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcmp0 hg1) hν) hNpos.le)
    · refine h2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hν) (by positivity))
      exact mul_le_mul_of_nonneg_right (hcmp Cs hCs (by linarith)) hg1

set_option maxHeartbeats 400000 in
-- 215077 heartbeats: 18 `linarith`, 6 `positivity`, 2 `nlinarith`; 197-line proof, 9-line statement
/-- Row O12 of piece `j` is at most `ν l C (log N) ^ C θ_seed growth N ^ (-1 + β)` at the node. -/
theorem node_column_ring_s_for_2_aux_rowO12 (rg : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr C : ℝ, 0 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ s ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        |(Def46r.FtO_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0| ≤
          B.nu κ p.N * l * (C * Real.log p.N ^ C * p.thetaSeed *
            R.growth s * p.N ^ (-1 + p.β)) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, 0, le_rfl, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  obtain ⟨Nq, Cq, hCq0, hQ⟩ := node_column_ring_s_for_2_aux_pkPiece rg Pr β Cg hCg
  obtain ⟨Ns, Cs, hCs0, hS⟩ := node_column_ring_s_for_2_aux_pkSum rg Pr β Cg hCg
  obtain ⟨Nw, C3, hC30, hW⟩ := node_column_ring_s_asm_4_aux_W3final rg Pr β Cg hCg
  obtain ⟨Cw, hCwdef⟩ : ∃ Cw : ℝ, Cw = 1 + Cq + Cs + C3 + Cg := ⟨_, rfl⟩
  have hCw1 : 1 ≤ Cw := by rw [hCwdef]; linarith
  obtain ⟨Lb, hLbdef⟩ : ∃ Lb : ℝ, Lb = (2 : ℝ) ^ (Mβ + 1) := ⟨_, rfl⟩
  have hLb0 : 0 ≤ Lb := by rw [hLbdef]; positivity
  refine ⟨max (max Nq Ns) Nw, 12288 * (Lb + 1) ^ 4 * Cw ^ 3 + 3 * Cw + Cg, by positivity, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA j hj hjM s hs l q
  have hG := hH.gauge
  have hM : p.M = Mβ := by simp [Layer.LayerParams.M, hMβ, hpβ]
  have hNq : Nq ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or]) hpN
  have hNs : Ns ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hNw : Nw ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, or_true]) hpN
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hν : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hΘ : 0 < p.thetaSeed := p.thetaSeed_pos
  obtain ⟨hgr, hamp2⟩ := hA s hs
  have hpark0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hamp : R.growth s * p.thetaSeed ≤ 64 * p.thetaPark := by linarith
  have hRHS : 0 ≤ B.nu κ p.N * l * ((12288 * (Lb + 1) ^ 4 * Cw ^ 3 + 3 * Cw + Cg) *
      Real.log p.N ^ (12288 * (Lb + 1) ^ 4 * Cw ^ 3 + 3 * Cw + Cg) * p.thetaSeed * R.growth s *
        p.N ^ (-1 + p.β)) := by
    positivity
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have e0 : (Def46r.FtO_quad B R p.N (pieceFam Pr p R Nprev j) j).g 0 q s 0 = 0 := by rfl
    rw [e0, abs_zero]; exact hRHS
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = Cw * Real.log p.N ^ Cw := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    rw [hAdef]; have := Real.one_le_rpow hlog1 (by linarith : (0 : ℝ) ≤ Cw); nlinarith
  have hKA : ∀ {Kc : ℝ}, 0 ≤ Kc → Kc ≤ Cw → Kc * Real.log p.N ^ Kc ≤ A := fun hK hKC ↦ by
    rw [hAdef]; exact node_column_ring_s_for_2_aux_KlogK hlog1 hK hKC
  have hCqA : Cq * Real.log p.N ^ Cq ≤ A := hKA hCq0 (by rw [hCwdef]; linarith)
  have hCsA : Cs * Real.log p.N ^ Cs ≤ A := hKA hCs0 (by rw [hCwdef]; linarith)
  have hC3A : C3 * Real.log p.N ^ C3 ≤ A := hKA hC30 (by rw [hCwdef]; linarith)
  have hCgA : Real.log p.N ^ Cg ≤ A := by
    have h := hKA hCg (by rw [hCwdef]; linarith)
    rcases eq_or_lt_of_le hCg with h0 | hpos
    · rw [← h0, Real.rpow_zero]; exact hA1
    · have : Real.log p.N ^ Cg ≤ Cg * Real.log p.N ^ Cg ∨ Cg < 1 := by
        by_cases hc : 1 ≤ Cg
        · left; exact le_mul_of_one_le_left (Real.rpow_nonneg hlog0 _) hc
        · right; linarith
      rcases this with h1 | h1
      · exact h1.trans h
      · rw [hAdef]
        calc Real.log p.N ^ Cg ≤ Real.log p.N ^ Cw := Real.rpow_le_rpow_of_exponent_le hlog1
              (by rw [hCwdef]; linarith)
          _ ≤ Cw * Real.log p.N ^ Cw := le_mul_of_one_le_left (Real.rpow_nonneg hlog0 _) hCw1
  obtain ⟨𝔤, h𝔤def⟩ : ∃ 𝔤 : ℝ, 𝔤 = envScale p R 1 s := ⟨_, rfl⟩
  have h𝔤0 : 0 ≤ 𝔤 := by
    rw [h𝔤def]; exact (envScale_le_envScale_one_ring p R s hgr hN1 1 le_rfl).1
  have h𝔤eq : 𝔤 = R.growth s * p.thetaSeed := by rw [h𝔤def]; unfold envScale; norm_num
  obtain ⟨hXg, hγG, hB⟩ := node_column_ring_s_for_2_aux_pkX Pr p R K hH s hs
  obtain ⟨⟨_, hLω⟩, hLsum⟩ := hB j hj
  have hstab := pjw_s_pot_6_auxdStable Pr p R Nprev j
  have hZj : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j := (hstab j).1 le_rfl
  have h2j : ((2 : ℕ) ^ j : ℝ) ≤ Lb := by
    rw [hLbdef]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL1 : ((pieceFam Pr p R Nprev j j).om.L : ℝ) ≤ Lb := by
    rw [hZj]; exact le_trans (by exact_mod_cast hLω) h2j
  have hL2 : ((sumTo (pieceFam Pr p R Nprev j) j).om.L : ℝ) ≤ Lb :=
    le_trans (by exact_mod_cast (hLsum j le_rfl).2) h2j
  have hL3 : ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.L : ℝ) ≤ Lb := by
    have h := (hLsum (j - 1) (by omega)).2
    have h' : ((2 : ℕ) ^ (j - 1) : ℝ) ≤ Lb := by
      rw [hLbdef]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by exact_mod_cast h) h'
  have hX : ∀ m : Fin 2, |pd m (R.X s) 0| ≤ A := fun m ↦
    ((hXg m).trans hγG).trans ((le_of_eq (by unfold Layer.LayerParams.gauge; rfl)).trans hCgA)
  obtain ⟨hW1, hW2⟩ := hW p hpβ hNw R K Nprev hH hA j hj hjM s hs
  have hWle : B.nu κ p.N * ((C3 * Real.log p.N ^ C3) * envScale p R 1 s) ≤
      B.nu κ p.N * (A * 𝔤) := by
    rw [h𝔤def]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC3A (h𝔤def ▸ h𝔤0)) hν
  have hpar1 : ∀ l₁ ∈ Finset.range ((pieceFam Pr p R Nprev j j).om.L + 1), ∀ (q m : Fin 2),
      |vParSRing rg (B.xc s) p.N l₁ (R.X s) ((pieceFam Pr p R Nprev j j).om.g l₁ q s) p.M 0 m| +
        |vParCRing rg (B.xc s) p.N l₁ (R.X s) ((pieceFam Pr p R Nprev j j).om.g l₁ q s) p.M 0 m| ≤
          B.nu κ p.N * (A * 𝔤) / p.N := by
    rw [hZj]; intro l₁ hl₁ q m
    exact ((hW1 l₁ hl₁ q m).1).trans (div_le_div_of_nonneg_right hWle hNpos.le)
  have hperp1 : ∀ l₁ ∈ Finset.range ((pieceFam Pr p R Nprev j j).om.L + 1), ∀ (q m : Fin 2),
      |vPerpSRing rg (B.xc s) p.N l₁ (R.X s) ((pieceFam Pr p R Nprev j j).om.g l₁ q s) p.M 0 m| +
        |vPerpCRing rg (B.xc s) p.N l₁ (R.X s) ((pieceFam Pr p R Nprev j j).om.g l₁ q s) p.M 0 m| ≤
          B.nu κ p.N * (A * 𝔤) / p.N ^ 2 := by
    rw [hZj]; intro l₁ hl₁ q m
    exact ((hW1 l₁ hl₁ q m).2).trans (div_le_div_of_nonneg_right hWle (by positivity))
  have hpar2 : ∀ l₁ ∈ Finset.range ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.L + 1),
      ∀ (q m : Fin 2),
      |vParSRing rg (B.xc s) p.N l₁ (R.X s)
          ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l₁ q s) p.M 0 m| +
        |vParCRing rg (B.xc s) p.N l₁ (R.X s)
            ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l₁ q s) p.M 0 m| ≤
          B.nu κ p.N * (A * 𝔤) / p.N := fun l₁ hl₁ q m ↦
    ((hW2 l₁ hl₁ q m).1).trans (div_le_div_of_nonneg_right hWle hNpos.le)
  have hperp2 : ∀ l₁ ∈ Finset.range ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.L + 1),
      ∀ (q m : Fin 2),
      |vPerpSRing rg (B.xc s) p.N l₁ (R.X s)
          ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l₁ q s) p.M 0 m| +
        |vPerpCRing rg (B.xc s) p.N l₁ (R.X s)
            ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.g l₁ q s) p.M 0 m| ≤
          B.nu κ p.N * (A * 𝔤) / p.N ^ 2 := fun l₁ hl₁ q m ↦
    ((hW2 l₁ hl₁ q m).2).trans (div_le_div_of_nonneg_right hWle (by positivity))
  have hμ0 : 0 ≤ B.nu κ p.N * (Lb + 1) := mul_nonneg hν (by linarith)
  have h2j2 : 2 * (((2 : ℕ) ^ j : ℕ) : ℝ) ≤ Lb := by
    rw [hLbdef]
    have : 2 ^ (j + 1) ≤ 2 ^ (Mβ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h' : ((2 ^ (j + 1) : ℕ) : ℝ) ≤ ((2 ^ (Mβ + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h' ⊢
    have e : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
    linarith [h', e]
  have hfold : ∀ {Kc : ℝ} {l₂ L : ℕ} {x : ℝ}, 0 ≤ Kc → Kc * Real.log p.N ^ Kc ≤ A →
      l₂ ∈ Finset.range (L + 1) →
      2 * (L : ℝ) ≤ Lb → |x| ≤ B.nu κ p.N * l₂ * (Kc * Real.log p.N ^ Kc * envScale p R 1 s) →
      2 * |x| ≤ B.nu κ p.N * (Lb + 1) * (A * 𝔤) := by
    intro Kc l₂ L x hK hKA' hl₂ hL hx
    have hl₂' : (l₂ : ℝ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hl₂)
    have h2 : 2 * (l₂ : ℝ) ≤ Lb + 1 := by linarith
    rw [← h𝔤def] at hx
    calc 2 * |x| ≤ 2 * (B.nu κ p.N * l₂ * (Kc * Real.log p.N ^ Kc * 𝔤)) := by linarith
      _ = B.nu κ p.N * (2 * l₂) * ((Kc * Real.log p.N ^ Kc) * 𝔤) := by ring
      _ ≤ B.nu κ p.N * (Lb + 1) * (A * 𝔤) := by gcongr
  have hLωj : 2 * (((pieceFam Pr p R Nprev j j).om.L : ℕ) : ℝ) ≤ Lb := by
    rw [hZj]
    have h : (((piece Pr p R Nprev j).om.L : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast hLω
    linarith
  have hLsj : 2 * (((sumTo (pieceFam Pr p R Nprev j) j).om.L : ℕ) : ℝ) ≤ Lb := by
    have h : (((sumTo (pieceFam Pr p R Nprev j) j).om.L : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
      exact_mod_cast (hLsum j le_rfl).2
    linarith
  have hQd1 : ∀ l₂ ∈ Finset.range ((sumTo (pieceFam Pr p R Nprev j) j).om.L + 1),
      ∀ (q m : Fin 2),
      2 * |pd m ((sumTo (pieceFam Pr p R Nprev j) j).om.g l₂ q s) 0| ≤
        B.nu κ p.N * (Lb + 1) * (A * 𝔤) :=
    fun l₂ hl₂ q m ↦ hfold hCs0 hCsA hl₂ hLsj
      (((hS p hpβ hNs R K Nprev hH hA j hj hjM j le_rfl s hs l₂ q).2.2.2 m).2)
  have hQ01 : ∀ l₂ ∈ Finset.range ((sumTo (pieceFam Pr p R Nprev j) j).om.L + 1),
      ∀ (q : Fin 2),
      2 * |(sumTo (pieceFam Pr p R Nprev j) j).om.g l₂ q s 0| ≤
        B.nu κ p.N * (Lb + 1) * (A * 𝔤) :=
    fun l₂ hl₂ q ↦ hfold hCs0 hCsA hl₂ hLsj
      ((hS p hpβ hNs R K Nprev hH hA j hj hjM j le_rfl s hs l₂ q).2.2.1)
  have hQd2 : ∀ l₂ ∈ Finset.range ((pieceFam Pr p R Nprev j j).om.L + 1), ∀ (q m : Fin 2),
      2 * |pd m ((pieceFam Pr p R Nprev j j).om.g l₂ q s) 0| ≤ B.nu κ p.N * (Lb + 1) * (A * 𝔤) := by
    intro l₂ hl₂ q m
    have h := ((hQ p hpβ hNq R K Nprev hH hA j hj hjM s hs l₂ q).2.2.2 m).2
    rw [← hZj] at h
    exact hfold hCq0 hCqA hl₂ hLωj h
  have hQ02 : ∀ l₂ ∈ Finset.range ((pieceFam Pr p R Nprev j j).om.L + 1), ∀ (q : Fin 2),
      2 * |(pieceFam Pr p R Nprev j j).om.g l₂ q s 0| ≤ B.nu κ p.N * (Lb + 1) * (A * 𝔤) := by
    intro l₂ hl₂ q
    have h := (hQ p hpβ hNq R K Nprev hH hA j hj hjM s hs l₂ q).2.2.1
    rw [← hZj] at h
    exact hfold hCq0 hCqA hl₂ hLωj h
  have hpt := node_column_ring_s_for_2_aux_O12_point R p.N (pieceFam Pr p R Nprev j) j l q s A 𝔤
      Lb (B.nu κ p.N)
    (B.nu κ p.N * (Lb + 1)) hA1 h𝔤0 hN1 hν hμ0 hL1 hL2 hL3 hpar1 hperp1 hpar2 hperp2 hQd1
      hQ01 hQd2 hQ02 hX
  have hνN : B.nu κ p.N ≤ p.N * p.gauge Cg := by
    obtain ⟨hκ0, hκ, -⟩ := hG.kappa
    obtain ⟨hA1', hAf⟩ := hG.Aflat
    change p.N * Real.sqrt (κ / B.Aflat) ≤ p.N * p.gauge Cg
    refine mul_le_mul_of_nonneg_left ?_ hNpos.le
    rw [Real.sqrt_le_left (by linarith)]
    calc κ / B.Aflat ≤ κ := div_le_self hκ0.le hA1'
      _ ≤ p.gauge Cg := hκ
      _ ≤ p.gauge Cg ^ 2 := by nlinarith
  have hnu2 : 0 ≤ B.nu κ p.N ∧ B.nu κ p.N ≤ p.N * p.gauge Cg := ⟨hν, hνN⟩
  have habs : 192 * (Lb + 1) ^ 3 * (Cw * Real.log p.N ^ Cw) ^ 3 * (R.growth s * p.thetaSeed) ^ 2 *
      (B.nu κ p.N / p.N) *
      (B.nu κ p.N * (Lb + 1)) ≤ B.nu κ p.N * ((12288 * (Lb + 1) ^ 4 * Cw ^ 3 + 3 * Cw + Cg) *
        Real.log p.N ^ (12288 * (Lb + 1) ^ 4 * Cw ^ 3 + 3 * Cw + Cg) * p.thetaSeed * R.growth s *
          p.N ^ (-1 + p.β)) :=
    node_column_ring_s_for_2_aux_O12_absorb p Cg Cw Lb (B.nu κ p.N) (R.growth s) hCg hCw1 hLb0 hlog1
      hN1 hgr hamp hnu2
  rw [hAdef, h𝔤eq] at hpt
  have hfin := hpt.trans habs
  refine hfin.trans ?_
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  calc B.nu κ p.N * ((12288 * (Lb + 1) ^ 4 * Cw ^ 3 + 3 * Cw + Cg) *
        Real.log p.N ^ (12288 * (Lb + 1) ^ 4 * Cw ^ 3 + 3 * Cw + Cg) * p.thetaSeed * R.growth s *
          p.N ^ (-1 + p.β))
      = B.nu κ p.N * 1 * ((12288 * (Lb + 1) ^ 4 * Cw ^ 3 + 3 * Cw + Cg) *
        Real.log p.N ^ (12288 * (Lb + 1) ^ 4 * Cw ^ 3 + 3 * Cw + Cg) * p.thetaSeed * R.growth s *
          p.N ^ (-1 + p.β)) := by ring
    _ ≤ B.nu κ p.N * l * ((12288 * (Lb + 1) ^ 4 * Cw ^ 3 + 3 * Cw + Cg) *
        Real.log p.N ^ (12288 * (Lb + 1) ^ 4 * Cw ^ 3 + 3 * Cw + Cg) * p.thetaSeed * R.growth s *
          p.N ^ (-1 + p.β)) := by
        gcongr

/-- Row G5 of piece `j` is at most `C (log N) ^ C θ_seed growth N ^ (-1 + β)` at the node. -/
theorem node_column_ring_s_cyl_1_aux_rowG5 (rg : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr C : ℝ, 0 ≤ C ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ s ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        |(Def46r.FtG_quad B R p.N (pieceFam Pr p R Nprev j) j).g l q s 0| ≤
          C * Real.log p.N ^ C * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β) := by
  obtain ⟨N₁, Cq, hCq, hPk⟩ := node_column_ring_s_for_2_aux_pkPiece rg Pr β Cg hCg
  obtain ⟨N₂, Cs, hCs, hSum⟩ := node_column_ring_s_for_2_aux_pkSum rg Pr β Cg hCg
  obtain ⟨N₃, Cw, hCw, hW⟩ := node_column_ring_s_asm_4_aux_W3final rg Pr β Cg hCg
  set Cu : ℝ := max (max 1 Cg) (max Cq (max Cs Cw))
  have hCu1 : 1 ≤ Cu := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCug : Cg ≤ Cu := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCuq : Cq ≤ Cu := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCus : Cs ≤ Cu := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hCuw : Cw ≤ Cu := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_max_right _ _)
  have hCu0 : 0 ≤ Cu := by linarith
  set Lb : ℝ := (2 : ℝ) ^ (Nat.ceil (1 / β ^ 2))
  have hLb0 : 0 ≤ Lb := by positivity
  refine ⟨max (max N₁ N₂) (max N₃ (Real.exp 1)), 12288 * (Lb + 1) ^ 3 * Cu ^ 3 + 3 * Cu +
      Cg, by positivity, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA j hj hjM s hs l q
  have hN1 : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpN
  have hN2 : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpN
  have hN3 : N₃ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpN
  have hNe : Real.exp 1 ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpN
  have hN : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNpos : 0 < p.N := by linarith
  have hlog : 1 ≤ Real.log p.N := by
    have := Real.log_le_log (Real.exp_pos 1) hNe; rwa [Real.log_exp] at this
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  set A : ℝ := Cu * Real.log p.N ^ Cu with hAdef
  have hA1 : 1 ≤ A := by
    have h1 : 1 ≤ Real.log p.N ^ Cu := by
      have := Real.rpow_le_rpow_of_exponent_le hlog hCu0
      rwa [Real.rpow_zero] at this
    rw [hAdef]; nlinarith
  have hmono : ∀ C' : ℝ, 0 ≤ C' → C' ≤ Cu → C' * Real.log p.N ^ C' ≤ A := fun C' h0 hle ↦
    node_column_ring_s_for_2_aux_KlogK hlog h0 hle
  have hgauge : p.gauge Cg ≤ A := by
    unfold Layer.LayerParams.gauge
    have h1 : Real.log p.N ^ Cg ≤ Real.log p.N ^ Cu := Real.rpow_le_rpow_of_exponent_le hlog hCug
    have h2 : Real.log p.N ^ Cu ≤ Cu * Real.log p.N ^ Cu := by nlinarith
    rw [hAdef]; linarith
  set gg : ℝ := envScale p R 1 s with hgg
  have hgr : 0 ≤ R.growth s := (hA s hs).1
  have hθpark0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hamp : R.growth s * p.thetaSeed ≤ 64 * p.thetaPark := by
    linarith [(hA s hs).2, hθpark0]
  have hts : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hggeq : gg = R.growth s * p.thetaSeed := by
    rw [hgg]; unfold envScale; simp
  have hgg0 : 0 ≤ gg := by rw [hggeq]; positivity
  have hnu := Layer.piece_size_om_aux_nu p B.toBackground K Nprev Cg hH.gauge
  have hν0 : 0 ≤ B.nu κ p.N := hnu.1
  have hstab := pjw_s_pot_6_auxdStable Pr p R Nprev j
  have hZj : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j := (hstab j).1 le_rfl
  obtain ⟨hXb, hγg, hbands⟩ := node_column_ring_s_for_2_aux_pkX Pr p R K hH s hs
  obtain ⟨⟨hbj1, hbj2⟩, hbsum⟩ := hbands j hj
  have hM : p.M = Nat.ceil (1 / β ^ 2) := by unfold Layer.LayerParams.M; rw [hpβ]
  have hpow2 : ∀ n, n ≤ p.M → ((2 : ℝ)) ^ n ≤ Lb := fun n hn ↦
    pow_le_pow_right₀ (by norm_num) (hn.trans (le_of_eq hM))
  have hL1 : (((pieceFam Pr p R Nprev j) j).om.L : ℝ) ≤ Lb := by
    rw [hZj]; exact le_trans (by exact_mod_cast hbj2) (hpow2 j hjM)
  have hL4 : (((pieceFam Pr p R Nprev j) j).th.L : ℝ) ≤ Lb := by
    rw [hZj]; exact le_trans (by exact_mod_cast hbj1) (hpow2 j hjM)
  have hL2 : ((sumTo (pieceFam Pr p R Nprev j) j).th.L : ℝ) ≤ Lb :=
    le_trans (by exact_mod_cast (hbsum j le_rfl).1) (hpow2 j hjM)
  have hL3 : ((sumTo (pieceFam Pr p R Nprev j) (j - 1)).om.L : ℝ) ≤ Lb :=
    le_trans (by exact_mod_cast (hbsum (j - 1) (by omega)).2) (hpow2 (j - 1) (by omega))
  have hcmp : ∀ C' : ℝ, 0 ≤ C' → C' ≤ Cu → C' * Real.log p.N ^ C' * envScale p R 1 s ≤ A * gg :=
    fun C' h0 hle ↦ by
    rw [hgg]; exact mul_le_mul_of_nonneg_right (hmono C' h0 hle) (by rw [← hgg]; exact hgg0)
  have hcmpν : ∀ C' : ℝ, 0 ≤ C' → C' ≤ Cu → ∀ e : ℕ,
      B.nu κ p.N * ((C' * Real.log p.N ^ C') * envScale p R 1 s) / p.N ^ e ≤
        B.nu κ p.N * (A * gg) / p.N ^ e :=
    fun C' h0 hle e ↦ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hcmp C' h0 hle) hν0)
      (by positivity)
  obtain ⟨hW1, hW2⟩ := hW p hpβ hN3 R K Nprev hH hA j hj hjM s hs
  have key := node_column_ring_s_cyl_2_aux_G5_point R p.N (pieceFam Pr p R Nprev j) j l q s A gg
      Lb (B.nu κ p.N)
    hA1 hgg0 hN hν0 hL1 hL2 hL3 hL4
    (fun l₁ hl₁ q' m ↦ by
      rw [hZj] at hl₁ ⊢
      have h := (hW1 l₁ hl₁ q' m).1
      have h' := hcmpν Cw hCw hCuw 1
      rw [pow_one] at h'
      exact h.trans h')
    (fun l₁ hl₁ q' m ↦ by
      rw [hZj] at hl₁ ⊢
      exact (hW1 l₁ hl₁ q' m).2.trans (hcmpν Cw hCw hCuw 2))
    (fun l₁ hl₁ q' m ↦ by
      have h := (hW2 l₁ hl₁ q' m).1
      have h' := hcmpν Cw hCw hCuw 1
      rw [pow_one] at h'
      exact h.trans h')
    (fun l₁ hl₁ q' m ↦ (hW2 l₁ hl₁ q' m).2.trans (hcmpν Cw hCw hCuw 2))
    (fun l₂ _ s' m ↦
          ((hSum p hpβ hN2 R K Nprev hH hA j hj hjM j le_rfl s hs l₂ s').2.2.2 m).1.trans
          (hcmp Cs hCs hCus))
    (fun l₂ _ s' ↦
          (hSum p hpβ hN2 R K Nprev hH hA j hj hjM j le_rfl s hs l₂ s').2.1.trans
          (hcmp Cs hCs hCus))
    (fun l₂ _ s' m ↦ by
      rw [hZj]
      exact ((hPk p hpβ hN1 R K Nprev hH hA j hj hjM s hs l₂ s').2.2.2 m).1.trans
          (hcmp Cq hCq hCuq))
    (fun l₂ _ s' ↦ by
      rw [hZj]
      exact (hPk p hpβ hN1 R K Nprev hH hA j hj hjM s hs l₂ s').2.1.trans (hcmp Cq hCq hCuq))
    (fun m ↦ (hXb m).trans (hγg.trans hgauge))
  have absorb := node_column_ring_s_cyl_2_aux_G5_absorb p Cg Cu Lb (B.nu κ p.N) (R.growth s) hCg
      hCu1 hLb0 hlog hN hgr
    hamp hnu
  rw [hggeq, hAdef] at key
  exact key.trans absorb

end Layer
end Ring
end EulerBlowup
