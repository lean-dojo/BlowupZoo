/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Layer.Recipe.NodeColumnG4.BeyondFrozen

/-!
# Node column bounds of the ring recipe

`node_column_ring_s_asm_5_aux_main` gives the node column of the pieces: past a threshold in `N`,
each piece at the node is at most `C (log N) ^ C envScale 1 N ^ (-1 + β)`, times `ν l` for the
vorticity. The gauge facts under the recipe hypotheses
(`node_column_ring_s_asm_5_aux_common_gauge`) and the absorption of products below the gauge
(`node_column_ring_s_asm_5_aux_common_absorb`) collect the constants. The bound on row G4 at the
node is in `EulerBlowup.Layer.Recipe.NodeColumnG4.BeyondFrozen`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer
variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- Gauge facts under the recipe hypotheses: `1 ≤ Nprev ≤ gauge`, `r₀` and `1/r₀` and `|μ|` at most
the gauge, and the gauge is multiplicative and monotone in its exponent. -/
theorem node_column_ring_s_asm_5_aux_common_gauge {p : Layer.LayerParams} {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    {R : NodeRecipeKin κ p.M B} {K : Layer.S4Const} {Nprev Cg : ℝ} (hH : RecipeHyp p R K Nprev Cg)
    (hCg : 0 ≤ Cg) :
    0 < p.N ∧ 1 ≤ p.N ∧ 1 ≤ Real.log p.N ∧ 1 ≤ p.gauge Cg ∧
    p.gammaStar ≤ p.gauge Cg ∧ K.CX ≤ p.gauge Cg ∧ K.CR' ≤ p.gauge Cg ∧ K.Tera ≤ p.gauge Cg ∧
    K.P ≤ p.gauge Cg ∧
    (1 ≤ B.Aflat ∧ B.Aflat ≤ p.gauge Cg) ∧ (0 < κ ∧ κ ≤ p.gauge Cg ∧ (p.gauge Cg)⁻¹ ≤ κ) ∧
    (1 ≤ Nprev ∧ Nprev ≤ p.gauge Cg) ∧ (g.r₀ ≤ p.gauge Cg ∧ g.r₀⁻¹ ≤ p.gauge Cg) ∧
    (∀ t ∈ Icc B.tIn B.τ, |B.mu t| ≤ p.gauge Cg) ∧
    (∀ a b : ℝ, p.gauge a * p.gauge b = p.gauge (a + b)) ∧
    (∀ a b : ℝ, a ≤ b → p.gauge a ≤ p.gauge b) := by
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  refine ⟨hNpos, hN1, hlog1, ?_, hG.gammaStar, hG.CX, hG.CR', hG.Tera, hG.P, hG.Aflat,
      hG.kappa, hG.Nprev,
    hH.r0_gauge, hH.mu_gauge, ?_, ?_⟩
  · unfold Layer.LayerParams.gauge; exact Real.one_le_rpow hlog1 hCg
  · intro a b; unfold Layer.LayerParams.gauge; rw [← Real.rpow_add (by linarith)]
  · intro a b hab; unfold Layer.LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog1 hab

/-- Products of two or three quantities below the gauge are below the gauge with doubled or tripled
exponent, and `a (log N) ^ e ≤ C (log N) ^ C` for `a, e ≤ C`. -/
private theorem node_column_ring_s_asm_5_aux_common_absorb {p : Layer.LayerParams} {Cg : ℝ}
    (hlog : 1 ≤ Real.log p.N) :
    (∀ x y : ℝ, 0 ≤ x → x ≤ p.gauge Cg → 0 ≤ y → y ≤ p.gauge Cg → x * y ≤ p.gauge (2 * Cg)) ∧
    (∀ x y z : ℝ, 0 ≤ x → x ≤ p.gauge Cg → 0 ≤ y → y ≤ p.gauge Cg → 0 ≤ z → z ≤ p.gauge Cg →
      x * y * z ≤ p.gauge (3 * Cg)) ∧
    (∀ a e C : ℝ, 0 ≤ a → a ≤ C → e ≤ C → a * Real.log p.N ^ e ≤ C * Real.log p.N ^ C) := by
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hmul : ∀ a b : ℝ, p.gauge a * p.gauge b = p.gauge (a + b) := by
    intro a b; unfold Layer.LayerParams.gauge; rw [← Real.rpow_add (by linarith)]
  have hg0 : ∀ a : ℝ, 0 ≤ p.gauge a := fun a ↦ by
    unfold Layer.LayerParams.gauge; exact Real.rpow_nonneg hlog0 _
  refine ⟨fun x y _ hxle hy hyle ↦ ?_, fun x y z _ hxle hy hyle hz hzle ↦
      ?_, fun a e C ha haC heC ↦ ?_⟩
  · calc x * y ≤ p.gauge Cg * p.gauge Cg := mul_le_mul hxle hyle hy (hg0 _)
      _ = p.gauge (2 * Cg) := by rw [hmul]; ring_nf
  · calc x * y * z ≤ p.gauge Cg * p.gauge Cg * p.gauge Cg :=
        mul_le_mul (mul_le_mul hxle hyle hy (hg0 _)) hzle hz (mul_nonneg (hg0 _) (hg0 _))
      _ = p.gauge (3 * Cg) := by rw [hmul, hmul]; ring_nf
  · exact mul_le_mul haC (Real.rpow_le_rpow_of_exponent_le hlog heC)
        (Real.rpow_nonneg hlog0 _) (ha.trans haC)

/-- Raising the exponent of `L ≥ 1` in `Ci L ^ Ci T G P`. -/
theorem node_column_ring_s_asm_5_aux_common_up {Ci Cr L T G P : ℝ} (hL : 1 ≤ L)
    (hle : Ci ≤ Cr) (hCi : 0 ≤ Ci)
    (hT : 0 ≤ T) (hG : 0 ≤ G) (hP : 0 ≤ P) : Ci * L ^ Ci * T * G * P ≤ Ci * L ^ Cr * T * G * P := by
  have h := Real.rpow_le_rpow_of_exponent_le hL hle
  have h0 : 0 ≤ Ci * T * G * P := by positivity
  calc Ci * L ^ Ci * T * G * P = L ^ Ci * (Ci * T * G * P) := by ring
    _ ≤ L ^ Cr * (Ci * T * G * P) := mul_le_mul_of_nonneg_right h h0
    _ = _ := by ring

/-- The node column of the pieces: past a threshold in `N`, each piece at the node is at most
`C (log N) ^ C envScale 1 N ^ (-1 + β)`, times `ν l` for the vorticity. -/
theorem node_column_ring_s_asm_5_aux_main (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ j, 2 ≤ j → ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M + 1 →
      ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        |(piece Pr p R Nprev j).th.g l q t 0| ≤
          C * Real.log p.N ^ C * envScale p R 1 t * p.N ^ (-1 + p.β) ∧
        |(piece Pr p R Nprev j).om.g l q t 0| ≤
          B.nu κ p.N * l * (C * Real.log p.N ^ C * envScale p R 1 t * p.N ^ (-1 + p.β)) := by
  classical
  by_cases hCg : 0 ≤ Cg
  swap
  · refine ⟨Real.exp 2, fun j _ ↦ ⟨0, ?_⟩⟩
    intro p _ hpN κ B R K Nprev hH _ _ t _ l q
    exfalso
    obtain ⟨h1, h2⟩ := hH.gauge.Nprev
    have hlog : 1 < Real.log p.N := by
      have := Real.log_le_log (Real.exp_pos 2) hpN
      rw [Real.log_exp] at this; linarith
    have : p.gauge Cg < 1 := by
      unfold Layer.LayerParams.gauge
      exact Real.rpow_lt_one_of_one_lt_of_neg hlog (lt_of_not_ge hCg)
    linarith
  obtain ⟨N₁, C₁, hC₁, hsup⟩ := node_column_ring_s_for_2_aux_rowsSup g Pr β Cg hCg
  obtain ⟨N₂, C₂, hC₂, hO9⟩ := node_column_ring_s_for_2_aux_rowO9 g Pr β Cg hCg
  obtain ⟨N₃, C₃, hC₃, hO12⟩ := node_column_ring_s_for_2_aux_rowO12 g Pr β Cg hCg
  obtain ⟨N₄, C₄, hC₄, hG5⟩ := node_column_ring_s_cyl_1_aux_rowG5 g Pr β Cg hCg
  obtain ⟨N₅, C₅, hC₅, hG4⟩ := node_column_ring_s_asm_3_aux_rowG4 g Pr β Cg hCg
  obtain ⟨Crow, hCrow⟩ : ∃ Crow : ℝ, Crow = 2 * (5 * C₁ + C₂ + C₃) + C₄ + C₅ := ⟨_, rfl⟩
  have hCrow0 : 0 ≤ Crow := by rw [hCrow]; positivity
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) N₅, fun j hj ↦ ⟨2 * Crow + 2 * Cg + 2, ?_⟩⟩
  intro p hpβ hpN κ B R K Nprev hH hA hjM t ht l q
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
  have hj1 : 1 ≤ j - 1 := by omega
  have hjM' : j - 1 ≤ p.M := by omega
  have hM1 : 1 ≤ p.M := le_trans hj1 hjM'
  have hν : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hΘ : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hdom : ∀ (Ci : ℝ) (s : ℝ), 0 ≤ Ci → Ci ≤ Crow → 0 ≤ R.growth s →
      Ci * Real.log p.N ^ Ci * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β) ≤
        Crow * Real.log p.N ^ Crow * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β) := by
    intro Ci s hCi hle hg
    have hU : 0 ≤ p.thetaSeed * R.growth s * p.N ^ (-1 + p.β) := by positivity
    have := (node_column_ring_s_asm_5_aux_common_absorb (p := p) (Cg := Cg) hlog1).2.2 Ci Ci
        Crow hCi hle hle
    calc Ci * Real.log p.N ^ Ci * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)
        = (Ci * Real.log p.N ^ Ci) * (p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)) := by ring
      _ ≤ (Crow * Real.log p.N ^ Crow) * (p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)) :=
          mul_le_mul_of_nonneg_right this hU
      _ = _ := by ring
  refine node_column_ring_s_for_2_aux_skel g Pr β Cg hCg Crow hCrow0 p hpβ R K Nprev hH hA j
      hj t ht l q ?_ ?_
  · intro s hs
    have hs' : s ∈ Icc B.tIn B.τ := ⟨hs.1, hs.2.trans ht.2⟩
    have hgr : 0 ≤ R.growth s := (hA s hs').1
    rw [(node_column_ring_s_for_2_aux_FtildeAbs Pr p R Nprev (j - 1) l q s 0).1]
    refine (node_column_ring_s_for_2_aux_sumG0 R p.N _ (j - 1) l q s
      (node_column_ring_s_cyl_2_aux_G1 R p.N _ (j - 1) l q s)
      (node_column_ring_s_cyl_2_aux_G3 R hM1 p.N _ (j - 1) l q s)).trans ?_
    have h5 := hG5 p hpβ hN₄ R K Nprev hH hA (j - 1) hj1 hjM' s hs' l q
    have h4 := hG4 p hpβ hN₅ R K Nprev hH hA (j - 1) hj1 hjM' s hs' l q
    have h5' := h5.trans (hdom C₄ s hC₄ (by rw [hCrow]; linarith) hgr)
    have h4' := h4.trans (hdom C₅ s hC₅ (by rw [hCrow]; linarith) hgr)
    have hsum : C₄ + C₅ ≤ Crow := by rw [hCrow]; linarith
    have hU : 0 ≤ Real.log p.N ^ Crow * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β) := by positivity
    have hNa : 0 ≤ p.N ^ (-1 + p.β) := Real.rpow_nonneg hNpos.le _
    have e4 := node_column_ring_s_asm_5_aux_common_up hlog1
        (show C₄ ≤ Crow by linarith) hC₄ hΘ hgr hNa
    have e5 := node_column_ring_s_asm_5_aux_common_up hlog1
        (show C₅ ≤ Crow by linarith) hC₅ hΘ hgr hNa
    have hprod := mul_le_mul_of_nonneg_right hsum hU
    linarith [h5.trans e4, h4.trans e5, hprod]
  · intro s hs
    have hs' : s ∈ Icc B.tIn B.τ := ⟨hs.1, hs.2.trans ht.2⟩
    have hgr : 0 ≤ R.growth s := (hA s hs').1
    refine (node_column_ring_s_for_2_aux_FtildeAbs Pr p R Nprev (j - 1) l q s 0).2.trans ?_
    have hrow : ∀ q' : Fin 2,
        |(Def46r.FtOTrig B R p.N (pieceFam Pr p R Nprev (j - 1)) (j - 1)).g l q' s 0| ≤
        B.nu κ p.N * l * ((5 * C₁ + C₂ + C₃) * Real.log p.N ^ Crow * p.thetaSeed *
          R.growth s * p.N ^ (-1 + p.β)) := by
      intro q'
      refine (node_column_ring_s_for_2_aux_sumO0 R p.N _ (j - 1) l q' s
        (node_column_ring_s_cyl_2_aux_O1 R p.N _ (j - 1) l q' s)
        (node_column_ring_s_cyl_2_aux_O5 R p.N _ (j - 1) l q' s hH.wf hs')
        (node_column_ring_s_cyl_2_aux_O7 R p.N _ (j - 1) l q' s)
        (node_column_ring_s_cyl_2_aux_O8 R p.N _ (j - 1) l q' s)
        (node_column_ring_s_cyl_2_aux_O11 R p.N _ (j - 1) l q' s)).trans ?_
      obtain ⟨a3, a4, a10, a13, a14⟩ := hsup p hpβ hN₁ R K Nprev hH hA (j - 1) hj1 hjM' s hs' l q'
      have a9 := hO9 p hpβ hN₂ R K Nprev hH hA (j - 1) hj1 hjM' s hs' l q'
      have a12 := hO12 p hpβ hN₃ R K Nprev hH hA (j - 1) hj1 hjM' s hs' l q'
      have hνl : 0 ≤ B.nu κ p.N * l := mul_nonneg hν (Nat.cast_nonneg l)
      have up : ∀ Ci : ℝ, 0 ≤ Ci → Ci ≤ Crow →
          B.nu κ p.N * l * (Ci * Real.log p.N ^ Ci * p.thetaSeed * R.growth s * p.N ^ (-1 + p.β)) ≤
            B.nu κ p.N * l * (Ci * Real.log p.N ^ Crow * p.thetaSeed *
              R.growth s * p.N ^ (-1 + p.β)) := by
        intro Ci h0 hle
        apply mul_le_mul_of_nonneg_left _ hνl
        exact node_column_ring_s_asm_5_aux_common_up hlog1 hle h0 hΘ hgr
            (Real.rpow_nonneg hNpos.le _)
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
    linarith [h0, h1, hprod]

end Layer
end Ring
end EulerBlowup
