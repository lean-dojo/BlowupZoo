/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.TimeRates.Force.Corrector.RealPacket
import EulerBlowup.Layer.Recipe.Tables.SourceBound
import EulerBlowup.Layer.TimeRates.Weights

public import EulerBlowup.Layer.TimeRates.Sources.SourceBound

/-!
# Time rows of the pieces

The propagators and the main piece have time rows (`timeRows_mainPiece_ring_s_pot_2_aux_main`), and
an induction over the pieces with the source time bound gives the time rows of the pieces of a ring
layer (`timeRows_pieces_ring`) and of their envelopes in the form `EnvTimeRows` used by the
velocity estimates (`envTimeRows_pieces_ring`). Time rows G5 and O8 are in
`EulerBlowup.Layer.TimeRates.Sources.SwirlTorque`, and time row O11 and `timeRows_src_ring`
are in `EulerBlowup.Layer.TimeRates.Sources.SourceBound`.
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
variable {g : RingGeom}

/-- Time rows of the propagators: `Φ(t, s)` in either time with rows `rowG 9 j' L ^ j' ‖Φ‖`, and
`R̂(t, s)` in its first time with rows `rowG 9 j' (L + bbar σ) ^ j' ‖R̂‖`, for `j' ≤ j + 1`. -/
theorem timeRows_mainPiece_ring_s_pot_2_aux_props (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hH : RecipeHyp p R K Nprev Cg)
    (j : ℕ) (L : ℝ)
    (hBT : BgTimeDataRing κ p B K j L) (bbar : ℝ) (hB : ∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a) :
    ∀ s ∈ Icc B.tIn B.τ,
      (ContDiffOn ℝ ∞ (fun t ↦ R.Phi t s) (Icc B.tIn B.τ) ∧ ∀ j' ≤ j + 1, ∀ t ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin j' (fun t ↦ R.Phi t s) (Icc B.tIn B.τ) t‖ ≤
          Layer.rowG 9 j' * L ^ j' * ‖R.Phi t s‖) ∧
      (ContDiffOn ℝ ∞ (fun t ↦ R.Phi s t) (Icc B.tIn B.τ) ∧ ∀ j' ≤ j + 1, ∀ t ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin j' (fun t ↦ R.Phi s t) (Icc B.tIn B.τ) t‖ ≤
          Layer.rowG 9 j' * L ^ j' * ‖R.Phi s t‖) ∧
      (ContDiffOn ℝ ∞ (fun t ↦ R.Rhat t s) (Icc B.tIn B.τ) ∧ ∀ j' ≤ j + 1, ∀ t ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin j' (fun t ↦ R.Rhat t s) (Icc B.tIn B.τ) t‖ ≤
          Layer.rowG 9 j' * (L + bbar * B.sigma κ) ^ j' * ‖R.Rhat t s‖) := by
  intro s hs
  have hτ := hH.wf.tIn_lt
  have hU := uniqueDiffOn_Icc hτ
  have hL1 : 1 ≤ L := K.P_one.trans hBT.planar.P_le
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hL0 : 0 < L := by linarith
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have htIn : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hτ.le⟩
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hB 0 (Nat.zero_le _) B.tIn htIn
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hshape : ∀ (j' : ℕ) (X ρ : ℝ), 0 ≤ X → 0 ≤ ρ →
      X * (j'.factorial : ℝ) * (3 * (1 + 1) * ρ) ^ j' ≤ Layer.rowG 9 j' * ρ ^ j' * X := by
    intro j' X ρ hX hρ
    have hf : (j'.factorial : ℝ) * 6 ^ j' ≤ Layer.rowG 9 j' :=
      le_trans (by gcongr; norm_num) (Layer.timeRows_props_aux_fact j')
    calc X * (j'.factorial : ℝ) * (3 * (1 + 1) * ρ) ^ j' =
          ((j'.factorial : ℝ) * 6 ^ j') * ρ ^ j' * X := by
          ring
      _ ≤ Layer.rowG 9 j' * ρ ^ j' * X := by gcongr
  have hαD : ∀ a ≤ j, ∀ t ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ B.D s) (Icc B.tIn B.τ) t‖ ≤ L ^ (a + 1) :=
    fun a ha t ht ↦ hBT.planar.dtD a ha t ht
  have hcol := Layer.timeRows_props_aux_col hτ (fun s ↦ B.D s) hBT.planar.smoothD R.Phi R.flow j
      (fun a ↦ L ^ (a + 1))
    (fun a ↦ by positivity) hαD s hs
  have hrow := Layer.timeRows_props_aux_row hτ (fun s ↦ B.D s) hBT.planar.smoothD R.Phi R.flow j
      (fun a ↦ L ^ (a + 1))
    (fun a ↦ by positivity) hαD s hs
  have hgeoΦ : ∀ (X : ℝ), 0 ≤ X → ∀ i, Layer.odeBound (fun a ↦ L ^ (a + 1)) X i ≤
      X * (i.factorial : ℝ) * (3 * (1 + 1) * L) ^ i :=
    fun X hX ↦ Layer.odeBound_geometric (fun a ↦ L ^ (a + 1)) X 1 L hX zero_le_one hL1
      (fun a ↦ ⟨by positivity, le_of_eq (one_mul _).symm⟩)
  set E11 : R2 →L[ℝ] R2 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (e 1) with hE11
  set gen : ℝ → (R2 →L[ℝ] R2) := fun t ↦ Layer.ampGen (R.a t) (R.b t) with hgen
  have hgenC : ContDiffOn ℝ ∞ gen (Icc B.tIn B.τ) := by
    rw [hgen]; unfold Layer.ampGen
    have ha : ContDiffOn ℝ ∞ R.a (Icc B.tIn B.τ) := hH.coefSmooth.1
    have hb : ContDiffOn ℝ ∞ R.b (Icc B.tIn B.τ) := hH.coefSmooth.2.1
    exact (contDiffOn_const.smulRight (ha.smul contDiffOn_const)).add
      (contDiffOn_const.smulRight (hb.smul contDiffOn_const))
  set genR : ℝ → (R2 →L[ℝ] R2) := fun t ↦ B.sigma κ • gen t + (B.mu t) • E11 with hgenR
  have hgenR_eq : (fun t ↦ ampGenRing (B.sigma κ * R.ad t) (B.sigma κ * R.bd t) (B.mu t)) =
      genR := by
    funext t
    ext v i
    fin_cases i <;>
      simp [hgenR, hgen, hE11, ampGenRing, Layer.ampGen, e, NodeRecipeKin.a, NodeRecipeKin.b,
        smul_smul, mul_comm, mul_left_comm]
  have hprop : Layer.IsLinPropagator genR (Icc B.tIn B.τ) R.Rhat := by rw [← hgenR_eq]; exact R.prop
  have hμF : Layer.FunTimeRows (Icc B.tIn B.τ) B.mu j (fun a ↦ K.P * L ^ a) :=
    ⟨hBT.smoothMu, fun a ha t ht ↦ by rw [Real.norm_eq_abs]; exact hBT.dtMu a ha t ht⟩
  set Lsm : ℝ →L[ℝ] (R2 →L[ℝ] R2) := (ContinuousLinearMap.id ℝ ℝ).smulRight E11 with hLsm
  have hE11n : ‖E11‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul]
    have : E11 v = (v 1) • e 1 := by simp [hE11]
    rw [this, norm_smul]
    calc ‖v 1‖ * ‖(e 1 : R2)‖ = |v 1| := by simp [e]
      _ ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 1
  have hLsmn : ‖Lsm‖ ≤ 1 := by cas
  have hμE := Layer.funTimeRows_clm hτ Lsm B.mu j _ hμF
  have hμE' : Layer.FunTimeRows (Icc B.tIn B.τ) (fun t ↦ B.mu t • E11) j (fun a ↦ K.P * L ^ a) := by
    refine ⟨hμE.1, fun a ha t ht ↦ (hμE.2 a ha t ht).trans ?_⟩
    calc ‖Lsm‖ * (K.P * L ^ a) ≤
          1 * (K.P * L ^ a) := mul_le_mul_of_nonneg_right hLsmn (by positivity)
      _ = K.P * L ^ a := one_mul _
  have hσg : Layer.FunTimeRows (Icc B.tIn B.τ) (fun t ↦ B.sigma κ • gen t) j (fun a ↦
      B.sigma κ * bbar * L ^ a) := by
    refine ⟨hgenC.const_smul (B.sigma κ), fun a ha t ht ↦ ?_⟩
    rw [iteratedDerivWithin_fun_const_smul ht hU (B.sigma κ) ((hgenC t ht).of_le (hle a)),
        norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hσ]
    change _ ≤ B.sigma κ * bbar * L ^ a
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB a ha t ht) hσ
  have hGR := (Layer.funTimeRows_add_smul hτ _ _ j _ _ hσg hμE' 1).1
  have hAgC : ContDiffOn ℝ ∞ genR (Icc B.tIn B.τ) := hGR.1
  have hαAg : ∀ a ≤ j, ∀ t ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a genR (Icc B.tIn B.τ) t‖ ≤ (B.sigma κ * bbar + K.P) * L ^ a := by
    intro a ha t ht
    have h := hGR.2 a ha t ht
    refine h.trans (le_of_eq ?_)
    ring
  have hR := Layer.timeRows_props_aux_col hτ genR hAgC R.Rhat hprop j
    (fun a ↦ (B.sigma κ * bbar + K.P) * L ^ a) (fun a ↦ by positivity) hαAg s hs
  have hgeoR : ∀ (X : ℝ), 0 ≤ X →
      ∀ i, Layer.odeBound (fun a ↦ (B.sigma κ * bbar + K.P) * L ^ a) X i ≤
      X * (i.factorial : ℝ) * (3 * ((B.sigma κ * bbar + K.P) / L + 1) * L) ^ i :=
    fun X hX ↦ Layer.odeBound_geometric (fun a ↦ (B.sigma κ * bbar + K.P) * L ^ a) X
      ((B.sigma κ * bbar + K.P) / L) L hX
      (by positivity) hL1 (fun a ↦ ⟨by positivity, le_of_eq (by rw [pow_succ]; field_simp)⟩)
  refine ⟨⟨hcol.1, fun j' hj' t ht ↦ ?_⟩, ⟨hrow.1, fun j' hj' t ht ↦ ?_⟩,
      ⟨hR.1, fun j' hj' t ht ↦ ?_⟩⟩
  · exact ((hcol.2 j' hj' t ht).trans (hgeoΦ _ (norm_nonneg _) j')).trans
        (hshape j' _ L (norm_nonneg _) hL0.le)
  · exact ((hrow.2 j' hj' t ht).trans (hgeoΦ _ (norm_nonneg _) j')).trans
        (hshape j' _ L (norm_nonneg _) hL0.le)
  · refine ((hR.2 j' hj' t ht).trans (hgeoR _ (norm_nonneg _) j')).trans ?_
    have hrate : 3 * ((B.sigma κ * bbar + K.P) / L + 1) * L = 3 * (L + bbar * B.sigma κ + K.P) := by
      field_simp; ring
    have hrate2 : 3 * (L + bbar * B.sigma κ + K.P) ≤ 6 * (L + bbar * B.sigma κ) := by
      nlinarith [mul_nonneg hbbar hσ]
    have hpow : (3 * ((B.sigma κ * bbar + K.P) / L + 1) * L) ^ j' ≤
        (6 * (L + bbar * B.sigma κ)) ^ j' := by
      rw [hrate]; exact pow_le_pow_left₀ (by positivity) hrate2 _
    refine (mul_le_mul_of_nonneg_left hpow (by positivity)).trans ?_
    rw [mul_pow]
    have hf : (j'.factorial : ℝ) * 6 ^ j' ≤ Layer.rowG 9 j' :=
      le_trans (by gcongr; norm_num) (Layer.timeRows_props_aux_fact j')
    calc ‖R.Rhat t s‖ * (j'.factorial : ℝ) * (6 ^ j' * (L + bbar * B.sigma κ) ^ j')
        = ((j'.factorial : ℝ) * 6 ^ j') * (L + bbar * B.sigma κ) ^ j' * ‖R.Rhat t s‖ := by ring
      _ ≤ Layer.rowG 9 j' * (L + bbar * B.sigma κ) ^ j' * ‖R.Rhat t s‖ := by gcongr

/-- Time rows of the main piece: above a threshold its envelopes are jointly smooth and satisfy the
envelope time bound with constants `C1` up to `jt + 1` time derivatives. -/
private theorem timeRows_mainPiece_ring_s_pot_2_aux_main (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ C1 : ℕ → ℝ, (∀ n, 0 ≤ C1 n) ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      (∀ (l : ℕ) (q : Fin 2), Layer.EnvSmooth (Icc B.tIn B.τ) ((piece Pr p R Nprev 1).th.g l q) ∧
        Layer.EnvSmooth (Icc B.tIn B.τ) ((piece Pr p R Nprev 1).om.g l q)) ∧
      ∀ (k : ℕ), ∀ t ∈ Icc B.tIn B.τ, ∀ j' ≤ jt + 1,
        EnvTimeBoundAtR p R (pieces Pr p R Nprev) C1 (L + bbar * B.sigma κ) 1 j' k t := by
  obtain ⟨Cp, hCp0, hmain⟩ := Layer.LayerKin.timeRows_mainPiece Pr Cg
  refine ⟨Cp, hCp0, 0, ?_⟩
  intro p _ _ κ B R K Nprev hH hA j L hBT hNL bbar hbbar hB
  have htIn : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hH.wf.tIn_lt.le⟩
  have hL1 : 1 ≤ L := K.P_one.trans hBT.planar.P_le
  have hLR : L ≤ L + bbar * B.sigma κ :=
    le_add_of_nonneg_right (mul_nonneg hbbar (Real.sqrt_nonneg _))
  have hKin := timeRows_mainPiece_ring_s_pot_2_aux_props p R K Nprev Cg hH j L hBT bbar hB
  obtain ⟨hθ, hω⟩ := hmain p R.layerKin K Nprev hH.recipeBounds (fun t ht ↦ (hA t ht).1) j
      L _ hL1 hNL hLR
    (hKin B.tIn htIn).2.1 (hKin B.tIn htIn).2.2
  have hp : piece Pr p R Nprev 1 = mainPiece Pr p R Nprev := by simp [piece, pieceFam]
  have henv : ∀ t, envScale p R 1 t = R.growth t * p.thetaSeed := fun t ↦ by simp [envScale]
  refine ⟨fun l q ↦ by rw [hp]; exact ⟨hθ.1 l q, hω.1 l q⟩, fun k t ht j' hj' l q ↦ ?_⟩
  simp only [pieces, henv]
  rw [hp]
  refine ⟨hθ.2 j' hj' k t ht l q, ?_⟩
  by_cases h10 : (l, q) = (1, (0 : Fin 2))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h10
    rw [Nat.cast_one, mul_one]
    exact hω.2 j' hj' k t ht 1 0
  · have hz : (mainPiece Pr p R Nprev).om.g l q = fun _ _ ↦ 0 := funext fun s ↦ funext fun x ↦ by
      rw [← hp]; exact ((base_ring_auxCoef Pr p R Nprev s x).2.2 l q h10).2
    rw [hz]
    exact Layer.timeRows_neg_Ppos_aux_zero _ j' k t _

/-- Positivity facts used by `timeRows_pieces_ring`: `N > 0`, `1 ≤ log N`, `ν ≥ 0`, `σ ≥ 0` and
`envScale ≥ 0` on the stage. -/
private theorem timeRows_pieces_ring_s_pot_6_auxPos (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hH : RecipeHyp p R K Nprev Cg)
    (hA : AmpBound p R) :
    0 < p.N ∧ 1 ≤ Real.log p.N ∧ 0 ≤ B.nu κ p.N ∧ 0 ≤ B.sigma κ ∧
      ∀ (i : ℕ), ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i t := by
  have hG := hH.gauge
  have hN : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  refine ⟨hN, hlog, mul_nonneg hN.le (Real.sqrt_nonneg _), Real.sqrt_nonneg _, fun i t ht ↦ ?_⟩
  unfold envScale
  exact mul_nonneg (mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hN _).le)
      (Real.rpow_pos_of_pos hN _).le

/-- Envelope and source time bounds with a constant `c` also hold with any `Cp` such that
`c ≤ Cp (n + k)`. -/
private theorem timeRows_pieces_ring_s_pot_6_auxMono (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hH : RecipeHyp p R K Nprev Cg)
    (hA : AmpBound p R)
    (Z H : ℕ → Layer.Pres2) (Lr : ℝ) (hLr : 0 ≤ Lr) (i n k : ℕ) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ)
    (c : ℝ) (Cp : ℕ → ℝ) (hc : 0 ≤ c) (hcC : c ≤ Cp (n + k)) :
    (EnvTimeBoundAtR p R Z (fun _ ↦ c) Lr i n k t → EnvTimeBoundAtR p R Z Cp Lr i n k t) ∧
    (SrcTimeBoundAtR p R H (fun _ ↦ c) Lr i n k t → SrcTimeBoundAtR p R H Cp Lr i n k t) := by
  obtain ⟨hN, hlog, hν, hσ, henv⟩ := timeRows_pieces_ring_s_pot_6_auxPos p R K Nprev Cg hH hA
  have hL0 : 0 ≤ Real.log p.N := by linarith
  have hCp : 0 ≤ Cp (n + k) := hc.trans hcC
  have hcL : c * Real.log p.N ^ c ≤ Cp (n + k) * Real.log p.N ^ Cp (n + k) :=
    mul_le_mul hcC (Real.rpow_le_rpow_of_exponent_le hlog hcC) (Real.rpow_nonneg hL0 _) hCp
  have hY : 0 ≤ Lr ^ n * B.sigma κ * envScale p R i t * Layer.lamPow p (k + n) * p.N ^
      (-(3 * p.β / 2)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hLr _) hσ) (henv i t ht))
      (Real.rpow_pos_of_pos hN _).le) (Real.rpow_pos_of_pos hN _).le
  refine ⟨fun h ↦ timeRows_duhamelStep_ring_s_pot_2_aux_monoR p R Z (fun _ ↦ c) Cp Lr i n k t h
      hcC hc hlog hLr
    (henv i t ht) hν hN, ?_⟩
  intro h l q
  obtain ⟨h1, h2⟩ := h l q
  constructor
  · refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    calc c * Real.log p.N ^ c * Lr ^ n * B.sigma κ * envScale p R i t *
          Layer.lamPow p (k + n) * p.N ^
          (-(3 * p.β / 2))
        = (c * Real.log p.N ^ c) * (Lr ^ n * B.sigma κ * envScale p R i t * Layer.lamPow p (k + n) *
          p.N ^ (-(3 * p.β / 2))) := by
          linarith
      _ ≤ (Cp (n + k) * Real.log p.N ^ Cp (n + k)) *
            (Lr ^ n * B.sigma κ * envScale p R i t * Layer.lamPow p (k + n) *
              p.N ^ (-(3 * p.β / 2))) :=
        mul_le_mul_of_nonneg_right hcL hY
      _ = _ := by ring
  · refine h2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hν (Nat.cast_nonneg l))))
    calc c * Real.log p.N ^ c * Lr ^ n * B.sigma κ * envScale p R i t *
          Layer.lamPow p (k + n) * p.N ^
          (-(3 * p.β / 2))
        = (c * Real.log p.N ^ c) * (Lr ^ n * B.sigma κ * envScale p R i t * Layer.lamPow p (k + n) *
          p.N ^ (-(3 * p.β / 2))) := by
          linarith
      _ ≤ (Cp (n + k) * Real.log p.N ^ Cp (n + k)) *
            (Lr ^ n * B.sigma κ * envScale p R i t * Layer.lamPow p (k + n) *
              p.N ^ (-(3 * p.β / 2))) :=
        mul_le_mul_of_nonneg_right hcL hY
      _ = _ := by ring

/-- Envelope and source time bounds at orders `n` and `k` only read the constant `Cp (n + k)`. -/
private theorem timeRows_pieces_ring_s_pot_6_auxConst (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Z : ℕ → Layer.Pres2) (Cp : ℕ → ℝ) (Lr : ℝ) (i n k : ℕ) (t : ℝ) :
    (EnvTimeBoundAtR p R Z Cp Lr i n k t ↔ EnvTimeBoundAtR p R Z (fun _ ↦ Cp (n + k)) Lr i n k t) ∧
    (SrcTimeBoundAtR p R Z Cp Lr i n k t ↔ SrcTimeBoundAtR p R Z (fun _ ↦ Cp (n + k)) Lr i n k t) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- The induction over the pieces behind `timeRows_pieces_ring`: for each `i` a table `T n k` of
constants such that every piece `1 ≤ i' ≤ min i M` satisfies the envelope time bound up to `jt + 1`
and the source time bound up to `jt`. -/
private theorem timeRows_pieces_ring_s_pot_6_auxPasses (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (i : ℕ), ∃ T : ℕ → ℕ → ℝ, (∀ n k, 0 ≤ T n k) ∧ ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (i' : ℕ), 1 ≤ i' → i' ≤ i → i' ≤ p.M → ∀ (n k : ℕ), ∀ t ∈ Icc B.tIn B.τ,
        (n ≤ jt + 1 → EnvTimeBoundAtR p R (pieces Pr p R Nprev) (fun _ ↦ T n k)
          (L + bbar * B.sigma κ) i' n k t) ∧
        (n ≤ jt → SrcTimeBoundAtR p R (Ftilde Pr p R Nprev) (fun _ ↦ T n k)
          (L + bbar * B.sigma κ) i' n k t) := by
  obtain ⟨C1, hC1, N1, hMain⟩ := timeRows_mainPiece_ring_s_pot_2_aux_main g Pr β Cg
  obtain ⟨Nd, hStep⟩ := timeRows_duhamelStep_ring_s_pot_2_aux_main g Pr β Cg hCg
  obtain ⟨Ns, hSrc⟩ := timeRows_src_ring g Pr β Cg hCg
  set M₀ : ℕ := Nat.ceil (1 / β ^ 2) with hM₀
  refine ⟨max N1 (max Nd Ns), fun i ↦ ?_⟩
  induction i with
  | zero =>
    exact ⟨fun _ _ ↦ 0, fun _ _ ↦ le_rfl, fun p _ _ κ B R K Nprev _ _ jt L _ _ bbar _ _ i' hi' hi0 ↦
      absurd hi0 (by omega)⟩
  | succ i ih =>
    obtain ⟨T, hT0, hT⟩ := ih
    set CsF : ℕ → ℝ := fun m ↦ ∑ n' ∈ Finset.range (m + 1), T n' (m - n') with hCsF
    have hCsF0 : ∀ m, 0 ≤ CsF m := fun m ↦ Finset.sum_nonneg fun _ _ ↦ hT0 _ _
    have hCsFdom : ∀ n' k, T n' k ≤ CsF (n' + k) := by
      intro n' k
      have := Finset.single_le_sum (f := fun n'' ↦ T n'' (n' + k - n'')) (fun _ _ ↦ hT0 _ _)
        (Finset.mem_range.2 (show n' < n' + k + 1 by omega))
      simpa [hCsF] using this
    have hstep' : ∀ n₀ : ℕ, ∃ Ce : ℕ → ℝ, (∀ m, 0 ≤ Ce m) ∧ (1 ≤ i →
        ∀ (p : Layer.LayerParams), p.β = β → Nd ≤ p.N →
        ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
        (K : Layer.S4Const) (Nprev : ℝ),
        RecipeHyp p R K Nprev Cg → AmpBound p R →
        ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L → n₀ ≤ jt →
        ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
          ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
            bbar * L ^ a) →
        i ≤ p.M →
        (∀ (l : ℕ) (q : Fin 2), Layer.EnvSmooth (Icc B.tIn B.τ)
          ((Ftilde Pr p R Nprev i).th.g l q) ∧
          Layer.EnvSmooth (Icc B.tIn B.τ) ((Ftilde Pr p R Nprev i).om.g l q)) →
        (∀ n' ≤ n₀, ∀ (k : ℕ), ∀ t ∈ Icc B.tIn B.τ,
          SrcTimeBoundAtR p R (Ftilde Pr p R Nprev) CsF (L + bbar * B.sigma κ) i n' k t) →
        ∀ n' ≤ n₀ + 1, ∀ (k : ℕ), ∀ t ∈ Icc B.tIn B.τ,
          EnvTimeBoundAtR p R (pieces Pr p R Nprev) Ce (L + bbar * B.sigma κ) (i + 1) n' k t) := by
      intro n₀
      rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun h ↦ absurd h (by omega)⟩
      · obtain ⟨Ce, hCe0, hCe⟩ := hStep n₀ i hipos CsF hCsF0
        exact ⟨Ce, hCe0,
            fun _ p hpβ hpN κ B R K Nprev hH hA jt L hBT hNL hn₀ bbar hbbar hrows hiM hsm hsrc ↦
          (hCe p hpβ hpN R K Nprev hH hA jt L hBT hNL hn₀ bbar hbbar hrows hiM hsm hsrc).2⟩
    choose Ce hCe0 hCe using hstep'
    set E : ℕ → ℕ → ℝ := fun n k ↦ C1 (n + k) + ∑ n₀ ∈ Finset.range (n + 1), Ce n₀ (n + k)
    have hE0 : ∀ n k, 0 ≤ E n k :=
      fun n k ↦ add_nonneg (hC1 _) (Finset.sum_nonneg fun _ _ ↦ hCe0 _ _)
    have hEdomC1 : ∀ n k, C1 (n + k) ≤ E n k :=
      fun n k ↦ le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ hCe0 _ _)
    have hEdomCe : ∀ n k, ∀ n₀ ≤ n, Ce n₀ (n + k) ≤ E n k := by
      intro n k n₀ hn₀
      have := Finset.single_le_sum (f := fun n₁ ↦ Ce n₁ (n + k)) (fun _ _ ↦ hCe0 _ _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hn₀))
      exact le_trans this (le_add_of_nonneg_left (hC1 _))
    set D : ℕ → ℕ → ℝ := fun n k ↦
      ∑ n' ∈ Finset.range (n + 1), ∑ k' ∈ Finset.range (k + 2 * M₀ + 3 + 1), (T n' k' + E n' k')
    have hDdom : ∀ n k, ∀ n' ≤ n, ∀ k' ≤ k + 2 * M₀ + 3, T n' k' ≤ D n k ∧ E n' k' ≤ D n k := by
      intro n k n' hn' k' hk'
      have hle : T n' k' + E n' k' ≤ D n k := by
        have h1 : T n' k' + E n' k' ≤ ∑ k'' ∈ Finset.range (k + 2 * M₀ + 3 + 1),
            (T n' k'' + E n' k'') :=
          Finset.single_le_sum (f := fun k'' ↦ T n' k'' + E n' k'') (fun k'' _ ↦
            add_nonneg (hT0 _ _) (hE0 _ _))
            (Finset.mem_range.2 (by omega))
        refine h1.trans ?_
        exact Finset.single_le_sum (f := fun n'' ↦ ∑ k'' ∈ Finset.range (k + 2 * M₀ + 3 + 1),
            (T n'' k'' + E n'' k''))
          (fun n'' _ ↦ Finset.sum_nonneg fun k'' _ ↦ add_nonneg (hT0 _ _) (hE0 _ _))
            (Finset.mem_range.2 (by omega))
      exact ⟨le_trans (le_add_of_nonneg_right (hE0 _ _)) hle,
          le_trans (le_add_of_nonneg_left (hT0 _ _)) hle⟩
    have hsrc' : ∀ n k : ℕ, ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (p : Layer.LayerParams), p.β = β → Ns ≤ p.N →
        ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B)
        (K : Layer.S4Const) (Nprev : ℝ),
        RecipeHyp p R K Nprev Cg → AmpBound p R →
        ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L → n ≤ jt →
        ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
          ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
            bbar * L ^ a) →
        i + 1 ≤ p.M →
        EnvTimeBoundUpToR p R (pieces Pr p R Nprev) (fun _ ↦ D n k) (L + bbar * B.sigma κ) (i + 1) n
          (k + 2 * p.M + 3) →
        ∀ t ∈ Icc B.tIn B.τ, SrcTimeBoundAtR p R (Ftilde Pr p R Nprev) (fun _ ↦ Cs)
          (L + bbar * B.sigma κ) (i + 1) n k t := by
      intro n k
      obtain ⟨Cs, hCs0, hCs⟩ := hSrc k n (i + 1) (by omega) (D n k)
      exact ⟨Cs, hCs0, fun p hpβ hpN κ B R K Nprev hH hA jt L hBT hNL hn bbar hbbar hrows hiM hUp ↦
        (hCs p hpβ hpN R K Nprev hH hA jt L hBT hNL hn bbar hbbar hrows hiM hUp).2⟩
    choose Cs hCs0 hCs using hsrc'
    refine ⟨fun n k ↦ T n k + E n k + Cs n k, fun n k ↦ by
      have := hT0 n k; have := hE0 n k; have := hCs0 n k; positivity, ?_⟩
    intro p hpβ hpN κ B R K Nprev hH hA jt L hBT hNL bbar hbbar hrows i' hi' hi'le hi'M n k t ht
    have hN1' : N1 ≤ p.N := le_trans (le_max_left _ _) hpN
    have hNd' : Nd ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpN
    have hNs' : Ns ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpN
    have hMeq : p.M = M₀ := by rw [hM₀]; unfold Layer.LayerParams.M; rw [hpβ]
    obtain ⟨_, _, _, hσ0, _⟩ := timeRows_pieces_ring_s_pot_6_auxPos p R K Nprev Cg hH hA
    have hL1 : 1 ≤ L := le_trans hH.gauge.Nprev.1 hNL
    have hL'0 : 0 ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar hσ0; linarith
    have mono : ∀ (i₀ n₀ k₀ : ℕ) (s : ℝ), s ∈ Icc B.tIn B.τ → ∀ {c c' : ℝ}, 0 ≤ c → c ≤ c' →
        (EnvTimeBoundAtR p R (pieces Pr p R Nprev) (fun _ ↦ c) (L + bbar * B.sigma κ) i₀ n₀ k₀ s →
          EnvTimeBoundAtR p R (pieces Pr p R Nprev) (fun _ ↦ c')
            (L + bbar * B.sigma κ) i₀ n₀ k₀ s) ∧
        (SrcTimeBoundAtR p R (Ftilde Pr p R Nprev) (fun _ ↦ c) (L + bbar * B.sigma κ) i₀ n₀ k₀ s →
          SrcTimeBoundAtR p R (Ftilde Pr p R Nprev) (fun _ ↦ c')
            (L + bbar * B.sigma κ) i₀ n₀ k₀ s) :=
      fun i₀ n₀ k₀ s hs c c' hc hcc' ↦
        timeRows_pieces_ring_s_pot_6_auxMono p R K Nprev Cg hH hA _ _ _ hL'0 i₀ n₀ k₀ s hs c
          (fun _ ↦ c') hc hcc'
    by_cases hle : i' ≤ i
    · have h := hT p hpβ hpN R K Nprev hH hA jt L hBT hNL bbar hbbar hrows i' hi' hle hi'M n k t ht
      have hle1 : T n k ≤ T n k + E n k + Cs n k := by have := hE0 n k; have := hCs0 n k; linarith
      exact ⟨fun hn ↦ (mono i' n k t ht (hT0 n k) hle1).1 (h.1 hn), fun hn ↦
          (mono i' n k t ht (hT0 n k) hle1).2 (h.2 hn)⟩
    have hieq : i' = i + 1 := by omega
    subst hieq
    have henv : ∀ n₁ ≤ jt + 1, ∀ (k₁ : ℕ), ∀ s ∈ Icc B.tIn B.τ,
        EnvTimeBoundAtR p R (pieces Pr p R Nprev) (fun _ ↦ E n₁ k₁) (L + bbar * B.sigma κ)
          (i + 1) n₁ k₁ s := by
      intro n₁ hn₁ k₁ s hs
      rcases Nat.eq_zero_or_pos i with hi0 | hipos
      · subst hi0
        have h1 := (hMain p hpβ hN1' R K Nprev hH hA jt L hBT hNL bbar hbbar hrows).2 k₁ s hs n₁ hn₁
        exact (timeRows_pieces_ring_s_pot_6_auxMono p R K Nprev Cg hH hA _ (Ftilde Pr p R Nprev) _
            hL'0 (0 + 1) n₁ k₁ s hs
          (C1 (n₁ + k₁)) (fun _ ↦ E n₁ k₁) (hC1 _) (hEdomC1 n₁ k₁)).1
          ((timeRows_pieces_ring_s_pot_6_auxConst p R _ C1 _ (0 + 1) n₁ k₁ s).1.1 h1)
      · set n₀ := min n₁ jt with hn₀
        have hn₀jt : n₀ ≤ jt := min_le_right _ _
        have hn₁n₀ : n₁ ≤ n₀ + 1 := by rw [hn₀]; omega
        have hn₀n₁ : n₀ ≤ n₁ := min_le_left _ _
        have hiM : i ≤ p.M := by omega
        have hsm : ∀ (l : ℕ) (q : Fin 2),
            Layer.EnvSmooth (Icc B.tIn B.τ) ((Ftilde Pr p R Nprev i).th.g l q) ∧
            Layer.EnvSmooth (Icc B.tIn B.τ) ((Ftilde Pr p R Nprev i).om.g l q) := by
          intro l q
          obtain ⟨-, -, h3, h4⟩ := piece_jointSmooth_ring Pr β Cg p hpβ R K Nprev hH i hipos l q
          exact ⟨h3, h4⟩
        have hsrcT : ∀ n' ≤ n₀, ∀ (k₀ : ℕ), ∀ s ∈ Icc B.tIn B.τ,
            SrcTimeBoundAtR p R (Ftilde Pr p R Nprev) CsF (L + bbar * B.sigma κ) i n' k₀ s := by
          intro n' hn' k₀ s hs
          have h :=
            (hT p hpβ hpN R K Nprev hH hA jt L hBT hNL bbar hbbar hrows i hipos
                le_rfl hiM n' k₀ s hs).2 (by omega)
          exact (timeRows_pieces_ring_s_pot_6_auxMono p R K Nprev Cg hH hA (pieces Pr p R Nprev) _ _
              hL'0 i n' k₀ s hs
            (T n' k₀) CsF (hT0 _ _) (hCsFdom n' k₀)).2 h
        have hst := hCe n₀ hipos p hpβ hNd' R K Nprev hH hA jt L hBT hNL hn₀jt bbar hbbar hrows hiM
            hsm hsrcT n₁ hn₁n₀ k₁ s hs
        exact (mono (i + 1) n₁ k₁ s hs (hCe0 _ _) (hEdomCe n₁ k₁ n₀ hn₀n₁)).1
          ((timeRows_pieces_ring_s_pot_6_auxConst p R _ (Ce n₀) _ (i + 1) n₁ k₁ s).1.1 hst)
    have hsrc : n ≤ jt → SrcTimeBoundAtR p R (Ftilde Pr p R Nprev) (fun _ ↦ Cs n k)
        (L + bbar * B.sigma κ) (i + 1) n k t := by
      intro hn
      refine hCs n k p hpβ hNs' R K Nprev hH hA jt L hBT hNL hn bbar hbbar hrows hi'M ?_ t ht
      intro i'' hi''1 hi''le n' hn' k' hk' s hs
      have hk'' : k' ≤ k + 2 * M₀ + 3 := by rw [← hMeq]; exact hk'
      by_cases hii : i'' ≤ i
      · have h := (hT p hpβ hpN R K Nprev hH hA jt L hBT hNL bbar hbbar hrows i'' hi''1 hii
            (by omega) n' k' s hs).1
          (by omega)
        exact (mono i'' n' k' s hs (hT0 n' k') (hDdom n k n' hn' k' hk'').1).1 h
      · have hii' : i'' = i + 1 := by omega
        subst hii'
        exact (mono (i + 1) n' k' s hs (hE0 n' k') (hDdom n k n' hn' k' hk'').2).1
            (henv n' (by omega) k' s hs)
    have hle1 : E n k ≤ T n k + E n k + Cs n k := by have := hT0 n k; have := hCs0 n k; linarith
    have hle2 : Cs n k ≤ T n k + E n k + Cs n k := by have := hT0 n k; have := hE0 n k; linarith
    exact ⟨fun hn ↦ (mono (i + 1) n k t ht (hE0 n k) hle1).1 (henv n hn k t ht),
      fun hn ↦ (mono (i + 1) n k t ht (hCs0 n k) hle2).2 (hsrc hn)⟩

/-- Time rows of the pieces of a ring layer, the time version of Lemma 4.7. For each `β` and
`Cg ≥ 0` there are constants `Cp n ≥ 0` and a threshold such that, for every layer with this `β` and
`N` above the threshold, background time data of order `jt` with rate `L ≥ Nprev` and amplitude
generator rows `bbar L ^ a`, every piece `1 ≤ i ≤ M` has jointly smooth envelopes, satisfies the
envelope time bound up to `jt + 1` time derivatives and its error the source time bound up to `jt`,
with rate `L + bbar σ`. -/
theorem timeRows_pieces_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Cp : ℕ → ℝ, (∀ n, 0 ≤ Cp n) ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (i : ℕ), 1 ≤ i → i ≤ p.M →
        (∀ (l : ℕ) (q : Fin 2), Layer.EnvSmooth (Icc B.tIn B.τ) ((piece Pr p R Nprev i).th.g l q) ∧
          Layer.EnvSmooth (Icc B.tIn B.τ) ((piece Pr p R Nprev i).om.g l q)) ∧
        ∀ (k : ℕ), ∀ t ∈ Icc B.tIn B.τ,
          (∀ j' ≤ jt + 1, EnvTimeBoundAtR p R (pieces Pr p R Nprev) Cp
            (L + bbar * B.sigma κ) i j' k t) ∧
          (∀ j' ≤ jt, SrcTimeBoundAtR p R (Ftilde Pr p R Nprev) Cp
            (L + bbar * B.sigma κ) i j' k t) := by
  obtain ⟨Nthr, hP⟩ := timeRows_pieces_ring_s_pot_6_auxPasses g Pr β Cg hCg
  obtain ⟨T, hT0, hT⟩ := hP (Nat.ceil (1 / β ^ 2))
  refine ⟨fun m ↦ ∑ n ∈ Finset.range (m + 1), T n (m - n), fun m ↦
      Finset.sum_nonneg fun _ _ ↦ hT0 _ _, Nthr, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA jt L hBT hNL bbar hbbar hrows i hi hiM
  have hMeq : p.M = Nat.ceil (1 / β ^ 2) := by unfold Layer.LayerParams.M; rw [hpβ]
  have hiM' : i ≤ Nat.ceil (1 / β ^ 2) := hMeq ▸ hiM
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hL1 : 1 ≤ L := le_trans hH.gauge.Nprev.1 hNL
  have hL'0 : 0 ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar hσ0; linarith
  have hdom : ∀ n k, T n k ≤ ∑ n' ∈ Finset.range (n + k + 1), T n' (n + k - n') := by
    intro n k
    have := Finset.single_le_sum (f := fun n' ↦ T n' (n + k - n')) (fun _ _ ↦ hT0 _ _)
      (Finset.mem_range.2 (show n < n + k + 1 by omega))
    simpa using this
  refine ⟨fun l q ↦ ?_, fun k t ht ↦ ⟨fun j' hj' ↦ ?_, fun j' hj' ↦ ?_⟩⟩
  · obtain ⟨h1, h2, -, -⟩ := piece_jointSmooth_ring Pr β Cg p hpβ R K Nprev hH i hi l q
    exact ⟨h1, h2⟩
  · have h := (hT p hpβ hpN R K Nprev hH hA jt L hBT hNL bbar hbbar hrows i
        hi hiM' hiM j' k t ht).1 hj'
    exact (timeRows_pieces_ring_s_pot_6_auxMono p R K Nprev Cg hH hA _ (Ftilde Pr p R Nprev) _
        hL'0 i j' k t ht
      (T j' k) _ (hT0 _ _) (hdom j' k)).1 h
  · have h := (hT p hpβ hpN R K Nprev hH hA jt L hBT hNL bbar hbbar hrows i
        hi hiM' hiM j' k t ht).2 hj'
    exact (timeRows_pieces_ring_s_pot_6_auxMono p R K Nprev Cg hH hA (pieces Pr p R Nprev) _ _
        hL'0 i j' k t ht
      (T j' k) _ (hT0 _ _) (hdom j' k)).2 h

/-- Envelope time bounds for orders `n ≤ jtop` and `k ≤ imax` give envelope time rows with the
summed constant `∑_{k ≤ imax} Cp (n + k)`. -/
private theorem envTimeRows_pieces_ring_s_pot_6_auxBridge (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∀ (p : Layer.LayerParams), p.β = β →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (Cp : ℕ → ℝ) (Lr : ℝ) (i jtop imax : ℕ), 1 ≤ i → (∀ n, 0 ≤ Cp n) → 0 ≤ Lr →
      (∀ n ≤ jtop, ∀ k ≤ imax, ∀ t ∈ Icc B.tIn B.τ,
        EnvTimeBoundAtR p R (pieces Pr p R Nprev) Cp Lr i n k t) →
      ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
        Layer.EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i).th.g l q) (p.gammaStar * p.ell)
          (fun n t ↦ (∑ k ∈ Finset.range (imax + 1), Cp (n + k)) *
            Real.log p.N ^ (∑ k ∈ Finset.range (imax + 1), Cp (n + k)) * Lr ^ n *
              envScale p R i t * Layer.lamPow p n)
          (p.N ^ (2 * p.β)) (p.N * l) jtop imax ∧
        Layer.EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i).om.g l q) (p.gammaStar * p.ell)
          (fun n t ↦ B.nu κ p.N * l * ((∑ k ∈ Finset.range (imax + 1), Cp (n + k)) *
            Real.log p.N ^ (∑ k ∈ Finset.range (imax + 1), Cp (n + k)) * Lr ^ n * envScale p R i t *
              Layer.lamPow p n))
          (p.N ^ (2 * p.β)) (p.N * l) jtop imax := by
  intro p hpβ κ B R K Nprev hH hA Cp Lr i jtop imax hi hCp hLr hB l hl q
  have hab : B.tIn < B.τ := hH.wf.tIn_lt
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hab.le
  have hNpos : 0 < p.N := p.N_pos
  have hγ1 : 1 ≤ p.gammaStar := by
    have h1 := hH.deform B.tIn htIn B.tIn htIn
    rwa [R.flow.init B.tIn htIn, ContinuousLinearMap.norm_id] at h1
  have hν : 0 ≤ B.nu κ p.N := mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have henv : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i t := fun t ht ↦ by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le)
        (Real.rpow_pos_of_pos hNpos _).le
  obtain ⟨hθs, hωs, -, -⟩ := piece_jointSmooth_ring Pr β Cg p hpβ R K Nprev hH i hi l q
  have hsupp := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH
  exact Layer.envTimeRows_of_timeBound hab p hH.gauge.N_ge hγ1 hν henv hθs hωs (seedSupp Pr p R)
    (fun t _ ↦ (isClosed_tsupport _).preimage (R.Phi B.tIn t).continuous)
      (fun t ht ↦ (hsupp t ht).2)
    (fun t ht x hx ↦ R.layerKin.eventually_notMem_seed Pr p hab
      (NodeBackground.WellFormed.continuousOn_D hH.wf) ht hx)
    (fun s hs ↦ ((hsupp s hs).1 i hi l q).1) (fun s hs ↦ ((hsupp s hs).1 i hi l q).2.1) hCp
      hLr jtop imax hl
    (fun n hn k hk t ht ↦ hB n hn k hk t ht l q)

/-- The time rows of `timeRows_pieces_ring` in the form `EnvTimeRows` used by the velocity
estimates. For every number `imax` of space derivatives there are constants `Cω n` such that each
coefficient of harmonic `l ≥ 1` of piece `1 ≤ i ≤ M` has envelope time rows up to order `jt + 1` on
the ball of radius `γ* ℓ`, with size `Cω n (log N) ^ Cω n (L + bbar σ) ^ n envScale_i(t) N ^ (2βn)`,
scale `N ^ (2β)` and frequency `N l`, the vorticity coefficients with an extra factor `ν l`. -/
theorem envTimeRows_pieces_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) (imax : ℕ) :
    ∃ Cω : ℕ → ℝ, (∀ n, 0 ≤ Cω n) ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (i : ℕ), 1 ≤ i → i ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
        Layer.EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i).th.g l q) (p.gammaStar * p.ell)
          (fun n t ↦ Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n *
            envScale p R i t * Layer.lamPow p n)
          (p.N ^ (2 * p.β)) (p.N * l) (jt + 1) imax ∧
        Layer.EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i).om.g l q) (p.gammaStar * p.ell)
          (fun n t ↦ B.nu κ p.N * l * (Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n *
            envScale p R i t * Layer.lamPow p n))
          (p.N ^ (2 * p.β)) (p.N * l) (jt + 1) imax := by
  obtain ⟨Cp, hCp, Nthr, hT⟩ := timeRows_pieces_ring g Pr β Cg hCg
  refine ⟨fun n ↦ ∑ k ∈ Finset.range (imax + 1), Cp (n + k), fun n ↦
      Finset.sum_nonneg fun k _ ↦ hCp _, Nthr, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA jt L hBT hNL bbar hbbar hrows i hi hiM l hl q
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hL0 : 0 ≤ L := le_trans (le_trans zero_le_one hH.gauge.Nprev.1) hNL
  have hLr : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hB : ∀ n ≤ jt + 1, ∀ k ≤ imax, ∀ t ∈ Icc B.tIn B.τ,
      EnvTimeBoundAtR p R (pieces Pr p R Nprev) Cp (L + bbar * B.sigma κ) i n k t :=
    fun n hn k _ t ht ↦
      ((hT p hpβ hpN R K Nprev hH hA jt L hBT hNL bbar hbbar hrows i hi hiM).2 k t ht).1 n hn
  exact envTimeRows_pieces_ring_s_pot_6_auxBridge g Pr β Cg p hpβ R K Nprev hH hA Cp
      (L + bbar * B.sigma κ) i (jt + 1) imax
    hi hCp hLr hB l hl q

/-- The facts about the pieces used by the transport, leak and RX end estimates. Above a threshold
`1 ≤ N ^ (2β) ≤ N`, and for `1 ≤ jp ≤ M` the piece `jp` or a partial sum of at most `jp` pieces has
no harmonic `0`, at most `2 ^ jp` harmonics, smooth envelopes supported in the ball of radius
`γ* ℓ`, and envelope time rows and `C^m` bounds sized by the envelope scale of the first piece. -/
theorem rpk_s_for_2_aux_kit (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) (imax : ℕ) :
    ∃ Cω : ℕ → ℝ, (∀ n, 0 ≤ Cω n) ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      1 ≤ p.N ^ (2 * p.β) ∧ p.N ^ (2 * p.β) ≤ p.N ∧
      ∀ (jp : ℕ), 1 ≤ jp → jp ≤ p.M → ∀ (cnt : ℕ) (P : Layer.Pres2),
        (cnt = 1 ∧ P = pieceFam Pr p R Nprev jp jp ∨ cnt ≤ jp ∧
          P = sumTo (pieceFam Pr p R Nprev jp) cnt) →
        (∀ (q : Fin 2) (t : ℝ), P.th.g 0 q t = (fun _ ↦ 0) ∧ P.om.g 0 q t = (fun _ ↦ 0)) ∧
        (P.th.L ≤ 2 ^ jp ∧ P.om.L ≤ 2 ^ jp) ∧
        (∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
          Layer.EnvTimeRows (Icc B.tIn B.τ) (P.th.g l q) (p.gammaStar * p.ell)
            (fun i t ↦ (cnt : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
              max (envScale p R 1 t) 0 * Layer.lamPow p i))
            (p.N ^ (2 * p.β)) (p.N * l) (j + 1) imax ∧
          Layer.EnvTimeRows (Icc B.tIn B.τ) (P.om.g l q) (p.gammaStar * p.ell)
            (fun i t ↦
              B.nu κ p.N * ((cnt : ℝ) *
                (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
                  max (envScale p R 1 t) 0 * Layer.lamPow p i)) * l)
            (p.N ^ (2 * p.β)) (p.N * l) (j + 1) imax) ∧
        (∀ (l : ℕ) (q : Fin 2), Layer.EnvSmooth (Icc B.tIn B.τ) (P.th.g l q) ∧
          Layer.EnvSmooth (Icc B.tIn B.τ) (P.om.g l q)) ∧
        (∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc B.tIn B.τ,
          tsupport (P.th.g l q t) ⊆ Metric.ball 0 (p.gammaStar * p.ell) ∧
            tsupport (P.om.g l q t) ⊆ Metric.ball 0 (p.gammaStar * p.ell)) ∧
        (∀ (i : ℕ) (t : ℝ), 0 ≤ (cnt : ℝ) *
          (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
            max (envScale p R 1 t) 0 * Layer.lamPow p i)) ∧
        (∀ (i : ℕ) (t : ℝ), 0 ≤ B.nu κ p.N * 2 ^ jp *
          ((cnt : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
            max (envScale p R 1 t) 0 * Layer.lamPow p i))) ∧
        (∀ i ≤ j + 1, ∀ m ≤ imax, ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
          (l ≤ P.th.L → Analysis.cnorm m (fun x ↦
            iteratedDerivWithin i (fun s ↦ P.th.g l q s x) (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal ((cnt : ℝ) *
              (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
                max (envScale p R 1 t) 0 * Layer.lamPow p i) *
              (p.N ^ (2 * p.β)) ^ m)) ∧
          (l ≤ P.om.L → Analysis.cnorm m (fun x ↦
            iteratedDerivWithin i (fun s ↦ P.om.g l q s x) (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (B.nu κ p.N * 2 ^ jp *
              ((cnt : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
                max (envScale p R 1 t) 0 * Layer.lamPow p i)) *
              (p.N ^ (2 * p.β)) ^ m))) := by
  obtain ⟨Cω, hCω0, N₀, hETR⟩ := envTimeRows_pieces_ring g Pr β Cg hCg imax
  refine ⟨Cω, hCω0, N₀, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA j L hBT hNL bbar hbbar hB
  have hG := hH.gauge
  have hab : B.tIn < B.τ := hH.wf.tIn_lt
  have hN1 : 1 ≤ p.N := by have := Real.add_one_le_exp (1 : ℝ); linarith [hG.N_ge]
  have hN0 : 0 < p.N := by linarith
  have hβ0 : 0 < p.β := p.β_pos
  have hΛ1 : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith)
  have hΛN : p.N ^ (2 * p.β) ≤ p.N := by
    conv_rhs => rw [← Real.rpow_one p.N]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [p.β_le])
  refine ⟨hΛ1, hΛN, ?_⟩
  intro jp hjp hjpM cnt P hP
  have hpc := hETR p hpβ hpN R K Nprev hH hA j L hBT hNL bbar hbbar hB
  have hlog0 : 0 ≤ Real.log p.N := Real.log_nonneg hN1
  have hL0 : 0 ≤ L := zero_le_one.trans (K.P_one.trans hBT.planar.P_le)
  have hσ0 : 0 ≤ B.sigma κ := by unfold Layer.Background.sigma; exact Real.sqrt_nonneg _
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; positivity
  have hlp : ∀ i, 0 ≤ Layer.lamPow p i := fun i ↦ by
    unfold Layer.lamPow; exact Real.rpow_nonneg hN0.le _
  have hA0 : ∀ (i : ℕ) (t : ℝ),
      0 ≤ Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i * max (envScale p R 1 t) 0 *
        Layer.lamPow p i := by
    intro i t
    have := hCω0 i
    have := hlp i
    have : 0 ≤ Real.log p.N ^ Cω i := Real.rpow_nonneg hlog0 _
    positivity
  have hcA0 : ∀ (i : ℕ) (t : ℝ),
      0 ≤ (cnt : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
        max (envScale p R 1 t) 0 * Layer.lamPow p i) :=
    fun i t ↦ mul_nonneg (Nat.cast_nonneg _) (hA0 i t)
  have hlamℓ : 1 ≤ p.N ^ (2 * p.β) * (p.gammaStar * p.ell) :=
    (((hpc jp hjp hjpM 1 le_rfl 0).1).2 0 (Nat.zero_le _) B.tIn ⟨le_rfl, hab.le⟩).lam_ell
  have hlamN : ∀ l : ℕ, 1 ≤ l → p.N ^ (2 * p.β) ≤ p.N * l := fun l hl ↦
    hΛN.trans (le_mul_of_one_le_right hN0.le (by exact_mod_cast hl))
  have hsize : ∀ i, 1 ≤ i → ∀ (n : ℕ), ∀ t ∈ Icc B.tIn B.τ,
      Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
        Layer.lamPow p n ≤
        Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n * max (envScale p R 1 t) 0 *
          Layer.lamPow p n := by
    intro i hi n t ht
    obtain ⟨hgr0, -⟩ := hA t ht
    have h1 := (envScale_le_envScale_one_ring p R t hgr0 hN1 i hi).2.trans
        (le_max_left _ 0)
    have h2 : 0 ≤ Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n := by
      have := hCω0 n
      have : 0 ≤ Real.log p.N ^ Cω n := Real.rpow_nonneg hlog0 _
      positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) (hlp n)
  have hband : ∀ i, 1 ≤ i → i ≤ jp → ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2,
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i).th.g l q) (p.gammaStar * p.ell)
        (fun n t ↦ Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n *
          max (envScale p R 1 t) 0 * Layer.lamPow p n)
        (p.N ^ (2 * p.β)) (p.N * l) (j + 1) imax ∧
      Layer.EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i).om.g l q) (p.gammaStar * p.ell)
        (fun n t ↦ B.nu κ p.N *
          (Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n *
            max (envScale p R 1 t) 0 * Layer.lamPow p n) * l)
        (p.N ^ (2 * p.β)) (p.N * l) (j + 1) imax := by
    intro i hi hij l hl q
    obtain ⟨hth, hom⟩ := hpc i hi (hij.trans hjpM) l hl q
    refine ⟨BoussinesqBlowup.Layer.timeRows_rowTh_quad_aux_etrMono hth
      fun n _ t ht ↦ hsize i hi n t ht,
      BoussinesqBlowup.Layer.timeRows_rowTh_quad_aux_etrMono hom fun n _ t ht ↦ ?_⟩
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    calc B.nu κ p.N * l * (Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n *
        envScale p R i t * Layer.lamPow p n)
        ≤ B.nu κ p.N * l *
            (Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n *
              max (envScale p R 1 t) 0 * Layer.lamPow p n) :=
          mul_le_mul_of_nonneg_left (hsize i hi n t ht) (mul_nonneg hν0 hl0)
      _ = _ := by ring
  rcases hP with ⟨rfl, rfl⟩ | ⟨hcnt, rfl⟩
  · rw [(pjw_s_pot_6_auxdStable Pr p R Nprev jp jp).1 le_rfl]
    obtain ⟨hLth, hLom, -, -, hzth, hzom, -⟩ := piece_bands_ring Pr p R Nprev jp hjp
    refine Layer.realPacket_pieces_aux_assemble (piece Pr p R Nprev jp) jp _ hν0 hcA0
        (zero_le_one.trans hΛ1)
      (fun q t ↦ ⟨hzth q t, hzom q t⟩) ⟨hLth, hLom⟩ fun l hl q ↦ ?_
    obtain ⟨hth, hom⟩ := hband jp hjp le_rfl l hl q
    exact ⟨BoussinesqBlowup.Layer.timeRows_rowTh_quad_aux_etrMono hth fun n _ t _ ↦ by
      simp only [Nat.cast_one, one_mul]; exact le_rfl,
      BoussinesqBlowup.Layer.timeRows_rowTh_quad_aux_etrMono hom fun n _ t _ ↦ by
        simp only [Nat.cast_one, one_mul]; exact le_rfl⟩
  · obtain ⟨hz, ⟨hL1, hL2⟩, hrows⟩ := trow_G5_s_unq_4_aux_sumEnvT Pr p R Nprev hab jp cnt
      (G := fun n t ↦ Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n *
        max (envScale p R 1 t) 0 * Layer.lamPow p n)
      hA0 hν0 hΛ1 hlamN hlamℓ fun i hi hin l hl q ↦ hband i hi (hin.trans hcnt) l hl q
    have hpow : 2 ^ cnt ≤ 2 ^ jp := Nat.pow_le_pow_right (by norm_num) hcnt
    exact Layer.realPacket_pieces_aux_assemble _ jp _ hν0 hcA0 (zero_le_one.trans hΛ1) hz
        ⟨hL1.trans hpow, hL2.trans hpow⟩ hrows

end Layer
end Ring
end EulerBlowup
