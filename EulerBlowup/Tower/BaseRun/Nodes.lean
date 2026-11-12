/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Tower.BaseRun.Prefix
import EulerBlowup.Tower.BaseRun.Selection.Crossing

public import EulerBlowup.Tower.BaseRun.Nodes.NodeBounds

/-!
# The node conditions of the base stage

`base_nodes_ring` proves the node conditions of a landed base run: the stage rows on the manoeuvre,
the node and jet bounds of layers zero and one, the speed of the centre and the drift of the base
phase. Its inputs are cell conditions on the frequency thresholds, the base swirl gradient at node
one, the rate of the next layer and the centre node (`base_exists_cell_numerics`,
`base_exists_cell_G`, `base_exists_cell_sigw1`, `base_exists_cell_Lnode0d`). `BaseAlongRun` and the
node and jet bounds of the first layer are in `EulerBlowup.Tower.BaseRun.Nodes.NodeBounds`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff
namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- The row antecedents `RowAnteRing` for the first layer at landing, from the base run facts and
the distance bound of the centre. -/
private theorem base_nodes_ring_aux_rowAnte {g : RingGeom} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (b : RingBaseParams g)
    (T : TowerData g b.kapC Pr)
    (Cr Cg Nrow : ℝ → ℝ) (hCr : ∀ β : ℝ, Cr β ≤ Cg β) (hB : T.BaseOKRing Cg b)
    (hβ : (T.pl.P 1).β = 1 / 80)
    (hNrow : Nrow (1 / 80) ≤ T.pl.N 1) (htIn : T.pl.tIn 1 = 0)
    (hNA : (T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) + b.Gbar0 +
      g.r₀ + g.r₀⁻¹ + b.ell0⁻¹) ^ 2 ≤ Real.log (T.pl.N 1))
    (hOm0 : ∀ u ∈ Icc 0 (T.pl.t 1), |T.pl.Om0 u| ≤ 33 / 10 * Real.sqrt (b.kapC * T.pl.base.A0))
    (hdψ : ∀ u ∈ Icc 0 (T.pl.t 1), |deriv T.pl.ψ u| ≤ 1)
    (hsteer : T.SteerAlongRun η (T.pl.t 1)) (husesK : T.UsesKOn K 0 (T.pl.t 1))
    (hNK : T.NodeKinematics 0 (T.pl.t 1))
    (hLnode0 : T.Lnode0 Cg 0 (T.pl.t 1))
    (hd1 : ∀ u ∈ Icc 0 (T.pl.t 1), ‖T.nodeRel 1 u‖ ≤
      T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1)
    (hgauge : T.gaugeL Cg 1 ≤ T.pl.N 1 ^ ((T.pl.P 1).β / 4))
    (ρ : ℝ) (hρcore : ρ ≤ min (b.ell0 / 4) (g.R₀ / 2))
    (hxcρ : ∀ u ∈ Icc 0 (T.pl.t 1), ‖T.xc u‖ ≤ ρ)
    (hnode1ρ : ∀ u ∈ Icc 0 (T.pl.t 1), ‖T.node 1 u‖ ≤ ρ)
    (hcont : ContinuousOn T.xcDot (Icc 0 (T.pl.t 1)))
    (hdtot : ∀ u ∈ Icc 0 (T.pl.t 1), T.dTot 0 u ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1) :
    T.RowAnteRing K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) Cr Cg Nrow b 0 1 (T.pl.t 1) := by
  have hN0p := T.pl.base.N0_pos
  have hA0 := T.pl.base.A0_ge
  have hsq0 : 0 ≤ Real.sqrt (b.kapC * T.pl.base.A0) := Real.sqrt_nonneg _
  have hG0 := b.Gbar0_pos
  have hr0 := g.r₀_pos
  have hri0 : 0 ≤ g.r₀⁻¹ := inv_nonneg.2 hr0.le
  have hℓ0 : 0 ≤ b.ell0⁻¹ := inv_nonneg.2 b.ell0_pos.le
  have hr2 : 2 ≤ g.r₀ + g.r₀⁻¹ := by
    have : g.r₀ + g.r₀⁻¹ - 2 = (g.r₀ - 1) ^ 2 / g.r₀ := by field_simp; ring
    have h1 : 0 ≤ (g.r₀ - 1) ^ 2 / g.r₀ := by positivity
    linarith
  set S := T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) + b.Gbar0 + g.r₀ +
      g.r₀⁻¹ + b.ell0⁻¹ with hS
  set L := Real.log (T.pl.N 1)
  have hS2 : 2 ≤ S := by rw [hS]; linarith
  have hSL : S ≤ L := by nlinarith
  have hL2 : 2 ≤ L := hS2.trans hSL
  have hR4 : ρ ≤ g.R₀ / 16 := by
    have h1 : ρ ≤ b.ell0 / 4 := hρcore.trans (min_le_left _ _)
    linarith [b.ell0_le]
  have hR0 := g.R₀_pos
  have h33 : (3.3 : ℝ) = 33 / 10 := by norm_num
  unfold TowerData.RowAnteRing
  dsimp only
  refine ⟨le_rfl, hB, by rw [hβ]; exact hNrow, (T.pl.P 1).β_pos, hβ.le, by rw [htIn], ?_,
    ⟨hL2, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, fun u hu ↦ ?_⟩, fun u hu ↦ ?_, hsteer,
    fun i hi hi' ↦ absurd hi' (by omega), by simpa using husesK, fun i hi hi' ↦
      absurd hi' (by omega), le_rfl, hNK,
    fun j hj hj' ↦ absurd hj' (by omega), hLnode0, fun u hu ↦ ?_, hCr, fun j hj hj' ↦ ?_, fun u hu ↦
      ?_, fun u hu ↦ ?_, hcont, hdtot⟩
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    change T.pl.t (0 - 1) ≤ T.pl.tIn 1
    rw [htIn]; exact le_of_eq hB.t_zero
  · rw [h33]; rw [htIn] at hu; exact hOm0 u hu
  · rw [htIn] at hu; exact (hdψ u hu).trans (by linarith)
  · rw [htIn] at hu
    have h := hd1 u hu
    unfold TowerData.betaL at h; exact h
  · have hj1 : j = 1 := by omega
    subst hj1; exact hgauge
  · linarith [hxcρ u hu]
  · rw [htIn] at hu; linarith [hnode1ρ u hu]

/-- Jet bounds `Ljets` for the first layer on the base stage, from the background jet cell and the
node kinematics. -/
private theorem base_nodes_ring_aux_ljets1 {g : RingGeom} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (b : RingBaseParams g)
    (T : TowerData g b.kapC Pr) (Cr Cd Cg Nrow E₀ : ℝ → ℝ) (ρ' : ℝ) (hρ' : 0 < ρ')
    (hf1' : ∀ y : R2, ‖y‖ ≤ ρ' → Pr.f y = 1)
    (hrows' : BackgroundGaugeRowsRing g b.kapC Pr K hK χ₀ hχ
      (fun T τ ↦ T.SteerAlongRun η τ) b Cr Nrow)
    (hEn : ∀ β', 0 < β' → β' ≤ 1 / 80 →
      nodeRowsFloor g b.kapC Pr K hK χ₀ hχ η b Cr Cd E₀ Nrow hrows' β' ≤ Cg β')
    (hthr : nodeRowsThr g b.kapC Pr K hK χ₀ hχ η hη b ρ' hρ' hf1' Cr Cd E₀ Nrow hrows' Cg
      (T.pl.P 1).β ≤ T.pl.N 1)
    (hβ : (T.pl.P 1).β = 1 / 80) (htIn : T.pl.tIn 1 = 0) (ht1 : 0 ≤ T.pl.t 1)
    (hRA : T.RowAnteRing K hK χ₀ hχ (fun T τ ↦ T.SteerAlongRun η τ) Cr Cg Nrow b 0 1 (T.pl.t 1))
    (hgauge : T.gaugeL Cg 1 ≤ T.pl.N 1 ^ ((T.pl.P 1).β / 4)) (hLnode0 : T.Lnode0 Cg 0 (T.pl.t 1))
    (hreal0 : T.RealisedAtRing K χ₀ 1 (T.pl.tIn 1))
    (Kcurv : ℝ)
    (hcurv1 : ∀ u ∈ Ioc (T.pl.tIn 1) (T.pl.t 1),
      ∃ R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 u),
      T.IsKinOnRing 1 u R ∧ ∃ γ P Te C₂ : ℝ, Layer.KinBoundsHypRing R γ P Te ∧
        (∀ t ∈ Icc (T.pl.tIn 1) u, Layer.hnorm ((R.Xt t).homog 2) ≤
          C₂ * γ ^ 4 * (1 + Te) ^ 2 * P ^ 2) ∧
        C₂ * γ ^ 4 * (1 + Te) ^ 2 * P ^ 2 ≤ Kcurv * (1 + T.pl.t 1) ^ 2)
    (hKcurv : Kcurv * (1 + T.pl.t 1) ^ 2 ≤ T.gaugeL E₀ 1)
    (hjets : ∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1), ∀ n ≤ (T.pl.P 1).M,
      ‖iteratedFDeriv ℝ n (T.GamFlat 1 u) 0‖ ≤ 2 ^ n * T.gaugeL Cr 1 ^ (n + 1) ∧
      ‖iteratedFDeriv ℝ n (T.Wlt 1 u) 0‖ ≤ 2 ^ n * T.gaugeL Cr 1 ^ (n + 1) ∧
      (1 ≤ n → ∀ i : Fin 2, ‖iteratedFDeriv ℝ n (fun x ↦ T.Vtil 1 u x i) 0‖ ≤
        2 ^ n * T.gaugeL Cr 1 ^ (n + 1)) ∧
      (∀ i : Fin 2, |T.Vtil 1 u 0 i| ≤ T.gaugeL Cr 1 + 2 * Real.log (T.pl.N 1) ^ 2))
    (hlog1 : 1 ≤ Real.log (T.pl.P 1).N) (hNK : T.NodeKinematics 0 (T.pl.t 1)) :
    T.Ljets Cg 1 0 (T.pl.t 1) := by
  have hG0 : 0 ≤ T.gaugeL E₀ 1 := by
    unfold TowerData.gaugeL Layer.LayerParams.gauge; exact Real.rpow_nonneg (by linarith) _
  have hcurv : ∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1),
      ∃ R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 u),
      T.IsKinOnRing 1 u R ∧ ∃ γ P Te C₂ : ℝ,
        (∀ t ∈ Icc (T.pl.tIn 1) u, Layer.hnorm ((R.Xt t).homog 2) ≤
          C₂ * γ ^ 4 * (1 + Te) ^ 2 * P ^ 2) ∧
        C₂ * γ ^ 4 * (1 + Te) ^ 2 * P ^ 2 ≤ T.gaugeL E₀ 1 := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h0 | hpos
    · subst h0
      obtain ⟨R, hR, -⟩ := hreal0
      refine ⟨R, hR, 1, 1, 0, T.gaugeL E₀ 1, ?_, le_of_eq (by ring)⟩
      intro t ht
      have htt : t = T.pl.tIn 1 := le_antisymm ht.2 ht.1
      have hX0 : (R.Xt (T.pl.tIn 1)).homog 2 = 0 := by
        have hd := R.phase.datum
        change R.Xt (T.pl.tIn 1) = _ at hd
        rw [hd]
        exact BoussinesqBlowup.Layer.phaseDatum_homog_even_eq_zero _ _ 2 even_two
      have hX : (R.Xt t).homog 2 = 0 := by rw [htt]; exact hX0
      have hn0 : Layer.hnorm ((R.Xt t).homog 2) ≤ 0 := by
        rw [hX]; unfold Layer.hnorm
        have hc : (fun x : R2 ↦ |Analysis.Poly.eval (0 : Analysis.Poly (T.pl.P 1).M) x|) =
            fun _ ↦ (0 : ℝ) := by
          funext x; simp [Analysis.Poly.eval]
        rw [hc, Set.Nonempty.image_const ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
            csSup_singleton]
      calc Layer.hnorm ((R.Xt t).homog 2) ≤ 0 := hn0
        _ ≤ T.gaugeL E₀ 1 * 1 ^ 4 * (1 + 0) ^ 2 * 1 ^ 2 := hG0.trans_eq (by ring)
    · obtain ⟨R, hR, γ, P, Te, C₂, -, hb, hK⟩ := hcurv1 u ⟨hpos, hu.2⟩
      exact ⟨R, hR, γ, P, Te, C₂, hb, hK.trans hKcurv⟩
  have h := nodeRows12_spec g b.kapC Pr K hK χ₀ hχ η hη b ρ' hρ' hf1' Cr Cd E₀ Nrow hrows' Cg hEn
    (fun _ ↦ 16) (fun _ ↦ 0) (fun β' _ _ ↦ ⟨le_rfl, by norm_num⟩) T Cg 0 0 le_rfl
    (T.pl.t 1) (by rw [htIn]; exact ht1) hRA
    (fun j hj hj1 ↦ by obtain rfl : j = 1 := (by omega); exact hgauge)
    (fun j hj hj1 ↦ by obtain rfl : j = 1 := (by omega); exact hthr)
    (fun j hj hj0 ↦ absurd hj0 (by omega)) (fun j hj hj0 ↦ absurd hj0 (by omega)) (fun j hj hj0 ↦
      absurd hj0 (by omega))
    hLnode0 (fun _ ↦ hcurv) hjets
    (fun j hj hj1 ↦ by obtain rfl : j = 1 := (by omega); exact ⟨(T.pl.P 1).β_pos, hβ.le⟩) hNK
    (fun _ h1 ↦ absurd h1 (by norm_num))
  have h1 : T.Ljets Cg 1 (T.pl.tIn 1) (T.pl.t 1) := h.1
  rw [htIn] at h1; exact h1

/-- The node conditions of a landed base run: the stage rows on the manoeuvre, `LnodeGrow` and
`Lnode` for layer 1, `Lnode0` and base jets for layer 0, `Ljets` for layer 1, the ring site jet
bounds of the base layer, the centre speed bound `16 N₁^(-2+2β₁) P²`, the base phase drift bound, a
smooth centre starting at 0, and nodes 0 and 1 starting at the centre. -/
theorem base_nodes_ring (g : RingGeom) (Pr : Profiles) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (Cr Cb Cd Cg Cε En : ℝ → ℝ) (hCr : ∀ β : ℝ, Cr β ≤ Cg β) (hCε : ∀ β : ℝ, Cg β ≤ Cε β)
    (hCrCb : ∀ β : ℝ, Cr β ≤ Cb β)
    (hCbCd : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 →
      Cr β + Cb β + max (NvlCRingOf g K hK Pr β (Cr β) χ₀ hχ) 0 + 2 ≤ Cd β)
    (hCdg : ∀ β : ℝ, Cd β + 1 ≤ Cg β) (hCdEn : ∀ β : ℝ, Cd β + 1 ≤ En β)
    (b : RingBaseParams g) (p : Tower.BaseParams)
    (T₀ T : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K Cg b p Λ₁)
    (c : ControlMember flatScheme) (hcD : c.D ≤ rbD2)
    (hrun : T₀.IsStageRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev)
    (hB : T.BaseOKRing Cg b) (hbase : T.pl.base = T₀.pl.base) (hreg : T.RunRegular 0 (T.pl.t 1))
    (hag : Evolution.RunsAgreeUpTo T₀ T 0 (T₀.pl.manStart 1))
    (hdrive : Tower.BaseDrive T₀.pl T.pl (T.pl.t 1))
    (hβ : (T.pl.P 1).β = 1 / 80)
    (hLanded : T.LandedR 1)
    (hins2 : T.node 2 (T.pl.t 1) = T.xc (T.pl.t 1))
    (hLnode0g : ∀ s ∈ Icc 0 (T.pl.t 1), T.Lnode0 Cg 0 s)
    (hlogT : T.pl.t 1 ≤ Real.log (T.pl.N 1))
    (Nrow : ℝ → ℝ) (hNrow : Nrow (1 / 80) ≤ T.pl.N 1)
    (EnFloor NEn NCd : ℝ → ℝ)
    (hNR : NodeRowsBound g b.kapC Pr K hK χ₀ hχ η b Cr Cd Cg EnFloor NEn NCd Nrow)
    (hfloor : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → EnFloor β ≤ Cg β) (hthrN : NEn (1 / 80) ≤ T.pl.N 1)
    (hthrCd : NCd (1 / 80) ≤ T.pl.N 1)
    (Kcurv : ℝ)
    (hcurv1 : ∀ u ∈ Ioc (T.pl.tIn 1) (T.pl.t 1),
      ∃ R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 u),
      T.IsKinOnRing 1 u R ∧ ∃ γ P Te C₂ : ℝ, Layer.KinBoundsHypRing R γ P Te ∧
        (∀ t ∈ Icc (T.pl.tIn 1) u, Layer.hnorm ((R.Xt t).homog 2) ≤
          C₂ * γ ^ 4 * (1 + Te) ^ 2 * P ^ 2) ∧
        C₂ * γ ^ 4 * (1 + Te) ^ 2 * P ^ 2 ≤ Kcurv * (1 + T.pl.t 1) ^ 2)
    (hKcurv : Kcurv * (1 + T.pl.t 1) ^ 2 ≤ T.gaugeL (rowShareExp Cr) 1)
    (hbgjets1 : ∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1), ∀ n ≤ (T.pl.P 1).M,
      ‖iteratedFDeriv ℝ n (T.GamFlat 1 u) 0‖ ≤ 2 ^ n * T.gaugeL Cr 1 ^ (n + 1) ∧
      ‖iteratedFDeriv ℝ n (T.Wlt 1 u) 0‖ ≤ 2 ^ n * T.gaugeL Cr 1 ^ (n + 1) ∧
      (1 ≤ n → ∀ i : Fin 2, ‖iteratedFDeriv ℝ n (fun x ↦ T.Vtil 1 u x i) 0‖ ≤
        2 ^ n * T.gaugeL Cr 1 ^ (n + 1)) ∧
      (∀ i : Fin 2, |T.Vtil 1 u 0 i| ≤ T.gaugeL Cr 1 + 2 * Real.log (T.pl.N 1) ^ 2))
    (hvlip1 : ∀ R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 (T.pl.t 1)),
      T.IsKinOnRing 1 (T.pl.t 1) R →
      (∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1), ∀ x : R2, T.pl.uL 1 u x =
        Layer.vLayer K Pr (T.pl.P 1) R (T.pl.N 0) χ₀ u (x - T.nodeRel 1 u)) ∧
        (∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1), ‖Layer.vLayer K Pr (T.pl.P 1) R (T.pl.N 0) χ₀ u 0‖ ≤
          NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ * Real.log (T.pl.N 1) ^
            NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ *
            6 * (T.pl.N 1 ^ ((T.pl.P 1).β / 2) * T.gaugeL Cr 1) * T.pl.N 1 ^
              (-2 + 3 / 2 * (T.pl.P 1).β)) ∧
        (∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1), ∀ δ : R2, ‖δ‖ ≤ T.pl.N 1 ^ (-2 + 9 / 4 * (T.pl.P 1).β) →
          |inner ℝ ((‖R.xi (T.pl.P 1).N u‖)⁻¹ • R.xi (T.pl.P 1).N u)
            (Layer.vLayer K Pr (T.pl.P 1) R (T.pl.N 0) χ₀ u δ)| ≤
          NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ * Real.log (T.pl.N 1) ^
              NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ *
            6 * (T.pl.N 1 ^ ((T.pl.P 1).β / 2) * T.gaugeL Cr 1) * T.pl.N 1 ^
              (-2 + (T.pl.P 1).β / 2)) ∧
        (∃ ωk1 : ℝ → ℝ,
          (∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1), |ωk1 u| ≤
              6 * (T.pl.N 1 ^ ((T.pl.P 1).β / 2) * T.gaugeL Cr 1) * T.pl.N 1 ^ ((T.pl.P 1).β / 2) *
            (NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ * Real.log (T.pl.N 1) ^
              NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ)) ∧
          (∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1), ∀ δ : R2, ‖δ‖ ≤
              T.pl.N 1 ^ (-2 + 9 / 4 * (T.pl.P 1).β) →
            ‖Layer.vLayer K Pr (T.pl.P 1) R (T.pl.N 0) χ₀ u δ -
              Layer.vLayer K Pr (T.pl.P 1) R (T.pl.N 0) χ₀ u 0 -
                (ωk1 u) • ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T.pl.xi 1 u)))
                  (Layer.perp (Tower.unitVec (T.pl.xi 1 u))) δ‖ ≤
              6 * (T.pl.N 1 ^ ((T.pl.P 1).β / 2) * T.gaugeL Cr 1) *
                (NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ * Real.log (T.pl.N 1) ^
                  NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ) *
                (T.pl.N 1 ^ (-(3 / 2 * (T.pl.P 1).β)) * ‖δ‖ +
                  T.pl.N 1 ^ (1 + (T.pl.P 1).β / 2) * ‖δ‖ ^ 2))))
    (hσw1 : ∀ (R : Layer.NodeRecipeKin b.kapC (T.pl.P 1).M (T.nbg 1 (T.pl.t 1))),
              T.IsKinOnRing 1 (T.pl.t 1) R →
      Layer.sigmaNext b.kapC Pr (T.pl.P 1) R (T.pl.N 0) (T.pl.t 1) ≤
              T.pl.N 1 ^ ((T.pl.P 1).β / 2) * T.gaugeL Cr 1)
    (μδ ρ κδ : ℝ)
              (hAlong : T₀.BaseAlongRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K Cr b μδ ρ κδ)
    (hρ : ρ ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cb 1)
              (hμδ : μδ ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cb 1)
    (hsizes : (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b).sizes T Cr 1 (T.pl.t 1))
    (hman : T.pl.t 1 - T.pl.manStart 1 ≤ 3.8 / (T.pl.psi0 1 * Real.sqrt (b.kapC * T.pl.base.A0)))
    (hroom : 8 * (1 + T.pl.base.N0 ^ 2 + g.r₀⁻¹ ^ 2) * T.gaugeL Cg 1 ≤ T.gaugeL Cε 1)
    (hNA : (T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) + b.Gbar0 +
              g.r₀ + g.r₀⁻¹ + b.ell0⁻¹) ^ 2 ≤ Real.log (T.pl.N 1))
    (hgaugeN : T.gaugeL Cε 1 ≤ T.pl.N 1 ^ ((1 : ℝ) / 320))
    (hcore : T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 ≤ min (b.ell0 / 4) (g.R₀ / 2))
    (hstJ : steerSiteJetsConst g η hη (T.pl.P 1).M + b.Gbar0 + 1 ≤ T.gaugeL Cg 1) :
    (∀ s ∈ Icc (T.pl.manStart 1) (T.pl.t 1),
              (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b).stagePDE T Cr 1 s) ∧
    T.Lnode Cg 1 0 (T.pl.t 1) ∧ T.LnodeGrow Cd 1 (T.pl.tIn 1) (T.pl.t 1) ∧
              T.Ljets Cg 1 0 (T.pl.t 1) ∧
      (∀ s ∈ Icc 0 (T.pl.t 1), T.Lnode0 Cg 0 s ∧ T.LjetsBase Cg 0 s ∧
        T.dTot 0 s ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 ∧
        SiteJetBoundsRing T (T.epsJRing Cε) 0 s) ∧
      (∀ u ∈ Icc 0 (T.pl.t 1), ‖T.xcDot u‖ ≤
              16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cd 1 ^ 2) ∧
      (∀ u ∈ Icc 0 (T.pl.t 1), |T.basePhaseOff u| ≤
              u * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (phaseLetter En) 1)) ∧
      ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t 1)) ∧ T.xc 0 = 0 ∧ T.node 0 0 = 0 ∧
              T.node 1 0 = T.xc 0 := by
  have ht₀0 : T₀.pl.t 0 = 0 := hT₀.t_zero
  have ht0 : T.pl.t 0 = 0 := hB.t_zero
  have htIn : T.pl.tIn 1 = 0 := by change T.pl.t 0 = 0; exact ht0
  have htIn₀ : T₀.pl.tIn 1 = 0 := by change T₀.pl.t 0 = 0; exact ht₀0
  have hms : 0 < T.pl.manStart 1 ∧ T.pl.manStart 1 < T.pl.t 1 := by
    have h := hrun.tD_gt; rw [ht₀0] at h; exact h
  have ht1 : 0 < T.pl.t 1 := hms.1.trans hms.2
  have hmsEq : T₀.pl.manStart 1 = T.pl.manStart 1 := hag.1.2.2.2 (Or.inl le_rfl)
  have hN1 : T.pl.N 1 = (T.pl.P 1).N := by unfold Tower.TowerData.N; rw [ite_eq_right one_ne_zero]
  have hNpos : 0 < T.pl.N 1 := by rw [hN1]; exact Real.exp_pos _
  have hβ1 : T.betaL 1 = 1 / 80 := hβ
  have hr2 : 2 ≤ g.r₀ + g.r₀⁻¹ := by
    have h0 := g.r₀_pos
    have : g.r₀ + g.r₀⁻¹ - 2 = (g.r₀ - 1) ^ 2 / g.r₀ := by field_simp; ring
    have h1 : 0 ≤ (g.r₀ - 1) ^ 2 / g.r₀ := by positivity
    linarith
  have hsum2 : 2 ≤ T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) + b.Gbar0 +
      g.r₀ + g.r₀⁻¹ + b.ell0⁻¹ := by
    have h1 := T.pl.base.N0_pos
    have h2 := T.pl.base.A0_ge
    have h3 := Real.sqrt_nonneg (b.kapC * T.pl.base.A0)
    have h4 := b.Gbar0_pos
    have h5 : 0 ≤ b.ell0⁻¹ := inv_nonneg.2 b.ell0_pos.le
    linarith
  have hlog4 : 4 ≤ Real.log (T.pl.N 1) := by
    have hsq := mul_le_mul hsum2 hsum2 (by norm_num) (by linarith)
    have h := hNA; rw [sq] at h
    linarith
  have hlog1 : 1 ≤ Real.log (T.pl.N 1) := by linarith
  have hlog1' : 1 ≤ Real.log (T.pl.P 1).N := by rwa [← hN1]
  have hNge1 : 1 ≤ T.pl.N 1 := by
    by_contra h
    push Not at h
    have := Real.log_nonpos hNpos.le h.le
    linarith
  have hgCg : 0 ≤ T.gaugeL Cg 1 := by
    unfold TowerData.gaugeL Layer.LayerParams.gauge; exact Real.rpow_nonneg (by linarith) _
  have hgdg : T.gaugeL Cd 1 ≤ T.gaugeL Cg 1 :=
    base_nodes_ring_aux_gaugeL_mono T 1 hlog1' (by linarith [hCdg (T.pl.P 1).β])
  have hβP : (T.pl.P 1).β = 1 / 80 := hβ
  have hCr644 : 644 ≤ Cr (T.pl.P 1).β := by
    obtain ⟨-, -, -, -, -, -, hCr8, -⟩ := hNR
    have h2 := hCr8 (T.pl.P 1).β (by rw [hβP]; norm_num) (by rw [hβP])
    rw [hβP] at h2 ⊢
    norm_num at h2 ⊢
    linarith
  have hCbCd' : Cb (T.pl.P 1).β + 2 ≤ Cd (T.pl.P 1).β := by
    have h := hCbCd (T.pl.P 1).β (by rw [hβP]; norm_num) (by rw [hβP])
    have h0 : 0 ≤ max (NvlCRingOf g K hK Pr (T.pl.P 1).β (Cr (T.pl.P 1).β) χ₀ hχ) 0 :=
      le_max_right _ _
    linarith
  have hgbd : T.gaugeL Cb 1 ≤ T.gaugeL Cd 1 :=
    base_nodes_ring_aux_gaugeL_mono T 1 hlog1' (by linarith)
  have hgbg : T.gaugeL Cb 1 ≤ T.gaugeL Cg 1 := hgbd.trans hgdg
  have hante := base_nodes_ring_aux_alongAnte K hK χ₀ hχ η Cg Cg b p T₀ T Λ₁ hT₀ c hrun hB hag
  have hpr : ∀ s ∈ Icc 0 (T.pl.t 1),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T 0 c (1 / 80) (T₀.pl.P 1).Λ
        (T₀.pl.P 1).aPrev s := by
    intro s hs
    refine isPartialRun_of_isStageRun_ring K hK χ₀ hχ η b T₀ T 0 c (1 / 80) (T₀.pl.P 1).Λ
        (T₀.pl.P 1).aPrev hrun
      (by rw [ht₀0]) (by rw [htIn₀]) ?_ s ⟨by rw [ht₀0]; exact hs.1, hs.2⟩
    intro i hi j hj _
    simp only [Set.mem_ofPred_eq, Nat.le_zero] at hi hj
    subst hi; subst hj; exact le_rfl
  have hregS : ∀ s, s ≤ T.pl.t 1 → T.RunRegular 0 s := fun s hs ↦ hreg.mono hs
  have hagS : ∀ s : ℝ, Evolution.RunsAgreeUpTo T₀ T 0 (min s (T₀.pl.manStart 1)) := fun s ↦
    base_nodes_ring_aux_agree_mono T₀ T 0 hag (min_le_right _ _)
  have hB' : T.BaseOKRing Cr b := baseOKRing_exponent_irrel T Cg Cr b hB
  have halong := fun s (hs : s ∈ Icc (T.pl.manStart 1) (T.pl.t 1)) ↦
    hAlong.along T c s (hpr s ⟨hms.1.le.trans hs.1, hs.2⟩) hB' hcD (hs.2.trans hdrive.2)
      (hregS s hs.2) (hagS s) hs.2
      (by rw [hmsEq]; exact hs.1) (hante.2.2.2.1 s hs.2) (hante.2.2.2.2.1 s hs.2)
  have ht1I : T.pl.t 1 ∈ Icc (T.pl.manStart 1) (T.pl.t 1) := ⟨hms.2.le, le_rfl⟩
  have hC1 : ∀ s ∈ Icc (T.pl.manStart 1) (T.pl.t 1),
      (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b).stagePDE T Cr 1 s := by
    intro s hs
    have h := (halong s hs).1
    rwa [min_eq_left hs.2] at h
  have hconf := (halong (T.pl.t 1) ht1I).2.2.1
  have hρd : ρ ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cd 1 :=
    hρ.trans (mul_le_mul_of_nonneg_left hgbd (Real.rpow_nonneg hNpos.le _))
  have hρg : ρ ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 :=
    hρ.trans (mul_le_mul_of_nonneg_left hgbg (Real.rpow_nonneg hNpos.le _))
  have hdtot : ∀ s ∈ Icc 0 (T.pl.t 1), T.dTot 0 s ≤
      T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 :=
    fun s hs ↦ (hconf s hs).2.2.1.trans hρg
  have hgrowCd : T.LnodeGrow Cd 1 (T.pl.tIn 1) (T.pl.t 1) :=
    base_nodes_ring_aux_G1 g Pr K hK χ₀ hχ η Cr Cb Cd Cg Cε hCr hCε hCbCd hCdg b p T₀ T Λ₁ hT₀ c hcD
      hrun hB hbase hreg hag hdrive hβ hlogT Nrow EnFloor NEn NCd hNR hthrCd hvlip1 hσw1 μδ ρ κδ
      hAlong hρ hsizes hman hroom hNA hgaugeN hcore
  have hgrowCg : T.LnodeGrow Cg 1 (T.pl.tIn 1) (T.pl.t 1) :=
    base_nodes_ring_aux_grow_mono T hgrowCd hgdg hNpos.le
  have hLnode1 : T.Lnode Cg 1 0 (T.pl.t 1) := by
    have h := hgrowCg
    rw [htIn] at h
    exact base_nodes_ring_aux_lnode_of_grow T Cg h hLanded rfl hins2 hNge1
        (by rw [hβ1]; norm_num) hgCg
  have hLnode0 : ∀ s ∈ Icc 0 (T.pl.t 1), T.Lnode0 Cg 0 s := hLnode0g
  have hxcR : ∀ u ∈ Icc 0 (T.pl.t 1), ‖T.xc u‖ ≤ g.R₀ / 4 := fun u hu ↦
    (hconf u hu).2.1.trans ((hAlong.core.trans (min_le_left _ _)).trans
      (by linarith [b.ell0_le, g.R₀_pos]))
  have hGdN : T.gaugeL Cd 1 ≤ T.pl.N 1 ^ ((1 : ℝ) / 320) :=
    (base_nodes_ring_aux_gaugeL_mono T 1 hlog1'
      (by linarith [hCdg (T.pl.P 1).β, hCε (T.pl.P 1).β])).trans hgaugeN
  have hr0L : g.r₀ ≤ Real.log (T.pl.N 1) := by
    have h1 := T.pl.base.N0_pos
    have h2 := T.pl.base.A0_ge
    have h3 := Real.sqrt_nonneg (b.kapC * T.pl.base.A0)
    have h4 := b.Gbar0_pos
    have h5 : 0 ≤ b.ell0⁻¹ := inv_nonneg.2 b.ell0_pos.le
    have h6 : 0 ≤ g.r₀⁻¹ := inv_nonneg.2 g.r₀_pos.le
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = T.pl.base.N0 + T.pl.base.A0 + Real.sqrt (b.kapC * T.pl.base.A0) +
        b.Gbar0 + g.r₀ + g.r₀⁻¹ + b.ell0⁻¹ :=
      ⟨_, rfl⟩
    have hNA' : S ^ 2 ≤ Real.log (T.pl.N 1) := by rw [hS]; exact hNA
    have hS1 : 1 ≤ S := by rw [hS]; linarith
    have hSS : S ≤ S ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hS1
    linarith
  have hCb1 : 1 ≤ Cb (T.pl.P 1).β := by linarith [hCr644, hCrCb (T.pl.P 1).β]
  have hgCb : 0 ≤ T.gaugeL Cb 1 := by
    unfold TowerData.gaugeL Layer.LayerParams.gauge; exact Real.rpow_nonneg (by linarith) _
  have hGbN : T.gaugeL Cb 1 ≤ T.pl.N 1 ^ ((1 : ℝ) / 320) := hgbd.trans hGdN
  have hρ1 : ρ ≤ 1 := by
    refine hρd.trans ?_
    have h1 : T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cd 1 ≤
        T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.pl.N 1 ^ ((1 : ℝ) / 320) :=
      mul_le_mul_of_nonneg_left hGdN (Real.rpow_nonneg hNpos.le _)
    refine h1.trans ?_
    rw [← Real.rpow_add hNpos, hβ1]
    norm_num
    exact Real.rpow_le_one_of_one_le_of_nonpos hNge1 (by norm_num)
  have hρR : ρ ≤ g.r₀ / 2 :=
    (hAlong.core.trans (min_le_right _ _)).trans (by linarith [g.R₀_le, g.r₀_pos])
  have hspeedMu : ∀ u ∈ Icc 0 (T.pl.t 1), ‖T.xcDot u‖ ≤
      16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cb 1 ^ 2 :=
    base_nodes_ring_aux_speed_mu T Cb μδ ρ (T.pl.t 1) hNpos hlog4 hr0L hCb1 hρ1 hρR hμδ (fun s hs ↦
      ⟨(hconf s hs).1, (hconf s hs).2.1⟩)
  have hxd : ∀ u ∈ Icc 0 (T.pl.t 1), ‖T.xcDot u‖ ≤ 1 :=
    base_nodes_ring_aux_xcDot_le_one_mu T Cb (T.pl.t 1) hNpos hβ1 hlog4 hspeedMu hgCb hGbN
  have hspeed : ∀ u ∈ Icc 0 (T.pl.t 1), ‖T.xcDot u‖ ≤
      16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cd 1 ^ 2 := fun u hu ↦
    (hspeedMu u hu).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgCb hgbd 2)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg hNpos.le _)))
  have hphase : ∀ u ∈ Icc 0 (T.pl.t 1), |T.basePhaseOff u| ≤
      u * (T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (phaseLetter En) 1) := by
    intro u hu
    have hunit : 0 ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) := Real.rpow_nonneg hNpos.le _
    have hroomφ : 16 * T.gaugeL Cb 1 ^ 2 ≤ T.gaugeL (phaseLetter En) 1 := by
      have hφ : (phaseLetter En) (T.pl.P 1).β = 2 * En (T.pl.P 1).β + 8 := rfl
      unfold TowerData.gaugeL Layer.LayerParams.gauge
      rw [hφ, ← hN1]
      have hL4 : (4 : ℝ) ≤ Real.log (T.pl.N 1) := hlog4
      have hL1 : (1 : ℝ) ≤ Real.log (T.pl.N 1) := hlog1
      have hexp : 2 * Cb (T.pl.P 1).β + 2 ≤ 2 * En (T.pl.P 1).β + 8 := by
        linarith [hCbCd', hCdEn (T.pl.P 1).β]
      calc 16 * (Real.log (T.pl.N 1) ^ Cb (T.pl.P 1).β) ^ 2
          = 16 * Real.log (T.pl.N 1) ^ (2 * Cb (T.pl.P 1).β) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; ring_nf
        _ ≤ Real.log (T.pl.N 1) ^ (2 : ℝ) * Real.log (T.pl.N 1) ^ (2 * Cb (T.pl.P 1).β) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
            calc (16 : ℝ) = 4 ^ (2 : ℝ) := by norm_num
              _ ≤ Real.log (T.pl.N 1) ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hL4 (by norm_num)
        _ = Real.log (T.pl.N 1) ^ (2 * Cb (T.pl.P 1).β + 2) := by
          rw [← Real.rpow_add (by linarith)]; ring_nf
        _ ≤ Real.log (T.pl.N 1) ^ (2 * En (T.pl.P 1).β + 8) :=
          Real.rpow_le_rpow_of_exponent_le hL1 hexp
    rcases eq_or_lt_of_le hu.1 with h0 | hpos
    · subst h0
      have : T.basePhaseOff 0 = 0 := by
        unfold TowerData.basePhaseOff; exact intervalIntegral.integral_same
      rw [this, abs_zero, zero_mul]
    · have hc : |T.basePhaseOff u| ≤ T.dTot 0 u :=
        base_siteJets_ring_phaseOff_aux T u hpos
          (hrun.smooth.continuousOn.mono (Icc_subset_Icc_right hu.2))
          ((hreg.site.of_le (by norm_cast)).mono (Icc_subset_Icc_right hu.2))
      have hd : T.dTot 0 u ≤ (16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cb 1 ^ 2) * u :=
        row12_Ljets_ring_s_ar_1_aux_dTot_le_of_speed T (T.pl.t 1) _ hspeedMu u hu
      refine hc.trans (hd.trans ?_)
      rw [mul_comm _ u]
      refine mul_le_mul_of_nonneg_left ?_ hu.1
      calc 16 * T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cb 1 ^ 2
          = T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * (16 * T.gaugeL Cb 1 ^ 2) := by ring
        _ ≤ T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL (phaseLetter En) 1 :=
          mul_le_mul_of_nonneg_left hroomφ hunit
  have hLjetsB : ∀ s ∈ Icc 0 (T.pl.t 1), T.LjetsBase Cg 0 s := fun s hs ↦
    base_nodes_ring_aux_LjetsBase η hη Cg b T s hB
      ⟨hrun.steering.1, fun t ht ↦ hrun.steering.2 t ⟨ht.1, ht.2.trans hs.2⟩⟩
      (fun u hu ↦ hxcR u ⟨hu.1, hu.2.trans hs.2⟩) (fun u hu ↦
        (hdrive.1 u ⟨hu.1, hu.2.trans hs.2⟩).2.2.1.2)
      (fun u hu ↦ hxd u ⟨hu.1, hu.2.trans hs.2⟩) hstJ
  have hLjets1 : T.Ljets Cg 1 0 (T.pl.t 1) := by
    obtain ⟨hη', ρ', hρ', hf1', hrows', hκ, hCr8, hEnF, hNEn, hCd13, _, -⟩ := hNR
    have hEn : ∀ β', 0 < β' → β' ≤ 1 / 80 →
        nodeRowsFloor g b.kapC Pr K hK χ₀ hχ η b Cr Cd (rowShareExp Cr) Nrow hrows' β' ≤ Cg β' :=
      fun β' h1 h2 ↦ by rw [← hEnF]; exact hfloor β' h1 h2
    have hthr : nodeRowsThr g b.kapC Pr K hK χ₀ hχ η hη' b ρ' hρ' hf1' Cr Cd (rowShareExp Cr) Nrow
        hrows' Cg (T.pl.P 1).β ≤ T.pl.N 1 := by
      rw [← hNEn, hβP]; exact hthrN
    have hgauge : T.gaugeL Cg 1 ≤ T.pl.N 1 ^ ((T.pl.P 1).β / 4) := by
      rw [hβP]; norm_num
      exact (base_nodes_ring_aux_gaugeL_mono T 1 hlog1' (hCε _)).trans hgaugeN
    have hreal0 : T.RealisedAtRing K χ₀ 1 (T.pl.tIn 1) :=
      realisedAtRing_at_tIn K hK χ₀ T 1 (T.pl.t 1) (by rw [htIn]; exact ht1.le)
        (hrun.kin_realised 1 le_rfl le_rfl)
    have hRA := base_nodes_ring_aux_rowAnte K hK χ₀ hχ η b T Cr Cg Nrow hCr hB hβP hNrow htIn hNA
      (fun u hu ↦ (hdrive.1 u hu).2.2.2.1) (fun u hu ↦ (hdrive.1 u hu).2.2.1.2) hrun.steering
        hrun.usesK hrun.nodeKin
      (hLnode0 _ ⟨ht1.le, le_rfl⟩) (fun u hu ↦ hgrowCg.dist u (by rw [htIn]; exact hu))
        hgauge ρ hAlong.core
      (fun u hu ↦ (hconf u hu).2.1) (fun u hu ↦ (hconf u hu).2.2.2.1) hrun.nodeKin.centre_cont hdtot
    have hjets : ∀ u ∈ Icc (T.pl.tIn 1) (T.pl.t 1), ∀ n ≤ (T.pl.P 1).M,
        ‖iteratedFDeriv ℝ n (T.GamFlat 1 u) 0‖ ≤ 2 ^ n * T.gaugeL Cr 1 ^ (n + 1) ∧
        ‖iteratedFDeriv ℝ n (T.Wlt 1 u) 0‖ ≤ 2 ^ n * T.gaugeL Cr 1 ^ (n + 1) ∧
        (1 ≤ n → ∀ i : Fin 2, ‖iteratedFDeriv ℝ n (fun x ↦ T.Vtil 1 u x i) 0‖ ≤
          2 ^ n * T.gaugeL Cr 1 ^ (n + 1)) ∧
        (∀ i : Fin 2, |T.Vtil 1 u 0 i| ≤ T.gaugeL Cr 1 + 2 * Real.log (T.pl.N 1) ^ 2) := hbgjets1
    exact base_nodes_ring_aux_ljets1 K hK χ₀ hχ η hη' b T Cr Cd Cg Nrow (rowShareExp Cr) ρ' hρ' hf1'
        hrows' hEn hthr hβP htIn ht1.le
      hRA hgauge (hLnode0 _ ⟨ht1.le, le_rfl⟩) hreal0 Kcurv hcurv1 hKcurv hjets hlog1' hrun.nodeKin
  have hsc := base_nodes_ring_aux_scalars Cg b T hB hNA
  have hρsm : ρ * g.r₀⁻¹ ≤ 5e-8 :=
    base_nodes_ring_aux_rho_small T Cd ρ hβ1 hρd hGdN hsc.1 hsc.2.1
  have hSJ : ∀ s ∈ Icc 0 (T.pl.t 1), SiteJetBoundsRing T (T.epsJRing Cε) 0 s := fun s hs ↦
    base_nodes_ring_aux_G1_siteJets Cg Cε b T hB s hs.1
      (hrun.smooth.continuousOn.mono (Icc_subset_Icc_right hs.2))
      (by rw [show (3.3 : ℝ) = 33 / 10 by norm_num]; exact (hdrive.1 s hs).2.2.2.1)
      ((hreg.site.of_le (by norm_cast)).mono (Icc_subset_Icc_right hs.2)) (hdtot s hs) hcore hroom
      (base_nodes_ring_aux_conj0 T Cg b hB s ρ (hconf s hs).2.2.2.2.2.2.2.2.2.2.1 hρsm)
      (by rw [← mul_assoc]; exact (hLnode0 s hs).dist s ⟨hs.1, le_rfl⟩)
  have hnode10 : T.node 1 0 = T.xc 0 := by
    have h := hrun.nodeKin.insert 1 le_rfl (by norm_num) (by rw [htIn]; exact ht1.le)
    rwa [htIn] at h
  exact ⟨hC1, hLnode1, hgrowCd, hLjets1, fun s hs ↦
      ⟨hLnode0 s hs, hLjetsB s hs, hdtot s hs, hSJ s hs⟩, hspeed, hphase,
    hreg.site, hB.xc_zero, hB.node_zero, hnode10⟩

/-- `-|a| L^M ≤ a L^a ≤ |a| L^M` for `a ≤ M` and `L ≥ 1`. -/
private theorem base_exists_cell_numerics_s_for_2_aux_term (a M L : ℝ) (hL : 1 ≤ L) (haM : a ≤ M) :
    -(|a| * L ^ M) ≤ a * L ^ a ∧ a * L ^ a ≤ |a| * L ^ M := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have h : |a * L ^ a| ≤ |a| * L ^ M := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hL0 a)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL haM) (abs_nonneg a)
  exact abs_le.mp h

/-- `|a L^a + c L^c + 1| ≤ (|a| + |c| + 1) L^(max(a, c, 0))` for `L ≥ 1`. -/
private theorem base_exists_cell_numerics_s_for_2_aux_sum (a c L : ℝ) (hL : 1 ≤ L) :
    |a * L ^ a + c * L ^ c + 1| ≤ (|a| + |c| + 1) * L ^ (max (max a c) 0) := by
  have ha := base_exists_cell_numerics_s_for_2_aux_term a (max (max a c) 0) L hL
    ((le_max_left a c).trans (le_max_left _ _))
  have hc := base_exists_cell_numerics_s_for_2_aux_term c (max (max a c) 0) L hL
    ((le_max_right a c).trans (le_max_left _ _))
  have h1 : 1 ≤ L ^ (max (max a c) 0) := Real.one_le_rpow hL (le_max_right _ _)
  have e : (|a| + |c| + 1) * L ^ (max (max a c) 0) = |a| * L ^ (max (max a c) 0) +
      |c| * L ^ (max (max a c) 0) +
      L ^ (max (max a c) 0) := by ring
  rw [e, abs_le]
  constructor
  · linarith [ha.1, hc.1]
  · linarith [ha.2, hc.2]

/-- `1 + (L_f + 4/ψ) ≤ (3 + 4/ψ) L` when `80 (L_f - 1) ≤ L`. -/
private theorem base_exists_cell_numerics_s_for_2_aux_window (ψ L Lf : ℝ) (hψ : 0 < ψ)
    (hL : 1 ≤ L) (hLf : 2 ≤ Lf)
    (hLfL : 80 * (Lf - 1) ≤ L) :
    0 ≤ 1 + (Lf + 4 / ψ) ∧ 1 + (Lf + 4 / ψ) ≤ (3 + 4 / ψ) * L := by
  have h4 : 0 < 4 / ψ := by positivity
  have h4L : 4 / ψ ≤ 4 / ψ * L := le_mul_of_one_le_right h4.le hL
  refine ⟨by linarith, ?_⟩
  have e : (3 + 4 / ψ) * L = 3 * L + 4 / ψ * L := by ring
  rw [e]
  linarith

/-- Power identity `L^(2M + 2c + 6) = (L^M)² (L^c)² L⁴ L²`. -/
private theorem base_exists_cell_numerics_s_for_2_aux_Lpow2 (L M cg : ℝ) (hL : 0 < L) :
    L ^ (2 * M + 2 * cg + 6) = (L ^ M) ^ 2 * (L ^ cg) ^ 2 * L ^ 4 * L ^ 2 := by
  have h6 : L ^ (6 : ℝ) = L ^ 4 * L ^ 2 := by cas
  rw [show (2 * M + 2 * cg + 6 : ℝ) = M * 2 + cg * 2 + 6 by ring, Real.rpow_add hL,
      Real.rpow_add hL,
    Real.rpow_mul hL.le, Real.rpow_mul hL.le, Real.rpow_two, Real.rpow_two, h6]
  ring

/-- Power identity `L^(M + c + 2) = L^M L^c L²`. -/
private theorem base_exists_cell_numerics_s_for_2_aux_Lpow1 (L M cg : ℝ) (hL : 0 < L) :
    L ^ (M + cg + 2) = L ^ M * L ^ cg * L ^ 2 := by cas

/-- Census bound: the product of the base budgets is at most `L^(c_d)/2` once `L` is large against
the constants. -/
private theorem base_exists_cell_numerics_s_for_2_aux_census (a c cg cd ψ L Lf : ℝ) (hψ : 0 < ψ)
    (hL : 1 ≤ L) (hLf : 2 ≤ Lf)
    (hLfL : 80 * (Lf - 1) ≤ L) (hcd : 2 * cg + 2 * max (max a c) 0 + 7 ≤ cd)
    (hbig : 2 * ((|a| + |c| + 1) ^ 2 * (3 + 4 / ψ) ^ 4 * (1 + 5 / ψ) ^ 2) ≤ L) :
    (a * L ^ a + c * L ^ c + 1) ^ 2 * (L ^ cg) ^ 2 * (1 + (Lf + 4 / ψ)) ^ 4 * (1 + 5 / ψ) ^ 2 * L ^
      2 ≤ L ^ cd / 2 := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max (max a c) 0 := ⟨_, rfl⟩
  have hcd' : 2 * M + 2 * cg + 6 + 1 ≤ cd := by rw [hM]; linarith
  have hS := base_exists_cell_numerics_s_for_2_aux_sum a c L hL
  rw [← hM] at hS
  have hS2 : (a * L ^ a + c * L ^ c + 1) ^ 2 ≤ ((|a| + |c| + 1) * L ^ M) ^ 2 := by
    rw [← sq_abs (a * L ^ a + c * L ^ c + 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hS 2
  obtain ⟨hD0, hD⟩ := base_exists_cell_numerics_s_for_2_aux_window ψ L Lf hψ hL hLf hLfL
  have hD4 : (1 + (Lf + 4 / ψ)) ^ 4 ≤ ((3 + 4 / ψ) * L) ^ 4 := pow_le_pow_left₀ hD0 hD 4
  have g1 : (a * L ^ a + c * L ^ c + 1) ^ 2 * (L ^ cg) ^ 2 ≤
      ((|a| + |c| + 1) * L ^ M) ^ 2 * (L ^ cg) ^ 2 :=
    mul_le_mul_of_nonneg_right hS2 (by positivity)
  have g2 : (a * L ^ a + c * L ^ c + 1) ^ 2 * (L ^ cg) ^ 2 * (1 + (Lf + 4 / ψ)) ^ 4 ≤
      ((|a| + |c| + 1) * L ^ M) ^ 2 * (L ^ cg) ^ 2 * ((3 + 4 / ψ) * L) ^ 4 :=
    mul_le_mul g1 hD4 (by positivity) (by positivity)
  have g3 : (a * L ^ a + c * L ^ c + 1) ^ 2 * (L ^ cg) ^ 2 * (1 + (Lf + 4 / ψ)) ^ 4 *
      (1 + 5 / ψ) ^ 2 ≤
      ((|a| + |c| + 1) * L ^ M) ^ 2 * (L ^ cg) ^ 2 * ((3 + 4 / ψ) * L) ^ 4 * (1 + 5 / ψ) ^ 2 :=
    mul_le_mul_of_nonneg_right g2 (by positivity)
  have g4 : (a * L ^ a + c * L ^ c + 1) ^ 2 * (L ^ cg) ^ 2 * (1 + (Lf + 4 / ψ)) ^ 4 *
      (1 + 5 / ψ) ^ 2 * L ^ 2 ≤
      ((|a| + |c| + 1) * L ^ M) ^ 2 * (L ^ cg) ^ 2 * ((3 + 4 / ψ) * L) ^ 4 *
        (1 + 5 / ψ) ^ 2 * L ^ 2 :=
    mul_le_mul_of_nonneg_right g3 (by positivity)
  have hcollect : ((|a| + |c| + 1) * L ^ M) ^ 2 * (L ^ cg) ^ 2 * ((3 + 4 / ψ) * L) ^ 4 *
      (1 + 5 / ψ) ^ 2 * L ^ 2 =
      ((|a| + |c| + 1) ^ 2 * (3 + 4 / ψ) ^ 4 * (1 + 5 / ψ) ^ 2) * L ^ (2 * M + 2 * cg + 6) := by
    rw [base_exists_cell_numerics_s_for_2_aux_Lpow2 L M cg hL0]; ring
  refine g4.trans ?_
  rw [hcollect, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have hK0 : 0 ≤ L ^ (2 * M + 2 * cg + 6) := Real.rpow_nonneg hL0.le _
  calc (|a| + |c| + 1) ^ 2 * (3 + 4 / ψ) ^ 4 * (1 + 5 / ψ) ^ 2 * L ^ (2 * M + 2 * cg + 6) * 2
      = 2 * ((|a| + |c| + 1) ^ 2 * (3 + 4 / ψ) ^ 4 * (1 + 5 / ψ) ^ 2) * L ^
        (2 * M + 2 * cg + 6) := by ring
    _ ≤ L * L ^ (2 * M + 2 * cg + 6) := mul_le_mul_of_nonneg_right hbig hK0
    _ = L ^ (2 * M + 2 * cg + 6 + 1) := by
      rw [Real.rpow_add hL0 (2 * M + 2 * cg + 6) 1, Real.rpow_one]; ring
    _ ≤ L ^ cd := Real.rpow_le_rpow_of_exponent_le hL hcd'

/-- Velocity census bound: the product of the base velocity budgets is at most `L^(c_v)` once `L` is
large. -/
private theorem base_exists_cell_numerics_s_for_2_aux_censusV (a c cg cv ψ L Lf : ℝ) (hψ : 0 < ψ)
    (hL : 1 ≤ L) (hLf : 2 ≤ Lf)
    (hLfL : 80 * (Lf - 1) ≤ L) (hcv : cg + max (max a c) 0 + 4 ≤ cv)
    (hbig : 4 * ((|a| + |c| + 1) * (3 + 4 / ψ) ^ 2 * (1 + 5 / ψ)) ≤ L) :
    (a * L ^ a + c * L ^ c + 1) * L ^ cg * (1 + (Lf + 4 / ψ)) ^ 2 * (1 + 5 / ψ) * 4 ≤ L ^ cv := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max (max a c) 0 := ⟨_, rfl⟩
  have hcv' : M + cg + 2 + 1 ≤ cv := by rw [hM]; linarith
  have hS := base_exists_cell_numerics_s_for_2_aux_sum a c L hL
  rw [← hM] at hS
  have hS' : a * L ^ a + c * L ^ c + 1 ≤ (|a| + |c| + 1) * L ^ M := (le_abs_self _).trans hS
  obtain ⟨hD0, hD⟩ := base_exists_cell_numerics_s_for_2_aux_window ψ L Lf hψ hL hLf hLfL
  have hD2 : (1 + (Lf + 4 / ψ)) ^ 2 ≤ ((3 + 4 / ψ) * L) ^ 2 := pow_le_pow_left₀ hD0 hD 2
  have g1 : (a * L ^ a + c * L ^ c + 1) * L ^ cg ≤ (|a| + |c| + 1) * L ^ M * L ^ cg :=
    mul_le_mul_of_nonneg_right hS' (by positivity)
  have g2 : (a * L ^ a + c * L ^ c + 1) * L ^ cg * (1 + (Lf + 4 / ψ)) ^ 2 ≤
      (|a| + |c| + 1) * L ^ M * L ^ cg * ((3 + 4 / ψ) * L) ^ 2 :=
    mul_le_mul g1 hD2 (by positivity) (by positivity)
  have g3 : (a * L ^ a + c * L ^ c + 1) * L ^ cg * (1 + (Lf + 4 / ψ)) ^ 2 * (1 + 5 / ψ) ≤
      (|a| + |c| + 1) * L ^ M * L ^ cg * ((3 + 4 / ψ) * L) ^ 2 * (1 + 5 / ψ) :=
    mul_le_mul_of_nonneg_right g2 (by positivity)
  have g4 : (a * L ^ a + c * L ^ c + 1) * L ^ cg * (1 + (Lf + 4 / ψ)) ^ 2 * (1 + 5 / ψ) * 4 ≤
      (|a| + |c| + 1) * L ^ M * L ^ cg * ((3 + 4 / ψ) * L) ^ 2 * (1 + 5 / ψ) * 4 :=
    mul_le_mul_of_nonneg_right g3 (by norm_num)
  have hcollect : (|a| + |c| + 1) * L ^ M * L ^ cg * ((3 + 4 / ψ) * L) ^ 2 * (1 + 5 / ψ) * 4 =
      4 * ((|a| + |c| + 1) * (3 + 4 / ψ) ^ 2 * (1 + 5 / ψ)) * L ^ (M + cg + 2) := by
    rw [base_exists_cell_numerics_s_for_2_aux_Lpow1 L M cg hL0]; ring
  refine g4.trans ?_
  rw [hcollect]
  have hK0 : 0 ≤ L ^ (M + cg + 2) := Real.rpow_nonneg hL0.le _
  calc 4 * ((|a| + |c| + 1) * (3 + 4 / ψ) ^ 2 * (1 + 5 / ψ)) * L ^ (M + cg + 2)
      ≤ L * L ^ (M + cg + 2) := mul_le_mul_of_nonneg_right hbig hK0
    _ = L ^ (M + cg + 2 + 1) := by rw [Real.rpow_add hL0 (M + cg + 2) 1, Real.rpow_one]; ring
    _ ≤ L ^ cv := Real.rpow_le_rpow_of_exponent_le hL hcv'

/-- `N^(-b) X ≤ k` from `X ≤ k N^b`. -/
private theorem base_exists_cell_numerics_s_cyl_6_aux_negpow (N b k X : ℝ) (hN : 0 < N)
    (h : X ≤ k * N ^ b) :
    N ^ (-b) * X ≤ k := by
  rw [Real.rpow_neg hN.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hN b), mul_comm]
  exact h

/-- `2^(-1/2) - 1/3 > 0`. -/
private theorem base_exists_cell_numerics_s_cyl_6_aux_c0 :
    (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1 / 3 := by cega

/-- Numerical cell condition of the base stage: above a frequency threshold the gauges of the first
layer dominate the census and velocity budgets, `N₁ ≥ e`, and `γ*`, `κ_c`, `1/κ_c`, `N₀`, `A₀` and
the recipe constants are below the gauge. -/
theorem base_exists_cell_numerics (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg Cv Cd : ℝ → ℝ) (b : RingBaseParams g) (N₀ A₀ C CX : ℝ) (hC : 1 ≤ C) (hCX : 0 < CX)
    (hCg8 : 8 / (1 / 80) + 4 ≤ Cg (1 / 80))
    (hCd : 2 * Cg (1 / 80) + 2 *
      max (max (CshRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ)
        (NvlCRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ)) 0 + 7 ≤ Cd (1 / 80))
    (hCv : Cg (1 / 80) + max (max (CshRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ)
      (NvlCRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ)) 0 + 4 ≤ Cv (1 / 80)) :
    ∃ Nnum : ℝ, ∀ (p : Tower.BaseParams), p.N0 = N₀ → p.A0 = A₀ → b.kapC * p.A0 = 1e5 →
    Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0 →
    3e4 ≤ p.N0 * g.r₀ → 2 ≤ p.firstFreeLength →
    ∀ (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ),
      T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁ →
    Nnum ≤ T₀.pl.N 1 → 80 * (p.firstFreeLength - 1) ≤ Real.log (T₀.pl.N 1) →
    ∀ (Kc : Layer.S4Const), Kc.CR' = C → Kc.CX = CX → Kc.P = T₀.gaugeL Cg 1 →
    Kc.Tera = T₀.pl.manStart 1 + 4 / T₀.pl.varpiS 0 →
      (NthrRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ ≤ T₀.pl.N 1) ∧
      (NvlNthrRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ ≤ T₀.pl.N 1) ∧
      ((p.N0 + p.A0 + Real.sqrt (b.kapC * p.A0) + b.Gbar0 + g.r₀ + g.r₀⁻¹ + b.ell0⁻¹) ^ 2 ≤
        Real.log (T₀.pl.N 1)) ∧
      (T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1 ≤ min (b.ell0 / 4) (g.R₀ / 2)) ∧
      (T₀.pl.N 1 ^ (-1 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1 ≤ 1) ∧
      (T₀.gaugeL Cd 1 ≤ T₀.pl.N 1 ^ (T₀.betaL 1 / 4)) ∧
      (10 ^ 6 * (1 + T₀.pl.varpiS 0) / T₀.pl.psi0 1 ^ 2 ≤ T₀.pl.N 1 ^ ((1 : ℝ) / 4)) ∧
      ((T₀.pl.P 1).gammaStar * (T₀.pl.P 1).ell ≤ Layer.ell0Ring g (T₀.pl.P 1).gammaStar Kc.CX) ∧
      (b.kapC ≤ Real.log (T₀.pl.N 1)) ∧ ((T₀.pl.psi0 1)⁻¹ ≤ Real.log (T₀.pl.N 1)) ∧
      ((max (CshRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) 0 * Real.log (T₀.pl.N 1) ^
        max (CshRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) 0 +
        max (NvlCRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) 0 * Real.log (T₀.pl.N 1) ^
          max (NvlCRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) 0 + 1) ^ 2 *
        T₀.gaugeL Cg 1 ^ 2 * (1 + (p.firstFreeLength + 4 / T₀.pl.psi0 1)) ^ 4 *
          (1 + 5 / T₀.pl.psi0 1) ^ 2 *
          Real.log (T₀.pl.N 1) ^ 2 ≤ T₀.gaugeL Cd 1 / 2) ∧
      ((max (CshRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) 0 * Real.log (T₀.pl.N 1) ^
        max (CshRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) 0 +
        max (NvlCRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) 0 * Real.log (T₀.pl.N 1) ^
          max (NvlCRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ) 0 + 1) *
        T₀.gaugeL Cg 1 * (1 + (p.firstFreeLength + 4 / T₀.pl.psi0 1)) ^ 2 *
          (1 + 5 / T₀.pl.psi0 1) * 4 ≤
          T₀.gaugeL Cv 1) ∧
      Real.exp 1 ≤ T₀.pl.N 1 ∧ (T₀.pl.P 1).gammaStar ≤ T₀.gaugeL Cg 1 ∧ b.kapC ≤ T₀.gaugeL Cg 1 ∧
      (T₀.gaugeL Cg 1)⁻¹ ≤ b.kapC ∧
      p.N0 ≤ T₀.gaugeL Cg 1 ∧ p.A0 ≤ T₀.gaugeL Cg 1 ∧
      Kc.CR' ≤ T₀.gaugeL Cg 1 ∧ Kc.P ≤ T₀.gaugeL Cg 1 ∧ Kc.Tera ≤ T₀.gaugeL Cg 1 ∧
      Kc.CX ≤ T₀.gaugeL Cg 1 := by
  obtain ⟨ψc, hψc⟩ : ∃ x : ℝ, x = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := ⟨_, rfl⟩
  have hψcpos : 0 < ψc := by cas
  obtain ⟨ϖc, hϖc⟩ : ∃ x : ℝ, x = ψc * Real.sqrt 1e5 := ⟨_, rfl⟩
  have hϖcpos : 0 < ϖc := by rw [hϖc]; exact mul_pos hψcpos (Real.sqrt_pos.2 (by norm_num))
  obtain ⟨γc, hγc⟩ : ∃ x : ℝ, x = 10 / ψc := ⟨_, rfl⟩
  have hγcpos : 0 < γc := by rw [hγc]; exact div_pos (by norm_num) hψcpos
  set a : ℝ := CshRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ
  set c : ℝ := NvlCRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ
  have hcg644 : (644 : ℝ) ≤ Cg (1 / 80) := by linarith
  have hcg1 : (1 : ℝ) ≤ Cg (1 / 80) := by linarith only [hcg644]
  have hcg2 : (2 : ℝ) ≤ Cg (1 / 80) := by linarith only [hcg644]
  have hkap : 0 < b.kapC := by
    unfold RingBaseParams.kapC kappa0; exact div_pos (mul_pos two_pos b.Gbar0_pos)
        (pow_pos g.r₀_pos 3)
  have hm4 : 0 < min (b.ell0 / 4) (g.R₀ / 2) :=
    lt_min (div_pos b.ell0_pos four_pos) (half_pos g.R₀_pos)
  have hK7 : 0 < 10 ^ 6 * (1 + ϖc) / ψc ^ 2 := by positivity
  have hc8 : 0 < max (γc / Layer.ell0Ring g γc CX) 1 := lt_max_of_lt_right one_pos
  obtain ⟨K3, hK3⟩ : ∃ x : ℝ, x =
      (N₀ + A₀ + Real.sqrt (b.kapC * A₀) + b.Gbar0 + g.r₀ + g.r₀⁻¹ + b.ell0⁻¹) ^ 2 := ⟨_, rfl⟩
  have hK3nn : 0 ≤ K3 := by rw [hK3]; exact sq_nonneg _
  obtain ⟨Bc, hBc⟩ : ∃ x : ℝ, x =
      2 * ((|max a 0| + |max c 0| + 1) ^ 2 * (3 + 4 / ψc) ^ 4 * (1 + 5 / ψc) ^ 2) := ⟨_, rfl⟩
  have hBcnn : 0 ≤ Bc := by rw [hBc]; positivity
  obtain ⟨Bv, hBv⟩ : ∃ x : ℝ, x =
      4 * ((|max a 0| + |max c 0| + 1) * (3 + 4 / ψc) ^ 2 * (1 + 5 / ψc)) := ⟨_, rfl⟩
  have hMg : max (max (max a 0) (max c 0)) 0 ≤ max (max a c) 0 :=
    max_le (max_le (max_le ((le_max_left a c).trans (le_max_left _ _)) (le_max_right _ _))
      (max_le ((le_max_right a c).trans (le_max_left _ _)) (le_max_right _ _))) (le_max_right _ _)
  have hCd' : 2 * Cg (1 / 80) + 2 * max (max (max a 0) (max c 0)) 0 + 7 ≤ Cd (1 / 80) := by
    linarith only [hCd, hMg]
  have hCv' : Cg (1 / 80) + max (max (max a 0) (max c 0)) 0 + 4 ≤ Cv (1 / 80) := by
    linarith only [hCv, hMg]
  have hBvnn : 0 ≤ Bv := by rw [hBv]; positivity
  have hkapi : 0 < b.kapC⁻¹ := inv_pos.2 hkap
  have hψi : 0 < ψc⁻¹ := inv_pos.2 hψcpos
  have h4ϖ : 0 < 4 / ϖc := by positivity
  have hN₀a : 0 ≤ |N₀| := abs_nonneg _
  have hA₀a : 0 ≤ |A₀| := abs_nonneg _
  obtain ⟨Klog, hKlog⟩ : ∃ x : ℝ, x = K3 + b.kapC + b.kapC⁻¹ + ψc⁻¹ + Bc + Bv + γc + |N₀| + |A₀| +
      C + CX + 4 / ϖc + 2 :=
    ⟨_, rfl⟩
  have E1 := Filter.eventually_ge_atTop (NthrRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ)
  have E2 := Filter.eventually_ge_atTop (NvlNthrRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ)
  have E3 := Filter.eventually_ge_atTop (Real.exp 1)
  have E4 : ∀ᶠ N : ℝ in Filter.atTop, Klog ≤ Real.log N :=
    Real.tendsto_log_atTop.eventually_ge_atTop Klog
  have E5 := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux (Cd (1 / 80)) (2 - 2 * (1 / 80))
      (min (b.ell0 / 4) (g.R₀ / 2))⁻¹
    (by norm_num) (inv_pos.2 hm4)
  have E6 := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux (Cd (1 / 80))
      (1 - 2 * (1 / 80)) 1
      (by norm_num) one_pos
  have E7 := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux (Cd (1 / 80)) ((1 / 80) / 4) 1
      (by norm_num) one_pos
  have E8 := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux 0 ((1 : ℝ) / 4)
      (10 ^ 6 * (1 + ϖc) / ψc ^ 2) (by norm_num) hK7
  have E9 := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux 0 (2 * (1 / 80))
      (max (γc / Layer.ell0Ring g γc CX) 1) (by norm_num) hc8
  obtain ⟨Nnum, hNnum⟩ := Filter.eventually_atTop.1
    (E1.and (E2.and (E3.and (E4.and (E5.and (E6.and (E7.and (E8.and E9))))))))
  refine ⟨Nnum, ?_⟩
  intro p hpN hpA hnorm _ _ hLf2 T₀ Λ₁ hT₀ hNN hLfL Kc hCR hCXK hKP hKT
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hNnum _ hNN
  set N : ℝ := T₀.pl.N 1 with hNdef
  set L : ℝ := Real.log N with hLdef
  have hN0 : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) e3
  have hL1 : 1 ≤ L := by rw [hLdef, Real.le_log_iff_exp_le hN0]; exact e3
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
  rw [Real.rpow_zero, mul_one] at e8 e9
  have hβ1 : (T₀.pl.P 1).β = 1 / 80 := hT₀.beta1
  have hβL : T₀.betaL 1 = 1 / 80 := hT₀.beta1
  have hNP : N = (T₀.pl.P 1).N := by simp [hNdef, Tower.TowerData.N]
  have hG : ∀ Cf : ℝ → ℝ, T₀.gaugeL Cf 1 = L ^ (Cf (1 / 80)) := by
    intro Cf; simp only [TowerData.gaugeL, Layer.LayerParams.gauge, hβ1, ← hNP, hLdef]
  obtain ⟨hψ, hϖ, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T₀ hT₀.baseOK
  have hψ' : T₀.pl.psi0 1 = ψc := by rw [hψc]; exact hψ
  have hϖ' : T₀.pl.varpiS 0 = ϖc := by rw [hϖc, hψc]; exact hϖ
  have hms : T₀.pl.manStart 1 = p.firstFreeLength / Real.sqrt 1e5 := by rw [hT₀.manStart, hnorm]
  have hγ : (T₀.pl.P 1).gammaStar = γc := by
    rw [hγc]; unfold Layer.LayerParams.gammaStar; rw [show (T₀.pl.P 1).psi0 =
        T₀.pl.psi0 1 from rfl, hψ']
  have hell : (T₀.pl.P 1).ell = N ^ (-(2 * (1 / 80 : ℝ))) := by
    unfold Layer.LayerParams.ell; rw [hβ1, ← hNP]
  have hKL : K3 + b.kapC + b.kapC⁻¹ + ψc⁻¹ + Bc + Bv + γc + |N₀| + |A₀| + C + CX + 4 / ϖc + 2 ≤
      L := hKlog ▸ e4
  have l3 : K3 ≤ L := by
    linarith only [hKL, hK3nn, hkap, hkapi, hψi, hBcnn, hBvnn, hγcpos, hN₀a, hA₀a, hC, hCX, h4ϖ]
  have l9 : b.kapC ≤ L := by
    linarith only [hKL, hK3nn, hkap, hkapi, hψi, hBcnn, hBvnn, hγcpos, hN₀a, hA₀a, hC, hCX, h4ϖ]
  have l16 : b.kapC⁻¹ ≤ L := by
    linarith only [hKL, hK3nn, hkap, hkapi, hψi, hBcnn, hBvnn, hγcpos, hN₀a, hA₀a, hC, hCX, h4ϖ]
  have l10 : ψc⁻¹ ≤ L := by
    linarith only [hKL, hK3nn, hkap, hkapi, hψi, hBcnn, hBvnn, hγcpos, hN₀a, hA₀a, hC, hCX, h4ϖ]
  have lBc : Bc ≤ L := by
    linarith only [hKL, hK3nn, hkap, hkapi, hψi, hBcnn, hBvnn, hγcpos, hN₀a, hA₀a, hC, hCX, h4ϖ]
  have lBv : Bv ≤ L := by
    linarith only [hKL, hK3nn, hkap, hkapi, hψi, hBcnn, hBvnn, hγcpos, hN₀a, hA₀a, hC, hCX, h4ϖ]
  have lγ : γc ≤ L := by
    linarith only [hKL, hK3nn, hkap, hkapi, hψi, hBcnn, hBvnn, hγcpos, hN₀a, hA₀a, hC, hCX, h4ϖ]
  have lN₀ : N₀ ≤ L := by
    linarith only [hKL, hK3nn, hkap, hkapi, hψi, hBcnn, hBvnn, hγcpos, hN₀a, hA₀a, hC,
        hCX, h4ϖ, le_abs_self N₀]
  have lA₀ : A₀ ≤ L := by
    linarith only [hKL, hK3nn, hkap, hkapi, hψi, hBcnn, hBvnn, hγcpos, hN₀a, hA₀a, hC,
        hCX, h4ϖ, le_abs_self A₀]
  have lC : C ≤ L := by
    linarith only [hKL, hK3nn, hkap, hkapi, hψi, hBcnn, hBvnn, hγcpos, hN₀a, hA₀a, hC, hCX, h4ϖ]
  have lCX : CX ≤ L := by
    linarith only [hKL, hK3nn, hkap, hkapi, hψi, hBcnn, hBvnn, hγcpos, hN₀a, hA₀a, hC, hCX, h4ϖ]
  have l4ϖ : 4 / ϖc ≤ L := by
    linarith only [hKL, hK3nn, hkap, hkapi, hψi, hBcnn, hBvnn, hγcpos, hN₀a, hA₀a, hC, hCX, h4ϖ]
  have l2 : 2 ≤ L := by
    linarith only [hKL, hK3nn, hkap, hkapi, hψi, hBcnn, hBvnn, hγcpos, hN₀a, hA₀a, hC, hCX, h4ϖ]
  have hLcg : L ≤ L ^ (Cg (1 / 80)) := by
    conv_lhs => rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le hL1 hcg1
  have hL2cg : L * L ≤ L ^ (Cg (1 / 80)) := by
    rw [← pow_two, ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hL1 hcg2
  have c3 : (p.N0 + p.A0 + Real.sqrt (b.kapC * p.A0) + b.Gbar0 + g.r₀ + g.r₀⁻¹ + b.ell0⁻¹) ^
      2 ≤ L := by
    grind
  have c4 : N ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1 ≤ min (b.ell0 / 4) (g.R₀ / 2) := by
    rw [hβL, hG, show (-2 + 2 * (1 / 80 : ℝ)) = -(2 - 2 * (1 / 80)) by ring]
    exact base_exists_cell_numerics_s_cyl_6_aux_negpow N _ _ _ hN0 ((inv_mul_le_iff₀ hm4).1 e5)
  have c5 : N ^ (-1 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1 ≤ 1 := by
    rw [hβL, hG, show (-1 + 2 * (1 / 80 : ℝ)) = -(1 - 2 * (1 / 80)) by ring]
    exact base_exists_cell_numerics_s_cyl_6_aux_negpow N _ 1 _ hN0
        (by rw [one_mul] at e6 ⊢; exact e6)
  have c6 : T₀.gaugeL Cd 1 ≤ N ^ (T₀.betaL 1 / 4) := by grind
  have c7 : 10 ^ 6 * (1 + T₀.pl.varpiS 0) / T₀.pl.psi0 1 ^ 2 ≤ N ^ ((1 : ℝ) / 4) := by grind
  have c8 : (T₀.pl.P 1).gammaStar * (T₀.pl.P 1).ell ≤
      Layer.ell0Ring g (T₀.pl.P 1).gammaStar Kc.CX := by
    rw [hγ, hell, hCXK]
    have hCXpos : 0 < CX := by rw [← hCXK]; exact Kc.CX_pos
    have hℓpos : 0 < Layer.ell0Ring g γc CX := by
      unfold Layer.ell0Ring
      exact lt_min one_pos (lt_min (half_pos g.R₀_pos)
          (div_pos base_exists_cell_numerics_s_cyl_6_aux_c0 hCXpos))
    have h8 : γc / Layer.ell0Ring g γc CX ≤ N ^ (2 * (1 / 80 : ℝ)) := (le_max_left _ _).trans e9
    rw [div_le_iff₀ hℓpos] at h8
    rw [Real.rpow_neg hN0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hN0 _),
        mul_comm (Layer.ell0Ring g γc CX)]
    exact h8
  have c10 : (T₀.pl.psi0 1)⁻¹ ≤ L := by rw [hψ']; exact l10
  have c11 : (max a 0 * L ^ max a 0 + max c 0 * L ^ max c 0 + 1) ^ 2 * T₀.gaugeL Cg 1 ^ 2 *
      (1 + (p.firstFreeLength + 4 / T₀.pl.psi0 1)) ^ 4 *
      (1 + 5 / T₀.pl.psi0 1) ^ 2 * L ^ 2 ≤ T₀.gaugeL Cd 1 / 2 := by
    rw [hG, hG, hψ']
    exact base_exists_cell_numerics_s_for_2_aux_census (max a 0) (max c 0) (Cg (1 / 80))
        (Cd (1 / 80)) ψc L p.firstFreeLength hψcpos hL1
      hLf2 hLfL hCd' (by rw [← hBc]; exact lBc)
  have c12 : (max a 0 * L ^ max a 0 + max c 0 * L ^ max c 0 + 1) * T₀.gaugeL Cg 1 *
      (1 + (p.firstFreeLength + 4 / T₀.pl.psi0 1)) ^ 2 *
      (1 + 5 / T₀.pl.psi0 1) * 4 ≤ T₀.gaugeL Cv 1 := by
    rw [hG, hG, hψ']
    exact base_exists_cell_numerics_s_for_2_aux_censusV (max a 0) (max c 0) (Cg (1 / 80))
        (Cv (1 / 80)) ψc L p.firstFreeLength hψcpos hL1
      hLf2 hLfL hCv' (by rw [← hBv]; exact lBv)
  have c14 : (T₀.pl.P 1).gammaStar ≤ T₀.gaugeL Cg 1 := by rw [hγ, hG]; exact lγ.trans hLcg
  have c15 : b.kapC ≤ T₀.gaugeL Cg 1 := by rw [hG]; exact l9.trans hLcg
  have c16 : (T₀.gaugeL Cg 1)⁻¹ ≤ b.kapC := by
    rw [hG]; exact inv_le_of_inv_le₀ hkap (l16.trans hLcg)
  have c17 : p.N0 ≤ T₀.gaugeL Cg 1 := by rw [hpN, hG]; exact lN₀.trans hLcg
  have c18 : p.A0 ≤ T₀.gaugeL Cg 1 := by rw [hpA, hG]; exact lA₀.trans hLcg
  have c19 : Kc.CR' ≤ T₀.gaugeL Cg 1 := by rw [hCR, hG]; exact lC.trans hLcg
  have c20 : Kc.P ≤ T₀.gaugeL Cg 1 := hKP.le
  have c21 : Kc.Tera ≤ T₀.gaugeL Cg 1 := by
    rw [hKT, hms, hϖ', hG]
    have hs1 : 1 ≤ Real.sqrt 1e5 := Real.one_le_sqrt.2 (by norm_num)
    have hLf0 : 0 ≤ p.firstFreeLength := zero_le_two.trans hLf2
    have h1 : p.firstFreeLength / Real.sqrt 1e5 ≤ p.firstFreeLength := div_le_self hLf0 hs1
    have h2 : p.firstFreeLength ≤ L := by linarith only [hLfL, l2]
    have h3a : p.firstFreeLength / Real.sqrt 1e5 + 4 / ϖc ≤ 2 * L := by linarith only [h1, h2, l4ϖ]
    have h3 : p.firstFreeLength / Real.sqrt 1e5 + 4 / ϖc ≤ L * L :=
      h3a.trans (mul_le_mul_of_nonneg_right l2 hL0.le)
    exact h3.trans hL2cg
  have c22 : Kc.CX ≤ T₀.gaugeL Cg 1 := by rw [hCXK, hG]; exact lCX.trans hLcg
  exact ⟨e1, e2, c3, c4, c5, c6, c7, c8, l9, c10, c11, c12, e3, c14, c15, c16, c17,
      c18, c19, c20, c21, c22⟩

/-- Derivative at 0 of `A sin(N₀(⟪ξ, z⟫ + c))`: `A N₀ cos(N₀ c) ⟪ξ, ·⟫`. -/
private theorem base_exists_cell_G_s_pot_0_aux_sin_front (ξ : R2) (A N0 c : ℝ) :
    HasFDerivAt (fun z : R2 ↦ A * Real.sin (N0 * (inner ℝ ξ z + c)))
      ((A * (N0 * Real.cos (N0 * c))) • innerSL ℝ ξ) 0 := by
  have h1 : HasFDerivAt (fun z : R2 ↦ inner ℝ ξ z + c) (innerSL ℝ ξ) 0 := by
    simpa using ((innerSL ℝ ξ).hasFDerivAt (x := (0 : R2))).add_const c
  have h2 := ((h1.const_mul N0).sin).const_mul A
  refine h2.congr_fderiv ?_
  rw [inner_zero_right, zero_add, smul_smul, smul_smul]
  congr 1
  ring

/-- With the centre within `ℓ₀/4`, the planar swirl gradient beneath layer 1 is
`Θ₀ N₀ cos(N₀ basePhaseOff) ξ₀`. -/
private theorem base_exists_cell_G_s_pot_0_aux_site {g : RingGeom} {κc : ℝ}
    {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (T' : TowerData g κc Pr) (hB' : T'.BaseOKRing Cg b) (u : ℝ) (hu0 : 0 ≤ u)
    (hxc : ‖T'.xc u‖ ≤ b.ell0 / 4) :
    T'.pl.Glt 1 u =
      (T'.pl.base.Theta0 * (T'.pl.base.N0 * Real.cos (T'.pl.base.N0 * T'.basePhaseOff u))) •
      T'.pl.xiN 0 u := by
  have hTh : (T'.pl.bg 1 u).Th u = fun x ↦ T'.pl.θL 0 u x := by
    funext x
    simp only [Tower.TowerData.bg, min_self, Tower.TowerData.Thlt, Finset.range_one,
        Finset.sum_singleton]
  obtain ⟨hθ, -, -⟩ := hB'.layer0 u hu0
  have hθ1 : ∀ᶠ x in 𝓝 (0 : R2), T'.pl.θL 0 u x =
      T'.pl.base.Theta0 * Real.sin
      (T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 u) x + T'.basePhaseOff u)) := by
    have hρpos : 0 < b.ell0 / 4 := by linarith [b.ell0_pos]
    filter_upwards [Metric.ball_mem_nhds (0 : R2) hρpos] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h := hθ (T'.xc u + x)
    simp only [add_sub_cancel_left] at h
    rw [h]
    have hF : Pr.f (b.ell0⁻¹ • (T'.xc u + x)) = 1 := by
      apply Pr.hf.eq_one
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr b.ell0_pos)]
      rw [inv_mul_le_iff₀ b.ell0_pos]
      have : ‖T'.xc u + x‖ ≤ ‖T'.xc u‖ + ‖x‖ := norm_add_le _ _
      linarith
    rw [hF, mul_one]
  have hsin := base_exists_cell_G_s_pot_0_aux_sin_front (T'.pl.xiN 0 u) T'.pl.base.Theta0
      T'.pl.base.N0 (T'.basePhaseOff u)
  have hθd : HasFDerivAt (fun x : R2 ↦ T'.pl.θL 0 u x)
      ((T'.pl.base.Theta0 * (T'.pl.base.N0 * Real.cos (T'.pl.base.N0 * T'.basePhaseOff u))) •
        innerSL ℝ (T'.pl.xiN 0 u)) 0 :=
    hsin.congr_of_eventuallyEq hθ1
  unfold Tower.TowerData.Glt Layer.Background.G
  have hpd : ∀ i : Fin 2, pd i ((T'.pl.bg 1 u).Th u) 0 =
      (T'.pl.base.Theta0 * (T'.pl.base.N0 * Real.cos (T'.pl.base.N0 * T'.basePhaseOff u))) *
        T'.pl.xiN 0 u i := by
    intro i
    change fderiv ℝ ((T'.pl.bg 1 u).Th u) 0 (e i) = _
    rw [hTh, hθd.fderiv]
    simp [innerSL_apply_apply, e, EuclideanSpace.inner_single_right]
  rw [hpd 0, hpd 1]
  have hvec : ∀ v : R2, (v 0) • e 0 + (v 1) • e 1 = v := fun v ↦ by ext i; fin_cases i <;> simp [e]
  calc (T'.pl.base.Theta0 *
        (T'.pl.base.N0 * Real.cos (T'.pl.base.N0 * T'.basePhaseOff u)) * T'.pl.xiN 0 u 0) • e 0 +
        (T'.pl.base.Theta0 * (T'.pl.base.N0 * Real.cos (T'.pl.base.N0 * T'.basePhaseOff u)) *
          T'.pl.xiN 0 u 1) • e 1
      = (T'.pl.base.Theta0 * (T'.pl.base.N0 * Real.cos (T'.pl.base.N0 * T'.basePhaseOff u))) •
        ((T'.pl.xiN 0 u 0) • e 0 + (T'.pl.xiN 0 u 1) • e 1) := by
        rw [smul_add, smul_smul, smul_smul]
    _ = (T'.pl.base.Theta0 * (T'.pl.base.N0 * Real.cos (T'.pl.base.N0 * T'.basePhaseOff u))) •
        T'.pl.xiN 0 u := by rw [hvec]

/-- Swirl gradient cell of the base run: on a base run with the run facts, the planar swirl gradient
beneath layer 1 is `-A₀ cos(N₀ basePhaseOff) e₂(ψ)`. -/
theorem base_exists_cell_G (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (T₀ : TowerData g b.kapC Pr)
    (μδ ρ κδ Kφ : ℝ) :
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ Kφ →
      ∀ u ∈ Icc 0 t₁,
        T'.pl.Glt 1 u = -(T'.pl.base.A0 * Real.cos (T'.pl.base.N0 * T'.basePhaseOff u)) •
          frameE2 (T'.pl.ψ u) := by
  intro T' c t₁ hF u hu
  have hB' := hF.pre.baseOK
  obtain ⟨-, hxc, -⟩ := hF.pre.conf u hu
  have hρℓ : ρ ≤ b.ell0 / 4 := hF.pre.core.trans (min_le_left _ _)
  have hG := base_exists_cell_G_s_pot_0_aux_site Cg b T' hB' u hu.1 (hxc.trans hρℓ)
  have hξ : T'.pl.xiN 0 u = frameE2 (T'.pl.ψ u) := by simp [Tower.TowerData.xiN]
  have hΘN : T'.pl.base.Theta0 * T'.pl.base.N0 = -T'.pl.base.A0 := by
    unfold Tower.BaseParams.Theta0; field_simp [T'.pl.base.N0_pos.ne']
  rw [hG, hξ, ← mul_assoc, hΘN, neg_mul]

/-- Next rate cell of the base run: with the amplitude window, the next rate of every kinematic
recipe of layer 1 at `t₁` is at most `N₁^(β/2) P₁`. -/
theorem base_exists_cell_sigw1 (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg Cr : ℝ → ℝ) (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (hL : 2 ≤ p.firstFreeLength) (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (hCr8 : 8 / (1 / 80) + 4 ≤ Cr (1 / 80))
    (hLΛ : 80 * (p.firstFreeLength - 1) ≤ Real.log (T₀.pl.N 1))
    (hκL : b.kapC ≤ Real.log (T₀.pl.N 1))
    (μδ ρ κδ Kφ : ℝ) :
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ Kφ →
      (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
        32 * (T'.pl.P 1).thetaPark) →
      ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 t₁)), T'.IsKinOnRing 1 t₁ R →
      Layer.sigmaNext b.kapC Pr (T'.pl.P 1) R (T'.pl.N 0) t₁ ≤
        T'.pl.N 1 ^ ((T'.pl.P 1).β / 2) * T'.gaugeL Cr 1 := by
  intro T' c t₁ hF hAmp R hKin
  have P := hF.pre
  have hrun := P.run
  have hB' := P.baseOK
  have hB₀ := hT₀.baseOK
  have hbase' : T'.pl.base = T₀.pl.base := hrun.1.pl.base
  have hP : T'.pl.P 1 = T₀.pl.P 1 := by
    have h1 : (T'.pl.P 1).β = (T₀.pl.P 1).β := by rw [hB'.beta1, hB₀.beta1]
    have h2 : (T'.pl.P 1).Λ = (T₀.pl.P 1).Λ := hrun.2.2.2.2.2.2.1
    have h3 : (T'.pl.P 1).steer = (T₀.pl.P 1).steer := by rw [hB'.steer1, hB₀.steer1]
    have h4 : (T'.pl.P 1).aPrev = (T₀.pl.P 1).aPrev := by rw [hB'.units1, hB₀.units1, hbase']
    rcases hq : T'.pl.P 1 with ⟨β1, Λ1, s1, a1, p1, p2, p3⟩
    rcases hq0 : T₀.pl.P 1 with ⟨β0, Λ0, s0, a0, q1, q2, q3⟩
    rw [hq, hq0] at h1 h2 h3 h4
    simp only at h1 h2 h3 h4
    subst h1; subst h2; subst h3; subst h4; rfl
  have hN1 : T'.pl.N 1 = T₀.pl.N 1 := by simp only [Tower.TowerData.N, one_ne_zero, ite_false, hP]
  have hNP : (T'.pl.P 1).N = T'.pl.N 1 := by simp [Tower.TowerData.N]
  have hNpos : 0 < (T'.pl.P 1).N := (T'.pl.P 1).N_pos
  have hβ : (T'.pl.P 1).β = 1 / 80 := hB'.beta1
  set ℓN := Real.log (T'.pl.N 1) with hLdef
  have hL80 : 80 ≤ ℓN := by rw [hLdef, hN1]; linarith
  have hL1 : 1 ≤ ℓN := by linarith
  have hκL' : b.kapC ≤ ℓN := by rw [hLdef, hN1]; exact hκL
  have hG : T'.gaugeL Cr 1 = ℓN ^ Cr (T'.pl.P 1).β := by rfl
  have hCr3 : 3 ≤ Cr (T'.pl.P 1).β := by grind
  have hG3 : ℓN ^ (3 : ℕ) ≤ T'.gaugeL Cr 1 := by
    rw [hG, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by exact_mod_cast hCr3)
  have hG0 : 0 ≤ T'.gaugeL Cr 1 := le_trans (by positivity) hG3
  have hψ : T'.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 Layer.LayerParams.psi0; rw [hB'.steer1,
        hB'.units1, hB'.normalisation]
  have hψpos : 0 < T'.pl.psi0 1 := P.psi0_pos
  have hψlo : (0.0063 : ℝ) ≤ T'.pl.psi0 1 := by
    rw [hψ]
    have hs2 : Real.sqrt 2 ≤ 3 / 2 := by cega
    have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hc : (0.3 : ℝ) ≤ 0.45 / Real.sqrt 2 := by rw [le_div_iff₀ hs0]; nlinarith
    have h47 : (1e5 : ℝ) ^ (1 / 3 : ℝ) ≤ 47 := by cega
    have hrpos : 0 < (1e5 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hinv : (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) = ((1e5 : ℝ) ^ (1 / 3 : ℝ))⁻¹ :=
      Real.rpow_neg (by norm_num) _
    rw [hinv]
    have h47' : (1 / 47 : ℝ) ≤ ((1e5 : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
      rw [one_div]; exact inv_anti₀ hrpos h47
    calc (0.0063 : ℝ) ≤ 0.3 * (1 / 47) := by norm_num
      _ ≤ 0.45 / Real.sqrt 2 * ((1e5 : ℝ) ^ (1 / 3 : ℝ))⁻¹ :=
        mul_le_mul hc h47' (by norm_num) (by positivity)
  have h8ψ : 8 / T'.pl.psi0 1 ≤ 1300 := by
    rw [div_le_iff₀ hψpos]; nlinarith
  have htIn : T'.pl.tIn 1 = 0 := by change T'.pl.t 0 = 0; exact hB'.t_zero
  have ht0 : 0 ≤ t₁ := le_trans hT₀.manStart_pos.le P.manStart_le
  have ht : t₁ ∈ Icc (T'.pl.tIn 1) t₁ := ⟨by rw [htIn]; exact ht0, le_rfl⟩
  obtain ⟨hg0T, hgT⟩ := hAmp t₁ ⟨ht0, le_rfl⟩
  have hgr : T'.pl.growth 1 t₁ = R.growth t₁ := (K0h_growth_eq T' 1 t₁ R hKin t₁ ht).1
  have hg0 : 0 ≤ Layer.NodeRecipeKin.growth R t₁ := by rw [← hgr]; exact hg0T
  have hg : Layer.NodeRecipeKin.growth R t₁ * (T'.pl.P 1).thetaSeed ≤
      32 * (T'.pl.P 1).thetaPark := by
    rw [← hgr]; exact hgT
  have hθp : 0 < (T'.pl.P 1).thetaPark := (T'.pl.P 1).thetaPark_pos
  have hseed : 0 < (T'.pl.P 1).thetaSeed := (T'.pl.P 1).thetaSeed_pos
  obtain ⟨hw0, hw1⟩ := ramp_mem_Icc Pr (T'.nbg 1 t₁).toBackground (T'.pl.N 0) t₁
  have hΘ : |Layer.NodeRecipeKin.Theta R (Layer.ramp Pr (T'.nbg 1 t₁) (T'.pl.N 0))
      (T'.pl.P 1).thetaSeed t₁| ≤
      32 * (T'.pl.P 1).thetaPark := by
    change |Layer.ramp Pr (T'.nbg 1 t₁) (T'.pl.N 0) t₁ * (T'.pl.P 1).thetaSeed *
        Layer.NodeRecipeKin.growth R t₁| ≤ _
    have : 0 ≤ Layer.ramp Pr (T'.nbg 1 t₁) (T'.pl.N 0) t₁ := hw0
    rw [abs_of_nonneg (by positivity)]
    calc Layer.ramp Pr (T'.nbg 1 t₁) (T'.pl.N 0) t₁ * (T'.pl.P 1).thetaSeed *
          Layer.NodeRecipeKin.growth R t₁
        ≤ 1 * ((T'.pl.P 1).thetaSeed * Layer.NodeRecipeKin.growth R t₁) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hw1 (by positivity)
      _ ≤ 32 * (T'.pl.P 1).thetaPark := by rw [one_mul, mul_comm]; exact hg
  have hξ : ‖R.xiN t₁‖ ≤ 8 / T'.pl.psi0 1 := by
    rw [← hKin.xiN_eq t₁ ht]; exact (hF.stretch t₁ ⟨ht0, le_rfl⟩).2
  have hθN : (T'.pl.P 1).thetaPark * (T'.pl.P 1).N = (T'.pl.P 1).N ^ (T'.pl.P 1).β := by
    unfold Layer.LayerParams.thetaPark; rw [← Real.rpow_add_one hNpos.ne']; congr 1; ring
  have hNβ : 0 ≤ (T'.pl.P 1).N ^ (T'.pl.P 1).β := Real.rpow_nonneg hNpos.le _
  have hAbd : Layer.NodeRecipeKin.Agrad R (T'.pl.P 1).N (Layer.ramp Pr (T'.nbg 1 t₁) (T'.pl.N 0))
      (T'.pl.P 1).thetaSeed t₁ ≤
      41600 * (T'.pl.P 1).N ^ (T'.pl.P 1).β := by
    have h1 : Layer.NodeRecipeKin.Agrad R (T'.pl.P 1).N (Layer.ramp Pr (T'.nbg 1 t₁) (T'.pl.N 0))
        (T'.pl.P 1).thetaSeed t₁ ≤
        32 * (T'.pl.P 1).thetaPark * ((T'.pl.P 1).N * (8 / T'.pl.psi0 1)) := by
      change |Layer.NodeRecipeKin.Theta R _ _ t₁| * ‖(T'.pl.P 1).N • R.xiN t₁‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg hNpos.le]
      exact mul_le_mul hΘ (mul_le_mul_of_nonneg_left hξ hNpos.le) (by positivity) (by positivity)
    calc Layer.NodeRecipeKin.Agrad R (T'.pl.P 1).N (Layer.ramp Pr (T'.nbg 1 t₁) (T'.pl.N 0))
          (T'.pl.P 1).thetaSeed t₁
        ≤ 32 * (T'.pl.P 1).thetaPark * ((T'.pl.P 1).N * (8 / T'.pl.psi0 1)) := h1
      _ = 32 * ((T'.pl.P 1).thetaPark * (T'.pl.P 1).N) * (8 / T'.pl.psi0 1) := by ring
      _ = 32 * (T'.pl.P 1).N ^ (T'.pl.P 1).β * (8 / T'.pl.psi0 1) := by rw [hθN]
      _ ≤ 32 * (T'.pl.P 1).N ^ (T'.pl.P 1).β * 1300 := mul_le_mul_of_nonneg_left h8ψ (by positivity)
      _ = 41600 * (T'.pl.P 1).N ^ (T'.pl.P 1).β := by ring
  have hA0 : 0 ≤ Layer.NodeRecipeKin.Agrad R (T'.pl.P 1).N (Layer.ramp Pr (T'.nbg 1 t₁) (T'.pl.N 0))
      (T'.pl.P 1).thetaSeed t₁ := by
    unfold Layer.NodeRecipeKin.Agrad; positivity
  have hL5 : (41600 : ℝ) ≤ ℓN ^ (5 : ℕ) :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL80 5)
  have hG2 : ℓN ^ (6 : ℕ) ≤ T'.gaugeL Cr 1 ^ 2 := by
    rw [show ℓN ^ (6 : ℕ) = (ℓN ^ (3 : ℕ)) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hG3 2
  have hκA : b.kapC * Layer.NodeRecipeKin.Agrad R (T'.pl.P 1).N
      (Layer.ramp Pr (T'.nbg 1 t₁) (T'.pl.N 0)) (T'.pl.P 1).thetaSeed t₁ ≤
      (T'.pl.N 1 ^ ((T'.pl.P 1).β / 2) * T'.gaugeL Cr 1) ^ 2 := by
    have e2 : (T'.pl.N 1 ^ ((T'.pl.P 1).β / 2)) ^ 2 = (T'.pl.P 1).N ^ (T'.pl.P 1).β := by cas
    rw [mul_pow, e2]
    rcases le_or_gt b.kapC 0 with hk | _
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hk hA0) (by positivity)
    calc b.kapC * Layer.NodeRecipeKin.Agrad R (T'.pl.P 1).N (Layer.ramp Pr
        (T'.nbg 1 t₁) (T'.pl.N 0))
          (T'.pl.P 1).thetaSeed t₁
        ≤ ℓN * (41600 * (T'.pl.P 1).N ^ (T'.pl.P 1).β) := mul_le_mul hκL' hAbd hA0 (by linarith)
      _ = (41600 * ℓN) * (T'.pl.P 1).N ^ (T'.pl.P 1).β := by ring
      _ ≤ (ℓN ^ (5 : ℕ) * ℓN) * (T'.pl.P 1).N ^ (T'.pl.P 1).β :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL5 (by linarith)) hNβ
      _ = ℓN ^ (6 : ℕ) * (T'.pl.P 1).N ^ (T'.pl.P 1).β := by ring
      _ ≤ T'.gaugeL Cr 1 ^ 2 * (T'.pl.P 1).N ^ (T'.pl.P 1).β := mul_le_mul_of_nonneg_right hG2 hNβ
      _ = (T'.pl.P 1).N ^ (T'.pl.P 1).β * T'.gaugeL Cr 1 ^ 2 := by ring
  unfold Layer.sigmaNext
  calc Real.sqrt (b.kapC * Layer.NodeRecipeKin.Agrad R (T'.pl.P 1).N
      (Layer.ramp Pr (T'.nbg 1 t₁) (T'.pl.N 0)) (T'.pl.P 1).thetaSeed t₁)
      ≤ Real.sqrt ((T'.pl.N 1 ^ ((T'.pl.P 1).β / 2) * T'.gaugeL Cr 1) ^ 2) := Real.sqrt_le_sqrt hκA
    _ = T'.pl.N 1 ^ ((T'.pl.P 1).β / 2) * T'.gaugeL Cr 1 :=
      Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hNpos.le _) hG0)

/-- `2 L^a ≤ L^c` for `L ≥ 2` and `a + 1 ≤ c`. -/
private theorem base_exists_cell_u0site_s_tr_5_aux_room (L a c : ℝ) (hL : 2 ≤ L) (hac : a + 1 ≤ c) :
    2 * L ^ a ≤ L ^ c := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have h1 : L ^ (a + 1) ≤ L ^ c := Real.rpow_le_rpow_of_exponent_le hL1 hac
  have h2 : L ^ (a + 1) = L ^ a * L := by rw [Real.rpow_add hL0, Real.rpow_one]
  have h3 : 2 * L ^ a ≤ L ^ a * L := by nlinarith [Real.rpow_nonneg hL0.le a]
  linarith

/-- With `β₁ = 1/80` the gauge of layer 1 is `(log N₁)^(C(1/80))`. -/
private theorem base_exists_cell_Lnode0d_s_ba_2_aux_gauge {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr)
    (hβ1 : (T'.pl.P 1).β = 1 / 80) (C : ℝ → ℝ) :
      T'.gaugeL C 1 = Real.log (T'.pl.N 1) ^ C (1 / 80) := by
  have hNP : (T'.pl.P 1).N = T'.pl.N 1 := by simp [Tower.TowerData.N]
  unfold TowerData.gaugeL Layer.LayerParams.gauge
  rw [hβ1, hNP]

/-- `Lnode0` on `[0, t₁]` restricts to every shorter interval. -/
private theorem base_exists_cell_Lnode0d_s_ba_2_aux_restrict {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr)
    (C : ℝ → ℝ) {t₁ : ℝ} (hL : T'.Lnode0 C 0 t₁) : ∀ s ∈ Icc 0 t₁, T'.Lnode0 C 0 s := fun _ hs ↦
  ⟨fun u hu ↦ hL.vel u ⟨hu.1, hu.2.trans hs.2⟩, fun u hu h1 ↦ hL.sep u ⟨hu.1, hu.2.trans hs.2⟩ h1,
    fun u hu ↦ hL.dist u ⟨hu.1, hu.2.trans hs.2⟩⟩

/-- Base node cell: above a threshold, on a base run with the run facts, the centre speed bound and
`ρ ≤ N₁^(-2+2β₁) P₁`, the base node satisfies `Lnode0` on every `[0, s]`. -/
theorem base_exists_cell_Lnode0d (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (Cg Cx Cv Cd : ℝ → ℝ) (hCvCd : ∀ β : ℝ, Cv β ≤ Cd β)
    (hfloor : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 4 * Cv β + 3 * |Cv β| + 8 ≤ Cd β)
    (hCdX1 : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cd β + 1 ≤ Cx β)
    (b : RingBaseParams g) :
    ∃ thr : ℝ, ∀ (p : Tower.BaseParams), b.kapC * p.A0 = 1e5 →
    Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0 →
    3e4 ≤ p.N0 * g.r₀ → 2 ≤ p.firstFreeLength →
    ∀ (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ),
      T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁ →
    ∀ (μδ ρ κδ Kφ : ℝ),
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ Kφ →
      thr ≤ T'.pl.N 1 → t₁ ≤ Real.log (T'.pl.N 1) →
      T'.gaugeL Cx 1 ≤ T'.pl.N 1 ^ ((T'.pl.P 1).β / 4) → T'.pl.base.N0 ^ 2 ≤ T'.pl.N 1 →
      (∀ u ∈ Icc 0 t₁, ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cv 1 ^ 2) →
      ρ ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cd 1 →
      ∀ s ∈ Icc 0 t₁, T'.Lnode0 Cx 0 s := by
  have hfloorX : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 4 * Cv β + 3 * |Cv β| + 8 ≤ Cx β :=
    fun β h0 h1 ↦ by linarith [hfloor β h0 h1, hCdX1 β h0 h1]
  obtain ⟨thr, hthr⟩ := row11_Lnode0_speed_ring g b.kapC Pr b η hη (1 / 2) (by norm_num)
      (fun y hy ↦ Pr.hf.eq_one y hy) Cv Cx hfloorX
  refine ⟨max thr (Real.exp 2), ?_⟩
  intro p _ _ _ _ T₀ Λ₁ _ μδ ρ κδ Kφ T' c t₁ F hthrN ht₁L hSL hN0sq hspeed hρ
  have hthr' : thr ≤ T'.pl.N 1 := (le_max_left _ _).trans hthrN
  have hNe : Real.exp 2 ≤ T'.pl.N 1 := (le_max_right _ _).trans hthrN
  have hNpos : 0 < T'.pl.N 1 := (Real.exp_pos 2).trans_le hNe
  have hlog2 : 2 ≤ Real.log (T'.pl.N 1) := by
    have h := Real.log_le_log (Real.exp_pos 2) hNe
    rwa [Real.log_exp] at h
  obtain ⟨hag, -, -, ht0le, -, -, -, -, -, -, -, -, -, -, -, -, hsteer, -, hkin, -⟩ := F.pre.run
  have hB' : T'.BaseOKRing Cg b := F.pre.baseOK
  have hβ1 : (T'.pl.P 1).β = 1 / 80 := hB'.beta1
  have hbL : T'.betaL 1 = 1 / 80 := hβ1
  have ht0 : T'.pl.t 0 = 0 := hB'.t_zero
  have htIn : T'.pl.tIn 1 = 0 := ht0
  have ht₁ : 0 ≤ t₁ := by rw [← (hag.pl.times 0 le_rfl).1, ht0] at ht0le; exact ht0le
  have hψ : ∀ u ∈ Icc 0 t₁, HasDerivWithinAt T'.pl.ψ (deriv T'.pl.ψ u) (Icc 0 t₁) u ∧
      |deriv T'.pl.ψ u| ≤ 1 :=
    fun u hu ↦ ⟨(F.dpsi_le u hu).1.hasDerivAt.hasDerivWithinAt, (F.dpsi_le u hu).2⟩
  have hOm : ∀ u ∈ Icc 0 t₁, |T'.pl.Om0 u| ≤ 3.3 * Real.sqrt (b.kapC * T'.pl.base.A0) :=
    fun u hu ↦ (F.om0_le u hu).trans_eq (by norm_num)
  have hint : IntervalIntegrable (fun u ↦ ‖T'.xcDot u‖) MeasureTheory.volume 0 t₁ :=
    F.pre.xcDot_cont.norm.intervalIntegrable_of_Icc ht₁
  have hGv := base_exists_cell_Lnode0d_s_ba_2_aux_gauge T' hβ1 Cv
  have hGd := base_exists_cell_Lnode0d_s_ba_2_aux_gauge T' hβ1 Cd
  have hGx := base_exists_cell_Lnode0d_s_ba_2_aux_gauge T' hβ1 Cx
  have hCvX : Cv (1 / 80) ≤ Cx (1 / 80) := by
    linarith [hCvCd (1 / 80), hCdX1 (1 / 80) (by norm_num) (by norm_num)]
  have hSLv : T'.gaugeL Cv 1 ≤ T'.pl.N 1 ^ ((T'.pl.P 1).β / 4) := by
    refine le_trans ?_ hSL
    rw [hGv, hGx]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hCvX
  have hroom : 2 * T'.gaugeL Cd 1 ≤ T'.gaugeL Cx 1 := by
    rw [hGd, hGx]; exact base_exists_cell_u0site_s_tr_5_aux_room _ _ _ hlog2
        (hCdX1 (1 / 80) (by norm_num) (by norm_num))
  have hrel : ∀ u ∈ Icc (T'.pl.tIn 1) t₁, ‖T'.nodeRel 1 u‖ ≤
      T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cx 1 := by
    intro u hu
    rw [htIn] at hu
    have h1 := (F.pre.conf u hu).2.2.2.2.1
    have hNa : 0 ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) := Real.rpow_nonneg hNpos.le _
    have h2 : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * (2 * T'.gaugeL Cd 1) ≤
        T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cx 1 :=
      mul_le_mul_of_nonneg_left hroom hNa
    linarith [norm_nonneg (T'.nodeRel 1 u)]
  have ht₁L2 : t₁ ≤ 2 * Real.log (T'.pl.N 1) := by linarith [ht₁L, hlog2]
  have hLx : T'.Lnode0 Cx 0 t₁ :=
    hthr T' Cv 0 t₁ ht₁ hthr' ht₁L2 (fun _ ↦ le_rfl) hSLv (baseOKRing_exponent_irrel T' Cg Cv b hB')
      hsteer hkin hψ hOm hint hN0sq
      (fun j hj hj0 ↦ absurd hj0 (by omega)) hspeed hrel
  exact base_exists_cell_Lnode0d_s_ba_2_aux_restrict T' Cx hLx

end EulerBlowup.Ring.Tower
