/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Tower.BaseRun.Drive
import EulerBlowup.Tower.BaseRun.Existence.Cells
import EulerBlowup.Tower.BaseRun.Growing
import EulerBlowup.Tower.BaseRun.Reduced

public import EulerBlowup.Tower.BaseRun.Existence.Member

/-!
# Existence of the base run

`base_exists_ring` proves that for any `L` there is a first stage satisfying `BaseFactsRing` with
`β = 1 / 80`, `L ≤ log N₁` and the amplitude, growth and length bounds of the base stage, given the
velocity law, corrector, cutoff, landing windows and potential theory. The cell conditions, among
them the crossing after slow time 8/5 (`base_exists_cell_noX`) and the amplitude windows
(`base_exists_cell_ampwinRef`, `base_exists_cell_ampwinReal`), are in
`EulerBlowup.Tower.BaseRun.Existence.Cells`, and the selected member and its records in
`EulerBlowup.Tower.BaseRun.Existence.Member`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff
namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- Existence of the base stage of the ring tower: for buoyancy `κ_c ≤ 10⁵`, the velocity law,
corrector, cutoff, landing windows and potential theory, and for every `L`, there is a first stage
with `BaseFactsRing`, `β₁ = 1/80`, `Λ₁` the log growth at slow time `8/5`, `L ≤ log N₁`, `A₀ ≥ 1`,
`N₁ ≥ 139 √(κ_c A₀)`, `ρ₁ ≥ 2.8·10²³`, `κ_c A₀ ≤ 1.04 ρ₁^0.55`, `N₀ ≤ (log N₁)⁵` and manoeuvre
length at most `3.8/(ψ₀ √(κ_c A₀))`. -/
theorem base_exists_ring (g : RingGeom) (Pr : Profiles) (Kop : KOp) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (b : RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀)) (hb : b.kapC ≤ 1e5)
    (hW : LandingWindowsW) :
    ∃ C₁ : ℝ, ∃ N₀ A₀ : ℝ, ∀ Cr Cv Cb Cd Cg Cε En : ℝ → ℝ, C₁ ≤ Cr (1 / 80) → C₁ ≤ En (1 / 80) →
    (∀ β : ℝ, Cr β ≤ Cg β) →
      2 * Cr (1 / 80) + 2 * max
        (max (CshRingOf g Kop hK Pr (1 / 80) (Cr (1 / 80)) χ₀ hχ)
          (NvlCRingOf g Kop hK Pr (1 / 80) (Cr (1 / 80)) χ₀ hχ)) 0 + 7 ≤ Cb (1 / 80) →
      (∀ β : ℝ, Cr β ≤ Cv β) → (∀ β : ℝ, Cv β ≤ Cb β) →
      Cr (1 / 80) + max (max (CshRingOf g Kop hK Pr (1 / 80) (Cr (1 / 80)) χ₀ hχ)
        (NvlCRingOf g Kop hK Pr (1 / 80) (Cr (1 / 80)) χ₀ hχ)) 0 + 4 ≤ Cv (1 / 80) →
      (∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 4 * Cv β + 3 * |Cv β| + 8 ≤ Cb β) →
      (∀ β : ℝ, 0 < β → β ≤ 1 / 80 →
        Cr β + Cb β + max (NvlCRingOf g Kop hK Pr β (Cr β) χ₀ hχ) 0 + 2 ≤ Cd β) →
        (∀ β : ℝ, Cb β + 1 ≤ Cd β) →
      (∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 4 * Cb β + 3 * |Cb β| + 8 ≤ Cd β) →
      (∀ β : ℝ, Cd β + 1 ≤ En β) →
      (∀ β : ℝ, En β ≤ Cg β) → (∀ β : ℝ, Cg β ≤ Cε β) → Cg (1 / 80) + 1 ≤ Cε (1 / 80) →
      ∀ Nrow Nrow' : ℝ → ℝ, ∀ (thr4 : ℝ → ℝ) (Kc : ThrConsts) (NStar : ℝ → ℝ),
      (∀ β : ℝ, 0 < β → Nrow β ≤ NStar β) → (∀ β : ℝ, 0 < β → Nrow' β ≤ NStar β) →
      (∀ β : ℝ, 0 < β → NStarRing thr4 Cg Kc β ≤ NStar β) →
      (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b).rows Cr Cε Nrow NStar →
      (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b).rows Cg Cε Nrow' NStar →
      ∀ EnFloor NEn NCd : ℝ → ℝ,
        NodeRowsBound g b.kapC Pr Kop hK χ₀ hχ η b Cr Cd Cg EnFloor NEn NCd Nrow →
      ∀ NEn' : ℝ → ℝ, NodeRowsBound g b.kapC Pr Kop hK χ₀ hχ η b Cr Cd En EnFloor NEn' NCd Nrow →
      (∀ β : ℝ, 0 < β → β ≤ 1 / 80 → EnFloor β ≤ En β) → ∀ L : ℝ,
      ∃ T₁ : TowerData g b.kapC Pr, T₁.pl.base.N0 = N₀ ∧ T₁.pl.base.A0 = A₀ ∧
        BaseFactsRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop NStar Cr Cd Cg Cε En b T₁ ∧
        (T₁.pl.P 1).β = 1 / 80 ∧
        (T₁.pl.P 1).Λ = Real.log (T₁.pl.growth 1 (T₁.pl.ofSlow 0 (8 / 5))) ∧
        (Real.exp (T₁.pl.P 1).Λ ≤ T₁.pl.growth 1 (T₁.pl.t 1) ∧
          T₁.pl.growth 1 (T₁.pl.t 1) * (T₁.pl.P 1).thetaSeed ≤ 31 * (T₁.pl.P 1).thetaPark) ∧
        L ≤ Real.log (T₁.pl.N 1) ∧ 1 ≤ T₁.pl.base.A0 ∧
        139 * Real.sqrt (b.kapC * T₁.pl.base.A0) ≤ T₁.pl.N 1 ∧
        (2.8e23 : ℝ) ≤ T₁.pl.rho 1 ∧ b.kapC * T₁.pl.base.A0 ≤ 1.04 * T₁.pl.rho 1 ^ (0.55 : ℝ) ∧
        T₁.pl.base.N0 ≤ Real.log (T₁.pl.N 1) ^ 5 ∧
        T₁.pl.t 1 - T₁.pl.manStart 1 ≤
          3.8 / (T₁.pl.psi0 1 * Real.sqrt (b.kapC * T₁.pl.base.A0)) := by
  classical
  obtain ⟨C₁b, hbuilt⟩ := base_built_ring g Pr Kop hK χ₀ hχ η b hb
  obtain ⟨N0, hN0pos, hA0ge, hN0σ, hN0r, hN0G, -⟩ := base_numbers_of_b_ring g b hb
  have hG := b.Gbar0_pos
  have hκ : 0 < b.kapC := by
    change 0 < kappa0 g b.Gbar0
    have := g.r₀_pos
    unfold kappa0; positivity
  obtain ⟨A0, hA0def⟩ : ∃ A0 : ℝ, A0 = 1e5 / b.kapC := ⟨_, rfl⟩
  rw [← hA0def] at hA0ge hN0σ hN0G
  have hnormA : b.kapC * A0 = 1e5 := by rw [hA0def]; field_simp
  refine ⟨max C₁b 644, N0, A0, ?_⟩
  intro Cr Cv Cb Cd Cg Cε En hC1 hC1' hCrCg hCb hCrCv hCvCb hCvroom hCvE hCdroom hCbCd1 hCbCdfl
      hCdEn hEnCg hCgCε hCε1 Nrow Nrow' thr4 KcT NStar
    hNrow _ _ hrowsCr _ EnFloor NEn NCd hNR NEn' hNR' hfloor L
  have hC1r : C₁b ≤ Cr (1 / 80) := le_trans (le_max_left _ _) hC1
  have hCr644 : 644 ≤ Cr (1 / 80) := le_trans (le_max_right _ _) hC1
  have hCg1 : 1 ≤ Cg (1 / 80) := by linarith only [hC1', hEnCg (1 / 80), le_max_right C₁b 644]
  have hCg8r : 8 / (1 / 80) + 4 ≤ Cr (1 / 80) := by norm_num; linarith only [hCr644]
  have hCrCb : ∀ β : ℝ, Cr β ≤ Cb β := fun β ↦ (hCrCv β).trans (hCvCb β)
  have hCbCd : ∀ β : ℝ, Cb β ≤ Cd β := fun β ↦ by linarith only [hCbCd1 β]
  have hρ₀ : 0 < min (b.ell0 / 4) (g.R₀ / 2) :=
    lt_min (by linarith only [b.ell0_pos]) (by linarith only [g.R₀_pos])
  obtain ⟨Nsm, hSm⟩ := prefixSmoothFacts_ring g Pr Kop hK χ₀ hχ b
  obtain ⟨Njt, hJt⟩ := prefixJointFacts_ring g Pr Kop hK χ₀ hχ b
  obtain ⟨Bd, hBd⟩ := base_exists_cell_Bd
  obtain ⟨KX, hKXc⟩ := base_exists_cell_KX g Pr Kop hK χ₀ hχ η hη Cr b hηb N0 A0
  obtain ⟨thrL, hLnode0c⟩ := base_exists_cell_Lnode0 g Pr η hη b Cv Cb hCvE
  obtain ⟨KD, hKD0, hDltc⟩ := base_exists_cell_Dlt g Pr Kop hK χ₀ hχ η hη Cr b N0 A0
  obtain ⟨thrG, hLG⟩ := base_exists_cell_Lnode0d g Pr Kop hK χ₀ hχ η hη Cr Cg Cb Cd hCbCd hCbCdfl
      (fun β _ _ ↦ by linarith only [hCdEn β, hEnCg β]) b
  obtain ⟨thrE, hLE⟩ := base_exists_cell_Lnode0d g Pr Kop hK χ₀ hχ η hη Cr En Cb Cd hCbCd hCbCdfl
      (fun β _ _ ↦ hCdEn β) b
  obtain ⟨Pbg, hPbg1, hUj⟩ := base_exists_cell_bgUjets1 g Pr Kop hK χ₀ hχ η Cr b N0 A0
  obtain ⟨Kcurv, hKcurv0, hCurv⟩ := base_exists_cell_curv1 g Pr Kop hK χ₀ hχ η Cr b Pbg hPbg1 N0 A0
  obtain ⟨C, hC1, CX, hCX0, hGF⟩ :=
    base_exists_ring_aux_growingFacts g Pr Kop hK χ₀ hχ η Cr b hW N0 A0 KX
  obtain ⟨Nnum, hnumc⟩ := base_exists_cell_numerics g Pr Kop hK χ₀ hχ η Cr Cv Cb b N0 A0 C CX hC1
      hCX0 hCg8r hCb hCvroom
  have hSF := Classical.choose_spec (base_stepFacts_ring Pr Cr b Kop hK χ₀ hχ η hη hηb N0 A0)
  have hSFF := Classical.choose_spec (base_stepFacts_frame_ring Pr Cr b Kop hK χ₀ hχ η hη hηb N0 A0)
  have hcden := Classical.choose_spec (hSF.2 Bd hBd)
  have hcdenF := Classical.choose_spec (hSFF.2 Bd hBd)
  set cden := baseStepCden Pr Cr b Kop hK χ₀ hχ η hη hηb N0 A0 Bd hBd
  set cdenF := baseStepFrameCden Pr Cr b Kop hK χ₀ hχ η hη hηb N0 A0 Bd hBd
  have hcdenpos : 0 < cden := hcden.1
  have hcdenFpos : 0 < cdenF := hcdenF.1
  obtain ⟨Nℓ, -, hNℓ⟩ := base_exists_ring_aux_ell _ hSF.1
  obtain ⟨NℓF, -, hNℓF⟩ := base_exists_ring_aux_ell _ hSFF.1
  set ψc : ℝ := 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) with hψc
  have hψcpos : 0 < ψc := by rw [hψc]; positivity
  let KcB : ThrConsts := ⟨g.r₀, g.R₀, 0, 0, 1, 2e-4, [], g.r₀_pos, g.R₀_pos, le_rfl, le_rfl,
      one_pos, by norm_num, rfl⟩
  -- One threshold `Nthr` for all largeness conditions: the first group is used for both
  -- prefix towers, the second only for the final one.
  have hlog := fun x : ℝ ↦ Real.tendsto_log_atTop.eventually_ge_atTop x
  have hevt := fun (a c : ℝ) (hc : 0 < c) ↦
    absExplicit_eventually_evt_aux a ((79 : ℝ) / 40) c (by norm_num) hc
  obtain ⟨Nthr, hNthr⟩ := eventually_atTop.1 <|
    ((eventually_ge_atTop (Real.exp 1)).and <| (eventually_ge_atTop Nsm).and <|
      (eventually_ge_atTop Njt).and <| (eventually_ge_atTop Nnum).and <|
      (eventually_ge_atTop (4 / g.R₀)).and <| (eventually_ge_atTop Nℓ).and <|
      (eventually_ge_atTop NℓF).and <| (eventually_ge_atTop thrL).and <|
      (eventually_ge_atTop (NStar (1 / 80))).and <|
      (absExplicit_eventually_evt_aux (Cb (1 / 80)) (75 / 40) (Real.exp 8 / cden)
        (by norm_num) (by positivity)).and
      (absExplicit_eventually_evt_aux (Cb (1 / 80)) (75 / 40) (Real.exp 8 / cdenF)
        (by norm_num) (by positivity))).and <|
    (eventually_ge_atTop (Tower.NthrAbs (1 / 80) (Cε (1 / 80)))).and <|
    (eventually_ge_atTop (Real.exp (Cε (1 / 80) + 80))).and <|
    (eventually_ge_atTop (NEn (1 / 80))).and <| (eventually_ge_atTop (NEn' (1 / 80))).and <|
    (eventually_ge_atTop (NCd (1 / 80))).and <|
    (eventually_ge_atTop (NthrRingOf g Kop hK Pr (1 / 80) (Cg (1 / 80)) χ₀ hχ)).and <|
    (eventually_ge_atTop (NStarRing (fun β ↦ max (thr4RingOf g Kop hK Pr Cr χ₀ hχ β)
      (thr4RingOf g Kop hK Pr Cg χ₀ hχ β)) Cg KcB (1 / 80))).and <|
    (eventually_ge_atTop thrG).and <| (eventually_ge_atTop thrE).and <|
    (eventually_ge_atTop (100 * N0)).and <| (eventually_ge_atTop (ψc ^ (-(160 : ℝ)))).and <|
    (eventually_ge_atTop (200 * (KD + 1) * 10 ^ 10 / (ψc ^ 2 * Real.sqrt 1e5))).and <|
    (hlog (8 * (1 + N0 ^ 2 + g.r₀⁻¹ ^ 2))).and <| (hlog (10 * A0 / (ψc * b.Gbar0))).and <|
    (hlog ((Real.log (NStar (1 / 80)) + |Real.log b.kapC| + 200) ^ 2)).and <| (hlog 4e7).and <|
    (hlog (2 * (1 + 3.8 / (ψc * Real.sqrt 1e5)))).and <|
    (hlog (steerSiteJetsConst g η hη (Nat.ceil (1 / (1 / 80 : ℝ) ^ 2)) + b.Gbar0 + 1)).and <|
    (hlog (4 * Kcurv + 1)).and <|
    (hlog (steerSiteJetsConst g η hη (Nat.ceil (1 / (1 / 80 : ℝ) ^ 2)) +
      baseLayerSiteJetsConst g Pr b N0 A0 (Nat.ceil (1 / (1 / 80 : ℝ) ^ 2)) + b.Gbar0 + 1)).and <|
    (absExplicit_eventually_evt_aux (Cε (1 / 80)) (1 / 320) 1 (by norm_num) one_pos).and <|
    (hevt (Cg (1 / 80)) _ (inv_pos.2 hρ₀)).and <| (hevt (Cε (1 / 80)) 1e10 (by norm_num)).and <|
    (hevt (Cε (1 / 80)) (2.7e-4 * (Real.exp (-0.05) * ψc) ^ 2)⁻¹ (by positivity)).and <|
    (hevt (Cb (1 / 80) + Cr (1 / 80)) 8e4 (by norm_num)).and <|
    (hevt (Cb (1 / 80) + Cr (1 / 80)) (8e4 * (KD + 1) / ψc) (by positivity)).and
    (hevt (2 * Cd (1 / 80)) 16 (by norm_num))
  have hNthrpos : 0 < Nthr := (Real.exp_pos 1).trans_le (hNthr _ le_rfl).1.1
  obtain ⟨L1f, hL1f1415, hL1fR, hL1fN, hL1fL⟩ := ((eventually_ge_atTop (1415 : ℝ)).and <|
    (eventually_ge_atTop (Real.log (4 * cdenF / g.R₀) / 8 + 1)).and <|
    (eventually_ge_atTop (Real.log Nthr / 80 + 1)).and (eventually_ge_atTop (L / 80 + 1))).exists
  let p : Tower.BaseParams := ⟨N0, A0, L1f, hN0pos, hA0ge, by linarith only [hL1f1415]⟩
  have hpN0 : p.N0 = N0 := rfl
  have hpA0 : p.A0 = A0 := rfl
  have hpL : p.firstFreeLength = L1f := rfl
  have hnormp : b.kapC * p.A0 = 1e5 := hnormA
  have hN0p : Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0 := hN0σ
  have hN0rp : 3e4 ≤ p.N0 * g.r₀ := hN0r
  have hLp : 2 ≤ p.firstFreeLength := show (2 : ℝ) ≤ L1f by linarith only [hL1f1415]
  have hadm : ∀ Λ : ℝ, L1f - 1 ≤ Λ → Nthr ≤ Real.exp (80 * Λ) := by
    intro Λ hΛ
    rw [← Real.exp_log hNthrpos]
    exact Real.exp_le_exp.2 (by linarith only [hL1fN, hΛ])
  have hSJ : ∀ Λ : ℝ, L1f - 1 ≤ Λ → PrefixSmoothFacts Kop Pr χ₀ b p Λ hnormp ∧
      PrefixJointFacts Kop Pr χ₀ b p Λ hnormp := by
    intro Λ hΛ
    obtain ⟨⟨-, hsm, hjt, -⟩, -⟩ := hNthr _ (hadm Λ hΛ)
    exact ⟨hSm p hnormp hN0p Λ (by rw [base_exists_ring_aux_Npre]; exact hsm),
      hJt p hnormp hN0p Λ (by rw [base_exists_ring_aux_Npre]; exact hjt)⟩
  obtain ⟨ρmax, hρmaxdef⟩ :
      ∃ ρmax : ℝ, ρmax = cdenF * Real.exp (-8 * p.firstFreeLength) := ⟨_, rfl⟩
  -- The facts shared by the two prefix towers (at `Λ = LamHi0` and at `Λ = Λ₁`), with
  -- `ρ = N₁^(-2+2β₁) G_{C_b}`; the along-run facts still take the amplitude window.
  have hstage : ∀ Λ, L1f - 1 ≤ Λ → ∀ T : TowerData g b.kapC Pr,
      T = basePrefixTower g Pr Kop χ₀ b p hnormp Λ (fun _ ↦ 0) →
      ∀ ρ, ρ = T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cb 1 →
      T.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b p Λ ∧
      Nthr ≤ T.pl.N 1 ∧ 80 * (L1f - 1) ≤ Real.log (T.pl.N 1) ∧
      (∀ Cx : ℝ → ℝ, T.gaugeL Cx 1 = Real.log (T.pl.N 1) ^ Cx (1 / 80)) ∧
      0 ≤ ρ ∧ ρ ≤ 1 ∧ ρ ≤ (T.pl.N 1)⁻¹ ∧ 4 * ρ ≤ g.R₀ ∧ ρ ≤ ρmax ∧
      ρ ≤ min (b.ell0 / 4) (g.R₀ / 2) ∧
      (T.pl.P 1).ell ≤ baseStepEpsEll Pr Cr b Kop hK χ₀ hχ η hη hηb p.N0 p.A0 ∧
      (∀ (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1), ρ ≤ baseStepRhoDen Pr Cr b Kop hK χ₀ hχ η hη hηb p.N0 p.A0
        Bd hBd ρ h0 h1 ρ h0 h1 p rfl rfl) ∧
      T.RunRegular 0 (T.pl.manStart 1) ∧
      (∀ j, 2 ≤ j → ∀ t ∈ Ioc (T.pl.t 0) (T.pl.manStart 1), T.node j t = T.xc t) ∧
      NthrRingOf g Kop hK Pr (1 / 80) (Cr (1 / 80)) χ₀ hχ ≤ T.pl.N 1 ∧
      NvlNthrRingOf g Kop hK Pr (1 / 80) (Cr (1 / 80)) χ₀ hχ ≤ T.pl.N 1 ∧
      (p.N0 + p.A0 + Real.sqrt (b.kapC * p.A0) + b.Gbar0 + g.r₀ + g.r₀⁻¹ + b.ell0⁻¹) ^ 2 ≤
        Real.log (T.pl.N 1) ∧ b.kapC ≤ Real.log (T.pl.N 1) ∧
      1 ≤ T.gaugeL Cr 1 ∧ T.pl.manStart 1 + 4 / T.pl.varpiS 0 ≤ T.gaugeL Cr 1 ∧
      ((∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
        T.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b T' c t₁ ρ ρ ρ ρ →
        (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
          32 * (T'.pl.P 1).thetaPark) ∧
        ∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
          T'.IsKinOnRing 1 s R → (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
          ∀ u ∈ Icc 0 s, 0 < R.growth u) →
        T.BaseAlongRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b ρ ρ ρ) := by
    intro Λ hΛ T hTdef ρ hρ
    subst hρ
    set ρ := T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cb 1 with hρ
    have hT : T.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b p Λ := by
      rw [hTdef]
      exact base_exists_ring_aux_famPre g Pr Kop hK χ₀ hχ η hη Cr b p hnormp hN0p hN0rp hLp _
        ⟨hρ₀, le_rfl⟩ Λ (hSJ Λ hΛ).1
    have hNΛ : T.pl.N 1 = Real.exp (80 * Λ) := by
      rw [hTdef]; change (prefixP1 b p Λ hnormp).N = _; exact base_exists_ring_aux_Npre b p hnormp Λ
    have hNX : Nthr ≤ T.pl.N 1 := hNΛ ▸ hadm Λ hΛ
    obtain ⟨⟨hNe, -, -, hNnum, hR4, hNℓT, -, hthrL, hNStar, hρE, hρFE⟩, -⟩ := hNthr _ hNX
    have hLΛ : 80 * (L1f - 1) ≤ Real.log (T.pl.N 1) := by
      rw [hNΛ, Real.log_exp]; linarith only [hΛ]
    have hβ : (T.pl.P 1).β = 1 / 80 := hT.baseOK.beta1
    have hβL : T.betaL 1 = 1 / 80 := hβ
    have hNpos : 0 < T.pl.N 1 := (Real.exp_pos 1).trans_le hNe
    have hlogN : 1 ≤ Real.log (T.pl.N 1) := (Real.le_log_iff_exp_le hNpos).2 hNe
    have hN1eq : (T.pl.P 1).N = T.pl.N 1 := by simp [Tower.TowerData.N]
    have hGform : ∀ Cx : ℝ → ℝ, T.gaugeL Cx 1 = Real.log (T.pl.N 1) ^ Cx (1 / 80) := fun Cx ↦ by
      unfold Tower.TowerData.gaugeL LayerParams.gauge; rw [hβ, hN1eq]
    have hP1 : 1 ≤ T.gaugeL Cr 1 := by
      rw [hGform]; exact Real.one_le_rpow hlogN (by linarith only [hCr644])
    have hρform : ρ = T.pl.N 1 ^ (-2 + 2 * (1 / 80 : ℝ)) * Real.log (T.pl.N 1) ^ Cb (1 / 80) := by
      rw [hρ, hβL, hGform]
    have hϖ : 0 ≤ T.pl.varpiS 0 := by
      rw [hTdef]; exact base_exists_ring_aux_varpi g Pr Kop χ₀ b p hnormp _
    let Kc : Layer.S4Const := ⟨C, T.gaugeL Cr 1, T.pl.manStart 1 + 4 / T.pl.varpiS 0, CX,
      by linarith only [hC1], hP1,
      add_pos_of_pos_of_nonneg hT.manStart_pos (div_nonneg (by norm_num) hϖ), hCX0⟩
    obtain ⟨hthr, hthrNvl, hNA, hcore, hthin, hSLd, -, hellCX, hκL, hψL, hcensus, hcensusV,
      hNe', hγ, hκ1, hκ2, hN0g, hA0g, hKcCR, hKcP, hKcT, hKcCX⟩ :=
      hnumc p hpN0 hpA0 hnormp hN0p hN0rp hLp T _ hT hNnum hLΛ Kc rfl rfl rfl rfl
    have hρ0 : 0 ≤ ρ := by
      rw [hρform]
      exact mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg (by linarith only [hlogN]) _)
    have hρinv : ρ ≤ (T.pl.N 1)⁻¹ := by
      rw [hρ, show -2 + 2 * T.betaL 1 = -1 + (-1 + 2 * T.betaL 1) by ring, Real.rpow_add hNpos,
        Real.rpow_neg_one, mul_assoc]
      exact mul_le_of_le_one_right (inv_nonneg.2 hNpos.le) hthin
    have hρR4 : 4 * ρ ≤ g.R₀ := by
      have h := hρinv.trans (inv_anti₀ (div_pos four_pos g.R₀_pos) hR4)
      rw [inv_div] at h; linarith only [h]
    have hρsm := base_exists_ring_aux_rhoSmall _ _ _ _ hNe hcdenpos hρE hLΛ
    have hρsmF := base_exists_ring_aux_rhoSmall _ _ _ _ hNe hcdenFpos hρFE hLΛ
    obtain ⟨hH1, hphase, hH2⟩ := hGF p hpN0 hpA0 hnormp hN0p hN0rp T _ hT Kc rfl rfl
    obtain ⟨hw, -⟩ := base_exists_cell_wseed g Pr Kop hK χ₀ hχ η Cr b p hnormp hLp T _ hT
    refine ⟨hT, hNX, hLΛ, hGform, hρ0,
      hρinv.trans (inv_le_one_of_one_le₀ ((Real.one_le_exp zero_le_one).trans hNe)), hρinv, hρR4,
      by rw [hρform, hρmaxdef]; exact hρsmF, hcore, hNℓ (T.pl.P 1) hβ (by rw [hN1eq]; exact hNℓT),
      fun h0 h1 ↦ (hρform ▸ hρsm).trans
        (Classical.choose_spec (hcden.2 _ h0 h1 _ h0 h1 p rfl rfl)).1,
      by rw [hTdef]; exact base_exists_cell_prefixRegular g Pr Kop χ₀ b p hnormp _ (hSJ Λ hΛ).2,
      fun j _ t _ ↦ by rw [hTdef]; rfl, hthr, hthrNvl, hNA, hκL, hP1, hKcT, fun hAmp ↦ ?_⟩
    exact base_alongRun_ring g Pr Kop hK χ₀ hχ η hη Cr Cε Cb b hW p T _ hT Nrow NStar hrowsCr
      ((hNrow _ (by norm_num)).trans hNStar) hthrNvl hNA hcore hthin hSLd hLΛ Cv hCrCv hCvCb thrL
      hthrL hLnode0c _ (base_exists_cell_dpsi g Pr Kop hK χ₀ hχ η Cr b hW p T _ hT) Kc KX
      (hKXc p hpN0 hpA0 hnormp hN0p hN0rp hLp T _ hT) le_rfl rfl hellCX
      (base_exists_cell_gauge g Pr Kop hK χ₀ hχ η Cr b p T _ hT Kc hKcCR hKcP hKcT hKcCX hNe' hγ
        hκ1 hκ2 hN0g hA0g) hH1 hphase hH2 hAmp
      (base_exists_cell_svc g Pr Kop hK χ₀ hχ η Cr b hW T _ _ _ _) hw
      (base_exists_cell_cPost g Pr Kop hK χ₀ hχ η Cr b hW T _ _ _ _) hψL hCg8r
      (base_exists_ring_aux_xiT1 g Pr Kop hK χ₀ hχ η Cr b p T _ hT) hcensus hcensusV
  -- The reference tower at `Λ = LamHi0` and its selected member.
  obtain ⟨hΛ₀ge, -, -⟩ := base_exists_ring_aux_LamHi0 p hLp
  rw [hpL] at hΛ₀ge
  obtain ⟨Tref, hTrefdef⟩ : ∃ T : TowerData g b.kapC Pr, T =
      basePrefixTower g Pr Kop χ₀ b p hnormp (LamHi0 p) (fun _ ↦ 0) := ⟨_, rfl⟩
  obtain ⟨hTref, -, -, -, hρ0R, hρ1R, -, hρR4R, hρRmax, -, hℓR, hρdenR, hregR, hnodesR,
    -, -, -, -, -, -, hARR⟩ := hstage _ (by linarith only [hΛ₀ge]) Tref hTrefdef _ rfl
  have hARR := hARR (base_exists_cell_ampwinRef g Pr Kop hK χ₀ hχ η Cr b hW p hnormp hLp Tref _
    hTref rfl _ _ _ _)
  obtain ⟨runR, εRR, ηRR, cR, hεR0, hεR1, hηR0, hηR1, ⟨hfR1, hfR2, hfR3, hfR4, hfR5, hfR6⟩,
      hrR, -⟩ :=
    base_exists_ring_aux_member g Pr Kop hK χ₀ hχ η hη Cr b hηb hW p Tref _ hTref _ hARR hρ0R hρ1R
      hρR4R hregR hnodesR Bd hBd hℓR (hρdenR _ _)
  have hρmaxF : ρmax ≤ baseStepFrameRhoDen Pr Cr b Kop hK χ₀ hχ η hη hηb p.N0 p.A0 Bd hBd 1
      zero_le_one le_rfl 1 zero_le_one le_rfl p rfl rfl := by
    rw [hρmaxdef]; exact (Classical.choose_spec
        (hcdenF.2 1 zero_le_one le_rfl 1 zero_le_one le_rfl p rfl rfl)).1
  have hρmaxR : 4 * ρmax ≤ g.R₀ := by
    have hq : 0 < 4 * cdenF / g.R₀ := div_pos (by positivity) g.R₀_pos
    have h1 : Real.exp (-8 * p.firstFreeLength) ≤ (4 * cdenF / g.R₀)⁻¹ := by
      rw [← Real.exp_log hq, ← Real.exp_neg]
      exact Real.exp_le_exp.2 (by rw [hpL]; linarith only [hL1fR])
    rw [hρmaxdef, ← mul_assoc]
    calc 4 * cdenF * Real.exp (-8 * p.firstFreeLength) ≤ 4 * cdenF * (4 * cdenF / g.R₀)⁻¹ := by
          gcongr
      _ = g.R₀ := by field_simp
  have hεF : ∀ T : TowerData g b.kapC Pr, Nthr ≤ T.pl.N 1 → (T.pl.P 1).β = 1 / 80 →
      (T.pl.P 1).ell ≤ baseStepFrameEpsEll Pr Cr b Kop hK χ₀ hχ η hη hηb p.N0 p.A0 := by
    intro T hN hβ
    obtain ⟨⟨-, -, -, -, -, -, hNℓF', -⟩, -⟩ := hNthr _ hN
    exact hNℓF (T.pl.P 1) hβ
      (by rw [show (T.pl.P 1).N = T.pl.N 1 by simp [Tower.TowerData.N]]; exact hNℓF')
  obtain ⟨Trun, crun, trun, μq, ρq, κq, φq, hfactsq, hρq, hreach⟩ :=
    base_exists_cell_href g Pr Kop hK χ₀ hχ η Cr b hW p Tref _ hTref runR εRR ηRR
      ⟨hεR0, hεR1, hηR0, hηR1, hfR1, hfR2, hfR3, hfR4, hfR5,
        fun c hc ↦ ⟨(hfR6 c hc).1, (hfR6 c hc).2.1, (hfR6 c hc).2.2.1, (hfR6 c hc).2.2.2.1,
          (hfR6 c hc).2.2.2.2.1, (hfR6 c hc).2.2.2.2.2.1⟩⟩ cR hrR _ _ _ ρmax hρRmax
      (fun T' c t₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ↦
        (hARR.along T' c t₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).2.2.2.2.2.2.1)
  obtain ⟨G85, hG85ge, hG85⟩ :=
    base_gain85_ring g Pr Kop hK χ₀ hχ η Cr b p hLp (LamHi0 p) Tref hTref ρmax Nthr
    (fun T' c t₁ μ ρ κ φ hf ↦
      base_exists_cell_monoRef g Pr Kop hK χ₀ hχ η Cr b p hnormp hLp Tref _ hTref _ _ _
      hARR μ ρ κ φ T' c t₁ hf)
    (base_exists_cell_indep g Pr Kop hK χ₀ hχ η hη Cr b hηb p Tref (LamHi0 p) hTref Bd hBd ρmax Nthr
      hεF hρmaxF hρmaxR
      (fun Λ T _ T' c t μ ρ κ φ hf ↦
        base_exists_cell_noX g Pr Kop hK χ₀ hχ η Cr b hW T μ ρ κ φ T' c t hf))
    ⟨Trun, crun, trun, μq, ρq, κq, φq, hfactsq, hρq, hreach⟩
  -- The final tower at `Λ₁ = log G₈₅`.
  have hG85pos : 0 < G85 := (Real.cosh_pos _).trans_le hG85ge
  obtain ⟨Λ₁, hΛ₁def⟩ : ∃ Λ₁ : ℝ, Λ₁ = Real.log G85 := ⟨_, rfl⟩
  have hexpΛ₁ : Real.exp Λ₁ = G85 := by rw [hΛ₁def, Real.exp_log hG85pos]
  have hΛ₁ge : L1f - 1 ≤ Λ₁ := by
    rw [Real.cosh_eq] at hG85ge
    have h2 : Real.exp (p.firstFreeLength - 1) ≤ G85 := by
      rw [Real.exp_sub]
      refine le_trans ?_ (by linarith only [hG85ge, Real.exp_pos (-p.firstFreeLength)] :
        Real.exp p.firstFreeLength / 2 ≤ G85)
      gcongr
      linarith only [Real.add_one_le_exp (1 : ℝ)]
    rw [hΛ₁def, ← hpL]; exact (Real.le_log_iff_exp_le hG85pos).2 h2
  obtain ⟨T₀, hT₀def⟩ : ∃ T : TowerData g b.kapC Pr, T =
      basePrefixTower g Pr Kop χ₀ b p hnormp Λ₁ (fun _ ↦ 0) := ⟨_, rfl⟩
  set ρZ := T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cb 1 with hρZ
  obtain ⟨hT₀, hNthr0, hLΛZ, hGformZ, hρ0Z, hρ1Z, hρinvZ, hρR4Z, hρmaxZ, hcoreZ, hℓZ, hρdenZ,
    hregZ, hnodesZ, hthrZ, hNvlZ, hNAZ, hκLZ, hP1Z, hTeZ, hARZ⟩ :=
    hstage Λ₁ hΛ₁ge T₀ hT₀def ρZ hρZ
  obtain ⟨hag0, -, -⟩ := base_exists_ring_aux_famAgree0 g Pr Kop χ₀ b p hnormp Λ₁ (LamHi0 p)
  rw [← hT₀def, ← hTrefdef] at hag0
  have hrag0 : Evolution.RunsAgreeUpTo T₀ Tref 0 (T₀.pl.manStart 1) := by
    have h :=
      (base_exists_cell_familyAgree g Pr Kop χ₀ b p hnormp Λ₁ (LamHi0 p) (T₀.pl.manStart 1)).1
    rw [← hT₀def, ← hTrefdef] at h; exact h
  have hgain0 : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cr b T' c t₁ ρZ ρZ ρZ ρZ →
      (∀ u ∈ Icc 0 t₁, u ≤ T'.pl.ofSlow 0 (8 / 5) → T'.pl.growth 1 u ≤ Real.exp Λ₁) ∧
      (T'.pl.ofSlow 0 (8 / 5) ≤ t₁ → Real.exp Λ₁ = T'.pl.growth 1 (T'.pl.ofSlow 0 (8 / 5))) := by
    intro T' c t₁ hf
    rw [hexpΛ₁]; exact hG85 Λ₁ T₀ hT₀ hag0 hrag0 hNthr0 T' c t₁ _ _ _ _ hf hρmaxZ
  have hAmpZ := base_exists_cell_ampwinReal g Pr Kop hK χ₀ hχ η Cr b hW p hnormp hLp T₀ _ hT₀
      ρZ ρZ ρZ ρZ hgain0
  have hARZ := hARZ hAmpZ
  obtain ⟨runZ, εR, ηR, cZ, hε0, hε1, hη0, hη1, ⟨hf1, hf2, hf3, hf4, -, hf6⟩,
      ⟨hs1, -, -, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12⟩, -⟩ :=
    base_exists_ring_aux_member g Pr Kop hK χ₀ hχ η hη Cr b hηb hW p T₀ _ hT₀ ρZ hARZ hρ0Z hρ1Z
      hρR4Z hregZ hnodesZ Bd hBd hℓZ (hρdenZ _ _)
  have hcDZ : cZ.D ≤ rbD2 := le_trans hs1.2 (by unfold rbZhi rbD2; norm_num)
  -- The numerical conditions of the records at `N₁ = N(T₀)`.
  obtain ⟨⟨hNeZ, -, -, -, -, -, -, -, hNStarZ, -, -⟩, hNabsZ, hNexpZ, hNEnZ, hNEn'Z, hNCdZ, hN7Z,
    hNSBZ, hthrGZ, hthrEZ, h100, hψ160, hδ2N, hN6aL, hN12L, hN8Z, h4e7Z, hN19L, hstJL, hKcurvL,
    hbgJL, h320, hcgE, h11aE, h11bE, h4E, hδ1E, h16E⟩ := hNthr _ hNthr0
  have hLlogZ : L ≤ Real.log (T₀.pl.N 1) := by linarith only [hL1fL, hLΛZ]
  have hL1leZ : p.firstFreeLength ≤ Real.log (T₀.pl.N 1) / 80 + 1 := by
    rw [hpL]; linarith only [hLΛZ]
  have hβZ : (T₀.pl.P 1).β = 1 / 80 := hT₀.baseOK.beta1
  have hβLZ : T₀.betaL 1 = 1 / 80 := hβZ
  have hNposZ : 0 < T₀.pl.N 1 := (Real.exp_pos 1).trans_le hNeZ
  have hlogNZ : 1 ≤ Real.log (T₀.pl.N 1) := (Real.le_log_iff_exp_le hNposZ).2 hNeZ
  have hlogpos : 0 < Real.log (T₀.pl.N 1) := one_pos.trans_le hlogNZ
  have hN1eqZ : (T₀.pl.P 1).N = T₀.pl.N 1 := by simp [Tower.TowerData.N]
  have hψ1Z : (T₀.pl.P 1).psi0 = ψc := by
    rw [hT₀def]; change (prefixP1 b p Λ₁ hnormp).psi0 = _
    unfold LayerParams.psi0 prefixP1; dsimp only; simp only [hnormp, hψc]
  have hψ0Z : T₀.pl.psi0 1 = ψc := hψ1Z
  have hψ2Z : (T₀.pl.P 2).psi0 = ψc := by rw [hT₀def] at hψ1Z ⊢; exact hψ1Z
  have hρformZ : ρZ = T₀.pl.N 1 ^ (-2 + 2 * (1 / 80 : ℝ)) * Real.log (T₀.pl.N 1) ^ Cb (1 / 80) := by
    rw [hρZ, hβLZ, hGformZ]
  have hGr1 : 1 ≤ Real.log (T₀.pl.N 1) ^ Cr (1 / 80) := hGformZ Cr ▸ hP1Z
  have hρG : ρZ * Real.log (T₀.pl.N 1) ^ Cr (1 / 80) =
      T₀.pl.N 1 ^ (-2 + 2 * (1 / 80 : ℝ)) * Real.log (T₀.pl.N 1) ^ (Cb (1 / 80) + Cr (1 / 80)) := by
    rw [hρformZ, Real.rpow_add hlogpos, mul_assoc]
  have hρTe : ρZ * (T₀.pl.manStart 1 + 4 / T₀.pl.varpiS 0) ≤
      T₀.pl.N 1 ^ (-2 + 2 * (1 / 80 : ℝ)) * Real.log (T₀.pl.N 1) ^ (Cb (1 / 80) + Cr (1 / 80)) :=
    (mul_le_mul_of_nonneg_left (hGformZ Cr ▸ hTeZ) hρ0Z).trans_eq hρG
  have hN4Z : 4 * (ρZ * (T₀.pl.manStart 1 + 4 / T₀.pl.varpiS 0) + ρZ) + 2 * ρZ ^ 2 ≤ 0.0004 := by
    have h1 := base_exists_ring_aux_evtUse _ _ _ hNposZ (by norm_num) h4E
    have h2 := hρTe.trans h1
    have h3 := ((le_mul_of_one_le_right hρ0Z hGr1).trans_eq hρG).trans h1
    have h4 : ρZ ^ 2 ≤ ρZ := pow_le_of_le_one hρ0Z hρ1Z two_ne_zero
    norm_num at h2 h3 ⊢; linarith only [h2, h3, h4]
  have hN5aZ : (p.N0 * ρZ) ^ 2 ≤ 1e-4 := by
    have h2 : p.N0 * ρZ ≤ 1 / 100 := by
      calc p.N0 * ρZ ≤ N0 * (T₀.pl.N 1)⁻¹ := mul_le_mul_of_nonneg_left hρinvZ hN0pos.le
        _ ≤ 1 / 100 := by rw [← div_eq_mul_inv, div_le_iff₀ hNposZ]; linarith only [h100]
    calc (p.N0 * ρZ) ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ (mul_nonneg hN0pos.le hρ0Z) h2 2
      _ = 1e-4 := by norm_num
  have hN6aZ : 8 * (1 + p.N0 ^ 2 + g.r₀⁻¹ ^ 2) * T₀.gaugeL Cg 1 ≤ T₀.gaugeL Cε 1 := by
    rw [hGformZ, hGformZ]
    calc 8 * (1 + p.N0 ^ 2 + g.r₀⁻¹ ^ 2) * Real.log (T₀.pl.N 1) ^ Cg (1 / 80)
        ≤ Real.log (T₀.pl.N 1) * Real.log (T₀.pl.N 1) ^ Cg (1 / 80) :=
          mul_le_mul_of_nonneg_right hN6aL (Real.rpow_nonneg hlogpos.le _)
      _ = Real.log (T₀.pl.N 1) ^ (Cg (1 / 80) + 1) := by
        rw [Real.rpow_add_one hlogpos.ne', mul_comm]
      _ ≤ Real.log (T₀.pl.N 1) ^ Cε (1 / 80) :=
        Real.rpow_le_rpow_of_exponent_le hlogNZ (by linarith only [hCε1])
  have hN6bZ : T₀.gaugeL Cε 1 ≤ T₀.pl.N 1 ^ ((1 : ℝ) / 320) := by
    rw [hGformZ, ← one_mul (Real.log (T₀.pl.N 1) ^ Cε (1 / 80))]; exact h320
  have hN6cZ : T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cg 1 ≤
      min (b.ell0 / 4) (g.R₀ / 2) := by
    rw [hβLZ, hGformZ, ← inv_inv (min (b.ell0 / 4) (g.R₀ / 2))]
    exact base_exists_ring_aux_evtUse _ _ _ hNposZ (inv_pos.2 hρ₀) hcgE
  have hN11aZ : T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cε 1 ≤ 1e-10 := by
    rw [hβLZ, hGformZ, show (1e-10 : ℝ) = (1e10 : ℝ)⁻¹ by norm_num]
    exact base_exists_ring_aux_evtUse _ _ _ hNposZ (by norm_num) h11aE
  have hN11bZ : T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cε 1 ≤
      2.7e-4 * (Real.exp (-0.05) * ψc) ^ 2 := by
    rw [hβLZ, hGformZ]
    simpa only [inv_inv] using base_exists_ring_aux_evtUse _ _ _ hNposZ (by positivity) h11bE
  have hN12Z : p.A0 * ((T₀.pl.P 1).gammaStar * (T₀.pl.P 1).ell) ≤
      b.Gbar0 * T₀.pl.N 1 ^ (-(2 * (1 / 80 : ℝ))) * T₀.gaugeL Cg 1 := by
    unfold LayerParams.gammaStar LayerParams.ell
    rw [hψ1Z, hβZ, hN1eqZ, hGformZ]
    have heq : b.Gbar0 * (10 * A0 / (ψc * b.Gbar0)) = p.A0 * (10 / ψc) := by
      rw [hpA0]; field_simp
    have hk : p.A0 * (10 / ψc) ≤ b.Gbar0 * Real.log (T₀.pl.N 1) ^ Cg (1 / 80) := by
      rw [← heq]
      exact mul_le_mul_of_nonneg_left (hN12L.trans (Real.self_le_rpow_of_one_le hlogNZ hCg1)) hG.le
    calc p.A0 * (10 / ψc * T₀.pl.N 1 ^ (-(2 * (1 / 80 : ℝ))))
        = p.A0 * (10 / ψc) * T₀.pl.N 1 ^ (-(2 * (1 / 80 : ℝ))) := by ring
      _ ≤ b.Gbar0 * Real.log (T₀.pl.N 1) ^ Cg (1 / 80) * T₀.pl.N 1 ^ (-(2 * (1 / 80 : ℝ))) :=
          mul_le_mul_of_nonneg_right hk (Real.rpow_nonneg hNposZ.le _)
      _ = b.Gbar0 * T₀.pl.N 1 ^ (-(2 * (1 / 80 : ℝ))) * Real.log (T₀.pl.N 1) ^
          Cg (1 / 80) := by ring
  have hNpsi2Z : T₀.pl.N 1 ^ (-(1 / 80 : ℝ) / 2) ≤ (T₀.pl.P 2).psi0 * Real.log (T₀.pl.N 1) ^
      Cg (1 / 80) := by
    rw [hψ2Z]
    have h1 : T₀.pl.N 1 ^ (-(1 / 80 : ℝ) / 2) ≤ ψc := by
      calc T₀.pl.N 1 ^ (-(1 / 80 : ℝ) / 2) ≤ (ψc ^ (-(160 : ℝ))) ^ (-(1 / 80 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hψcpos _) hψ160 (by norm_num)
        _ = ψc := by rw [← Real.rpow_mul hψcpos.le]; norm_num
    exact h1.trans
      (le_mul_of_one_le_right hψcpos.le (Real.one_le_rpow hlogNZ (zero_le_one.trans hCg1)))
  have hδ1Z : KD * ρZ * (T₀.pl.manStart 1 + 4 / T₀.pl.varpiS 0) * 8 ≤ T₀.pl.psi0 1 * 1e-4 := by
    rw [hψ0Z]
    have h2 := hρTe.trans (base_exists_ring_aux_evtUse _ _ _ hNposZ (by positivity) hδ1E)
    have h4 : KD * 8 * (8e4 * (KD + 1) / ψc)⁻¹ ≤ ψc * 1e-4 := by
      rw [inv_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith only [hKD0, hψcpos]
    calc KD * ρZ * (T₀.pl.manStart 1 + 4 / T₀.pl.varpiS 0) * 8 =
          KD * 8 * (ρZ * (T₀.pl.manStart 1 + 4 / T₀.pl.varpiS 0)) := by ring
      _ ≤ KD * 8 * (8e4 * (KD + 1) / ψc)⁻¹ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := h4
  have hδ2Z : KD * ρZ * 200 ≤ 1e-10 * T₀.pl.psi0 1 ^ 2 * Real.sqrt (b.kapC * p.A0) := by
    rw [hψ0Z, hnormp]
    have hS : 0 < ψc ^ 2 * Real.sqrt 1e5 := by positivity
    have hnum : (0 : ℝ) < 200 * (KD + 1) * 10 ^ 10 := by positivity
    have h1 : ρZ ≤ (200 * (KD + 1) * 10 ^ 10 / (ψc ^ 2 * Real.sqrt 1e5))⁻¹ :=
      hρinvZ.trans ((inv_le_inv₀ hNposZ (div_pos hnum hS)).2 hδ2N)
    have h3 : KD * 200 * (200 * (KD + 1) * 10 ^ 10 / (ψc ^ 2 * Real.sqrt 1e5))⁻¹ ≤
        1e-10 * ψc ^ 2 * Real.sqrt 1e5 := by
      rw [inv_div, ← mul_div_assoc, div_le_iff₀ hnum]
      calc KD * 200 * (ψc ^ 2 * Real.sqrt 1e5) ≤ (KD + 1) * 200 * (ψc ^ 2 * Real.sqrt 1e5) := by
            gcongr; linarith only
        _ = 1e-10 * ψc ^ 2 * Real.sqrt 1e5 * (200 * (KD + 1) * 10 ^ 10) := by norm_num; ring
    calc KD * ρZ * 200 = KD * 200 * ρZ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := h3
  have hN19Z : p.firstFreeLength / Real.sqrt (b.kapC * p.A0) +
      3.8 / (T₀.pl.psi0 1 * Real.sqrt (b.kapC * p.A0)) ≤ Real.log (T₀.pl.N 1) := by
    rw [hψ0Z, hnormp]
    have h1 : p.firstFreeLength / Real.sqrt 1e5 ≤ p.firstFreeLength :=
      div_le_self (by linarith only [hLp]) (Real.one_le_sqrt.2 (by norm_num))
    have h3 : 0 ≤ 3.8 / (ψc * Real.sqrt 1e5) := by positivity
    linarith only [hN19L, h1, hL1leZ, h3]
  have hM1Z : (T₀.pl.P 1).M = Nat.ceil (1 / (1 / 80 : ℝ) ^ 2) := by unfold LayerParams.M; rw [hβZ]
  have hstJZ : steerSiteJetsConst g η hη (T₀.pl.P 1).M + b.Gbar0 + 1 ≤ T₀.gaugeL En 1 := by
    rw [hM1Z, hGformZ]
    exact hstJL.trans
      (Real.self_le_rpow_of_one_le hlogNZ (by linarith only [hC1', le_max_right C₁b 644]))
  have hCrow : Real.log (T₀.pl.N 1) ≤ T₀.gaugeL Cr 1 := by
    rw [hGformZ]; exact Real.self_le_rpow_of_one_le hlogNZ (by linarith only [hCr644])
  have hKcurvNZ : Kcurv * (1 + Real.log (T₀.pl.N 1)) ^ 2 ≤ T₀.gaugeL (rowShareExp Cr) 1 := by
    have hErow3 : Real.log (T₀.pl.N 1) ^ (3 : ℝ) ≤ T₀.gaugeL (rowShareExp Cr) 1 := by
      rw [hGformZ]
      exact Real.rpow_le_rpow_of_exponent_le hlogNZ (base_exists_ring_aux_rowShare Cr hCr644)
    refine le_trans ?_ hErow3
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1 : (1 + Real.log (T₀.pl.N 1)) ^ 2 ≤ 4 * Real.log (T₀.pl.N 1) ^ 2 := by
      nlinarith only [hlogNZ]
    calc Kcurv * (1 + Real.log (T₀.pl.N 1)) ^ 2 ≤
          Kcurv * (4 * Real.log (T₀.pl.N 1) ^ 2) := mul_le_mul_of_nonneg_left h1 hKcurv0
      _ = (4 * Kcurv) * Real.log (T₀.pl.N 1) ^ 2 := by ring
      _ ≤ Real.log (T₀.pl.N 1) * Real.log (T₀.pl.N 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hKcurvL]) (sq_nonneg _)
      _ = Real.log (T₀.pl.N 1) ^ 3 := by ring
  have h16Z : 16 * T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1 ^ 2 ≤ 1 := by
    rw [hβLZ, hGformZ, ← Real.rpow_natCast, ← Real.rpow_mul hlogpos.le,
        show Cd (1 / 80) * ((2 : ℕ) : ℝ) = 2 * Cd (1 / 80) by push_cast; ring]
    have h := base_exists_ring_aux_evtUse _ _ _ hNposZ (by norm_num) h16E
    have : (16 : ℝ) * (16 : ℝ)⁻¹ = 1 := by norm_num
    nlinarith only [h, this]
  have hbgJ0Z : steerSiteJetsConst g η hη (T₀.pl.P 1).M + baseLayerSiteJetsConst g Pr b p.N0 p.A0
      (T₀.pl.P 1).M + b.Gbar0 +
      16 * T₀.pl.N 1 ^ (-2 + 2 * T₀.betaL 1) * T₀.gaugeL Cd 1 ^ 2 ≤ T₀.gaugeL Cr 1 := by
    rw [hM1Z, hpN0, hpA0]
    linarith only [hbgJL, h16Z, hCrow]
  exact base_exists_ring_aux_records g Pr Kop hK χ₀ hχ η hη b hW N0 A0 Cr Cb Cd Cg Cε En hCrCg hCrCb
      hCdroom hCbCd hCdEn hEnCg hCgCε
    Nrow NStar hNrow hrowsCr EnFloor NEn NCd hNR hfloor NEn' hNR' L p hpN0 hpA0
      hnormp hN0p hN0rp hLp
    T₀ Λ₁ hT₀ hARZ hNStarZ hNabsZ hNexpZ hNEnZ hNEn'Z hNCdZ hLlogZ hL1leZ hNeZ hthrZ hNAZ hcoreZ
    hN4Z hN5aZ hL1f1415 hN6aZ hN6bZ hN6cZ hN7Z hN8Z hN11aZ hN11bZ hN12Z hN0G
      (by linarith only [hCr644]) h4e7Z hNpsi2Z hstJZ hN19Z hNvlZ hbgJ0Z hP1Z
    C₁b hC1r hbuilt KcB ⟨rfl, rfl⟩ hNSBZ (fun T' c t₁ hf ↦ (hAmpZ T' c t₁ hf).1)
    (fun T' c t₁ hf ↦
      (base_exists_cell_ampwin31Real g Pr Kop hK χ₀ hχ η Cr b hW p hnormp hLp T₀ _ hT₀ _ _
        _ _ hgain0 T' c t₁ hf).1)
    (base_exists_cell_svc g Pr Kop hK χ₀ hχ η Cr b hW T₀ _ _ _ _) hgain0
    (base_exists_cell_sigma g Pr Kop hK χ₀ hχ η Cr b T₀ _ _ _ _)
    thrG thrE hthrGZ hthrEZ (hLG p hnormp hN0p hN0rp hLp T₀ _ hT₀)
      (hLE p hnormp hN0p hN0rp hLp T₀ _ hT₀)
    (base_exists_cell_vlip1 g Pr Kop hK χ₀ hχ η Cr Cr (by linarith only [hCr644]) b T₀ _ _ _ _) Pbg
      (hUj p hpN0 hpA0 hnormp hN0p hN0rp hLp T₀ _ hT₀ _ _ _ _)
    Kcurv hKcurv0 hKcurvNZ (hCurv p hpN0 hpA0 hnormp hN0p hN0rp hLp T₀ _ hT₀ _ _ _ _)
      (base_exists_cell_bgjets1 g Pr Kop hK χ₀ hχ η hη Cr Cr Cd b p hnormp T₀ _ hT₀ _ _ _ _)
    (base_exists_cell_sigw1 g Pr Kop hK χ₀ hχ η Cr Cr b p hLp T₀ _ hT₀ hCg8r hLΛZ hκLZ _ _ _ _)
    (runZ cZ) cZ εR ηR ⟨hε0, hε1⟩ ⟨hη0, hη1⟩ (hf1 cZ hcDZ) (hf2 cZ hcDZ) (hf3 cZ hcDZ)
      (hf4 cZ hcDZ) (hf6 cZ hcDZ)
    ⟨hs1, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12⟩
    (KD * ρZ) (mul_nonneg hKD0 hρ0Z)
      (hDltc p hpN0 hpA0 hnormp hN0p hN0rp hLp T₀ _ hT₀ _ _ _ _) hδ1Z hδ2Z

end EulerBlowup.Ring.Tower
