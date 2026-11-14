/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth
import EulerBlowup.SolutionConstruction.FanRing.ErrVBase.ConjFactor
import EulerBlowup.SolutionConstruction.FanRing.Exceptional.FanKit
import EulerBlowup.SolutionConstruction.LayerRows.FanBridge
import EulerBlowup.SolutionConstruction.LayerRows.Layer
import EulerBlowup.SolutionConstruction.LayerRows.NodeVel.TimeRows
import EulerBlowup.SolutionConstruction.LayerRows.SiteGradDisp
import EulerBlowup.SolutionConstruction.TimeRegularity.NodeRelN
import EulerBlowup.SolutionConstruction.TimeRegularity.NodeTh
import EulerBlowup.SolutionConstruction.TimeRegularity.Readout
import EulerBlowup.SolutionConstruction.TimeRegularity.Zero

public import EulerBlowup.SolutionConstruction.TimeRegularity.Succ.ForceRows
public import EulerBlowup.Layer.TimeRates.CoMovingBall
public import EulerBlowup.Layer.TimeRates.ShearDecomp
public import EulerBlowup.SolutionConstruction.LayerRows.NodeVel.Constants

/-!
# The induction step of the time regularity

The induction step (`timeRegR_succ`): `TimeRegR` at order `j` gives it at order `j + 1`, with the
derivatives of `ψ` and `xc` bounded by `PsiBar` and `XBar` and the node rows bounded uniformly in
the layer. Hence the time regularity holds at every order (`timeRegR_all`). The node, control and
reduced rows `node_deriv_bound`, `nodeRel_deriv_bound`, `controlRows_ring_succ` and
`reducedRows_ring_succ` are in `EulerBlowup.SolutionConstruction.TimeRegularity.Succ.NodeRows`,
and the force rows `forceRows_ring_succ` in
`EulerBlowup.SolutionConstruction.TimeRegularity.Succ.ForceRows`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- A bounded derivative of `ψ` is at most `PsiBar T j'`. -/
private theorem timeRegR_succ_aux_le_PsiBar (T : Tower.TowerData g κc Pr) (j' : ℕ)
    (h : ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ C) :
    ∀ t ∈ Ico 0 T.pl.Tstar, |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ PsiBar T j' := by
  obtain ⟨C, hC⟩ := h
  intro t ht
  have hbdd : BddAbove ((fun t ↦ |iteratedDerivWithin j' T.pl.ψ (Ici 0) t|) '' Ico 0 T.pl.Tstar) :=
    ⟨C, by rintro _ ⟨s, hs, rfl⟩; exact hC s hs⟩
  unfold PsiBar
  exact le_trans (le_csSup hbdd (Set.mem_image_of_mem _ ht)) (le_max_right _ _)

/-- A bounded derivative of `xc` is at most `XBar T j'`. -/
private theorem timeRegR_succ_aux_le_XBar (T : Tower.TowerData g κc Pr) (j' : ℕ)
    (h : ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ C) :
    ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ XBar T j' := by
  obtain ⟨C, hC⟩ := h
  intro t ht
  have hbdd : BddAbove ((fun t ↦ ‖iteratedDerivWithin j' T.xc (Ici 0) t‖) '' Ico 0 T.pl.Tstar) :=
    ⟨C, by rintro _ ⟨s, hs, rfl⟩; exact hC s hs⟩
  unfold XBar
  exact le_trans (le_csSup hbdd (Set.mem_image_of_mem _ ht)) (le_max_right _ _)

/-- Fan bounds of order `n + 1` give fan bounds of order `n`. -/
private theorem timeRegR_succ_aux_fan_mono (T : Tower.TowerData g κc Pr) (n : ℕ)
    (h : FanBoundsR T (n + 1)) :
    FanBoundsR T n := by
  obtain ⟨⟨C1, h1⟩, ⟨C2, h2⟩, ⟨C3, h3⟩, ⟨C4, h4⟩, ⟨C5, h5⟩, ⟨C6, h6⟩, ⟨C7, h7⟩,
      ⟨C8, h8⟩, h9, h10, h11⟩ := h
  exact ⟨⟨C1, fun i hi ↦ h1 i (by omega)⟩, ⟨C2, fun i hi ↦ h2 i (by omega)⟩,
      ⟨C3, fun i hi hi' ↦ h3 i hi (by omega)⟩,
    ⟨C4, fun i hi hi' ↦ h4 i hi (by omega)⟩, ⟨C5, fun i hi ↦ h5 i (by omega)⟩,
      ⟨C6, fun i hi ↦ h6 i (by omega)⟩,
    ⟨C7, fun i hi ↦ h7 i (by omega)⟩, ⟨C8, fun i hi ↦ h8 i (by omega)⟩, h9, h10, h11⟩

/-- `κc ≤ P_l`, `1 ≤ Aflat4 l ≤ P_l` and `10 / ψ₀ ≤ P_l`. -/
private theorem timeRegR_succ_aux_gaugeFacts4 (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β) :
    ∀ l, 1 ≤ l → κc ≤ T.gaugeL Cg l ∧ 1 ≤ T.pl.Aflat4 l ∧ T.pl.Aflat4 l ≤ T.gaugeL Cg l ∧
    10 / T.pl.psi0 l ≤ T.gaugeL Cg l := by
  intro l hl
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hmono := hSF.t_strictMono
  have ht0 := hSF.t_zero
  obtain ⟨h100, -, _, hlogmono, -, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hIl : T.pl.t l ∈ T.pl.I l := ⟨le_rfl, hmono.monotone (Nat.le_succ _)⟩
  obtain ⟨-, -, ⟨R, _, -, Kc, hH, -⟩, -, -⟩ := hT.older l hl (T.pl.t l) hIl l hl le_rfl
  have htIn0 : 0 ≤ T.pl.tIn l := by
    unfold Tower.TowerData.tIn; rw [← ht0]; exact hmono.monotone (Nat.zero_le _)
  have htlt : T.pl.tIn l < T.pl.t l := by unfold Tower.TowerData.tIn; exact hmono (by omega)
  have htInT : T.pl.tIn l < T.pl.Tstar := htlt.trans (hSF.t_lt l)
  have hc0 := hΘ.core (T.pl.tIn l) htIn0 htInT
  have hdiff : ∀ i < l, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn l)) 0 := by
    intro i hi
    obtain ⟨Cε, -, hjets⟩ := hT.jets
    exact (hjets i (T.pl.tIn l) (show T.pl.t i ≤
        T.pl.t (l - 1) from hmono.monotone (by omega)) htInT).diffθ
  have hins : T.node l (T.pl.tIn l) = T.xc (T.pl.tIn l) :=
    (hT.state l hl).1.node_ins l hl (by omega)
  obtain ⟨hAf, -, -⟩ := Tower.K0e_nbg_Aflat T l (T.pl.t l) htlt.le hc0.fderiv
      hc0.differentiableAt hdiff hins
  have hG := hH.gauge
  have hβl : 0 < (T.pl.P l).β := (T.pl.P l).β_pos
  have hβl1 : (T.pl.P l).β ≤ 1 / 80 :=
    (junkRatio_eventually_ring_aux_beta NStar Cr Cg T hT l l hl le_rfl).2.2.1
  have hNl : T.pl.N l = (T.pl.P l).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hlg1 : 1 ≤ Real.log (T.pl.P l).N := by rw [← hNl]; have := hlogmono 1 l le_rfl hl; linarith
  have hgm : (T.pl.P l).gauge (Cr (T.pl.P l).β) ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β) := by
    unfold Layer.LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlg1 (hCrle _ hβl hβl1)
  have hA := hG.Aflat
  rw [hAf] at hA
  have hγ := hG.gammaStar
  unfold Layer.LayerParams.gammaStar at hγ
  exact ⟨hG.kappa.2.1.trans hgm, hA.1, hA.2.trans hgm, hγ.trans hgm⟩

/-- The graded node rows `Kn Snd (Kn Rnd)^s` and `Kn SndGrow (Kn RndGrow)^s` are bounded
uniformly. -/
private theorem timeRegR_succ_aux_rowsUnif (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n : ℕ) (Kn : ℝ) (hKn : 1 ≤ Kn)
    (hSndle : ∀ m, 1 ≤ m → Snd Cg T n m ≤ SndGrow Cg T n m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m, 1 ≤ m → ∀ s : ℕ, s ≤ n → s ≤ Tower.m0β (T.pl.P m).β + 1 →
      Kn * SndGrow Cg T n m * (Kn * RndGrow Cg T n m) ^ s ≤ B ∧
      Kn * Snd Cg T n m * (Kn * Rnd Cg T n m) ^ s ≤ B := by
  obtain ⟨Cδ, hCδ0, hSg⟩ :=
    timeReg_layer_ring_s_cyl_6_aux_Snd_le_scale4_growV2u NStar Cr Cg K hK χ₀ hχ η T hT
        hNreg hCrle hCg n
  obtain ⟨U, hU1, hunit⟩ := Snd_scale4_ring_aux_unit NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  obtain ⟨A, hA1, henvN⟩ :=
    timeReg_layer_ring_s_cyl_6_aux_supp_envN NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle n
  have hgf := timeRegR_succ_aux_gaugeFacts4 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle
  obtain ⟨-, -, hposC, -⟩ := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have hKn0 : 0 ≤ Kn := by linarith
  have hU0 : 0 ≤ U := by linarith
  have hA0 : 0 ≤ A := by linarith
  refine ⟨Kn ^ (n + 1) * 2 ^ n * (Cδ * U + A), by positivity, fun m hm s hsn hscap ↦ ?_⟩
  obtain ⟨hNe, hN1p, -, hgauge, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  have hN1 : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hN0 : 0 < T.pl.N m := by linarith
  have hβ : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  have hβle : (T.pl.P m).β ≤ 1 / 80 := (T.pl.P m).β_le
  obtain ⟨-, -, -, hψG⟩ := hgf m hm
  have hG1 : 1 ≤ T.gaugeL Cg m :=
    (Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg m hm).2.2.1
  have hG0 : 0 ≤ T.gaugeL Cg m := zero_le_one.trans hG1
  have hGN : T.gaugeL Cg m ≤ T.pl.N m ^ ((T.pl.P m).β / 4) := hgauge
  set N := T.pl.N m
  set β := (T.pl.P m).β
  set G := T.gaugeL Cg m
  set E := envU Cg T n m
  set σ := T.pl.psi0 (m + 1) * T.pl.sigmaFlat m
  have hσ0 : 0 ≤ σ := (mul_pos (hposC m).1 (hposC m).2.2).le
  have hE1 : 1 ≤ E := fanBridge_E_rows_s_unq_4_aux_envU_one Cg T n m hNe hN1p
      (one_le_Rnd_aux_E Cg n _ (hCg _ hβ))
  have hE0 : 0 ≤ E := zero_le_one.trans hE1
  have hRnd : Rnd Cg T n m = E + σ := rfl
  have hR0 : 0 ≤ E + σ := add_nonneg hE0 hσ0
  have hcapR : β * (s : ℝ) ≤ 1 / 8 + β := by
    have h1 : (s : ℝ) ≤ (Tower.m0β β : ℝ) + 1 := by exact_mod_cast hscap
    have h2 : (Tower.m0β β : ℝ) ≤ 1 / (8 * β) := by
      have h3 : (Tower.m0β β : ℝ) ≤ (Nat.floor (1 / (8 * β)) : ℝ) := by
        unfold Tower.m0β; exact_mod_cast Nat.sub_le _ _
      exact h3.trans (Nat.floor_le (by positivity))
    calc β * (s : ℝ) ≤ β * ((Tower.m0β β : ℝ) + 1) := mul_le_mul_of_nonneg_left h1 hβ.le
      _ ≤ β * (1 / (8 * β) + 1) := mul_le_mul_of_nonneg_left (by linarith) hβ.le
      _ = 1 / 8 + β := by field_simp
  have hsplit : (E + σ) ^ s ≤ 2 ^ s * (E ^ s + σ ^ s) := by
    rcases le_total E σ with h | h
    · calc (E + σ) ^ s ≤ (2 * σ) ^ s := pow_le_pow_left₀ hR0 (by linarith) s
        _ = 2 ^ s * σ ^ s := mul_pow _ _ _
        _ ≤ 2 ^ s * (E ^ s + σ ^ s) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hE0 _)) (by positivity)
    · calc (E + σ) ^ s ≤ (2 * E) ^ s := pow_le_pow_left₀ hR0 (by linarith) s
        _ = 2 ^ s * E ^ s := mul_pow _ _ _
        _ ≤ 2 ^ s * (E ^ s + σ ^ s) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hσ0 _)) (by positivity)
  have hNs : (N ^ (3 / 4 * β)) ^ s = N ^ (3 / 4 * β * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
  have hRG : RndGrow Cg T n m ^ s = (E + σ) ^ s * N ^ (3 / 4 * β * s) := by
    change (Rnd Cg T n m * N ^ (3 / 4 * β)) ^ s = _
    rw [mul_pow, hRnd, hNs]
  have hSgrow : SndGrow Cg T n m ≤ Cδ * (N ^ (-2 + 4 * β) * G) := by
    have h := hSg m hm hψG
    change Rnd Cg T n m * N ^ (-2 + 11 / 4 * β) * G ^ 2 ≤ _
    rw [hRnd]; exact h
  have hSgrow0 : 0 ≤ SndGrow Cg T n m := by
    change 0 ≤ Rnd Cg T n m * N ^ (-2 + 11 / 4 * β) * G ^ 2
    rw [hRnd]; exact mul_nonneg (mul_nonneg hR0 (Real.rpow_nonneg hN0.le _)) (sq_nonneg _)
  have hEs : E ^ s ≤ U * N ^ (β / 8) := hunit m hm s (by omega)
  have hexp : N ^ (-2 + 4 * β) * G * N ^ (β / 8) * N ^ (3 / 4 * β * s) ≤ 1 := by
    calc N ^ (-2 + 4 * β) * G * N ^ (β / 8) * N ^ (3 / 4 * β * s)
        ≤ N ^ (-2 + 4 * β) * N ^ (β / 4) * N ^ (β / 8) * N ^ (3 / 4 * β * s) := by gcongr
      _ = N ^ (-2 + 4 * β + β / 4 + β / 8 + 3 / 4 * β * s) := by cas
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by nlinarith [hcapR])
  have hT1 : SndGrow Cg T n m * E ^ s * N ^ (3 / 4 * β * s) ≤ Cδ * U := by
    calc SndGrow Cg T n m * E ^ s * N ^ (3 / 4 * β * s)
        ≤ (Cδ * (N ^ (-2 + 4 * β) * G)) * (U * N ^ (β / 8)) * N ^ (3 / 4 * β * s) := by
          gcongr
      _ = Cδ * U * (N ^ (-2 + 4 * β) * G * N ^ (β / 8) * N ^ (3 / 4 * β * s)) := by ring
      _ ≤ Cδ * U * 1 := mul_le_mul_of_nonneg_left hexp (mul_nonneg hCδ0 hU0)
      _ = Cδ * U := mul_one _
  have hT2 : SndGrow Cg T n m * σ ^ s * N ^ (3 / 4 * β * s) ≤ A := by
    have h := henvN m hm s hsn
    have hNn : N ^ (3 / 4 * β * s) ≤ N ^ (3 / 4 * β * n) :=
      Real.rpow_le_rpow_of_exponent_le hN1
        (by have hs' : (s : ℝ) ≤ n := (by exact_mod_cast hsn); nlinarith [hβ.le])
    have hNprev : 1 ≤ T.pl.N (m - 1) := hN1p
    have h2s : σ ^ s ≤ (2 * σ) ^ s := pow_le_pow_left₀ hσ0 (by linarith) s
    have hA32 : A * N ^ (-(3 / 2 : ℝ)) ≤ A := by
      have : N ^ (-(3 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
      exact (mul_le_mul_of_nonneg_left this hA0).trans (le_of_eq (mul_one _))
    calc SndGrow Cg T n m * σ ^ s * N ^ (3 / 4 * β * s)
        ≤ SndGrow Cg T n m * (2 * σ) ^ s * (N ^ (3 / 4 * β * n) * T.pl.N (m - 1)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h2s hSgrow0)
              (hNn.trans (le_mul_of_one_le_right (Real.rpow_nonneg hN0.le _) hNprev))
            (Real.rpow_nonneg hN0.le _) (mul_nonneg hSgrow0 (pow_nonneg (by linarith) _))
      _ = (E + σ) * N ^ (-2 + 11 / 4 * β) * G ^ 2 * N ^ (3 / 4 * β * n) * T.pl.N (m - 1) *
          (2 * σ) ^ s := by
          change Rnd Cg T n m * N ^ (-2 + 11 / 4 * β) * G ^ 2 * (2 * σ) ^ s *
              (N ^ (3 / 4 * β * n) * T.pl.N (m - 1)) = _
          rw [hRnd]; ring
      _ ≤ A * N ^ (-(3 / 2 : ℝ)) := h
      _ ≤ A := hA32
  have hKs : Kn ^ (s + 1) ≤ Kn ^ (n + 1) := pow_le_pow_right₀ hKn (by omega)
  have h2s : (2 : ℝ) ^ s ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hsn
  have hgrowth : Kn * SndGrow Cg T n m * (Kn * RndGrow Cg T n m) ^ s ≤
      Kn ^ (n + 1) * 2 ^ n * (Cδ * U + A) := by
    rw [mul_pow, hRG]
    calc Kn * SndGrow Cg T n m * (Kn ^ s * ((E + σ) ^ s * N ^ (3 / 4 * β * s)))
        = Kn ^ (s + 1) * (SndGrow Cg T n m * (E + σ) ^ s * N ^ (3 / 4 * β * s)) := by ring
      _ ≤ Kn ^ (s + 1) * (SndGrow Cg T n m * (2 ^ s * (E ^ s + σ ^ s)) * N ^ (3 / 4 * β * s)) := by
          gcongr
      _ = Kn ^ (s + 1) * 2 ^ s * (SndGrow Cg T n m * E ^ s * N ^ (3 / 4 * β * s) +
          SndGrow Cg T n m * σ ^ s * N ^ (3 / 4 * β * s)) := by ring
      _ ≤ Kn ^ (n + 1) * 2 ^ n * (Cδ * U + A) := by
          gcongr
  have hRG1 : Rnd Cg T n m ≤ RndGrow Cg T n m := by
    change Rnd Cg T n m ≤ Rnd Cg T n m * N ^ (3 / 4 * β)
    rw [hRnd]; exact le_mul_of_one_le_right hR0 (Real.one_le_rpow hN1 (by positivity))
  have hRnd0 : 0 ≤ Rnd Cg T n m := by rw [hRnd]; exact hR0
  have hparked : Kn * Snd Cg T n m * (Kn * Rnd Cg T n m) ^ s ≤
      Kn * SndGrow Cg T n m * (Kn * RndGrow Cg T n m) ^ s :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hSndle m hm) hKn0)
      (pow_le_pow_left₀ (mul_nonneg hKn0 hRnd0) (mul_le_mul_of_nonneg_left hRG1 hKn0) s)
      (pow_nonneg (mul_nonneg hKn0 hRnd0) _) (mul_nonneg hKn0 hSgrow0)
  exact ⟨hgrowth, hparked.trans hgrowth⟩

/-- The nodes have derivatives up to order `n + 1` bounded uniformly in the layer. -/
private theorem timeRegR_succ_aux_nodeUnif (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n : ℕ) (Kn : ℝ) (hKn : 1 ≤ Kn)
    (hSndle : ∀ m, 1 ≤ m → Snd Cg T n m ≤ SndGrow Cg T n m)
    (X : ℕ → ℝ) (hxcRows : ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X j')
    (hnodeRel : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * Snd Cg T n m) * (Kn * Rnd Cg T n m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * SndGrow Cg T n m) * (Kn * RndGrow Cg T n m) ^ (j' - 1)))
    (hcrude : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n + 1 → ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ C)
    (hbase : ∀ j' ≤ n + 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' (T.node 0) (Ici (T.pl.tIn 0)) t‖ ≤ C)
    (C₀ : ℝ) (hval : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, T.pl.tIn m ≤ t → ‖T.node m t‖ ≤ C₀) :
    ∀ j' ≤ n + 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, T.pl.tIn m ≤ t →
    ‖iteratedDerivWithin j' (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ C := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  intro j' hj'
  rcases Nat.eq_zero_or_pos j' with h0 | hj1
  · subst h0; exact ⟨C₀, fun t ht m htin ↦ by rw [iteratedDerivWithin_zero]; exact hval t ht m htin⟩
  obtain ⟨B, hB0, hB⟩ := timeRegR_succ_aux_rowsUnif NStar Cr Cg K hK χ₀ hχ η T hT hΘ hNreg hCrle hCg
      n Kn hKn hSndle
  obtain ⟨l₀, hl₀⟩ := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).exceptional j'
  obtain ⟨Cb, hCb⟩ := hbase j' hj'
  have hcr : ∀ m : ℕ, ∃ C : ℝ, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ C := by
    intro m
    rcases Nat.eq_zero_or_pos m with hm0 | hm
    · exact ⟨0, fun h ↦ absurd h (by omega)⟩
    · obtain ⟨C, hC⟩ := hcrude m hm j' hj1 hj'; exact ⟨C, fun _ ↦ hC⟩
  choose Cc hCc using hcr
  obtain ⟨Ch, hCh⟩ : ∃ Ch : ℝ, Ch = ∑ i ∈ Finset.range l₀, |Cc i| := ⟨_, rfl⟩
  have hCh0 : 0 ≤ Ch := by rw [hCh]; exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hChle : ∀ m, m < l₀ → |Cc m| ≤ Ch := fun m hm ↦ by
    rw [hCh]
    exact Finset.single_le_sum (f := fun i ↦ |Cc i|) (fun i _ ↦ abs_nonneg _)
     (Finset.mem_range.2 hm)
  refine ⟨X j' + B + Ch + |Cb|, fun t ht m htin ↦ ?_⟩
  have hX0 : 0 ≤ X j' := le_trans (norm_nonneg _) (hxcRows j' hj' t ht)
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    exact (hCb t ht).trans (by linarith [le_abs_self Cb, abs_nonneg Cb])
  have hrel : ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ B + Ch := by
    rcases Nat.lt_or_ge m l₀ with hlt | hge
    · exact ((hCc m hm t ht htin).trans (le_abs_self _)).trans (by linarith [hChle m hlt])
    · have hcap : j' ≤ Tower.m0β (T.pl.P m).β := hl₀ m hge
      obtain ⟨hP, hG⟩ := hnodeRel m hm j' hj1 hj' (by omega) t ht htin
      obtain ⟨h1, h2⟩ := hB m hm (j' - 1) (by omega) (by omega)
      rcases le_or_gt (T.pl.t m) t with htm | htm
      · exact ((hP htm).trans h2).trans (by linarith)
      · exact ((hG htm).trans h1).trans (by linarith)
  have htIn0 : 0 ≤ T.pl.tIn m := by
    have := hSF.t_strictMono.monotone (Nat.zero_le (m - 1)); rw [hSF.t_zero] at this; exact this
  set S : Set ℝ := Ico (T.pl.tIn m) T.pl.Tstar with hSdef
  have htS : t ∈ S := ⟨htin, ht.2⟩
  have hUS : UniqueDiffOn ℝ S := uniqueDiffOn_Ico _ _
  have hnodeS : ContDiffOn ℝ ∞ (T.node m) S := (hΘ.node m).mono fun u hu ↦ ⟨hu.1, hu.2⟩
  have hxcS : ContDiffOn ℝ ∞ T.xc S := hΘ.xc.mono fun u hu ↦ ⟨htIn0.trans hu.1, hu.2⟩
  have hrelS : ContDiffOn ℝ ∞ (T.nodeRel m) S := hnodeS.sub hxcS
  have hsetEq : Ici (T.pl.tIn m) =ᶠ[𝓝 t] S := by
    filter_upwards [Iio_mem_nhds ht.2] with u hu
    exact propext ⟨fun h ↦ ⟨h, hu⟩, fun h ↦ h.1⟩
  have hcg : ∀ f : ℝ → R2, iteratedDerivWithin j' f (Ici (T.pl.tIn m)) t =
      iteratedDerivWithin j' f S t := fun f ↦ by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_congr_set hsetEq]
  have hfun : T.node m = T.xc + T.nodeRel m := by
    funext u; change T.node m u = T.xc u + (T.node m u - T.xc u); abel
  have hadd : iteratedDerivWithin j' (T.node m) S t = iteratedDerivWithin j' T.xc S t +
      iteratedDerivWithin j' (T.nodeRel m) S t := by
    rw [hfun]
    exact iteratedDerivWithin_add htS hUS ((hxcS t htS).of_le (by exact_mod_cast le_top))
        ((hrelS t htS).of_le (by exact_mod_cast le_top))
  have hxcEq : iteratedDerivWithin j' T.xc S t = iteratedDerivWithin j' T.xc (Ici 0) t := by
    rcases eq_or_lt_of_le ht.1 with h00 | hpos
    · have h0 : T.pl.tIn m = 0 := le_antisymm (h00 ▸ htin) htIn0
      have hset0 : S =ᶠ[𝓝 t] Ici (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds ht.2] with u hu
        rw [hSdef, h0]; exact propext ⟨fun h ↦ h.1, fun h ↦ ⟨h, hu⟩⟩
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedFDerivWithin_congr_set hset0]
    · have hAt : ContDiffAt ℝ ∞ T.xc t :=
        (hΘ.xc.mono (fun u hu ↦ ⟨hu.1.le, hu.2⟩ : Ioo 0 T.pl.Tstar ⊆ Ico 0 T.pl.Tstar)).contDiffAt
          (Ioo_mem_nhds hpos ht.2)
      rw [iteratedDerivWithin_eq_iteratedDeriv hUS (hAt.of_le (by exact_mod_cast le_top)) htS,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
          (hAt.of_le (by exact_mod_cast le_top)) ht.1]
  rw [hcg (T.node m), hadd, hxcEq, ← hcg (T.nodeRel m)]
  calc ‖iteratedDerivWithin j' T.xc (Ici 0) t +
        iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖
      ≤ ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ +
        ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ := norm_add_le _ _
    _ ≤ X j' + (B + Ch) := add_le_add (hxcRows j' hj' t ht) hrel
    _ ≤ X j' + B + Ch + |Cb| := by linarith [abs_nonneg Cb]

/-- The normal node rows of `nodeRelN_deriv_bound` pass from the constant `Kn₀` to any
`Kn ≥ Kn₀`. -/
private theorem timeRegR_succ_aux_NNmono (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (n : ℕ)
    (Kn₀ Kn : ℝ) (hKn₀ : 0 ≤ Kn₀) (hKn : Kn₀ ≤ Kn) (m : ℕ) (hm : 1 ≤ m) (L bbar bbar' : ℝ)
    (hL : SolutionConstruction.Reg.rate T.pl Cg m ≤ L)
    (hb : 0 ≤ bbar) (hb' : 0 ≤ bbar') (j' : ℕ) (t : ℝ)
    (h : (T.pl.t m ≤ t → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
      (Ici (T.pl.tIn m)) t| ≤
        (Kn₀ * SndN T m) * (Kn₀ *
          (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T n m)) ^ j') ∧
      (t < T.pl.t m → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
        (Ici (T.pl.tIn m)) t| ≤
        (Kn₀ * SndNGrow Cg T m) *
          (Kn₀ * (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T n m)) ^ j')) :
    (T.pl.t m ≤ t → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
      (Ici (T.pl.tIn m)) t| ≤
        (Kn * SndN T m) * (Kn * (L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T n m)) ^ j') ∧
      (t < T.pl.t m → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
        (Ici (T.pl.tIn m)) t| ≤
        (Kn * SndNGrow Cg T m) * (Kn *
          (L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T n m)) ^ j') := by
  obtain ⟨hP, hG⟩ := h
  obtain ⟨h100, -, hN1, hlogmono, -, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  have hKn0 : 0 ≤ Kn := hKn₀.trans hKn
  have hN0 : 0 ≤ T.pl.N m := zero_le_one.trans (hN1 m)
  have hRnd1 : 1 ≤ Rnd Cg T n m := one_le_Rnd NStar Cr Cg T hT hCg n m hm
  have hRnd0 : 0 ≤ Rnd Cg T n m := zero_le_one.trans hRnd1
  have hRndG0 : 0 ≤ RndGrow Cg T n m := by
    unfold RndGrow; exact mul_nonneg hRnd0 (Real.rpow_nonneg hN0 _)
  have hSN0 : 0 ≤ SndN T m := by
    unfold SndN; exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hN0 _)
  have hSNG0 : 0 ≤ SndNGrow Cg T m := by
    unfold SndNGrow; exact mul_nonneg (Real.rpow_nonneg hN0 _) (sq_nonneg _)
  have hrate : 0 ≤ SolutionConstruction.Reg.rate T.pl Cg m := by
    have hlog : 1 ≤ Real.log (T.pl.N m) :=
      le_trans (by norm_num) (h100.trans (hlogmono 1 m le_rfl hm))
    unfold SolutionConstruction.Reg.rate Tower.TowerData.gaugeJ
    exact add_nonneg (Real.rpow_nonneg (le_trans zero_le_one hlog) _) (Real.sqrt_nonneg _)
  have hL0 : 0 ≤ L := hrate.trans hL
  have hX0 : 0 ≤ L + bbar * Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T n m := by positivity
  have hX0' : 0 ≤ L + bbar' * Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T n m := by positivity
  constructor
  · intro htm
    refine (hP htm).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right hKn hSN0)
      (pow_le_pow_left₀ (mul_nonneg hKn₀ hX0) (mul_le_mul_of_nonneg_right hKn hX0) j')
      (pow_nonneg (mul_nonneg hKn₀ hX0) _) (mul_nonneg hKn0 hSN0)
  · intro htm
    refine (hG htm).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right hKn hSNG0)
      (pow_le_pow_left₀ (mul_nonneg hKn₀ hX0') (mul_le_mul_of_nonneg_right hKn hX0') j')
      (pow_nonneg (mul_nonneg hKn₀ hX0') _) (mul_nonneg hKn0 hSNG0)

/-- The induction step of the time regularity: `TimeRegR` at order `j` gives it at order `j + 1`. -/
private theorem timeRegR_succ (NStar Cr Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNregR : ∀ β : ℝ, 0 < β → NthrRegR g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hNrateR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrRatesRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNssR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrSSRing g K Pr χ₀ (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) β (Cr β)
        (hCr0 β hβ).le ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hNdispR : ∀ β : ℝ, 0 < β → NthrDispRing g K hK Pr Cr Cg χ₀ hχ β ≤ NStar β)
    (hNnodeThR : ∀ β : ℝ, 0 < β → Layer.NthrNodeThRing g Pr Cg β ≤ NStar β)
(hNprofR : ∀ β : ℝ, 0 < β →
    NthrProfR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) β ≤ NStar β)
    (hSndle : ∀ n m : ℕ, 1 ≤ m → Snd Cg T n m ≤ SndGrow Cg T n m)
    (hθΓ : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l, (T.pl.P i).thetaPark * T.gaugeL Cg i) ≤ b.Gbar0)
    (hNdispValR : ∀ β : ℝ, 0 < β →
      NthrDispValRing g K hK Pr β (max (Cr β) 0) (max (Cg β) 0) (le_max_right _ _)
      (le_max_right _ _) χ₀ hχ
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) ≤ NStar β)
    (hNnodeNormalR : ∀ β : ℝ, 0 < β →
      NthrNodeNormalRing g K hK Pr β (max (Cr β) 0) (le_max_right _ _) χ₀ hχ ≤ NStar β)
    (hNsaR : ∀ (n : ℕ) (β : ℝ) (hβ : 0 < β), n ≤ Tower.m0β β + 2 →
      NthrSiteAmpsRing g Pr β (Cr β) hβ n ≤ NStar β)
    (hbox : ∀ m : ℕ, 1 ≤ m → T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
      min (1 / 8) (g.R₀ / 16))
    (hVel0 : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin 1 (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ T.pl.N (m - 1))
    (j : ℕ) (hj : TimeRegR Cr Cg K hK χ₀ hχ η b T j) :
    TimeRegR Cr Cg K hK χ₀ hχ η b T (j + 1) := by
  classical
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hΨ1 : ∀ i, 1 ≤ PsiMax T i := one_le_PsiMax T
  have hΨmono : Monotone (PsiMax T) := timeRegR_zero_aux_PsiMax_mono T
  have hX0 : ∀ i, 0 ≤ XMax T i := XMax_nonneg T
  have hXmono : Monotone (XMax T) := timeRegR_zero_aux_XMax_mono T
  have hxc : ∀ k, ContDiffOn ℝ ∞ T.xc (Icc 0 (T.pl.t (k + 1))) :=
    timeRegR_zero_aux_xc_prefix NStar Cr Cg K hK χ₀ hχ T hT hΘ
  have hnodeNew : ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin (j + 2) T.xc (Ici 0) t‖ ≤ C :=
    node_deriv_bound NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hj
  have hnode : ∀ j', 1 ≤ j' → j' ≤ (j + 1) + 1 → ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ XBar T j' := by
    intro j' hj1 hj2 t ht
    rcases Nat.lt_or_ge j' (j + 2) with hlt | hge
    · exact hj.node j' hj1 (by omega) t ht
    · obtain rfl : j' = j + 2 := by omega
      exact timeRegR_succ_aux_le_XBar T (j + 2) hnodeNew t ht
  have hxc0 : ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin 0 T.xc (Ici 0) t‖ ≤ XBar T 0 := by
    refine timeRegR_succ_aux_le_XBar T 0 ⟨1e-7 * g.r₀, fun t ht ↦ ?_⟩
    rw [iteratedDerivWithin_zero]
    exact ((node_near_ring NStar Cr Cg thr4 Kc hKc hNring hCg T hT).2 t ht).1
  have hxcBar : ∀ j' ≤ j + 2, ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤
      XBar T j' := by
    intro j' hj' t ht
    rcases Nat.eq_zero_or_pos j' with h0 | hpos
    · subst h0; exact hxc0 t ht
    · exact hnode j' hpos (by omega) t ht
  have hxcRows : ∀ j' ≤ j + 2, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ XMax T j' :=
    fun j' hj' t ht ↦ (hxcBar j' hj' t ht).trans (apply_le_supUpTo (XBar T) j' 0 j' le_rfl)
  have hsiteRowsJ : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k j := hj.siteRows
  have hSk : ∃ CS : ℝ, 0 ≤ CS ∧ ∀ k, 1 ≤ k →
      ContDiffOn ℝ ∞ (sk η T k) (Icc (T.pl.t k) (T.pl.t (k + 1))) ∧
      (∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), |sk η T k u| ≤ 1 / 2) ∧
      ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
        Kit.Weight.Bdd (CS * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun m ↦ T.pl.varpiS k ^ m) (j + 1)
          (sk η T k) (Icc a' b') :=
    sk_rows_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hj.fan (XMax T) hX0 (fun j' hj' ↦
      hxcRows j' (by omega)) hsiteRowsJ
  have hfanJ : FanBoundsR T j := timeRegR_succ_aux_fan_mono T j hj.fan
  have hEJ := fanBridge_E_rows NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hΘ.core j hj.sites
    (PsiMax T) (XMax T) hj.base hxc (fun j' hj' ↦ hxcRows j' (by omega)) hsiteRowsJ
  have hElayers : ∃ CE : ℝ, 0 ≤ CE ∧ ∀ k, 1 ≤ k →
      (∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) →
        ContDiffOn ℝ ∞ (fun u ↦ MgradLayers T k u) (Icc a' b')) ∧
      ∀ a' b', T.pl.t k < a' → a' < b' → b' < T.pl.t (k + 1) → ∀ i i' : Fin 2,
        Kit.Weight.Bdd (CE * T.pl.psi0 (k + 1) * T.pl.varpiS k) (fun m ↦ T.pl.varpiS k ^ m) (j + 1)
          (fun s ↦ inner ℝ (e i) ((MgradLayers T k s) (e i'))) (Icc a' b') := by
    obtain ⟨C, hC0, hE⟩ := hEJ.2.1
    choose Cw hCw using fun a ↦ SolutionConstruction.fan_sched_aux_Uvarpi NStar T.pl hT.toCore a
    refine ⟨C * supUpTo (fun a ↦ max (Cw a) 0) (j + 1) 0,
        mul_nonneg hC0 (le_supUpTo _ _ _), fun k hk ↦
      ⟨fun a' b' ha hab hb ↦
        (hE k hk k le_rfl a' b' ha hab hb k hk (by omega) (fun h ↦ absurd h (by omega))).1, ?_⟩⟩
    intro a' b' ha hab hb i i'
    have h :=
      (hE k hk k le_rfl a' b' ha hab hb k hk (by omega) (fun h ↦ absurd h (by omega))).2 i i'
    rw [min_self] at h
    have hψϖ := SolutionConstruction.fan_sched_aux_pos NStar T.pl hT.toCore k
    have hF0 : 0 ≤ C * T.pl.psi0 (k + 1) * T.pl.varpiS k :=
      mul_nonneg (mul_nonneg hC0 hψϖ.1.le) hψϖ.2.le
    intro m hm x hx
    have hU : T.pl.Ufan k k m ≤ supUpTo (fun a ↦ max (Cw a) 0) (j + 1) 0 * T.pl.varpiS k ^ m :=
      (hCw m k k le_rfl).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (apply_le_supUpTo (fun a ↦ max (Cw a) 0) (j + 1) 0 m hm))
          (pow_nonneg hψϖ.2.le m))
    calc |iteratedDerivWithin m (fun s ↦ inner ℝ (e i) ((MgradLayers T k s) (e i'))) (Icc a' b') x|
        ≤ C * T.pl.psi0 (k + 1) * T.pl.varpiS k * T.pl.Ufan k k m := h m hm x hx
      _ ≤ C * T.pl.psi0 (k + 1) * T.pl.varpiS k *
          (supUpTo (fun a ↦ max (Cw a) 0) (j + 1) 0 * T.pl.varpiS k ^ m) :=
          mul_le_mul_of_nonneg_left hU hF0
      _ = C * supUpTo (fun a ↦ max (Cw a) 0) (j + 1) 0 * T.pl.psi0 (k + 1) * T.pl.varpiS k *
          T.pl.varpiS k ^ m := by ring
  have hψex := controlRows_ring_succ NStar Cr Cg K hK χ₀ hχ η T hT hΘ j (PsiBar T) (one_le_PsiBar T)
      hj.control hj.reduced hj.fan hElayers hSk
  have hcontrol : ∀ j' ≤ (j + 1) + 1, ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ PsiBar T j' :=
    fun j' hj' ↦ timeRegR_succ_aux_le_PsiBar T j' (hψex j' hj')
  have hctrl : ∀ j' ≤ j + 2, ∀ t ∈ Ico 0 T.pl.Tstar,
      |iteratedDerivWithin j' T.pl.ψ (Ici 0) t| ≤ PsiMax T j' :=
    fun j' hj' t ht ↦ (hcontrol j' hj' t ht).trans (apply_le_supUpTo (PsiBar T) j' 1 j' le_rfl)
  have hsteerNew := steerRowsKin_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ (j + 1)
    (fun i hi1 hi2 t ht ↦ (hctrl i (by omega) t ht).trans (hΨmono hi2))
    (fun i hi1 hi2 t ht ↦ (hxcRows i (by omega) t ht).trans (hXmono hi2))
  have hsteerKin : ∀ j' ≤ (j + 1), ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
    cnorm k (SolutionConstruction.Designed.dtj j' T.omSt t) ≤
      ENNReal.ofReal (EsteerKinR g b η (PsiMax T) (XMax T) j' k) ∧
    ∀ i : Fin 2, cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
      ENNReal.ofReal (EsteerKinR g b η (PsiMax T) (XMax T) j' k) := by
    intro j' hj' k t ht
    rcases Nat.lt_or_ge j' (j + 1) with hlt | hge
    · exact hj.steerKin j' (by omega) k t ht
    · obtain rfl : j' = j + 1 := by omega
      exact hsteerNew k t ht
  have hsteerResNew := steerRowsRes_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ j
    (fun i hi1 hi2 t ht ↦ (hctrl i hi2 t ht).trans (hΨmono hi2))
    (fun i hi1 hi2 t ht ↦ (hxcRows i (by omega) t ht).trans (hXmono hi2)) hj.gamBar_le
  have hsteerRes : ∀ j' : ℕ, j' + 1 ≤ (j + 1) → ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
    cnorm k (SolutionConstruction.Designed.dtj j' (Designed.fSteerPhi T) t) ≤
      ENNReal.ofReal (EsteerR g b η (PsiMax T) (XMax T) j' k) ∧
    cnorm k (SolutionConstruction.Designed.dtj j' (Designed.rSt T) t) ≤
      ENNReal.ofReal (EsteerR g b η (PsiMax T) (XMax T) j' k) := by
    intro j' hj' k t ht
    rcases Nat.lt_or_ge (j' + 1) (j + 1) with hlt | hge
    · exact hj.steerRes j' (by omega) k t ht
    · obtain rfl : j' = j := by omega
      exact hsteerResNew k t ht
  have hρ : ∃ Kρ : ℝ, 0 ≤ Kρ ∧ ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ‖T.nodeRel m t‖ ≤ Kρ * T.pl.N m ^ (-2 + 2 * T.betaL m) * T.gaugeL Cg m :=
    ⟨1, zero_le_one, fun m hm t ht htin ↦ by
      rw [one_mul]; exact nodeVelW2_prefix_dist1 NStar Cr Cg T hT m hm t ⟨htin, ht.2⟩⟩
  have hNR := nodeRel_deriv_bound NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hj
    (fun j' hj' k t ht i ↦ by rw [← cnorm_eq_cm24]; exact (hsteerKin j' hj' k t ht).2 i) hρ
  have hnodeRel : ∃ Kn : ℝ, 1 ≤ Kn ∧ ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ (j + 1) + 1 →
      j' ≤ Tower.m0β (T.pl.P m).β + 2 → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
    (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
      (Kn * Snd Cg T (j + 1) m) * (Kn * Rnd Cg T (j + 1) m) ^ (j' - 1)) ∧
    (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
      (Kn * SndGrow Cg T (j + 1) m) * (Kn * RndGrow Cg T (j + 1) m) ^ (j' - 1)) := hNR.1
  have hnodeRelCrude : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ (j + 1) + 1 →
      ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
    ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤ C := hNR.2
  have hbase : ∀ j' ≤ (j + 1) + 1, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
    Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
      if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
      ENNReal.ofReal (CbaseRT Pr g b κc T (PsiMax T) (XMax T) j' k) ∧
    Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
      if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
      ENNReal.ofReal (CbaseRT Pr g b κc T (PsiMax T) (XMax T) j' k) ∧
    ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (3 * g.r₀ / 4)) k
      (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
        ENNReal.ofReal (CbaseRT Pr g b κc T (PsiMax T) (XMax T) j' k) :=
    timeReg_succ_base_ring NStar Cr Cg K hK χ₀ hχ η T hT (j + 1) (PsiMax T) (XMax T)
      hctrl hxc hxcRows
  have hXc1 : ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin 1 T.xc (Ici 0) t‖ ≤ 1 :=
    timeRegR_zero_aux_xc1 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hT.siteSpeed
  have hnodeC : ∀ k i : ℕ, i ≤ k → ContDiffOn ℝ ∞ (T.node i) (Icc (T.pl.tIn i) (T.pl.t (k + 1))) :=
    fun k i _ ↦
    (hΘ.node i).mono fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 (hSF.t_lt (k + 1))⟩
  have hcur := SolutionConstruction.fan_currency NStar T.pl hT.toCore
  have htilt1 : ∃ C : ℝ, ∀ i ≤ j + 1, ∀ k, 1 ≤ k → ∀ t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)),
      t' < T.pl.Tstar →
      |iteratedDerivWithin i (T.pl.tauTilt 0) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc 0 k,
          T.pl.psi0 (m + 1) * T.pl.varpiS m ^ i := by
    obtain ⟨C, hC⟩ := hj.fan.tilt
    exact ⟨C, fun i hi k hk t' ht' hT' ↦ hC i hi k hk 0 (Nat.zero_le _) t' ht' hT'⟩
  have herr1 := fanBridge_errG_base_rows NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle thr4
      Kc hKc hNring hCg
    hΘ.cutR hNreg j j le_rfl hj.sites hfanJ hxc (j + 1) (by omega) htilt1
  have hgenJ1 : T.pl.GenRows (j + 1) :=
    genRows_of_fan_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ (j + 1) hj.fan herr1
  have hnodeThJ := nodeTh_rows_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hj.sites (PsiMax T) (XMax T)
      hsiteRowsJ hj.base hj.bg hNnodeThR
  have hgamCJ := gamC_rows_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hθΓ hnodeThJ
  have hkapJ := kapEff_rows_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ j (XMax T) (fun j' hj' ↦
      hxcRows j' (by omega)) hsiteRowsJ hgamCJ
  have hEOm := eom_of_kap_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ (j + 1) hj.fan hkapJ
  have hΩtop := fan_step_ring_s_for_3_aux_shear NStar Cr Cg K hK χ₀ hχ η T hT hΘ hΘ.core
      (j + 1) hj.fan hcur
    (fanBridge_base_shear NStar Cr Cg K hK χ₀ hχ η T hT) hEOm
  have hΩ2 : ∃ KΩ : ℝ, 0 ≤ KΩ ∧ ∀ m : ℕ, 1 ≤ m →
      (∀ a ≤ (j + 1) + 1, ∀ k₁, 1 ≤ k₁ → m ≤ k₁ → ∀ s ∈ Ico (T.pl.t k₁) (T.pl.t (k₁ + 1)),
        s < T.pl.Tstar →
          |iteratedDerivWithin a (T.pl.Omega m) (Ici 0) s| ≤
              KΩ * T.pl.sigmaFlat m * T.pl.Ufan m k₁ a) := by
    obtain ⟨C0, hC0⟩ := hj.fan.shear
    obtain ⟨C1, hC1⟩ := hΩtop
    obtain ⟨-, -, hposC, -⟩ := SolutionConstruction.fan_currency NStar T.pl hT.toCore
    refine ⟨max (max C0 C1) 0, le_max_right _ _, fun m hm a ha k₁ hk₁ hmk s hs hsT ↦ ?_⟩
    have hnn : 0 ≤ T.pl.sigmaFlat m * T.pl.Ufan m k₁ a :=
      mul_nonneg (hposC m).2.2.le
        ((SolutionConstruction.fan_sched NStar T.pl hT.toCore).U_pos m k₁ a hmk).le
    rcases Nat.lt_or_ge a ((j + 1) + 1) with hlt | hge
    · refine (hC0 a (by omega) k₁ hk₁ m hmk s hs hsT).trans ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hnn
    · obtain rfl : a = (j + 1) + 1 := by omega
      refine (hC1 k₁ hk₁ m hmk s hs).trans ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hnn
  have hX1 : XMax T 1 + 1 ≤ T.pl.N 0 :=
    (timeRegR_zero_aux_node_base NStar Cr Cg K hK χ₀ hχ T hT hΘ hXc1).2
  have hprof := timeRegR_zero_aux_prof NStar Cr Cg η T hT hNprofR
  obtain ⟨CS, hCS0, hS4⟩ := timeRegR_zero_aux_S4 NStar Cr Cg K hK χ₀ hχ η T hT hΘ (j + 1)
  obtain ⟨Kn₁, hKn₁, hnodeRel₁⟩ := hNR.1
  have hϖ85 : ∀ k, T.pl.varpiS k ≤ 8 / 5 * T.pl.N k := varpiS_le_N_ring NStar Cr Cg T hT
  have hramp85 := timeRegR_zero_aux_ramp85 NStar Cr Cg T hT hϖ85
  have hNN := nodeRelN_deriv_bound NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hj
    (timeRegR_zero_aux_thrN NStar Cr Cg K hK χ₀ hχ T hT hNnodeNormalR)
      (timeRegR_zero_aux_thrD NStar Cr Cg K hK χ₀ hχ T hT hNdispValR)
    hNR.1 ⟨CS, hCS0, hS4⟩ hbox hramp85
  obtain ⟨Kn₂, hKn₂, hNNrows⟩ := hNN
  obtain ⟨Kn, hKnDef⟩ : ∃ Kn : ℝ, Kn = max Kn₁ Kn₂ := ⟨_, rfl⟩
  have hKn : 1 ≤ Kn := by rw [hKnDef]; exact le_max_of_le_left hKn₁
  have hnodeRelK := timeRegR_zero_aux_nodeRelMono NStar Cr Cg T hT hCg (j + 1) Kn₁ Kn (by linarith)
      (by rw [hKnDef]; exact le_max_left _ _) hnodeRel₁
  have hnodeVal : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, T.pl.tIn m ≤ t → ‖T.node m t‖ ≤ 2 := by
    intro t ht m htin
    have hxc := timeRegR_zero_aux_xc0 NStar Cr Cg K hK χ₀ hχ T hT hΘ t ht
    have hsplit : T.node m t = T.xc t + T.nodeRel m t := by
      change T.node m t = T.xc t + (T.node m t - T.xc t); abel
    have hrel : ‖T.nodeRel m t‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos m with hm0 | hm
      · subst hm0
        obtain ⟨n, -, htn⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT t ht
        have hL0 := ((hT.state (n + 1) (by omega)).2).Lnode0
        have hd := hL0.dist t ⟨ht.1, htn.le⟩
        have hb : T.betaL 1 = (T.pl.P 1).β := rfl
        rw [hb] at hd
        have h8 := (hbox 1 le_rfl).trans (min_le_left _ _)
        linarith
      · have h1 := nodeVelW2_prefix_dist1 NStar Cr Cg T hT m hm t ⟨htin, ht.2⟩
        have hb : T.betaL m = (T.pl.P m).β := rfl
        rw [hb] at h1
        have h8 := (hbox m hm).trans (min_le_left _ _)
        linarith
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  have hnodeBase : ∀ j' ≤ j + 2, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar,
      ‖iteratedDerivWithin j' (T.node 0) (Ici (T.pl.tIn 0)) t‖ ≤ C :=
    timeRegR_zero_aux_node0_deriv_bound NStar Cr Cg K hK χ₀ hχ η T hT hΘ j (fun j' hj' ↦
      ⟨PsiMax T j', hctrl j' (by omega)⟩)
      (fun j' hj' ↦ ⟨XMax T j', hxcRows j' (by omega)⟩)
  have hnodeU : ∀ j' ≤ (j + 1) + 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ C :=
    timeRegR_succ_aux_nodeUnif NStar Cr Cg K hK χ₀ hχ η T hT hΘ hNreg hCrle hCg (j + 1) Kn hKn
      (fun m hm ↦ hSndle (j + 1) m hm)
      (XMax T) hxcRows hnodeRelK hnodeRelCrude hnodeBase 2 hnodeVal
  have hnodeU1 : ∀ j' ≤ (j + 1) + 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m →
      T.pl.tIn m ≤ t → ‖iteratedDerivWithin j' (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ C :=
    fun j' hj' ↦ (hnodeU j' hj').imp fun C hC t ht m _ ↦ hC t ht m
  obtain ⟨m₁, hm₁⟩ := timeReg_layer_ring_s_cyl_6_aux_supp_eventually NStar Cr Cg K hK χ₀ hχ η T hT
      hNreg hCrle (j + 1) Kn hKn hprof
  have hsupp : ∀ m, m₁ ≤ m → 1 ≤ m → ∀ s ≤ (j + 1),
      Real.log (T.pl.N m) ^ EbudRT b η T (j + 1) (T.pl.P m).β *
        (Kn * SndGrow Cg T (j + 1) m * T.pl.N m ^
          (3 / 4 * (T.pl.P m).β * ((j + 1 : ℕ) : ℝ)) * T.pl.N (m - 1)) *
          (2 * Kn * (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ s ≤ 1 :=
    fun m hm _ s hs ↦ hm₁ m hm s hs
  have hstubD := timeReg_layer_nodeVel_ring NStar Cr Cg hNreg K hK χ₀ hχ η hCg hCr0 hCrle
      T hT hΘ (j + 1)
    (timeRegR_zero_aux_thrD NStar Cr Cg K hK χ₀ hχ T hT hNdispValR)
      (timeRegR_zero_aux_thrA NStar Cr Cg T hT (j + 1) hNsaR) hramp85 hnodeU1
  have hnodeVel := timeRegR_zero_aux_nodeVel Cr Cg T (j + 1) Kn hKn hstubD hnodeRelK hΩ2
    fun m hm hm0 L hlic bbar bbar' hb hb' hAP hAG _ j' hj' hj'' t ht htin ↦
      timeRegR_succ_aux_NNmono NStar Cr Cg T hT hCg (j + 1) Kn₂ Kn (by linarith)
        (by rw [hKnDef]; exact le_max_right _ _) m hm L bbar bbar'
        hlic.1 hb hb' j' t (hNNrows m hm (by omega) L hlic bbar bbar' hb hb' hAP hAG
          j' hj' hj'' t ht htin)
  have hTL := timeReg_layer_ring NStar Cr Cg hNuni hNreg K hK χ₀ hχ η thr4 Kc hKc hNring hCg hCr0
      hCrle hNrateR hΘ.kinR hNssR T hT hΘ (j + 1) (PsiMax T) (XMax T) hΨ1 hX0
    (fun j' hj' ↦ hbase j' (by omega)) hsteerKin hxcRows hnodeU1 Kn hKn hnodeRelK m₁ hsupp
      (fun m hm ↦ hSndle (j + 1) m hm) hVel0 hprof hgenJ1 hnodeVel
  obtain ⟨Lh, Lsh, Lsh', Lvh, Lvh', hH⟩ :=
    timeReg_layer_head_ring NStar Cr Cg hNreg K hK χ₀ hχ η thr4 Kc hKc hNring hCg hCrle T hT hΘ
        (j + 1) (PsiMax T) (XMax T) hΨ1 hX0
    (fun j' hj' ↦ hbase j' (by omega)) hsteerKin hxcRows hnodeU1 hVel0
  obtain ⟨l₀, hl₀⟩ := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).exceptional j
  have hcapOf : ∀ m, l₀ ≤ m → (j + 1) + 1 ≤ Tower.m0β (T.pl.P m).β + 2 := fun m hm ↦ by
    have := hl₀ m hm; omega
  have hheadLt : ∀ m, Tower.m0β (T.pl.P m).β + 2 < (j + 1) + 1 → m < l₀ := fun m hm ↦ by
    by_contra h; push Not at h; have := hcapOf m h; omega
  obtain ⟨Jh, hJh⟩ : ∃ Jh : ℕ → ℝ, Jh = fun m ↦
      if Tower.m0β (T.pl.P m).β + 2 <
      (j + 1) + 1 then 2 * |Lh m| + |Lsh m| + |Lsh' m| else 0 := ⟨_, rfl⟩
  have hJh0 : ∀ m, 0 ≤ Jh m := fun m ↦ by rw [hJh]; dsimp only; split_ifs <;> positivity
  have hJhz : ∀ m, l₀ ≤ m → Jh m = 0 := fun m hm ↦ by
    rw [hJh]; dsimp only; rw [ite_eq_right (by have := hcapOf m hm; omega)]
  have hJhd : ∀ m, Tower.m0β (T.pl.P m).β + 2 < (j + 1) + 1 →
      Jh m = 2 * |Lh m| + |Lsh m| + |Lsh' m| :=
    fun m hm ↦ by rw [hJh]; dsimp only; rw [ite_eq_left hm]
  obtain ⟨Kh, hKh⟩ : ∃ Kh : ℝ, Kh = ∑ i ∈ Finset.range l₀,
      (|Lvh i| / |LvPin Cg T i| + |Lvh' i| / |LvGrow Cg T i| + |Lh i|) := ⟨_, rfl⟩
  have hKh0 : 0 ≤ Kh := by rw [hKh]; exact Finset.sum_nonneg fun i _ ↦ by positivity
  have hKhle : ∀ m, m < l₀ → |Lvh m| / |LvPin Cg T m| + |Lvh' m| / |LvGrow Cg T m| + |Lh m| ≤
      Kh := fun m hm ↦ by
    rw [hKh]
    exact Finset.single_le_sum (f := fun i ↦
      |Lvh i| / |LvPin Cg T i| + |Lvh' i| / |LvGrow Cg T i| + |Lh i|)
      (fun i _ ↦ by positivity) (Finset.mem_range.2 hm)
  have henv1 : ∀ m, 1 ≤ m → 1 ≤ envU Cg T (j + 1) m := fun m hm ↦ by
    obtain ⟨hNe, -, -, -⟩ := Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg m hm
    obtain ⟨-, -, hN1, -, -, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
    exact fanBridge_E_rows_s_unq_4_aux_envU_one Cg T (j + 1) m hNe (hN1 (m - 1))
        (one_le_Rnd_aux_E Cg (j + 1) _ (hCg _ (T.pl.P m).β_pos))
  have hsites : LayersStructGaugeRing Cr Cg K hK χ₀ hχ T (j + 1) := by
    obtain ⟨K', K'', hK'', hstep⟩ := hTL
    obtain ⟨m₂, hm₂⟩ := junkRatio_eventually_ring NStar Cr Cg K hK χ₀ hχ η hNregR T hT (j + 1)
    obtain ⟨-, -, hN1, -, -, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
    obtain ⟨-, -, hposC, -⟩ := SolutionConstruction.fan_currency NStar T.pl hT.toCore
    have hNP : ∀ m, 1 ≤ m → (T.pl.P m).N = T.pl.N m := fun m hm ↦ by
      unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have hG0 : ∀ m, 1 ≤ m → 0 ≤ T.gaugeL Cg m := fun m hm ↦ by
      change 0 ≤ (T.pl.P m).gauge (Cg (T.pl.P m).β)
      unfold Layer.LayerParams.gauge
      exact Real.rpow_nonneg (Real.log_nonneg (by rw [hNP m hm]; exact hN1 m)) _
    have hG1 : ∀ m, 1 ≤ m → 1 ≤ T.gaugeL Cg m := fun m hm ↦
      (Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg m hm).2.2.1
    have hS0 : ∀ m, 1 ≤ m → 0 ≤ T.pl.psi0 (m + 1) * T.pl.sigmaFlat m :=
      fun m hm ↦ (mul_pos (hposC m).1 (hposC m).2.2).le
    have hV0 : ∀ m, 1 ≤ m → 0 < LvPin Cg T m := fun m hm ↦ by
      unfold LvPin
      exact mul_pos (mul_pos (hposC m).2.2
        (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hN1 m)) _)) (lt_of_lt_of_le
        zero_lt_one (hG1 m hm))
    have hV'0 : ∀ m, 1 ≤ m → 0 < LvGrow Cg T m := fun m hm ↦ by
      unfold LvGrow
      exact mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hN1 m)) _) (pow_pos
        (lt_of_lt_of_le zero_lt_one (hG1 m hm)) 2)
    have henv0 : ∀ m, 1 ≤ m → 0 ≤ envU Cg T (j + 1) m := fun m hm ↦ zero_le_one.trans (henv1 m hm)
    have hK''1 : 1 ≤ K'' + Kh := by linarith
    refine layersStructGauge_of_step_ring Cr Cg K hK χ₀ hχ T (j + 1) (fun m ↦
        T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) (LvPin Cg T) (LvGrow Cg T)
      (fun m ↦ JunkRatioR Cr K hK χ₀ hχ T (j + 1) m + Jh m) K' (K'' + Kh) hK''1 henv0 hS0
        (fun m hm ↦ (hV0 m hm).le) (fun m hm ↦ (hV'0 m hm).le)
      (fun m ↦ add_nonneg (junkRatio_nonneg_ring NStar Cr Cg K hK χ₀ hχ η T hT (j + 1) m) (hJh0 m))
      ⟨max m₂ l₀, fun m hm ↦ by
        rw [hJhz m ((le_max_right _ _).trans hm), add_zero]
        exact hm₂ m ((le_max_left _ _).trans hm)⟩
      (fun m hm ↦ ⟨rfl, rfl, rfl⟩) ?_
    intro m hm K₀ hK₀ ih
    have hJR0 := junkRatio_nonneg_ring NStar Cr Cg K hK χ₀ hχ η T hT (j + 1) m
    have hmaxK : 1 ≤ max K₀ K' := le_max_of_le_left hK₀
    have hmax0 : 0 ≤ max K₀ K' := zero_le_one.trans hmaxK
    have hE : (1 + Jh m) ≤ max K₀ K' *
        ((1 + (JunkRatioR Cr K hK χ₀ hχ T (j + 1) m + Jh m)) * envU Cg T (j + 1) m) := by
      have h1 : (1 + Jh m) ≤ (1 + (JunkRatioR Cr K hK χ₀ hχ T (j + 1) m + Jh m)) *
          envU Cg T (j + 1) m := by
        have h3 :=
          mul_nonneg
              (by linarith [hJR0, hJh0 m] : (0 : ℝ) ≤
                   1 + (JunkRatioR Cr K hK χ₀ hχ T (j + 1) m + Jh m)) (sub_nonneg.2 (henv1 m hm))
        nlinarith [hJR0, hJh0 m, h3]
      exact h1.trans (le_mul_of_one_le_left
          (by have := henv0 m hm; have := hJh0 m; positivity) hmaxK)
    have hEnn : 0 ≤ max K₀ K' *
        ((1 + (JunkRatioR Cr K hK χ₀ hχ T (j + 1) m + Jh m)) * envU Cg T (j + 1) m) := by
      have := henv0 m hm; have := hJh0 m; positivity
    have hEmono : max K₀ K' * ((1 + JunkRatioR Cr K hK χ₀ hχ T (j + 1) m) * envU Cg T (j + 1) m) ≤
        max K₀ K' * ((1 + (JunkRatioR Cr K hK χ₀ hχ T (j + 1) m + Jh m)) * envU Cg T (j + 1) m) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith [hJh0 m]) (henv0 m hm)) hmax0
    have hNpow1 : 1 ≤ T.pl.N m ^ (3 / 4 * (T.pl.P m).β) :=
      Real.one_le_rpow (hN1 m) (by have := (T.pl.P m).β_pos; positivity)
    by_cases hcap : (j + 1) + 1 ≤ Tower.m0β (T.pl.P m).β + 2
    · obtain ⟨L, Ls, Ls', Lv, Lv', hr, hLs0, hLs'0, hLv0, hLv'0, hL, hLs, hLs', hLv, hLv', hrows⟩ :=
        hstep m hm hcap K₀ hK₀ ih
      refine ⟨L, Ls, Ls', Lv, Lv', hr, hLs0, hLs'0, hLv0, hLv'0, hL.trans ?_, hLs.trans ?_,
          hLs'.trans ?_, hLv.trans ?_, hLv'.trans ?_, hrows⟩
      · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith [hJh0 m]) (henv0 m hm))
            (mul_nonneg (by norm_num) hmax0)
      · exact mul_le_mul (by linarith) (by linarith)
            (add_nonneg (by have := henv0 m hm; positivity) (hS0 m hm)) (by linarith)
      · exact mul_le_mul (mul_le_mul (by linarith) (by linarith)
            (add_nonneg (by have := henv0 m hm; positivity) (hS0 m hm)) (by linarith))
          le_rfl (by positivity) (mul_nonneg (by linarith) (add_nonneg hEnn (hS0 m hm)))
      · exact mul_le_mul_of_nonneg_right (by linarith) (hV0 m hm).le
      · exact mul_le_mul_of_nonneg_right (by linarith) (hV'0 m hm).le
    · have hhd : Tower.m0β (T.pl.P m).β + 2 < (j + 1) + 1 := by omega
      obtain ⟨hr, hLs0, hLs'0, hLv0, hLv'0, hrows, -⟩ := hH m hm hhd
      have hml := hheadLt m hhd
      have hKm := hKhle m hml
      have hJm := hJhd m hhd
      have hLa : Lh m ≤ |Lh m| := le_abs_self _
      refine ⟨Lh m, Lsh m, Lsh' m, Lvh m, Lvh' m, hr, hLs0, hLs'0, hLv0, hLv'0, ?_,
          ?_, ?_, ?_, ?_, hrows⟩
      · have : 2 * |Lh m| ≤ 1 + Jh m := by
          rw [hJm]; linarith [abs_nonneg (Lsh m), abs_nonneg (Lsh' m)]
        linarith [hE]
      · have : |Lsh m| ≤ 1 + Jh m := by rw [hJm]; linarith [abs_nonneg (Lh m), abs_nonneg (Lsh' m)]
        have h2 : Lsh m ≤ max K₀ K' *
            ((1 + (JunkRatioR Cr K hK χ₀ hχ T (j + 1) m + Jh m)) * envU Cg T (j + 1) m) +
            T.pl.psi0 (m + 1) * T.pl.sigmaFlat m := by
          linarith [le_abs_self (Lsh m), hE, hS0 m hm]
        exact h2.trans (le_mul_of_one_le_left (add_nonneg hEnn (hS0 m hm)) hK''1)
      · have : |Lsh' m| ≤ 1 + Jh m := by rw [hJm]; linarith [abs_nonneg (Lh m), abs_nonneg (Lsh m)]
        have h2 : Lsh' m ≤ max K₀ K' *
            ((1 + (JunkRatioR Cr K hK χ₀ hχ T (j + 1) m + Jh m)) * envU Cg T (j + 1) m) +
            T.pl.psi0 (m + 1) * T.pl.sigmaFlat m := by
          linarith [le_abs_self (Lsh' m), hE, hS0 m hm]
        calc Lsh' m ≤ (K'' + Kh) * (max K₀ K' *
            ((1 + (JunkRatioR Cr K hK χ₀ hχ T (j + 1) m + Jh m)) * envU Cg T (j + 1) m) +
              T.pl.psi0 (m + 1) * T.pl.sigmaFlat m) := h2.trans (le_mul_of_one_le_left
                (add_nonneg hEnn (hS0 m hm)) hK''1)
          _ ≤ _ :=
            le_mul_of_one_le_right (mul_nonneg (by linarith) (add_nonneg hEnn (hS0 m hm))) hNpow1
      · have h1 : |Lvh m| / |LvPin Cg T m| ≤ Kh := by
          have := hKm
          have h0 : 0 ≤ |Lvh' m| / |LvGrow Cg T m| := (by positivity)
          linarith [abs_nonneg (Lh m)]
        have h2 : |Lvh m| ≤ Kh * LvPin Cg T m := by
          rwa [abs_of_pos (hV0 m hm), div_le_iff₀ (hV0 m hm)] at h1
        calc Lvh m ≤ |Lvh m| := le_abs_self _
          _ ≤ Kh * LvPin Cg T m := h2
          _ ≤ (K'' + Kh) * LvPin Cg T m := mul_le_mul_of_nonneg_right (by linarith) (hV0 m hm).le
      · have h1 : |Lvh' m| / |LvGrow Cg T m| ≤ Kh := by
          have := hKm
          have h0 : 0 ≤ |Lvh m| / |LvPin Cg T m| := (by positivity)
          linarith [abs_nonneg (Lh m)]
        have h2 : |Lvh' m| ≤ Kh * LvGrow Cg T m := by
          rwa [abs_of_pos (hV'0 m hm), div_le_iff₀ (hV'0 m hm)] at h1
        calc Lvh' m ≤ |Lvh' m| := le_abs_self _
          _ ≤ Kh * LvGrow Cg T m := h2
          _ ≤ (K'' + Kh) * LvGrow Cg T m := mul_le_mul_of_nonneg_right (by linarith) (hV'0 m hm).le
  have hBGT := timeReg_bgTimeData_ring NStar Cr Cg hNreg K hK χ₀ hχ η thr4 Kc hKc hNring hCg hCrle T
      hT hΘ (j + 1) (PsiMax T) (XMax T) hΨ1 hX0
    (fun j' hj' ↦ hbase j' (by omega)) hsteerKin hxcRows hnodeU1 Kn hKn hnodeRelK m₁ hsupp
      (fun m hm ↦ hSndle (j + 1) m hm) hVel0 hprof
  have hbg : ∃ Kb : ℝ, 1 ≤ Kb ∧ ∀ m : ℕ, 1 ≤ m →
      ∃ L : ℝ, SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
      L ≤ Kb * envU Cg T (j + 1) m ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
          T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1))
            (Cr (T.pl.P m).β) →
          Layer.AmpBound (T.pl.P m) R → Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ →
          T.pl.N (m - 1) ≤ K₄.P → Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ (j + 1) L := by
    obtain ⟨K', hK'⟩ := hBGT
    obtain ⟨Kc', hKc1, hlay⟩ := id hsites
    obtain ⟨m₂, hm₂⟩ := junkRatio_eventually_ring NStar Cr Cg K hK χ₀ hχ η hNregR T hT (j + 1)
    obtain ⟨-, -, hN1, -, -, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
    have hJ0 := fun m ↦ junkRatio_nonneg_ring NStar Cr Cg K hK χ₀ hχ η T hT (j + 1) m
    obtain ⟨Jsup, hJsup0, hJsup⟩ : ∃ Js : ℝ, 0 ≤ Js ∧
        ∀ m, JunkRatioR Cr K hK χ₀ hχ T (j + 1) m ≤ Js := by
      refine ⟨1 + ∑ i ∈ Finset.range m₂, JunkRatioR Cr K hK χ₀ hχ T (j + 1) i,
        add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ hJ0 i), fun m ↦ ?_⟩
      rcases Nat.lt_or_ge m m₂ with hlt | hge
      · have h := Finset.single_le_sum (fun i _ ↦ hJ0 i) (Finset.mem_range.2 hlt)
        linarith
      · have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.range m₂) ↦ hJ0 i)
        linarith [hm₂ m hge]
    have henv0 : ∀ m, 1 ≤ m → 0 ≤ envU Cg T (j + 1) m := by
      intro m hm; unfold envU
      have hK : 0 ≤ Layer.Kreg (j + 1) (T.pl.P m).β := by unfold Layer.Kreg; positivity
      exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (Real.log_nonneg (hN1 m)) _))
          (pow_nonneg (zero_le_one.trans (hN1 (m - 1))) 3)
    refine ⟨max 1 ((1 / 2) * max Kc' K' * (1 + Jsup)) + Kh,
        le_add_of_le_of_nonneg (le_max_left _ _) hKh0, fun m hm ↦ ?_⟩
    by_cases hcap : (j + 1) + 1 ≤ Tower.m0β (T.pl.P m).β + 2
    swap
    · have hhd : Tower.m0β (T.pl.P m).β + 2 < (j + 1) + 1 := by omega
      obtain ⟨hr, -, -, -, -, -, hlic⟩ := hH m hm hhd
      refine ⟨Lh m, hr, ?_, hlic⟩
      have hKm := hKhle m (hheadLt m hhd)
      have h1 : Lh m ≤ Kh := by
        have : 0 ≤ |Lvh m| / |LvPin Cg T m| + |Lvh' m| / |LvGrow Cg T m| := by positivity
        linarith [le_abs_self (Lh m)]
      have h2 : Kh ≤ (max 1 ((1 / 2) * max Kc' K' * (1 + Jsup)) + Kh) * envU Cg T (j + 1) m := by
        have hm1 : (1 : ℝ) ≤ max 1 ((1 / 2) * max Kc' K' * (1 + Jsup)) + Kh :=
          le_add_of_le_of_nonneg (le_max_left _ _) hKh0
        calc Kh ≤ (max 1 ((1 / 2) * max Kc' K' * (1 + Jsup)) + Kh) *
              1 := by
                rw [mul_one]; linarith [le_max_left (1 : ℝ) ((1 / 2) * max Kc' K' * (1 + Jsup))]
          _ ≤ _ := mul_le_mul_of_nonneg_left (henv1 m hm) (by linarith)
      exact h1.trans h2
    obtain ⟨L, hrate, hLle, hlic⟩ := hK' m hm hcap Kc' hKc1 fun l hl hlm ↦ by
      obtain ⟨L, Ls, Ls', Lv, Lv', hr, -, -, -, -, hL, -, -, -, -, hrows⟩ := hlay l hl
      exact ⟨L, Ls, Ls', Lv, Lv', hr, hL, hrows⟩
    refine ⟨L, hrate, hLle.trans ?_, hlic⟩
    have hmax0 : 0 ≤ (1 / 2) * max Kc' K' := by
      have : (1 : ℝ) ≤ max Kc' K' := le_max_of_le_left hKc1; positivity
    calc (1 / 2) * max Kc' K' * ((1 + JunkRatioR Cr K hK χ₀ hχ T (j + 1) m) * envU Cg T (j + 1) m)
        ≤ (1 / 2) * max Kc' K' * ((1 + Jsup) * envU Cg T (j + 1) m) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith [hJsup m]) (henv0 m hm)) hmax0
      _ = ((1 / 2) * max Kc' K' * (1 + Jsup)) * envU Cg T (j + 1) m := by ring
      _ ≤ (max 1 ((1 / 2) * max Kc' K' * (1 + Jsup)) + Kh) * envU Cg T (j + 1) m :=
          mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_add_of_nonneg_right hKh0)) (henv0 m hm)
  have hnd0 : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t → ‖T.nodeRel m t‖ ≤ g.r₀ / 16 :=
    fun m hm t ht htin ↦
    ((nodeVelW2_prefix_dist1 NStar Cr Cg T hT m hm t ⟨htin, ht.2⟩).trans
      (fanBridge_E_rows_s_asm_7_aux_sizeSmall NStar Cr Cg K hK χ₀ hχ
        η T hT hΘ hCrle m hm).2.le).trans (by linarith [g.four_le_r₀])
  have hplain : ∀ m, 1 ≤ m → ∀ j' ≤ (j + 1), ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
    Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
      if T.pl.tIn m ≤ τ then T.pl.θL m τ y else 0) t) ≤
      ENNReal.ofReal C ∧
    Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
      if T.pl.tIn m ≤ τ then T.pl.omL m τ y else 0) t) ≤
      ENNReal.ofReal C ∧
    ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩ Ring3D.halfPlane (5 * g.r₀ / 8)) k
      (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn m ≤ τ then T.pl.uL m τ y i else 0) t) ≤
        ENNReal.ofReal C := by
    intro m hm
    obtain ⟨Kc', hKc1, hL⟩ := hsites
    obtain ⟨L, Ls, Ls', Lv, Lv', -, -, -, -, -, -, -, -, -, -, hrows⟩ := hL m hm
    exact timeReg_plain_of_struct_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ (j + 1) m hm L Ls
        Ls' Lv Lv' hrows
      (fun j' hj1 hj2 ↦ hnodeRelCrude m hm j' hj1 (by omega)) (hnd0 m hm)
  have hforce : ∀ m, 1 ≤ m → ∀ j' : ℕ, j' + 1 ≤ (j + 1) → ∀ k : ℕ, ∃ Φ : ℝ, 0 ≤ Φ ∧
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
    cnorm k (SolutionConstruction.Designed.dtj j'
      (Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m) t) ≤
      ENNReal.ofReal Φ ∧
    cnorm k (SolutionConstruction.Designed.dtj j'
      (Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T)
        (Designed.GamL T) (Designed.omL T) m) t) ≤
      ENNReal.ofReal Φ :=
    forceRows_ring_succ NStar Cr Cg K hK χ₀ hχ η T hT hΘ j hj hplain hsteerKin
  have hΩ1 : ∃ CΩ : ℝ, 0 ≤ CΩ ∧ ∀ k, 1 ≤ k → ∀ lam, lam ≤ k → ∀ a' b', T.pl.t k < a' → a' < b' →
      b' < T.pl.t (k + 1) →
      ∀ l', l' ≤ lam →
        ContDiffOn ℝ ∞ (T.pl.Omega l') (Icc a' b') ∧
        Kit.Weight.Bdd (CΩ * T.pl.sigmaFlat l') (fun i ↦ T.pl.Ufan lam k i) (j + 1) (T.pl.Omega l')
          (Icc a' b') := by
    obtain ⟨M, hM1, hkit⟩ := fan_kit_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hnodeC
        (j + 1) hj.fan hcur
    refine ⟨M, by linarith, fun k hk lam hlam a' b' h1 h2 h3 l' hl' ↦ ?_⟩
    obtain ⟨-, hsm, -, -, -, -, hΩold, -, -⟩ := hkit k hk lam hlam a' b' h1 h2 h3
    exact ⟨(hsm l' (by omega)).2.1, hΩold l' hl'⟩
  have hconjOmJ1 := fanBridge_conjFactor_rows NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hNreg j j
      le_rfl hj.sites hfanJ hxc hnodeC
    hsiteRowsJ (j + 1) le_rfl hΩ1
  have hsiteRowsJ1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → SiteRowsRing Cg T C k (j + 1) :=
    siteRows_of_nodeRows_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ (j + 1) hsites hj.fan hconjOmJ1
      (PsiMax T) (XMax T)
      hsteerKin hbase hctrl hxc (fun j' hj' ↦ hxcRows j' (by omega)) hbg hNdispR hgenJ1
        Kn hKn hnodeRelK
      (fun m hm j' hj1 hj2 ↦ hnodeRelCrude m hm j' hj1 (by omega))
  have hEJ1 := fanBridge_E_rows NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle hΘ.core (j + 1) hsites
    (PsiMax T) (XMax T) hbase hxc (fun j' hj' ↦ hxcRows j' (by omega)) hsiteRowsJ1
  have hnodeThJ1 := nodeTh_rows_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ (j + 1) hsites (PsiMax T)
      (XMax T) hsiteRowsJ1 hbase hbg hNnodeThR
  have hgamCJ1 := gamC_rows_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ (j + 1) hθΓ hnodeThJ1
  have hKap := kapEff_rows_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ (j + 1) (XMax T) (fun j' hj' ↦
      hxcRows j' (by omega)) hsiteRowsJ1 hgamCJ1
  have hGJ := steerG_rows_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ j (XMax T) hX0 hXmono (fun j' hj' ↦
      hxcRows j' (by omega)) hsiteRowsJ
  have hETG := steerG_rows_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ (j + 1) (XMax T) hX0 hXmono
      (fun j' hj' ↦ hxcRows j' (by omega)) hsiteRowsJ1
  have hMs := msteer_rows_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ (j + 1) (PsiMax T) hΨ1
      hΨmono hctrl hGJ
  have hET := timeRegR_zero_aux_Mgrad_rows_of_split T (j + 1) hEJ.2.1 hMs
  have hFR := reducedRows_ring_succ NStar Cr Cg hNreg K hK χ₀ hχ η T hT hΘ hCrle j
      hsites hsiteRowsJ1
    hET hEJ1.2.1 hETG hEOm hKap hEJ1.2.2
  have hgrowDom : ∃ Cgr : ℝ, 0 ≤ Cgr ∧ ∀ m : ℕ, 1 ≤ m → (j + 1) ≤ Tower.m0β (T.pl.P m).β + 2 →
      T.gaugeL Cg m ^ (2 * (j + 1) + 3) * Real.sqrt (κc * T.pl.Aflat4 m) ≤
        Cgr * RndGrow Cg T (j + 1) m := by
    obtain ⟨U'', hU1, hU⟩ := timeReg_layer_ring_s_cyl_6_aux_gaugePow_le_N8 NStar Cr Cg K hK χ₀ hχ η
        T hT hNreg hCrle hCg (j + 1)
    refine ⟨U'', zero_le_one.trans hU1, fun m hm _ ↦ ?_⟩
    have hgf := timeRegR_succ_aux_gaugeFacts4 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle
    obtain ⟨hκP, hA1, hAP, -⟩ := hgf m hm
    obtain ⟨-, -, hN1, -, -, -⟩ := junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
    have hG0 : 0 ≤ T.gaugeL Cg m :=
      (Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg m hm).2.2.2
    have hκ := hT.kpos
    have hsq : Real.sqrt (κc * T.pl.Aflat4 m) ≤ T.gaugeL Cg m := by
      rw [Real.sqrt_le_left hG0]
      calc κc * T.pl.Aflat4 m ≤
            T.gaugeL Cg m * T.gaugeL Cg m := mul_le_mul hκP hAP (by linarith) hG0
        _ = T.gaugeL Cg m ^ 2 := by ring
    have hRnd1 : 1 ≤ Rnd Cg T (j + 1) m := one_le_Rnd NStar Cr Cg T hT hCg (j + 1) m hm
    have hN0 : 0 ≤ T.pl.N m := zero_le_one.trans (hN1 m)
    have hβ := (T.pl.P m).β_pos
    have hN8 : T.pl.N m ^ ((T.pl.P m).β / 8) ≤ T.pl.N m ^ (3 / 4 * (T.pl.P m).β) :=
      Real.rpow_le_rpow_of_exponent_le (hN1 m) (by linarith)
    calc T.gaugeL Cg m ^ (2 * (j + 1) + 3) * Real.sqrt (κc * T.pl.Aflat4 m)
        ≤ T.gaugeL Cg m ^ (2 * (j + 1) + 3) * T.gaugeL Cg m :=
          mul_le_mul_of_nonneg_left hsq (pow_nonneg hG0 _)
      _ = T.gaugeL Cg m ^ (2 * (j + 1) + 4) := by ring
      _ ≤ U'' * T.pl.N m ^ ((T.pl.P m).β / 8) := hU m hm
      _ ≤ U'' * (Rnd Cg T (j + 1) m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β)) := by
          refine mul_le_mul_of_nonneg_left (hN8.trans ?_) (zero_le_one.trans hU1)
          exact le_mul_of_one_le_left (Real.rpow_nonneg hN0 _) hRnd1
      _ = U'' * RndGrow Cg T (j + 1) m := by unfold RndGrow; ring
  have hnodeRelN : ∃ Kn : ℝ, 1 ≤ Kn ∧ ∀ m, 1 ≤ m → (j + 1) ≤ (T.pl.P m).m0 →
      ∀ j', j' ≤ (j + 1) + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 → ∀ t ∈ Ico 0 T.pl.Tstar,
      T.pl.tIn m ≤ t →
    (T.pl.t m ≤ t → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
      (Ici (T.pl.tIn m)) t| ≤
      (Kn * SndN T m) * (Kn * Rnd Cg T (j + 1) m) ^ j') ∧
    (t < T.pl.t m → |iteratedDerivWithin j' (fun s ↦ inner ℝ (T.pl.xi m s) (T.nodeRel m s))
      (Ici (T.pl.tIn m)) t| ≤
      (Kn * SndNGrow Cg T m) * (Kn * RndGrow Cg T (j + 1) m) ^ j') := by
    obtain ⟨Kb, hKb0, hamp⟩ :=
      timeReg_layer_ampRows_ring NStar Cr Cg hNreg K hK χ₀ hχ η thr4 Kc hKc hNring hCg hCrle
          T hT hΘ (j + 1)
      Kn hKn hnodeRelK hgenJ1
    obtain ⟨Kc', hKc1, hlay⟩ := id hsites
    obtain ⟨Kbg, hKbg1, hbgm⟩ := id hbg
    obtain ⟨Cϖ, hCϖ0, hϖR⟩ := varpiS_le_Rnd NStar Cr Cg K hK χ₀ hχ η T hT (j + 1)
    obtain ⟨C0, hC00, hϖ0⟩ := varpiS_zero_le_envU NStar Cr Cg K hK χ₀ hχ η T hT (j + 1)
    obtain ⟨Kg, hKg0, hg3⟩ :=
      timeReg_layer_ring_s_cyl_6_aux_gauge3sigma_le_envU NStar Cr Cg K hK χ₀ hχ η T hT hNreg
          hCrle hCg (j + 1)
    obtain ⟨Cgr, hCgr0, hgr⟩ := hgrowDom
    have hgf := timeRegR_succ_aux_gaugeFacts4 NStar Cr Cg K hK χ₀ hχ η T hT hΘ hCrle
    obtain ⟨h100, -, hN1all, hlogmono, -, -⟩ :=
      junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
    obtain ⟨-, -, hposC, -⟩ := SolutionConstruction.fan_currency NStar T.pl hT.toCore
    have hKn0 : 0 ≤ Kn := by linarith
    have hKn₂0 : 0 ≤ Kn₂ := by linarith
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Kbg + Kn + Cϖ + C0 + 1 + Kb * Kc' * Kg + Kb * Kc' * Cgr + 1 :=
      ⟨_, rfl⟩
    have hKbKc : 0 ≤ Kb * Kc' := mul_nonneg hKb0 (by linarith)
    have hA1 : 1 ≤ A := by rw [hA]; linarith [mul_nonneg hKbKc hKg0, mul_nonneg hKbKc hCgr0]
    have hA0 : 0 ≤ A := by linarith
    refine ⟨Kn₂ * A, one_le_mul_of_one_le_of_one_le hKn₂ hA1,
        fun m hm hm0 j' hj' hj'' t ht htin ↦ ?_⟩
    have hm0' : j ≤ (T.pl.P m).m0 := by omega
    have hN1 : 1 ≤ T.pl.N m := hN1all m
    have hN0 : 0 ≤ T.pl.N m := zero_le_one.trans hN1
    have hRnd1 : 1 ≤ Rnd Cg T (j + 1) m := one_le_Rnd NStar Cr Cg T hT hCg (j + 1) m hm
    have hRnd0 : 0 ≤ Rnd Cg T (j + 1) m := zero_le_one.trans hRnd1
    have henvR : envU Cg T (j + 1) m ≤ Rnd Cg T (j + 1) m := by
      unfold Rnd; linarith [mul_nonneg (hposC m).1.le (hposC m).2.2.le]
    have hRG : Rnd Cg T (j + 1) m ≤ RndGrow Cg T (j + 1) m := by
      unfold RndGrow
      exact le_mul_of_one_le_right hRnd0
          (Real.one_le_rpow hN1 (by have := (T.pl.P m).β_pos; positivity))
    have hRG0 : 0 ≤ RndGrow Cg T (j + 1) m := hRnd0.trans hRG
    have hG0 : 0 ≤ T.gaugeL Cg m :=
      (Snd_scale4_ring_aux_gauge_ge' NStar Cr Cg K hK χ₀ hχ η T hT hCg m hm).2.2.2
    have hsq0 : 0 ≤ Real.sqrt (κc * T.pl.Aflat4 m) := Real.sqrt_nonneg _
    have hϖm : T.pl.varpiS (m - 1) ≤ (Cϖ + C0) * Rnd Cg T (j + 1) m := by
      rcases Nat.lt_or_ge m 2 with h1 | h2
      · obtain rfl : m = 1 := by omega
        calc T.pl.varpiS (1 - 1) = T.pl.varpiS 0 := rfl
          _ ≤ C0 * envU Cg T (j + 1) 1 := hϖ0
          _ ≤ C0 * Rnd Cg T (j + 1) 1 := mul_le_mul_of_nonneg_left henvR hC00
          _ ≤ (Cϖ + C0) * Rnd Cg T (j + 1) 1 := mul_le_mul_of_nonneg_right (by linarith) hRnd0
      · have h := hϖR (m - 1) (by omega)
        rw [show m - 1 + 1 = m by omega] at h
        exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hRnd0)
    obtain ⟨L, hrate, hLle, hlic⟩ := hbgm m hm
    obtain ⟨Ls, hLs⟩ : ∃ Ls : ℝ, Ls =
        max (max L (Kn * Rnd Cg T (j + 1) m + T.pl.varpiS (m - 1))) 1 := ⟨_, rfl⟩
    have hLLs : L ≤ Ls := by rw [hLs]; exact (le_max_left _ _).trans (le_max_left _ _)
    have hLs1 : 1 ≤ Ls := by rw [hLs]; exact le_max_right _ _
    have hLsR : Kn * Rnd Cg T (j + 1) m + T.pl.varpiS (m - 1) ≤ Ls := by
      rw [hLs]; exact (le_max_right _ _).trans (le_max_left _ _)
    have hrateLs : SolutionConstruction.Reg.rate T.pl Cg m ≤ Ls := hrate.trans hLLs
    have hlicLs : ∀ k₁ : ℕ, m ≤ k₁ →
        ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
        T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
        Layer.AmpBound (T.pl.P m) R → Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ →
        T.pl.N (m - 1) ≤ K₄.P → Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ (j + 1) Ls :=
      fun k₁ hk₁ t' ht' R K₄ hkin hRH hAB hGH hNP ↦
        bgLicence_mono_ring (hlic k₁ hk₁ t' ht' R K₄ hkin hRH hAB hGH hNP) hLLs
    have henv0 : 0 ≤ envU Cg T (j + 1) m := by
      unfold envU
      have hK : 0 ≤ Layer.Kreg (j + 1) (T.pl.P m).β := by unfold Layer.Kreg; positivity
      exact mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (Real.log_nonneg hN1) _))
          (pow_nonneg (zero_le_one.trans (hN1all (m - 1))) 3)
    have hLsA : Ls ≤ (Kbg + Kn + Cϖ + C0 + 1) * Rnd Cg T (j + 1) m := by
      rw [hLs]
      have e : (Kbg + Kn + Cϖ + C0 + 1) * Rnd Cg T (j + 1) m = Kbg * Rnd Cg T (j + 1) m +
          Kn * Rnd Cg T (j + 1) m +
          (Cϖ + C0) * Rnd Cg T (j + 1) m + Rnd Cg T (j + 1) m := by ring
      rw [e]
      have h1 : 0 ≤ Kbg * Rnd Cg T (j + 1) m := mul_nonneg (by linarith) hRnd0
      have h2 : 0 ≤ Kn * Rnd Cg T (j + 1) m := mul_nonneg hKn0 hRnd0
      have h3 : 0 ≤ (Cϖ + C0) * Rnd Cg T (j + 1) m := mul_nonneg (by linarith) hRnd0
      refine max_le (max_le ?_ ?_) (by linarith)
      · have := hLle.trans (mul_le_mul_of_nonneg_left henvR (by linarith)); linarith
      · linarith [hϖm]
    have hampm := hamp m hm hm0 Kc' hKc1 (fun l hl hlm ↦ by
      obtain ⟨L, Ls, Ls', Lv, Lv', hr, -, -, -, -, hL, -, -, -, -, hrows⟩ := hlay l hl
      exact ⟨L, Ls, Ls', Lv, Lv', hr, hL, hrows⟩) Ls hLs1 hLsR hlicLs
    have hb0 : 0 ≤ Kb * Kc' * T.gaugeL Cg m ^ (3 : ℕ) := mul_nonneg hKbKc (pow_nonneg hG0 _)
    have hb0' : 0 ≤ Kb * Kc' * T.gaugeL Cg m ^ (2 * (j + 1) + 3) :=
      mul_nonneg hKbKc (pow_nonneg hG0 _)
    have hrows := hNNrows m hm hm0' Ls ⟨hrateLs, hlicLs⟩ (Kb * Kc' * T.gaugeL Cg m ^ (3 : ℕ))
        (Kb * Kc' * T.gaugeL Cg m ^ (2 * (j + 1) + 3)) hb0 hb0'
      (fun k₁ hk₁ t' ht' R K₄ hkin hRH hAB hGH hNP ↦
        (hampm k₁ hk₁ t' ht' R K₄ hkin hRH hAB hGH hNP).1)
      (fun k₁ hk₁ t' ht' R K₄ hkin hRH hAB hGH hNP ↦
        (hampm k₁ hk₁ t' ht' R K₄ hkin hRH hAB hGH hNP).2) j' hj' hj'' t ht htin
    obtain ⟨hκP, hA1m, hAP, -⟩ := hgf m hm
    have hb3 : Kb * Kc' * T.gaugeL Cg m ^ (3 : ℕ) * Real.sqrt (κc * T.pl.Aflat4 m) ≤
        Kb * Kc' * Kg * Rnd Cg T (j + 1) m := by
      have h := hg3 m hm hκP hA1m hAP
      calc Kb * Kc' * T.gaugeL Cg m ^ (3 : ℕ) * Real.sqrt (κc * T.pl.Aflat4 m)
          = Kb * Kc' * (T.gaugeL Cg m ^ (3 : ℕ) * Real.sqrt (κc * T.pl.Aflat4 m)) := by ring
        _ ≤ Kb * Kc' * (Kg * envU Cg T (j + 1) m) := mul_le_mul_of_nonneg_left h hKbKc
        _ ≤ Kb * Kc' * (Kg * Rnd Cg T (j + 1) m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left henvR hKg0) hKbKc
        _ = Kb * Kc' * Kg * Rnd Cg T (j + 1) m := by ring
    have hbG : Kb * Kc' * T.gaugeL Cg m ^ (2 * (j + 1) + 3) * Real.sqrt (κc * T.pl.Aflat4 m) ≤
        Kb * Kc' * Cgr * RndGrow Cg T (j + 1) m := by
      calc Kb * Kc' * T.gaugeL Cg m ^ (2 * (j + 1) + 3) * Real.sqrt (κc * T.pl.Aflat4 m)
          = Kb * Kc' * (T.gaugeL Cg m ^ (2 * (j + 1) + 3) * Real.sqrt (κc * T.pl.Aflat4 m)) := by
            ring
        _ ≤ Kb * Kc' * (Cgr * RndGrow Cg T (j + 1) m) :=
          mul_le_mul_of_nonneg_left
              (hgr m hm (by have : (T.pl.P m).m0 = Tower.m0β (T.pl.P m).β := rfl; omega)) hKbKc
        _ = Kb * Kc' * Cgr * RndGrow Cg T (j + 1) m := by ring
    have hX : Ls + Kb * Kc' * T.gaugeL Cg m ^ (3 : ℕ) * Real.sqrt (κc * T.pl.Aflat4 m) +
        Rnd Cg T (j + 1) m ≤ A * Rnd Cg T (j + 1) m := by
      have hc := mul_nonneg (mul_nonneg hKbKc hCgr0) hRnd0
      have e : A * Rnd Cg T (j + 1) m = (Kbg + Kn + Cϖ + C0 + 1) * Rnd Cg T (j + 1) m +
          Kb * Kc' * Kg * Rnd Cg T (j + 1) m +
          Kb * Kc' * Cgr * Rnd Cg T (j + 1) m + Rnd Cg T (j + 1) m := by rw [hA]; ring
      rw [e]; linarith [hLsA, hb3]
    have hX' : Ls + Kb * Kc' * T.gaugeL Cg m ^ (2 * (j + 1) + 3) * Real.sqrt (κc * T.pl.Aflat4 m) +
        RndGrow Cg T (j + 1) m ≤ A * RndGrow Cg T (j + 1) m := by
      have hLsA' : Ls ≤ (Kbg + Kn + Cϖ + C0 + 1) * RndGrow Cg T (j + 1) m :=
        hLsA.trans (mul_le_mul_of_nonneg_left hRG (by linarith))
      have hc := mul_nonneg (mul_nonneg hKbKc hKg0) hRG0
      have e : A * RndGrow Cg T (j + 1) m = (Kbg + Kn + Cϖ + C0 + 1) * RndGrow Cg T (j + 1) m +
          Kb * Kc' * Kg * RndGrow Cg T (j + 1) m +
          Kb * Kc' * Cgr * RndGrow Cg T (j + 1) m + RndGrow Cg T (j + 1) m := by rw [hA]; ring
      rw [e]; linarith [hLsA', hbG]
    have hX0 : 0 ≤ Ls + Kb * Kc' * T.gaugeL Cg m ^ (3 : ℕ) * Real.sqrt (κc * T.pl.Aflat4 m) +
        Rnd Cg T (j + 1) m :=
      add_nonneg (add_nonneg (by linarith) (mul_nonneg hb0 hsq0)) hRnd0
    have hX0' : 0 ≤ Ls + Kb * Kc' * T.gaugeL Cg m ^ (2 * (j + 1) + 3) *
        Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T (j + 1) m :=
      add_nonneg (add_nonneg (by linarith) (mul_nonneg hb0' hsq0)) hRG0
    have hSN0 : 0 ≤ SndN T m := by
      unfold SndN; exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hN0 _)
    have hSNG0 : 0 ≤ SndNGrow Cg T m := by
      unfold SndNGrow; exact mul_nonneg (Real.rpow_nonneg hN0 _) (sq_nonneg _)
    have hKA : Kn₂ ≤ Kn₂ * A := le_mul_of_one_le_right hKn₂0 hA1
    constructor
    · intro htm
      refine ((hrows).1 htm).trans ?_
      have h1 :
          Kn₂ * (Ls + Kb * Kc' * T.gaugeL Cg m ^ (3 : ℕ) *
            Real.sqrt (κc * T.pl.Aflat4 m) + Rnd Cg T (j + 1) m) ≤
          Kn₂ * A * Rnd Cg T (j + 1) m := (mul_le_mul_of_nonneg_left hX hKn₂0).trans_eq (by ring)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hKA hSN0)
          (pow_le_pow_left₀ (mul_nonneg hKn₂0 hX0) h1 j')
        (pow_nonneg (mul_nonneg hKn₂0 hX0) _) (mul_nonneg (mul_nonneg hKn₂0 hA0) hSN0)
    · intro htm
      refine ((hrows).2 htm).trans ?_
      have h1 :
          Kn₂ * (Ls + Kb * Kc' * T.gaugeL Cg m ^ (2 * (j + 1) + 3) *
            Real.sqrt (κc * T.pl.Aflat4 m) + RndGrow Cg T (j + 1) m) ≤
          Kn₂ * A * RndGrow Cg T (j + 1) m :=
            (mul_le_mul_of_nonneg_left hX' hKn₂0).trans_eq (by ring)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hKA hSNG0)
          (pow_le_pow_left₀ (mul_nonneg hKn₂0 hX0') h1 j')
        (pow_nonneg (mul_nonneg hKn₂0 hX0') _) (mul_nonneg (mul_nonneg hKn₂0 hA0) hSNG0)
  exact { control := hcontrol, base := hbase, layers_plain := hplain, forceRows := hforce,
           sites := hsites, bg := hbg,
          fan := hFR.1, conjOm := hconjOmJ1, siteRows := hsiteRowsJ1, reduced :=
            hFR.2, node_smooth := hj.node_smooth, node := hnode, node_base := hj.node_base,
          nodeRel := hnodeRel, nodeRelCrude := hnodeRelCrude, nodeRelN :=
            hnodeRelN, steerKin := hsteerKin,
          steerRes := hsteerRes, gamBar_le := hj.gamBar_le, gamBar := hj.gamBar }

/-- The time regularity `TimeRegR` holds at every order. -/
theorem timeRegR_all (NStar Cr Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNregR : ∀ β : ℝ, 0 < β → NthrRegR g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hNrateR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrRatesRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNssR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrSSRing g K Pr χ₀ (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) β (Cr β)
        (hCr0 β hβ).le ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hNdispR : ∀ β : ℝ, 0 < β → NthrDispRing g K hK Pr Cr Cg χ₀ hχ β ≤ NStar β)
    (hNnodeThR : ∀ β : ℝ, 0 < β → Layer.NthrNodeThRing g Pr Cg β ≤ NStar β)
(hNprofR : ∀ β : ℝ, 0 < β →
    NthrProfR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) β ≤ NStar β)
    (hSndle : ∀ n m : ℕ, 1 ≤ m → Snd Cg T n m ≤ SndGrow Cg T n m)
    (hθΓ : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l, (T.pl.P i).thetaPark * T.gaugeL Cg i) ≤ b.Gbar0)
    (hθΓsz : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l,
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| * Real.log (T.pl.P i).N ^
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| *
      (T.pl.P i).thetaPark) ≤ b.Gbar0)
    (hgrad0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (T.Vlt m t) x ∧ ‖fderiv ℝ (T.Vlt m t) x‖ ≤ Kg * T.gaugeL Cg m ^ 2)
    (hhess0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (fderiv ℝ (T.Vlt m t)) x ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt m t)) x‖ ≤
          Kg * T.gaugeL Cg m ^ 3)
    (hNdispValR : ∀ β : ℝ, 0 < β →
      NthrDispValRing g K hK Pr β (max (Cr β) 0) (max (Cg β) 0) (le_max_right _ _)
      (le_max_right _ _) χ₀ hχ
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) ≤ NStar β)
    (hNnodeNormalR : ∀ β : ℝ, 0 < β →
      NthrNodeNormalRing g K hK Pr β (max (Cr β) 0) (le_max_right _ _) χ₀ hχ ≤ NStar β)
    (hNdispVal0R : ∀ (β : ℝ) (hβ : 0 < β),
      NthrDispVal0Ring g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNsaR : ∀ (n : ℕ) (β : ℝ) (hβ : 0 < β), n ≤ Tower.m0β β + 2 →
      NthrSiteAmpsRing g Pr β (Cr β) hβ n ≤ NStar β)
    (hbox : ∀ m : ℕ, 1 ≤ m → T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
      min (1 / 8) (g.R₀ / 16))
    (hVel0 : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin 1 (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ T.pl.N (m - 1)) :
    ∀ j : ℕ, TimeRegR Cr Cg K hK χ₀ hχ η b T j := by
  intro j
  induction j with
  | zero =>
      exact timeRegR_zero NStar Cr Cg hNuni hNreg K hK χ₀ hχ η hNregR thr4 Kc hKc hNring hCg hCr0
       hCrle hNrateR hNssR T hT hΘ hNdispR hNnodeThR hNprofR hSndle hθΓ hθΓsz hgrad0 hhess0
       hNdispValR hNdispVal0R hNsaR hbox hVel0
  | succ j ih =>
      exact timeRegR_succ NStar Cr Cg hNuni hNreg K hK χ₀ hχ η hNregR thr4 Kc hKc hNring hCg hCr0
       hCrle hNrateR hNssR T hT hΘ hNdispR hNnodeThR hNprofR hSndle hθΓ hNdispValR hNnodeNormalR
       hNsaR hbox hVel0 j ih

end SolutionConstruction
end Ring
end EulerBlowup
