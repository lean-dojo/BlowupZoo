/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Layer.TimeRates.Force.Ends.Insertion
import EulerBlowup.Layer.Force.Targets
import EulerBlowup.Layer.Products
import EulerBlowup.Layer.TimeRates.Kinematics.RowO3
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

public import EulerBlowup.Layer.TimeRates.RXEnds.LastPiece

/-!
# Time rates of the end terms

Time rates of the end terms of the layer force, the insertion force and the force of the last piece
(`time_rates_force_ends_ring`): past a threshold in `N`, their `j'`-th time derivatives are bounded
in the swirl and velocity-form norms. The insertion force is the derivative of the ramp times the
evolved seed (`time_rates_force_ends_ring_s_cyl_0_aux_insF_eq`) and vanishes outside a ball of
radius `r₁ < γ* ℓ`. Its time rows come from those of the solution operator and of a packet
`g cos(N X + ϑ)` with its recentred velocity (`time_rates_force_ends_ring_s_cyl_0_aux_solRows`,
`time_rates_force_ends_ring_s_cyl_0_aux_packet_rows`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer (seedMode)
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {g : RingGeom}

/-- Time rows of the solution operator started at time `s` from a presentation `H` with time rows
`h`. -/
private theorem time_rates_force_ends_ring_s_cyl_0_aux_solRows {κ : ℝ} {M : ℕ} {rg : RingGeom}
    {B : NodeBackground rg} (R : NodeRecipeKin κ M B) (N : ℝ)
    (hν : 0 ≤ B.nu κ N) (hDc : ContinuousOn (fun t ↦ B.D t) (Icc B.tIn B.τ))
    (c₁ L Rt MΦ : ℝ) (hc₁ : 1 ≤ c₁) (hL : 1 ≤ L) (hLR : L ≤ Rt) (jm : ℕ)
    (hsup : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, ‖R.Phi t s‖ ≤ MΦ)
    (hΦC : ∀ s ∈ Icc B.tIn B.τ, ContDiffOn ℝ ∞ (fun t ↦ R.Phi s t) (Icc B.tIn B.τ))
    (hΦr : ∀ s ∈ Icc B.tIn B.τ, ∀ i ≤ jm, ∀ t ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin i (fun t ↦ R.Phi s t) (Icc B.tIn B.τ) t‖ ≤ Layer.rowG c₁ i * L ^ i * MΦ)
    (hRC : ∀ s ∈ Icc B.tIn B.τ, ContDiffOn ℝ ∞ (fun t ↦ R.Rhat t s) (Icc B.tIn B.τ))
    (hRr : ∀ s ∈ Icc B.tIn B.τ, ∀ i ≤ jm, ∀ t ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin i (fun t ↦ R.Rhat t s) (Icc B.tIn B.τ) t‖ ≤
        Layer.rowG c₁ i * Rt ^ i * ‖R.Rhat t s‖)
    (H : Layer.Pres2) (s ρ : ℝ) (h : ℕ → ℝ) (hs : s ∈ Icc B.tIn B.τ) (hsτ : s < B.τ) (hρ : 0 ≤ ρ)
    (hh0 : ∀ k, 0 ≤ h k) (hhm : Monotone h)
    (hHs : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (H.th.g l q s) ∧ ContDiff ℝ ∞ (H.om.g l q s))
    (hHb : ∀ (l : ℕ) (q : Fin 2) (k : ℕ), Analysis.cnorm k (H.th.g l q s) ≤ ENNReal.ofReal (h k) ∧
      Analysis.cnorm k (H.om.g l q s) ≤ ENNReal.ofReal (B.nu κ N * l * h k) ∧
      tsupport (H.th.g l q s) ⊆ Metric.ball 0 ρ ∧ tsupport (H.om.g l q s) ⊆ Metric.ball 0 ρ) :
    Layer.Pres2TimeRows (Icc s B.τ) (solOp R N s H) jm
      (fun j' k t ↦ Layer.rowG ((9 * c₁) ^ 6) (j' + k) * Rt ^ j' * MΦ ^
        (k + 2 * j') * (1 + ρ) ^ j' *
        ‖R.Rhat t s‖ * h (k + j'))
      (fun j' k t ↦ B.nu κ N * (max H.th.L H.om.L : ℕ) *
        (Layer.rowG ((9 * c₁) ^ 6) (j' + k) * Rt ^ j' * MΦ ^ (k + 2 * j') * (1 + ρ) ^ j' *
          ‖R.Rhat t s‖ * h (k + j'))) :=
  R.layerKin.solOp_timeRows N hν hDc c₁ L Rt MΦ hc₁ hL hLR jm hsup hΦC hΦr hRC hRr H s ρ h hs hsτ hρ
    hh0 hhm hHs hHb

/-- When `|∫ μ| ≤ 1`, `‖Rhat t tIn‖ ≤ e ‖Rtil t tIn‖`. -/
private theorem time_rates_force_ends_ring_s_cyl_0_aux_RhatRtil {κ : ℝ} {M : ℕ} {rg : RingGeom}
    {B : NodeBackground rg}
    (R : NodeRecipeKin κ M B) (t : ℝ) (hμ : |B.imu t| ≤ 1) :
    ‖R.Rhat t B.tIn‖ ≤ Real.exp 1 * ‖R.Rtil t B.tIn‖ := by
  have h0 : B.imu B.tIn = 0 := by unfold NodeBackground.imu; simp
  have hD0 : ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp (B.imu B.tIn) • e 1) :
        R2 →L[ℝ] R2) =
      ContinuousLinearMap.id ℝ R2 := by
    have := Rhat_le_Rtil_aux_cancel (0 : ℝ)
    rw [neg_zero] at this
    rw [h0]
    ext v i
    have hv := congrArg (fun T : R2 →L[ℝ] R2 ↦ T v i) this
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv
    fin_cases i <;> simp [e, Real.exp_zero] at hv ⊢
  have hfac : ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp (B.imu t) • e 1) :
        R2 →L[ℝ] R2).comp (R.Rtil t B.tIn) =
      R.Rhat t B.tIn := by
    unfold NodeRecipeKin.Rtil
    rw [hD0, ContinuousLinearMap.comp_id, ← ContinuousLinearMap.comp_assoc]
    have hc := Rhat_le_Rtil_aux_cancel (B.imu t)
    rw [hc, ContinuousLinearMap.id_comp]
  calc ‖R.Rhat t B.tIn‖ = ‖((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp (B.imu t) • e 1) :
        R2 →L[ℝ] R2).comp (R.Rtil t B.tIn)‖ := by
        cas
    _ ≤ _ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ Real.exp |B.imu t| * ‖R.Rtil t B.tIn‖ :=
      mul_le_mul_of_nonneg_right (Rhat_le_Rtil_aux_diag _) (norm_nonneg _)
    _ ≤ Real.exp 1 * ‖R.Rtil t B.tIn‖ :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hμ) (norm_nonneg _)

/-- Time rows of a packet `g cos(N X + ϑ)` and of its recentred velocity in the ring velocity norm.
-/
private theorem time_rates_force_ends_ring_s_cyl_0_aux_packet_rows (rg : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts rg.r₀ Kop)
    (jtop itop Mb : ℕ) (Cpl : ℝ) (hCpl0 : 0 ≤ Cpl)
    (hCpl : ∀ {a b : ℝ}, a < b → ∀ (φ Tr Ti : ℝ → R2 → ℝ) (N : ℝ),
      Layer.EnvSmooth (Icc a b) φ → Layer.EnvSmooth (Icc a b) Tr →
      Layer.EnvSmooth (Icc a b) Ti → 0 ≤ N →
      ∀ n ≤ jtop,
        Layer.EnvSmooth (Icc a b) (Layer.twistRe (Icc a b) N φ Tr Ti n) ∧
        Layer.EnvSmooth (Icc a b) (Layer.twistIm (Icc a b) N φ Tr Ti n) ∧
        (∀ (ϑ : ℝ), ∀ t ∈ Icc a b, ∀ (y : R2),
          iteratedDerivWithin n (fun s ↦
            Real.cos (N * φ s y + ϑ) * Tr s y - Real.sin (N * φ s y + ϑ) * Ti s y)
              (Icc a b) t =
            Real.cos (N * φ t y + ϑ) * Layer.twistRe (Icc a b) N φ Tr Ti n t y -
              Real.sin (N * φ t y + ϑ) * Layer.twistIm (Icc a b) N φ Tr Ti n t y) ∧
        (∀ t ∈ Icc a b, ∀ (y : R2), (∀ s ∈ Icc a b, Tr s y = 0 ∧ Ti s y = 0) →
          Layer.twistRe (Icc a b) N φ Tr Ti n t y = 0 ∧
          Layer.twistIm (Icc a b) N φ Tr Ti n t y = 0) ∧
        ∀ (V : Set R2) (Φ₁ ν Θ U : ℝ), IsOpen V → 0 ≤ Φ₁ → 1 ≤ ν → 1 ≤ Θ → 0 ≤ U →
          (∀ n', 1 ≤ n' → n' ≤ jtop → ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ itop → ∀ y ∈ V,
            |iteratedPartialDeriv w (fun x ↦
                iteratedDerivWithin n' (fun s ↦ φ s x) (Icc a b) t) y| ≤
              Φ₁ * ν ^ w.length * Θ ^ n') →
          (∀ n' ≤ jtop, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ itop → ∀ y ∈ V,
            |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ Tr s x) (Icc a b) t)
                y| ≤ U * ν ^ w.length * Θ ^ n' ∧
            |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ Ti s x) (Icc a b) t)
                y| ≤ U * ν ^ w.length * Θ ^ n') →
          ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ itop → ∀ y ∈ V,
            |iteratedPartialDeriv w (Layer.twistRe (Icc a b) N φ Tr Ti n t) y| ≤
                Cpl * (1 + N * Φ₁) ^ n * U * ν ^ w.length * Θ ^ n ∧
            |iteratedPartialDeriv w (Layer.twistIm (Icc a b) N φ Tr Ti n t) y| ≤
                Cpl * (1 + N * Φ₁) ^ n * U * ν ^ w.length * Θ ^ n)
    (m : ℕ) (C45 : ℝ) (e45 : ℕ) (hC45 : 0 ≤ C45)
    (h45 : ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseRegimeRing rg X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (ϑ : ℝ) (g : R2 → ℝ),
        ContDiff ℝ ∞ g → tsupport g ⊆ Metric.ball (0 : R2) ℓ' →
        Analysis.cnorm m (fun x ↦ g x * Real.sin (Layer.phaseΦ N l X ϑ x)) ≤
            ENNReal.ofReal (C45 * (γ + CX) ^ e45 * ∑ i ∈ Finset.range (m + 1),
                Analysis.cn i g * (N * l) ^ (m - i)) ∧
          Analysis.cnorm m (fun x ↦ g x * Real.cos (Layer.phaseΦ N l X ϑ x)) ≤
            ENNReal.ofReal (C45 * (γ + CX) ^ e45 * ∑ i ∈ Finset.range (m + 1),
                Analysis.cn i g * (N * l) ^ (m - i)))
    (Cv : ℝ) (ev : ℕ) (hCv : 0 ≤ Cv)
    (hvel : ∀ (xc : R2), rg.NodeOK xc → ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ),
                PhaseRegimeRing rg X M γ CX ℓ' →
      ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
        EnvHypRing rg g ℓ' G0 lam (N * l) (m + 2 * Mb + 2) → ∀ ϑ : ℝ,
          velCnormRing rg xc m (KN Kop xc (Layer.packet N l X ϑ g)) ≤
            ENNReal.ofReal (Cv * (γ + CX) ^ ev * G0 *
                ((N * l) ^ m / (N * l) + (2 * N * l) ^ m * (lam / (N * l)) ^ (Mb + 1))))
    (xc : R2) (hxc : rg.NodeOK xc)
    {a b : ℝ} (hab : a < b) (X g : ℝ → R2 → ℝ) (N γ CX ℓ' r₁ Φ₁ ν Θ U : ℝ) (M : ℕ) (ϑ : ℝ)
    (hX : Layer.EnvSmooth (Icc a b) X) (hg : Layer.EnvSmooth (Icc a b) g)
    (hph : ∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') (hN : 1 ≤ N) (hνr : rg.r₀⁻¹ ≤ ν)
                (hℓR : ℓ' ≤ rg.R₀)
    (hΦ₁ : 0 ≤ Φ₁) (hν : 1 ≤ ν) (hνN : ν ≤ N) (hνℓ : 1 ≤ ν * ℓ') (hΘ : 1 ≤ Θ) (hU : 0 ≤ U)
                (hr₁ : r₁ < ℓ')
    (him : m + 2 * Mb + 2 ≤ itop)
    (hXr : ∀ n', 1 ≤ n' → n' ≤ jtop → ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ itop →
                ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ X s x) (Icc a b) t) y| ≤
          Φ₁ * ν ^ w.length * Θ ^ n')
    (hgr : ∀ n' ≤ jtop, ∀ t ∈ Icc a b, ∀ w : List (Fin 2), w.length ≤ itop →
          ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ g s x) (Icc a b) t) y| ≤
          U * ν ^ w.length * Θ ^ n')
    (hgz : ∀ s ∈ Icc a b, ∀ y : R2, r₁ < ‖y‖ → g s y = 0) :
    ∀ j' ≤ jtop, ∀ t ∈ Icc a b,
      ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin j' (fun s ↦
          g s x * Real.cos (N * X s x + ϑ)) (Icc a b) t) ∧
      HasCompactSupport (fun x ↦
          iteratedDerivWithin j' (fun s ↦ g s x * Real.cos (N * X s x + ϑ)) (Icc a b) t) ∧
      tsupport (fun x ↦ iteratedDerivWithin j' (fun s ↦
          g s x * Real.cos (N * X s x + ϑ)) (Icc a b) t) ⊆ Metric.closedBall (0 : R2) r₁ ∧
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin j' (fun s ↦
          g s x * Real.cos (N * X s x + ϑ)) (Icc a b) t) ≤
        ENNReal.ofReal (2 * (C45 * (γ + CX) ^ e45 *
          ((Cpl * (1 + N * Φ₁) ^ j' * U * Θ ^ j') *
            ∑ i ∈ Finset.range (m + 1), ν ^ i * N ^ (m - i)))) ∧
      velCnormRing rg xc m (KN Kop xc (fun x ↦
          iteratedDerivWithin j' (fun s ↦ g s x * Real.cos (N * X s x + ϑ)) (Icc a b) t)) ≤
        ENNReal.ofReal (2 * (Cv * (γ + CX) ^ ev * (Cpl * (1 + N * Φ₁) ^ j' * U * Θ ^ j') *
          (N ^ m / N + (2 * N) ^ m * (ν / N) ^ (Mb + 1)))) := by
  intro j' hj' t ht
  have hN0 : 0 ≤ N := by linarith
  obtain ⟨hPs, hQs, hid, hvan, hrows⟩ :=
    hCpl hab X g (fun _ _ ↦ (0 : ℝ)) N hX hg contDiffOn_const hN0 j' hj'
  have hV : IsOpen (Metric.ball (0 : R2) (2 * ℓ')) := Metric.isOpen_ball
  have hrw := hrows (Metric.ball (0 : R2) (2 * ℓ')) Φ₁ ν Θ U hV hΦ₁ hν hΘ hU hXr
      (fun n' hn' t' ht' w hw y hy ↦ by
    refine ⟨hgr n' hn' t' ht' w hw y hy, ?_⟩
    have e : (fun _ : R2 ↦ iteratedDerivWithin n' (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) t') =
        fun _ ↦ 0 := by
      norm_num
    rw [e, Analysis.iterPartial_zero w]
    simp only [abs_zero]; positivity) t ht
  set P : R2 → ℝ := Layer.twistRe (Icc a b) N X g (fun _ _ ↦ (0 : ℝ)) j' t with hPdef
  set Q : R2 → ℝ := Layer.twistIm (Icc a b) N X g (fun _ _ ↦ (0 : ℝ)) j' t with hQdef
  set G0 : ℝ := Cpl * (1 + N * Φ₁) ^ j' * U * Θ ^ j' with hG0def
  have hG00 : 0 ≤ G0 := by positivity
  have hϕ : ∀ (θ₀ : ℝ) (x : R2), Layer.phaseΦ N 1 (X t) θ₀ x = N * X t x + θ₀ := fun θ₀ x ↦ by
    simp [Layer.phaseΦ, Layer.phiL]
  have hF :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦ g s x * Real.cos (N * X s x + ϑ)) (Icc a b) t) =
      fun x ↦ Layer.packet N 1 (X t) ϑ P x + Layer.packet N 1 (X t) (ϑ + Real.pi / 2) Q x := by
    funext x
    have e1 : (fun s ↦ g s x * Real.cos (N * X s x + ϑ)) = fun s ↦
        Real.cos (N * X s x + ϑ) * g s x - Real.sin (N * X s x + ϑ) * 0 := by
      funext s; ring
    rw [e1, hid ϑ t ht x]
    simp only [Layer.packet, hϕ, hPdef, hQdef]
    rw [show N * X t x + (ϑ + Real.pi / 2) = (N * X t x + ϑ) + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two]
    ring
  have hPsm : ContDiff ℝ ∞ P := Layer.timeRows_recip_aux_slice hab _ hPs t ht
  have hQsm : ContDiff ℝ ∞ Q := Layer.timeRows_recip_aux_slice hab _ hQs t ht
  have hPQz : ∀ y : R2, r₁ < ‖y‖ → P y = 0 ∧ Q y = 0 := fun y hy ↦
    hvan t ht y (fun s hs ↦ ⟨hgz s hs y hy, rfl⟩)
  have hPt : tsupport P ⊆ Metric.closedBall (0 : R2) r₁ :=
    @Evolution.tsupport_subset_of_vanish P r₁ (fun y hy ↦ (hPQz y hy).1)
  have hQt : tsupport Q ⊆ Metric.closedBall (0 : R2) r₁ :=
    @Evolution.tsupport_subset_of_vanish Q r₁ (fun y hy ↦ (hPQz y hy).2)
  have hcb : Metric.closedBall (0 : R2) r₁ ⊆ Metric.ball (0 : R2) ℓ' :=
    Metric.closedBall_subset_ball hr₁
  have hℓ' : 0 < ℓ' := (hph t ht).ℓ'_pos
  have hbb : Metric.ball (0 : R2) ℓ' ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.ball_subset_ball (by linarith)
  have hPc : HasCompactSupport P :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) r₁) (isClosed_tsupport _) hPt
  have hQc : HasCompactSupport Q :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) r₁) (isClosed_tsupport _) hQt
  have hPb := Layer.time_rates_force_ends_aux_cn_of_rows P _ ((hPt.trans hcb).trans hbb)
      G0 ν hG00 hν itop
    (fun w hw y hy ↦ by rw [hG0def]; exact (hrw w hw y hy).1.trans (le_of_eq (by ring)))
  have hQb := Layer.time_rates_force_ends_aux_cn_of_rows Q _ ((hQt.trans hcb).trans hbb)
      G0 ν hG00 hν itop
    (fun w hw y hy ↦ by rw [hG0def]; exact (hrw w hw y hy).2.trans (le_of_eq (by ring)))
  have hPE : EnvHypRing rg P ℓ' G0 ν (N * (1 : ℕ)) (m + 2 * Mb + 2) :=
    ⟨hPsm, hPt.trans hcb, hG00, hνr, by simpa using hνN, hνℓ, fun i hi ↦ hPb i (hi.trans him)⟩
  have hQE : EnvHypRing rg Q ℓ' G0 ν (N * (1 : ℕ)) (m + 2 * Mb + 2) :=
    ⟨hQsm, hQt.trans hcb, hG00, hνr, by simpa using hνN, hνℓ, fun i hi ↦ hQb i (hi.trans him)⟩
  have hcosm : ∀ θ₀ : ℝ, ContDiff ℝ ∞ (fun x ↦ Real.cos (Layer.phaseΦ N 1 (X t) θ₀ x)) :=
    fun θ₀ ↦ by
    have hXs : ContDiff ℝ ∞ (X t) := Layer.timeRows_recip_aux_slice hab X hX t ht
    exact Real.contDiff_cos.comp
        ((contDiff_const.mul ((contDiff_const.mul hXs))).add contDiff_const)
  have hpk1 : ContDiff ℝ ∞ (Layer.packet N 1 (X t) ϑ P) := hPsm.mul (hcosm ϑ)
  have hpk2 : ContDiff ℝ ∞ (Layer.packet N 1 (X t) (ϑ + Real.pi / 2) Q) := hQsm.mul (hcosm _)
  have hpk1c : HasCompactSupport (Layer.packet N 1 (X t) ϑ P) := hPc.mul_right
  have hpk2c : HasCompactSupport (Layer.packet N 1 (X t) (ϑ + Real.pi / 2) Q) := hQc.mul_right
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hF]; exact hpk1.add hpk2
  · rw [hF]; exact hpk1c.add hpk2c
  · rw [hF]
    refine @Evolution.tsupport_subset_of_vanish _ r₁ (fun y hy ↦ ?_)
    simp only [Layer.packet, (hPQz y hy).1, (hPQz y hy).2, zero_mul, add_zero]
  · rw [hF, ← Analysis.cnormOn_univ]
    have h1 := (h45 (X t) M γ CX ℓ' (hph t ht) N hN 1 le_rfl ϑ P hPsm (hPt.trans hcb)).2
    have h2 :=
      (h45 (X t) M γ CX ℓ' (hph t ht) N hN 1 le_rfl (ϑ + Real.pi / 2) Q hQsm (hQt.trans hcb)).2
    have hcnP : ∀ i ∈ Finset.range (m + 1), Analysis.cn i P ≤ G0 * ν ^ i := fun i hi ↦ by
      have hi' : i ≤ itop := by have := Finset.mem_range.mp hi; omega
      have htop : Analysis.cnorm i P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hPb i hi')
      exact (Analysis.cnorm_le_ofReal_iff htop (by positivity)).1 (hPb i hi')
    have hcnQ : ∀ i ∈ Finset.range (m + 1), Analysis.cn i Q ≤ G0 * ν ^ i := fun i hi ↦ by
      have hi' : i ≤ itop := by have := Finset.mem_range.mp hi; omega
      have htop : Analysis.cnorm i Q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hQb i hi')
      exact (Analysis.cnorm_le_ofReal_iff htop (by positivity)).1 (hQb i hi')
    have hγCX : 0 ≤ γ + CX := by linarith [(hph t ht).one_le_γ, (hph t ht).CX_pos]
    have hS : ∀ (gg : R2 → ℝ), (∀ i ∈ Finset.range (m + 1), Analysis.cn i gg ≤ G0 * ν ^ i) →
        C45 * (γ + CX) ^ e45 * ∑ i ∈ Finset.range (m + 1),
          Analysis.cn i gg * (N * (1 : ℕ)) ^ (m - i) ≤
          C45 * (γ + CX) ^ e45 * (G0 * ∑ i ∈ Finset.range (m + 1), ν ^ i * N ^ (m - i)) := by
      intro gg hgg
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Nat.cast_one, mul_one]
      calc Analysis.cn i gg * N ^ (m - i) ≤
            (G0 * ν ^ i) * N ^ (m - i) := mul_le_mul_of_nonneg_right (hgg i hi) (by positivity)
        _ = G0 * (ν ^ i * N ^ (m - i)) := by ring
    have hb0 : 0 ≤ C45 * (γ + CX) ^ e45 *
        (G0 * ∑ i ∈ Finset.range (m + 1), ν ^ i * N ^ (m - i)) := by positivity
    have h1' := h1.trans (ENNReal.ofReal_le_ofReal (hS P hcnP))
    have h2' := h2.trans (ENNReal.ofReal_le_ofReal (hS Q hcnQ))
    rw [← Analysis.cnormOn_univ] at h1' h2'
    refine (Evolution.cnormOn_add_le isOpen_univ hpk1.contDiffOn
        hpk2.contDiffOn hb0 hb0 h1' h2').trans
        (le_of_eq ?_)
    congr 1; ring
  · have hr₁R : r₁ ≤ rg.R₀ := by linarith
    have hpk1t : tsupport (Layer.packet N 1 (X t) ϑ P) ⊆ Metric.closedBall (0 : R2) r₁ :=
      (tsupport_mul_subset_left (f := P)).trans hPt
    have hpk2t : tsupport (Layer.packet N 1 (X t) (ϑ + Real.pi / 2) Q) ⊆
        Metric.closedBall (0 : R2) r₁ :=
      (tsupport_mul_subset_left (f := Q)).trans hQt
    have hadm1 := vDiff_ring_s_cyl_4_aux_p9_adm rg xc hxc _ hpk1 r₁ hr₁R hpk1t
    have hadm2 := vDiff_ring_s_cyl_4_aux_p9_adm rg xc hxc _ hpk2 r₁ hr₁R hpk2t
    rw [hF, vDiff_ring_s_cyl_4_aux_p9_KN_add hK xc _ _ hadm1 hadm2]
    have hv1 := hvel xc hxc (X t) M γ CX ℓ' (hph t ht) N hN 1 le_rfl P G0 ν hPE ϑ
    have hv2 := hvel xc hxc (X t) M γ CX ℓ' (hph t ht) N hN 1 le_rfl Q G0 ν hQE (ϑ + Real.pi / 2)
    simp only [Nat.cast_one, mul_one] at hv1 hv2
    have hb0 : 0 ≤ Cv * (γ + CX) ^ ev * G0 * (N ^ m / N + (2 * N) ^ m * (ν / N) ^ (Mb + 1)) := by
      have hγCX : 0 ≤ γ + CX := by linarith [(hph t ht).one_le_γ, (hph t ht).CX_pos]
      positivity
    refine (vDiff_ring_s_cyl_4_aux_p9_vel_add rg xc m _ _
      (vDiff_ring_s_cyl_4_aux_p9_KN_smooth hK xc _ hadm1)
      (vDiff_ring_s_cyl_4_aux_p9_KN_smooth hK xc _ hadm2)).trans ?_
    refine (add_le_add hv1 hv2).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add hb0 hb0]
    congr 1; ring

/-- The insertion force vanishes outside a ball of radius `r₁ < γ* ℓ`. -/
private theorem time_rates_force_ends_ring_s_cyl_0_aux_insF_zero (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hS : RecipeHyp p R K Nprev Cg) :
    ∃ r₁ : ℝ, r₁ < p.gammaStar * p.ell ∧ ∀ s ∈ Icc B.tIn B.τ, ∀ y : R2, r₁ < ‖y‖ →
      (insertionForce Pr p R Nprev).th.g 1 0 s y = 0 ∧
      (insertionForce Pr p R Nprev).om.g 1 0 s y = 0 := by
  obtain ⟨r', hr'1, hsub⟩ :=
    exists_lt_subset_ball (isClosed_tsupport Pr.f) Pr.hf.smooth.support_subset
  have hwf := hS.wf
  obtain ⟨hopen, h0⟩ := isOpen_halfPlane_zero_mem g
  have hslab : Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} :=
    fun z hz ↦ ⟨hz.1, halfPlane_subset_halfPlaneN (hwf.node_ok z.1 hz.1) hz.2⟩
  have hUprod : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    exact hwf.smoothU.mono hslab
  have hDc : ContinuousOn (fun t ↦ B.toBackground.D t) (Icc B.tIn B.τ) :=
    ((Kit.fderiv_slice_contDiffOn_open B.U B.tIn B.τ hwf.tIn_lt _ hopen hUprod).2.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht ↦ ⟨ht, h0⟩)).congr fun t _ ↦ rfl
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  have hNpos : 0 < p.N := p.N_pos
  have hell : 0 < p.ell := p.ell_pos
  have hγ : 0 < p.gammaStar := by
    have h1 := hS.deform B.tIn htIn B.tIn htIn
    rw [R.flow.init B.tIn htIn, ContinuousLinearMap.norm_id] at h1
    linarith
  have hr0 : max r' 0 < 1 := max_lt hr'1 one_pos
  refine ⟨p.gammaStar * p.ell * max r' 0, ?_, fun s hs y hy ↦ ?_⟩
  · calc p.gammaStar * p.ell * max r' 0 <
          p.gammaStar * p.ell * 1 := mul_lt_mul_of_pos_left hr0 (mul_pos hγ hell)
      _ = p.gammaStar * p.ell := mul_one _
  obtain ⟨hθ, hω, -⟩ := time_rates_force_ends_ring_s_cyl_0_aux_vcoef Pr p R Nprev s y
  suffices hf0 : Pr.f (p.ell⁻¹ • R.backLabel s B.tIn y) = 0 by grind
  by_contra hne
  have hmem : p.ell⁻¹ • R.backLabel s B.tIn y ∈ Metric.ball (0 : R2) r' :=
    hsub (subset_tsupport _ (Function.mem_support.mpr hne))
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hell,
      inv_mul_lt_iff₀ hell] at hmem
  have hinv : R.Phi s B.tIn (R.Phi B.tIn s y) = y := by
    have h := Layer.linPropagator_inv (fun t ↦ B.D t) B.tIn B.τ hDc R.Phi R.flow B.tIn htIn s hs
    simpa using DFunLike.congr_fun h y
  have hy' : ‖y‖ ≤ p.gammaStar * ‖R.Phi B.tIn s y‖ := by
    conv_lhs => rw [← hinv]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hS.deform B.tIn htIn s hs) (norm_nonneg _))
  have hbl : R.backLabel s B.tIn y = R.Phi B.tIn s y := rfl
  rw [hbl] at hmem
  have : ‖y‖ < p.gammaStar * (p.ell * r') := hy'.trans_lt (mul_lt_mul_of_pos_left hmem hγ)
  have : p.gammaStar * (p.ell * r') ≤ p.gammaStar * p.ell * max r' 0 := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_pos hγ hell).le
  linarith

/-- The insertion force in closed form: the derivative of the ramp times the evolved seed, and the
good forces of piece 0 are its single realized mode. -/
private theorem time_rates_force_ends_ring_s_cyl_0_aux_insF_eq (Kop : (R2 → ℝ) → R2 → R2)
    (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) :
    ((insertionForce Pr p R Nprev).th.g 1 0 = fun s x ↦
      rampDeriv Pr B Nprev s * (solOp R p.N B.tIn (seedMode Pr p)).th.g 1 0 s x) ∧
    ((insertionForce Pr p R Nprev).om.g 1 0 = fun s x ↦
      rampDeriv Pr B Nprev s * (solOp R p.N B.tIn (seedMode Pr p)).om.g 1 0 s x) ∧
    (∀ s x, FgoodG Kop Pr p R Nprev 0 s x =
      (insertionForce Pr p R Nprev).th.g 1 0 s x *
        Real.cos (p.N * R.X s x + (Analysis.slotPhase 0 - Real.pi / 2))) ∧
    (∀ s x, FgoodO Kop Pr p R Nprev 0 s x = (insertionForce Pr p R Nprev).om.g 1 0 s x *
      Real.cos (p.N * R.X s x + Analysis.slotPhase 0)) := by
  refine ⟨rfl, rfl, fun s x ↦ ?_, fun s x ↦ ?_⟩
  · have h := congrFun (time_rates_force_ends_ring_s_cyl_0_aux_vreal Pr p R Nprev s).1 x
    rw [show FgoodG Kop Pr p R Nprev 0 s x =
        Layer.Pres2.realTh R.X p.N (insertionForce Pr p R Nprev) s x from by simp [FgoodG], h,
      ← Real.cos_sub_pi_div_two]
    simp only [Layer.Pres2.phase, Nat.cast_one, mul_one]
    ring_nf
  · have h := congrFun (time_rates_force_ends_ring_s_cyl_0_aux_vreal Pr p R Nprev s).2 x
    rw [show FgoodO Kop Pr p R Nprev 0 s x =
        Layer.Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) s x from by simp [FgoodO], h]
    simp only [Layer.Pres2.phase, Nat.cast_one, mul_one]

/-- Time rows of the insertion force: its `j'`-th time derivatives have swirl and velocity-form
norms of order `m0 - j'` at most `L ^ j' N ^ (-1/4) / 2`. -/
private theorem time_rates_force_ends_ring_s_cyl_0_aux_itemA (rg : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts rg.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm (p.m0 - j') (fun x ↦
          iteratedDerivWithin j' (fun s ↦ FgoodG Kop Pr p R Nprev 0 s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2) ∧
        velCnormRing rg (B.xc t) (p.m0 - j')
            (velFormRing Kop (B.xc t) (fun x ↦
              iteratedDerivWithin j' (fun s ↦ FgoodO Kop Pr p R Nprev 0 s x) (Icc B.tIn B.τ) t)) ≤
          ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2) := by
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  have hMβ1 : 1 ≤ Mβ := by cas
  obtain ⟨itop, hitop⟩ : ∃ itop : ℕ, itop = m0β + 2 * Mβ + 2 := ⟨_, rfl⟩
  choose Cpl hCpl0 hCpl using fun jm ↦ Layer.phaseLeibniz_rows jm itop
  choose C45 hC45 e45 h45 using exists_cnorm_mul_sin_cos_phase_le_ring rg
  choose Cv hCv ev hvel using fun m ↦ s_lit3_1_aux_velPacket rg Kop hK m Mβ
  obtain ⟨c₁, hc₁def⟩ : ∃ c₁ : ℝ, c₁ = ((9 : ℝ) * 9) ^ 6 := ⟨_, rfl⟩
  have hc₁ : (1 : ℝ) ≤ c₁ := by rw [hc₁def]; norm_num
  obtain ⟨N₁, hN₁def⟩ : ∃ N₁ : ℝ, N₁ = (max 1 rg.r₀⁻¹) ^ (1 / (2 * β)) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂, N₂, hphf⟩ := timeRows_phaseFactors_ring rg β Cg
  obtain ⟨Cx, Cb, hCxb1, hCbm, N₃, hamp⟩ := timeRows_kin_ring rg β Cg hCg
  have hCb1 : ∀ n, 1 ≤ Cb n := fun n ↦ (hCxb1 n).2
  obtain ⟨N₄, _⟩ : ∃ N₄ : ℝ, N₄ = 0 := ⟨_, rfl⟩
  obtain ⟨Wb, hWb0, hramp⟩ := Layer.time_rates_force_ends_aux_ramp Pr itop
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = Analysis.cn (itop + m0β) Pr.f := ⟨_, rfl⟩
  have hCf0 : 0 ≤ Cf := by rw [hCf]; exact Analysis.cn_nonneg _ _
  obtain ⟨CplM, hCplM⟩ : ∃ x : ℝ, x = ∑ i ∈ Finset.range (m0β + 1), Cpl i := ⟨_, rfl⟩
  obtain ⟨C45M, hC45M⟩ : ∃ x : ℝ, x = ∑ i ∈ Finset.range (m0β + 1), C45 i := ⟨_, rfl⟩
  obtain ⟨e45M, he45M⟩ : ∃ x : ℕ, x = ∑ i ∈ Finset.range (m0β + 1), e45 i := ⟨_, rfl⟩
  obtain ⟨CvM, hCvM⟩ : ∃ x : ℝ, x = ∑ i ∈ Finset.range (m0β + 1), Cv i := ⟨_, rfl⟩
  obtain ⟨evM, hevM⟩ : ∃ x : ℕ, x = ∑ i ∈ Finset.range (m0β + 1), ev i := ⟨_, rfl⟩
  have hCplM0 : 0 ≤ CplM := by rw [hCplM]; exact Finset.sum_nonneg fun i _ ↦ hCpl0 i
  have hC45M0 : 0 ≤ C45M := by rw [hC45M]; exact Finset.sum_nonneg fun i _ ↦ hC45 i
  have hCvM0 : 0 ≤ CvM := by rw [hCvM]; exact Finset.sum_nonneg fun i _ ↦ hCv i
  obtain ⟨R₁, hR₁⟩ : ∃ x : ℝ, x = Layer.rowG c₁ (m0β + itop) := ⟨_, rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ x : ℝ, x = Layer.rowG c₂ (m0β + 1) := ⟨_, rfl⟩
  have hR₁1 : 1 ≤ R₁ := by rw [hR₁]; exact one_le_pow₀ hc₁
  have hR₂1 : 1 ≤ R₂ := by rw [hR₂]; exact one_le_pow₀ hc₂
  obtain ⟨KU, hKU⟩ : ∃ x : ℝ, x = Wb * R₁ * Cf * Real.exp 4 := ⟨_, rfl⟩
  have hKU0 : 0 ≤ KU := by rw [hKU]; have := Real.exp_pos 4; positivity
  obtain ⟨AS, hAS⟩ : ∃ x : ℝ, x = 64 * c₂ * (10 + 2 * R₂) := ⟨_, rfl⟩
  obtain ⟨eTh, heTh⟩ : ∃ x : ℕ, x = e45M + 2 * m0β + 1 := ⟨_, rfl⟩
  obtain ⟨eOm, heOm⟩ : ∃ x : ℕ, x = evM + 2 * m0β + Mβ + 2 := ⟨_, rfl⟩
  obtain ⟨ATh, hATh⟩ : ∃ x : ℝ, x = 2 * C45M * CplM * ((m0β : ℝ) + 1) * KU := ⟨_, rfl⟩
  obtain ⟨AOm, hAOm⟩ : ∃ x : ℝ, x = 2 * CvM * CplM * (1 + 2 ^ m0β) * KU := ⟨_, rfl⟩
  obtain ⟨N₅, hN₅⟩ := Layer.polylog_absorb (2 * ATh * (AS * Cb m0β) ^ eTh) ((Cb m0β + 4 * Cg) * eTh)
      (3 / 4) (by norm_num)
  obtain ⟨N₆, hN₆⟩ := Layer.polylog_absorb (2 * AOm * (AS * Cb m0β) ^ eOm) ((Cb m0β + 4 * Cg) * eOm)
      (3 / 4) (by norm_num)
  obtain ⟨N₇, hN₇⟩ := Layer.polylog_absorb 2 Cg (1 - 2 * β) (by linarith)
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max (max N₅ N₆) N₇), ?_⟩
  intro p hp hN κ B R K Nprev hH _ hA hramp3 _ j L hBTD hNL j' hj' hjm0 t ht
  have hG := hH.gauge
  have hramp4 : ∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 4 := by
    intro t' ht' hle
    have h1 := time_rates_force_ends_ring_s_cyl_0_aux_RhatRtil R t' (hH.imu_le t' ht')
    have h2 := hramp3 t' ht' hle
    calc ‖R.Rhat t' B.tIn‖ ≤ Real.exp 1 * ‖R.Rtil t' B.tIn‖ := h1
      _ ≤ Real.exp 1 * Real.exp 3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
      _ = Real.exp 4 := by rw [← Real.exp_add]; norm_num
  have hN₁ : N₁ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ p.N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hN
  have hN5' :=
    hN₅ p.N
        (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hN)
  have hN6' :=
    hN₆ p.N
        (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hN)
  have hN7' := hN₇ p.N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 < Real.log p.N := by linarith
  have hm0 : p.m0 = m0β := by rw [hm0β]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hjtop : j' ≤ m0β := hm0 ▸ hjm0
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ, G = p.gauge Cg := ⟨_, rfl⟩
  have hPG : K.P ≤ G := by rw [hGdef]; exact hG.P
  have hG1 : 1 ≤ G := le_trans K.P_one hPG
  have hG0 : 0 ≤ G := by linarith
  have hγs : 1 ≤ p.gammaStar := by
    unfold Layer.LayerParams.gammaStar
    rw [le_div_iff₀ hG.psi0_pos]; linarith [hG.psi0_le]
  have hγG : p.gammaStar ≤ G := by rw [hGdef]; exact hG.gammaStar
  have hγ0 : 0 < p.gammaStar := by linarith
  have hNp1 : 1 ≤ Nprev := hG.Nprev.1
  have hNpG : Nprev ≤ G := by rw [hGdef]; exact hG.Nprev.2
  have hκG : κ ≤ G := by rw [hGdef]; exact hG.kappa.2.1
  have hAfG : B.Aflat ≤ G := by rw [hGdef]; exact hG.Aflat.2
  have hCXG : K.CX ≤ G := by rw [hGdef]; exact hG.CX
  have hκ0 : 0 < κ := hG.kappa.1
  have hAf1 : 1 ≤ B.Aflat := hG.Aflat.1
  have hσG : B.sigma κ ≤ G := by
    unfold Layer.Background.sigma
    calc Real.sqrt (κ * B.Aflat) ≤
          Real.sqrt (G * G) := Real.sqrt_le_sqrt (mul_le_mul hκG hAfG (by linarith) hG0)
      _ = G := Real.sqrt_mul_self hG0
  have hσ0 : 0 ≤ B.sigma κ := by unfold Layer.Background.sigma; exact Real.sqrt_nonneg _
  have hnuG : B.nu κ p.N ≤ p.N * G := by
    have h1 : κ / B.Aflat ≤ G * G := by
      rw [div_le_iff₀ (by linarith)]
      calc κ ≤ G := hκG
        _ = G * 1 * 1 := by ring
        _ ≤ G * G * B.Aflat := mul_le_mul (mul_le_mul_of_nonneg_left hG1 hG0) hAf1 zero_le_one
            (by positivity)
    have h2 : Real.sqrt (κ / B.Aflat) ≤ G :=
      (Real.sqrt_le_sqrt h1).trans (le_of_eq (Real.sqrt_mul_self hG0))
    change p.N * Real.sqrt (κ / B.Aflat) ≤ p.N * G
    exact mul_le_mul_of_nonneg_left h2 hNpos.le
  have hnu0 : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; positivity
  have hell : 0 < p.ell := p.ell_pos
  have hellN : p.ell = p.N ^ (-(2 * p.β)) := rfl
  have hellinv : p.ell⁻¹ = p.N ^ (2 * p.β) := by rw [hellN, Real.rpow_neg hNpos.le, inv_inv]
  have hN2b : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_pos])
  have hell1 : p.ell ≤ 1 := by rw [← inv_inv p.ell, hellinv]; exact inv_le_one_of_one_le₀ hN2b
  have hθS : p.thetaSeed = p.N ^ (-(1 : ℝ) - p.m0) := rfl
  have hθ0 : 0 ≤ p.thetaSeed := by rw [hθS]; exact Real.rpow_nonneg hNpos.le _
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hab.le
  have hL1 : 1 ≤ L := K.P_one.trans hBTD.planar.P_le
  have hL0 : 0 ≤ L := by linarith
  have hP0 : 0 ≤ K.P := le_trans zero_le_one K.P_one
  have hB' : BgTimeDataRing κ p B K j' L := bgTimeDataRing_mono hBTD hj'
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = p.m0 - j' := ⟨_, rfl⟩
  have hjm : j' + m = p.m0 := by omega
  have hmle : m ≤ m0β := by omega
  have him : m + 2 * Mβ + 2 ≤ itop := by omega
  obtain ⟨Λb, hΛb⟩ : ∃ x : ℝ, x = Cb m0β * Real.log p.N ^ Cb m0β := ⟨_, rfl⟩
  have hΛb1 : 1 ≤ Λb := by
    rw [hΛb]; exact one_le_mul_of_one_le_of_one_le (hCb1 _)
        (Real.one_le_rpow hlog1 (le_trans zero_le_one (hCb1 _)))
  obtain ⟨S, hSdef⟩ : ∃ x : ℝ, x = AS * Λb * G ^ 4 := ⟨_, rfl⟩
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ G ^ 2 := fun s hs ↦ by
    rw [hGdef]; exact Xt_le_gauge_ring rg Cg p R K Nprev hH s hs
  obtain ⟨-, -, hBa⟩ := hamp p hp hN₃ R K Nprev hH hA j' L hB'
  obtain ⟨bbar, hbbar⟩ : ∃ x : ℝ, x = Λb * L := ⟨_, rfl⟩
  have hbbarb : ∀ a ≤ j', ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    refine (hBa a ha s hs).trans ?_
    have h1 : Cb a ≤ Cb m0β := hCbm a m0β (ha.trans hjtop)
    have h2 : Real.log p.N ^ Cb a ≤ Real.log p.N ^ Cb m0β :=
      Real.rpow_le_rpow_of_exponent_le hlog1 h1
    have h3 : 0 ≤ Real.log p.N ^ Cb a := Real.rpow_nonneg hlog0.le _
    calc Cb a * Real.log p.N ^ Cb a * L ^ (a + 1) =
          (Cb a * Real.log p.N ^ Cb a * L) * L ^ a := by ring
      _ ≤ (Cb m0β * Real.log p.N ^ Cb m0β * L) * L ^ a := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hL0 a)
          exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 h3 (le_trans zero_le_one (hCb1 _))) hL0
      _ = bbar * L ^ a := by rw [hbbar, hΛb]
  have hMΦ : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, ‖R.Phi t s‖ ≤ p.gammaStar :=
    fun s hs t' ht' ↦ hH.deform s hs t' ht'
  obtain ⟨h, hh0, hhm, hhs, hhb, hhsz, hL1s, hL2s⟩ :=
    Layer.time_rates_force_ends_aux_seed Pr p κ B.toBackground hN1 B.tIn
  have hL1s' : (seedMode Pr p).th.L = 1 := hL1s
  have hL2s' : (seedMode Pr p).om.L = 0 := hL2s
  have hDc : ContinuousOn (fun t ↦ B.D t) (Icc B.tIn B.τ) := hB'.planar.smoothD.continuousOn
  have hprops := timeRows_mainPiece_ring_s_pot_2_aux_props p R K Nprev Cg hH j' L hB' bbar hbbarb
  have hsolH' := time_rates_force_ends_ring_s_cyl_0_aux_solRows R p.N hnu0 hDc 9 L
      (L + bbar * B.sigma κ) p.gammaStar
    (by norm_num) hL1 (le_add_of_nonneg_right (mul_nonneg (by rw [hbbar]; positivity) hσ0))
      (j' + 1) hMΦ
    (fun s hs ↦ (hprops s hs).2.1.1)
    (fun s hs i hi t' ht' ↦ ((hprops s hs).2.1.2 i hi t' ht').trans
      (mul_le_mul_of_nonneg_left (hMΦ t' ht' s hs) (by unfold Layer.rowG; positivity)))
    (fun s hs ↦ (hprops s hs).2.2.1) (fun s hs i hi t' ht' ↦ (hprops s hs).2.2.2 i hi t' ht')
    (seedMode Pr p) B.tIn p.ell h htIn hab hell.le hh0 hhm hhs hhb
  rw [← hc₁def] at hsolH'
  have hsolH := hsolH'
  obtain ⟨⟨hGθs, hGθr⟩, ⟨hGωs, hGωr⟩⟩ := hsolH
  obtain ⟨Gθ, hGθ⟩ : ∃ G' : ℝ → R2 → ℝ, G' = (solOp R p.N B.tIn (seedMode Pr p)).th.g 1 0 :=
    ⟨_, rfl⟩
  obtain ⟨Gω, hGω⟩ : ∃ G' : ℝ → R2 → ℝ, G' = (solOp R p.N B.tIn (seedMode Pr p)).om.g 1 0 :=
    ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ x : ℝ, x = L + bbar * B.sigma κ := ⟨_, rfl⟩
  have hbbar0 : 0 ≤ bbar := by rw [hbbar]; positivity
  obtain ⟨νe, hνe⟩ : ∃ x : ℝ, x = 2 * p.gammaStar * p.N ^ (2 * p.β) := ⟨_, rfl⟩
  obtain ⟨Θe, hΘe⟩ : ∃ x : ℝ, x = L' * p.gammaStar ^ 2 * (1 + p.ell) * (2 * p.N ^ (2 * p.β)) :=
    ⟨_, rfl⟩
  have hνe1 : 1 ≤ νe := by rw [hνe]; exact one_le_mul_of_one_le_of_one_le (by linarith) hN2b
  obtain ⟨K₀, hK₀⟩ : ∃ x : ℝ, x = R₁ * p.thetaSeed * Cf := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  have hrowG : ∀ j'' ≤ j', ∀ k ≤ itop, Layer.rowG c₁ (j'' + k) ≤ R₁ := by
    intro j'' hj'' k hk; rw [hR₁]; unfold Layer.rowG
    exact pow_le_pow_right₀ hc₁ (Nat.pow_le_pow_left (by omega) 2)
  have hAbd : ∀ j'' ≤ j', ∀ k ≤ itop, ∀ t ∈ Icc B.tIn B.τ,
      Layer.rowG c₁ (j'' + k) * (L + bbar * B.sigma κ) ^ j'' * p.gammaStar ^ (k + 2 * j'') *
        (1 + p.ell) ^ j'' * ‖R.Rhat t B.tIn‖ * h (k + j'') ≤
        K₀ * ‖R.Rhat t B.tIn‖ * νe ^ k * Θe ^ j'' := by
    intro j'' hj'' k hk t' _
    have h1 := hrowG j'' hj'' k hk
    have h2 := hhsz (itop + m0β) (k + j'') (by omega)
    rw [← hCf] at h2
    have e : K₀ * ‖R.Rhat t' B.tIn‖ * νe ^ k * Θe ^ j'' =
        R₁ * (L + bbar * B.sigma κ) ^ j'' * p.gammaStar ^ (k + 2 * j'') * (1 + p.ell) ^ j'' *
          ‖R.Rhat t' B.tIn‖ *
          (p.thetaSeed * Cf * (2 * p.N ^ (2 * p.β)) ^ (k + j'')) := by
      rw [hK₀, hνe, hΘe, hL', pow_add p.gammaStar k (2 * j''), pow_mul,
          pow_add (2 * p.N ^ (2 * p.β)) k j'']
      simp only [mul_pow]
      ring
    rw [e]
    have hrest : 0 ≤ (L + bbar * B.sigma κ) ^ j'' * p.gammaStar ^ (k + 2 * j'') * (1 + p.ell) ^
        j'' * ‖R.Rhat t' B.tIn‖ := by positivity
    calc Layer.rowG c₁ (j'' + k) * (L + bbar * B.sigma κ) ^ j'' * p.gammaStar ^ (k + 2 * j'') *
          (1 + p.ell) ^ j'' * ‖R.Rhat t' B.tIn‖ * h (k + j'')
        = Layer.rowG c₁ (j'' + k) * ((L + bbar * B.sigma κ) ^ j'' * p.gammaStar ^ (k + 2 * j'') *
          (1 + p.ell) ^ j'' * ‖R.Rhat t' B.tIn‖) * h (k + j'') := by ring
      _ ≤ R₁ * ((L + bbar * B.sigma κ) ^ j'' * p.gammaStar ^ (k + 2 * j'') * (1 + p.ell) ^
          j'' * ‖R.Rhat t' B.tIn‖) *
          (p.thetaSeed * Cf * (2 * p.N ^ (2 * p.β)) ^ (k + j'')) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 hrest) h2 (hh0 _) (by positivity)
      _ = _ := by ring
  have hGθb : ∀ j'' ≤ j', ∀ k ≤ itop, ∀ t ∈ Icc B.tIn B.τ,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j'' (fun s ↦ Gθ s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (K₀ * ‖R.Rhat t B.tIn‖ * νe ^ k * Θe ^ j'') := fun j'' hj'' k hk t' ht' ↦ by
    rw [hGθ]; exact (hGθr j'' (by omega) k t' ht' 1 0).trans
        (ENNReal.ofReal_le_ofReal (hAbd j'' hj'' k hk t' ht'))
  have hGωb : ∀ j'' ≤ j', ∀ k ≤ itop, ∀ t ∈ Icc B.tIn B.τ,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j'' (fun s ↦ Gω s x) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal ((B.nu κ p.N * K₀) * ‖R.Rhat t B.tIn‖ * νe ^ k * Θe ^ j'') := by
    intro j'' hj'' k hk t' ht'
    rw [hGω]
    refine (hGωr j'' (by omega) k t' ht' 1 0).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hL1s', hL2s']
    simp only [max_eq_left (Nat.zero_le 1), Nat.cast_one, mul_one]
    calc B.nu κ p.N * (Layer.rowG c₁ (j'' + k) * (L + bbar * B.sigma κ) ^ j'' * p.gammaStar ^
        (k + 2 * j'') * (1 + p.ell) ^ j'' * ‖R.Rhat t' B.tIn‖ * h (k + j''))
        ≤ B.nu κ p.N * (K₀ * ‖R.Rhat t' B.tIn‖ * νe ^ k * Θe ^ j'') :=
          mul_le_mul_of_nonneg_left (hAbd j'' hj'' k hk t' ht') hnu0
      _ = _ := by ring
  obtain ⟨hws, hwr, hwz⟩ := hramp B.toBackground Nprev hNp1 hab
  obtain ⟨eθ, eω, eThf, eOmf⟩ := time_rates_force_ends_ring_s_cyl_0_aux_insF_eq Kop Pr p R Nprev
  have hΘe1 : 1 ≤ Θe := by
    rw [hΘe, hL']
    have h1 : (1 : ℝ) ≤ L + bbar * B.sigma κ := le_add_of_le_of_nonneg hL1 (mul_nonneg hbbar0 hσ0)
    have h2 : (1 : ℝ) ≤ p.gammaStar ^ 2 := one_le_pow₀ hγs
    have h3 : (1 : ℝ) ≤ 1 + p.ell := le_add_of_nonneg_right hell.le
    have h4 : (1 : ℝ) ≤ 2 * p.N ^ (2 * p.β) := by linarith only [hN2b]
    exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4
  have hGθs' : Layer.EnvSmooth (Icc B.tIn B.τ) Gθ := by rw [hGθ]; exact hGθs 1 0
  have hGωs' : Layer.EnvSmooth (Icc B.tIn B.τ) Gω := by rw [hGω]; exact hGωs 1 0
  have hinsθ := Layer.time_rates_force_ends_aux_ins_rows hab (fun s _ ↦ rampDeriv Pr B Nprev s) Gθ
      (B.tIn + Nprev⁻¹) (Real.exp 4) hws
    (fun _ _ ↦ rfl) hGθs' j' itop Wb Nprev K₀ νe Θe hWb0 hNp1 hK₀0 hνe1 hΘe1 (Real.exp_pos 4).le
    (fun t ↦ ‖R.Rhat t B.tIn‖) (fun _ ↦ norm_nonneg _) hramp4 (fun i hi t' ht' ↦
      hwr i (hi.trans (by omega)) t' ht') hwz hGθb
  have hinsω := Layer.time_rates_force_ends_aux_ins_rows hab (fun s _ ↦ rampDeriv Pr B Nprev s) Gω
      (B.tIn + Nprev⁻¹) (Real.exp 4) hws
    (fun _ _ ↦ rfl) hGωs' j' itop Wb Nprev (B.nu κ p.N * K₀) νe Θe hWb0 hNp1 (mul_nonneg hnu0 hK₀0)
      hνe1 hΘe1 (Real.exp_pos 4).le
    (fun t ↦ ‖R.Rhat t B.tIn‖) (fun _ ↦ norm_nonneg _) hramp4 (fun i hi t' ht' ↦
      hwr i (hi.trans (by omega)) t' ht') hwz hGωb
  obtain ⟨Ξ₀, hΞ₀⟩ : ∃ x : ℝ, x = c₂ * (1 + |G ^ 2|) := ⟨_, rfl⟩
  obtain ⟨ΘX, hΘX⟩ : ∃ x : ℝ, x = Layer.rowG c₂ (j' + 1) * (L + K.P ^ 2) := ⟨_, rfl⟩
  have hPTR : Layer.PhaseTimeRows (Icc B.tIn B.τ) R.X (2 * (p.gammaStar * p.ell)) (j' + 1)
      Ξ₀ K.P ΘX := by
    rw [hΞ₀, hΘX]; exact hphf p hp hN₂ R K Nprev hH hA j' L hB' (G ^ 2) hMX hL1
  have hXs : Layer.EnvSmooth (Icc B.tIn B.τ) R.X := hPTR.1
  have hΞ₀1 : 1 ≤ Ξ₀ := hPTR.2.1
  have hΘX1 : 1 ≤ ΘX := hPTR.2.2.2.1
  have hN12b : (1 : ℝ) ≤ p.N ^ (1 - 2 * p.β) := Real.one_le_rpow hN1 (by rw [hp]; linarith)
  have hNℓ : 1 ≤ p.N * p.ell := by
    rw [hellN, show p.N * p.N ^ (-(2 * p.β)) =
        p.N ^ (1 : ℝ) * p.N ^ (-(2 * p.β)) by rw [Real.rpow_one], ← Real.rpow_add hNpos,
      show (1 : ℝ) + -(2 * p.β) = 1 - 2 * p.β by ring]; exact hN12b
  have hℓE : p.ell * p.N ^ (2 * p.β) = 1 := by rw [← hellinv]; exact mul_inv_cancel₀ hell.ne'
  have hr₂ : Layer.rowG c₂ (j' + 1) ≤ R₂ := by
    rw [hR₂]; unfold Layer.rowG; exact pow_le_pow_right₀ hc₂ (Nat.pow_le_pow_left (by omega) 2)
  have hr₂0 : 0 ≤ Layer.rowG c₂ (j' + 1) := by unfold Layer.rowG; positivity
  obtain ⟨hS1, hGS, hGGS, hγCXS, hΞ00, hM1, hM2, hM3, hM4⟩ :=
    Layer.time_rates_force_ends_aux_master p.N L G Λb c₂ R₂ (Layer.rowG c₂ (j' + 1))
    p.gammaStar K.CX Nprev (B.sigma κ) K.P p.ell (p.N ^ (2 * p.β)) Ξ₀ hL1 hG1 hΛb1 hc₂
      hR₂1 hr₂ hγs hγG
    hCXG hNpG hσG K.P_one hPG hBTD.planar.P2_le hell hell1 hN2b hℓE hNℓ hΞ₀
  rw [← hAS, ← hSdef] at hS1 hGS hGGS hγCXS hM1 hM2 hM4
  have hS0 : 0 ≤ S := by linarith
  have hX0 : ∀ s ∈ Icc B.tIn B.τ, R.X s 0 = 0 := fun s hs ↦ (hH.phase s hs).hx.zero
  have hℓ' : 0 < p.gammaStar * p.ell := mul_pos hγ0 hell
  have hXrows := Layer.time_rates_force_ends_aux_phase_rows hab R.X (p.gammaStar * p.ell) Ξ₀ K.P ΘX
      (j' + 1) itop hPTR hℓ' hX0
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ x : ℝ, x = 4 * (p.gammaStar * p.ell) * Ξ₀ := ⟨_, rfl⟩
  obtain ⟨νs, hνs⟩ : ∃ x : ℝ, x = max νe (max K.P (p.gammaStar * p.ell)⁻¹) := ⟨_, rfl⟩
  obtain ⟨Θs, hΘs⟩ : ∃ x : ℝ, x = max (Nprev + Θe) ΘX := ⟨_, rfl⟩
  have hΦ₁0 : 0 ≤ Φ₁ := by rw [hΦ₁]; positivity
  have hνeνs : νe ≤ νs := by rw [hνs]; exact le_max_left _ _
  have hνs1 : 1 ≤ νs := hνe1.trans hνeνs
  have hνsr : rg.r₀⁻¹ ≤ νs := by
    have h0 : 0 ≤ max 1 rg.r₀⁻¹ := le_trans zero_le_one (le_max_left _ _)
    have h1 : N₁ ^ (2 * β) = max 1 rg.r₀⁻¹ := by
      rw [hN₁def, ← Real.rpow_mul h0, one_div,
          inv_mul_cancel₀ (by positivity : (2 * β) ≠ 0), Real.rpow_one]
    have h2 : N₁ ^ (2 * β) ≤ p.N ^ (2 * p.β) := by
      rw [hp]; exact Real.rpow_le_rpow (by rw [hN₁def]; exact Real.rpow_nonneg h0 _)
          hN₁ (by linarith)
    have h3 : p.N ^ (2 * p.β) ≤ νe := by
      rw [hνe]
      have hx : 0 ≤ p.N ^ (2 * p.β) := Real.rpow_nonneg hNpos.le _
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * p.gammaStar by linarith [hγs]) hx
      linarith
    calc rg.r₀⁻¹ ≤ max 1 rg.r₀⁻¹ := le_max_right _ _
      _ = N₁ ^ (2 * β) := h1.symm
      _ ≤ νs := h2.trans (h3.trans hνeνs)
  have hℓR : p.gammaStar * p.ell ≤ rg.R₀ := by
    have h1 := (hH.phase t ht).ℓ'_le
    have h2 : ell0Ring rg p.gammaStar K.CX ≤ rg.R₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [rg.R₀_pos]
  have hνsℓ : 1 ≤ νs * (p.gammaStar * p.ell) := by
    have h1 : (p.gammaStar * p.ell)⁻¹ ≤ νs := by
      rw [hνs]; exact le_max_of_le_right (le_max_right _ _)
    calc (1 : ℝ) = (p.gammaStar * p.ell)⁻¹ * (p.gammaStar * p.ell) := by field_simp
      _ ≤ νs * (p.gammaStar * p.ell) := mul_le_mul_of_nonneg_right h1 hℓ'.le
  have hΘXΘs : ΘX ≤ Θs := by rw [hΘs]; exact le_max_right _ _
  have hΘeΘs : Nprev + Θe ≤ Θs := by rw [hΘs]; exact le_max_left _ _
  have hΘs1 : 1 ≤ Θs := hΘX1.trans hΘXΘs
  have hXr : ∀ n', 1 ≤ n' → n' ≤ j' → ∀ t' ∈ Icc B.tIn B.τ, ∀ w : List (Fin 2), w.length ≤ itop →
      ∀ y ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n' (fun s ↦ R.X s x) (Icc B.tIn B.τ) t')
          y| ≤ Φ₁ * νs ^ w.length * Θs ^ n' := by
    intro n' hn1 hn' t' ht' w hw y hy
    have h := hXrows n' hn1 (by omega) t' ht' w hw y hy
    rw [hΦ₁]
    exact Layer.time_rates_force_ends_aux_weaken h (by positivity)
      (le_trans hP0 (le_max_left _ _)) (by rw [hνs]; exact le_max_right _ _)
        (by linarith only [hΘX1]) hΘXΘs
  have hUθ0 : 0 ≤ Wb * Nprev * K₀ * Real.exp 4 := by have := Real.exp_pos 4; positivity
  have hUω0 : 0 ≤ Wb * Nprev * (B.nu κ p.N * K₀) * Real.exp 4 := by
    have := Real.exp_pos 4; positivity
  have hNΘe0 : 0 ≤ Nprev + Θe := by positivity
  have hgθr : ∀ n' ≤ j', ∀ t' ∈ Icc B.tIn B.τ, ∀ w : List (Fin 2), w.length ≤ itop →
      ∀ y ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n' (fun s ↦
            (fun s (_ : R2) ↦ rampDeriv Pr B Nprev s) s x * Gθ s x) (Icc B.tIn B.τ) t') y| ≤
        (Wb * Nprev * K₀ * Real.exp 4) * νs ^ w.length * Θs ^ n' := fun n' hn' t' ht' w hw y _ ↦
    Layer.time_rates_force_ends_aux_weaken (hinsθ.2 n' hn' t' ht' w hw y) hUθ0
          (by linarith only [hνe1]) hνeνs hNΘe0 hΘeΘs
  have hgωr : ∀ n' ≤ j', ∀ t' ∈ Icc B.tIn B.τ, ∀ w : List (Fin 2), w.length ≤ itop →
      ∀ y ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin n' (fun s ↦
            (fun s (_ : R2) ↦ rampDeriv Pr B Nprev s) s x * Gω s x) (Icc B.tIn B.τ) t') y| ≤
        (Wb * Nprev * (B.nu κ p.N * K₀) * Real.exp 4) * νs ^ w.length * Θs ^ n' :=
          fun n' hn' t' ht' w hw y _ ↦
    Layer.time_rates_force_ends_aux_weaken (hinsω.2 n' hn' t' ht' w hw y) hUω0
          (by linarith only [hνe1]) hνeνs hNΘe0 hΘeΘs
  obtain ⟨r₁, hr₁, hzero⟩ := time_rates_force_ends_ring_s_cyl_0_aux_insF_zero Pr p R K Nprev Cg hH
  have hphT : ∀ t' ∈ Icc B.tIn B.τ,
      PhaseRegimeRing rg (R.X t') p.M p.gammaStar K.CX (p.gammaStar * p.ell) :=
    fun t' ht' ↦ hH.phase t' ht'
  have hCX0 : 0 < K.CX := (hphT t ht).CX_pos
  have h2G : 2 * G * p.N ^ (2 * p.β) ≤ p.N := by
    have h1 : 2 * G ≤ p.N ^ (1 - 2 * β) := by rw [hGdef]; unfold Layer.LayerParams.gauge; exact hN7'
    have h2 : p.N ^ (1 - 2 * β) * p.N ^ (2 * p.β) = p.N := by
      rw [hp, ← Real.rpow_add hNpos, show (1 : ℝ) - 2 * β + 2 * β = 1 by ring, Real.rpow_one]
    calc 2 * G * p.N ^ (2 * p.β) ≤ p.N ^ (1 - 2 * β) * p.N ^ (2 * p.β) := mul_le_mul_of_nonneg_right
          h1 (by positivity)
      _ = p.N := h2
  have hνsS : νs ≤ 2 * G * p.N ^ (2 * p.β) := by rw [hνs, hνe]; exact hM3
  have hνsN : νs ≤ p.N := hνsS.trans h2G
  have hgθz : ∀ s ∈ Icc B.tIn B.τ, ∀ y : R2, r₁ < ‖y‖ →
      (fun s (_ : R2) ↦ rampDeriv Pr B Nprev s) s y * Gθ s y = 0 := by
    intro s hs y hy
    have h := (hzero s hs y hy).1
    rw [eθ] at h; rw [hGθ]; exact h
  have hgωz : ∀ s ∈ Icc B.tIn B.τ, ∀ y : R2, r₁ < ‖y‖ →
      (fun s (_ : R2) ↦ rampDeriv Pr B Nprev s) s y * Gω s y = 0 := by
    intro s hs y hy
    have h := (hzero s hs y hy).2
    rw [eω] at h; rw [hGω]; exact h
  have eTf :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦ FgoodG Kop Pr p R Nprev 0 s x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin j' (fun s ↦
        (fun s (_ : R2) ↦ rampDeriv Pr B Nprev s) s x * Gθ s x *
        Real.cos (p.N * R.X s x + (Analysis.slotPhase 0 - Real.pi / 2))) (Icc B.tIn B.τ) t := by cas
  have eOf :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦ FgoodO Kop Pr p R Nprev 0 s x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin j' (fun s ↦
        (fun s (_ : R2) ↦ rampDeriv Pr B Nprev s) s x * Gω s x *
        Real.cos (p.N * R.X s x + Analysis.slotPhase 0)) (Icc B.tIn B.τ) t := by cas
  have hN12b : (1 : ℝ) ≤ p.N ^ (1 - 2 * p.β) := Real.one_le_rpow hN1 (by rw [hp]; linarith)
  have h1 : 1 + p.N * Φ₁ ≤ S * p.N ^ (1 - 2 * p.β) := by
    have e1 : p.N * p.ell = p.N ^ (1 - 2 * p.β) := by
      rw [hellN, show (1 : ℝ) - 2 * p.β = 1 + -(2 * p.β) by ring,
          Real.rpow_add hNpos, Real.rpow_one]
    rw [hΦ₁, ← e1]; exact hM1
  have h2 : Θs ≤ S * L * p.N ^ (2 * p.β) := by rw [hΘs, hΘe, hL', hbbar, hΘX]; exact hM2
  have h4θ : Wb * Nprev * K₀ * Real.exp 4 ≤ KU * S * p.N ^ (-(1 : ℝ) - p.m0) := by
    rw [hK₀, hKU, ← hθS]
    have : Nprev ≤ S := hNpG.trans hGS
    calc Wb * Nprev * (R₁ * p.thetaSeed * Cf) * Real.exp 4 =
          (Wb * R₁ * Cf * Real.exp 4) * Nprev * p.thetaSeed := by ring
      _ ≤ (Wb * R₁ * Cf * Real.exp 4) * S * p.thetaSeed :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left this (by rw [← hKU]; exact hKU0)) hθ0
  have h4ω : Wb * Nprev * (B.nu κ p.N * K₀) * Real.exp 4 ≤
      KU * S * p.N * p.N ^ (-(1 : ℝ) - p.m0) := by
    rw [hK₀, hKU, ← hθS]
    have hG2S : G * G ≤ S := hGGS
    calc Wb * Nprev * (B.nu κ p.N * (R₁ * p.thetaSeed * Cf)) * Real.exp 4
        = (Wb * R₁ * Cf * Real.exp 4) * (Nprev * B.nu κ p.N) * p.thetaSeed := by ring
      _ ≤ (Wb * R₁ * Cf * Real.exp 4) * (G * (p.N * G)) * p.thetaSeed :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul hNpG hnuG hnu0 hG0)
              (by rw [← hKU]; exact hKU0)) hθ0
      _ = (Wb * R₁ * Cf * Real.exp 4) * (G * G) * p.N * p.thetaSeed := by ring
      _ ≤ (Wb * R₁ * Cf * Real.exp 4) * S * p.N * p.thetaSeed :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hG2S (by rw [← hKU]; exact hKU0)) hNpos.le) hθ0
  have h5 : p.gammaStar + K.CX ≤ S := hγCXS
  have hγC0 : 0 ≤ p.gammaStar + K.CX := by linarith
  have hSpow : ∀ e : ℕ, S ^ e = (AS * Cb m0β) ^ e * Real.log p.N ^ ((Cb m0β + 4 * Cg) * e) := by
    intro e
    have e1 : S = (AS * Cb m0β) * Real.log p.N ^ (Cb m0β + 4 * Cg) := by
      rw [hSdef, hΛb, hGdef]; unfold Layer.LayerParams.gauge
      rw [Real.rpow_add hlog0, show (4 : ℝ) * Cg = Cg * (4 : ℕ) by push_cast; ring,
          Real.rpow_mul_natCast hlog0.le]
      ring
    rw [e1, mul_pow, ← Real.rpow_mul_natCast hlog0.le]
  have hfinal : ∀ (A : ℝ) (e : ℕ) (X : ℝ), 0 ≤ A →
      2 * A * (AS * Cb m0β) ^ e * Real.log p.N ^ ((Cb m0β + 4 * Cg) * e) ≤ p.N ^ (3 / 4 : ℝ) →
      X ≤ A * S ^ e * L ^ j' * p.N ^ (-(1 : ℝ)) → X ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2 := by
    intro A e X _ habs hX
    have h1 : A * S ^ e ≤ p.N ^ (3 / 4 : ℝ) / 2 := by
      rw [hSpow e, ← mul_assoc]; linarith only [habs]
    have e2 : p.N ^ (3 / 4 : ℝ) / 2 * (L ^ j' * p.N ^ (-(1 : ℝ))) =
        L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2 := by
      rw [show -(1 / 4 : ℝ) = 3 / 4 + -(1 : ℝ) by norm_num, Real.rpow_add hNpos]; ring
    calc X ≤ A * S ^ e * L ^ j' * p.N ^ (-(1 : ℝ)) := hX
      _ = (A * S ^ e) * (L ^ j' * p.N ^ (-(1 : ℝ))) := by ring
      _ ≤ p.N ^ (3 / 4 : ℝ) / 2 * (L ^ j' * p.N ^ (-(1 : ℝ))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := e2
  have hCplj : Cpl j' ≤ CplM := by
    rw [hCplM]; exact Finset.single_le_sum (fun i _ ↦ hCpl0 i) (Finset.mem_range.mpr (by omega))
  have hC45m : C45 m ≤ C45M := by
    rw [hC45M]; exact Finset.single_le_sum (fun i _ ↦ hC45 i) (Finset.mem_range.mpr (by omega))
  have hCvm : Cv m ≤ CvM := by
    rw [hCvM]; exact Finset.single_le_sum (fun i _ ↦ hCv i) (Finset.mem_range.mpr (by omega))
  have he45m : e45 m ≤ e45M := by
    rw [he45M]; exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
  have hevm : ev m ≤ evM := by
    rw [hevM]; exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
  have hbase : 0 ≤ L ^ j' * p.N ^ (-(1 : ℝ)) := by positivity
  have hCplj0 : 0 ≤ Cpl j' := hCpl0 j'
  have hmR : (m : ℝ) ≤ m0β := by exact_mod_cast hmle
  have hm1 : (m : ℝ) + 1 ≤ (m0β : ℝ) + 1 := by linarith only [hmR]
  have hΘs0 : 0 ≤ Θs := by linarith only [hΘs1]
  have hνs0 : 0 ≤ νs := by linarith only [hνs1]
  have hATh0 : 0 ≤ ATh := by rw [hATh]; positivity
  have hAOm0 : 0 ≤ AOm := by rw [hAOm]; positivity
  have hb80' : p.β ≤ 1 / 80 := by rw [hp]; exact hβ80
  have haTh := Layer.time_rates_force_ends_aux_arithTh p.N L S p.β Φ₁ Θs νs
      (Wb * Nprev * K₀ * Real.exp 4) (p.gammaStar + K.CX)
    (C45 m) (Cpl j') KU (e45 m) j' m p.m0 hN1 hL1 hS1 (hC45 m) (hCpl0 j') hUθ0 hΘs0 hνs0 hγC0 hΦ₁0
      hKU0 hjm h1 h2 hνsN h4θ h5
  have haOm := Layer.time_rates_force_ends_aux_arithOm p.N L S p.β Φ₁ Θs νs
      (Wb * Nprev * (B.nu κ p.N * K₀) * Real.exp 4) (p.gammaStar + K.CX)
    (Cv m) (Cpl j') KU (ev m) j' m p.m0 Mβ hN1 hL1 hS1 (hCv m) (hCpl0 j') hUω0 hΘs0 hνs0 hγC0 hΦ₁0
      hKU0 hb80' hMβ1 hjm h1 h2
    (hνsS.trans hM4) h4ω h5
  have hSeT : S ^ (e45 m + 2 * j' + 1) ≤ S ^ eTh := pow_le_pow_right₀ hS1 (by omega)
  have h2C45 : 0 ≤ 2 * C45M := mul_nonneg (by norm_num) hC45M0
  have hm10 : 0 ≤ (m : ℝ) + 1 := by positivity
  have hm010 : 0 ≤ (m0β : ℝ) + 1 := by positivity
  have hconstT : 2 * C45 m * Cpl j' * ((m : ℝ) + 1) * KU ≤ 2 * C45M * CplM * ((m0β : ℝ) + 1) * KU :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hC45m (by norm_num)) hCplj hCplj0 h2C45)
        hm1 hm10
      (mul_nonneg h2C45 hCplM0)) hKU0
  have hR0T : 0 ≤ 2 * C45M * CplM * ((m0β : ℝ) + 1) * KU :=
    mul_nonneg (mul_nonneg (mul_nonneg h2C45 hCplM0) hm010) hKU0
  have hfinT : 2 * C45 m * Cpl j' * ((m : ℝ) + 1) * KU * S ^ (e45 m + 2 * j' + 1) * L ^ j' *
      p.N ^ (-(1 : ℝ)) ≤
      ATh * S ^ eTh * L ^ j' * p.N ^ (-(1 : ℝ)) := by
    rw [hATh]
    calc 2 * C45 m * Cpl j' * ((m : ℝ) + 1) * KU * S ^ (e45 m + 2 * j' + 1) * L ^
          j' * p.N ^ (-(1 : ℝ))
        = ((2 * C45 m * Cpl j' * ((m : ℝ) + 1) * KU) * S ^ (e45 m + 2 * j' + 1)) *
          (L ^ j' * p.N ^ (-(1 : ℝ))) := by ring
      _ ≤ ((2 * C45M * CplM * ((m0β : ℝ) + 1) * KU) * S ^ eTh) * (L ^ j' * p.N ^ (-(1 : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hconstT hSeT (pow_nonneg hS0 _) hR0T) hbase
      _ = _ := by ring
  have hθreal := hfinal ATh eTh _ hATh0 hN5' (haTh.trans hfinT)
  have hSeO : S ^ (ev m + 2 * j' + Mβ + 2) ≤ S ^ eOm := pow_le_pow_right₀ hS1 (by omega)
  have h2m : (1 : ℝ) + 2 ^ m ≤ 1 + 2 ^ m0β := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmle; linarith only [this]
  have h2Cv : 0 ≤ 2 * CvM := mul_nonneg (by norm_num) hCvM0
  have h2m0 : (0 : ℝ) ≤ 1 + 2 ^ m := by positivity
  have h2m00 : (0 : ℝ) ≤ 1 + 2 ^ m0β := by positivity
  have hconstO : 2 * Cv m * Cpl j' * (1 + 2 ^ m) * KU ≤ 2 * CvM * CplM * (1 + 2 ^ m0β) * KU :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hCvm (by norm_num)) hCplj hCplj0 h2Cv)
        h2m h2m0
      (mul_nonneg h2Cv hCplM0)) hKU0
  have hR0O : 0 ≤ 2 * CvM * CplM * (1 + 2 ^ m0β) * KU :=
    mul_nonneg (mul_nonneg (mul_nonneg h2Cv hCplM0) h2m00) hKU0
  have hfinO : 2 * Cv m * Cpl j' * (1 + 2 ^ m) * KU * S ^ (ev m + 2 * j' + Mβ + 2) * L ^ j' *
      p.N ^ (-(1 : ℝ)) ≤
      AOm * S ^ eOm * L ^ j' * p.N ^ (-(1 : ℝ)) := by
    rw [hAOm]
    calc 2 * Cv m * Cpl j' * (1 + 2 ^ m) * KU * S ^ (ev m + 2 * j' + Mβ + 2) * L ^
          j' * p.N ^ (-(1 : ℝ))
        = ((2 * Cv m * Cpl j' * (1 + 2 ^ m) * KU) * S ^ (ev m + 2 * j' + Mβ + 2)) *
          (L ^ j' * p.N ^ (-(1 : ℝ))) := by ring
      _ ≤ ((2 * CvM * CplM * (1 + 2 ^ m0β) * KU) * S ^ eOm) * (L ^ j' * p.N ^ (-(1 : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hconstO hSeO (pow_nonneg hS0 _) hR0O) hbase
      _ = _ := by ring
  have hωreal := hfinal AOm eOm _ hAOm0 hN6' (haOm.trans hfinO)
  have hpkθ := time_rates_force_ends_ring_s_cyl_0_aux_packet_rows rg Kop hK j' itop Mβ (Cpl j')
      (hCpl0 j') (hCpl j') m (C45 m) (e45 m) (hC45 m) (h45 m)
    (Cv m) (ev m) (hCv m) (hvel m) (B.xc t) (hwf.node_ok t ht) hab R.X _ p.N p.gammaStar K.CX
      (p.gammaStar * p.ell) r₁ Φ₁ νs Θs _ p.M
    (Analysis.slotPhase 0 - Real.pi / 2) hXs hinsθ.1 hphT hN1 hνsr hℓR hΦ₁0 hνs1 hνsN
      hνsℓ hΘs1 hUθ0 hr₁
      him hXr hgθr hgθz j' le_rfl t ht
  have hpkω := time_rates_force_ends_ring_s_cyl_0_aux_packet_rows rg Kop hK j' itop Mβ (Cpl j')
      (hCpl0 j') (hCpl j') m (C45 m) (e45 m) (hC45 m) (h45 m)
    (Cv m) (ev m) (hCv m) (hvel m) (B.xc t) (hwf.node_ok t ht) hab R.X _ p.N p.gammaStar K.CX
      (p.gammaStar * p.ell) r₁ Φ₁ νs Θs _ p.M
    (Analysis.slotPhase 0) hXs hinsω.1 hphT hN1 hνsr hℓR hΦ₁0 hνs1 hνsN hνsℓ hΘs1 hUω0
      hr₁ him hXr hgωr
      hgωz j' le_rfl t ht
  obtain ⟨-, -, -, hθb, -⟩ := hpkθ
  obtain ⟨-, -, -, -, hωb⟩ := hpkω
  rw [show p.m0 - j' = m from hmdef.symm, eTf, eOf]
  exact ⟨hθb.trans (ENNReal.ofReal_le_ofReal hθreal), hωb.trans (ENNReal.ofReal_le_ofReal hωreal)⟩

/-- Time rates of the end terms: past a threshold in `N`, the `j'`-th time derivatives of the
insertion force and of the force left by the last piece have swirl and velocity-form norms of order
`m0 - j'` at most `L ^ j' N ^ (-1/4) / 2`. -/
theorem time_rates_force_ends_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm (p.m0 - j') (fun x ↦
          iteratedDerivWithin j' (fun s ↦ FgoodG Kop Pr p R Nprev 0 s x) (Icc B.tIn B.τ) t) +
            velCnormRing g (B.xc t) (p.m0 - j')
              (velFormRing Kop (B.xc t) (fun x ↦
                iteratedDerivWithin j' (fun s ↦ FgoodO Kop Pr p R Nprev 0 s x) (Icc B.tIn B.τ) t)) ≤
          ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ))) ∧
        Analysis.cnorm (p.m0 - j')
            (fun x ↦ iteratedDerivWithin j' (fun s ↦
              Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t) +
            velCnormRing g (B.xc t) (p.m0 - j')
              (velFormRing Kop (B.xc t)
                (fun x ↦ iteratedDerivWithin j' (fun s ↦
                  Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t)) ≤
          ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2) := by
  obtain ⟨NA, hNA⟩ := time_rates_force_ends_ring_s_cyl_0_aux_itemA g Kop hK Pr β Cg hCg
  obtain ⟨NH, hNH⟩ := time_rates_force_ends_ring_s_pot_0_aux_itemH g Kop hK Pr β Cg hCg
  refine ⟨max NA NH,
      fun p hp hN κ B R K Nprev hH hGlob hA hramp3 hburn j L hBTD hNL j' hj' hjm0 t ht ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hNA p hp (le_trans (le_max_left _ _) hN) R K Nprev hH hGlob hA hramp3 hburn j
        L hBTD hNL j' hj' hjm0 t ht
    have hq : 0 ≤ L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2 := by
      have : 0 ≤ L := le_trans (le_trans zero_le_one K.P_one) hBTD.planar.P_le
      positivity
    calc _ ≤ ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2) +
          ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2) := add_le_add h1 h2
      _ = ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ))) := by
        rw [← ENNReal.ofReal_add hq hq]; ring_nf
  · exact hNH p hp (le_trans (le_max_right _ _) hN) R K Nprev hH hGlob hA hramp3 hburn j L hBTD hNL
        j' hj' hjm0 t ht

end Layer
end Ring
end EulerBlowup
