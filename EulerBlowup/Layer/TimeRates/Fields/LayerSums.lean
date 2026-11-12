/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.ParamLinearOp
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows

public import EulerBlowup.Layer.TimeRates.NodePieces
import EulerBlowup.Layer.TimeRates.Sources
import CAS.CEGA

/-!
# Time rows of the corrector coefficient and of the layer sums

The correction coefficient of a jointly smooth vorticity supported in a fixed ball has time rows
(`corrCoeffR_timeRows_ring`). The phase of a ring recipe is jointly smooth on the stage
(`timeRows_layerSums_ring_s_unq_1_aux_X`), and past a threshold in `N` the time derivatives of the
layer swirl and of the vorticity of the pieces summed over the layer are bounded
(`timeRows_layerSums_ring`).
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

/-- Time rows of the correction coefficient: for a jointly smooth vorticity supported in a fixed
ball whose time derivatives are bounded by `A`, the time derivatives of `corrCoeffR` are at most the
area of the ball times `A`, and the corrected vorticity has the expected time derivatives. -/
theorem corrCoeffR_timeRows_ring {a b : ℝ} (hab : a < b) (ρ : ℝ) (F : ℝ → R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ))
    (hsupp : ∀ t ∈ Icc a b, tsupport (F t) ⊆ Metric.ball (0 : R2) ρ) :
    ContDiffOn ℝ ∞ (corrCoeffR F) (Icc a b) ∧
    (∀ (j : ℕ), ∀ t ∈ Icc a b, iteratedDerivWithin j (corrCoeffR F) (Icc a b) t =
      -∫ x, iteratedDerivWithin j (fun s ↦ F s x) (Icc a b) t) ∧
    (∀ (j : ℕ), ∀ t ∈ Icc a b, ∀ A : ℝ, 0 ≤ A →
      Analysis.cnorm 0 (fun x ↦ iteratedDerivWithin j (fun s ↦ F s x) (Icc a b) t) ≤
        ENNReal.ofReal A →
      |iteratedDerivWithin j (corrCoeffR F) (Icc a b) t| ≤
          (volume (Metric.closedBall (0 : R2) ρ)).toReal * A) ∧
    (∀ (χ₀ : R2 → ℝ) (j : ℕ), ∀ t ∈ Icc a b, ∀ x : R2,
      iteratedDerivWithin j (fun s ↦ omegaCorrected χ₀ F s x) (Icc a b) t =
        iteratedDerivWithin j (fun s ↦ F s x) (Icc a b) t +
          iteratedDerivWithin j (corrCoeffR F) (Icc a b) t * χ₀ x) := by
  have hρ : ∀ t ∈ Icc a b, ∀ x : R2, ρ ≤ ‖x‖ → F t x = 0 := by
    intro t ht x hx
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have := hsupp t ht hmem
    rw [Metric.mem_ball, dist_zero_right] at this
    linarith
  obtain ⟨hsmI, hcomm⟩ := BoussinesqBlowup.Kit.integral_iteratedDerivWithin_comm a b ρ hab F hF hρ
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hcdef : corrCoeffR F = fun t ↦ -(∫ x, F t x) := rfl
  have hsm : ContDiffOn ℝ ∞ (corrCoeffR F) (Icc a b) := by rw [hcdef]; exact hsmI.neg
  have hder : ∀ (j : ℕ), ∀ t ∈ Icc a b, iteratedDerivWithin j (corrCoeffR F) (Icc a b) t =
      -∫ x, iteratedDerivWithin j (fun s ↦ F s x) (Icc a b) t := by
    intro j t ht
    rw [hcdef, iteratedDerivWithin_fun_neg, hcomm j t ht]
  refine ⟨hsm, hder, ?_, ?_⟩
  · intro j t ht A hA hcn
    rw [hder j t ht, abs_neg]
    obtain ⟨-, hvan⟩ := Kit.paramLinearOp_contDiffOn_aux_Fj a b ρ hab F hF hρ j
    set gI : R2 → ℝ := fun x ↦ iteratedDerivWithin j (fun s ↦ F s x) (Icc a b) t
    have hpt : ∀ x, |gI x| ≤ A := fun x ↦
      Analysis.abs_iterPartial_le_of_cnorm_le hA hcn [] (by simp) x
    have hzero : ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → gI x = 0 := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hvan t ht x hx.le
    have hfin : volume (Metric.closedBall (0 : R2) ρ) < (⊤ : ℝ≥0∞) := measure_closedBall_lt_top
    have h1 : ∫ x, gI x = ∫ x in Metric.closedBall (0 : R2) ρ, gI x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    have h2 := norm_setIntegral_le_of_norm_le_const hfin
        (fun x (_ : x ∈ Metric.closedBall (0 : R2) ρ) ↦
      (Real.norm_eq_abs _).le.trans (hpt x))
    rw [h1]
    rw [Real.norm_eq_abs] at h2
    rw [mul_comm]
    exact h2
  · intro χ₀ j t ht x
    have hFx : ContDiffOn ℝ ∞ (fun s ↦ F s x) (Icc a b) :=
      hF.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ _⟩)
    have h1 : (fun s ↦ omegaCorrected χ₀ F s x) = fun s ↦ F s x + corrCoeffR F s * χ₀ x := rfl
    rw [h1]
    have hf' : ContDiffWithinAt ℝ (j : ℕ∞) (fun s ↦ F s x) (Icc a b) t :=
      (hFx t ht).of_le (by exact_mod_cast le_top)
    have hg' : ContDiffWithinAt ℝ (j : ℕ∞) (fun s ↦ corrCoeffR F s * χ₀ x) (Icc a b) t :=
      ((hsm.mul contDiffOn_const) t ht).of_le (by exact_mod_cast le_top)
    rw [show (fun s ↦ F s x + corrCoeffR F s * χ₀ x) = (fun s ↦ F s x) + fun s ↦
        corrCoeffR F s * χ₀ x from rfl,
      iteratedDerivWithin_add ht hU hf' hg',
      iteratedDerivWithin_mul_const ht hU ((hsm t ht).of_le (by exact_mod_cast le_top)) (χ₀ x)]

/-- The phase of a ring recipe is jointly smooth on the stage. -/
theorem timeRows_layerSums_ring_s_unq_1_aux_X {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (hwf : B.WellFormed) : Layer.EnvSmooth (Icc B.tIn B.τ) R.X := by
  have hUball : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (3 * g.r₀ / 4)) := by
    exact hwf.smoothU.mono (fun z hz ↦
      ⟨hz.1, timeRows_Xt_ring_s_unq_4_aux_ballHalfN g (hwf.node_ok z.1 hz.1) hz.2⟩)
  have hXt : ContDiffOn ℝ ∞ R.Xt (Icc B.tIn B.τ) :=
    pjw_s_pot_6_aux10_XtSmooth B hUball R.Xt R.phase.solves
  exact Layer.contDiffOn_uncurry_poly_eval hXt

/-- The realized vorticity is supported in any set containing the supports of its envelopes. -/
private theorem timeRows_layerSums_ring_s_unq_1_aux_supp (X : ℝ → R2 → ℝ) (N : ℝ) (P : Layer.Pres2)
    (t : ℝ) (S : Set R2)
    (h : ∀ (l : ℕ) (q : Fin 2), tsupport (P.om.g l q t) ⊆ S) :
    tsupport (Layer.Pres2.realOm X N P t) ⊆ S := by
  set U : Set R2 := ⋃ l ∈ Finset.range (P.om.L + 1), ⋃ q : Fin 2, tsupport (P.om.g l q t) with hU
  have hUc : IsClosed U := by
    refine Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun l _ ↦ ?_
    exact isClosed_iUnion_of_finite fun q ↦ isClosed_tsupport _
  have hUS : U ⊆ S := by cas
  have hsupp : Function.support (Layer.Pres2.realOm X N P t) ⊆ U := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hxU
    apply hx
    unfold Layer.Pres2.realOm
    refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun q _ ↦ ?_
    have : x ∉ tsupport (P.om.g l q t) := fun h' ↦ hxU (by
      simp only [hU, Set.mem_iUnion]; exact ⟨l, hl, q, h'⟩)
    rw [image_eq_zero_of_notMem_tsupport this, zero_mul]
  exact (closure_minimal hsupp hUc).trans hUS

set_option maxHeartbeats 800000 in
-- 219496 heartbeats: 29 `positivity`, 27 `simp`, 24 `linarith`; 477-line proof, 23-line statement
/-- Time rows of the sums over the layer: past a threshold in `N`, the `j'`-th time derivatives of
the layer swirl and of the vorticity of the pieces have `C^k` norms at most
`Cf (log N) ^ Cf (L + b σ) ^ j' θ_park N ^ (j' + k)`, with an extra `ν` for the vorticity. -/
theorem timeRows_layerSums_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∃ Cf : ℕ → ℝ, (∀ n, 0 ≤ Cf n) ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gamLayer Pr p R Nprev z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ omegaPiecesR Pr p R Nprev z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) ∧
      (∀ t ∈ Icc B.tIn B.τ, tsupport (omegaPiecesR Pr p R Nprev t) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell)) ∧
      ∀ j' ≤ jt + 1, ∀ k : ℕ, ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
          gamLayer Pr p R Nprev s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (Cf (j' + k) * Real.log p.N ^ Cf (j' + k) * (L + bbar * B.sigma κ) ^
            j' * p.thetaPark *
            p.N ^ ((j' + k : ℕ) : ℝ)) ∧
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
          omegaPiecesR Pr p R Nprev s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (Cf (j' + k) * Real.log p.N ^ Cf (j' + k) * (L + bbar * B.sigma κ) ^
            j' * B.nu κ p.N *
            p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ)) := by
  classical
  by_cases hβ : 0 < β
  swap
  · refine ⟨0, fun _ ↦ 0, fun _ ↦ le_rfl, ?_⟩
    intro p hpβ; exact absurd (hpβ ▸ p.β_pos) hβ
  obtain ⟨Cp, hCp0, N4, h4⟩ := timeRows_pieces_ring g Pr β Cg hCg
  obtain ⟨C5, hC51, hC5m, N5, h5⟩ := timeRows_realPacket_ring g β Cg
  obtain ⟨Nγ, _⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by positivity)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨cM, hcM⟩ : ∃ c : ℝ, c = 2 ^ M₀ + 1 := ⟨_, rfl⟩
  obtain ⟨cg, hcg⟩ : ∃ c : ℝ, c = max Cg 0 := ⟨_, rfl⟩
  obtain ⟨CpH, hCpH⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ ↦ 1 + ∑ m ∈ Finset.range (n + 1), Cp m := ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ ↦
      4 * cM ^ 3 * ((2 * cM) ^ n * ((n : ℝ) + 1) * C5 n * CpH (n + 1) *
    (8 * cM * 1) ^ n) := ⟨_, rfl⟩
  obtain ⟨Ke, hKe⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ ↦ CpH (n + 1) + (1 + 5 * cg) * (n : ℝ) := ⟨_, rfl⟩
  obtain ⟨Cf, hCf⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ ↦ 32 * max (Kc n) (Ke n) := ⟨_, rfl⟩
  have hcM1 : 1 ≤ cM := by cas
  have hcM0' : 0 ≤ cM := zero_le_one.trans hcM1
  have hcg0 : 0 ≤ cg := by rw [hcg]; exact le_max_right _ _
  have hCpH1 : ∀ n, 1 ≤ CpH n := fun n ↦ by
    have : 0 ≤ ∑ m ∈ Finset.range (n + 1), Cp m := Finset.sum_nonneg fun m _ ↦ hCp0 m
    rw [hCpH]; linarith
  have hCpHle : ∀ n m, m ≤ n → Cp m ≤ CpH n := fun n m hm ↦ by
    have := Finset.single_le_sum (f := Cp) (fun m _ ↦ hCp0 m)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
    rw [hCpH]; dsimp only; linarith
  have hKc0 : ∀ n, 0 ≤ Kc n := fun n ↦ by
    have := hC51 n; have := hCpH1 (n+1); have := hcM1
    rw [hKc]; dsimp only; positivity
  have hCf0 : ∀ n, 0 ≤ Cf n := fun n ↦ by grind
  refine ⟨max (max N4 N5) Nγ, Cf, hCf0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA jt L hBT hNL bbar hbbar0 hbrows
  have hN4 : N4 ≤ p.N := ((le_max_left N4 N5).trans (le_max_left _ _)).trans hpN
  have hN5 : N5 ≤ p.N := ((le_max_right N4 N5).trans (le_max_left _ _)).trans hpN
  have hG := hH.gauge
  have hβle : β ≤ 1 / 80 := hpβ ▸ p.β_le
  have hβp : 0 < p.β := p.β_pos
  have hβ4 : p.β ≤ 1 / 4 := by linarith [p.β_le]
  have hMp : p.M = M₀ := by rw [hM₀]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hN0 : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hΛ1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hΛ0 : 0 ≤ Real.log p.N := zero_le_one.trans hΛ1
  set Λ : ℝ := Real.log p.N
  set G : ℝ := p.gauge Cg with hGdef
  have hG1 : 1 ≤ G := K.P_one.trans hG.P
  have hGcg : G ≤ Λ ^ cg := by
    rw [hGdef, hcg]; unfold Layer.LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hΛ1
        (le_max_left _ _)
  have hL1 : 1 ≤ L := hG.Nprev.1.trans hNL
  have hPG : K.P ≤ G := hG.P
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hγG : p.gammaStar ≤ G := hG.gammaStar
  have hγ0 : 0 ≤ p.gammaStar := by
    unfold Layer.LayerParams.gammaStar; have := hG.psi0_pos; positivity
  have hσ0 : 0 ≤ B.sigma κ := by
    show 0 ≤ Layer.Background.sigma B.toBackground κ; unfold Layer.Background.sigma;
        exact Real.sqrt_nonneg _
  have hν0 : 0 ≤ B.nu κ p.N := by
    show 0 ≤ Layer.Background.nu B.toBackground κ p.N; unfold Layer.Background.nu;
        exact mul_nonneg hN0.le
        (Real.sqrt_nonneg _)
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ G ^ 2 := Xt_le_gauge_ring g Cg p R K Nprev hH
  have hΘ0 : 0 < p.thetaPark := p.thetaPark_pos
  have hτ := hH.wf.tIn_lt
  have hT4 := h4 p hpβ hN4 R K Nprev hH hA jt L hBT hNL bbar hbbar0 hbrows
  set Rr : ℝ := L + bbar * B.sigma κ with hRr
  have hRr0 : 0 ≤ Rr := by rw [hRr]; positivity
  have hLRr : L ≤ Rr := by rw [hRr]; have := mul_nonneg hbbar0 hσ0; linarith
  have hRr1 : 1 ≤ Rr := hL1.trans hLRr
  have hRrle : Rr ≤ Rr * (2 * 1 * Λ ^ (1 : ℝ) * G) := by
    have h2 : (1 : ℝ) ≤ 2 * 1 * Λ ^ (1 : ℝ) * G := by
      rw [Real.rpow_one]; nlinarith
    exact le_mul_of_one_le_right hRr0 h2
  have hXs : Layer.EnvSmooth (Icc B.tIn B.τ) R.X := timeRows_layerSums_ring_s_unq_1_aux_X R hH.wf
  have hsupp := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH
  have hpcS : ∀ i ∈ Finset.range p.M,
      (Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
        Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (i + 1)) s x) ∧
        Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
          Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) s x)) ∧
      (∀ s ∈ Icc B.tIn B.τ, tsupport (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) s) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell)) := by
    intro i hi
    have hi1 : 1 ≤ i + 1 := Nat.succ_pos i
    have hiM : i + 1 ≤ p.M := Finset.mem_range.1 hi
    obtain ⟨hsmP, -⟩ := hT4 (i + 1) hi1 hiM
    refine ⟨Layer.time_rates_fields_aux_realSmooth R.X hXs p.N _ hsmP, fun s hs ↦ ?_⟩
    obtain ⟨hpieces, hseed⟩ := hsupp s hs
    exact timeRows_layerSums_ring_s_unq_1_aux_supp R.X p.N _ s _
      (fun l q ↦ (hpieces (i + 1) hi1 l q).2.1.trans hseed)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (fun z : ℝ × R2 ↦ gamLayer Pr p R Nprev z.1 z.2) =
        fun z : ℝ × R2 ↦ ∑ i ∈ Finset.range p.M,
          Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (i + 1)) z.1 z.2 := by
      rfl
    rw [this]; exact ContDiffOn.sum fun i hi ↦ (hpcS i hi).1.1
  · have : (fun z : ℝ × R2 ↦ omegaPiecesR Pr p R Nprev z.1 z.2) =
        fun z : ℝ × R2 ↦ ∑ i ∈ Finset.range p.M,
          Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) z.1 z.2 := by
      rfl
    rw [this]; exact ContDiffOn.sum fun i hi ↦ (hpcS i hi).1.2
  · intro t ht
    have hfun : omegaPiecesR Pr p R Nprev t =
        fun x ↦ ∑ i ∈ Finset.range p.M,
          Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) t x := by
      rfl
    rw [hfun]
    set U : Set R2 := ⋃ i ∈ Finset.range p.M,
        tsupport (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) t) with hUdef
    have hUc : IsClosed U := Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun i _ ↦
        isClosed_tsupport _
    have hUS : U ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
      intro x hx
      simp only [hUdef, Set.mem_iUnion] at hx
      obtain ⟨i, hi, hx⟩ := hx
      exact (hpcS i (by simpa using hi)).2 t ht hx
    have hs : Function.support (fun x ↦ ∑ i ∈ Finset.range p.M,
        Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) t x) ⊆ U := by
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hxU
      apply hx
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have : x ∉ tsupport (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) t) :=
        fun h' ↦ hxU (by
        simp only [hUdef, Set.mem_iUnion]; exact ⟨i, by simpa using hi, h'⟩)
      exact image_eq_zero_of_notMem_tsupport this
    exact (closure_minimal hs hUc).trans hUS
  intro j' hj' k t ht
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, j₀ = j' - 1 := ⟨_, rfl⟩
  have hj₀j : j₀ ≤ jt := by omega
  have hj'le : j' ≤ j₀ + 1 := by omega
  have hBT₀ : BgTimeDataRing κ p B K j₀ L := bgTimeDataRing_mono hBT hj₀j
  have hbrows₀ : ∀ a ≤ j₀, ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a :=
    fun a ha s hs ↦ hbrows a (ha.trans hj₀j) s hs
  have hT4₀ := h4 p hpβ hN4 R K Nprev hH hA j₀ L hBT₀ hNL bbar hbbar0 hbrows₀
  obtain ⟨Hk, hHk⟩ : ∃ f : ℕ → ℝ, f = fun k'' : ℕ ↦ CpH (j₀ + 1 + k'') := ⟨_, rfl⟩
  obtain ⟨aθf, haθf⟩ : ∃ f : ℕ → ℕ → ℕ → ℝ → ℝ, f = fun (i k'' m : ℕ) (s : ℝ) ↦
    Hk k'' * Λ ^ Hk k'' * Rr ^ m * max (envScale p R (i + 1) s) 0 * p.N ^ (2 * p.β * (m : ℝ)) :=
      ⟨_, rfl⟩
  obtain ⟨aωf, haωf⟩ : ∃ f : ℕ → ℕ → ℕ → ℝ → ℝ, f = fun (i k'' m : ℕ) (s : ℝ) ↦
    B.nu κ p.N * 2 ^ p.M * (Hk k'' * Λ ^ Hk k'' * Rr ^ m * max (envScale p R (i + 1) s) 0 *
      p.N ^ (2 * p.β * (m : ℝ))) := ⟨_, rfl⟩
  obtain ⟨Tf, hTf⟩ : ∃ f : ℕ → ℝ → ℝ, f = fun (i : ℕ) (LP : ℝ) ↦
    p.N ^ (1 - 2 * p.β) * (LP + 1) * p.gammaStar * (G ^ 2 + 1) * (L + K.P ^ 2) := ⟨_, rfl⟩
  obtain ⟨TfR, hTfR⟩ : ∃ f : ℕ → ℝ → ℝ, f = fun (i : ℕ) (LP : ℝ) ↦
    p.N ^ (1 - 2 * p.β) * (LP + 1) * p.gammaStar * (G ^ 2 + 1) * (Rr + K.P ^ 2) := ⟨_, rfl⟩
  obtain ⟨Aθ, hAθ⟩ : ∃ f : ℕ → ℕ → ℕ → ℝ → ℝ, f = fun (i n'' k'' : ℕ) (s : ℝ) ↦
    C5 (n'' + k'') * (((piece Pr p R Nprev (i + 1)).th.L : ℝ) + 1) *
      (p.N * (((piece Pr p R Nprev (i + 1)).th.L : ℝ) + 1) * (G ^ 2 + 1)) ^ k'' *
      ∑ a ∈ Finset.range (n'' + 1), TfR i ((piece Pr p R Nprev (i + 1)).th.L) ^ a *
        aθf i k'' (n'' - a) s := ⟨_, rfl⟩
  obtain ⟨Aω, hAω⟩ : ∃ f : ℕ → ℕ → ℕ → ℝ → ℝ, f = fun (i n'' k'' : ℕ) (s : ℝ) ↦
    C5 (n'' + k'') * (((piece Pr p R Nprev (i + 1)).om.L : ℝ) + 1) *
      (p.N * (((piece Pr p R Nprev (i + 1)).om.L : ℝ) + 1) * (G ^ 2 + 1)) ^ k'' *
      ∑ a ∈ Finset.range (n'' + 1), TfR i ((piece Pr p R Nprev (i + 1)).om.L) ^ a *
        aωf i k'' (n'' - a) s := ⟨_, rfl⟩
  have haθ0 : ∀ i k'' m s, 0 ≤ aθf i k'' m s := fun i k'' m s ↦ by
    have := hCpH1 (j₀ + 1 + k''); simp only [haθf, hHk]; positivity
  have haω0 : ∀ i k'' m s, 0 ≤ aωf i k'' m s := fun i k'' m s ↦ by
    have := haθ0 i k'' m s; simp only [haωf]; simp only [haθf] at this
    exact mul_nonneg (mul_nonneg hν0 (by positivity)) this
  have hTf0 : ∀ i LP, 0 ≤ LP → 0 ≤ Tf i LP := fun i LP hLP ↦ by
    simp only [hTf]
    exact mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hN0.le _) (by linarith)) hγ0)
      (by positivity)) (by positivity)
  have hTfR0 : ∀ i LP, 0 ≤ LP → 0 ≤ TfR i LP := fun i LP hLP ↦ by
    simp only [hTfR]
    exact mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hN0.le _) (by linarith)) hγ0)
      (by positivity)) (by positivity)
  have hTfle : ∀ i LP, 0 ≤ LP → Tf i LP ≤ TfR i LP := fun i LP hLP ↦ by
    simp only [hTf, hTfR]
    apply mul_le_mul_of_nonneg_left _
        (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hN0.le _) (by linarith)) hγ0)
      (by positivity))
    linarith
  have hAθ0 : ∀ i n'' k'' s, 0 ≤ Aθ i n'' k'' s := fun i n'' k'' s ↦ by
    have h1 : 0 < C5 (n'' + k'') := zero_lt_one.trans_le (hC51 _)
    have h2 : (0 : ℝ) ≤ ((piece Pr p R Nprev (i + 1)).th.L : ℝ) := Nat.cast_nonneg _
    have h3 := hTfR0 i (((piece Pr p R Nprev (i + 1)).th.L : ℝ)) h2
    simp only [hAθ]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦
        mul_nonneg (pow_nonneg h3 _) (haθ0 _ _ _ _))
  have hAω0 : ∀ i n'' k'' s, 0 ≤ Aω i n'' k'' s := fun i n'' k'' s ↦ by
    have h1 : 0 < C5 (n'' + k'') := zero_lt_one.trans_le (hC51 _)
    have h2 : (0 : ℝ) ≤ ((piece Pr p R Nprev (i + 1)).om.L : ℝ) := Nat.cast_nonneg _
    have h3 := hTfR0 i (((piece Pr p R Nprev (i + 1)).om.L : ℝ)) h2
    simp only [hAω]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦
        mul_nonneg (pow_nonneg h3 _) (haω0 _ _ _ _))
  have hpc : ∀ i ∈ Finset.range p.M,
      (Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
        Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (i + 1)) s x) ∧
        Layer.EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
          Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) s x)) ∧
      (∀ s ∈ Icc B.tIn B.τ, tsupport (Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) s) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell)) ∧
      ∀ n'' ≤ j₀ + 1, ∀ (k'' : ℕ), ∀ s ∈ Icc B.tIn B.τ,
        Analysis.cnorm k'' (fun x ↦ iteratedDerivWithin n''
            (fun s' ↦ Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (i + 1)) s' x)
              (Icc B.tIn B.τ) s) ≤
          ENNReal.ofReal (Aθ i n'' k'' s) ∧
        Analysis.cnorm k'' (fun x ↦ iteratedDerivWithin n''
            (fun s' ↦ Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) s' x)
              (Icc B.tIn B.τ) s) ≤
          ENNReal.ofReal (Aω i n'' k'' s) := by
    intro i hi
    have hi1 : 1 ≤ i + 1 := Nat.succ_pos i
    have hiM : i + 1 ≤ p.M := Finset.mem_range.1 hi
    set P := piece Pr p R Nprev (i + 1) with hPdef
    obtain ⟨hsmP, hrowsP⟩ := hT4₀ (i + 1) hi1 hiM
    have hsm : ∀ (l : ℕ) (q : Fin 2), Layer.EnvSmooth (Icc B.tIn B.τ) (P.th.g l q) ∧
        Layer.EnvSmooth (Icc B.tIn B.τ) (P.om.g l q) :=
      hsmP
    have hsp : ∀ (l : ℕ) (q : Fin 2), ∀ s ∈ Icc B.tIn B.τ,
        tsupport (P.th.g l q s) ⊆ Metric.ball 0 (p.gammaStar * p.ell) ∧
        tsupport (P.om.g l q s) ⊆ Metric.ball 0 (p.gammaStar * p.ell) := by
      intro l q s hs
      obtain ⟨hpieces, hseed⟩ := hsupp s hs
      obtain ⟨h1, h2, -, -⟩ := hpieces (i + 1) hi1 l q
      exact ⟨h1.trans hseed, h2.trans hseed⟩
    refine ⟨Layer.time_rates_fields_aux_realSmooth R.X hXs p.N P hsm, ?_, ?_⟩
    · intro s hs
      exact timeRows_layerSums_ring_s_unq_1_aux_supp R.X p.N P s _ (fun l q ↦ (hsp l q s hs).2)
    · intro n'' hn'' k'' s hs
      have hbd := piece_bands_ring Pr p R Nprev (i + 1) hi1
      have hLth : P.th.L ≤ 2 ^ p.M := hbd.1.trans (Nat.pow_le_pow_right (by norm_num) hiM)
      have hLom : P.om.L ≤ 2 ^ p.M := hbd.2.1.trans (Nat.pow_le_pow_right (by norm_num) hiM)
      have henv : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R (i + 1) t := fun t ht ↦ by
        unfold envScale
        exact mul_nonneg (mul_nonneg (hA t ht).1
            (by positivity))
          (Real.rpow_nonneg hN0.le _)
      have hHk' : ∀ m ≤ (j₀ + 1) + k'', Cp m ≤ Hk k'' := fun m hm ↦ by
        simp only [hHk]; exact hCpHle _ _ (by omega)
      have hgr := Layer.time_rates_fields_aux_graded p (piece Pr p R Nprev (i + 1))
          (envScale p R (i + 1)) (B.nu κ p.N) Cp hCp0 Rr
        (j₀ + 1) k'' (Hk k'') hHk'
        (by rw [hHk]; exact zero_le_one.trans (hCpH1 _)) hΛ1 hN0 hRr0 henv hLom hν0
        (fun j'' hj'' k₃ _ t ht ↦ ((hrowsP k₃ t ht).1 j'' hj''))
      have hΛN : p.N ^ (2 * p.β) ≤ p.N := by
        conv_rhs => rw [← Real.rpow_one p.N]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hpβ]; linarith)
      have h1Λ : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by rw [hpβ]; linarith)
      have hrp := h5 p hpβ hN5 R K Nprev hH hA j₀ L hBT₀ (G ^ 2) hMX P k'' (p.N ^ (2 * p.β))
        (aθf i k'') (aωf i k'') h1Λ hΛN (haθ0 i k'') (haω0 i k'') hsm ?_ hsp n'' hn''
          k'' le_rfl s hs
      · have hT0 : 0 ≤ Tf i (P.th.L : ℝ) := hTf0 i _ (Nat.cast_nonneg _)
        have hT0' : 0 ≤ Tf i (P.om.L : ℝ) := hTf0 i _ (Nat.cast_nonneg _)
        have hTl : Tf i (P.th.L : ℝ) ≤ TfR i (P.th.L : ℝ) := hTfle i _ (Nat.cast_nonneg _)
        have hTl' : Tf i (P.om.L : ℝ) ≤ TfR i (P.om.L : ℝ) := hTfle i _ (Nat.cast_nonneg _)
        have hsθ : ∑ a ∈ Finset.range (n'' + 1), Tf i (P.th.L : ℝ) ^ a * aθf i k'' (n'' - a) s ≤
            ∑ a ∈ Finset.range (n'' + 1), TfR i (P.th.L : ℝ) ^ a * aθf i k'' (n'' - a) s :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT0 hTl a) (haθ0 _ _ _ _)
        have hsω : ∑ a ∈ Finset.range (n'' + 1), Tf i (P.om.L : ℝ) ^ a * aωf i k'' (n'' - a) s ≤
            ∑ a ∈ Finset.range (n'' + 1), TfR i (P.om.L : ℝ) ^ a * aωf i k'' (n'' - a) s :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT0' hTl' a) (haω0 _ _ _ _)
        have hc0 : 0 ≤ C5 (n'' + k'') * ((P.th.L : ℝ) + 1) *
            (p.N * ((P.th.L : ℝ) + 1) * (G ^ 2 + 1)) ^ k'' := by
          have := hC51 (n'' + k''); positivity
        have hc0' : 0 ≤ C5 (n'' + k'') * ((P.om.L : ℝ) + 1) *
            (p.N * ((P.om.L : ℝ) + 1) * (G ^ 2 + 1)) ^ k'' := by
          have := hC51 (n'' + k''); positivity
        obtain ⟨hrθ, hrω⟩ := hrp
        constructor
        · refine hrθ.trans (ENNReal.ofReal_le_ofReal ?_)
          simp only [hAθ, hTfR, hPdef]
          simp only [hTf] at hsθ
          simp only [hTfR, hPdef] at hsθ
          exact mul_le_mul_of_nonneg_left hsθ hc0
        · refine hrω.trans (ENNReal.ofReal_le_ofReal ?_)
          simp only [hAω, hTfR, hPdef]
          simp only [hTf] at hsω
          simp only [hTfR, hPdef] at hsω
          exact mul_le_mul_of_nonneg_left hsω hc0'
      · intro i' hi' m hm t ht l q
        obtain ⟨gθ, gω⟩ := hgr i' hi' m hm t ht l q
        exact ⟨fun hl ↦ by simpa only [haθf] using gθ hl, fun hl ↦ by simpa only [haωf] using gω hl⟩
  obtain ⟨_, hθrows⟩ := Layer.time_rates_fields_aux_sumRows hτ (Finset.range p.M)
    (fun i s x ↦ Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (i + 1)) s x)
      (fun i hi ↦ (hpc i hi).1.1) (j₀ + 1)
    (fun i n'' k'' s ↦ Aθ i n'' k'' s) hAθ0 (fun i hi n'' hn'' k'' s hs ↦
      ((hpc i hi).2.2 n'' hn'' k'' s hs).1)
  obtain ⟨_, hωrows⟩ := Layer.time_rates_fields_aux_sumRows hτ (Finset.range p.M)
    (fun i s x ↦ Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) s x)
      (fun i hi ↦ (hpc i hi).1.2) (j₀ + 1)
    (fun i n'' k'' s ↦ Aω i n'' k'' s) hAω0 (fun i hi n'' hn'' k'' s hs ↦
      ((hpc i hi).2.2 n'' hn'' k'' s hs).2)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = j' + k := ⟨_, rfl⟩
  have core : ∀ m ≤ k, ∀ i ∈ Finset.range p.M,
      Aθ i j' m t ≤ 2 * cM * ((2 * cM) ^ n * ((n : ℝ) + 1) * C5 n *
        CpH (n + 1) * (8 * cM * 1) ^ n) *
        Λ ^ Ke n * (32 * p.thetaPark) * Rr ^ j' * p.N ^ (((j' + m : ℕ) : ℝ)) ∧
      Aω i j' m t ≤ B.nu κ p.N * cM *
        (2 * cM * ((2 * cM) ^ n * ((n : ℝ) + 1) * C5 n * CpH (n + 1) * (8 * cM * 1) ^ n) *
          Λ ^ Ke n * (32 * p.thetaPark) * Rr ^ j' * p.N ^ (((j' + m : ℕ) : ℝ))) := by
    have hCpHmono : ∀ a b, a ≤ b → CpH a ≤ CpH b := fun a b hab ↦ by
      rw [hCpH]; dsimp only
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hab))
        (fun m _ _ ↦ hCp0 m) (f := Cp)
      linarith
    intro m hm i hi
    have hi1 : 1 ≤ i + 1 := Nat.succ_pos i
    have hiM : i + 1 ≤ p.M := Finset.mem_range.1 hi
    have hbd := piece_bands_ring Pr p R Nprev (i + 1) hi1
    have h2M : ((2 : ℕ) ^ (i + 1) : ℝ) ≤ (2 : ℝ) ^ M₀ := by
      rw [← hMp]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) hiM
    have hLth : (((piece Pr p R Nprev (i + 1)).th.L : ℕ) : ℝ) + 1 ≤ cM := by
      have : (((piece Pr p R Nprev (i + 1)).th.L : ℕ) : ℝ) ≤ ((2 : ℕ) ^ (i + 1) : ℝ) := by
        exact_mod_cast hbd.1
      rw [hcM]; push_cast at this h2M ⊢; linarith
    have hLom : (((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) + 1 ≤ cM := by
      have : (((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) ≤ ((2 : ℕ) ^ (i + 1) : ℝ) := by
        exact_mod_cast hbd.2.1
      rw [hcM]; push_cast at this h2M ⊢; linarith
    have hEi : max (envScale p R (i + 1) t) 0 ≤ 2 * (32 * p.thetaPark) := by
      refine max_le ?_ (by positivity)
      unfold envScale
      have hneg : -(p.β * (((i + 1 : ℕ) : ℝ) - 1)) ≤ 0 := by
        have : 0 ≤ p.β * (i : ℝ) := by positivity
        push_cast; linarith
      have hx : p.N ^ (-(p.β * (((i + 1 : ℕ) : ℝ) - 1))) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN1 hneg
      have hθp0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
      have hA16 : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by
        linarith [(hA t ht).2, hθp0]
      calc R.growth t * p.thetaSeed * p.N ^ (-(p.β * (((i + 1 : ℕ) : ℝ) - 1)))
          ≤ (64 * p.thetaPark) * 1 :=
            mul_le_mul hA16 hx (Real.rpow_nonneg hN0.le _) (by positivity)
        _ = 2 * (32 * p.thetaPark) := by ring
    have hE0 : 0 ≤ max (envScale p R (i + 1) t) 0 := le_max_right _ _
    have hjmn : j' + m ≤ n := by omega
    have hHk1 : 1 ≤ Hk m := by simp only [hHk]; exact hCpH1 _
    have hHkle : Hk m ≤ CpH (n + 1) := by simp only [hHk]; exact hCpHmono _ _ (by omega)
    have hC5le : C5 (j' + m) ≤ C5 n := hC5m _ _ hjmn
    have Aθle := Layer.time_rates_fields_aux_arith p.N p.β Λ G Rr K.P p.gammaStar cM 1
        (Hk m) (CpH (n + 1))
      (C5 (j' + m)) (C5 n) (((piece Pr p R Nprev (i + 1)).th.L : ℕ) : ℝ) Rr
        (max (envScale p R (i + 1) t) 0)
      (32 * p.thetaPark) cg j' m n hN1 hβp hβ4 hΛ1 hG1 hcg0 hGcg hRr1 hP0 hPG hγ0 hγG
        (Nat.cast_nonneg _) hLth le_rfl
      hHk1 hHkle (hC51 _) hC5le hRr0 hRrle hE0 hEi hjmn
    have Aωle := Layer.time_rates_fields_aux_arith p.N p.β Λ G Rr K.P p.gammaStar cM 1
        (Hk m) (CpH (n + 1))
      (C5 (j' + m)) (C5 n) (((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) Rr
        (max (envScale p R (i + 1) t) 0)
      (32 * p.thetaPark) cg j' m n hN1 hβp hβ4 hΛ1 hG1 hcg0 hGcg hRr1 hP0 hPG hγ0 hγG
        (Nat.cast_nonneg _) hLom le_rfl
      hHk1 hHkle (hC51 _) hC5le hRr0 hRrle hE0 hEi hjmn
    refine ⟨?_, ?_⟩
    · simpa only [hAθ, hTfR, haθf, hKe] using Aθle
    · have h2McM : (2 : ℝ) ^ p.M ≤ cM := by rw [hMp, hcM]; linarith
      have hsumω : ∑ a ∈ Finset.range (j' + 1), TfR i ((piece Pr p R Nprev (i + 1)).om.L) ^ a *
          aωf i m (j' - a) t =
          B.nu κ p.N * 2 ^ p.M *
            ∑ a ∈ Finset.range (j' + 1), TfR i ((piece Pr p R Nprev (i + 1)).om.L) ^ a *
              aθf i m (j' - a) t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [haωf, haθf]; ring
      have hX0 : 0 ≤ C5 (j' + m) * ((((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) + 1) *
          (p.N * ((((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) + 1) * (G ^ 2 + 1)) ^ m := by
        have := hC51 (j' + m); positivity
      simp only [hAω]
      rw [hsumω]
      have key : C5 (j' + m) * ((((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) + 1) *
            (p.N * ((((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) + 1) * (G ^ 2 + 1)) ^ m *
            (B.nu κ p.N * 2 ^ p.M *
              ∑ a ∈ Finset.range (j' + 1), TfR i ((piece Pr p R Nprev (i + 1)).om.L) ^ a *
                aθf i m (j' - a) t) =
          B.nu κ p.N * 2 ^ p.M * (C5 (j' + m) *
            ((((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) + 1) *
            (p.N * ((((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) + 1) * (G ^ 2 + 1)) ^ m *
              ∑ a ∈ Finset.range (j' + 1), TfR i ((piece Pr p R Nprev (i + 1)).om.L) ^ a *
                aθf i m (j' - a) t) := by
        linarith
      rw [key]
      have Aωle' : C5 (j' + m) * ((((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) + 1) *
            (p.N * ((((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) + 1) * (G ^ 2 + 1)) ^ m *
              ∑ a ∈ Finset.range (j' + 1), TfR i ((piece Pr p R Nprev (i + 1)).om.L) ^ a *
                aθf i m (j' - a) t ≤
          2 * cM * ((2 * cM) ^ n * ((n : ℝ) + 1) * C5 n * CpH (n + 1) * (8 * cM * 1) ^ n) *
            Λ ^ Ke n * (32 * p.thetaPark) * Rr ^ j' * p.N ^ (((j' + m : ℕ) : ℝ)) := by
        simpa only [hTfR, haθf, hKe] using Aωle
      have hT0' := hTfR0 i ((((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ)) (Nat.cast_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left h2McM hν0) Aωle'
        (mul_nonneg hX0 (Finset.sum_nonneg fun a _ ↦
          mul_nonneg (pow_nonneg hT0' _) (haθ0 _ _ _ _))) (by positivity)
  subst hn
  have hcore0 : 0 ≤ (2 * cM) ^ (j' + k) * (((j' + k : ℕ) : ℝ) + 1) * C5 (j' + k) *
      CpH (j' + k + 1) * (8 * cM * 1) ^ (j' + k) := by
    have := hC51 (j' + k); have := hCpH1 (j' + k + 1); positivity
  obtain ⟨Kcore, hcoredef⟩ : ∃ Kq : ℝ, Kq = (2 * cM) ^ (j' + k) * (((j' + k : ℕ) : ℝ) + 1) *
      C5 (j' + k) * CpH (j' + k + 1) * (8 * cM * 1) ^ (j' + k) := ⟨_, rfl⟩
  rw [← hcoredef] at core hcore0
  have hKcn : Kc (j' + k) = 4 * cM ^ 3 * Kcore := by rw [hKc]; dsimp only; rw [hcoredef]
  have hKcKe : max (Kc (j' + k)) (Ke (j' + k)) ≤ Cf (j' + k) := by
    rw [hCf]; dsimp only; nlinarith [(hKc0 (j' + k)).trans
        (le_max_left (Kc (j' + k)) (Ke (j' + k)))]
  have hKeCf : Ke (j' + k) ≤ Cf (j' + k) := (le_max_right _ _).trans hKcKe
  have hΛpow : Λ ^ Ke (j' + k) ≤ Λ ^ Cf (j' + k) := Real.rpow_le_rpow_of_exponent_le hΛ1 hKeCf
  have hΛKe0 : 0 ≤ Λ ^ Ke (j' + k) := Real.rpow_nonneg hΛ0 _
  have hMcM : (p.M : ℝ) ≤ cM := by
    rw [hMp, hcM]
    have : (M₀ : ℝ) ≤ 2 ^ M₀ := by exact_mod_cast (Nat.lt_two_pow_self).le
    linarith
  constructor
  · have hθfun :
        (fun x ↦ iteratedDerivWithin j' (fun s ↦ gamLayer Pr p R Nprev s x) (Icc B.tIn B.τ) t) =
        fun x ↦ iteratedDerivWithin j' (fun s ↦ ∑ i ∈ Finset.range p.M,
          Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (i + 1)) s x) (Icc B.tIn B.τ) t := by rfl
    have hθsum : ∑ i ∈ Finset.range p.M, Aθ i j' k t ≤
        cM * (2 * cM * Kcore * Λ ^ Ke (j' + k) * (32 * p.thetaPark) * Rr ^ j' *
        p.N ^ ((j' + k : ℕ) : ℝ)) := by
      refine (Finset.sum_le_sum fun i hi ↦ (core k le_rfl i hi).1).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hMcM (by positivity)
    have hθfin : cM * (2 * cM * Kcore * Λ ^ Ke (j' + k) * (32 * p.thetaPark) * Rr ^ j' *
        p.N ^ ((j' + k : ℕ) : ℝ)) ≤
        Cf (j' + k) * Λ ^ Cf (j' + k) * Rr ^ j' * p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ) := by
      have h1 : 32 * (cM * (2 * cM * Kcore)) ≤ Cf (j' + k) := by
        have hp : 0 ≤ 2 * (cM ^ 2 * Kcore) * (2 * cM - 1) := by
          have : 0 ≤ cM ^ 2 * Kcore := by positivity
          have : 0 ≤ 2 * cM - 1 := by linarith
          positivity
        have : cM * (2 * cM * Kcore) ≤ Kc (j' + k) := by rw [hKcn]; linarith
        rw [hCf]; dsimp only; linarith [this, le_max_left (Kc (j' + k)) (Ke (j' + k))]
      calc cM * (2 * cM * Kcore * Λ ^ Ke (j' + k) * (32 * p.thetaPark) * Rr ^ j' *
          p.N ^ ((j' + k : ℕ) : ℝ))
          = (32 * (cM * (2 * cM * Kcore))) * Λ ^ Ke (j' + k) *
            (p.thetaPark * Rr ^ j' * p.N ^ ((j' + k : ℕ) : ℝ)) := by ring
        _ ≤ Cf (j' + k) * Λ ^ Cf (j' + k) * (p.thetaPark * Rr ^ j' * p.N ^ ((j' + k : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul h1 hΛpow hΛKe0 (hCf0 (j' + k))) (by positivity)
        _ = Cf (j' + k) * Λ ^ Cf (j' + k) * Rr ^ j' * p.thetaPark * p.N ^
            ((j' + k : ℕ) : ℝ) := by ring
    rw [hθfun]
    exact (hθrows j' hj'le k t ht).trans (ENNReal.ofReal_le_ofReal (hθsum.trans hθfin))
  · have hωfun :
        (fun x ↦ iteratedDerivWithin j' (fun s ↦ omegaPiecesR Pr p R Nprev s x) (Icc B.tIn B.τ) t) =
        fun x ↦ iteratedDerivWithin j' (fun s ↦ ∑ i ∈ Finset.range p.M,
          Layer.Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) s x) (Icc B.tIn B.τ) t := by rfl
    have hωsum : ∑ i ∈ Finset.range p.M, Aω i j' k t ≤ cM * (B.nu κ p.N * cM *
        (2 * cM * Kcore * Λ ^ Ke (j' + k) * (32 * p.thetaPark) * Rr ^ j' *
          p.N ^ ((j' + k : ℕ) : ℝ))) := by
      refine (Finset.sum_le_sum fun i hi ↦ (core k le_rfl i hi).2).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hMcM (mul_nonneg (mul_nonneg hν0 hcM0') (by positivity))
    have hωfin : cM * (B.nu κ p.N * cM *
        (2 * cM * Kcore * Λ ^ Ke (j' + k) * (32 * p.thetaPark) * Rr ^ j' *
          p.N ^ ((j' + k : ℕ) : ℝ))) ≤
        Cf (j' + k) * Λ ^ Cf (j' + k) * Rr ^ j' * B.nu κ p.N * p.thetaPark * p.N ^
          ((j' + k : ℕ) : ℝ) := by
      have h1 : 32 * (cM ^ 2 * (2 * cM * Kcore)) ≤ Cf (j' + k) := by
        have : 0 ≤ cM ^ 3 * Kcore := by positivity
        have : cM ^ 2 * (2 * cM * Kcore) ≤ Kc (j' + k) := by rw [hKcn]; linarith
        rw [hCf]; dsimp only; linarith [this, le_max_left (Kc (j' + k)) (Ke (j' + k))]
      calc cM * (B.nu κ p.N * cM * (2 * cM * Kcore * Λ ^ Ke (j' + k) * (32 * p.thetaPark) * Rr ^
          j' * p.N ^ ((j' + k : ℕ) : ℝ)))
          = (32 * (cM ^ 2 * (2 * cM * Kcore))) * Λ ^ Ke (j' + k) *
              (Rr ^ j' * B.nu κ p.N * p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ)) := by ring
        _ ≤ Cf (j' + k) * Λ ^ Cf (j' + k) *
            (Rr ^ j' * B.nu κ p.N * p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul h1 hΛpow hΛKe0 (hCf0 (j' + k))) (by positivity)
        _ = Cf (j' + k) * Λ ^ Cf (j' + k) * Rr ^ j' * B.nu κ p.N * p.thetaPark * p.N ^
            ((j' + k : ℕ) : ℝ) := by ring
    rw [hωfun]
    exact (hωrows j' hj'le k t ht).trans (ENNReal.ofReal_le_ofReal (hωsum.trans hωfin))

end Layer
end Ring
end EulerBlowup
