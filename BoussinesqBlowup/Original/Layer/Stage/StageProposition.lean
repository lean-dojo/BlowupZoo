/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Layer.Stage.StageProposition.Force

/-!
# The site readings of the layer and Proposition 4.9

The gradient of the layer temperature at the site is `-Θ ξ` up to a small error
(`siteGrad_thetaLayer_approx`), the vorticity of the layer has zero gradient there because it is
even (`siteGrad_omegaLayer_eq_zero`), and the shear at the site is read off the velocity
(`fderiv_uLayer_approx`). With the force bound this proves Proposition 4.9, the stage output of one
layer (`exists_stageOutput`). The corrector residual and the force of the layer, Proposition
4.9(ii), are in `BoussinesqBlowup.Layer.Stage.StageProposition.Force`.

## The step: the layers

The third step of the construction builds one layer of the temperature on a given background,
and bounds it above a frequency threshold. A layer is a sum of pieces, each a packet of plane
waves at frequency `N` with a transported phase, and the background plus the layer solves the
forced Boussinesq equations with a small force.

### Main results of the step

* `BoussinesqBlowup.Layer.profiles_exist`: there are profiles (`BoussinesqBlowup.Layer.Profiles`)
  whose cutoff `χc` is supported in the closed unit ball.
* `BoussinesqBlowup.Layer.exists_stageOutput`: the stage output of one layer. There are a
  threshold `Nthr` and constants depending only on the profiles, `β` and `Cg` such that every layer
  with exponent `β` and frequency `N ≥ Nthr`, on a background and with kinematics satisfying the
  gauge, stage, amplitude, selection and landing hypotheses, gives a
  `BoussinesqBlowup.Layer.StageOutput`: background plus layer solve the forced equations exactly
  with a force at most `(M + 2) N ^ (-1/2)`, and the layer has the predicted gradient, vorticity
  gradient, shear, parking, size and support.
* `BoussinesqBlowup.Layer.time_rates_force`: the time derivatives of the layer force, above a
  threshold and under the same hypotheses, each derivative costing one factor of the rate `L` and
  one space derivative.
* `BoussinesqBlowup.Layer.structuredShearTimeRows` and `BoussinesqBlowup.Layer.nthrCross_spec`:
  the time rows of the structured shear hold for every choice of profiles, and above the threshold
  `NthrCross` the cross term of the shear at the site is at most
  `N ^ (-(1 - 2β)) ν growth(t) θ_seed`.
* `BoussinesqBlowup.Evolution.regN_fields`, `BoussinesqBlowup.Evolution.raw_fields_congr` and
  `BoussinesqBlowup.Evolution.steering_invisible`: the raw layer built from bare kinematic data is
  `C^n` in time when its data are, it depends only on the data up to the current time, and a
  stirring flow added to the background changes none of its pieces.

### How the step works

The objects are in `BoussinesqBlowup.Layer.Objects`: the profiles, the parameters
`BoussinesqBlowup.Layer.LayerParams` with the orders and scales derived from `β`, the background
`BoussinesqBlowup.Layer.Background` with its gradients at the origin, and the kinematic recipe
`BoussinesqBlowup.Layer.RecipeKin`, which bundles the transported phase, the flow propagator and the
amplitude propagator. The recipe (`BoussinesqBlowup.Layer.Recipe`) builds the pieces one after
another: each piece is a coefficient presentation moved in time by the solution operator, and the
error it passes on is the source of the next piece through a Duhamel integral. The error terms read
the velocity of a packet through its local expansion, which is compared with the frozen plane wave
and with the true Biot-Savart velocity (`BoussinesqBlowup.Layer.Velocity`), and the corrector is
small by nonstationary phase (`BoussinesqBlowup.Layer.Stage.Corrector`). The force of the layer is
the residual of background plus layer (`BoussinesqBlowup.Layer.Force.Total`). The time rows
(`BoussinesqBlowup.Layer.TimeRates`) repeat the estimates for time derivatives, and
`BoussinesqBlowup.Layer.Regularity` builds the same layer from bare kinematic data, which the tower
equation needs.

### Place in the proof

The step uses the background toolkits only: `BoussinesqBlowup.Analysis`, `BoussinesqBlowup.Kit`,
`BoussinesqBlowup.Hypotheses`, `BoussinesqBlowup.CurlInversion`, `BoussinesqBlowup.Main` and
`BoussinesqBlowup.Elementary`. Every later step reads the layers: the tower data store them, the
tower estimates discharge their hypotheses for the whole tower, the evolution and the stage step
run them, and the solution sums them.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer
variable {κ : ℝ} {M : ℕ} {B : Background}

/-- The site gradient of the layer temperature matches `-Θ ξ` up to a polylog factor times
`N ^ (-2β)`. -/
theorem norm_siteGrad_thetaLayer_add_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr C : ℝ, 0 ≤ C ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        ‖siteGrad (thetaLayer Pr p R Nprev t) +
            R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t‖ ≤
          C * Real.log p.N ^ C * p.N ^ (-(2 * p.β)) *
            (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, 0, le_rfl, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  obtain ⟨Nenv, henv⟩ := exists_envBoundAt Pr β Cg
  obtain ⟨N0, h0⟩ := piece_smooth Pr β Cg
  choose C hC using henv
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Csum : ℝ := ∑ j ∈ Finset.range (Mβ + 1),
    (if h : 1 ≤ j then max (C 0 j h) 0 + max (C 1 j h) 0 else 0)
  have hterm0 : ∀ j, 0 ≤ (if h : 1 ≤ j then max (C 0 j h) 0 + max (C 1 j h) 0 else 0) := fun j ↦ by
    split_ifs
    · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
    · exact le_rfl
  have hCsum0 : 0 ≤ Csum := Finset.sum_nonneg fun j _ ↦ hterm0 j
  have hCj : ∀ j (h : 1 ≤ j), j ∈ Finset.range (Mβ + 1) → max (C 0 j h) 0 ≤ Csum ∧
      max (C 1 j h) 0 ≤ Csum := by
    intro j h hj
    have := Finset.single_le_sum (f := fun j ↦
        if h : 1 ≤ j then max (C 0 j h) 0 + max (C 1 j h) 0 else 0)
      (fun j _ ↦ hterm0 j) hj
    simp only [h, ↓reduceDIte] at this
    exact ⟨le_trans (le_add_of_nonneg_right (le_max_right _ _)) this,
      le_trans (le_add_of_nonneg_left (le_max_right _ _)) this⟩
  set Kβ : ℝ := (Mβ + 1) * ((2 : ℝ) ^ Mβ + 1) * 2 * 2 with hKβ
  have hKβ0 : 0 ≤ Kβ := by positivity
  set C' : ℝ := Kβ * Csum * (2 + (2 : ℝ) ^ Mβ) + Csum + 1 with hC'
  have hKC0 : 0 ≤ Kβ * Csum * (2 + (2 : ℝ) ^ Mβ) := by positivity
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨max Nenv N0, C', hC'0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA t ht
  have hNenv : Nenv ≤ p.N := (le_max_left _ _).trans hpN
  have hN0 : N0 ≤ p.N := (le_max_right _ _).trans hpN
  have hNpos : 0 < p.N := Real.exp_pos _
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hM : p.M = Mβ := by rw [hMβ, LayerParams.M, hpβ]
  have hodd : ∀ x, R.X t (-x) = -R.X t x := (hH.phaseHX t ht).odd
  have hsm := h0 p hpβ hN0 R K Nprev hG hH
  have hXd : Differentiable ℝ (R.X t) := (uLayer_decay_X_aux R t).differentiable (by simp)
  set GT : ℝ := R.growth t * p.thetaSeed
  have hGT0 : 0 ≤ GT := mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le
  set ξn : ℝ := ‖R.xiN t‖
  have hξn0 : 0 ≤ ξn := norm_nonneg _
  have hξhalf : 1 ≤ 2 * ξn := by
    have h1 := (hH.stretch t ht).1
    have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
    have : (1 / 2 : ℝ) ≤ ξn := h2.trans h1
    linarith
  have hxi : ‖R.xi p.N t‖ = p.N * ξn := by
    change ‖p.N • R.xiN t‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
  obtain ⟨hmain_d, hmain⟩ := siteGrad_main_piece Pr p R Nprev t hodd
  have hM1 : 1 ≤ p.M := by rw [hM, hMβ]; exact Nat.one_le_ceil_iff.2 (by positivity)
  have hmode : ∀ j, j + 2 ≤ p.M → ∀ (l : ℕ) (q : Fin 2), l ≤ 2 ^ Mβ → ∀ i : Fin 2,
      Differentiable ℝ (fun y ↦ (piece Pr p R Nprev (j + 2)).th.g l q t y *
        Real.sin (Pres2.phase R.X p.N l q t y)) ∧
      |pd i (fun y ↦ (piece Pr p R Nprev (j + 2)).th.g l q t y *
        Real.sin (Pres2.phase R.X p.N l q t y)) 0| ≤
        Csum * Real.log p.N ^ Csum * GT * (1 + p.N ^ (-(2 * p.β)) * (p.N * 2 ^ Mβ * ξn)) := by
    intro j hj l q hl i
    have hpos : 1 ≤ j + 2 := by omega
    obtain ⟨⟨hgs, hgc⟩, -, -⟩ := hsm (j + 2) hpos t ht l q
    have hgd : Differentiable ℝ ((piece Pr p R Nprev (j + 2)).th.g l q t) :=
      hgs.differentiable (by simp)
    have hsd : Differentiable ℝ (fun y ↦ Real.sin (Pres2.phase R.X p.N l q t y)) := by
      unfold Pres2.phase; exact ((hXd.const_mul _).add_const _).sin
    refine ⟨hgd.mul hsd, ?_⟩
    rw [pd_mul_sin_phase_zero R p.N t hodd l q (hgd 0) i]
    obtain ⟨hcn0, hcn1⟩ := abs_le_cn_zero_one hgs hgc i
    have hmem : j + 2 ∈ Finset.range (Mβ + 1) := Finset.mem_range.2 (by omega)
    obtain ⟨hC0le, hC1le⟩ := hCj (j + 2) hpos hmem
    have hE0 := (hC 0 (j + 2) hpos p hpβ hNenv R K Nprev hG hH hA t ht l q).1
    have hE1 := (hC 1 (j + 2) hpos p hpβ hNenv R K Nprev hG hH hA t ht l q).1
    have hb0 := cn_le_max_of_cnorm_le hE0
    have hb1 := cn_le_max_of_cnorm_le hE1
    have hes0 : 0 ≤ envScale p R (j + 2) t := by
      unfold envScale; exact mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)
    have hes : envScale p R (j + 2) t ≤ GT * p.N ^ (-(2 * p.β)) := by
      unfold envScale
      refine mul_le_mul_of_nonneg_left ?_ hGT0
      refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
      have : (1 : ℝ) ≤ (((j + 2 : ℕ) : ℝ) - 1) := by push_cast; linarith
      have := p.β_pos
      nlinarith
    have hlam0 : lamPow p 0 = 1 := by unfold lamPow; simp
    have hlam1 : lamPow p 1 = p.N ^ (2 * p.β) := by unfold lamPow; simp
    have hcn0' : Analysis.cn 0 ((piece Pr p R Nprev (j + 2)).th.g l q t) ≤
        Csum * Real.log p.N ^ Csum * (GT * p.N ^ (-(2 * p.β))) := by
      refine hb0.trans
          ((max_mul_rpow_mul_mul_le hC0le hlog hes0 (by rw [hlam0]; exact zero_le_one)).trans ?_)
      rw [hlam0, mul_one]
      exact mul_le_mul_of_nonneg_left hes
          (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hlog0 _)) |>.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC0le (Real.rpow_nonneg hlog0 _))
          (mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)))
    have hcn1' : Analysis.cn 1 ((piece Pr p R Nprev (j + 2)).th.g l q t) ≤
        Csum * Real.log p.N ^ Csum * (GT * p.N ^ (-(2 * p.β))) * p.N ^ (2 * p.β) := by
      refine hb1.trans
          ((max_mul_rpow_mul_mul_le hC1le hlog hes0
            (by rw [hlam1]; exact Real.rpow_nonneg hNpos.le _)).trans ?_)
      rw [hlam1]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le _)
      exact mul_le_mul_of_nonneg_left hes
          (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hlog0 _)) |>.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1le (Real.rpow_nonneg hlog0 _))
          (mul_nonneg hGT0 (Real.rpow_nonneg hNpos.le _)))
    have hsin : |Real.sin (Analysis.slotPhase q)| ≤ 1 := Real.abs_sin_le_one _
    have hcos : |Real.cos (Analysis.slotPhase q)| ≤ 1 := Real.abs_cos_le_one _
    have hxi_i : |R.xiN t i| ≤ ξn := abs_apply_le_norm _ _
    have hl' : (l : ℝ) ≤ 2 ^ Mβ := by exact_mod_cast hl
    have hNN : p.N ^ (-(2 * p.β)) * p.N ^ (2 * p.β) = 1 := by cas
    set A : ℝ := Csum * Real.log p.N ^ Csum * (GT * p.N ^ (-(2 * p.β))) with hAdef
    calc |pd i ((piece Pr p R Nprev (j + 2)).th.g l q t) 0 * Real.sin (Analysis.slotPhase q) +
          (piece Pr p R Nprev (j + 2)).th.g l q t 0 *
            (Real.cos (Analysis.slotPhase q) * (p.N * l * R.xiN t i))|
        ≤ |pd i ((piece Pr p R Nprev (j + 2)).th.g l q t) 0| * |Real.sin (Analysis.slotPhase q)| +
          |(piece Pr p R Nprev (j + 2)).th.g l q t 0| *
              (|Real.cos (Analysis.slotPhase q)| * (p.N * l * |R.xiN t i|)) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hNpos, Nat.abs_cast]
      _ ≤ Analysis.cn 1 ((piece Pr p R Nprev (j + 2)).th.g l q t) * 1 +
          Analysis.cn 0 ((piece Pr p R Nprev (j + 2)).th.g l q t) * (1 * (p.N * 2 ^ Mβ * ξn)) :=
          add_le_add (mul_le_mul hcn1 hsin (abs_nonneg _) (Analysis.cn_nonneg _ _))
            (mul_le_mul hcn0 (mul_le_mul hcos
              (mul_le_mul (mul_le_mul_of_nonneg_left hl' hNpos.le) hxi_i
                (abs_nonneg _) (by positivity))
              (by positivity) zero_le_one) (by positivity) (Analysis.cn_nonneg _ _))
      _ ≤ A * p.N ^ (2 * p.β) * 1 + A * (1 * (p.N * 2 ^ Mβ * ξn)) :=
          add_le_add (mul_le_mul_of_nonneg_right hcn1' zero_le_one)
            (mul_le_mul_of_nonneg_right hcn0' (by positivity))
      _ = Csum * Real.log p.N ^ Csum * GT * (1 + p.N ^ (-(2 * p.β)) * (p.N * 2 ^ Mβ * ξn)) := by
          rw [hAdef]; linear_combination (Csum * Real.log p.N ^ Csum * GT) * hNN
  set Tb : ℝ := Csum * Real.log p.N ^ Csum * GT * (1 + p.N ^ (-(2 * p.β)) * (p.N * 2 ^ Mβ * ξn))
  set F : ℕ → R2 → ℝ := fun j ↦ Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 2)) t with hFdef
  have hlayer : thetaLayer Pr p R Nprev t =
      fun y ↦ Pres2.realTh R.X p.N (piece Pr p R Nprev 1) t y +
        ∑ j ∈ Finset.range (p.M - 1), F j y := by
    funext y
    unfold thetaLayer
    rw [Finset.sum_range_succ']
    have hz : Pres2.realTh R.X p.N (piece Pr p R Nprev 0) t y = 0 := by
      simp [piece, pieceFam, Pres2.realTh, Pres2.zero, Analysis.Pres.zero]
    rw [hz, add_zero]
    have hrange : Finset.range p.M = Finset.range (p.M - 1 + 1) := by rw [Nat.sub_add_cancel hM1]
    rw [hrange, Finset.sum_range_succ']
    simp only [hFdef, add_assoc, Nat.reduceAdd, zero_add]
    ring
  have hFj : ∀ j ∈ Finset.range (p.M - 1), Differentiable ℝ (F j) ∧
      ‖siteGrad (F j)‖ ≤ ((2 : ℝ) ^ Mβ + 1) * 2 * 2 * Tb := by
    intro j hj
    have hj2 : j + 2 ≤ p.M := by have := Finset.mem_range.1 hj; omega
    have hpos : 1 ≤ j + 2 := by omega
    obtain ⟨hLth, -⟩ := piece_bands Pr p R Nprev (j + 2) hpos
    have hLle : (piece Pr p R Nprev (j + 2)).th.L ≤ 2 ^ Mβ :=
      hLth.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    set s : Finset (ℕ × Fin 2) :=
      Finset.range ((piece Pr p R Nprev (j + 2)).th.L + 1) ×ˢ Finset.univ with hs
    set mode : ℕ × Fin 2 → R2 → ℝ := fun lq y ↦
      (piece Pr p R Nprev (j + 2)).th.g lq.1 lq.2 t y *
        Real.sin (Pres2.phase R.X p.N lq.1 lq.2 t y) with hmode_def
    have hFeq : F j = fun y ↦ ∑ lq ∈ s, mode lq y := by
      funext y; simp only [hFdef, Pres2.realTh, hs, Finset.sum_product, hmode_def]
    have hl_of : ∀ lq ∈ s, lq.1 ≤ 2 ^ Mβ := fun lq hlq ↦ by
      have := Finset.mem_range.1 (Finset.mem_product.1 hlq).1; omega
    have hmodes : ∀ lq ∈ s, Differentiable ℝ (mode lq) := fun lq hlq ↦
      (hmode j hj2 lq.1 lq.2 (hl_of lq hlq) 0).1
    obtain ⟨hdiff, hsg⟩ := siteGrad_finset_sum s mode hmodes
    rw [hFeq]
    refine ⟨hdiff, ?_⟩
    rw [hsg]
    refine (norm_sum_le _ _).trans ?_
    have hcard : (s.card : ℝ) ≤ (2 ^ Mβ + 1) * 2 := by
      rw [hs, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
      have : (piece Pr p R Nprev (j + 2)).th.L + 1 ≤ 2 ^ Mβ + 1 := by omega
      exact_mod_cast Nat.mul_le_mul_right 2 this
    calc ∑ lq ∈ s, ‖siteGrad (mode lq)‖ ≤ ∑ lq ∈ s, 2 * Tb := Finset.sum_le_sum fun lq hlq ↦ by
            refine (norm_siteGrad_le _).trans ?_
            have h0' := (hmode j hj2 lq.1 lq.2 (hl_of lq hlq) 0).2
            have h1' := (hmode j hj2 lq.1 lq.2 (hl_of lq hlq) 1).2
            simp only [hmode_def] at h0' h1' ⊢
            linarith
      _ = s.card * (2 * Tb) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ Mβ + 1) * 2 * (2 * Tb) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (2 ^ Mβ + 1) * 2 * 2 * Tb := by ring
  have htot : ‖siteGrad (thetaLayer Pr p R Nprev t) +
      R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t‖
      ≤ Kβ * Tb := by
    rw [hlayer]
    obtain ⟨hdS, hsgS⟩ := siteGrad_finset_sum (Finset.range (p.M - 1)) F
        (fun j hj ↦ (hFj j hj).1)
    rw [siteGrad_add (hmain_d 0) (hdS 0), hmain, hsgS]
    have hcancel : -(R.Theta (ramp Pr B Nprev) p.thetaSeed t) • R.xi p.N t
        + ∑ j ∈ Finset.range (p.M - 1),
          siteGrad (F j) + R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t
        = ∑ j ∈ Finset.range (p.M - 1), siteGrad (F j) := by norm_num
    rw [hcancel]
    refine (norm_sum_le _ _).trans ?_
    have hcount : ((Finset.range (p.M - 1)).card : ℝ) ≤ Mβ + 1 := by
      rw [Finset.card_range]
      have : p.M - 1 ≤ Mβ + 1 := by omega
      exact_mod_cast this
    calc ∑ j ∈ Finset.range (p.M - 1), ‖siteGrad (F j)‖
        ≤ ∑ j ∈ Finset.range (p.M - 1), ((2 : ℝ) ^ Mβ + 1) * 2 * 2 * Tb :=
          Finset.sum_le_sum fun j hj ↦ (hFj j hj).2
      _ = (Finset.range (p.M - 1)).card * (((2 : ℝ) ^ Mβ + 1) * 2 * 2 * Tb) := by norm_num
      _ ≤ (Mβ + 1) * (((2 : ℝ) ^ Mβ + 1) * 2 * 2 * Tb) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = Kβ * Tb := by rw [hKβ]; ring
  refine htot.trans ?_
  rw [hxi]
  have hN12 : 1 ≤ p.N ^ (1 - 2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_le])
  have hpow : p.N ^ (-(2 * p.β)) * p.N = p.N ^ (1 - 2 * p.β) := by
    rw [show (1 : ℝ) - 2 * p.β = -(2 * p.β) + 1 by ring, Real.rpow_add hNpos, Real.rpow_one]
  have h1 : 1 + p.N ^ (-(2 * p.β)) * (p.N * 2 ^ Mβ * ξn) ≤
      (2 + 2 ^ Mβ) * ξn * p.N ^ (1 - 2 * p.β) := by
    have hrw : p.N ^ (-(2 * p.β)) * (p.N * 2 ^ Mβ * ξn) = 2 ^ Mβ * ξn * p.N ^ (1 - 2 * p.β) := by
      rw [← hpow]; ring
    rw [hrw]
    have h2 : (1 : ℝ) ≤ 2 * ξn * p.N ^ (1 - 2 * p.β) :=
      calc (1 : ℝ) ≤ 2 * ξn * 1 := by linarith
        _ ≤ 2 * ξn * p.N ^ (1 - 2 * p.β) := mul_le_mul_of_nonneg_left hN12 (by linarith)
    have h3 : 0 ≤ 2 ^ Mβ * ξn * p.N ^ (1 - 2 * p.β) := by positivity
    nlinarith [h2, h3]
  have hLC : Real.log p.N ^ Csum ≤ Real.log p.N ^ C' :=
    Real.rpow_le_rpow_of_exponent_le hlog (by rw [hC']; linarith)
  have hcoef : Kβ * Csum * (2 + (2 : ℝ) ^ Mβ) * Real.log p.N ^ Csum ≤ C' * Real.log p.N ^ C' :=
    mul_le_mul (by rw [hC']; linarith) hLC (Real.rpow_nonneg hlog0 _) hC'0
  calc Kβ * Tb = Kβ * (Csum * Real.log p.N ^ Csum * GT *
        (1 + p.N ^ (-(2 * p.β)) * (p.N * 2 ^ Mβ * ξn))) := by
        rfl
    _ ≤ Kβ * (Csum * Real.log p.N ^ Csum * GT * ((2 + 2 ^ Mβ) * ξn * p.N ^ (1 - 2 * p.β))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1
          (mul_nonneg (mul_nonneg hCsum0 (Real.rpow_nonneg hlog0 _)) hGT0)) hKβ0
    _ = (Kβ * Csum * (2 + 2 ^ Mβ) * Real.log p.N ^ Csum) *
        (GT * ξn * p.N ^ (1 - 2 * p.β)) := by ring
    _ ≤ (C' * Real.log p.N ^ C') * (GT * ξn * p.N ^ (1 - 2 * p.β)) :=
        mul_le_mul_of_nonneg_right hcoef
          (mul_nonneg (mul_nonneg hGT0 hξn0) (Real.rpow_nonneg hNpos.le _))
    _ = C' * Real.log p.N ^ C' * p.N ^ (-(2 * p.β)) * (GT * (p.N * ξn)) := by rw [← hpow]; ring

/-- Proposition 4.9(iv), the gradient at the site. Above a threshold, the temperature gradient of
the layer at the origin is `-Θ ξ` up to `N ^ (-β) growth θ_seed |ξ|`, a relative error
`N ^ (-β)`. -/
theorem siteGrad_thetaLayer_approx (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        ‖siteGrad (thetaLayer Pr p R Nprev t) +
            R.Theta (ramp Pr B Nprev) p.thetaSeed t • R.xi p.N t‖ ≤
          p.N ^ (-p.β) * (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  obtain ⟨N1, C, -, hgrad⟩ := norm_siteGrad_thetaLayer_add_le Pr β Cg
  obtain ⟨N0, hN0⟩ := polylog_absorb C C β hβ
  refine ⟨max N1 N0, fun p hpβ hpN κ B R K Nprev hG hH hA t ht ↦ ?_⟩
  have hNpos : 0 < p.N := Real.exp_pos _
  have hX : 0 ≤ R.growth t * p.thetaSeed * ‖R.xi p.N t‖ :=
    mul_nonneg (mul_nonneg (hA t ht).1 (Real.rpow_pos_of_pos hNpos _).le) (norm_nonneg _)
  have habs : C * Real.log p.N ^ C ≤ p.N ^ p.β := by
    rw [hpβ]; exact hN0 p.N ((le_max_right _ _).trans hpN)
  refine (hgrad p hpβ ((le_max_left _ _).trans hpN) R K Nprev hG hH hA t ht).trans ?_
  calc C * Real.log p.N ^ C * p.N ^ (-(2 * p.β)) * (R.growth t * p.thetaSeed * ‖R.xi p.N t‖)
      ≤ p.N ^ p.β * p.N ^ (-(2 * p.β)) * (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg hNpos.le _)) hX
    _ = p.N ^ (-p.β) * (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by
        rw [← Real.rpow_add hNpos]; ring_nf

/-- An even function has zero gradient at the origin. -/
private theorem siteGrad_eq_zero_of_even (g : R2 → ℝ) (hg : ∀ x, g (-x) = g x) :
    siteGrad g = 0 := by
  have hL : fderiv ℝ g 0 = 0 := by
    by_cases hd : DifferentiableAt ℝ g 0
    · have h1 : HasFDerivAt g (fderiv ℝ g 0) 0 := hd.hasFDerivAt
      have h1' : HasFDerivAt g (fderiv ℝ g 0) (-0) := by rw [neg_zero]; exact h1
      have h2 : HasFDerivAt (fun x ↦ g (-x))
          ((fderiv ℝ g 0).comp (-ContinuousLinearMap.id ℝ R2)) 0 :=
        h1'.comp (0 : R2) (hasFDerivAt_id (0 : R2)).neg
      have hfun : (fun x ↦ g (-x)) = g := funext hg
      rw [hfun] at h2
      have heq := h1.unique h2
      ext v
      have := congrArg (fun T : R2 →L[ℝ] ℝ ↦ T v) heq
      simp only [ContinuousLinearMap.comp_apply, neg_apply,
        ContinuousLinearMap.id_apply, map_neg] at this
      simp only [zero_apply]
      linarith
    · exact fderiv_zero_of_not_differentiableAt hd
  simp [siteGrad, pd, hL]

/-- Above a threshold, the vorticity of the layer has zero gradient at the origin, since it is
even. -/
theorem siteGrad_omegaLayer_eq_zero (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      ∀ t ∈ Icc B.tIn B.τ, siteGrad (omegaLayer Pr p R Nprev t) = 0 := by
  refine ⟨0, ?_⟩
  intro p _ _ κ B R K Nprev _ hH t ht
  apply siteGrad_eq_zero_of_even
  intro x
  have hpar := (layer_pieces_parity Pr p R K Nprev hH t ht).1
  have hpieces : omegaPieces Pr p R Nprev t (-x) = omegaPieces Pr p R Nprev t x := by
    unfold omegaPieces
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp [piece, pieceFam, Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
    · exact (hpar j hpos).2.1 x
  unfold omegaLayer
  rw [hpieces, Pr.hχc.even]

/-- Proposition 4.9(iv), the shear at the site. Above a threshold, the velocity gradient of the
layer at the origin is `-Ω shear(ξ)` up to
`C (log N) ^ C |Ω| (N ^ (-1 + 2β) + N ^ (-4β)) + σ N ^ (-β/2)`. -/
theorem fderiv_uLayer_approx (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → PotentialTheoryR2 →
      ∀ t ∈ Icc B.tIn B.τ,
        ‖fderiv ℝ (uLayer Pr p R Nprev t) 0 +
            R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t • shearCLM (R.xi p.N t)‖ ≤
          C * Real.log p.N ^ C * |R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t| *
              (p.N ^ (-1 + 2 * p.β) + p.N ^ (-(4 * p.β))) +
            B.sigma κ * p.N ^ (-(p.β / 2)) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, 0, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  by_cases hPT : PotentialTheoryR2
  swap
  · exact ⟨0, 0, fun p _ _ κ B R K Nprev _ _ _ hP ↦ absurd hP hPT⟩
  obtain ⟨N1, C, hC0, hshear⟩ := norm_fderiv_uLayer_add_le Pr β Cg
  obtain ⟨N0, hN0⟩ := polylog_absorb (2 * C) C (β / 2) (by linarith)
  refine ⟨max N1 N0, 0, fun p hpβ hpN κ B R K Nprev hG hH hA _ t ht ↦ ?_⟩
  have hNpos : 0 < p.N := Real.exp_pos _
  have hlog0 : 0 ≤ Real.log p.N :=
    Real.log_nonneg ((Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge)
  set GT : ℝ := R.growth t * p.thetaSeed with hGT
  have hGTle : GT ≤ 2 * p.N ^ (-1 + p.β) := by rw [hGT]; exact (hA t ht).2
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  obtain ⟨hk0, -, -⟩ := hG.kappa
  obtain ⟨hA1, -⟩ := hG.Aflat
  have hs0σ : Real.sqrt (κ / B.Aflat) ≤ B.sigma κ := by
    unfold Background.sigma
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ (by linarith only [hA1])]
    have h11 : (1 : ℝ) ≤ B.Aflat * B.Aflat := one_le_mul_of_one_le_of_one_le hA1 hA1
    calc κ = κ * 1 := by ring
      _ ≤ κ * (B.Aflat * B.Aflat) := mul_le_mul_of_nonneg_left h11 hk0.le
      _ = κ * B.Aflat * B.Aflat := by ring
  have hνGT : B.nu κ p.N * GT ≤ 2 * B.sigma κ * p.N ^ p.β := by
    have h1 : B.nu κ p.N * GT ≤ p.N * Real.sqrt (κ / B.Aflat) * (2 * p.N ^ (-1 + p.β)) :=
      mul_le_mul_of_nonneg_left hGTle hnu
    have h2 : p.N * p.N ^ (-1 + p.β) = p.N ^ p.β := by
      conv_lhs => rw [show p.N * p.N ^ (-1 + p.β) =
          p.N ^ (1 : ℝ) * p.N ^ (-1 + p.β) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hNpos]; ring_nf
    calc B.nu κ p.N * GT ≤ p.N * Real.sqrt (κ / B.Aflat) * (2 * p.N ^ (-1 + p.β)) := h1
      _ = 2 * Real.sqrt (κ / B.Aflat) * (p.N * p.N ^ (-1 + p.β)) := by ring
      _ ≤ 2 * B.sigma κ * (p.N * p.N ^ (-1 + p.β)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hs0σ])
            (by rw [h2]; exact Real.rpow_nonneg hNpos.le _)
      _ = 2 * B.sigma κ * p.N ^ p.β := by rw [h2]
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have habs : 2 * C * Real.log p.N ^ C ≤ p.N ^ (p.β / 2) := by
    rw [hpβ]; exact hN0 p.N ((le_max_right _ _).trans hpN)
  have hzero : (0 : ℝ) * Real.log p.N ^ (0 : ℝ) * |R.Omega p.N (ramp Pr B Nprev) p.thetaSeed t| *
      (p.N ^ (-1 + 2 * p.β) + p.N ^ (-(4 * p.β))) = 0 := by ring
  rw [hzero, zero_add]
  refine (hshear p hpβ ((le_max_left _ _).trans hpN) R K Nprev hG hH hA t ht).trans ?_
  have hL0 : 0 ≤ C * Real.log p.N ^ C * p.N ^ (-(2 * p.β)) :=
    mul_nonneg (mul_nonneg hC0 (Real.rpow_nonneg hlog0 _)) (Real.rpow_nonneg hNpos.le _)
  calc C * Real.log p.N ^ C * p.N ^ (-(2 * p.β)) * (B.nu κ p.N * GT)
      ≤ C * Real.log p.N ^ C * p.N ^ (-(2 * p.β)) * (2 * B.sigma κ * p.N ^ p.β) :=
        mul_le_mul_of_nonneg_left hνGT hL0
    _ = 2 * C * Real.log p.N ^ C * (B.sigma κ * (p.N ^ (-(2 * p.β)) * p.N ^ p.β)) := by ring
    _ ≤ p.N ^ (p.β / 2) * (B.sigma κ * (p.N ^ (-(2 * p.β)) * p.N ^ p.β)) :=
        mul_le_mul_of_nonneg_right habs (mul_nonneg hσ0 (by positivity))
    _ = B.sigma κ * p.N ^ (-(p.β / 2)) := by
        rw [← Real.rpow_add hNpos, mul_left_comm, ← Real.rpow_add hNpos]; ring_nf

/-- Under `HabSel` the vorticity amplitude of the layer vanishes at the landing time, `Ω(T) = 0`. -/
private theorem omega_eq_zero_of_habSel (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B)
    (Nprev tv T : ℝ)
    (hsel : HabSel R tv T) :
    R.Omega p.N (ramp Pr B Nprev) p.thetaSeed T = 0 := by
  simp [RecipeKin.Omega, hsel.parks]

/-- When the ramp is over before `T` and `ReadsOffLambda` holds, the temperature amplitude at the
landing time is exactly `θ_park`, and the gradient size `Agrad` is `gammaHat ψ₀⁻¹ N ^ β`. -/
private theorem theta_eq_park_and_agrad_eq (Pr : Profiles) (p : LayerParams) (R : RecipeKin κ M B)
    (Nprev T : ℝ) (hN : 0 < Nprev) (hψ : 0 < p.psi0) (hramp : B.tIn + Nprev⁻¹ ≤ T)
    (hΛ : ReadsOffLambda p R T) :
    R.Theta (ramp Pr B Nprev) p.thetaSeed T = p.thetaPark ∧
      R.Agrad p.N (ramp Pr B Nprev) p.thetaSeed T = gammaHat p R T * p.psi0⁻¹ * p.N ^ p.β := by
  have hNpos : 0 < p.N := Real.exp_pos _
  have hmb : (p.m0 : ℝ) + p.β ≠ 0 := by have := p.β_pos; positivity
  have hexp : p.N ^ ((p.m0 : ℝ) + p.β) = Real.exp p.Λ := by
    unfold LayerParams.N
    rw [← Real.exp_mul, div_mul_cancel₀ _ hmb]
  have hpark : p.thetaSeed * R.growth T = p.thetaPark := by
    rw [← hΛ, ← hexp, thetaSeed_eq, mul_assoc, ← Real.rpow_add hNpos, neg_add_cancel,
        Real.rpow_zero,
      mul_one]
  have hw : ramp Pr B Nprev T = 1 := (ramp_flat Pr B Nprev hN T).2 hramp
  have hTh : R.Theta (ramp Pr B Nprev) p.thetaSeed T = p.thetaPark := by
    unfold RecipeKin.Theta; rw [hw, one_mul, hpark]
  refine ⟨hTh, ?_⟩
  have hparkpos : 0 < p.thetaPark := Real.rpow_pos_of_pos hNpos _
  unfold RecipeKin.Agrad gammaHat
  rw [hTh, abs_of_pos hparkpos]
  unfold LayerParams.thetaPark
  rw [Real.rpow_add hNpos, Real.rpow_neg_one]
  field_simp

/-- `C L ^ C x` is monotone in `C` for `L ≥ 1`, `x ≥ 0`. -/
theorem mul_rpow_mul_le_of_le {C C' L x : ℝ} (hC : C ≤ C') (hC' : 0 ≤ C')
    (hL : 1 ≤ L) (hx : 0 ≤ x) :
    C * L ^ C * x ≤ C' * L ^ C' * x := by
  apply mul_le_mul_of_nonneg_right _ hx
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  rcases le_or_gt 0 C with _ | h
  · exact mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le hL hC) (Real.rpow_nonneg hL0 _) hC'
  · nlinarith [Real.rpow_nonneg hL0 C, Real.rpow_nonneg hL0 C',
        mul_nonneg hC' (Real.rpow_nonneg hL0 C')]

/-- Proposition 4.9, the stage output of one layer. There are a threshold `Nthr` and constants
`Csz`, `Csh` depending only on the profiles, `β` and `Cg` such that every layer with exponent `β`
and `N ≥ Nthr`, on any background and for any `κ` satisfying the gauge, stage, global, amplitude,
selection and landing hypotheses, produces a `StageOutput`: background plus layer solve the forced
equations exactly with a force at most `(M + 2) N ^ (-1/2)`, and the layer has the predicted
gradient, vorticity gradient, shear, parking, size and support. -/
theorem exists_stageOutput (Pr : Profiles) (β Cg : ℝ) :
    ∃ (Nthr : ℝ) (Csz : ℕ → ℝ) (Csh : ℝ), ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev tv T : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → S4GlobalHyp B p K → AmpBound p R →
      PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 3) → HabSel R tv T →
      ReadsOffLambda p R T →
      Nprev⁻¹ ≤ 2 / B.sigma κ → B.tIn + Nprev⁻¹ ≤ T →
      StageOutput Pr p B R Nprev tv T Csz Csh := by
  obtain ⟨N1, h1⟩ := add_layer_solves Pr β Cg
  obtain ⟨N2, h2⟩ := cnorm_layer_force_le Pr β Cg
  obtain ⟨N3, h3⟩ := cnorm_thetaLayer_le Pr β Cg
  obtain ⟨N4, h4⟩ := cnorm_omegaLayer_le Pr β Cg
  obtain ⟨N5, h5⟩ := siteGrad_thetaLayer_approx Pr β Cg
  obtain ⟨N6, h6⟩ := siteGrad_omegaLayer_eq_zero Pr β Cg
  obtain ⟨N7, C7, h7⟩ := fderiv_uLayer_approx Pr β Cg
  obtain ⟨N8, h8⟩ := corrector_meanZero Pr β Cg
  obtain ⟨N9, h9⟩ := uLayer_decay Pr β Cg
  choose Cth hCth using h3
  choose Com hCom using h4
  refine ⟨max (max (max (max N1 N2) (max N3 N4)) (max (max N5 N6) (max N7 N8))) N9,
    fun k ↦ max (max (Cth k) (Com k)) 0, C7, ?_⟩
  intro p hpβ hpN κ B R K Nprev tv T hG hH hGl hA hPT hramp3 hsel hΛ hNσ hramp
  simp only [max_le_iff] at hpN
  obtain ⟨⟨⟨⟨hN1, hN2⟩, hN3, hN4⟩, ⟨hN5, hN6⟩, hN7, hN8⟩, hN9⟩ := hpN
  have hNpos : 0 < p.N := Real.exp_pos _
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hpark : 0 ≤ p.thetaPark := (Real.rpow_pos_of_pos hNpos _).le
  have hnu : 0 ≤ B.nu κ p.N := B.nu_nonneg κ hNpos.le
  have hNprev : 0 < Nprev := by linarith [hG.Nprev.1]
  have hzeroTh : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
      thetaLayer Pr p R Nprev t x = 0 := by
    intro t ht x hx
    obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht
    unfold thetaLayer
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp [piece, pieceFam, Pres2.realTh, Pres2.zero, Analysis.Pres.zero]
    · unfold Pres2.realTh
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      have hx' : x ∉ tsupport ((piece Pr p R Nprev j).th.g l q t) := fun h ↦
        hx (Metric.ball_subset_closedBall (hball ((hsp j hpos l q).1 h)))
      rw [image_eq_zero_of_notMem_tsupport hx', zero_mul]
  have hzeroOm : ∀ t ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
      omegaPieces Pr p R Nprev t x = 0 := by
    intro t ht x hx
    obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht
    unfold omegaPieces
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp [piece, pieceFam, Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
    · unfold Pres2.realOm
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      have hx' : x ∉ tsupport ((piece Pr p R Nprev j).om.g l q t) := fun h ↦
        hx (Metric.ball_subset_closedBall (hball ((hsp j hpos l q).2.1 h)))
      rw [image_eq_zero_of_notMem_tsupport hx', zero_mul]
  exact {
    solves := fun FoldTh FoldOm hold ↦ h1 p hpβ hN1 R K Nprev FoldTh FoldOm hG hH hPT hold
    force := h2 p hpβ hN2 R K Nprev hG hH hGl hA hPT hramp3 hNσ
    size_th := fun k t ht ↦ (hCth k p hpβ hN3 R K Nprev hG hH hA t ht).trans
      (ENNReal.ofReal_le_ofReal (by
        rw [mul_assoc (Cth k * _), mul_assoc (max _ _ * _)]
        exact mul_rpow_mul_le_of_le ((le_max_left _ _).trans (le_max_left _ _))
            (le_max_right _ _) hlog
          (mul_nonneg hpark (Real.rpow_nonneg hNpos.le _))))
    size_om := fun k t ht ↦ (hCom k p hpβ hN4 R K Nprev hG hH hA t ht).trans
      (ENNReal.ofReal_le_ofReal (by
        rw [mul_assoc (Com k * _), mul_assoc (Com k * _), mul_assoc (max _ _ * _),
            mul_assoc (max _ _ * _)]
        exact mul_rpow_mul_le_of_le ((le_max_right _ _).trans (le_max_left _ _))
            (le_max_right _ _) hlog
          (mul_nonneg (mul_nonneg hnu hpark) (Real.rpow_nonneg hNpos.le _))))
    site_grad := h5 p hpβ hN5 R K Nprev hG hH hA
    site_vort := h6 p hpβ hN6 R K Nprev hG hH
    site_shear := h7 p hpβ hN7 R K Nprev hG hH hA hPT
    parks := omega_eq_zero_of_habSel Pr p R Nprev tv T hsel
    parked_amp := (theta_eq_park_and_agrad_eq Pr p R Nprev T hNprev hG.psi0_pos hramp hΛ).1
    supp_th := fun t ht ↦ tsupport_subset_of_eq_zero_off Metric.isClosed_closedBall (hzeroTh t ht)
    supp_om :=
      fun t ht ↦ tsupport_subset_of_eq_zero_off
        (Metric.isClosed_closedBall.union (isClosed_tsupport _))
      (fun x hx ↦ by
        rw [Set.mem_union, not_or] at hx
        unfold omegaLayer
        rw [hzeroOm t ht x hx.1, image_eq_zero_of_notMem_tsupport hx.2, mul_zero, add_zero])
    meanZero := h8 p hpβ hN8 R K Nprev hG hH
    decay := h9 p hpβ hN9 R K Nprev hG hH hPT }

end Layer
end BoussinesqBlowup
