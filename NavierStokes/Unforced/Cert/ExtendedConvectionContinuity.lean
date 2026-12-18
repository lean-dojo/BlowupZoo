/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.ConvectionContinuity
public import NavierStokes.Unforced.Cert.ExtendedNodes
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic
public import PDE.Analysis.Scalar.Inequalities
public import PDE.Analysis.Scalar.Powers
public import PDE.Analysis.Topology.Continuity

/-!
# The convection operator of an extended certificate depends continuously on the parameter

To choose a parameter at which the extra forces cancel, the operators of the linear problem must
depend continuously on the parameter. `Breakdown.Cert.extendedConvectionContinuityHolds_of` shows,
if `ExtendedConvectionHolds` holds, that for every extended certificate the map
`q ↦ convection d.toCertificateData q` is continuous on the parameter set, in the operator norm. The
proof makes the profiles at nearby parameters close with the weight `(1 + |y|)^(-3/2)`, which is in
`L³`. `NavierStokes.Unforced.Cert.ExtendedMain` uses it.

## Motivation

The fixed point of an extended certificate is found for each parameter, and then a parameter
is chosen at which the extra forces cancel. That last step needs the solution to depend
continuously on the parameter, and so the operators of the linear problem must. This module
proves that the convection operator is continuous in the parameter, in the operator norm. It
serves the fixed point argument that leads from an extended certificate to a weak profile
(question `unforced`); the chains certificate and cell reach it.

## The idea

The profile is continuously differentiable in the parameter, the time and the space variable
together, and it decays with a constant that does not depend on the parameter. On a period
times a large ball, the profile and its gradient are uniformly continuous in the parameter.
Outside the ball the decay makes both profiles small. So for `q` near `p` one has
`|W_q - W_p| ≤ η` and `|∇W_q - ∇W_p| ≤ η (1 + |y|)^(-3/2)` everywhere. The weight
`(1 + |y|)^(-3/2)` is in `L³`, so the inequality of Hölder with the velocity in `L⁶` bounds
the difference of the slice convections by a constant times `η ‖h‖`. The solenoidal
projection and the integration in time keep this bound.

## Main results

* **all** `Breakdown.Cert.extendedConvectionContinuityHolds_of`: from
  `ExtendedConvectionHolds`, the proposition `ExtendedConvectionContinuityHolds`: for every
  extended certificate the map `q ↦ convection d.toCertificateData q` is continuous on
  `d.params`.
* **all** `Breakdown.Cert.Internal.ExtendedConvectionContinuity.convection_close`: for `p` in
  `d.params` and `ε > 0` there is `δ > 0` such that the operators at `q` and `p` differ by
  less than `ε` in norm for all `q` in `d.params` at distance less than `δ` from `p`.
* **all** `Breakdown.Cert.Internal.ExtendedConvectionContinuity.eventually_close`: for `p` in
  `d.params` and `η > 0`, all `q` in `d.params` near `p` satisfy `|W_q - W_p| ≤ η` and
  `|∇W_q - ∇W_p| ≤ η (1 + |y|)^(-3/2)` on a period.
* **all** `Breakdown.Cert.Internal.ExtendedConvectionContinuity.op_bound`: if the profiles at
  `q` and `p` are close in this sense with `η ≥ 0`, the operators differ by at most `η` times
  an explicit constant.
* **all** `Breakdown.Cert.Internal.ExtendedConvectionContinuity.norm_sub_apply_le`: the same
  bound applied to one perturbation `u`, with separate constants `A` and `B` for the profile
  and for its gradient.
* **all** `Breakdown.Cert.Internal.ExtendedConvectionContinuity.joint_continuous`: the pair
  of the profile and its gradient is continuous in `(q, σ, y)`.

And 6 further lemmas.

## Relations

The module follows `NavierStokes.Unforced.Cert.ConvectionContinuity` and uses its weight
`(1 + |y|)^(-3/2)` and its slice bounds. The proposition
`Breakdown.Cert.ExtendedConvectionContinuityHolds` is stated in
`NavierStokes.Unforced.Cert.ExtendedNodes`. The theorem is a node of
`Breakdown.extended_certificate_orbit_proved`, where it enters the continuity of the
multiplier in the parameter.

## What stays open

Nothing beyond the proposition in the hypothesis, which another module proves. Continuity is
shown on the parameter set of the certificate, without a modulus.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal NNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.ExtendedConvectionContinuity

open Internal.Convection Internal.ConvectionContinuity

theorem profile_eq {k : ℕ} (d : ExtendedCertificateData k) :
    d.toCertificateData.profile = d.profile := rfl

theorem square_le_tailWeight {D : ℝ} (hD : 0 ≤ D) (y : Space) :
    D / (1 + ‖y‖) ^ 2 ≤ D * tailWeight y := by
  have hpos : 0 < 1 + ‖y‖ := by positivity
  have h1 : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have e : D / (1 + ‖y‖) ^ 2 = D * (1 + ‖y‖) ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg hpos.le, Real.rpow_two, div_eq_mul_inv]
  rw [e, tailWeight]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)) hD

theorem second_part_first_order {W : Space → Space} (hW : ContDiff ℝ 1 W) {B : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ y, ‖fderiv ℝ W y‖ ≤ B * tailWeight y) (h : X) :
    MemLp (fun y => fderiv ℝ W y ((velocity h : Space → Space) y)) 2 volume ∧
      eLpNorm (fun y => fderiv ℝ W y ((velocity h : Space → Space) y)) 2 volume ≤
        ENNReal.ofReal (B * tailCube * ‖(velocity : X →L[ℝ] L6R)‖ * ‖h‖) := by
  have hcf : Continuous (fderiv ℝ W) := hW.continuous_fderiv (by norm_num)
  have hf : AEStronglyMeasurable (fderiv ℝ W) volume := hcf.aestronglyMeasurable
  have hg : AEStronglyMeasurable (velocity h : Space → Space) volume := Lp.aestronglyMeasurable _
  have hH : eLpNorm (fun y => fderiv ℝ W y ((velocity h : Space → Space) y)) 2 volume ≤
      ((1 : ℝ≥0) : ℝ≥0∞) * eLpNorm (fderiv ℝ W) 3 volume *
        eLpNorm (velocity h : Space → Space) 6 volume := by
    have := holderTriple_three_six_two
    exact eLpNorm_le_eLpNorm_mul_eLpNorm (fun (L : Space →L[ℝ] Space) x => L x) 1
      isBoundedBilinearMap_apply.continuous hf hg
      (ae_of_all _ fun y => by rw [one_mul]; exact ContinuousLinearMap.le_opNNNorm _ _)
  have hw : eLpNorm (fderiv ℝ W) 3 volume ≤ ENNReal.ofReal B * eLpNorm tailWeight 3 volume := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf (ae_of_all _ fun y => ?_) 3
    rw [Real.norm_eq_abs, abs_of_pos (tailWeight_pos y)]
    exact h1 y
  have hwc : eLpNorm tailWeight 3 volume = ENNReal.ofReal tailCube :=
    (ENNReal.ofReal_toReal tailWeight_memLp.eLpNorm_lt_top.ne).symm
  have hv : eLpNorm (velocity h : Space → Space) 6 volume ≤
      ENNReal.ofReal (‖(velocity : X →L[ℝ] L6R)‖ * ‖h‖) := by
    rw [← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.le_opNorm _ _)
  have hwc0 := tailCube_nonneg
  have hbound : eLpNorm (fun y => fderiv ℝ W y ((velocity h : Space → Space) y)) 2 volume ≤
      ENNReal.ofReal (B * tailCube * ‖(velocity : X →L[ℝ] L6R)‖ * ‖h‖) := by
    refine hH.trans ?_
    rw [ENNReal.coe_one, one_mul]
    calc eLpNorm (fderiv ℝ W) 3 volume * eLpNorm (velocity h : Space → Space) 6 volume
        ≤ (ENNReal.ofReal B * ENNReal.ofReal tailCube) *
            ENNReal.ofReal (‖(velocity : X →L[ℝ] L6R)‖ * ‖h‖) := by
          rw [← hwc]
          exact mul_le_mul' hw hv
      _ = ENNReal.ofReal (B * tailCube * ‖(velocity : X →L[ℝ] L6R)‖ * ‖h‖) := by
          rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul (mul_nonneg hB hwc0), mul_assoc _ ‖_‖]
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (hbound.trans_lt ENNReal.ofReal_lt_top), hbound⟩

theorem slice_bound_first_order {W : Space → Space} (hW : ContDiff ℝ 1 W) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (h0 : ∀ y, ‖W y‖ ≤ A) (h1 : ∀ y, ‖fderiv ℝ W y‖ ≤ B * tailWeight y) (h : X) :
    MemLp (sliceConvection W h) 2 volume ∧
      eLpNorm (sliceConvection W h) 2 volume ≤
        ENNReal.ofReal ((3 * A + B * tailCube * ‖(velocity : X →L[ℝ] L6R)‖) * ‖h‖) := by
  set t : Fin 3 → Space → Space := fun j y => (W y) j • (partialX j h : Space → Space) y with ht
  have hsum : (fun y => ∑ j : Fin 3, t j y) = ∑ j : Fin 3, t j := by
    funext y
    simp [Finset.sum_apply]
  have heq : sliceConvection W h = (∑ j : Fin 3, t j) +
      fun y => fderiv ℝ W y ((velocity h : Space → Space) y) := by
    rw [← hsum]
    rfl
  have hc : Continuous W := hW.continuous
  have h1m : MemLp (∑ j : Fin 3, t j) 2 volume :=
    memLp_finsetSum' _ fun j _ => (first_part hc hA h0 h j).1
  have h1b : eLpNorm (∑ j : Fin 3, t j) 2 volume ≤ ENNReal.ofReal (3 * (A * ‖h‖)) := by
    refine (eLpNorm_sum_le (by norm_num)).trans ?_
    calc ∑ j : Fin 3, eLpNorm (t j) 2 volume ≤ ∑ _j : Fin 3, ENNReal.ofReal (A * ‖h‖) :=
          Finset.sum_le_sum fun j _ => (first_part hc hA h0 h j).2
      _ = ENNReal.ofReal (3 * (A * ‖h‖)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
          norm_num
  have h2 := second_part_first_order hW hB h1 h
  rw [heq]
  refine ⟨h1m.add h2.1, ?_⟩
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  refine (add_le_add h1b h2.2).trans ?_
  have hwc0 := tailCube_nonneg
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

theorem slice_memLp {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d)
    {q : Fin k → ℝ} (hq : q ∈ d.params) (σ : ℝ) (h : X) :
    MemLp (sliceConvection (d.profile q σ) h) 2 volume := by
  have hD := decay_nonneg hd hq
  refine (slice_bound_first_order (profile_slice_contDiff hd q σ) hD hD (fun y => ?_) (fun y => ?_) h).1
  · refine (hd.profile_decay q hq σ y).1.trans ?_
    exact div_le_self hD (by linarith [norm_nonneg y])
  · exact (hd.profile_decay q hq σ y).2.1.trans (square_le_tailWeight hD y)

theorem convection_spec (h : ExtendedConvectionHolds) {k : ℕ} {d : ExtendedCertificateData k}
    (hd : IsExtendedCertificate d) {q : Fin k → ℝ} (hq : q ∈ d.params) :
    ConvectionSpec d.toCertificateData q (convection d.toCertificateData q) := by
  have hex := (h d hd q hq).1
  unfold convection
  rw [dite_eq_left hex]
  exact hex.choose_spec

set_option maxHeartbeats 400000 in
/-- The convection operators at two parameters differ on a perturbation `u` by at most a constant
times `‖gradCLM u‖`. If `|W_q - W_p| ≤ A` and `|∇W_q - ∇W_p| ≤ B tailWeight y` on a period, the
constant is `‖solProj‖ (3 A + B tailCube ‖velocity‖)`. The proof compares the two operators at
almost every time through `convection_spec`, writes the difference as the slice convection of
`W_q - W_p`, and applies `slice_bound_first_order` and `norm_solField_le`. -/
theorem norm_sub_apply_le (h : ExtendedConvectionHolds) {k : ℕ} {d : ExtendedCertificateData k}
    (hd : IsExtendedCertificate d) {p q : Fin k → ℝ} (hp : p ∈ d.params) (hq : q ∈ d.params)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : ∀ σ ∈ Set.Ico (0 : ℝ) 1, ∀ y, ‖d.profile q σ y - d.profile p σ y‖ ≤ A)
    (h1 : ∀ σ ∈ Set.Ico (0 : ℝ) 1, ∀ y,
      ‖fderiv ℝ (d.profile q σ) y - fderiv ℝ (d.profile p σ) y‖ ≤ B * tailWeight y)
    (u : XX) :
    ‖convection d.toCertificateData q u - convection d.toCertificateData p u‖ ≤
      ‖solProj‖ * (3 * A + B * tailCube * ‖(velocity : X →L[ℝ] L6R)‖) * ‖gradCLM u‖ := by
  have hK : 0 ≤ 3 * A + B * tailCube * ‖(velocity : X →L[ℝ] L6R)‖ := by
    have := tailCube_nonneg
    positivity
  have hgr : ((gradCLM u : HH) : UnitAddCircle → HBar) =ᵐ[volume]
      fun t => gradPart ((u : UnitAddCircle → XBar) t) :=
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) gradPart u
  have hsub : ((convection d.toCertificateData q u - convection d.toCertificateData p u : HH) :
      UnitAddCircle → HBar) =ᵐ[volume]
      ((convection d.toCertificateData q u : HH) : UnitAddCircle → HBar) -
        ((convection d.toCertificateData p u : HH) : UnitAddCircle → HBar) :=
    Lp.coeFn_sub _ _
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hsub, convection_spec h hd hq u, convection_spec h hd hp u, hgr]
    with t hs hcq hcp hg
  simp only [hs, Pi.sub_apply, hcq, hcp, hg, profile_eq]
  have hσ := circleRep_mem t
  have dq : Differentiable ℝ (d.profile q (circleRep t)) :=
    (profile_slice_contDiff hd q (circleRep t)).differentiable (by norm_num)
  have dp : Differentiable ℝ (d.profile p (circleRep t)) :=
    (profile_slice_contDiff hd p (circleRep t)).differentiable (by norm_num)
  simp only [solField_sub (slice_memLp hd hq _ _) (slice_memLp hd hp _ _),
    ← sliceConvection_sub dq dp]
  have hb := slice_bound_first_order
    ((profile_slice_contDiff hd q (circleRep t)).sub (profile_slice_contDiff hd p (circleRep t))) hA hB
    (fun y => h0 _ hσ y)
    (fun y => by rw [fderiv_fun_sub (dq y) (dp y)]; exact h1 _ hσ y)
    (gradPart ((u : UnitAddCircle → XBar) t))
  refine (norm_solField_le hb.1 (mul_nonneg hK (norm_nonneg _)) hb.2).trans (le_of_eq ?_)
  ring

/-- For an extended certificate `d`, the pair of the profile `d.profile q σ y` and its gradient in
`y` is continuous in `(q, σ, y)`. -/
theorem joint_continuous {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d) :
    Continuous (fun z : (Fin k → ℝ) × (ℝ × Space) =>
      (d.profile z.1 z.2.1 z.2.2, fderiv ℝ (d.profile z.1 z.2.1) z.2.2)) := by
  refine hd.profile_smooth.continuous.prodMk ?_
  have hf : ContDiff ℝ 1 (Function.uncurry
      (fun (z : (Fin k → ℝ) × (ℝ × Space)) (y : Space) => d.profile z.1 z.2.1 y)) :=
    hd.profile_smooth.comp (by fun_prop : ContDiff ℝ 1
      (fun w : ((Fin k → ℝ) × (ℝ × Space)) × Space => (w.1.1, (w.1.2.1, w.2))))
  exact (hf.fderiv (contDiff_snd.comp contDiff_snd) (by norm_num) :
    ContDiff ℝ 0 _).continuous

/-- All `q` in `d.params` near `p` satisfy `|W_q - W_p| ≤ η` and
`|∇W_q - ∇W_p| ≤ η (1 + |y|)^(-3/2)` on a period, with `W_q = d.profile q`. This is for an extended
certificate `d`, `p` in `d.params` and `η > 0`, and the bounds hold for `σ` in `[0, 1)` and every
`y`. -/
theorem eventually_close {k : ℕ} {d : ExtendedCertificateData k} (hd : IsExtendedCertificate d)
    {p : Fin k → ℝ} (hp : p ∈ d.params) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q in 𝓝 p, q ∈ d.params → ∀ σ ∈ Set.Ico (0 : ℝ) 1, ∀ y,
      ‖d.profile q σ y - d.profile p σ y‖ ≤ η ∧
      ‖fderiv ℝ (d.profile q σ) y - fderiv ℝ (d.profile p σ) y‖ ≤ η * tailWeight y := by
  have hD := decay_nonneg hd hp
  set R := (2 * d.decay / η) ^ 2 + 2 * d.decay / η with hR
  have hR0 : 0 ≤ R := by positivity
  set c := η * (1 + R) ^ (-(3 / 2 : ℝ)) with hc
  have hc0 : 0 < c := mul_pos hη (Real.rpow_pos_of_pos (by linarith) _)
  have hcη : c ≤ η := by
    have : (1 + R) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    calc c ≤ η * 1 := mul_le_mul_of_nonneg_left this hη.le
      _ = η := mul_one η
  set Φ := fun z : (Fin k → ℝ) × (ℝ × Space) =>
    (d.profile z.1 z.2.1 z.2.2, fderiv ℝ (d.profile z.1 z.2.1) z.2.2) with hΦ
  have hΦc : Continuous Φ := joint_continuous hd
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hev : ∀ᶠ q in 𝓝 p, ∀ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) R,
      dist (Φ (q, z)) (Φ (p, z)) < c := by
    refine hK.eventually_forall_of_forall_eventually fun z _ => ?_
    have e1 : ∀ᶠ w in 𝓝 (p, z), Φ w ∈ Metric.ball (Φ (p, z)) (c / 2) :=
      (hΦc.tendsto (p, z)).eventually (Metric.ball_mem_nhds _ (by positivity))
    have t2 : Tendsto (fun w : (Fin k → ℝ) × (ℝ × Space) => Φ (p, w.2)) (𝓝 (p, z))
        (𝓝 (Φ (p, z))) :=
      (hΦc.comp (continuous_const.prodMk continuous_snd)).tendsto' _ _ rfl
    have e2 : ∀ᶠ w in 𝓝 (p, z), Φ (p, w.2) ∈ Metric.ball (Φ (p, z)) (c / 2) :=
      t2.eventually (Metric.ball_mem_nhds _ (by positivity))
    filter_upwards [e1, e2] with w h1 h2
    rw [Metric.mem_ball] at h1 h2
    calc dist (Φ (w.1, w.2)) (Φ (p, w.2)) ≤ dist (Φ w) (Φ (p, z)) + dist (Φ (p, w.2)) (Φ (p, z)) :=
          dist_triangle_right _ _ _
      _ < c / 2 + c / 2 := add_lt_add h1 h2
      _ = c := add_halves c
  filter_upwards [hev] with q hq hqb σ hσ y
  by_cases hy : ‖y‖ ≤ R
  · have hz : (σ, y) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) R :=
      ⟨⟨hσ.1, hσ.2.le⟩, mem_closedBall_zero_iff.2 hy⟩
    have hd' := hq (σ, y) hz
    rw [Prod.dist_eq] at hd'
    have d1 : dist (d.profile q σ y) (d.profile p σ y) < c := (le_max_left _ _).trans_lt hd'
    have d2 : dist (fderiv ℝ (d.profile q σ) y) (fderiv ℝ (d.profile p σ) y) < c :=
      (le_max_right _ _).trans_lt hd'
    rw [dist_eq_norm] at d1 d2
    refine ⟨d1.le.trans hcη, d2.le.trans ?_⟩
    refine mul_le_mul_of_nonneg_left ?_ hη.le
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  · have htb := div_one_add_le_and_sq_le hD hη (norm_nonneg y) hR (lt_of_not_ge hy)
    constructor
    · calc ‖d.profile q σ y - d.profile p σ y‖ ≤ ‖d.profile q σ y‖ + ‖d.profile p σ y‖ :=
            norm_sub_le _ _
        _ ≤ d.decay / (1 + ‖y‖) + d.decay / (1 + ‖y‖) :=
            add_le_add (hd.profile_decay q hqb σ y).1 (hd.profile_decay p hp σ y).1
        _ = 2 * d.decay / (1 + ‖y‖) := by ring
        _ ≤ η := htb.1
    · calc ‖fderiv ℝ (d.profile q σ) y - fderiv ℝ (d.profile p σ) y‖
          ≤ ‖fderiv ℝ (d.profile q σ) y‖ + ‖fderiv ℝ (d.profile p σ) y‖ := norm_sub_le _ _
        _ ≤ d.decay / (1 + ‖y‖) ^ 2 + d.decay / (1 + ‖y‖) ^ 2 :=
            add_le_add (hd.profile_decay q hqb σ y).2.1 (hd.profile_decay p hp σ y).2.1
        _ = 2 * d.decay / (1 + ‖y‖) ^ 2 := by ring
        _ ≤ η * tailWeight y := htb.2

/-- If the profiles at `q` and `p` are close on a period, the convection operators are close in the
operator norm. Close means `|W_q - W_p| ≤ η` and `|∇W_q - ∇W_p| ≤ η tailWeight y`, and the operators
then differ by at most `η` times `‖solProj‖ (3 + tailCube ‖velocity‖) ‖gradCLM‖`. The proof is
`norm_sub_apply_le` with `A = B = η`, followed by `‖gradCLM u‖ ≤ ‖gradCLM‖ ‖u‖`. -/
theorem op_bound (h : ExtendedConvectionHolds) {k : ℕ} {d : ExtendedCertificateData k}
    (hd : IsExtendedCertificate d) {p q : Fin k → ℝ} (hp : p ∈ d.params) (hq : q ∈ d.params)
    {η : ℝ} (hη : 0 ≤ η)
    (hclose : ∀ σ ∈ Set.Ico (0 : ℝ) 1, ∀ y,
      ‖d.profile q σ y - d.profile p σ y‖ ≤ η ∧
      ‖fderiv ℝ (d.profile q σ) y - fderiv ℝ (d.profile p σ) y‖ ≤ η * tailWeight y) :
    ‖convection d.toCertificateData q - convection d.toCertificateData p‖ ≤
      η * (‖solProj‖ * (3 + tailCube * ‖(velocity : X →L[ℝ] L6R)‖) *
        ‖(gradCLM : XX →L[ℝ] HH)‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hη constant_nonneg) fun u => ?_
  have hc : 0 ≤ ‖solProj‖ * (3 * η + η * tailCube * ‖(velocity : X →L[ℝ] L6R)‖) :=
    mul_nonneg (norm_nonneg _) (add_nonneg (mul_nonneg (by norm_num) hη)
      (mul_nonneg (mul_nonneg hη tailCube_nonneg) (norm_nonneg _)))
  calc ‖(convection d.toCertificateData q - convection d.toCertificateData p) u‖ =
        ‖convection d.toCertificateData q u - convection d.toCertificateData p u‖ :=
        congrArg norm (_root_.sub_apply _ _ _)
    _ ≤ ‖solProj‖ * (3 * η + η * tailCube * ‖(velocity : X →L[ℝ] L6R)‖) * ‖gradCLM u‖ :=
        norm_sub_apply_le h hd hp hq hη hη (fun σ hσ y => (hclose σ hσ y).1)
          (fun σ hσ y => (hclose σ hσ y).2) u
    _ ≤ ‖solProj‖ * (3 * η + η * tailCube * ‖(velocity : X →L[ℝ] L6R)‖) * (‖gradCLM‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (gradCLM.le_opNorm u) hc
    _ = η * (‖solProj‖ * (3 + tailCube * ‖(velocity : X →L[ℝ] L6R)‖) *
          ‖(gradCLM : XX →L[ℝ] HH)‖) * ‖u‖ := by ring

/-- The convection operator is continuous at each parameter of the certificate, in the form with `ε`
and `δ`. For a parameter `p` and `ε > 0` there is `δ > 0` such that the operators at `q` and `p`
differ by less than `ε` in norm for all parameters `q` with `dist q p < δ`. The proof takes
`η = ε / (2 (C + 1))` for the constant `C` of `op_bound`, gets the closeness of the profiles from
`eventually_close`, and applies `op_bound`. -/
theorem convection_close (h : ExtendedConvectionHolds) {k : ℕ} {d : ExtendedCertificateData k}
    (hd : IsExtendedCertificate d) {p : Fin k → ℝ} (hp : p ∈ d.params) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q ∈ d.params, dist q p < δ →
      ‖convection d.toCertificateData q - convection d.toCertificateData p‖ < ε :=
  (Metric.eventually_nhds_iff.1 (eventually_close hd hp
      (div_pos hε (mul_pos two_pos (by linarith [constant_nonneg])) :
        0 < ε / (2 * (‖solProj‖ * (3 + tailCube * ‖(velocity : X →L[ℝ] L6R)‖) *
          ‖(gradCLM : XX →L[ℝ] HH)‖ + 1))))).imp fun _ hδ =>
    ⟨hδ.1, fun _ hq hqp => (op_bound h hd hp hq (div_pos hε (mul_pos two_pos
      (by linarith [constant_nonneg]))).le (hδ.2 hqp hq)).trans_lt
        (div_two_mul_add_one_mul_lt constant_nonneg hε)⟩

end Internal.ExtendedConvectionContinuity

open Internal.ExtendedConvectionContinuity

/-- If `ExtendedConvectionHolds` holds, the convection operator of an extended certificate is
continuous in the parameter. This is `ExtendedConvectionContinuityHolds`: the map
`q ↦ convection d.toCertificateData q` is continuous on the parameter set, in the operator norm. The
proof is the criterion `continuousOn_of_eps_delta_norm_sub` of PDEAtlas applied to
`convection_close`. -/
theorem extendedConvectionContinuityHolds_of (h : ExtendedConvectionHolds) :
    ExtendedConvectionContinuityHolds :=
  fun _ hd => continuousOn_of_eps_delta_norm_sub fun _ hp _ hε =>
    convection_close h hd hp hε

end Breakdown.Cert
