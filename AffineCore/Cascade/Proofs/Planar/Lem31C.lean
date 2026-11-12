/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PDE.FDeriv.PartialDeriv.Support

public import AffineCore.Design.Statement.Planar
import BoussinesqBlowup.Lit.CalderonZygmund.Bogovskii.Operator
import BoussinesqBlowup.Analysis.DiffToolkit
import PDE.FDeriv.PartialDeriv
import CAS.CEGA
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Lemma 3.1 (c): the Bogovskii operator in the plane

The planar Bogovskii operator `bogB φ₀ E x = ∫ E (x - z) kerK φ₀ x z dz` inverts the divergence up
to the mean: for `E` of class `C^k` vanishing outside the ball of radius `R`, `bogB φ₀ E` is `C^k`,
its derivative falls on `E` and on the kernel, it vanishes outside the convex hull of the supports
and outside radius `max R (1/2)`, its `C^k` norm is at most `CkR φ₀ k R` times that of `E`, and
`div bogB φ₀ E = E - (∫ E) φ₀` (`BogovskiiOperatorStatement.proof`).

`bogB` is the case `n = 2` of `BoussinesqBlowup.Lit.CalderonZygmund.bogOp`, the Bogovskii operator
of the Boussinesq library (`bogB_eq_bogOp`), which supplies continuity and the differentiation
rules. The `C^k` bound is proved by induction on the number of derivatives
(`bound_iterPartial_bogB`). The divergence identity is proved for smooth data and passed to `C^1`
data by mollification (`divMoll`).

## References

* M. E. Bogovskii, *Solution of the first boundary value problem for the equation of continuity of
  an incompressible medium*, Dokl. Akad. Nauk SSSR 248 (1979), no. 5, 1037–1040 (Russian),
  [Math-Net.Ru](https://www.mathnet.ru/eng/dan43056).
  The origin of the operator.
-/

public section

noncomputable section

open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace AffineCore.Planar

open BoussinesqBlowup

namespace BogovskiiOperatorStatement

open BoussinesqBlowup.Lit.CalderonZygmund PDE

/-- Translation of an integral over `s > 1` to one over `t > 0` by `s = t + 1`. -/
theorem setIntegral_Ioi_one_eq_Ioi_zero (f : ℝ → ℝ) :
    ∫ s in Ioi (1 : ℝ), f s = ∫ t in Ioi (0 : ℝ), f (t + 1) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have h : (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun t ↦ f (t + 1)) t)
      = fun t : ℝ ↦ (Ioi (1 : ℝ)).indicator f (t + 1) := by
    funext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · have ht' : t + 1 ∈ Ioi (1 : ℝ) := by grind
      rw [indicator_of_mem ht, indicator_of_mem ht']
    · have ht' : t + 1 ∉ Ioi (1 : ℝ) := by grind
      rw [indicator_of_notMem ht, indicator_of_notMem ht']
  rw [h, integral_add_right_eq_self (fun s ↦ (Ioi (1 : ℝ)).indicator f s) (1 : ℝ)]

/-- The planar scalar kernel `kerScalar` is the library kernel `bogPhi` in dimension two. -/
private theorem kerScalar_eq_bogPhi (φ₀ : R2 → ℝ) (x z : R2) :
    kerScalar φ₀ x z = bogPhi (n := 2) φ₀ x z := by
  unfold kerScalar bogPhi
  rw [setIntegral_Ioi_one_eq_Ioi_zero]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ ?_)
  have h2 : (2 - 1 : ℕ) = 1 := rfl
  rw [h2, pow_one, add_sub_cancel_right, mul_comm, add_comm t 1]

/-- The planar vector kernel `kerK` is the library kernel `bogKer` in dimension two. -/
private theorem kerK_eq_bogKer (φ₀ : R2 → ℝ) (x z : R2) : kerK φ₀ x z = bogKer (n := 2) φ₀ x z := by
  unfold kerK bogKer
  rw [kerScalar_eq_bogPhi]

/-- The planar operator `bogB` is the library operator `bogOp` in dimension two. -/
private theorem bogB_eq_bogOp (φ₀ E : R2 → ℝ) : bogB φ₀ E = bogOp (n := 2) φ₀ E := by
  funext x
  unfold bogB bogOp
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  change E (x - z) • kerK φ₀ x z = E (x - z) • bogKer φ₀ x z
  rw [kerK_eq_bogKer]

/-- With `φ₀` supported in the ball of radius `1/2` and `E` vanishing outside radius `R`, the
operator vanishes at every `x` with `|x| > max R (1/2)`. -/
private theorem bogB_eq_zero_of_norm_gt {φ₀ E : R2 → ℝ} {R : ℝ}
    (hφ : tsupport φ₀ ⊆ ball (0 : R2) (1 / 2)) (hE : ∀ x : R2, R < ‖x‖ → E x = 0)
    {x : R2} (hx : max R (1 / 2) < ‖x‖) : bogB φ₀ E x = 0 := by
  rw [bogB_eq_bogOp]
  exact bogOp_eq_zero_of_norm_gt (hφ.trans ball_subset_closedBall)
    (Evolution.tsupport_subset_of_vanish hE) hx

/-- The operator vanishes outside the convex hull of the support of `E` and the closed ball of
radius `1/2`. -/
private theorem bogB_eq_zero_of_notMem_convexHull {φ₀ E : R2 → ℝ}
    (hφ : tsupport φ₀ ⊆ ball (0 : R2) (1 / 2)) {x : R2}
    (hx : x ∉ convexHull ℝ (tsupport E ∪ closedBall (0 : R2) (1 / 2))) : bogB φ₀ E x = 0 := by
  rw [bogB_eq_bogOp]
  by_contra h
  obtain ⟨z, t, ht, hEz, hφz⟩ := exists_of_bogOp_ne_zero h
  apply hx
  have ha : x - z ∈ tsupport E ∪ closedBall (0 : R2) (1 / 2) :=
    Or.inl (subset_tsupport _ (Function.mem_support.mpr hEz))
  have hb : x + t • z ∈ tsupport E ∪ closedBall (0 : R2) (1 / 2) :=
    Or.inr (ball_subset_closedBall (hφ (subset_tsupport _ (Function.mem_support.mpr hφz))))
  refine segment_subset_convexHull ha hb ⟨t / (1 + t), 1 / (1 + t), by positivity,
    by positivity, ?_, ?_⟩
  · field_simp; ring
  · have hcoef : -(t / (1 + t)) + 1 / (1 + t) * t = 0 := by field_simp; ring
    have hone : t / (1 + t) + 1 / (1 + t) = 1 := by field_simp; ring
    have hexp : (t / (1 + t)) • (x - z) + (1 / (1 + t)) • (x + t • z)
        = (t / (1 + t) + 1 / (1 + t)) • x + (-(t / (1 + t)) + 1 / (1 + t) * t) • z := by
      module
    rw [hexp, hcoef, zero_smul, add_zero, hone, one_smul]

/-- For smooth `η`, the kernel `z ↦ bogKer η x z` is almost everywhere strongly measurable. -/
private theorem aestronglyMeasurable_bogKer {η : R2 → ℝ} (hη : ContDiff ℝ ∞ η) (x : R2) :
    AEStronglyMeasurable (fun z : R2 ↦ bogKer (n := 2) η x z) volume := by
  have h := (stronglyMeasurable_bogPhi (n := 2) hη).comp_measurable
    (measurable_const.prodMk measurable_id : Measurable fun z : R2 ↦ (x, z))
  unfold bogKer
  exact h.aestronglyMeasurable.smul aestronglyMeasurable_id

/-- For smooth compactly supported `η` and continuous `g`, the integrand
`x ↦ g (x - z) bogKer η x z` is continuous in `x` for each `z`. -/
private theorem continuous_integrand {η g : R2 → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hg : Continuous g) (z : R2) :
    Continuous (fun x : R2 ↦ g (x - z) • bogKer (n := 2) η x z) := by
  by_cases hz : z = 0
  · subst hz
    have h0 : (fun x : R2 ↦ g (x - 0) • bogKer (n := 2) η x 0) = fun _ ↦ 0 := by
      funext x; simp [bogKer]
    rw [h0]
    exact continuous_const
  · have h1 : Continuous (fun x : R2 ↦ bogPhi (n := 2) η x z) :=
      continuous_iff_continuousAt.2 fun x ↦
        (hasFDerivAt_bogPhi (n := 2) hη hηc x z hz).2.continuousAt
    unfold bogKer
    exact (hg.comp (continuous_sub_right z)).smul (h1.smul continuous_const)

/-- For smooth compactly supported `η` and continuous compactly supported `g`, the operator
`bogOp η g` is continuous. -/
private theorem continuous_bogOp {η g : R2 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hg : Continuous g) (hgc : HasCompactSupport g) : Continuous (bogOp (n := 2) η g) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  obtain ⟨C, R', _, hb⟩ := norm_bogOp_integrand_le hη hηc hg hgc (‖x₀‖ + 1)
  have hmaj : Integrable ((closedBall (0 : R2) R').indicator
      (fun z ↦ C * (‖z‖ + ‖z‖ ^ (1 - ((2 : ℕ) : ℝ))))) volume :=
    IntegrableOn.integrable_indicator ((integrableOn_bogMajorant (n := 2) R').const_mul C)
      measurableSet_closedBall
  have hball : ∀ x ∈ ball x₀ 1, ‖x‖ ≤ ‖x₀‖ + 1 := by
    intro x hx
    have h := mem_ball_iff_norm.mp hx
    have := norm_le_norm_add_norm_sub' x x₀
    linarith [norm_sub_rev x x₀]
  unfold bogOp
  refine continuousAt_of_dominated ?_ ?_ hmaj ?_
  · exact Eventually.of_forall fun x ↦ (bogOp_integrable hη hηc hg hgc x).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds x₀ one_pos] with x hx
    exact Eventually.of_forall (hb x (hball x hx))
  · exact Eventually.of_forall fun z ↦ (continuous_integrand hη hηc hg z).continuousAt

/-- `bogOp η g` is `C^m` when `g` is `C^m` with compact support and `η` is smooth with compact
support, by induction on `m` through the derivative rule. -/
private theorem contDiff_bogOp_nat (m : ℕ) {η g : R2 → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hg : ContDiff ℝ m g) (hgc : HasCompactSupport g) :
    ContDiff ℝ m (bogOp (n := 2) η g) := by
  induction m generalizing η g with
  | zero =>
    exact contDiff_zero.2 (continuous_bogOp hη hηc (contDiff_zero.1 hg) hgc)
  | succ m ih =>
    have e1 : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.le_add_left 1 m)
    have hgm : ContDiff ℝ m g := hg.of_le (by exact_mod_cast Nat.le_add_right m 1)
    rw [e1, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x ↦ (hasFDerivAt_bogOp hη hηc hg1 hgc x).2.differentiableAt, ?_,
      fun v ↦ ?_⟩
    · intro h; exact absurd h (WithTop.natCast_ne_top m)
    · have hfun : (fun x ↦ fderiv ℝ (bogOp (n := 2) η g) x v)
          = fun x ↦ bogOp (n := 2) (fun y ↦ fderiv ℝ η y v) g x
            + bogOp (n := 2) η (fun y ↦ fderiv ℝ g y v) x := by
        funext x; exact fderiv_bogOp_apply hη hηc hg1 hgc x v
      rw [hfun]
      obtain ⟨hη', hη'c, -⟩ := smoothCpt_fderiv_apply (n := 2) hη hηc v
      have hgv : ContDiff ℝ m (fun y ↦ fderiv ℝ g y v) := by fun_prop
      exact (ih hη' hη'c hgm hgc).add (ih hη hηc hgv (hgc.fderiv_apply ℝ v))

/-- Each coordinate of `bogB ψ F` is `C^m` when `F` is `C^m` with compact support. -/
private theorem contDiff_bogB_apply (m : ℕ) {ψ F : R2 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hF : ContDiff ℝ m F) (hFc : HasCompactSupport F) (j : Fin 2) :
    ContDiff ℝ m (fun x ↦ (bogB ψ F x) j) := by
  rw [bogB_eq_bogOp]
  exact contDiff_euclidean.1 (contDiff_bogOp_nat m hψ hψc hF hFc) j

/-- A function vanishing outside the ball of radius `R` has compact support. -/
theorem c31_hasCompactSupport_of_vanish {F : R2 → ℝ} {R : ℝ}
    (hF : ∀ x : R2, R < ‖x‖ → F x = 0) : HasCompactSupport F :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) R)
    (fun x hx ↦ by
      rw [mem_closedBall, dist_zero_right]
      by_contra h
      exact hx (hF x (lt_of_not_ge h)))

/-- Coordinate `j` of `bogOp η g x` is the integral `∫ g (x - z) (kerK η x z)_j dz`. -/
private theorem bogOp_apply_eq_integral {η g : R2 → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (hg : Continuous g) (hgc : HasCompactSupport g) (x : R2) (j : Fin 2) :
    (bogOp (n := 2) η g x) j = ∫ z, g (x - z) * (kerK η x z) j := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm
    (bogOp_integrable hη hηc hg hgc x)).symm
  unfold bogOp
  rw [show (∫ z, g (x - z) • bogKer (n := 2) η x z) j
      = (EuclideanSpace.proj (𝕜 := ℝ) j) (∫ z, g (x - z) • bogKer (n := 2) η x z) from rfl, h]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  change (g (x - z) • bogKer (n := 2) η x z) j = g (x - z) * (kerK η x z) j
  rw [kerK_eq_bogKer, PiLp.smul_apply, smul_eq_mul]

/-- The partial derivative `∂_i` of coordinate `j` of a differentiable vector field is coordinate
`j` of its Fréchet derivative applied to `e i`. -/
private theorem pd_apply_of_differentiableAt {V : R2 → R2} {x : R2} (h : DifferentiableAt ℝ V x)
    (i j : Fin 2) : pd i (fun y ↦ (V y) j) x = (fderiv ℝ V x (e i)) j := by
  change fderiv ℝ (fun y ↦ (V y) j) x (e i) = (fderiv ℝ V x (e i)) j
  have hc : (fun y ↦ (V y) j) = (EuclideanSpace.proj (𝕜 := ℝ) j) ∘ V := rfl
  rw [hc, fderiv_comp x (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt h,
    (EuclideanSpace.proj (𝕜 := ℝ) j).fderiv]
  rfl

/-- At a point of differentiability, the planar divergence `div2` agrees with the library's `divE`.
-/
private theorem div2_eq_divE {V : R2 → R2} {x : R2} (h : DifferentiableAt ℝ V x) :
    div2 V x = divE (n := 2) V x := by
  unfold div2 divE
  rw [Fin.sum_univ_two, pd_apply_of_differentiableAt h, pd_apply_of_differentiableAt h]
  rfl

/-- Differentiation in `x` passes under the integral of the scalar kernel:
`∂_i kerScalar ψ = kerScalar (∂_i ψ)` for `z ≠ 0`. -/
theorem pd_kerScalar {ψ : R2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) {z : R2}
    (hz : z ≠ 0) (i : Fin 2) (x : R2) :
    pd i (fun y ↦ kerScalar ψ y z) x = kerScalar (pd i ψ) x z := by
  have hfun : (fun y ↦ kerScalar ψ y z) = fun y ↦ bogPhi (n := 2) ψ y z :=
    funext fun y ↦ kerScalar_eq_bogPhi ψ y z
  change fderiv ℝ (fun y ↦ kerScalar ψ y z) x (e i) = kerScalar (pd i ψ) x z
  rw [hfun, (hasFDerivAt_bogPhi (n := 2) hψ hψc x z hz).2.fderiv,
    bogPhiDeriv_apply (n := 2) hψ hψc x z (e i) hz, kerScalar_eq_bogPhi]
  rfl

/-- The same rule for each coordinate of the vector kernel:
`∂_i (kerK ψ · z)_j = (kerK (∂_i ψ) x z)_j`. -/
private theorem pd_kerK_apply {ψ : R2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (z : R2) (i j : Fin 2) (x : R2) : pd i (fun y ↦ (kerK ψ y z) j) x = (kerK (pd i ψ) x z) j := by
  by_cases hz : z = 0
  · subst hz
    have h0 : (fun y : R2 ↦ (kerK ψ y 0) j) = fun _ ↦ 0 := by
      funext y; simp [kerK]
    rw [h0]
    simp [kerK, pd]
  · have hfun : (fun y : R2 ↦ (kerK ψ y z) j) = fun y ↦ kerScalar ψ y z * z j := by rfl
    have hd : DifferentiableAt ℝ (fun y ↦ kerScalar ψ y z) x := by
      have hfun' : (fun y ↦ kerScalar ψ y z) = fun y ↦ bogPhi (n := 2) ψ y z :=
        funext fun y ↦ kerScalar_eq_bogPhi ψ y z
      rw [hfun']
      exact (hasFDerivAt_bogPhi (n := 2) hψ hψc x z hz).2.differentiableAt
    rw [hfun]
    change fderiv ℝ (fun y ↦ kerScalar ψ y z * z j) x (e i) = (kerK (pd i ψ) x z) j
    rw [fderiv_mul_const hd, smul_apply, smul_eq_mul]
    rw [show fderiv ℝ (fun y ↦ kerScalar ψ y z) x (e i) = pd i (fun y ↦ kerScalar ψ y z) x
      from rfl, pd_kerScalar hψ hψc hz i x]
    simp [kerK, smul_eq_mul, mul_comm]

/-- A partial derivative of a smooth compactly supported function is smooth, compactly supported and
supported inside the original support. -/
private theorem pd_smooth_supp {ψ : R2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (i : Fin 2) : ContDiff ℝ ∞ (pd i ψ) ∧ HasCompactSupport (pd i ψ) ∧
      tsupport (pd i ψ) ⊆ tsupport ψ :=
  smoothCpt_fderiv_apply (n := 2) hψ hψc (e i)

/-- The derivative of the operator splits as the operator of `∂_i F` plus the integral of `F`
against `∂_i` of the kernel, for `F` of class `C^1` with compact support. -/
private theorem pd_bogB_apply_eq {ψ F : R2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) (i j : Fin 2) (x : R2) :
    pd i (fun y ↦ (bogB ψ F y) j) x
      = (∫ z, pd i F (x - z) * (kerK ψ x z) j)
        + ∫ z, F (x - z) * pd i (fun y ↦ (kerK ψ y z) j) x := by
  rw [bogB_eq_bogOp, pd_apply_of_differentiableAt
    (hasFDerivAt_bogOp hψ hψc hF hFc x).2.differentiableAt i j,
    fderiv_bogOp_apply hψ hψc hF hFc x (e i), PiLp.add_apply, add_comm]
  obtain ⟨hψ', hψ'c, -⟩ := pd_smooth_supp hψ hψc i
  obtain ⟨hF', hF'c, -⟩ := continuous_fderiv_apply_of_contDiff_one hF hFc (e i)
  rw [bogOp_apply_eq_integral hψ hψc hF' hF'c x j,
    show (fun y ↦ fderiv ℝ ψ y (e i)) = pd i ψ from rfl,
    bogOp_apply_eq_integral hψ' hψ'c hF.continuous hFc x j]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  change F (x - z) * (kerK (pd i ψ) x z) j = F (x - z) * pd i (fun y ↦ (kerK ψ y z) j) x
  rw [pd_kerK_apply hψ hψc z i j x]

/-- The derivative rule in operator form: `∂_i (bogB ψ F)_j = (bogB ψ (∂_i F))_j + (bogB (∂_i ψ)
F)_j`. -/
private theorem pd_bogB_apply {ψ F : R2 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) (i j : Fin 2) :
    pd i (fun y ↦ (bogB ψ F y) j)
      = fun x ↦ (bogB ψ (pd i F) x) j + (bogB (pd i ψ) F x) j := by
  funext x
  rw [bogB_eq_bogOp, bogB_eq_bogOp, bogB_eq_bogOp, pd_apply_of_differentiableAt
    (hasFDerivAt_bogOp hψ hψc hF hFc x).2.differentiableAt i j,
    fderiv_bogOp_apply hψ hψc hF hFc x (e i), PiLp.add_apply, add_comm]
  rfl

/-- Pointwise bound on the scalar kernel: for `ψ` supported in the ball of radius `1/2` with
`|ψ| ≤ C` and `z ≠ 0`, `|kerScalar ψ x z| |z| ≤ C (1 + (|x| + 1/2) / |z|)`. -/
theorem kerScalar_bound (ψ : R2 → ℝ) (hS : tsupport ψ ⊆ ball (0 : R2) (1 / 2)) (C : ℝ)
    (hC : ∀ y, |ψ y| ≤ C) (x z : R2) (hz : z ≠ 0) :
    |kerScalar ψ x z| * ‖z‖ ≤ C * (1 + (‖x‖ + 1 / 2) / ‖z‖) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set a : ℝ := (‖x‖ + 1 / 2) / ‖z‖ with ha
  have ha0 : 0 ≤ a := by positivity
  set T : Set ℝ := Ioi 1 ∩ (fun s : ℝ ↦ x + (s - 1) • z) ⁻¹' ball (0 : R2) (1 / 2)
  have heq : kerScalar ψ x z = ∫ s in T, s * ψ (x + (s - 1) • z) := by
    unfold kerScalar
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi inter_subset_left ?_
    intro s hs
    have hnot : x + (s - 1) • z ∉ ball (0 : R2) (1 / 2) := fun h ↦ hs.2 ⟨hs.1, h⟩
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hnot (hS h)), mul_zero]
  have hsT : ∀ s ∈ T, 0 < s ∧ s ≤ 1 + a := by
    intro s hs
    have hs1 : (1 : ℝ) < s := hs.1
    have hb : ‖x + (s - 1) • z‖ < 1 / 2 := by
      have := hs.2
      rwa [mem_preimage, mem_ball, dist_zero_right] at this
    have h2 : ‖(s - 1) • z‖ ≤ ‖x + (s - 1) • z‖ + ‖x‖ := by
      calc ‖(s - 1) • z‖ = ‖(x + (s - 1) • z) - x‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖x + (s - 1) • z‖ + ‖x‖ := norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at h2
    refine ⟨by linarith, ?_⟩
    have h3 : (s - 1) * ‖z‖ ≤ ‖x‖ + 1 / 2 := by linarith
    have h4 : s - 1 ≤ a := by rw [ha, le_div_iff₀ hzpos]; exact h3
    linarith
  have hdiam : Metric.ediam T ≤ ENNReal.ofReal ‖z‖⁻¹ := by
    refine Metric.ediam_le (fun s hs s' hs' ↦ ?_)
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    have hb : ‖x + (s - 1) • z‖ < 1 / 2 := by
      have := hs.2
      rwa [mem_preimage, mem_ball, dist_zero_right] at this
    have hb' : ‖x + (s' - 1) • z‖ < 1 / 2 := by
      have := hs'.2
      rwa [mem_preimage, mem_ball, dist_zero_right] at this
    have h1 : ‖(s - s') • z‖ ≤ ‖x + (s - 1) • z‖ + ‖x + (s' - 1) • z‖ := by
      calc ‖(s - s') • z‖ = ‖(x + (s - 1) • z) - (x + (s' - 1) • z)‖ := by
            congr 1
            rw [sub_smul, sub_smul, sub_smul]
            abel
        _ ≤ ‖x + (s - 1) • z‖ + ‖x + (s' - 1) • z‖ := norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs] at h1
    rw [inv_eq_one_div, le_div_iff₀ hzpos]
    linarith
  have hvol : volume T ≤ ENNReal.ofReal ‖z‖⁻¹ := (Real.volume_le_diam T).trans hdiam
  have hvol_lt : volume T < ⊤ := hvol.trans_lt ENNReal.ofReal_lt_top
  have hreal : volume.real T ≤ ‖z‖⁻¹ := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (inv_nonneg.mpr hzpos.le) hvol
  have hnorm : ‖∫ s in T, s * ψ (x + (s - 1) • z)‖ ≤ (1 + a) * C * volume.real T := by
    refine norm_setIntegral_le_of_norm_le_const hvol_lt (fun s hs ↦ ?_)
    obtain ⟨hs0, hs1⟩ := hsT s hs
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs0]
    exact mul_le_mul hs1 (hC _) (abs_nonneg _) (by linarith)
  rw [heq, ← Real.norm_eq_abs]
  calc ‖∫ s in T, s * ψ (x + (s - 1) • z)‖ * ‖z‖ ≤ (1 + a) * C * volume.real T * ‖z‖ := by nlinarith
    _ ≤ (1 + a) * C * ‖z‖⁻¹ * ‖z‖ := by gcongr
    _ = C * (1 + a) := by field_simp

/-- The function `1/|z|` is integrable on the closed disc of radius `ρ` with integral `2πρ`. -/
private theorem integral_inv_norm_closedBall {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun z : R2 ↦ (closedBall (0 : R2) ρ).indicator (fun z ↦ ‖z‖⁻¹) z) volume ∧
      ∫ z, (closedBall (0 : R2) ρ).indicator (fun z : R2 ↦ ‖z‖⁻¹) z = 2 * Real.pi * ρ := by
  obtain ⟨hI, hV⟩ := BoussinesqBlowup.biotSavart_sup_aux3 (0 : R2) ρ hρ
  have hae : (fun z : R2 ↦ (closedBall (0 : R2) ρ).indicator (fun z ↦ ‖z‖⁻¹) z)
      =ᵐ[volume] (ball (0 : R2) ρ).indicator (fun y ↦ ‖(0 : R2) - y‖⁻¹) := by
    have hs : volume (sphere (0 : R2) ρ) = 0 := Measure.addHaar_sphere volume 0 ρ
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hs] with z hz
    show (closedBall (0 : R2) ρ).indicator (fun z ↦ ‖z‖⁻¹) z
      = (ball (0 : R2) ρ).indicator (fun y ↦ ‖(0 : R2) - y‖⁻¹) z
    by_cases hzb : z ∈ ball (0 : R2) ρ
    · rw [indicator_of_mem hzb, indicator_of_mem (ball_subset_closedBall hzb), zero_sub,
        norm_neg]
    · have hzc : z ∉ closedBall (0 : R2) ρ := fun h ↦ by
        rw [← ball_union_sphere] at h
        exact h.elim hzb hz
      rw [indicator_of_notMem hzb, indicator_of_notMem hzc]
  exact ⟨hI.congr hae.symm, by rw [integral_congr_ae hae, hV]⟩

/-- The indicator of a closed disc of radius `R` is integrable with integral `πR²`. -/
private theorem integral_indicator_closedBall {R : ℝ} (hR : 0 ≤ R) (x : R2) :
    Integrable (fun z : R2 ↦ (closedBall x R).indicator (fun _ ↦ (1 : ℝ)) z) volume ∧
      ∫ z, (closedBall x R).indicator (fun _ : R2 ↦ (1 : ℝ)) z = Real.pi * R ^ 2 := by
  have hfin : volume (closedBall x R) < ⊤ := measure_closedBall_lt_top
  refine ⟨(integrableOn_const hfin.ne).integrable_indicator measurableSet_closedBall, ?_⟩
  rw [integral_indicator_const (1 : ℝ) measurableSet_closedBall, smul_eq_mul, mul_one,
    measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ← ENNReal.ofReal_pow hR, ENNReal.toReal_ofReal (pow_nonneg hR 2),
    ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

/-- Sup bound at order zero: with `|ψ| ≤ Cψ`, `|F| ≤ CF` and `F` vanishing outside radius `R`,
`|bogB ψ F x| ≤ Cψ CF (πR² + 2π (max R (1/2) + 1/2) (R + max R (1/2)))`. -/
private theorem norm_bogB_le_base {ψ F : R2 → ℝ} {R Cψ CF : ℝ}
    (hψt : tsupport ψ ⊆ ball (0 : R2) (1 / 2))
    (hF0 : ∀ x, R < ‖x‖ → F x = 0) (hR : 0 < R) (hCψ : ∀ y, |ψ y| ≤ Cψ) (hCF : ∀ y, |F y| ≤ CF)
    (x : R2) :
    ‖bogB ψ F x‖ ≤ Cψ * CF
      * (Real.pi * R ^ 2 + 2 * Real.pi * (max R (1 / 2) + 1 / 2) * (R + max R (1 / 2))) := by
  set Rs : ℝ := max R (1 / 2)
  have hCψ0 : 0 ≤ Cψ := (abs_nonneg _).trans (hCψ 0)
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  by_cases hx : Rs < ‖x‖
  · rw [bogB_eq_zero_of_norm_gt hψt hF0 hx, norm_zero]
    positivity
  have hx' : ‖x‖ ≤ Rs := le_of_not_gt hx
  set G : R2 → ℝ := fun z ↦ Cψ * CF * ((closedBall x R).indicator (fun _ ↦ (1 : ℝ)) z
      + (Rs + 1 / 2) * (closedBall (0 : R2) (R + Rs)).indicator (fun z ↦ ‖z‖⁻¹) z) with hG
  have hind1 : ∀ z, 0 ≤ (closedBall x R).indicator (fun _ : R2 ↦ (1 : ℝ)) z := fun z ↦
    indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hind2 : ∀ z, 0 ≤ (closedBall (0 : R2) (R + Rs)).indicator (fun z : R2 ↦ ‖z‖⁻¹) z :=
    fun z ↦ indicator_nonneg (fun w _ ↦ inv_nonneg.2 (norm_nonneg w)) z
  have hptwise : ∀ z, ‖F (x - z) • kerK ψ x z‖ ≤ G z := by
    intro z
    by_cases hFz : F (x - z) = 0
    · rw [hFz, zero_smul, norm_zero]
      simp only [hG]
      have := hind1 z
      have := hind2 z
      positivity
    have hxz : ‖x - z‖ ≤ R := le_of_not_gt fun h ↦ hFz (hF0 _ h)
    have hz1 : z ∈ closedBall x R := by
      rw [mem_closedBall, dist_comm, dist_eq_norm]; exact hxz
    have hz2 : z ∈ closedBall (0 : R2) (R + Rs) := by
      rw [mem_closedBall, dist_zero_right]
      calc ‖z‖ = ‖x - (x - z)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
        _ ≤ Rs + R := add_le_add hx' hxz
        _ = R + Rs := add_comm _ _
    simp only [hG]
    rw [indicator_of_mem hz1, indicator_of_mem hz2]
    by_cases hz : z = 0
    · subst hz
      simp only [kerK, smul_zero, norm_zero]
      positivity
    have hK : ‖kerK ψ x z‖ = |kerScalar ψ x z| * ‖z‖ := by
      rw [kerK, norm_smul, Real.norm_eq_abs]
    rw [norm_smul, Real.norm_eq_abs, hK]
    have hb := kerScalar_bound ψ hψt Cψ hCψ x z hz
    have h2 : Cψ * (1 + (‖x‖ + 1 / 2) / ‖z‖) ≤ Cψ * (1 + (Rs + 1 / 2) * ‖z‖⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ hCψ0
      rw [div_eq_mul_inv]
      gcongr
    calc |F (x - z)| * (|kerScalar ψ x z| * ‖z‖) ≤ CF * (Cψ * (1 + (Rs + 1 / 2) * ‖z‖⁻¹)) :=
          mul_le_mul (hCF _) (hb.trans h2) (by positivity) hCF0
      _ = Cψ * CF * (1 + (Rs + 1 / 2) * ‖z‖⁻¹) := by ring
  obtain ⟨hI1, hV1⟩ := integral_indicator_closedBall hR.le x
  obtain ⟨hI2, hV2⟩ := integral_inv_norm_closedBall (ρ := R + Rs) (by positivity)
  have hGint : Integrable G volume := by fun_prop
  have hGval : ∫ z, G z = Cψ * CF
      * (Real.pi * R ^ 2 + 2 * Real.pi * (Rs + 1 / 2) * (R + Rs)) := by
    simp only [hG]
    rw [integral_const_mul, integral_add hI1 (hI2.const_mul _), integral_const_mul, hV1, hV2]
    ring
  rw [← hGval]
  unfold bogB
  exact norm_integral_le_of_norm_le hGint (Eventually.of_forall hptwise)

/-- A partial derivative of a `C^(m+1)` function is `C^m`. -/
private theorem bound_contDiff_pd {f : R2 → ℝ} {m : ℕ} (hf : ContDiff ℝ (m + 1 : ℕ) f) (i : Fin 2) :
    ContDiff ℝ m (pd i f) := contDiff_partialDeriv_of_succ hf

/-- Iterated partial derivatives are additive on functions of class `C^|w|`. -/
private theorem bound_iterPartial_add {f g : R2 → ℝ} (w : List (Fin 2))
    (hf : ContDiff ℝ w.length f) (hg : ContDiff ℝ w.length g) :
    iteratedPartialDeriv w (fun y ↦ f y + g y) = fun y ↦
      iteratedPartialDeriv w f y + iteratedPartialDeriv w g y := by
  apply iteratedPartialDeriv_add_of_contDiff <;> assumption

/-- A compactly supported `C^k` function has a uniform bound on all its partial derivatives of order
at most `k`. -/
private theorem bound_exists_bound (k : ℕ) : ∀ (φ : R2 → ℝ), ContDiff ℝ k φ → HasCompactSupport φ →
    ∃ C : ℝ, ∀ u : List (Fin 2), u.length ≤ k → ∀ y : R2, |iteratedPartialDeriv u φ y| ≤ C := by
  induction k with
  | zero =>
    intro φ hφ hc
    obtain ⟨C, hC⟩ := (hφ.continuous.norm).bddAbove_range_of_hasCompactSupport hc.norm
    refine ⟨C, fun u hu y ↦ ?_⟩
    obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hu)
    simpa [iteratedPartialDeriv_word_pd, Real.norm_eq_abs] using hC (Set.mem_range_self y)
  | succ k ih =>
    intro φ hφ hc
    obtain ⟨C₀, hC₀⟩ := ih φ (hφ.of_le (by exact_mod_cast Nat.le_succ k)) hc
    have hpd : ∀ i : Fin 2, ∃ C : ℝ, ∀ u : List (Fin 2), u.length ≤ k →
        ∀ y : R2, |iteratedPartialDeriv u (pd i φ) y| ≤ C := fun i ↦
      ih (pd i φ) (bound_contDiff_pd hφ i) (HasCompactSupport.partialDeriv hc i)
    obtain ⟨C₁, hC₁⟩ := hpd 0
    obtain ⟨C₂, hC₂⟩ := hpd 1
    refine ⟨max C₀ (max C₁ C₂), fun u hu y ↦ ?_⟩
    rcases List.eq_nil_or_concat u with rfl | ⟨u', i, rfl⟩
    · exact (hC₀ [] (Nat.zero_le _) y).trans (le_max_left _ _)
    · rw [List.concat_eq_append] at hu ⊢
      have hu' : u'.length ≤ k := by simp at hu; omega
      rw [Analysis.iterPartial_append]
      change |iteratedPartialDeriv u' (pd i φ) y| ≤ _
      fin_cases i
      · exact (hC₁ u' hu' y).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hC₂ u' hu' y).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- A uniform bound `b` on all partial derivatives of order at most `k` bounds the `C^k` norm by
`b`. -/
private theorem bound_cnorm_le_of_forall {k : ℕ} {f : R2 → ℝ} {b : ℝ}
    (h : ∀ w : List (Fin 2), w.length ≤ k → ∀ x : R2, |iteratedPartialDeriv w f x| ≤ b) :
    cnorm k f ≤ ENNReal.ofReal b := by
  unfold cnorm Analysis.cnormOn
  refine iSup₂_le fun w hw ↦ iSup₂_le fun x _ ↦ ?_
  calc (‖iteratedPartialDeriv w f x‖₊ : ℝ≥0∞) =
        ENNReal.ofReal ‖iteratedPartialDeriv w f x‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal ((Real.norm_eq_abs _).le.trans (h w hw x))

/-- Each partial derivative of order at most `k` is bounded by a finite `C^k` norm. -/
private theorem bound_abs_le_of_cnorm {k : ℕ} {f : R2 → ℝ} (hfin : cnorm k f ≠ ⊤) (w : List (Fin 2))
    (hw : w.length ≤ k) (x : R2) : |iteratedPartialDeriv w f x| ≤ (cnorm k f).toReal := by
  have h1 : (‖iteratedPartialDeriv w f x‖₊ : ℝ≥0∞) ≤ cnorm k f := by
    unfold cnorm Analysis.cnormOn
    exact le_iSup₂_of_le w hw (le_iSup₂_of_le x (mem_univ x) le_rfl)
  have h2 := ENNReal.toReal_mono hfin h1
  rwa [← enorm_eq_nnnorm, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
    Real.norm_eq_abs] at h2

/-- The geometric constant `πR² + 2π (max R (1/2) + 1/2) (R + max R (1/2))` of the order zero bound.
-/
def boundA (R : ℝ) : ℝ :=
  Real.pi * R ^ 2 + 2 * Real.pi * (max R (1 / 2) + 1 / 2) * (R + max R (1 / 2))

/-- The geometric constant `bound_A R` is positive for `R > 0`. -/
private theorem bound_A_pos {R : ℝ} (hR : 0 < R) : 0 < boundA R := by cas

/-- Induction step of the `C^k` estimate: a derivative `∂^w` of order `n` of a coordinate of
`bogB ψ F` is at most `2^n Aψ BF bound_A R`, when `Aψ` and `BF` bound all derivatives of order at
most `n` of `ψ` and of `F`. Each derivative falls on `ψ` or on `F`, which doubles the count. -/
private theorem bound_iterPartial_bogB {R : ℝ} (hR : 0 < R) (j : Fin 2) (n : ℕ) :
    ∀ (w : List (Fin 2)), w.length = n → ∀ (ψ F : R2 → ℝ) (Aψ BF : ℝ),
      ContDiff ℝ ∞ ψ → tsupport ψ ⊆ ball (0 : R2) (1 / 2) →
      ContDiff ℝ n F → (∀ x : R2, R < ‖x‖ → F x = 0) →
      (∀ u : List (Fin 2), u.length ≤ n → ∀ y : R2, |iteratedPartialDeriv u ψ y| ≤ Aψ) →
      (∀ v : List (Fin 2), v.length ≤ n → ∀ y : R2, |iteratedPartialDeriv v F y| ≤ BF) →
      ∀ x : R2, |iteratedPartialDeriv w (fun y ↦ (bogB ψ F y) j) x| ≤
        2 ^ n * (Aψ * BF * boundA R) := by
  induction n with
  | zero =>
    intro w hw ψ F Aψ BF _ hψt _ hF0 hA hB x
    obtain rfl : w = [] := List.eq_nil_of_length_eq_zero hw
    have h := norm_bogB_le_base hψt hF0 hR (hA [] le_rfl) (hB [] le_rfl) x
    rw [pow_zero, one_mul]
    have hj : |(bogB ψ F x) j| ≤ ‖bogB ψ F x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (bogB ψ F x) j
    simpa [iteratedPartialDeriv_word_pd, boundA] using hj.trans h
  | succ n ih =>
    intro w hw ψ F Aψ BF hψ hψt hF hF0 hA hB x
    obtain ⟨w', i, rfl⟩ : ∃ (w' : List (Fin 2)) (i : Fin 2), w = w' ++ [i] := by
      rcases List.eq_nil_or_concat w with h | ⟨w', i, h⟩
      · subst h; simp at hw
      · exact ⟨w', i, by rw [h, List.concat_eq_append]⟩
    have hw' : w'.length = n := by simp at hw; omega
    have hψc : HasCompactSupport ψ := (isCompact_closedBall (0 : R2) (1 / 2)).of_isClosed_subset
      (isClosed_tsupport ψ) (hψt.trans ball_subset_closedBall)
    have hFc : HasCompactSupport F := c31_hasCompactSupport_of_vanish hF0
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    have hFn : ContDiff ℝ n F := hF.of_le (by exact_mod_cast Nat.le_succ n)
    have hdF : ContDiff ℝ n (pd i F) := bound_contDiff_pd hF i
    have hdF0 : ∀ y : R2, R < ‖y‖ → pd i F y = 0 := Evolution.pd_eq_zero_of_vanish hF0 i
    have hdFc : HasCompactSupport (pd i F) := c31_hasCompactSupport_of_vanish hdF0
    have hdψ : ContDiff ℝ ∞ (pd i ψ) := contDiff_top_partialDeriv (i := i) hψ
    have hdψc : HasCompactSupport (pd i ψ) := HasCompactSupport.partialDeriv hψc i
    have hdψt : tsupport (pd i ψ) ⊆ ball (0 : R2) (1 / 2) :=
      (PDE.tsupport_partialDeriv_subset (f := ψ) i).trans hψt
    have happ : ∀ (v : List (Fin 2)) (g : R2 → ℝ), iteratedPartialDeriv v (pd i g) =
        iteratedPartialDeriv (v ++ [i]) g :=
      fun v g ↦ (Analysis.iterPartial_append v [i] g).symm
    rw [Analysis.iterPartial_append]
    have hpd : iteratedPartialDeriv [i] (fun y ↦ (bogB ψ F y) j)
        = fun y ↦ (bogB ψ (pd i F) y) j + (bogB (pd i ψ) F y) j :=
      pd_bogB_apply hψ hψc hF1 hFc i j
    rw [hpd]
    have hc1 : ContDiff ℝ w'.length (fun y ↦ (bogB ψ (pd i F) y) j) := by
      rw [hw']; exact contDiff_bogB_apply n hψ hψc hdF hdFc j
    have hc2 : ContDiff ℝ w'.length (fun y ↦ (bogB (pd i ψ) F y) j) := by
      rw [hw']; exact contDiff_bogB_apply n hdψ hdψc hFn hFc j
    rw [bound_iterPartial_add w' hc1 hc2]
    have h1 := ih w' hw' ψ (pd i F) Aψ BF hψ hψt hdF hdF0
      (fun u hu y ↦ hA u (hu.trans (Nat.le_succ n)) y)
      (fun v hv y ↦ by cas) x
    have h2 := ih w' hw' (pd i ψ) F Aψ BF hdψ hdψt hFn hF0
      (fun u hu y ↦ by cas)
      (fun v hv y ↦ hB v (hv.trans (Nat.le_succ n)) y) x
    dsimp only
    calc |iteratedPartialDeriv w' (fun y ↦ (bogB ψ (pd i F) y) j) x +
          iteratedPartialDeriv w' (fun y ↦ (bogB (pd i ψ) F y) j) x|
        ≤ |iteratedPartialDeriv w' (fun y ↦ (bogB ψ (pd i F) y) j) x|
            + |iteratedPartialDeriv w' (fun y ↦ (bogB (pd i ψ) F y) j) x| := abs_add_le _ _
      _ ≤ 2 ^ n * (Aψ * BF * boundA R) + 2 ^ n * (Aψ * BF * boundA R) := add_le_add h1 h2
      _ = 2 ^ (n + 1) * (Aψ * BF * boundA R) := by ring

/-- The `C^k` estimate of Lemma 3.1 (c): `‖(bogB φ₀ E)_j‖_{C^k} ≤ CkR φ₀ k R ‖E‖_{C^k}` for a unit
bump `φ₀` and `E` of class `C^k` vanishing outside radius `R`. -/
private theorem cnorm_bogB_le {φ₀ : R2 → ℝ} (hφ : IsUnitBump φ₀) {k : ℕ} {R : ℝ} {E : R2 → ℝ}
    (hR : 0 < R) (hE : ContDiff ℝ k E) (hE0 : ∀ x : R2, R < ‖x‖ → E x = 0) (j : Fin 2) :
    cnorm k (fun x ↦ (bogB φ₀ E x) j) ≤ CkR φ₀ k R * cnorm k E := by
  obtain ⟨hφs, -, hφt, -⟩ := hφ
  have hφc : HasCompactSupport φ₀ := (isCompact_closedBall (0 : R2) (1 / 2)).of_isClosed_subset
    (isClosed_tsupport φ₀) (hφt.trans ball_subset_closedBall)
  have hEc : HasCompactSupport E := c31_hasCompactSupport_of_vanish hE0
  obtain ⟨Cφ, hCφ⟩ := bound_exists_bound k φ₀ (hφs.of_le (by exact_mod_cast le_top)) hφc
  obtain ⟨CE, hCE⟩ := bound_exists_bound k E hE hEc
  have hφfin : cnorm k φ₀ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bound_cnorm_le_of_forall hCφ)
  have hEfin : cnorm k E ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bound_cnorm_le_of_forall hCE)
  have hmain : ∀ w : List (Fin 2), w.length ≤ k → ∀ x : R2,
      |iteratedPartialDeriv w (fun y ↦ (bogB φ₀ E y) j) x|
        ≤ 2 ^ k * ((cnorm k φ₀).toReal * (cnorm k E).toReal * boundA R) := by
    intro w hw x
    have h := bound_iterPartial_bogB hR j w.length w rfl φ₀ E (cnorm k φ₀).toReal (cnorm k E).toReal
      hφs hφt (hE.of_le (by exact_mod_cast hw)) hE0
      (fun u hu y ↦ bound_abs_le_of_cnorm hφfin u (hu.trans hw) y)
      (fun v hv y ↦ bound_abs_le_of_cnorm hEfin v (hv.trans hw) y) x
    refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) ?_)
    exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (bound_A_pos hR).le
  calc cnorm k (fun x ↦ (bogB φ₀ E x) j)
      ≤ ENNReal.ofReal (2 ^ k * ((cnorm k φ₀).toReal * (cnorm k E).toReal * boundA R)) :=
        bound_cnorm_le_of_forall hmain
    _ = ENNReal.ofReal (2 ^ k * boundA R) * ENNReal.ofReal (cnorm k φ₀).toReal
          * ENNReal.ofReal (cnorm k E).toReal := by
        have hA0 : 0 ≤ (2 : ℝ) ^ k * boundA R :=
          mul_nonneg (pow_nonneg (by norm_num) k) (bound_A_pos hR).le
        rw [← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul (mul_nonneg hA0 ENNReal.toReal_nonneg)]
        congr 1
        ring
    _ = CkR φ₀ k R * cnorm k E := by
        rw [ENNReal.ofReal_toReal hφfin, ENNReal.ofReal_toReal hEfin]
        rfl

/-- The smooth bump at the origin with radii `1/(m+2)` and `1/(m+1)`, the kernel of `divMoll m`. -/
def divBump (m : ℕ) : ContDiffBump (0 : R2) where
  rIn := 1 / ((m : ℝ) + 2)
  rOut := 1 / ((m : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith

/-- The mollification of `h` by the normalised bump `divBump m`. -/
def divMoll (m : ℕ) (h : R2 → ℝ) : R2 → ℝ :=
  MeasureTheory.convolution ((divBump m).normed volume) h (ContinuousLinearMap.lsmul ℝ ℝ) volume

/-- The outer radius of `divBump m` tends to `0`. -/
private theorem div_bump_rOut_tendsto : Tendsto (fun m ↦ (divBump m).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The outer radius of `divBump m` is at most `1`. -/
private theorem div_bump_rOut_le_one (m : ℕ) : (divBump m).rOut ≤ 1 := by
  change 1 / ((m : ℝ) + 1) ≤ 1
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- The mollification of a continuous function is smooth. -/
private theorem div_moll_contDiff (m : ℕ) (h : R2 → ℝ) (hh : Continuous h) :
    ContDiff ℝ ∞ (divMoll m h) :=
  (divBump m).hasCompactSupport_normed.contDiff_convolution_left _
    (divBump m).contDiff_normed (hh.locallyIntegrable (μ := volume))

/-- The mollification of a compactly supported function is compactly supported. -/
private theorem div_moll_hasCompactSupport (m : ℕ) (h : R2 → ℝ) (hhc : HasCompactSupport h) :
    HasCompactSupport (divMoll m h) :=
  (divBump m).hasCompactSupport_normed.convolution _ hhc

/-- The mollifications of a continuous function converge to it pointwise. -/
private theorem div_moll_tendsto (h : R2 → ℝ) (hh : Continuous h) (y : R2) :
    Tendsto (fun m ↦ divMoll m h y) atTop (𝓝 (h y)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous div_bump_rOut_tendsto hh y

/-- Mollification preserves a uniform bound `|h| ≤ M`. -/
private theorem div_moll_abs_le (m : ℕ) (h : R2 → ℝ) (M : ℝ) (hM : ∀ y : R2, |h y| ≤ M) (x : R2) :
    |divMoll m h x| ≤ M := by
  unfold divMoll
  rw [convolution_def]
  have hint : Integrable (fun t : R2 ↦ M * (divBump m).normed volume t) volume :=
    (divBump m).integrable_normed.const_mul M
  have h1 := norm_integral_le_of_norm_le hint (Eventually.of_forall (fun t ↦ by
    change ‖(ContinuousLinearMap.lsmul ℝ ℝ ((divBump m).normed volume t)) (h (x - t))‖
        ≤ M * (divBump m).normed volume t
    rw [ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ((divBump m).nonneg_normed t), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) ((divBump m).nonneg_normed t)))
  rw [integral_const_mul, (divBump m).integral_normed, mul_one, Real.norm_eq_abs] at h1
  exact h1

/-- If `h` vanishes outside radius `R`, its mollification vanishes outside radius `R + 1`. -/
private theorem div_moll_eq_zero (m : ℕ) (h : R2 → ℝ) (R : ℝ) (hR : ∀ y : R2, R < ‖y‖ → h y = 0)
    (x : R2) (hx : R + 1 < ‖x‖) : divMoll m h x = 0 := by
  unfold divMoll
  have hx0 : h x = 0 := hR x (by linarith)
  have h0 : ∀ y ∈ ball x (divBump m).rOut, h y = h x := by
    intro y hy
    rw [mem_ball] at hy
    have h1 : dist y x < 1 := hy.trans_le (div_bump_rOut_le_one m)
    have h2 : ‖x‖ ≤ ‖y‖ + dist y x := by
      rw [dist_eq_norm]
      exact norm_le_norm_add_norm_sub' x y |>.trans (by rw [norm_sub_rev])
    rw [hx0, hR y (by linarith)]
  rw [ContDiffBump.normed_convolution_eq_right h0]
  exact hx0

/-- Mollification preserves the integral of a continuous compactly supported function. -/
private theorem div_moll_integral (m : ℕ) (h : R2 → ℝ) (hh : Continuous h)
    (hhc : HasCompactSupport h) :
    ∫ y, divMoll m h y = ∫ y, h y := by
  unfold divMoll
  rw [integral_convolution _ (divBump m).integrable_normed
      (hh.integrable_of_hasCompactSupport hhc),
    (divBump m).integral_normed, ContinuousLinearMap.lsmul_apply, one_smul]

/-- Mollification commutes with directional derivatives of a compactly supported `C^1` function. -/
private theorem div_moll_fderiv (m : ℕ) (g : R2 → ℝ) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g)
    (x v : R2) : fderiv ℝ (divMoll m g) x v = divMoll m (fun y ↦ fderiv ℝ g y v) x := by
  unfold divMoll
  have hli : LocallyIntegrable ((divBump m).normed volume) volume :=
    (divBump m).integrable_normed.locallyIntegrable
  have h := hgc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hli hg x
  rw [h.fderiv, convolution_precompR_apply _ hli (hgc.fderiv ℝ) (hg.continuous_fderiv one_ne_zero)]

/-- The operator applied to the mollifications of `h` converges pointwise to the operator applied to
`h`, by dominated convergence. -/
private theorem div_tendsto_bogOp {η : R2 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (h : R2 → ℝ) (hh : Continuous h) (hhc : HasCompactSupport h) (x : R2) :
    Tendsto (fun m ↦ bogOp (n := 2) η (divMoll m h) x) atTop (𝓝 (bogOp (n := 2) η h x)) := by
  obtain ⟨Rh, hRh⟩ : ∃ R, tsupport h ⊆ closedBall (0 : R2) R :=
    hhc.isCompact.isBounded.subset_closedBall 0
  have hR : ∀ y : R2, Rh < ‖y‖ → h y = 0 := by
    intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hRh hmem
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  obtain ⟨M, hM⟩ := hh.bounded_above_of_compact_support hhc
  have hM' : ∀ y : R2, |h y| ≤ M := fun y ↦ by simpa [Real.norm_eq_abs] using hM y
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
  obtain ⟨CK, hCK⟩ := norm_bogKer_le (n := 2) hη hηc ‖x‖
  set bound : R2 → ℝ := (closedBall (0 : R2) (‖x‖ + (Rh + 1))).indicator
    (fun z ↦ M * (max CK 0 * (‖z‖ + ‖z‖ ^ (1 - ((2 : ℕ) : ℝ))))) with hbound
  have hint : Integrable bound volume := by
    rw [hbound]
    exact IntegrableOn.integrable_indicator
      ((((integrableOn_bogMajorant (n := 2) _).const_mul _).const_mul M)) measurableSet_closedBall
  unfold bogOp
  refine tendsto_integral_of_dominated_convergence bound (fun m ↦ ?_) hint (fun m ↦ ?_) ?_
  · exact (((div_moll_contDiff m h hh).continuous.comp
        (continuous_sub_left x)).aestronglyMeasurable).smul
      (aestronglyMeasurable_bogKer hη x)
  · refine Eventually.of_forall (fun z ↦ ?_)
    by_cases hz0 : divMoll m h (x - z) = 0
    · rw [hz0, zero_smul, norm_zero, hbound]
      exact Set.indicator_nonneg (fun w _ ↦ by positivity) z
    · have hxz : ‖x - z‖ ≤ Rh + 1 := by
        by_contra hc
        exact hz0 (div_moll_eq_zero m h Rh hR (x - z) (not_le.mp hc))
      have hzR : z ∈ closedBall (0 : R2) (‖x‖ + (Rh + 1)) := by
        rw [mem_closedBall, dist_zero_right]
        calc ‖z‖ = ‖x - (x - z)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
          _ ≤ ‖x‖ + (Rh + 1) := add_le_add le_rfl hxz
      rw [hbound, Set.indicator_of_mem hzR]
      by_cases hz : z = 0
      · subst hz
        simp only [bogKer, smul_zero, norm_zero]
        positivity
      · rw [norm_smul, Real.norm_eq_abs]
        calc |divMoll m h (x - z)| * ‖bogKer (n := 2) η x z‖
            ≤ M * (CK * (‖z‖ + ‖z‖ ^ (1 - ((2 : ℕ) : ℝ)))) :=
              mul_le_mul (div_moll_abs_le m h M hM' _) (hCK x le_rfl z hz) (norm_nonneg _) hM0
          _ ≤ M * (max CK 0 * (‖z‖ + ‖z‖ ^ (1 - ((2 : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hM0
  · exact Eventually.of_forall (fun z ↦ (div_moll_tendsto h hh (x - z)).smul_const _)

/-- The divergence identity before the derivative is moved: for `g` of class `C^1` with compact
support, `∑_j ((bogOp (∂_j η) g)_j + (bogOp η (∂_j g))_j) = (∫ η) g - (∫ g) η`. It is proved for the
smooth mollifications and passed to the limit. -/
private theorem div_sum_identity_C1 {η g : R2 → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (x : R2) :
    ∑ j : Fin 2, ((bogOp (n := 2) (fun y ↦ fderiv ℝ η y (e j)) g x) j
        + (bogOp (n := 2) η (fun y ↦ fderiv ℝ g y (e j)) x) j)
      = (∫ y, η y) * g x - (∫ y, g y) * η x := by
  have hgm_smooth : ∀ m, ContDiff ℝ ∞ (divMoll m g) := fun m ↦ div_moll_contDiff m g hg.continuous
  have hgm_cpt : ∀ m, HasCompactSupport (divMoll m g) := fun m ↦ div_moll_hasCompactSupport m g hgc
  have hηj : ∀ j : Fin 2, ContDiff ℝ ∞ (fun y ↦ fderiv ℝ η y (e j))
      ∧ HasCompactSupport (fun y ↦ fderiv ℝ η y (e j)) :=
    fun j ↦ ⟨(smoothCpt_fderiv_apply (n := 2) hη hηc (e j)).1,
      (smoothCpt_fderiv_apply (n := 2) hη hηc (e j)).2.1⟩
  have hgj : ∀ j : Fin 2, Continuous (fun y ↦ fderiv ℝ g y (e j))
      ∧ HasCompactSupport (fun y ↦ fderiv ℝ g y (e j)) :=
    fun j ↦ ⟨(continuous_fderiv_apply_of_contDiff_one hg hgc (e j)).1,
      (continuous_fderiv_apply_of_contDiff_one hg hgc (e j)).2.1⟩
  have hid : ∀ m : ℕ,
      ∑ j : Fin 2, ((bogOp (n := 2) (fun y ↦ fderiv ℝ η y (e j)) (divMoll m g) x) j
          + (bogOp (n := 2) η (divMoll m (fun y ↦ fderiv ℝ g y (e j))) x) j)
        = (∫ y, η y) * divMoll m g x - (∫ y, g y) * η x := by
    intro m
    rw [← div_moll_integral m g hg.continuous hgc, ← divE_bogOp hη hηc (hgm_smooth m) (hgm_cpt m) x]
    unfold divE
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    have hfun : (fun y ↦ fderiv ℝ (divMoll m g) y (e j))
        = divMoll m (fun y ↦ fderiv ℝ g y (e j)) :=
      funext (fun y ↦ div_moll_fderiv m g hg hgc y (e j))
    rw [show (EuclideanSpace.single j (1 : ℝ) : R2) = e j from rfl,
      fderiv_bogOp_apply hη hηc ((hgm_smooth m).of_le (by simp)) (hgm_cpt m) x (e j), hfun,
      PiLp.add_apply]
  have hL : Tendsto (fun m : ℕ ↦
      ∑ j : Fin 2, ((bogOp (n := 2) (fun y ↦ fderiv ℝ η y (e j)) (divMoll m g) x) j
          + (bogOp (n := 2) η (divMoll m (fun y ↦ fderiv ℝ g y (e j))) x) j)) atTop
      (𝓝 (∑ j : Fin 2, ((bogOp (n := 2) (fun y ↦ fderiv ℝ η y (e j)) g x) j
          + (bogOp (n := 2) η (fun y ↦ fderiv ℝ g y (e j)) x) j))) := by
    refine tendsto_finsetSum _ (fun j _ ↦ Tendsto.add ?_ ?_)
    · exact ((EuclideanSpace.proj j : R2 →L[ℝ] ℝ).continuous.tendsto _).comp
        (div_tendsto_bogOp (hηj j).1 (hηj j).2 g hg.continuous hgc x)
    · exact ((EuclideanSpace.proj j : R2 →L[ℝ] ℝ).continuous.tendsto _).comp
        (div_tendsto_bogOp hη hηc _ (hgj j).1 (hgj j).2 x)
  have hRt : Tendsto (fun m : ℕ ↦ (∫ y, η y) * divMoll m g x - (∫ y, g y) * η x) atTop
      (𝓝 ((∫ y, η y) * g x - (∫ y, g y) * η x)) :=
    ((div_moll_tendsto g hg.continuous x).const_mul _).sub tendsto_const_nhds
  exact tendsto_nhds_unique (hL.congr (fun m ↦ hid m)) hRt

/-- The divergence identity of the Bogovskii operator: for a smooth compactly supported `φ₀` of mass
one and `E` of class `C^1` with compact support, `div (bogB φ₀ E) = E - (∫ E) φ₀`. -/
private theorem div2_bogB_C1 {φ₀ E : R2 → ℝ} (hφ : ContDiff ℝ ∞ φ₀) (hφc : HasCompactSupport φ₀)
    (hφ1 : ∫ y, φ₀ y = 1) (hE : ContDiff ℝ 1 E) (hEc : HasCompactSupport E) (x : R2) :
    div2 (bogB φ₀ E) x = E x - (∫ y, E y) * φ₀ x := by
  have hdiff : DifferentiableAt ℝ (bogOp (n := 2) φ₀ E) x :=
    ((contDiff_bogOp_nat 1 hφ hφc hE hEc).differentiable one_ne_zero).differentiableAt
  rw [bogB_eq_bogOp, div2_eq_divE hdiff]
  unfold divE
  have hsum : ∑ j : Fin 2, (fderiv ℝ (bogOp (n := 2) φ₀ E) x (EuclideanSpace.single j (1 : ℝ))) j
      = ∑ j : Fin 2, ((bogOp (n := 2) (fun y ↦ fderiv ℝ φ₀ y (e j)) E x) j
          + (bogOp (n := 2) φ₀ (fun y ↦ fderiv ℝ E y (e j)) x) j) := by
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [show (EuclideanSpace.single j (1 : ℝ) : R2) = e j from rfl,
      fderiv_bogOp_apply hφ hφc hE hEc x (e j), PiLp.add_apply]
  rw [hsum, div_sum_identity_C1 hφ hφc hE hEc x, hφ1, one_mul]

end BogovskiiOperatorStatement

/-- Lemma 3.1 (c). For a unit bump `φ₀`, `R > 0` and `E` of class `C^k` vanishing outside radius
`R`, the operator `bogB φ₀ E` is `C^k` with the derivative rule, vanishes outside the convex hull of
the supports and outside radius `max R (1/2)`, satisfies
`‖(bogB φ₀ E)_j‖_{C^k} ≤ CkR φ₀ k R ‖E‖_{C^k}`, and for `k ≥ 1` has divergence `E - (∫ E) φ₀`. -/
theorem BogovskiiOperatorStatement.proof : BogovskiiOperatorStatement := by
  intro φ₀ hφ k R E hR hE hE0
  obtain ⟨hφs, -, hφt, hφ1⟩ := id hφ
  have hφc : HasCompactSupport φ₀ :=
    (isCompact_closedBall (0 : R2) (1 / 2)).of_isClosed_subset (isClosed_tsupport φ₀)
      (hφt.trans Metric.ball_subset_closedBall)
  have hEc : HasCompactSupport E :=
    Planar.BogovskiiOperatorStatement.c31_hasCompactSupport_of_vanish hE0
  have hE1 : 1 ≤ k → ContDiff ℝ 1 E := fun hk ↦ hE.of_le (by exact_mod_cast hk)
  refine ⟨fun j ↦ Planar.BogovskiiOperatorStatement.contDiff_bogB_apply k hφs hφc hE hEc j,
    fun hk i j x ↦ Planar.BogovskiiOperatorStatement.pd_bogB_apply_eq hφs hφc (hE1 hk) hEc i j x,
    fun x hx ↦ Planar.BogovskiiOperatorStatement.bogB_eq_zero_of_notMem_convexHull hφt hx,
    fun x hx ↦ Planar.BogovskiiOperatorStatement.bogB_eq_zero_of_norm_gt hφt hE0 hx,
    fun j ↦ Planar.BogovskiiOperatorStatement.cnorm_bogB_le hφ hR hE hE0 j,
    fun hk x ↦ Planar.BogovskiiOperatorStatement.div2_bogB_C1 hφs hφc hφ1 (hE1 hk) hEc x⟩

end AffineCore.Planar
