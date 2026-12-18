/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Layer.Phase
public import BoussinesqBlowup.Layer.Propagator
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# Amplitudes of a ring layer

The amplitude law of a ring layer and its conjugation to the planar law. `ampGenRing_apply` reads
off the ring law `Θ' = σ a ŵ`, `ŵ' = σ b Θ + μ ŵ`. Measuring the vorticity amplitude by `e^{-I} ŵ`,
with `I = ∫ μ`, gives the conjugated propagator `Rtil`, which solves the planar law with
coefficients `a e^{I}` and `b e^{-I}` (`Rtil_prop`), keeps the growth (`Rtil_design`) and costs at
most `e^{2 ∫ |μ|}` in norm (`Rhat_le_Rtil`).

We also define the solution operator `solOp` and the Duhamel integral `duhamel` of the ring layer
equations on presentations, prove the first-order equations they solve (`solOp_hasDerivWithinAt`,
`duhamel_hasDerivWithinAt`), and transfer the planar amplitude bounds of Lemma 4.4 through the
hypotheses `HabRing` and `HabSelDip` (`norm_rtil_le_burnin`, `propagator_growth_le`).

## How it works

The term `μ ŵ` is the stretching of the vorticity as the radius of the node changes, at the rate
`μ = ṙ_c / r_c`, and the planar amplitude lemmas do not know it. With `w̃ = e^{-I} ŵ` it cancels:
`w̃' = e^{-I} (ŵ' - μ ŵ) = σ b e^{-I} Θ` and `Θ' = σ a e^{I} w̃`. So we package the conjugated pair
as a planar amplitude system (`NodeRecipeKin.ampKin`), turn the ring hypotheses into the planar
ones (`HabRing.toK`, `HabSelDip.toK`) and use the planar bounds for `Rtil` as they stand. Under
`DressHyp` the stretching integrates to at most `10⁻⁷` over the window, so the conjugated
coefficients `ac` and `bc` differ from `a` and `b` by factors within about `10⁻⁷` of `1`, and `Rhat`
is at most `e^{2·10⁻⁷}` times `Rtil` in norm. Book chapter 14, "A wave on the ring" and "The reduced
ring field", derives the ring law and the conjugation.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

/-- The dressing of a ring recipe: its coefficients `a` and `b` are the planar `a0` and `b0` up to
relative errors at most `εring`, and the stretching rate is continuous with total variation
`∫ |μ| ≤ 10⁻⁷` over the window. -/
structure DressHyp {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ M B)
    (εring : ℝ) : Prop where
  /-- The relative error bound is nonnegative. -/
  εring_nonneg : 0 ≤ εring
  /-- `a = a0 (1 + εa)` with `|εa| ≤ εring` on the window. -/
  dress_a : ∀ t ∈ Icc B.tIn B.τ, ∃ εa : ℝ, |εa| ≤ εring ∧ R.a t = R.a0 t * (1 + εa)
  /-- `b = b0 (1 + εb)` with `|εb| ≤ εring` on the window. -/
  dress_b : ∀ t ∈ Icc B.tIn B.τ, ∃ εb : ℝ, |εb| ≤ εring ∧ R.b t = R.b0 t * (1 + εb)
  /-- The stretching rate is integrable on the window. -/
  mu_int : IntervalIntegrable B.mu volume B.tIn B.τ
  /-- The stretching rate is continuous on the window. -/
  mu_cont : ContinuousOn B.mu (Icc B.tIn B.τ)
  /-- The total stretching `∫ |μ|` over the window is at most `10⁻⁷`. -/
  mu_small : ∫ t in B.tIn..B.τ, |B.mu t| ≤ 1e-7

/-- The ring generator entry by entry: the first entry of `ampGenRing σa σb μ v` is `σa v 1` and the
second is `σb v 0 + μ v 1`. -/
theorem ampGenRing_apply (σa σb μ : ℝ) (v : R2) :
    ampGenRing σa σb μ v 0 = σa * v 1 ∧ ampGenRing σa σb μ v 1 = σb * v 0 + μ * v 1 := by
  obtain ⟨h0, h1⟩ := Layer.ampGen_opNorm_apply_aux σa σb v
  constructor <;> simp [ampGenRing, e, h0, h1]; ring

/-- The accumulated stretching `imu` has derivative `μ` within the window, for continuous `μ`. -/
theorem Rtil_prop_aux_imu {g : RingGeom} (B : NodeBackground g)
    (hμ : ContinuousOn B.mu (Icc B.tIn B.τ)) (t : ℝ) :
    HasDerivWithinAt B.imu (B.mu t) (Icc B.tIn B.τ) t := by
  by_cases ht : t ∈ Icc B.tIn B.τ
  swap
  · -- Off the closed window every function has every derivative within it.
    exact HasFDerivWithinAt.of_notMem_closure (by rwa [closure_Icc])
  have : Fact (t ∈ Icc B.tIn B.τ) := ⟨ht⟩
  change HasDerivWithinAt (fun τ ↦ ∫ s in B.tIn..τ, B.mu s) (B.mu t) (Icc B.tIn B.τ) t
  exact intervalIntegral.integral_hasDerivWithinAt_right (a := B.tIn) (b := t)
    ((hμ.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1) (s := Icc B.tIn B.τ)
    (t := Icc B.tIn B.τ) (hμ.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hμ.continuousWithinAt ht)

/-- Scalars pull out of the rank-one map `proj 1 ⊗ e 1`. -/
theorem Rtil_prop_aux_E1 (c : ℝ) :
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (c • e 1)
      = c • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1) := by
  ext v i
  fin_cases i <;> simp [e]; ring

/-- Derivative of the diagonal conjugation `diag(1, e^{-I(τ)})`, namely `-μ e^{-I}` on the second
entry. -/
private theorem Rtil_prop_aux_L {g : RingGeom} (B : NodeBackground g)
    (hμ : ContinuousOn B.mu (Icc B.tIn B.τ)) (t : ℝ) :
    HasDerivWithinAt (fun τ ↦ ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp (-B.imu τ) • e 1) :
          R2 →L[ℝ] R2))
      ((Real.exp (-B.imu t) * -B.mu t) •
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1))
      (Icc B.tIn B.τ) t := by
  have h := (((Rtil_prop_aux_imu B hμ t).neg.exp).smul_const
    ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1))).const_add
    ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0))
  have heq : (fun τ ↦ ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp (-B.imu τ) • e 1) :
          R2 →L[ℝ] R2))
      = fun τ ↦ (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        Real.exp (-B.imu τ) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1) := by
    funext τ; rw [Rtil_prop_aux_E1]
  rw [heq]
  exact h

/-- The conjugated propagator `Rtil` is the propagator of the planar generator `σ ampGen` with
coefficients `ac = a e^{I}` and `bc = b e^{-I}`, for every continuous stretching rate. -/
theorem Rtil_prop {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ M B)
    (hμ : ContinuousOn B.mu (Icc B.tIn B.τ)) :
    Layer.IsLinPropagator (fun t ↦ B.sigma κ • Layer.ampGen (R.ac t) (R.bc t))
      (Icc B.tIn B.τ) R.Rtil := by
  constructor
  · intro s hs
    have h0 := R.prop.init s hs
    ext v i
    simp only [NodeRecipeKin.Rtil, h0]
    fin_cases i <;> simp [e, ← Real.exp_add]
  · intro s hs t ht
    have hR := R.prop.eqn s hs t ht
    have hM := hR.clm_comp (hasDerivWithinAt_const t (Icc B.tIn B.τ)
      ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp (B.imu s) • e 1)))
    have h := (Rtil_prop_aux_L B hμ t).clm_comp hM
    unfold NodeRecipeKin.Rtil
    refine h.congr_deriv ?_
    ext v i
    fin_cases i <;>
      simp [Layer.ampGen, ampGenRing, NodeRecipeKin.ac, NodeRecipeKin.bc, e, Real.exp_neg] <;>
        field_simp; ring

/-- Conjugation keeps the growth: the first entry of `Rtil t tIn (e 0)` is `growth t` and the second
is `whatDc t`. -/
theorem Rtil_design {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) :
    ∀ t : ℝ, R.Rtil t B.tIn (e 0) 0 = R.growth t ∧ R.Rtil t B.tIn (e 0) 1 = R.whatDc t := by
  intro t
  have h0 : ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp (B.imu B.tIn) • e 1) :
        R2 →L[ℝ] R2)
        (e 0) = e 0 := by
    ext i
    fin_cases i <;> simp [e]
  constructor
  · simp only [NodeRecipeKin.Rtil, NodeRecipeKin.growth, ContinuousLinearMap.comp_apply, h0]
    simp [e]
  · simp only [NodeRecipeKin.Rtil, NodeRecipeKin.whatDc, NodeRecipeKin.whatD,
        ContinuousLinearMap.comp_apply,
      h0]
    simp [e, mul_comm]

/-- The diagonal map `diag(1, e^c)` has norm at most `e^{|c|}`. -/
theorem Rhat_le_Rtil_aux_diag (c : ℝ) :
    ‖((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp c • e 1) : R2 →L[ℝ] R2)‖
      ≤ Real.exp |c| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro v
  have h0 : ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp c • e 1) :
        R2 →L[ℝ] R2) v 0 = v 0 := by
    simp [e]
  have h1 : ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp c • e 1) : R2 →L[ℝ] R2) v 1
        = Real.exp c * v 1 := by
    simp [e]; ring
  rw [Layer.ampGen_opNorm_norm2_aux, Layer.ampGen_opNorm_norm2_aux v, h0, h1]
  have hK : 1 ≤ Real.exp |c| := Real.one_le_exp (abs_nonneg c)
  have hc : Real.exp c ≤ Real.exp |c| := Real.exp_le_exp.mpr (le_abs_self c)
  have hle : v 0 ^ 2 + (Real.exp c * v 1) ^ 2 ≤ Real.exp |c| ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hK)
        (by positivity : (0 : ℝ) ≤ Real.exp |c| + 1))
      (sq_nonneg (v 0)), mul_nonneg (mul_nonneg (sub_nonneg.2 hc)
      (by positivity : (0 : ℝ) ≤ Real.exp |c| + Real.exp c)) (sq_nonneg (v 1))]
  calc Real.sqrt (v 0 ^ 2 + (Real.exp c * v 1) ^ 2)
      ≤ Real.sqrt (Real.exp |c| ^ 2 * (v 0 ^ 2 + v 1 ^ 2)) := Real.sqrt_le_sqrt hle
    _ = Real.exp |c| * Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

/-- The diagonal maps `diag(1, e^c)` and `diag(1, e^{-c})` are inverse. -/
theorem Rhat_le_Rtil_aux_cancel (c : ℝ) :
    ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp c • e 1) :
          R2 →L[ℝ] R2).comp
      ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp (-c) • e 1))
      = ContinuousLinearMap.id ℝ R2 := by
  ext v i
  fin_cases i <;> simp only [Fin.isValue, e, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.add_comp, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.proj_apply, map_smul, PiLp.single_eq_same, one_smul,
      ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne, zero_smul, smul_zero, add_zero,
      zero_ne_one, zero_add, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one,
      mul_zero, ContinuousLinearMap.id_apply, Fin.mk_one]
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- The accumulated stretching at any time of the window is at most the total `∫ |μ|` in absolute
value. -/
private theorem Rhat_le_Rtil_aux_imu {g : RingGeom} (B : NodeBackground g)
    (hμ : IntervalIntegrable B.mu volume B.tIn B.τ) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    |B.imu t| ≤ ∫ τ in B.tIn..B.τ, |B.mu τ| := by
  unfold NodeBackground.imu
  calc |∫ s in B.tIn..t, B.mu s| ≤ ∫ s in B.tIn..t, |B.mu s| :=
        intervalIntegral.abs_integral_le_integral_abs ht.1
    _ ≤ ∫ s in B.tIn..B.τ, |B.mu s| :=
        intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (Filter.Eventually.of_forall fun x ↦ abs_nonneg _) hμ.abs

/-- The ring propagator costs at most the conjugation factors: `‖Rhat t s‖ ≤ e^{2 ∫ |μ|} ‖Rtil t s‖`
for all times of the window. -/
theorem Rhat_le_Rtil {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ M B)
    (hμ : IntervalIntegrable B.mu volume B.tIn B.τ) :
    ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ,
      ‖R.Rhat t s‖ ≤ Real.exp (2 * ∫ τ in B.tIn..B.τ, |B.mu τ|) * ‖R.Rtil t s‖ := by
  intro s hs t ht
  have h1 := (Rhat_le_Rtil_aux_diag (B.imu t)).trans
    (Real.exp_le_exp.mpr (Rhat_le_Rtil_aux_imu B hμ t ht))
  have h2 := (Rhat_le_Rtil_aux_diag (-B.imu s)).trans
    (Real.exp_le_exp.mpr ((abs_neg (B.imu s)).le.trans (Rhat_le_Rtil_aux_imu B hμ s hs)))
  have hcan : ∀ c : ℝ, ∀ w : R2,
      ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp c • e 1) : R2 →L[ℝ] R2)
        (((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
          (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp (-c) • e 1) :
            R2 →L[ℝ] R2) w) = w :=
    fun c w ↦ by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        DFunLike.congr_fun (Rhat_le_Rtil_aux_cancel c) w
  have hfac : R.Rhat t s =
      ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp (B.imu t) • e 1) :
          R2 →L[ℝ] R2).comp
      ((R.Rtil t s).comp
        ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
          (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight
            (Real.exp (-B.imu s) • e 1))) := by
    ext1 v
    simp only [NodeRecipeKin.Rtil, ContinuousLinearMap.comp_apply]
    rw [hcan (B.imu s) v, hcan (B.imu t)]
  have hn : ‖R.Rhat t s‖ ≤
      ‖((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp (B.imu t) • e 1) :
          R2 →L[ℝ] R2)‖ *
      (‖R.Rtil t s‖ * ‖((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
          (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp (-B.imu s) • e 1) :
            R2 →L[ℝ] R2)‖) := by
    rw [hfac]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
  have hR : 0 ≤ ‖R.Rtil t s‖ := norm_nonneg _
  have hJ : 0 ≤ Real.exp (∫ τ in B.tIn..B.τ, |B.mu τ|) := (Real.exp_pos _).le
  calc ‖R.Rhat t s‖ ≤ _ := hn
    _ ≤ Real.exp (∫ τ in B.tIn..B.τ, |B.mu τ|) *
        (‖R.Rtil t s‖ * Real.exp (∫ τ in B.tIn..B.τ, |B.mu τ|)) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hR) (mul_nonneg hR (norm_nonneg _)) hJ
    _ = Real.exp (2 * ∫ τ in B.tIn..B.τ, |B.mu τ|) * ‖R.Rtil t s‖ := by
          rw [two_mul, Real.exp_add]; ring

/-- Solution of the ring amplitude law started at time `s` from envelopes `gθ` and `gω`, carried
back along the linear flow: the swirl envelope and `νl` times the vorticity envelope at time `t`. -/
@[expose] def solOpPair {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (νl : ℝ)
    (gθ gω : R2 → ℝ) (s t : ℝ) : (R2 → ℝ) × (R2 → ℝ) :=
  (fun x ↦ R.Rhat t s ((gθ (R.backLabel t s x)) • e 0 + (gω (R.backLabel t s x) / νl) • e 1) 0,
   fun x ↦ νl * R.Rhat t s ((gθ (R.backLabel t s x)) • e 0 + (gω (R.backLabel t s x) / νl) • e 1) 1)

/-- The solution operator on presentations: each mode `(l, q)` of the presentation `P` at time `s`
is evolved by `solOpPair` with `νl = ν(N) l`. -/
@[expose]
def solOp {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ M B) (N : ℝ)
    (s : ℝ) (P : Layer.Pres2) : Layer.Pres2 :=
  ⟨⟨max P.th.L P.om.L, fun l q t x ↦
      (solOpPair R (B.nu κ N * l) (P.th.coef l q s) (P.om.coef l q s) s t).1 x⟩,
   ⟨max P.th.L P.om.L, fun l q t x ↦
      (solOpPair R (B.nu κ N * l) (P.th.coef l q s) (P.om.coef l q s) s t).2 x⟩⟩

/-- Duhamel integral of a source presentation `H`: the integral from `tIn` to `t` of the solutions
started from `H` at each time `s`. -/
@[expose]
def duhamel {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ M B) (N : ℝ)
    (H : Layer.Pres2) : Layer.Pres2 :=
  ⟨⟨max H.th.L H.om.L, fun l q t x ↦ ∫ s in B.tIn..t, (solOp R N s H).th.g l q t x⟩,
   ⟨max H.th.L H.om.L, fun l q t x ↦ ∫ s in B.tIn..t, (solOp R N s H).om.g l q t x⟩⟩

/-- Swirl envelope of mode `l` evolved from time `s` to `t`. -/
@[expose]
def envTh {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ M B) (N : ℝ)
    (l : ℕ) (gθ gω : R2 → ℝ) (s t : ℝ) : R2 → ℝ :=
  (solOpPair R (B.nu κ N * l) gθ gω s t).1

/-- Vorticity envelope of mode `l` evolved from time `s` to `t`. -/
@[expose]
def envOm {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ M B) (N : ℝ)
    (l : ℕ) (gθ gω : R2 → ℝ) (s t : ℝ) : R2 → ℝ :=
  (solOpPair R (B.nu κ N * l) gθ gω s t).2

/-- The ring layer operator on the swirl part of mode `(l, q)`: transport of the oscillation and of
the envelope by the truncated background velocity, the coupling `σ a / (ν l)` to the vorticity
envelope and the phase remainder term `hθ N l RX cos Φ`. -/
@[expose]
def LmodeTh {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ M B) (N : ℝ)
    (l : ℕ) (q : Fin 2) (hθ hω : R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  -(advect (B.PMU M t) (fun y ↦ Real.sin (Layer.Pres2.phase R.X N l q t y)) x) * hθ x
    - (advect (B.PMU 1 t) hθ x) * Real.sin (Layer.Pres2.phase R.X N l q t x)
    + (B.sigma κ * R.a t / (B.nu κ N * l)) * hω x * Real.sin (Layer.Pres2.phase R.X N l q t x)
    + hθ x * (N * l) * R.RX t x * Real.cos (Layer.Pres2.phase R.X N l q t x)

/-- The ring layer operator on the vorticity part of mode `(l, q)`: transport terms, the coupling
`σ b ν l` to the swirl envelope, the stretching term `μ hω` and the phase remainder term
`-hω N l RX sin Φ`. -/
@[expose]
def LmodeOm {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ M B) (N : ℝ)
    (l : ℕ) (q : Fin 2) (hθ hω : R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  -(advect (B.PMU M t) (fun y ↦ Real.cos (Layer.Pres2.phase R.X N l q t y)) x) * hω x
    - (advect (B.PMU 1 t) hω x) * Real.cos (Layer.Pres2.phase R.X N l q t x)
    + (B.sigma κ * R.b t * (B.nu κ N * l)) * hθ x * Real.cos (Layer.Pres2.phase R.X N l q t x)
    + B.mu t * hω x * Real.cos (Layer.Pres2.phase R.X N l q t x)
    - hω x * (N * l) * R.RX t x * Real.sin (Layer.Pres2.phase R.X N l q t x)

/-- Hypotheses for the first-order equations of the ring layer: a well-formed background, `κ > 0`, a
positive flat gradient `A_flat`, `N > 0`, `M ≥ 1`, and continuous coefficients `a`, `b` and
stretching rate. -/
structure FirstOrderHypRing {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (N : ℝ) : Prop where
  /-- The background is well formed. -/
  wf : B.WellFormed
  /-- `κ` is positive. -/
  kappa_pos : 0 < κ
  /-- The flat value `A_flat` of the background is positive. -/
  Aflat_pos : 0 < B.Aflat
  /-- The frequency scale is positive. -/
  N_pos : 0 < N
  /-- `M ≥ 1`. -/
  one_le_M : 1 ≤ M
  /-- The coefficients `a`, `b` and the rate `mu` of the background are continuous on the stage. -/
  cont : ContinuousOn R.a (Icc B.tIn B.τ) ∧ ContinuousOn R.b (Icc B.tIn B.τ) ∧
    ContinuousOn B.mu (Icc B.tIn B.τ)

/-- A ring recipe as a `LayerKin`, the damping `mu` coming from the node. -/
abbrev NodeRecipeKin.layerKin {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) :
    Layer.LayerKin :=
  ⟨B.toBackground, κ, M, R.Xt, R.Phi, R.Rhat, fun t ↦
    ampGenRing (B.sigma κ * R.ad t) (B.sigma κ * R.bd t) (B.mu t),
    R.ad, R.bd, B.mu, R.phase, R.flow, R.prop, fun _ v ↦ ampGenRing_apply _ _ _ v⟩

/-- The hypotheses as the planar kit's `LayerKin.Hyp` for the ring recipe. -/
private theorem FirstOrderHypRing.toK {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    {R : NodeRecipeKin κ M B} {N : ℝ}
    (h : FirstOrderHypRing R N) : R.layerKin.Hyp N :=
  ⟨h.wf.tIn_lt, NodeBackground.WellFormed.continuousOn_D h.wf,
    fun t ht ↦ (NodeBackground.WellFormed.differentiableAt_U_zero h.wf t ht).hasFDerivAt,
      h.wf.restU,
    h.kappa_pos, h.Aflat_pos, h.N_pos, h.cont⟩

/-- The frozen packet velocity paired with the background swirl gradient is `-p_l(ξ, G) gω sin Φ`.
-/
theorem inner_uFr_G {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (N : ℝ) (l : ℕ) (q : Fin 2) (gω : R2 → ℝ) (t : ℝ) (x : R2) :
    inner ℝ (Layer.uFr (R.xi N t) l (Layer.Pres2.phase R.X N l q t) gω x) (B.G t) =
      -(Layer.pCoef l (R.xi N t) (B.G t) * gω x * Real.sin (Layer.Pres2.phase R.X N l q t x)) := by
  simp only [Layer.uFr, Layer.pCoef, real_inner_smul_left]
  ring

/-- The ring generator as a combination of three rank-one maps with coefficients `a`, `b` and `μ`.
-/
theorem ampGenRing_eq (a b μ : ℝ) :
    ampGenRing a b μ =
      a • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (e 0) : R2 →L[ℝ] R2)
      + b • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (e 1) : R2 →L[ℝ] R2)
      + μ • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (e 1) : R2 →L[ℝ] R2) := by
  ext v i
  fin_cases i <;> simp [ampGenRing, Layer.ampGen, e, smul_smul, mul_comm]

/-- Time derivative of the Duhamel vorticity envelope of mode `l`: the source plus `ν l σ b` times
the swirl integral, `μ` times the vorticity integral, minus its advection by the velocity gradient
at the node. -/
theorem timeRows_duhamelStep_ring_s_pot_2_aux_duhPDE {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (N : ℝ) (h : FirstOrderHypRing R N) (l : ℕ) (hl : 1 ≤ l)
    (hθ hω : ℝ → R2 → ℝ)
    (hhθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ hθ z.1 z.2) (Icc B.tIn B.τ ×ˢ univ))
    (hhω : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ hω z.1 z.2) (Icc B.tIn B.τ ×ˢ univ)) :
    ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
      HasDerivWithinAt (fun τ ↦ ∫ s in B.tIn..τ, envTh R N l (hθ s) (hω s) s τ x)
        (hθ t x + (B.sigma κ * R.a t / (B.nu κ N * l)) *
          (∫ s in B.tIn..t, envOm R N l (hθ s) (hω s) s t x)
          - advect (fun y ↦ B.D t y) (fun y ↦ ∫ s in B.tIn..t, envTh R N l (hθ s) (hω s) s t y) x)
        (Icc B.tIn B.τ) t ∧
      HasDerivWithinAt (fun τ ↦ ∫ s in B.tIn..τ, envOm R N l (hθ s) (hω s) s τ x)
        (hω t x + (B.nu κ N * l * (B.sigma κ * R.b t)) *
          (∫ s in B.tIn..t, envTh R N l (hθ s) (hω s) s t x)
          + B.mu t * (∫ s in B.tIn..t, envOm R N l (hθ s) (hω s) s t x)
          - advect (fun y ↦ B.D t y) (fun y ↦ ∫ s in B.tIn..t, envOm R N l (hθ s) (hω s) s t y) x)
        (Icc B.tIn B.τ) t :=
  R.layerKin.hasDerivWithinAt_integral_env N h.toK l hl hθ hω hhθ hhω

/-- First-order equations on the ring: the solution `solOp R N s P` started at time `s` from a
smooth presentation solves the ring layer equations, its swirl and vorticity having time derivative
the sum over modes of `LmodeTh` and `LmodeOm`. -/
theorem solOp_hasDerivWithinAt {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (N : ℝ) (h : FirstOrderHypRing R N) (P : Layer.Pres2) (s : ℝ) (hs : s ∈ Icc B.tIn B.τ)
    (hsm : ∀ l q, ContDiff ℝ ∞ (P.th.coef l q s) ∧ ContDiff ℝ ∞ (P.om.coef l q s))
    (h0 : ∀ q, P.th.coef 0 q s = 0 ∧ P.om.coef 0 q s = 0) :
    ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
      HasDerivWithinAt (fun τ ↦ Layer.Pres2.realTh R.X N (solOp R N s P) τ x)
        (∑ l ∈ Finset.range (max P.th.L P.om.L + 1), ∑ q : Fin 2,
          LmodeTh R N l q ((solOp R N s P).th.g l q t) ((solOp R N s P).om.g l q t) t x)
        (Icc B.tIn B.τ) t ∧
      HasDerivWithinAt (fun τ ↦ Layer.Pres2.realOm R.X N (solOp R N s P) τ x)
        (∑ l ∈ Finset.range (max P.th.L P.om.L + 1), ∑ q : Fin 2,
          LmodeOm R N l q ((solOp R N s P).th.g l q t) ((solOp R N s P).om.g l q t) t x)
        (Icc B.tIn B.τ) t :=
  R.layerKin.hasDerivWithinAt_realTh_solOp N h.toK P s hs hsm h0

/-- First-order equations on the ring with a source: the Duhamel integral of a smooth source
presentation `H` solves the ring layer equations with source `H`. -/
theorem duhamel_hasDerivWithinAt {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (N : ℝ) (h : FirstOrderHypRing R N) (H : Layer.Pres2)
    (hsm : ∀ l q, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.th.coef l q z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ H.om.coef l q z.1 z.2) (Icc B.tIn B.τ ×ˢ univ))
    (h0 : ∀ q, ∀ s ∈ Icc B.tIn B.τ, H.th.coef 0 q s = 0 ∧ H.om.coef 0 q s = 0) :
    ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2,
      HasDerivWithinAt (fun τ ↦ Layer.Pres2.realTh R.X N (duhamel R N H) τ x)
        (Layer.Pres2.realTh R.X N H t x +
          ∑ l ∈ Finset.range (max H.th.L H.om.L + 1), ∑ q : Fin 2,
            LmodeTh R N l q ((duhamel R N H).th.g l q t) ((duhamel R N H).om.g l q t) t x)
        (Icc B.tIn B.τ) t ∧
      HasDerivWithinAt (fun τ ↦ Layer.Pres2.realOm R.X N (duhamel R N H) τ x)
        (Layer.Pres2.realOm R.X N H t x +
          ∑ l ∈ Finset.range (max H.th.L H.om.L + 1), ∑ q : Fin 2,
            LmodeOm R N l q ((duhamel R N H).th.g l q t) ((duhamel R N H).om.g l q t) t x)
        (Icc B.tIn B.τ) t :=
  R.layerKin.hasDerivWithinAt_realTh_duhamel N h.toK H hsm h0

/-- The amplitude hypotheses of Lemma 4.4 on the ring, in terms of the conjugated coefficients `ac`,
`bc` and amplitudes `growth`, `whatDc`: the four time windows of the stage (burn-in, cooperative
growth up to `tv`, the manoeuvre up to `T`, the coast up to `th`, the tail), with the sign, size and
integral bounds of each window, `0 < ψ0 ≤ 0.01` and `ρnext ≥ 42`. -/
structure HabRing {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ M B)
    (ψ0 ρnext tv T th : ℝ) : Prop where
  /-- The times are ordered, `tIn < tv < T ≤ th ≤ τ`. -/
  times : B.tIn < tv ∧ tv < T ∧ T ≤ th ∧ th ≤ B.τ
  /-- The burn-in `[tIn, tIn + 2/σ]` ends before `tv`, where `σ = B.sigma κ`. -/
  burnin_le : B.tIn + 2 / B.sigma κ ≤ tv
  /-- The tilt satisfies `0 < ψ₀ ≤ 0.01`. -/
  psi0_range : 0 < ψ0 ∧ ψ0 ≤ 0.01
  /-- The rate `σ = B.sigma κ` is positive. -/
  sigma_pos : 0 < B.sigma κ
  /-- The ratio to the next step satisfies `ρnext ≥ 42`. -/
  rho_ge : 42 ≤ ρnext
  /-- `36 ρnext^(-1/2)/ψ₀ + 0.018 ψ₀ ≤ log 2 / 2`. -/
  smallness : 36 * ρnext ^ (-(1 / 2 : ℝ)) / ψ0 + 0.018 * ψ0 ≤ Real.log 2 / 2
  /-- The rate `mu` of the background is continuous on the stage. -/
  mu_cont : ContinuousOn B.mu (Icc B.tIn B.τ)
  /-- The conjugated coefficients `ac` and `bc` are continuous on the stage. -/
  cont : ContinuousOn R.ac (Icc B.tIn B.τ) ∧ ContinuousOn R.bc (Icc B.tIn B.τ)
  /-- On the whole stage `ac > 0`. -/
  a_pos : ∀ t ∈ Icc B.tIn B.τ, 0 < R.ac t
  /-- On the whole stage `ac ≤ 1.32`. -/
  a_le : ∀ t ∈ Icc B.tIn B.τ, R.ac t ≤ 1.32
  /-- On the whole stage the growth is positive. -/
  growth_pos : ∀ t ∈ Icc B.tIn B.τ, 0 < R.growth t
  /-- Cooperative growth: `ac > 0` on `[tIn, tv]`. -/
  h1_a : ∀ t ∈ Icc B.tIn tv, 0 < R.ac t
  /-- Cooperative growth: `bc > 0` on `[tIn, tv)` and `bc tv = 0`. -/
  h1_b : (∀ t ∈ Ico B.tIn tv, 0 < R.bc t) ∧ R.bc tv = 0
  /-- Cooperative growth: `whatDc ≤ (0.32/ψ₀) growth` on `[tIn, tv]`. -/
  h1_sup : ∀ t ∈ Icc B.tIn tv, R.whatDc t ≤ (0.32 / ψ0) * R.growth t
  /-- After the burn-in and up to `tv`: `whatDc ≥ 0.619 growth`. -/
  h1_inf : ∀ t ∈ Icc (B.tIn + 2 / B.sigma κ) tv, 0.619 * R.growth t ≤ R.whatDc t
  /-- During the burn-in `ac ≤ 3/2` and `|bc| ≤ 3/2`. -/
  h1' : ∀ t ∈ Icc B.tIn (B.tIn + 2 / B.sigma κ), R.ac t ≤ 3 / 2 ∧ |R.bc t| ≤ 3 / 2
  /-- Manoeuvre `[tv, T]`: `bc ≤ 0`. -/
  h2_sign : ∀ t ∈ Icc tv T, R.bc t ≤ 0
  /-- Manoeuvre `[tv, T]`: `ac ≤ 1.3 ψ₀²` and `|bc| ≤ 0.36`. -/
  h2_size : ∀ t ∈ Icc tv T, R.ac t ≤ 1.3 * ψ0 ^ 2 ∧ |R.bc t| ≤ 0.36
  /-- The manoeuvre lasts at most `1.60` in slow time, `σ ψ₀ (T - tv) ≤ 1.60`. -/
  h2_dur : B.sigma κ * ψ0 * (T - tv) ≤ 1.60
  /-- Coast `[T, th]`: `bc = 0`. -/
  h3_b : ∀ t ∈ Icc T th, R.bc t = 0
  /-- Coast: `σ ∫ ac ≤ 0.107 ψ₀²` over `[T, th]`. -/
  h3_a : B.sigma κ * ∫ t in T..th, R.ac t ≤ 0.107 * ψ0 ^ 2
  /-- Tail `[th, τ]`: `σ ∫ |bc| ≤ 36 ρnext^(-1/2)/ψ₀`. -/
  h4_b : B.sigma κ * ∫ t in th..B.τ, |R.bc t| ≤ 36 * ρnext ^ (-(1 / 2 : ℝ)) / ψ0
  /-- Tail: `σ ∫ √(ac |bc|) ≤ 2.5 ρnext^(-1/4)`. -/
  h4_ab : B.sigma κ * ∫ t in th..B.τ, Real.sqrt (R.ac t * |R.bc t|) ≤ 2.5 * ρnext ^ (-(1 / 4 : ℝ))
  /-- From `T` on: `σ ∫ ac ≤ 0.018 ψ₀` over `[T, τ]`. -/
  h4_a : B.sigma κ * ∫ t in T..B.τ, R.ac t ≤ 0.018 * ψ0
  /-- Tail: the feed `σ ∫ ac |whatDc|/|growth|` is at most `0.08 ψ₀ ρnext^(-1/2)`. -/
  h4_feed : B.sigma κ * ∫ t in th..B.τ, R.ac t * (|R.whatDc t| / |R.growth t|) ≤
    0.08 * ψ0 * ρnext ^ (-(1 / 2 : ℝ))

/-- Selection and dip hypotheses: the growth drops by at most a factor `1 - δ` with `δ < 1/2`
between `tv` and `T`, and the conjugated vorticity amplitude vanishes at `T`. -/
structure HabSelDip {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g} (R : NodeRecipeKin κ M B)
    (tv T δ : ℝ) : Prop where
  /-- The dip satisfies `0 ≤ δ < 1/2`. -/
  delta_range : 0 ≤ δ ∧ δ < 1 / 2
  /-- On `[tv, T]` the growth never drops below `1 - δ` times an earlier value. -/
  dip : ∀ s t : ℝ, tv ≤ s → s ≤ t → t ≤ T → (1 - δ) * R.growth s ≤ R.growth t
  /-- The conjugated vorticity amplitude vanishes at `T`, `whatDc T = 0`. -/
  parks : R.whatDc T = 0

/-- The conjugated amplitude system of a ring recipe as a planar `Layer.AmpKin`: coefficients `ac`,
`bc`, amplitudes `growth`, `whatDc` and propagator `Rtil`. -/
abbrev NodeRecipeKin.ampKin {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (hμ : ContinuousOn B.mu (Icc B.tIn B.τ)) : Layer.AmpKin :=
  ⟨B.tIn, B.τ, B.sigma κ, R.ac, R.bc, R.growth, R.whatDc, R.Rtil, Rtil_prop R hμ, fun t ↦
    (Rtil_design R t).1,
    fun t ↦ (Rtil_design R t).2⟩

/-- `HabRing` gives the planar hypotheses `Layer.HabK` for the conjugated amplitude system. -/
private theorem HabRing.toK {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    {R : NodeRecipeKin κ M B} {ψ0 ρnext tv T th : ℝ} (h : HabRing R ψ0 ρnext tv T th) :
      Layer.HabK (R.ampKin h.mu_cont) ψ0 ρnext tv T th :=
  ⟨h.times, h.burnin_le, h.psi0_range, h.sigma_pos, h.rho_ge, h.smallness, h.cont, h.a_pos,
      h.a_le, h.growth_pos, h.h1_a, h.h1_b, h.h1_sup, h.h1_inf, h.h1', h.h2_sign,
    h.h2_size, h.h2_dur, h.h3_b,
    h.h3_a, h.h4_b, h.h4_ab, h.h4_a, h.h4_feed⟩

/-- `HabSelDip` gives the planar hypotheses `Layer.HabDipK` for the conjugated amplitude system. -/
private theorem HabSelDip.toK {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    {R : NodeRecipeKin κ M B}
    {tv T δ : ℝ} (h : HabSelDip R tv T δ) (hμ : ContinuousOn B.mu (Icc B.tIn B.τ)) :
    Layer.HabDipK (R.ampKin hμ) tv T δ :=
  ⟨h.delta_range, h.dip, h.parks⟩

/-- While both conjugated coefficients are nonnegative, every entry of the conjugated propagator is
nonnegative. -/
theorem rtil_apply_nonneg {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (tv : ℝ) (htv : tv ≤ B.τ) (hσ : 0 ≤ B.sigma κ)
    (hμ : ContinuousOn B.mu (Icc B.tIn B.τ))
    (ha : ∀ t ∈ Icc B.tIn tv, 0 ≤ R.ac t) (hb : ∀ t ∈ Icc B.tIn tv, 0 ≤ R.bc t)
    (hac : ContinuousOn R.ac (Icc B.tIn tv)) (hbc : ContinuousOn R.bc (Icc B.tIn tv)) :
    ∀ s t : ℝ, B.tIn ≤ s → s ≤ t → t ≤ tv → ∀ i j : Fin 2, 0 ≤ R.Rtil t s (e j) i :=
  (R.ampKin hμ).coop_nonneg tv htv hσ ha hb hac hbc

/-- In the cooperative phase the conjugated propagator applied to `Y` is bounded entrywise by
`|Y|_∞ / min(growth s, whatDc s)` times the growth and vorticity amplitudes at time `t`. -/
theorem abs_rtil_apply_le {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (tv : ℝ) (htv : tv ≤ B.τ) (hσ : 0 ≤ B.sigma κ)
    (hμ : ContinuousOn B.mu (Icc B.tIn B.τ))
    (ha : ∀ t ∈ Icc B.tIn tv, 0 ≤ R.ac t) (hb : ∀ t ∈ Icc B.tIn tv, 0 ≤ R.bc t)
    (hac : ContinuousOn R.ac (Icc B.tIn tv)) (hbc : ContinuousOn R.bc (Icc B.tIn tv)) :
    ∀ s t : ℝ, B.tIn ≤ s → s ≤ t → t ≤ tv → 0 < R.growth s → 0 < R.whatDc s → ∀ Y : R2,
      |R.Rtil t s Y 0| ≤ Layer.supNorm2 Y / min (R.growth s) (R.whatDc s) * R.growth t ∧
      |R.Rtil t s Y 1| ≤ Layer.supNorm2 Y / min (R.growth s) (R.whatDc s) * R.whatDc t :=
  (R.ampKin hμ).coop_bound tv htv hσ ha hb hac hbc

/-- During the burn-in, up to `tIn + 2 / σ`, the conjugated propagator has norm at most `e³`. -/
theorem norm_rtil_le_burnin {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (ψ0 ρnext tv T th : ℝ) (hab : HabRing R ψ0 ρnext tv T th) :
    ∀ s t : ℝ, B.tIn ≤ s → s ≤ t → t ≤ B.tIn + 2 / B.sigma κ → t ≤ B.τ →
      ‖R.Rtil t s‖ ≤ Real.exp 3 :=
  (R.ampKin hab.mu_cont).burnin ψ0 ρnext tv T th hab.toK

/-- The growth and the conjugated vorticity amplitude are continuous on the window. -/
theorem continuousOn_growth_whatDc {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (hμ : ContinuousOn B.mu (Icc B.tIn B.τ)) :
    ContinuousOn R.growth (Icc B.tIn B.τ) ∧ ContinuousOn R.whatDc (Icc B.tIn B.τ) :=
  (R.ampKin hμ).later_cont

/-- The conjugated planar generator is continuous on `[tIn, tv]`. -/
theorem continuousOn_sigma_ampGen {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B) (tv : ℝ)
    (hac : ContinuousOn R.ac (Icc B.tIn tv)) (hbc : ContinuousOn R.bc (Icc B.tIn tv)) :
    ContinuousOn (fun t ↦ B.sigma κ • Layer.ampGen (R.ac t) (R.bc t)) (Icc B.tIn tv) :=
  Layer.continuousOn_smul_ampGen (B.sigma κ) hac hbc

/-- Lemma 4.4 on the ring after the burn-in: `‖Rtil t s‖ growth s ≤ 30 ψ0⁻² (1 - δ)⁻¹ growth t`,
`(1 - δ) growth s ≤ 2 growth t` and `growth t > 0`. -/
theorem propagator_growth_le {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}
    (R : NodeRecipeKin κ M B)
    (ψ0 ρnext tv T th δ : ℝ) (hab : HabRing R ψ0 ρnext tv T th) (hsel : HabSelDip R tv T δ) :
    ∀ s t : ℝ, B.tIn + 2 / B.sigma κ ≤ s → s ≤ t → t ≤ B.τ →
      ‖R.Rtil t s‖ * R.growth s ≤ 30 / ψ0 ^ 2 * (1 - δ)⁻¹ * R.growth t ∧
      (1 - δ) * R.growth s ≤ 2 * R.growth t ∧ 0 < R.growth t :=
  (R.ampKin hab.mu_cont).propagator_growth_le ψ0 ρnext tv T th δ hab.toK (hsel.toK hab.mu_cont)

end Layer
end Ring
end EulerBlowup
