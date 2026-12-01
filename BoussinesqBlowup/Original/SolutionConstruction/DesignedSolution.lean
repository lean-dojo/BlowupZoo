/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.CurlInversion.Basic
import BoussinesqBlowup.Original.Evolution.Parity
import BoussinesqBlowup.Original.Kit.MixedBounds
import BoussinesqBlowup.Original.Kit.ParamLinearOp
import BoussinesqBlowup.Original.StageStep.StepRecords.RunFacts.ParkingTime
import BoussinesqBlowup.Original.StageStep.NextStage.ChildLayer.Hypotheses
import BoussinesqBlowup.Original.Uniqueness.ClassicalWeak

import BoussinesqBlowup.Original.ReducedSystem.LandingWindows
public import BoussinesqBlowup.Original.SolutionConstruction.Readout
import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.DesignedResidual
import PDE.FDeriv.PartialDeriv
import BoussinesqBlowup.Original.Lit.PotentialTheory
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.TotallySplit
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
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.UniformSpace.Uniformizable
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The rescaling and the designed solution

Defines `GradientBlowupAt κ`, the body of the blowup statement for one buoyancy constant, and shows
that `GradientBlowup` is the body for every `κ > 0` (`gradientBlowup_iff`). `boussinesq_rescale`
passes from one `κ' > 0` to every `κ > 0` by multiplying the temperature and its force by
`κ' / κ`, which leaves the flow and the blowup time unchanged. The `designed_*` lemmas prove that
the designed fields are a classical solution with a pressure (`designed_classical`), odd
(`designed_parity`), in the Lipschitz class up to every earlier time (`designed_lipschitz`), and
start from compactly supported data at rest (`designed_data`, `designed_pair_solves`).

## The step: the solution

The tenth step of the construction turns a finished tower into the blowup solution. The designed
temperature and velocity are the sums of the layers of the tower, each switched on at its entry
time, plus the stirrer, and their Boussinesq residuals are the forces of the solution.

### Main results of the step

* `BoussinesqBlowup.SolutionConstruction.Tstar_le`: for a tower satisfying `TowerSpec` the parking
  times are bounded, `Tstar ≤ t 2 + 0.06`, every `t k` is below the blowup time `Tstar`, and
  `t k → Tstar`.
* `BoussinesqBlowup.SolutionConstruction.exists_velocity_force`: the designed residual of a
  finished tower is a smooth force. There is an odd velocity force `fu` with curl `fOmega`, and `fu`
  and `fTheta` vanish outside a fixed ball and are smooth forces on `[0, Tstar)`.
* `BoussinesqBlowup.designed_pair_solves`: the designed fields with the force `fu` solve the forced
  Boussinesq system with some pressure, are odd with odd forces, lie in the Lipschitz class up to
  every earlier time, and start from compactly supported data.
* `BoussinesqBlowup.SolutionConstruction.staircase_facts` and
  `BoussinesqBlowup.SolutionConstruction.readout_grad`: the parking times and flat values of a
  tower satisfying `TowerSpec` form a staircase, and at every `τ < Tstar` some point has
  `|∇θ| ≥ A / 2`, with `A` the height of the current step; the heights tend to infinity as
  `τ ↑ Tstar`.
* `BoussinesqBlowup.SolutionConstruction.theta_bounded` and
  `BoussinesqBlowup.SolutionConstruction.readout_vorticity`: the designed temperature is bounded on
  `[0, Tstar) × ℝ^2`, and for every `M` there are times arbitrarily close to `Tstar` at which the
  vorticity of the designed velocity exceeds `M` somewhere.
* `BoussinesqBlowup.GradientBlowupAt`, `BoussinesqBlowup.gradientBlowup_iff` and
  `BoussinesqBlowup.boussinesq_rescale`: the body of the statement for one buoyancy constant,
  `GradientBlowup` as the body for every `κ > 0`, and the passage from the body at one `κ' > 0` to
  the body at every `κ > 0`.

### How the step works

During stage `k` only the layers that have started contribute, so the series that define the
designed fields (`BoussinesqBlowup.SolutionConstruction.Designed.theta`,
`BoussinesqBlowup.SolutionConstruction.Designed.vel`) are finite sums there, and at each time before
`Tstar` the fields are smooth, odd and divergence free. The forces are the residuals `fTheta` and
`fOmega` of these fields. Every space and time derivative of the residual is bounded through an
induction over the fan of time derivatives of the layers, which makes the forces smooth on
`[0, Tstar)`, and curl inversion recovers the velocity force `fu` from `fOmega`. The readouts work
at the origin: layer `m` adds at most `3 e^(-m)` to the temperature, so the temperature stays
bounded, while at every time the gradient of the parked layers reaches half the height of the
current step of the staircase, and at the parking times the vorticity at the origin grows without
bound. Multiplying the temperature and its force by `κ' / κ` leaves the flow and the blowup time
unchanged, which gives `boussinesq_rescale`.

### Place in the proof

The step reads a tower satisfying `BoussinesqBlowup.Tower.TowerSpec` from the tower
(`BoussinesqBlowup/Tower/`), and it uses the layers (`BoussinesqBlowup/Layer/`), the tower data
(`BoussinesqBlowup/TowerData/`), the tower estimates (`BoussinesqBlowup/TowerEstimates/`), the
parity of the layers from the evolution (`BoussinesqBlowup/Evolution/`), the reduced system
(`BoussinesqBlowup/ReducedSystem/`), uniqueness (`BoussinesqBlowup/Uniqueness/`) and the background
`BoussinesqBlowup.Hypotheses` and `BoussinesqBlowup.Kit`. The Outline combines its results into
`BoussinesqBlowup.gradientBlowupAt_of_windows`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup

open Layer Tower SolutionConstruction

/-- The body of the blowup statement for one buoyancy constant `κ`: a time `T > 0`, a staircase of
heights for `T`, and a smooth odd classical solution of the forced Boussinesq system on `[0, T)`
with smooth odd forces and compactly supported data, in the Lipschitz class up to every earlier
time, whose temperature stays bounded while its gradient reaches half the height of the current
stage and the heights tend to infinity, whose vorticity is unbounded near `T`, and which is
unique among Lipschitz class solutions with the same forces and data. -/
@[expose] def GradientBlowupAt (κ : ℝ) : Prop :=
  ∃ (T : ℝ) (_ : 0 < T) (S : Staircase T)
    (θ p fθ : ℝ → R2 → ℝ) (u fu : ℝ → R2 → R2),
    ClassicalBoussinesq κ T θ p u fu fθ ∧ (∀ t ∈ Ico 0 T, InClassP (θ t) (u t)) ∧
    (∀ t ∈ Ico 0 T, InClassP (fθ t) (fu t)) ∧
    (∀ T' < T, 0 < T' → InLipschitzClass κ T' θ u fθ fu) ∧
    HasCompactSupport (θ 0) ∧ HasCompactSupport (u 0) ∧
    SmoothForce T (fun z ↦ fθ z.1 z.2) ∧ (∀ i : Fin 2, SmoothForce T (fun z ↦ (fu z.1 z.2) i)) ∧
    (∀ τ ∈ Ico 0 T, ∃ x, gradSize (θ τ) x ≥ S.A (S.stage τ) / 2) ∧
    Tendsto (fun τ ↦ S.A (S.stage τ)) (𝓝[<] T) atTop ∧
    (∃ M, ∀ τ ∈ Ico 0 T, ∀ x, |θ τ x| ≤ M) ∧
    (∀ M : ℝ, ∃ᶠ τ in 𝓝[<] T, ∃ x, |curl2 (u τ) x| ≥ M) ∧
    (∀ T' < T, 0 < T' → ∀ θ' u', InLipschitzClass κ T' θ' u' fθ fu →
        θ' 0 = θ 0 → u' 0 = u 0 → ∀ t ∈ Icc 0 T', θ' t = θ t ∧ u' t = u t)

/-- The statement is the body for every `κ > 0`. -/
theorem gradientBlowup_iff : GradientBlowup ↔ ∀ κ : ℝ, 0 < κ → GradientBlowupAt κ := by rfl

/-- The time derivative commutes with a constant factor. -/
private theorem boussinesq_rescale_aux_pdt (c : ℝ) (θ : ℝ → R2 → ℝ) (t : ℝ) (x : R2) :
    pdt (fun τ y ↦ c * θ τ y) t x = c * pdt θ t x := by
  unfold pdt
  exact derivWithin_const_mul_field c

/-- The gradient size scales by `|c|`. -/
private theorem boussinesq_rescale_aux_gradSize (c : ℝ) (g : R2 → ℝ) (x : R2) :
    gradSize (fun y ↦ c * g y) x = |c| * gradSize g x := by
  unfold gradSize
  rw [show (fun y ↦ c * g y) = c • g from rfl, fderiv_const_smul_field, Pi.smul_apply,
      norm_smul, Real.norm_eq_abs]

/-- Rescaling the temperature and its force by `c` with `κ c = κ'` keeps a solution in the
Lipschitz class, passing from the constant `κ'` to `κ`. -/
private theorem boussinesq_rescale_aux_lip {κ κ' c T' : ℝ} (hκc : κ * c = κ') {θ : ℝ → R2 → ℝ}
    {u : ℝ → R2 → R2}
    {fθ : ℝ → R2 → ℝ} {fu : ℝ → R2 → R2} (h : InLipschitzClass κ' T' θ u fθ fu) :
    InLipschitzClass κ T' (fun t x ↦ c * θ t x) u (fun t x ↦ c * fθ t x) fu := by
  obtain ⟨hlip, ⟨M, hM⟩, ⟨G, hG⟩, hdiv, hθae, hweak⟩ := h
  refine ⟨?_, ⟨max M (|c| * M), fun t ht ↦ ?_⟩, ⟨max G (|c| * G), fun t ht x ↦ ?_⟩, hdiv, ?_, ?_⟩
  · set L : ℝ × R2 →L[ℝ] ℝ × R2 :=
      ContinuousLinearMap.prodMap (c • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ R2)
    have hfun : (fun z : ℝ × R2 ↦ (c * θ z.1 z.2, u z.1 z.2)) =
        L ∘ (fun z : ℝ × R2 ↦ (θ z.1 z.2, u z.1 z.2)) := by
      rfl
    rw [hfun]
    intro x hx
    obtain ⟨K, t, ht, hKt⟩ := hlip hx
    exact ⟨_, t, ht, L.lipschitzWith.comp_lipschitzOnWith hKt⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hM t ht
    refine ⟨h1, h2.const_mul c, h3.trans (le_max_left _ _), ?_⟩
    have : (fun x ↦ c * θ t x) = c • θ t := rfl
    rw [this, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
        ENNReal.toReal_ofReal (abs_nonneg c)]
    exact (mul_le_mul_of_nonneg_left h4 (abs_nonneg c)).trans (le_max_right _ _)
  · obtain ⟨h1, h2⟩ := hG t ht x
    refine ⟨?_, h2.trans (le_max_left _ _)⟩
    have : (fun y ↦ c * θ t y) = c • θ t := rfl
    rw [this, fderiv_const_smul_field, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg c)).trans (le_max_right _ _)
  · filter_upwards [hθae] with z hz
    rw [boussinesq_rescale_aux_pdt, Layer.advect_const_mul, ← mul_add, hz]
  · intro φ h1 h2 h3 h4
    have := hweak φ h1 h2 h3 h4
    have hκ : ∀ a : ℝ, κ * (c * a) = κ' * a := fun a ↦ by rw [← mul_assoc, hκc]
    simp_rw [hκ]
    exact this

/-- A constant multiple of a smooth force is a smooth force. -/
private theorem boussinesq_rescale_aux_force (c T : ℝ) {F : ℝ × R2 → ℝ} (h : SmoothForce T F) :
    SmoothForce T (fun z ↦ c * F z) := by
  obtain ⟨hs, ⟨Rb, hRb⟩, hb⟩ := h
  refine ⟨contDiffOn_const.mul hs, ⟨Rb, fun t ht x hx ↦ by
    rw [hRb t ht x hx, mul_zero]⟩, fun k ↦ ?_⟩
  obtain ⟨M, hM⟩ := hb k
  refine ⟨|c| * M, fun z hz ↦ ?_⟩
  have hu : UniqueDiffOn ℝ (Ico (0 : ℝ) T ×ˢ (univ : Set R2)) :=
    (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
  have hf : ContDiffWithinAt ℝ k F (Ico 0 T ×ˢ univ) z := (hs z hz).of_le (by exact_mod_cast le_top)
  have : (fun z ↦ c * F z) = c • F := rfl
  rw [this, iteratedFDerivWithin_const_smul_apply hf hu hz, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hM z hz) (abs_nonneg c)

/-- Rescaling the temperature and its force by `c` with `κ c = κ'` turns a classical solution at
`κ'` into one at `κ`. -/
private theorem boussinesq_rescale_aux_classical {κ κ' c T : ℝ} (hκc : κ * c = κ')
    {θ p : ℝ → R2 → ℝ}
    {u fu : ℝ → R2 → R2}
    {fθ : ℝ → R2 → ℝ} (h : ClassicalBoussinesq κ' T θ p u fu fθ) :
    ClassicalBoussinesq κ T (fun t x ↦ c * θ t x) p u fu (fun t x ↦ c * fθ t x) := by
  obtain ⟨hsθ, hsu, hsp, hdiv, hen, heqθ, hequ⟩ := h
  refine ⟨contDiffOn_const.mul hsθ, hsu, hsp, hdiv, fun t ht ↦
      ⟨(hen t ht).1, (hen t ht).2.const_mul c⟩,
    fun t ht x ↦ ?_, fun t ht x i ↦ ?_⟩
  · rw [boussinesq_rescale_aux_pdt, Layer.advect_const_mul, ← mul_add, heqθ t ht x]
  · rw [hequ t ht x i, ← hκc]; ring

/-- A staircase with all heights multiplied by `c > 0` and the same stages. -/
theorem boussinesq_rescale_aux_staircase {T : ℝ} (c : ℝ) (hc : 0 < c) (S : Staircase T) :
    ∃ S' : Staircase T, (∀ τ, S'.stage τ = S.stage τ) ∧ ∀ n, S'.A n = c * S.A n := by
  refine ⟨⟨S.t, (fun n ↦ c * S.A n), S.t_zero, S.t_strictMono, S.t_lt, S.t_tendsto,
      (fun n ↦ mul_pos hc (S.A_pos n)),
    (fun q ↦ ?_)⟩, fun τ ↦ rfl, fun n ↦ rfl⟩
  filter_upwards [S.superexp q] with n hn
  have := mul_le_mul_of_nonneg_left hn hc.le
  nlinarith

/-- The rescaling of the buoyancy constant: the body of the statement at one `κ' > 0` gives it at
every `κ > 0`. -/
theorem boussinesq_rescale (κ κ' : ℝ) (hκ : 0 < κ) (hκ' : 0 < κ') (h : GradientBlowupAt κ') :
    GradientBlowupAt κ := by
  obtain ⟨T, hT, S, θ', p, fθ', u, fu, hcl, hP, hPf, hL, hcθ, hcu, hfθ, hfu, hread,
      htend, hbd, hvort, huniq⟩ := h
  set c : ℝ := κ' / κ with hc
  have hcpos : 0 < c := div_pos hκ' hκ
  have hκc : κ * c = κ' := by rw [hc]; field_simp
  have hc' : κ' * c⁻¹ = κ := by rw [hc, inv_div]; field_simp
  obtain ⟨S', hstage, hA⟩ := boussinesq_rescale_aux_staircase c hcpos S
  refine ⟨T, hT, S', fun t x ↦ c * θ' t x, p, fun t x ↦ c * fθ' t x, u, fu,
    boussinesq_rescale_aux_classical hκc hcl, ?_, ?_, fun T' hT' hT'0 ↦
      boussinesq_rescale_aux_lip hκc (hL T' hT' hT'0),
    ?_, hcu, ?_, hfu, ?_, ?_, ?_, hvort, ?_⟩
  · intro t ht; obtain ⟨h1, h2⟩ := hP t ht
    exact ⟨fun x ↦ by change c * θ' t (-x) = -(c * θ' t x); rw [h1]; ring, h2⟩
  · intro t ht; obtain ⟨h1, h2⟩ := hPf t ht
    exact ⟨fun x ↦ by change c * fθ' t (-x) = -(c * fθ' t x); rw [h1]; ring, h2⟩
  · change HasCompactSupport (fun x ↦ c * θ' 0 x)
    exact hcθ.mul_left
  · exact boussinesq_rescale_aux_force c T hfθ
  · intro τ hτ
    obtain ⟨x, hx⟩ := hread τ hτ
    refine ⟨x, ?_⟩
    rw [hA, hstage, ge_iff_le]
    have h1 : gradSize (fun y ↦ c * θ' τ y) x = |c| * gradSize (θ' τ) x :=
      boussinesq_rescale_aux_gradSize c (θ' τ) x
    change _ ≤ gradSize (fun y ↦ c * θ' τ y) x
    rw [h1, abs_of_pos hcpos]
    have := hx.le
    nlinarith
  · have : (fun τ ↦ S'.A (S'.stage τ)) = fun τ ↦ c * S.A (S.stage τ) := by funext τ; rw [hA, hstage]
    rw [this]; exact htend.const_mul_atTop hcpos
  · obtain ⟨M, hM⟩ := hbd
    exact ⟨|c| * M, fun τ hτ x ↦ by
      change |c * θ' τ x| ≤ _; rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          (hM τ hτ x) (abs_nonneg c)⟩
  · intro T' hT' hT'0 θ'' u'' hL'' h0θ h0u t ht
    have hL2 : InLipschitzClass κ' T' (fun t x ↦ c⁻¹ * θ'' t x) u''
        (fun t x ↦ c⁻¹ * (c * fθ' t x)) fu :=
      boussinesq_rescale_aux_lip hc' hL''
    have hff : (fun t x ↦ c⁻¹ * (c * fθ' t x)) = fθ' := by
      funext t x; rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
    rw [hff] at hL2
    have h0' : (fun x ↦ c⁻¹ * θ'' 0 x) = θ' 0 := by
      funext x; rw [h0θ]; change c⁻¹ * (c * θ' 0 x) =
          θ' 0 x; rw [← mul_assoc, inv_mul_cancel₀ hcpos.ne', one_mul]
    obtain ⟨h1, h2⟩ := huniq T' hT' hT'0 (fun t x ↦ c⁻¹ * θ'' t x) u'' hL2 h0' h0u t ht
    refine ⟨?_, h2⟩
    funext x
    have := congrFun h1 x
    change θ'' t x = c * θ' t x
    have h3 : c⁻¹ * θ'' t x = θ' t x := this
    rw [← h3, ← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]

/-- A multiple of a rotated gradient is divergence free. -/
private theorem designed_classical_aux_div_perpGrad (c : ℝ) (f : R2 → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : R2) :
    div2 (fun y ↦ c • perpGrad f y) x = 0 := by
  have hpdc : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i f) := fun i ↦
    (hf.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const
  have hpd : ∀ i : Fin 2, Differentiable ℝ (pd i f) := fun i ↦ (hpdc i).differentiable (by simp)
  have h0 : (fun y ↦ (c • perpGrad f y) 0) = fun y ↦ (-c) * pd 1 f y := by
    funext y; simp [perpGrad, e]
  have h1 : (fun y ↦ (c • perpGrad f y) 1) = fun y ↦ c * pd 0 f y := by funext y; simp [perpGrad, e]
  unfold div2
  rw [h0, h1]
  have e0 : pd 0 (fun y ↦ (-c) * pd 1 f y) x = (-c) * pd 0 (pd 1 f) x := by
    rw [pd_mul (differentiableAt_const _) (hpd 1 x)]
    simp [pd]
  have e1 : pd 1 (fun y ↦ c * pd 0 f y) x = c * pd 1 (pd 0 f) x := by
    rw [pd_mul (differentiableAt_const _) (hpd 0 x)]
    simp [pd]
  rw [e0, e1, lerayQ_ker_auxPdComm f hf 0 1 x]; ring

/-- The layer `m` of the tower during stage `k`: its velocity is smooth with curl the layer
vorticity and divergence zero and is square integrable, and its temperature is smooth with compact
support. -/
private theorem designed_classical_aux_layer {κ : ℝ} {Pr : Profiles} (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k : ℕ) (τ : ℝ)
    (hτ : τ ∈ Ico (T.t k) (T.t (k + 1)))
    (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k + 1) :
    ContDiff ℝ ∞ (T.uL m τ) ∧ ContDiff ℝ ∞ (T.θL m τ) ∧ HasCompactSupport (T.θL m τ) ∧
    (∀ x, curl2 (T.uL m τ) x = T.omL m τ x) ∧ (∀ x, div2 (T.uL m τ) x = 0) ∧
    MemLp (T.uL m τ) 2 volume := by
  have hP := Lit.potential_theory_R2
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have hm0 : m ≠ 0 := by omega
  have hτ2 : τ ≤ T.t (k + 2) := hτ.2.le.trans (hmono (by omega))
  have ht' : T.t (k + 2) ∈ T.I (k + 2) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, ⟨R, hKin, hAmp, K, hS4, hG, -⟩, -⟩ :=
    hT.older (k + 2) (by omega) (T.t (k + 2)) ht' m hm1 (by omega)
  obtain ⟨tv, hSO⟩ := hT.sizes (k + 2) (by omega) (T.t (k + 2)) ht' m hm1 (by omega) R hKin
  obtain ⟨hDsel, hrun⟩ := hT.run (k + 1) (by omega)
  have htin : T.tIn m ≤ τ := (hmono (show m - 1 ≤ k by omega)).trans hτ.1
  have hera : τ ∈ Icc (T.bg m (T.t (k + 2))).tIn (T.bg m (T.t (k + 2))).τ := ⟨htin, hτ2⟩
  have hreal := hrun.realised m hm1 (by omega) R hKin τ ⟨htin, hτ2⟩
  set ζ := Layer.omegaLayer Pr (T.P m) R (T.N (m - 1)) τ
  have hueq : T.uL m τ = biotSavart ζ := funext fun y ↦ (hreal y).2.2
  have hωeq : T.omL m τ = ζ := funext fun y ↦ (hreal y).2.1
  have hθeq : T.θL m τ = Layer.thetaLayer Pr (T.P m) R (T.N (m - 1)) τ := funext fun y ↦ (hreal y).1
  have hN : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right hm0]
  have hthr : Layer.NthrUniform Pr (T.P m).β (Cg (T.P m).β) ≤ (T.P m).N := by
    rw [← hN]; exact (hNuni _ (T.P m).β_pos).trans (hT.thresholds m hm1)
  have hcutall := Layer.nthrUniform_spec Pr (T.P m).β (Cg (T.P m).β) (T.P m) rfl hthr R K
      (T.N (m - 1)) hG hS4 hAmp
  have hslice : ∀ (F : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if (T.bg m (T.t (k + 2))).tIn ≤ z.1 then
      F z.1 z.2 else 0) (Iic (T.bg m (T.t (k + 2))).τ ×ˢ univ) → ContDiff ℝ ∞ (F τ) := by
    intro F hcut
    have hcomp :
        ContDiffOn ℝ ∞ ((fun z : ℝ × R2 ↦ if (T.bg m (T.t (k + 2))).tIn ≤
          z.1 then F z.1 z.2 else 0) ∘
        fun y : R2 ↦ (τ, y)) univ :=
      hcut.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y _ ↦
        ⟨show τ ≤ T.t (k + 2) from hτ2, mem_univ _⟩)
    have h2 : ContDiffOn ℝ ∞ (F τ) univ := hcomp.congr fun y _ ↦ by grind
    exact contDiffOn_univ.1 h2
  have hsmω : ContDiff ℝ ∞ ζ := hslice _ hcutall.2.2.1
  have hsmθ : ContDiff ℝ ∞ (T.θL m τ) := by rw [hθeq]; exact hslice _ hcutall.2.1
  obtain ⟨Rχ, hRχ⟩ : ∃ r, tsupport Pr.χc ⊆ Metric.closedBall (0 : R2) r :=
    (Pr.hχc.compact : IsCompact (tsupport Pr.χc)).isBounded.subset_closedBall 0
  set ρ := max (max ((T.P m).gammaStar * (T.P m).ell) Rχ) 0 + 1 with hρ
  have hsuppω : tsupport ζ ⊆ Metric.ball (0 : R2) ρ := by
    refine (hSO.supp_om τ hera).trans ?_
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    rcases hx with h | h
    · have := Metric.mem_closedBall.1 h; rw [dist_zero_right] at this; rw [hρ]
      linarith [le_max_left ((T.P m).gammaStar * (T.P m).ell) Rχ,
          le_max_left (max ((T.P m).gammaStar * (T.P m).ell) Rχ) 0]
    · have := Metric.mem_closedBall.1 (hRχ h); rw [dist_zero_right] at this; rw [hρ]
      linarith [le_max_right ((T.P m).gammaStar * (T.P m).ell) Rχ,
          le_max_left (max ((T.P m).gammaStar * (T.P m).ell) Rχ) 0]
  have hcsω : HasCompactSupport ζ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) ρ)
      ((subset_tsupport _).trans (hsuppω.trans Metric.ball_subset_closedBall))
  have hcsθ : HasCompactSupport (T.θL m τ) := by
    rw [hθeq]
    exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) _)
      ((subset_tsupport _).trans (hSO.supp_th τ hera))
  obtain ⟨hNPsm, -, -⟩ := hP.newtonian ζ hsmω hcsω
  have husm : ContDiff ℝ ∞ (biotSavart ζ) := by
    have hpd : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i (newtonPotential ζ)) := fun i ↦
      (hNPsm.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const
    change ContDiff ℝ ∞ (perpGrad (newtonPotential ζ))
    unfold perpGrad
    exact ((hpd 1).neg.smul contDiff_const).add ((hpd 0).smul contDiff_const)
  have hmean : ∫ y, ζ y = 0 := hSO.meanZero τ hera
  have hρpos : 0 < ρ := by positivity
  have hL2 : MemLp (biotSavart ζ) 2 volume := by
    obtain ⟨C, hC⟩ := biotSavart_memLp hP ρ hρpos
    obtain ⟨M, hM⟩ : ∃ M, ∀ y, |ζ y| ≤ M := by
      obtain ⟨M, hM⟩ := hsmω.continuous.norm.bddAbove_range_of_hasCompactSupport hcsω.norm
      exact ⟨M, fun y ↦ by simpa [Real.norm_eq_abs] using hM (Set.mem_range_self y)⟩
    exact (hC ζ hsmω hsuppω hmean M hM).1
  refine ⟨by rw [hueq]; exact husm, hsmθ, hcsθ, fun x ↦ ?_, fun x ↦ ?_, by rw [hueq]; exact hL2⟩
  · rw [hueq, hωeq]; exact biotSavart_curl hP ζ hsmω hcsω x
  · rw [hueq]; exact biotSavart_div hP ζ hsmω hcsω x
/-- Curl and divergence of a finite sum of differentiable fields are the sums. -/
private theorem designed_classical_aux_curl_finsum (G : ℕ → R2 → R2) (s : Finset ℕ) (x : R2)
    (hG : ∀ m ∈ s, Differentiable ℝ (G m)) :
    curl2 (fun y ↦ ∑ m ∈ s, G m y) x = ∑ m ∈ s, curl2 (G m) x ∧
    div2 (fun y ↦ ∑ m ∈ s, G m y) x = ∑ m ∈ s, div2 (G m) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [curl2, div2, pd]
  | insert a s ha ih =>
    have hGa : Differentiable ℝ (G a) := hG a (Finset.mem_insert_self a s)
    have hGs : ∀ m ∈ s, Differentiable ℝ (G m) := fun m hm ↦ hG m (Finset.mem_insert_of_mem hm)
    obtain ⟨ih1, ih2⟩ := ih hGs
    have hS : Differentiable ℝ (fun y ↦ ∑ m ∈ s, G m y) := by fun_prop
    simp only [Finset.sum_insert ha]
    have hc : ∀ j : Fin 2, ∀ u : R2 → R2, Differentiable ℝ u → Differentiable ℝ (fun y ↦ (u y) j) :=
      fun j u hu ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).differentiable.comp hu
    have hsplit : ∀ j : Fin 2, (fun y ↦ (G a y + ∑ m ∈ s, G m y) j) = fun y ↦
        (G a y) j + (∑ m ∈ s, G m y) j := by
      norm_num
    constructor
    · rw [← ih1]
      unfold curl2 pd
      rw [hsplit 1, hsplit 0, fderiv_fun_add ((hc 1 _ hGa) x) ((hc 1 _ hS) x),
          fderiv_fun_add ((hc 0 _ hGa) x) ((hc 0 _ hS) x)]
      simp only [add_apply]; ring
    · rw [← ih2]
      unfold div2 pd
      rw [hsplit 0, hsplit 1, fderiv_fun_add ((hc 0 _ hGa) x) ((hc 0 _ hS) x),
          fderiv_fun_add ((hc 1 _ hGa) x) ((hc 1 _ hS) x)]
      simp only [add_apply]; ring

/-- During stage `k` the series over the layers that have started is the finite sum over
`m ≤ k + 1`. -/
private theorem designed_classical_aux_finsum {F' : Type*} [AddCommMonoid F'] [TopologicalSpace F']
    {κ : ℝ} {Pr : Profiles} (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T)
    (k : ℕ) (τ : ℝ)
    (hτ : τ ∈ Ico (T.t k) (T.t (k + 1))) (f : ℕ → F') :
    (∑' m, if T.tIn m ≤ τ then f m else 0) = ∑ m ∈ Finset.range (k + 2), f m := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  rw [tsum_eq_sum (s := Finset.range (k + 2)) (fun m hm ↦ ?_)]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [ite_eq_left]
    unfold TowerData.tIn
    exact (hmono (show m - 1 ≤ k by have := Finset.mem_range.1 hm; omega)).trans hτ.1
  · rw [ite_eq_right]
    unfold TowerData.tIn
    exact not_le.2 (lt_of_lt_of_le hτ.2 (hmono (by have := Finset.mem_range.not.1 hm; omega)))

/-- The designed fields at each time of `[0, T*)`: the velocity is smooth, divergence free and
square integrable with curl the designed vorticity, and the temperature is smooth, compactly
supported and square integrable. -/
private theorem designed_classical_aux_fields {κ : ℝ} {Pr : Profiles} (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (τ : ℝ) (hτ : τ ∈ Ico 0 T.Tstar) :
    ContDiff ℝ ∞ (SolutionConstruction.Designed.vel T τ) ∧
    (∀ x, curl2 (SolutionConstruction.Designed.vel T τ) x =
      SolutionConstruction.Designed.omega T τ x) ∧
    (∀ x, div2 (SolutionConstruction.Designed.vel T τ) x = 0) ∧
    MemLp (SolutionConstruction.Designed.vel T τ) 2 volume ∧
    ContDiff ℝ ∞ (SolutionConstruction.Designed.theta T τ) ∧
    HasCompactSupport (SolutionConstruction.Designed.theta T τ) ∧
    MemLp (SolutionConstruction.Designed.theta T τ) 2 volume := by
  classical
  obtain ⟨k, hk⟩ := readout_grad_aux_stage_exists NStar Cg T hT τ hτ
  have hτ0 : 0 ≤ τ := hτ.1
  have hL := fun m (hm1 : 1 ≤ m) (hmk : m ≤ k + 1) ↦
      designed_classical_aux_layer NStar Cg hNuni T hT k τ hk m hm1 hmk
  have hvel : SolutionConstruction.Designed.vel T τ = fun x ↦
      T.uSt τ x + ∑ m ∈ Finset.range (k + 2), T.uL m τ x := by
    funext x; unfold SolutionConstruction.Designed.vel;
        rw [designed_classical_aux_finsum NStar Cg T hT k τ hk]
  have hom : SolutionConstruction.Designed.omega T τ = fun x ↦
      T.omSt τ x + ∑ m ∈ Finset.range (k + 2),
      T.omL m τ x := by
    funext x; unfold SolutionConstruction.Designed.omega;
        rw [designed_classical_aux_finsum NStar Cg T hT k τ hk]
  have hth : SolutionConstruction.Designed.theta T τ = fun x ↦ ∑ m ∈ Finset.range (k + 2),
      T.θL m τ x := by
    funext x; unfold SolutionConstruction.Designed.theta;
        rw [designed_classical_aux_finsum NStar Cg T hT k τ hk]
  have hH : ContDiff ℝ ∞ Pr.H := Pr.hH.smooth
  have hpdH : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i Pr.H) := fun i ↦
    (hH.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const
  have hpg_sm : ContDiff ℝ ∞ (perpGrad Pr.H) := by
    unfold perpGrad
    exact ((hpdH 1).neg.smul contDiff_const).add ((hpdH 0).smul contDiff_const)
  have hst_sm : ContDiff ℝ ∞ (T.uSt τ) := by fun_prop [TowerData.uSt]
  have hst_curl : ∀ x, curl2 (T.uSt τ) x = T.omSt τ x := fun x ↦
    SolutionConstruction.designed_vorticity_at_parking_aux_curl_smul_perpGrad _ _ x hH
  have hst_div : ∀ x, div2 (T.uSt τ) x = 0 := fun x ↦ designed_classical_aux_div_perpGrad _ _ hH x
  have hst_cs : HasCompactSupport (T.uSt τ) := by
    have hHc : HasCompactSupport Pr.H := Pr.hH.compact
    have hpg : HasCompactSupport (perpGrad Pr.H) := by
      refine HasCompactSupport.of_support_subset_isCompact hHc ?_
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hnot
      apply hx
      have h0 : ∀ i : Fin 2, pd i Pr.H x = 0 := by
        intro i
        have : fderiv ℝ Pr.H x = 0 := fderiv_of_notMem_tsupport ℝ hnot
        simp [pd, this]
      simp [perpGrad, h0]
    refine HasCompactSupport.of_support_subset_isCompact hpg ?_
    intro x hx
    rw [Function.mem_support] at hx
    apply subset_tsupport
    rw [Function.mem_support]
    intro h0
    apply hx
    change deriv T.ψ τ • perpGrad Pr.H x = 0
    rw [h0, smul_zero]
  have hb_u : T.uL 0 τ = perpGrad (T.basePsi τ) := funext fun x ↦ hT.base.u0 τ hτ0 x
  have hψb : ContDiff ℝ ∞ (T.basePsi τ) := by
    have h1 : ContDiff ℝ ∞ fun x : R2 ↦ Real.cos (inner ℝ (T.xi 0 τ) x) :=
      Real.contDiff_cos.comp (innerSL ℝ (T.xi 0 τ)).contDiff
    have h2 : ContDiff ℝ ∞ fun x : R2 ↦ Pr.χ0 (rot (-(T.ψ τ)) x) :=
      Pr.hχ.smooth.comp (stepFacts_suppliers_aux_rot_contDiff _)
    have : T.basePsi τ = fun x ↦ -(T.Om0 τ / T.base.N0 ^ 2) * Real.cos (inner ℝ (T.xi 0 τ) x) *
        Pr.χ0 (rot (-(T.ψ τ)) x) := rfl
    rw [this]
    exact (contDiff_const.mul h1).mul h2
  have hpdb : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i (T.basePsi τ)) := fun i ↦
    (hψb.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const
  have hb_sm : ContDiff ℝ ∞ (T.uL 0 τ) := by
    rw [hb_u]; unfold perpGrad
    exact ((hpdb 1).neg.smul contDiff_const).add ((hpdb 0).smul contDiff_const)
  have hb_curl : ∀ x, curl2 (T.uL 0 τ) x = T.omL 0 τ x := fun x ↦ (hT.base.om0 τ hτ0 x).symm
  have hb_div : ∀ x, div2 (T.uL 0 τ) x = 0 := by
    intro x; rw [hb_u]
    have := designed_classical_aux_div_perpGrad 1 (T.basePsi τ) hψb x
    simpa using this
  obtain ⟨Rχ0, hRχ0⟩ : ∃ r, tsupport Pr.χ0 ⊆ Metric.closedBall (0 : R2) r :=
    (Pr.hχ.compact : IsCompact (tsupport Pr.χ0)).isBounded.subset_closedBall 0
  have hcut0 : ∀ (G : R2 → ℝ), (∀ x, Pr.χ0 (rot (-(T.ψ τ)) x) = 0 → G x = 0) →
      HasCompactSupport G := by
    intro G hG
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) Rχ0) ?_
    intro x hx
    rw [Function.mem_support] at hx
    have hχx : Pr.χ0 (rot (-(T.ψ τ)) x) ≠ 0 := fun h ↦ hx (hG x h)
    have := hRχ0 (subset_tsupport _ (Function.mem_support.2 hχx))
    rw [Metric.mem_closedBall, dist_zero_right,
        TowerEstimates.TowerData.siteJets_base_aux_norm_rot] at this
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hb_θcs : HasCompactSupport (T.θL 0 τ) := by
    apply hcut0; intro x hx; rw [hT.base.theta0 τ hτ0 x, hx, mul_zero]
  have hb_θsm : ContDiff ℝ ∞ (T.θL 0 τ) := by
    have : T.θL 0 τ = fun x ↦
        T.base.Theta0 * Real.sin (inner ℝ (T.xi 0 τ) x) * Pr.χ0 (rot (-(T.ψ τ)) x) :=
      funext fun x ↦ hT.base.theta0 τ hτ0 x
    rw [this]
    exact (contDiff_const.mul (Real.contDiff_sin.comp (innerSL ℝ (T.xi 0 τ)).contDiff)).mul
      (Pr.hχ.smooth.comp (stepFacts_suppliers_aux_rot_contDiff _))
  have hb_ψcs : HasCompactSupport (T.basePsi τ) := by
    apply hcut0; intro x hx
    change -(T.Om0 τ / T.base.N0 ^ 2) * Real.cos (inner ℝ (T.xi 0 τ) x) *
        Pr.χ0 (rot (-(T.ψ τ)) x) = 0
    rw [hx, mul_zero]
  have hb_ucs : HasCompactSupport (T.uL 0 τ) := by
    rw [hb_u]
    refine HasCompactSupport.of_support_subset_isCompact hb_ψcs ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    apply hx
    have h0 : ∀ i : Fin 2, pd i (T.basePsi τ) x = 0 := by
      intro i
      have : fderiv ℝ (T.basePsi τ) x = 0 := fderiv_of_notMem_tsupport ℝ hnot
      simp [pd, this]
    simp [perpGrad, h0]
  have hall : ∀ m ∈ Finset.range (k + 2), ContDiff ℝ ∞ (T.uL m τ) ∧
      (∀ x, curl2 (T.uL m τ) x = T.omL m τ x) ∧
      (∀ x, div2 (T.uL m τ) x = 0) ∧ MemLp (T.uL m τ) 2 volume ∧ ContDiff ℝ ∞ (T.θL m τ) ∧
      HasCompactSupport (T.θL m τ) := by
    intro m hm
    have hmk : m ≤ k + 1 := by have := Finset.mem_range.1 hm; omega
    rcases Nat.eq_zero_or_pos m with h0 | hm1
    · subst h0
      exact ⟨hb_sm, hb_curl, hb_div,
          hb_sm.continuous.memLp_of_hasCompactSupport hb_ucs, hb_θsm, hb_θcs⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hL m hm1 hmk
      exact ⟨h1, h4, h5, h6, h2, h3⟩
  have hdiff : ∀ m ∈ Finset.range (k + 2), Differentiable ℝ (T.uL m τ) := fun m hm ↦
    (hall m hm).1.differentiable (by simp)
  have hSdiff : Differentiable ℝ (fun y ↦ ∑ m ∈ Finset.range (k + 2), T.uL m τ y) := by fun_prop
  have hstd : Differentiable ℝ (T.uSt τ) := hst_sm.differentiable (by simp)
  have hθcs : HasCompactSupport (SolutionConstruction.Designed.theta T τ) := by
    rw [hth]
    have key : ∀ s : Finset ℕ, (∀ m ∈ s, HasCompactSupport (T.θL m τ)) →
        HasCompactSupport (fun x ↦ ∑ m ∈ s, T.θL m τ x) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp [HasCompactSupport, tsupport]
      | insert a s ha ih =>
        have h1 : HasCompactSupport (T.θL a τ) := hs a (Finset.mem_insert_self a s)
        have h2 := ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)
        have : (fun x ↦ ∑ m ∈ insert a s, T.θL m τ x) = fun x ↦ T.θL a τ x + ∑ m ∈ s,
            T.θL m τ x := by
          grind
        rw [this]; exact h1.add h2
    exact key _ fun m hm ↦ (hall m hm).2.2.2.2.2
  have hθsm : ContDiff ℝ ∞ (SolutionConstruction.Designed.theta T τ) := by
    rw [hth]; exact ContDiff.sum fun m hm ↦ (hall m hm).2.2.2.2.1
  refine ⟨?_, fun x ↦ ?_, fun x ↦ ?_, ?_, hθsm, hθcs,
      hθsm.continuous.memLp_of_hasCompactSupport hθcs⟩
  · rw [hvel]; exact hst_sm.add (ContDiff.sum fun m hm ↦ (hall m hm).1)
  · rw [hvel, hom, (Tower.wf_base_aux_curl_div_add _ _ hstd hSdiff x).1,
      (designed_classical_aux_curl_finsum _ _ x hdiff).1, hst_curl x]
    simp only
    congr 1
    exact Finset.sum_congr rfl fun m hm ↦ (hall m hm).2.1 x
  · rw [hvel, (Tower.wf_base_aux_curl_div_add _ _ hstd hSdiff x).2,
        (designed_classical_aux_curl_finsum _ _ x hdiff).2,
      hst_div x, zero_add]
    exact Finset.sum_eq_zero fun m hm ↦ (hall m hm).2.2.1 x
  · rw [hvel]
    refine (hst_sm.continuous.memLp_of_hasCompactSupport hst_cs).add ?_
    have : (fun x ↦ ∑ m ∈ Finset.range (k + 2), T.uL m τ x) = ∑ m ∈ Finset.range (k + 2),
        T.uL m τ := by funext y; simp
    rw [this]
    exact memLp_finsetSum' _ fun m hm ↦ (hall m hm).2.2.2.1
/-- The designed temperature and flow, with a velocity force `fu` whose curl is the vorticity
force, solve the forced Boussinesq system with some pressure on `[0, T*)`. -/
theorem designed_classical {κ : ℝ} {Pr : Profiles} (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T)
    (fu : ℝ → R2 → R2) (hfu : ∀ t ∈ Ico 0 T.Tstar, ∀ x, curl2 (fu t) x =
      SolutionConstruction.Designed.fOmega T t x)
    (hfu_sm : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ fu z.1 z.2 i) (Ico 0 T.Tstar ×ˢ univ))
    (hθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ SolutionConstruction.Designed.theta T z.1 z.2)
      (Ico 0 T.Tstar ×ˢ univ))
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ SolutionConstruction.Designed.vel T z.1 z.2)
      (Ico 0 T.Tstar ×ˢ univ)) :
    ∃ p : ℝ → R2 → ℝ,
      ClassicalBoussinesq κ T.Tstar (SolutionConstruction.Designed.theta T) p
        (SolutionConstruction.Designed.vel T) fu
        (SolutionConstruction.Designed.fTheta T) := by
  classical
  have hred1 : T.StateRed 1 := (hT.state 1 le_rfl).1
  have hT0 : 0 < T.Tstar := by
    obtain ⟨hbdd, -, -, -⟩ := SolutionConstruction.Tstar_le NStar Cg T hT
    have h1 : T.t 1 ≤ T.Tstar := le_ciSup hbdd 1
    have : T.t 0 < T.t 1 := hred1.t_mono (show (0 : ℕ) ≤ 1 by norm_num)
        (show (1 : ℕ) ≤ 1 from le_rfl) (by norm_num)
    rw [hred1.t_zero] at this
    linarith
  set θ := SolutionConstruction.Designed.theta T
  set u := SolutionConstruction.Designed.vel T
  set Om := SolutionConstruction.Designed.omega T
  have hF := fun t (ht : t ∈ Ico 0 T.Tstar) ↦
      designed_classical_aux_fields NStar Cg hNuni T hT t ht
  have slice : ∀ {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (G : ℝ × R2 → F'),
      ContDiffOn ℝ ∞ G (Ico 0 T.Tstar ×ˢ univ) → ∀ t ∈ Ico 0 T.Tstar,
        ContDiff ℝ ∞ (fun x ↦ G (t, x)) := by
    intro F' _ _ G hG t ht
    have := hG.comp (contDiffOn_const.prodMk contDiffOn_id) (fun (y : R2) (_ : y ∈ univ) ↦
        (⟨ht, mem_univ _⟩ : (t, y) ∈ Ico 0 T.Tstar ×ˢ univ))
    exact contDiffOn_univ.1 this
  have huc : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ u z.1 z.2 i) (Ico 0 T.Tstar ×ˢ univ) :=
    fun i ↦ contDiffOn_euclidean.1 hu i
  have slab : ∀ (G : ℝ × R2 → ℝ), ContDiffOn ℝ ∞ G (Ico 0 T.Tstar ×ˢ univ) → ∀ T₂ < T.Tstar,
      ContDiffOn ℝ ∞ G (Icc 0 T₂ ×ˢ univ) := fun G hG T₂ hT₂ ↦
    hG.mono (prod_mono (Icc_subset_Ico_right hT₂) subset_rfl)
  set A : ℝ → R2 → R2 := fun t x ↦ (κ * θ t x) • (e 1 : R2) with hA
  set Pv : ℝ → R2 → R2 := fun t x ↦ WithLp.toLp 2 fun i : Fin 2 ↦
      pdt (fun τ y ↦ (u τ y) i) t x with hPv
  set Av : ℝ → R2 → R2 := fun t x ↦ WithLp.toLp 2 fun i : Fin 2 ↦
      advect (u t) (fun y ↦ (u t y) i) x with hAv
  set g : ℝ → R2 → R2 := fun t x ↦ A t x + fu t x - (Pv t x + Av t x) with hg
  have hA_sm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ A z.1 z.2) (Ico 0 T.Tstar ×ˢ univ) := by fun_prop
  have hfu_sm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ fu z.1 z.2) (Ico 0 T.Tstar ×ˢ univ) :=
    contDiffOn_euclidean.2 fun i ↦ hfu_sm i
  have hPv_sm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Pv z.1 z.2) (Ico 0 T.Tstar ×ˢ univ) := by
    refine contDiffOn_euclidean.2 fun i ↦ ?_
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pdt (fun τ y ↦ (u τ y) i) z.1 z.2) _
    refine Kit.contDiffOn_Ico_of_Icc T.Tstar (fun z : ℝ × R2 ↦ pdt (fun τ y ↦ (u τ y) i) z.1 z.2)
        fun τ' _ hτ' ↦ ?_
    have hT₂ : (τ' + T.Tstar) / 2 < T.Tstar := by linarith
    exact SolutionConstruction.contDiffOn_pdt (fun τ y ↦ (u τ y) i) ((τ' + T.Tstar) / 2) τ'
      (by linarith) (slab _ (huc i) _ hT₂)
  have hAv_sm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Av z.1 z.2) (Ico 0 T.Tstar ×ˢ univ) := by
    refine contDiffOn_euclidean.2 fun i ↦ ?_
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ advect (u z.1) (fun y ↦ (u z.1 y) i) z.2) _
    refine Kit.contDiffOn_Ico_of_Icc T.Tstar (fun z : ℝ × R2 ↦
        advect (u z.1) (fun y ↦ (u z.1 y) i) z.2)
      fun τ' _ hτ' ↦ ?_
    exact SolutionConstruction.contDiffOn_advect (fun τ y ↦ (u τ y) i) u τ' (slab _ (huc i) _ hτ')
      (hu.mono (prod_mono (Icc_subset_Ico_right hτ') subset_rfl))
  have hg_sm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Ico 0 T.Tstar ×ˢ univ) :=
    (hA_sm.add hfu_sm).sub (hPv_sm.add hAv_sm)
  have hcurl : ∀ t ∈ Ico 0 T.Tstar, ∀ x, curl2 (g t) x = 0 := by
    intro t ht x
    obtain ⟨hu_t, hcurl_u, hdiv_u, -, hθ_t, -, -⟩ := hF t ht
    have hA_t : ContDiff ℝ ∞ (A t) := slice (fun z ↦ A z.1 z.2) hA_sm t ht
    have hfu_t : ContDiff ℝ ∞ (fu t) := slice (fun z ↦ fu z.1 z.2) hfu_sm t ht
    have hPv_t : ContDiff ℝ ∞ (Pv t) := slice (fun z ↦ Pv z.1 z.2) hPv_sm t ht
    have hAv_t : ContDiff ℝ ∞ (Av t) := slice (fun z ↦ Av z.1 z.2) hAv_sm t ht
    have d := fun {f : R2 → R2} (h : ContDiff ℝ ∞ f) ↦ h.differentiable (by simp)
    have cA : curl2 (A t) x = κ * pd 0 (θ t) x := by
      have h1 : (fun y ↦ (A t y) 1) = fun y ↦ κ * θ t y := by funext y; simp [hA, e]
      have h0 : (fun y ↦ (A t y) 0) = fun _ ↦ (0 : ℝ) := by funext y; simp [hA, e]
      unfold curl2
      rw [h1, h0]
      have : pd 1 (fun _ : R2 ↦ (0 : ℝ)) x = 0 := by simp [pd]
      rw [this, sub_zero]
      unfold pd
      rw [fderiv_const_mul ((hθ_t.differentiable (by simp)) x)]; rfl
    have cfu : curl2 (fu t) x = SolutionConstruction.Designed.fOmega T t x := hfu t ht x
    have cAv : curl2 (Av t) x = advect (u t) (Om t) x := by
      rw [show Av t = fun y ↦ WithLp.toLp 2 fun i : Fin 2 ↦
          advect (u t) (fun z ↦ (u t z) i) y from rfl,
        curl_advect (u t) (hu_t.of_le ENat.LEInfty.out) hdiv_u x]
      congr 1
      exact funext hcurl_u
    have cPv : curl2 (Pv t) x = pdt Om t x := by
      set T₂ := (t + T.Tstar) / 2 with hT₂
      have htT₂ : t < T₂ := by rw [hT₂]; linarith [ht.2]
      have hT₂T : T₂ < T.Tstar := by rw [hT₂]; linarith [ht.2]
      have hT₂0 : 0 < T₂ := by rw [hT₂]; linarith [ht.1]
      have htI : t ∈ Icc 0 T₂ := ⟨ht.1, htT₂.le⟩
      have comm : ∀ i j : Fin 2, pd i (fun y ↦ pdt (fun τ z ↦ (u τ z) j) t y) x =
          derivWithin (fun s ↦ pd i (fun z ↦ (u s z) j) x) (Icc 0 T₂) t := by
        intro i j
        have hK := slab _ (huc j) T₂ hT₂T
        have h := Kit.iteratedFDerivWithin_eq_zero_of_flat_aux_comm1 0 T₂ hT₂0
            (fun z : ℝ × R2 ↦ u z.1 z.2 j) hK t htI x i
        have hset : (fun y ↦ pdt (fun τ z ↦ (u τ z) j) t y) = fun y ↦
            derivWithin (fun s ↦ u s y j) (Icc 0 T₂) t := by
          funext y
          have := Analysis.iteratedDerivWithin_Icc_eq_Ici (fun s ↦ u s y j) T₂ t htT₂ 1
          simp only [iteratedDerivWithin_one] at this
          unfold pdt; exact this.symm
        rw [hset]
        exact h
      unfold curl2
      rw [comm 0 1, comm 1 0]
      have hdiffble : ∀ i j : Fin 2, DifferentiableWithinAt ℝ (fun s ↦ pd i (fun z ↦ (u s z) j) x)
          (Icc 0 T₂) t := by
        intro i j
        have h :=
          (SolutionConstruction.contDiffOn_pd (fun s z ↦ (u s z) j) T₂ (slab _ (huc j) T₂ hT₂T) i)
        have hsl : ContDiffOn ℝ ∞ (fun s ↦ pd i (fun z ↦ (u s z) j) x) (Icc 0 T₂) :=
          h.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ _⟩)
        exact (hsl.differentiableOn (by simp)) t htI
      rw [← derivWithin_fun_sub (hdiffble 0 1) (hdiffble 1 0)]
      have hset2 : derivWithin (fun s ↦
          pd 0 (fun z ↦ (u s z) 1) x - pd 1 (fun z ↦ (u s z) 0) x) (Icc 0 T₂) t =
          derivWithin (fun s ↦ Om s x) (Icc 0 T₂) t := by
        apply derivWithin_congr
        · intro s hs
          have := (hF s ⟨hs.1, lt_of_le_of_lt hs.2 hT₂T⟩).2.1 x
          exact this
        · exact (hF t ht).2.1 x
      rw [hset2]
      have := Analysis.iteratedDerivWithin_Icc_eq_Ici (fun s ↦ Om s x) T₂ t htT₂ 1
      simp only [iteratedDerivWithin_one] at this
      unfold pdt; exact this
    have hsum : curl2 (g t) x = curl2 (A t) x + curl2 (fu t) x -
        (curl2 (Pv t) x + curl2 (Av t) x) := by
      have h1 := (Tower.wf_base_aux_curl_div_add (A t) (fu t) (d hA_t) (d hfu_t) x).1
      have h2 := (Tower.wf_base_aux_curl_div_add (Pv t) (Av t) (d hPv_t) (d hAv_t) x).1
      have hsub : ∀ (f k : R2 → R2), Differentiable ℝ f → Differentiable ℝ k →
          curl2 (fun y ↦ f y - k y) x = curl2 f x - curl2 k x := by
        intro f k hf hk
        have := (Tower.wf_base_aux_curl_div_add (fun y ↦ f y - k y) k (hf.sub hk) hk x).1
        simp only [sub_add_cancel] at this
        linarith
      have h3 := hsub (fun y ↦ A t y + fu t y) (fun y ↦ Pv t y + Av t y) ((d hA_t).add (d hfu_t))
          ((d hPv_t).add (d hAv_t))
      have hgt : g t = fun y ↦ (A t y + fu t y) - (Pv t y + Av t y) := rfl
      rw [hgt, h3, h1, h2]
    rw [hsum, cA, cfu, cPv, cAv]
    unfold SolutionConstruction.Designed.fOmega
    ring
  obtain ⟨p, hp_sm, hp_grad⟩ :=
    Kit.gradient_of_curl_free_param (Ico 0 T.Tstar) (convex_Ico 0 T.Tstar)
    ⟨T.Tstar / 2, by rw [interior_Ico]; exact ⟨by linarith, by linarith⟩⟩ g hg_sm hcurl
  refine ⟨p, ⟨hθ, hu, hp_sm, fun t ht ↦ (hF t ht).2.2.1, fun t ht ↦
      ⟨(hF t ht).2.2.2.1, (hF t ht).2.2.2.2.2.2⟩,
    fun t _ x ↦ rfl, fun t ht x i ↦ ?_⟩⟩
  have hgi := hp_grad t ht x i
  have : g t x i = κ * θ t x * (if i = 1 then 1 else 0) + fu t x i -
      (pdt (fun τ y ↦ (u τ y) i) t x + advect (u t) (fun y ↦ (u t y) i) x) := by
    fin_cases i <;> simp [hg, hA, hPv, hAv, e]
  rw [this] at hgi
  change pdt (fun τ y ↦ (SolutionConstruction.Designed.vel T τ y) i) t x +
      advect (SolutionConstruction.Designed.vel T t) (fun y ↦
      (SolutionConstruction.Designed.vel T t y) i) x +
      pd i (p t) x = κ * SolutionConstruction.Designed.theta T t x *
        (if i = 1 then 1 else 0) + fu t x i
  rw [hgi]; ring

/-- The base layer is odd. -/
private theorem designed_parity_aux_base {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)
    (hB : T.BaseOK)
    (s : ℝ) (hs : 0 ≤ s) :
    (∀ x, T.θL 0 s (-x) = -T.θL 0 s x) ∧ (∀ x, T.uL 0 s (-x) = -T.uL 0 s x) := by
  have hΨeven : ∀ x : R2, T.basePsi s (-x) = T.basePsi s x := by
    intro x; unfold TowerData.basePsi; rw [inner_neg_right, Real.cos_neg,
        rot_neg, Pr.hχ.even]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hB.theta0 s hs, hB.theta0 s hs, inner_neg_right, Real.sin_neg,
        rot_neg, Pr.hχ.even]; ring
  · rw [hB.u0 s hs (-x), hB.u0 s hs x]; exact Tower.wf_base_aux_perpGrad_odd _ hΨeven x

/-- Each layer of stage `k` is odd. -/
private theorem designed_parity_aux_layer {κ : ℝ} {Pr : Profiles} (NStar Cg : ℝ → ℝ)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k : ℕ) (τ : ℝ)
    (hτ : τ ∈ Ico (T.t k) (T.t (k + 1)))
    (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k + 1) :
    (∀ x, T.θL m τ (-x) = -T.θL m τ x) ∧ (∀ x, T.uL m τ (-x) = -T.uL m τ x) := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have hτ2 : τ ≤ T.t (k + 2) := hτ.2.le.trans (hmono (by omega))
  have ht' : T.t (k + 2) ∈ T.I (k + 2) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, ⟨R, hKin, -, K, hS4, -, -⟩, -⟩ :=
    hT.older (k + 2) (by omega) (T.t (k + 2)) ht' m hm1 (by omega)
  obtain ⟨hDsel, hrun⟩ := hT.run (k + 1) (by omega)
  have htin : T.tIn m ≤ τ := (hmono (show m - 1 ≤ k by omega)).trans hτ.1
  have hera : τ ∈ Icc (T.bg m (T.t (k + 2))).tIn (T.bg m (T.t (k + 2))).τ := ⟨htin, hτ2⟩
  have hreal := hrun.realised m hm1 (by omega) R hKin τ ⟨htin, hτ2⟩
  have hpar := Evolution.layer_parity Pr (T.P m) R K (T.N (m - 1)) hS4 τ hera
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [(hreal (-x)).1, (hreal x).1]; exact hpar.1 x
  · rw [(hreal (-x)).2.2, (hreal x).2.2]; exact hpar.2.2 x

/-- The designed temperature and velocity are odd at each time of `[0, T*)`. -/
private theorem designed_parity_aux_fields {κ : ℝ} {Pr : Profiles} (NStar Cg : ℝ → ℝ)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (τ : ℝ) (hτ : τ ∈ Ico 0 T.Tstar) :
    InClassP (SolutionConstruction.Designed.theta T τ) (SolutionConstruction.Designed.vel T τ) := by
  classical
  obtain ⟨k, hk⟩ := readout_grad_aux_stage_exists NStar Cg T hT τ hτ
  have hth : ∀ x, SolutionConstruction.Designed.theta T τ x = ∑ m ∈ Finset.range (k + 2),
      T.θL m τ x := by
    intro x; unfold SolutionConstruction.Designed.theta;
        rw [designed_classical_aux_finsum NStar Cg T hT k τ hk]
  have hvel : ∀ x, SolutionConstruction.Designed.vel T τ x = T.uSt τ x + ∑ m ∈ Finset.range (k + 2),
      T.uL m τ x := by
    intro x; unfold SolutionConstruction.Designed.vel;
        rw [designed_classical_aux_finsum NStar Cg T hT k τ hk]
  have hlay : ∀ m ∈ Finset.range (k + 2),
      (∀ x, T.θL m τ (-x) = -T.θL m τ x) ∧ (∀ x, T.uL m τ (-x) = -T.uL m τ x) := by
    intro m hm
    have hmk : m ≤ k + 1 := by have := Finset.mem_range.1 hm; omega
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0]; exact designed_parity_aux_base T hT.base τ hτ.1
    · exact designed_parity_aux_layer NStar Cg T hT k τ hk m hpos hmk
  have hHeven : ∀ x : R2, Pr.H (-x) = Pr.H x := fun x ↦ Pr.hH.radial _ _ (norm_neg x)
  have hst : ∀ x, T.uSt τ (-x) = -T.uSt τ x := by
    intro x; unfold TowerData.uSt; rw [Tower.wf_base_aux_perpGrad_odd _ hHeven, smul_neg]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hth, hth, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m hm ↦ (hlay m hm).1 x
  · rw [hvel, hvel, neg_add, ← Finset.sum_neg_distrib, hst]
    congr 1
    exact Finset.sum_congr rfl fun m hm ↦ (hlay m hm).2 x

/-- The designed fields are odd, and so are the forces when `fu` is. -/
private theorem designed_parity {κ : ℝ} {Pr : Profiles} (NStar Cg : ℝ → ℝ)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T)
    (fu : ℝ → R2 → R2) (hfu_odd : ∀ t ∈ Ico 0 T.Tstar, ∀ x, fu t (-x) = -fu t x) :
    (∀ t ∈ Ico 0 T.Tstar, InClassP (SolutionConstruction.Designed.theta T t)
      (SolutionConstruction.Designed.vel T t)) ∧
    (∀ t ∈ Ico 0 T.Tstar, InClassP (SolutionConstruction.Designed.fTheta T t) (fu t)) := by
  have h1 : ∀ t ∈ Ico 0 T.Tstar,
      InClassP (SolutionConstruction.Designed.theta T t) (SolutionConstruction.Designed.vel T t) :=
    fun t ht ↦ designed_parity_aux_fields NStar Cg T hT t ht
  refine ⟨h1, fun t ht ↦ ⟨fun x ↦ ?_, hfu_odd t ht⟩⟩
  have hθ := (h1 t ht).1
  have hu := (h1 t ht).2
  have hpdt : pdt (SolutionConstruction.Designed.theta T) t (-x) =
      -pdt (SolutionConstruction.Designed.theta T) t x := by
    unfold pdt
    have hev : (fun τ ↦ SolutionConstruction.Designed.theta T τ (-x)) =ᶠ[𝓝[Ici 0] t] (-fun τ ↦
        SolutionConstruction.Designed.theta T τ x) := by
      filter_upwards [inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds ht.2)] with τ hτ
      exact (h1 τ ⟨hτ.1, hτ.2⟩).1 x
    rw [hev.derivWithin_eq (hθ x), derivWithin.neg]
  have hadv : advect (SolutionConstruction.Designed.vel T t)
      (SolutionConstruction.Designed.theta T t) (-x) =
      -advect (SolutionConstruction.Designed.vel T t)
        (SolutionConstruction.Designed.theta T t) x := by
    unfold advect
    rw [hu x, CurlInversion.pd_neg_of_odd hθ, CurlInversion.pd_neg_of_odd hθ]
    simp only [PiLp.neg_apply]; ring
  unfold SolutionConstruction.Designed.fTheta
  rw [hpdt, hadv]; ring

/-- During stage `k` the series over the started layers is a finite sum. -/
private theorem designed_lipschitz_aux_gsum {κ : ℝ} {Pr : Profiles} {F' : Type*} [AddCommMonoid F']
    [TopologicalSpace F']
    (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k : ℕ) (τ : ℝ)
    (hτ : τ < T.t (k + 1)) (f : ℕ → F') :
    (∑' m, if T.tIn m ≤ τ then f m else 0) = ∑ m ∈ Finset.range (k + 2), if T.tIn m ≤
      τ then f m else 0 := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  refine tsum_eq_sum (s := Finset.range (k + 2)) (fun m hm ↦ ?_)
  rw [ite_eq_right]
  unfold TowerData.tIn
  exact not_le.2 (lt_of_lt_of_le hτ (hmono (by have := Finset.mem_range.not.1 hm; omega)))

/-- The velocity of layer `m`, switched on at its start time, is the Biot-Savart velocity of a
vorticity `G` that is jointly smooth on `[0, t (k + 2)] × ℝ^2`, of mean zero and supported in a
fixed ball, and the switched temperature is jointly smooth and vanishes outside that ball. -/
private theorem designed_lipschitz_aux_layerU {κ : ℝ} {Pr : Profiles} (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (k : ℕ) (m : ℕ) (hm1 : 1 ≤ m)
    (hmk : m ≤ k + 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ G : ℝ → R2 → ℝ,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (Icc 0 (T.t (k + 2)) ×ˢ univ) ∧
      (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn m ≤ z.1 then T.uL m z.1 z.2 i else 0)
        (Icc 0 (T.t (k + 2)) ×ˢ univ)) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn m ≤ z.1 then T.θL m z.1 z.2 else 0)
        (Icc 0 (T.t (k + 2)) ×ˢ univ) ∧
      (∀ τ ∈ Icc 0 (T.t (k + 2)), ∀ x : R2, ρ ≤ ‖x‖ →
        G τ x = 0 ∧ (if T.tIn m ≤ τ then T.θL m τ x else 0) = 0) ∧
      (∀ τ ∈ Icc 0 (T.t (k + 2)), ContDiff ℝ ∞ (G τ) ∧ tsupport (G τ) ⊆ Metric.ball 0 ρ ∧
        ∫ y, G τ y = 0 ∧
        (fun x ↦ if T.tIn m ≤ τ then T.uL m τ x else 0) = biotSavart (G τ)) := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have hm0 : m ≠ 0 := by omega
  have ht' : T.t (k + 2) ∈ T.I (k + 2) := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, ⟨R, hKin, hAmp, K, hS4, hG, -⟩, -⟩ :=
    hT.older (k + 2) (by omega) (T.t (k + 2)) ht' m hm1 (by omega)
  obtain ⟨tv, hSO⟩ := hT.sizes (k + 2) (by omega) (T.t (k + 2)) ht' m hm1 (by omega) R hKin
  obtain ⟨hDsel, hrun⟩ := hT.run (k + 1) (by omega)
  have hN : T.N m = (T.P m).N := by unfold TowerData.N; rw [ite_eq_right hm0]
  have hthr : Layer.NthrUniform Pr (T.P m).β (Cg (T.P m).β) ≤ (T.P m).N := by
    rw [← hN]; exact (hNuni _ (T.P m).β_pos).trans (hT.thresholds m hm1)
  have hcutall := Layer.nthrUniform_spec Pr (T.P m).β (Cg (T.P m).β) (T.P m) rfl hthr R K
      (T.N (m - 1)) hG hS4 hAmp
  have htin_eq : (T.bg m (T.t (k + 2))).tIn = T.tIn m := rfl
  obtain ⟨Rχ, hRχ⟩ : ∃ r, tsupport Pr.χc ⊆ Metric.closedBall (0 : R2) r :=
    (Pr.hχc.compact : IsCompact (tsupport Pr.χc)).isBounded.subset_closedBall 0
  set ρ := max (max ((T.P m).gammaStar * (T.P m).ell) Rχ) 0 + 1 with hρ
  have hρpos : 0 < ρ := by positivity
  have hρ1 : (T.P m).gammaStar * (T.P m).ell < ρ := by grind
  have hρ2 : Rχ < ρ := by grind
  set G : ℝ → R2 → ℝ := fun τ x ↦
      if T.tIn m ≤ τ then Layer.omegaLayer Pr (T.P m) R (T.N (m - 1)) τ x else 0 with hGdef
  have hsub : Icc 0 (T.t (k + 2)) ×ˢ (univ : Set R2) ⊆ Iic (T.bg m (T.t (k + 2))).τ ×ˢ univ :=
    prod_mono (fun τ hτ ↦ hτ.2) subset_rfl
  have hreal : ∀ τ, T.tIn m ≤ τ → τ ≤ T.t (k + 2) → ∀ y,
      T.θL m τ y = Layer.thetaLayer Pr (T.P m) R (T.N (m - 1)) τ y ∧
      T.omL m τ y = Layer.omegaLayer Pr (T.P m) R (T.N (m - 1)) τ y ∧
      T.uL m τ y = biotSavart (Layer.omegaLayer Pr (T.P m) R (T.N (m - 1)) τ) y :=
    fun τ h1 h2 y ↦ hrun.realised m hm1 (by omega) R hKin τ ⟨h1, h2⟩ y
  refine ⟨ρ, hρpos, G, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcutall.2.2.1.mono hsub
  · intro i
    refine ((hcutall.2.2.2 i).mono hsub).congr fun z hz ↦ ?_
    by_cases h : T.tIn m ≤ z.1
    · simp only [htin_eq, ite_eq_left h]
      rw [(hreal z.1 h hz.1.2 z.2).2.2]; rfl
    · simp only [htin_eq, ite_eq_right h]
  · refine (hcutall.2.1.mono hsub).congr fun z hz ↦ ?_
    by_cases h : T.tIn m ≤ z.1
    · simp only [htin_eq, ite_eq_left h]; rw [(hreal z.1 h hz.1.2 z.2).1]
    · simp only [htin_eq, ite_eq_right h]
  · intro τ hτ x hx
    by_cases h : T.tIn m ≤ τ
    · have hera : τ ∈ Icc (T.bg m (T.t (k + 2))).tIn (T.bg m (T.t (k + 2))).τ := ⟨h, hτ.2⟩
      constructor
      · simp only [hGdef, ite_eq_left h]
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        rcases hSO.supp_om τ hera hmem with h' | h'
        · have := Metric.mem_closedBall.1 h'; rw [dist_zero_right] at this; linarith
        · have := Metric.mem_closedBall.1 (hRχ h'); rw [dist_zero_right] at this; linarith
      · simp only [ite_eq_left h]
        rw [(hreal τ h hτ.2 x).1]
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have := Metric.mem_closedBall.1 (hSO.supp_th τ hera hmem);
            rw [dist_zero_right] at this; linarith
    · simp [hGdef, ite_eq_right h]
  · intro τ hτ
    by_cases h : T.tIn m ≤ τ
    · have hera : τ ∈ Icc (T.bg m (T.t (k + 2))).tIn (T.bg m (T.t (k + 2))).τ := ⟨h, hτ.2⟩
      have hGτ : G τ = Layer.omegaLayer Pr (T.P m) R (T.N (m - 1)) τ := by grind
      have hsl : ContDiff ℝ ∞ (G τ) :=
        Kit.paramLinearOp_contDiffOn_aux_slice 0 (T.t (k + 2)) G (hcutall.2.2.1.mono hsub) τ hτ
      rw [hGτ] at hsl
      rw [hGτ]
      refine ⟨hsl, ?_, hSO.meanZero τ hera, ?_⟩
      · refine (hSO.supp_om τ hera).trans ?_
        intro x hx'
        rw [Metric.mem_ball, dist_zero_right]
        rcases hx' with h' | h'
        · have := Metric.mem_closedBall.1 h'; rw [dist_zero_right] at this; linarith
        · have := Metric.mem_closedBall.1 (hRχ h'); rw [dist_zero_right] at this; linarith
      · funext x; simp only [ite_eq_left h]; exact (hreal τ h hτ.2 x).2.2
    · have hGτ : G τ = fun _ ↦ 0 := by funext x; simp only [hGdef, ite_eq_right h]
      rw [hGτ]
      refine ⟨contDiff_const, by simp [tsupport], by simp, ?_⟩
      rw [biotSavart_zero]
      funext x; simp only [ite_eq_right h]

/-- The base layer, the base flow and the background velocity vanish outside a fixed ball. -/
private theorem designed_lipschitz_aux_base {κ : ℝ} {Pr : Profiles} (NStar Cg : ℝ → ℝ)
    (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) :
    ∃ Rb : ℝ, ∀ τ, 0 ≤ τ → ∀ x : R2, Rb ≤ ‖x‖ → T.uL 0 τ x = 0 ∧ T.θL 0 τ x = 0 ∧
    T.uSt τ x = 0 := by
  obtain ⟨Rχ0, hRχ0⟩ : ∃ r, tsupport Pr.χ0 ⊆ Metric.closedBall (0 : R2) r :=
    (Pr.hχ.compact : IsCompact (tsupport Pr.χ0)).isBounded.subset_closedBall 0
  obtain ⟨RH, hRH⟩ : ∃ r, tsupport Pr.H ⊆ Metric.closedBall (0 : R2) r :=
    (Pr.hH.compact : IsCompact (tsupport Pr.H)).isBounded.subset_closedBall 0
  refine ⟨max Rχ0 RH + 1, fun τ hτ x hx ↦ ?_⟩
  have hxχ : Rχ0 < ‖x‖ := by linarith [le_max_left Rχ0 RH]
  have hxH : RH < ‖x‖ := by linarith [le_max_right Rχ0 RH]
  have hχ0 : ∀ y : R2, Rχ0 < ‖y‖ → Pr.χ0 (rot (-(T.ψ τ)) y) = 0 := by
    intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := Metric.mem_closedBall.1 (hRχ0 hmem)
    rw [dist_zero_right, TowerEstimates.TowerData.siteJets_base_aux_norm_rot] at this
    linarith
  have hψsupp : x ∉ tsupport (T.basePsi τ) := by
    intro hmem
    have hsub : tsupport (T.basePsi τ) ⊆ Metric.closedBall (0 : R2) Rχ0 := by
      refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra h
      apply hy
      change -(T.Om0 τ / T.base.N0 ^ 2) * Real.cos (inner ℝ (T.xi 0 τ) y) *
          Pr.χ0 (rot (-(T.ψ τ)) y) = 0
      rw [hχ0 y (not_le.1 h), mul_zero]
    have := Metric.mem_closedBall.1 (hsub hmem)
    rw [dist_zero_right] at this; linarith
  have hHsupp : x ∉ tsupport Pr.H := by
    intro hmem
    have := Metric.mem_closedBall.1 (hRH hmem)
    rw [dist_zero_right] at this; linarith
  have hpg : ∀ (F : R2 → ℝ), x ∉ tsupport F → perpGrad F x = 0 := by
    intro F hF
    have h0 : ∀ i : Fin 2, pd i F x = 0 := by
      intro i
      have : fderiv ℝ F x = 0 := fderiv_of_notMem_tsupport ℝ hF
      simp [pd, this]
    simp [perpGrad, h0]
  refine ⟨?_, ?_, ?_⟩
  · rw [hT.base.u0 τ hτ x]; exact hpg _ hψsupp
  · rw [hT.base.theta0 τ hτ x, hχ0 x hxχ, mul_zero]
  · change deriv T.ψ τ • perpGrad Pr.H x = 0
    rw [hpg _ hHsupp, smul_zero]

/-- The designed solution is in the Lipschitz class on `[0, T']` for every `T' < T*`. -/
private theorem designed_lipschitz {κ : ℝ} {Pr : Profiles} (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (fu : ℝ → R2 → R2) (p : ℝ → R2 → ℝ)
    (hsol : ClassicalBoussinesq κ T.Tstar (SolutionConstruction.Designed.theta T) p
      (SolutionConstruction.Designed.vel T) fu
      (SolutionConstruction.Designed.fTheta T))
    (hfu_sm : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ fu z.1 z.2 i) (Ico 0 T.Tstar ×ˢ univ)) :
    ∀ T' < T.Tstar, 0 < T' →
      InLipschitzClass κ T' (SolutionConstruction.Designed.theta T)
        (SolutionConstruction.Designed.vel T)
        (SolutionConstruction.Designed.fTheta T) fu := by
  have hP := Lit.potential_theory_R2
  intro T' hT'lt hT'pos
  classical
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  obtain ⟨k, hk⟩ := readout_grad_aux_stage_exists NStar Cg T hT T' ⟨hT'pos.le, hT'lt⟩
  have hkt : T' < T.t (k + 1) := hk.2
  have hk2 : T.t (k + 1) ≤ T.t (k + 2) := hmono (by omega)
  have ht0 : T.t 0 = 0 := (hT.state 1 le_rfl).1.t_zero
  have hIco : Icc 0 T' ⊆ Ico 0 T.Tstar := Icc_subset_Ico_right hT'lt
  have hS : Icc 0 T' ×ˢ (univ : Set R2) ⊆ Ico 0 T.Tstar ×ˢ univ := prod_mono hIco subset_rfl
  have hS2 : Icc 0 T' ×ˢ (univ : Set R2) ⊆ Icc 0 (T.t (k + 2)) ×ˢ univ :=
    prod_mono (Icc_subset_Icc_right (hkt.le.trans hk2)) subset_rfl
  have hτH : ∀ τ ∈ Icc 0 T', τ ∈ Icc 0 (T.t (k + 2)) :=
    fun τ hτ ↦ ⟨hτ.1, hτ.2.trans (hkt.le.trans hk2)⟩
  have hLay0 : ∀ m : ℕ, ∃ ρ : ℝ, ∃ G : ℝ → R2 → ℝ, (1 ≤ m ∧ m ≤ k + 1) → (0 < ρ ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (Icc 0 (T.t (k + 2)) ×ˢ univ) ∧
      (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn m ≤ z.1 then T.uL m z.1 z.2 i else 0)
        (Icc 0 (T.t (k + 2)) ×ˢ univ)) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn m ≤ z.1 then T.θL m z.1 z.2 else 0)
        (Icc 0 (T.t (k + 2)) ×ˢ univ) ∧
      (∀ τ ∈ Icc 0 (T.t (k + 2)), ∀ x : R2, ρ ≤ ‖x‖ →
        G τ x = 0 ∧ (if T.tIn m ≤ τ then T.θL m τ x else 0) = 0) ∧
      (∀ τ ∈ Icc 0 (T.t (k + 2)), ContDiff ℝ ∞ (G τ) ∧ tsupport (G τ) ⊆ Metric.ball 0 ρ ∧
        ∫ y, G τ y = 0 ∧
        (fun x ↦ if T.tIn m ≤ τ then T.uL m τ x else 0) = biotSavart (G τ))) := by
    intro m
    by_cases hm : 1 ≤ m ∧ m ≤ k + 1
    · obtain ⟨ρ, hρ, G, h⟩ := designed_lipschitz_aux_layerU NStar Cg hNuni T hT k m hm.1 hm.2
      exact ⟨ρ, G, fun _ ↦ ⟨hρ, h⟩⟩
    · exact ⟨0, fun _ _ ↦ 0, fun h ↦ absurd h hm⟩
  choose ρ G hLay using hLay0
  have hL := fun m (hm : m ∈ Finset.range (k + 1)) ↦
    hLay (m + 1) ⟨by omega, by have := Finset.mem_range.1 hm; omega⟩
  obtain ⟨Rb, hRb⟩ := designed_lipschitz_aux_base NStar Cg T hT
  set Rall : ℝ := (∑ m ∈ Finset.range (k + 1), ρ (m + 1)) + |Rb| + 1 with hRall
  have hρle : ∀ m ∈ Finset.range (k + 1), ρ (m + 1) ≤ Rall := by
    intro m hm
    have h1 : ρ (m + 1) ≤ ∑ m ∈ Finset.range (k + 1), ρ (m + 1) :=
      Finset.single_le_sum (f := fun m ↦ ρ (m + 1)) (fun m' hm' ↦ (hL m' hm').1.le) hm
    rw [hRall]; linarith [abs_nonneg Rb]
  have hRb_le : Rb ≤ Rall := by
    rw [hRall]
    have : 0 ≤ ∑ m ∈ Finset.range (k + 1), ρ (m + 1) := Finset.sum_nonneg fun m' hm' ↦
        (hL m' hm').1.le
    linarith [le_abs_self Rb]
  set θd := SolutionConstruction.Designed.theta T with hθd
  set ud := SolutionConstruction.Designed.vel T with hud
  set gv : ℕ → ℝ → R2 → R2 := fun m τ x ↦ if T.tIn m ≤ τ then T.uL m τ x else 0 with hgv
  set w : ℝ → R2 → R2 := fun τ x ↦ T.uSt τ x + T.uL 0 τ x with hw
  have hguard0 : ∀ τ, 0 ≤ τ → T.tIn 0 ≤ τ := fun τ hτ ↦ by unfold TowerData.tIn; simp [ht0, hτ]
  have hθsum : ∀ τ ∈ Icc 0 T', ∀ x, θd τ x = T.θL 0 τ x +
      ∑ m ∈ Finset.range (k + 1), (if T.tIn (m + 1) ≤ τ then T.θL (m + 1) τ x else 0) := by
    intro τ hτ x
    simp only [hθd, SolutionConstruction.Designed.theta]
    rw [designed_lipschitz_aux_gsum NStar Cg T hT k τ (lt_of_le_of_lt hτ.2 hkt),
        Finset.sum_range_succ',
      ite_eq_left (hguard0 τ hτ.1), add_comm]
  have husum : ∀ τ ∈ Icc 0 T', ∀ x, ud τ x = w τ x + ∑ m ∈ Finset.range (k + 1),
      gv (m + 1) τ x := by
    intro τ hτ x
    simp only [hud, SolutionConstruction.Designed.vel, hw, hgv]
    rw [designed_lipschitz_aux_gsum NStar Cg T hT k τ (lt_of_le_of_lt hτ.2 hkt),
        Finset.sum_range_succ',
      ite_eq_left (hguard0 τ hτ.1)]
    abel
  have hθsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ θd z.1 z.2) (Icc 0 T' ×ˢ univ) :=
    hsol.smoothθ.mono hS
  have husm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ud z.1 z.2) (Icc 0 T' ×ˢ univ) :=
    hsol.smoothu.mono hS
  have hwsm : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (w z.1 z.2) i) (Icc 0 T' ×ˢ univ) := by
    intro i
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (ud z.1 z.2) i -
        ∑ m ∈ Finset.range (k + 1), (if T.tIn (m + 1) ≤ z.1 then T.uL (m + 1) z.1 z.2 i else 0))
          (Icc 0 T' ×ˢ univ) :=
      (contDiffOn_euclidean.1 husm i).sub (ContDiffOn.sum fun m hm ↦ ((hL m hm).2.2.1 i).mono hS2)
    refine h1.congr fun z hz ↦ ?_
    have := husum z.1 hz.1 z.2
    have hcomp : (ud z.1 z.2) i = (w z.1 z.2) i + ∑ m ∈ Finset.range (k + 1),
        (gv (m + 1) z.1 z.2) i := by
      rw [this]; simp
    have hgi : ∀ m, (gv (m + 1) z.1 z.2) i =
        (if T.tIn (m + 1) ≤ z.1 then T.uL (m + 1) z.1 z.2 i else 0) := by
      intro m; simp only [hgv]; split_ifs <;> simp
    rw [hcomp]; simp only [hgi]; ring
  have hθvan : ∀ τ ∈ Icc 0 T', ∀ x : R2, Rall ≤ ‖x‖ → θd τ x = 0 := by
    intro τ hτ x hx
    rw [hθsum τ hτ x, (hRb τ hτ.1 x (hRb_le.trans hx)).2.1, zero_add]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    exact ((hL m hm).2.2.2.2.1 τ (hτH τ hτ) x ((hρle m hm).trans hx)).2
  have hwvan : ∀ i : Fin 2, ∀ τ ∈ Icc 0 T', ∀ x : R2, Rall ≤ ‖x‖ → (w τ x) i = 0 := by
    intro i τ hτ x hx
    obtain ⟨h1, -, h3⟩ := hRb τ hτ.1 x (hRb_le.trans hx)
    simp only [hw, h1, h3, add_zero]; simp
  have hGvan : ∀ m ∈ Finset.range (k + 1), ∀ τ ∈ Icc 0 T', ∀ x : R2, ρ (m + 1) ≤ ‖x‖ →
      G (m + 1) τ x = 0 :=
    fun m hm τ hτ x hx ↦ ((hL m hm).2.2.2.2.1 τ (hτH τ hτ) x hx).1
  obtain ⟨Mθ0, hMθ0, hθb0⟩ := Kit.paramLinearOp_contDiffOn_aux_bound 0 T' Rall θd hθsm hθvan []
  have hθb1 : ∀ j : Fin 2, ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Icc 0 T', ∀ x : R2, |pd j (θd τ) x| ≤ M := fun j ↦
    Kit.paramLinearOp_contDiffOn_aux_bound 0 T' Rall θd hθsm hθvan [j]
  choose Mθ1 hMθ1 hθb1 using hθb1
  have hwb0 : ∀ i : Fin 2, ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Icc 0 T', ∀ x : R2, |(w τ x) i| ≤ M := fun i ↦
    Kit.paramLinearOp_contDiffOn_aux_bound 0 T' Rall (fun τ x ↦ (w τ x) i) (hwsm i) (hwvan i) []
  choose Mw0 hMw0 hwb0 using hwb0
  have hwb1 : ∀ i j : Fin 2, ∃ M : ℝ, 0 ≤ M ∧ ∀ τ ∈ Icc 0 T', ∀ x : R2,
      |pd j (fun y ↦ (w τ y) i) x| ≤ M := fun i j ↦
    Kit.paramLinearOp_contDiffOn_aux_bound 0 T' Rall (fun τ x ↦ (w τ x) i) (hwsm i) (hwvan i) [j]
  choose Mw1 hMw1 hwb1 using hwb1
  have hGb0 : ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      (m ∈ Finset.range (k + 1) → ∀ τ ∈ Icc 0 T', ∀ x : R2, |G (m + 1) τ x| ≤ M) := by
    intro m
    by_cases hm : m ∈ Finset.range (k + 1)
    · obtain ⟨M, h0, h⟩ := Kit.paramLinearOp_contDiffOn_aux_bound 0 T' (ρ (m + 1)) (G (m + 1))
        ((hL m hm).2.1.mono hS2) (hGvan m hm) []
      exact ⟨M, h0, fun _ ↦ h⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hm⟩
  choose MG0 hMG0 hGb0 using hGb0
  have hGb1 : ∀ m : ℕ, ∀ j : Fin 2, ∃ M : ℝ, 0 ≤ M ∧
      (m ∈ Finset.range (k + 1) → ∀ τ ∈ Icc 0 T', ∀ x : R2,
      |pd j (G (m + 1) τ) x| ≤ M) := by
    intro m j
    by_cases hm : m ∈ Finset.range (k + 1)
    · obtain ⟨M, h0, h⟩ := Kit.paramLinearOp_contDiffOn_aux_bound 0 T' (ρ (m + 1)) (G (m + 1))
        ((hL m hm).2.1.mono hS2) (hGvan m hm) [j]
      exact ⟨M, h0, fun _ ↦ h⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hm⟩
  choose MG1 hMG1 hGb1 using hGb1
  have hBS : ∀ m : ℕ, ∃ CL CD : ℝ, 0 ≤ CL ∧ 0 ≤ CD ∧ (m ∈ Finset.range (k + 1) → ∀ τ ∈ Icc 0 T',
      ContDiff ℝ ∞ (gv (m + 1) τ) ∧
      eLpNorm (gv (m + 1) τ) 2 volume ≤ ENNReal.ofReal CL ∧
      ∀ x, ‖fderiv ℝ (gv (m + 1) τ) x‖ ≤ CD) := by
    intro m
    by_cases hm : m ∈ Finset.range (k + 1)
    · have hρp : 0 < ρ (m + 1) := (hL m hm).1
      obtain ⟨C2, hC2⟩ := biotSavart_memLp hP (ρ (m + 1)) hρp
      obtain ⟨C1, hC1⟩ := biotSavart_fderiv_bounded hP (ρ (m + 1)) hρp
      refine ⟨C2 * MG0 m, max (C1 * (MG1 m 0 + MG1 m 1)) 0, mul_nonneg C2.coe_nonneg (hMG0 m),
          le_max_right _ _,
        fun _ τ hτ ↦ ?_⟩
      obtain ⟨hGs, hGsupp, hGmean, hGbs⟩ := (hL m hm).2.2.2.2.2 τ (hτH τ hτ)
      have hgvτ : gv (m + 1) τ = biotSavart (G (m + 1) τ) := hGbs
      have hGc : HasCompactSupport (G (m + 1) τ) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) (ρ (m + 1)))
          ((subset_tsupport _).trans (hGsupp.trans Metric.ball_subset_closedBall))
      have hb0 : ∀ y, |G (m + 1) τ y| ≤ MG0 m := hGb0 m hm τ hτ
      have hb1 : ∀ y, ∀ i : Fin 2, |pd i (G (m + 1) τ) y| ≤ MG1 m 0 + MG1 m 1 := by
        intro y i
        have h0 := hGb1 m 0 hm τ hτ y; have h1 := hGb1 m 1 hm τ hτ y
        fin_cases i
        · exact h0.trans (by linarith [hMG1 m 1])
        · exact h1.trans (by linarith [hMG1 m 0])
      rw [hgvτ]
      refine ⟨biotSavart_contDiff hP _ hGs hGc, ?_, fun x ↦
          (hC1 _ hGs hGsupp _ hb1 x).trans (le_max_left _ _)⟩
      refine (hC2 _ hGs hGsupp hGmean _ hb0).2.trans (le_of_eq ?_)
      rw [ENNReal.ofReal_mul C2.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    · exact ⟨0, 0, le_rfl, le_rfl, fun h ↦ absurd h hm⟩
  choose CL CD hCL _ hBS using hBS
  set VC : ℝ := (volume (Metric.closedBall (0 : R2) Rall)).toReal ^ (1 / 2 : ℝ)
  set Mw1s : ℝ := Mw1 0 0 + Mw1 0 1 + Mw1 1 0 + Mw1 1 1 with hMw1s
  have hMw1s0 : 0 ≤ Mw1s := by
    have := hMw1 0 0; have := hMw1 0 1; have := hMw1 1 0; have := hMw1 1 1; positivity
  have hMw1le : ∀ i j : Fin 2, Mw1 i j ≤ Mw1s := by
    have := hMw1 0 0; have := hMw1 0 1; have := hMw1 1 0; have := hMw1 1 1
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;>
      simp only [hMw1s] <;> linarith
  set ME : ℝ := max (Mθ0 * VC) ((Mw0 0 + Mw0 1) * VC + ∑ m ∈ Finset.range (k + 1), CL m)
  set MD : ℝ := max (2 * (Mθ1 0 + Mθ1 1)) (4 * Mw1s + ∑ m ∈ Finset.range (k + 1), CD m)
  have hwcont : ∀ τ ∈ Icc 0 T', Differentiable ℝ (w τ) ∧ Continuous (w τ) := by
    intro τ hτ
    have hu := (designed_classical_aux_fields NStar Cg hNuni T hT τ (hIco hτ)).1
    have heq : w τ = fun x ↦ ud τ x - ∑ m ∈ Finset.range (k + 1), gv (m + 1) τ x := by
      funext x; rw [husum τ hτ x]; abel
    have hd : Differentiable ℝ (w τ) := by
      rw [heq]
      exact (hu.differentiable (by norm_cast)).sub
        (Differentiable.fun_sum fun m hm ↦ ((hBS m hm τ hτ).1.differentiable (by norm_cast)))
    exact ⟨hd, hd.continuous⟩
  refine ⟨?_, ⟨ME, fun t ht ↦ ?_⟩, ⟨MD, fun t ht x ↦ ?_⟩, fun t ht ↦ ?_, ?_, ?_⟩
  · have h := (hsol.smoothθ.prodMk hsol.smoothu).mono hS
    exact (h.of_le (by norm_cast)).locallyLipschitzOn (convex_Icc 0 T' |>.prod convex_univ)
  · obtain ⟨hmu, hmθ⟩ := hsol.finiteEnergy t (hIco ht)
    refine ⟨hmu, hmθ, ?_, ?_⟩
    · have hud_eq : ud t = fun x ↦ w t x + ∑ m ∈ Finset.range (k + 1),
          gv (m + 1) t x := funext (husum t ht)
      have hw2 : eLpNorm (w t) 2 volume ≤ ENNReal.ofReal ((Mw0 0 + Mw0 1) * VC) := by
        refine Kit.eLpNorm_two_le_of_vanish_outside (w t) (Mw0 0 + Mw0 1) Rall
            (by linarith [hMw0 0, hMw0 1]) (fun x ↦ ?_) (fun x hx ↦ ?_)
          (hwcont t ht).2.aestronglyMeasurable
        · exact (norm_le_abs_add_abs _).trans (add_le_add (hwb0 0 t ht x) (hwb0 1 t ht x))
        · obtain ⟨h1, -, h3⟩ := hRb t ht.1 x (hRb_le.trans hx)
          simp only [hw, h1, h3, add_zero]
      have hs2 : eLpNorm (fun x ↦ ∑ m ∈ Finset.range (k + 1), gv (m + 1) t x) 2 volume ≤
          ENNReal.ofReal (∑ m ∈ Finset.range (k + 1), CL m) := by
        have hfe : (fun x ↦ ∑ m ∈ Finset.range (k + 1), gv (m + 1) t x) =
            ∑ m ∈ Finset.range (k + 1), gv (m + 1) t := by
          funext x; simp [Finset.sum_apply]
        rw [hfe]
        refine (eLpNorm_sum_le (by norm_num)).trans ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ hCL m)]
        exact Finset.sum_le_sum fun m hm ↦ (hBS m hm t ht).2.1
      have htot : eLpNorm (ud t) 2 volume ≤
          ENNReal.ofReal ((Mw0 0 + Mw0 1) * VC + ∑ m ∈ Finset.range (k + 1), CL m) := by
        rw [hud_eq, ENNReal.ofReal_add (by have := hMw0 0; have := hMw0 1; positivity)
            (Finset.sum_nonneg fun m _ ↦ hCL m)]
        exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hw2 hs2)
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (htot.trans ?_)
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · have hθ2 : eLpNorm (θd t) 2 volume ≤ ENNReal.ofReal (Mθ0 * VC) :=
        Kit.eLpNorm_two_le_of_vanish_outside (θd t) Mθ0 Rall hMθ0 (fun x ↦ by
          have := hθb0 t ht x; rwa [← Real.norm_eq_abs] at this) (hθvan t ht)
              hmθ.aestronglyMeasurable
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hθ2.trans ?_)
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · constructor
    · refine (uniq_classical_opn1 (θd t) x (Mθ1 0 + Mθ1 1)
          (by linarith [hMθ1 0, hMθ1 1]) fun j ↦ ?_).trans
        (le_max_left _ _)
      fin_cases j
      · exact (hθb1 0 t ht x).trans (by linarith [hMθ1 1])
      · exact (hθb1 1 t ht x).trans (by linarith [hMθ1 0])
    · have hwd := (hwcont t ht).1
      have hgd : ∀ m ∈ Finset.range (k + 1),
          HasFDerivAt (gv (m + 1) t) (fderiv ℝ (gv (m + 1) t) x) x :=
        fun m hm ↦ (((hBS m hm t ht).1.differentiable (by norm_cast)) x).hasFDerivAt
      have hsumd : HasFDerivAt (fun y ↦ ∑ m ∈ Finset.range (k + 1), gv (m + 1) t y)
          (∑ m ∈ Finset.range (k + 1), fderiv ℝ (gv (m + 1) t) x) x := HasFDerivAt.fun_sum hgd
      have hall : HasFDerivAt (ud t) (fderiv ℝ (w t) x + ∑ m ∈ Finset.range (k + 1),
          fderiv ℝ (gv (m + 1) t) x) x := by
        have hud_eq : ud t = fun y ↦ w t y + ∑ m ∈ Finset.range (k + 1), gv (m + 1) t y :=
          funext (husum t ht)
        rw [hud_eq]
        exact (hwd x).hasFDerivAt.add hsumd
      rw [hall.fderiv]
      have hw4 : ‖fderiv ℝ (w t) x‖ ≤ 4 * Mw1s :=
        Layer.norm_fderiv_le_four_mul (hwd x) hMw1s0 fun i j ↦
          (hwb1 i j t ht x).trans (hMw1le i j)
      refine (norm_add_le _ _).trans ((add_le_add hw4 ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun m hm ↦ (hBS m hm t ht).2.2 x))).trans (le_max_right _ _))
  · exact ae_of_all _ (hsol.divFree t (hIco ht))
  · have hmeas : MeasurableSet (Icc 0 T' ×ˢ (univ : Set R2)) := measurableSet_Icc.prod
        MeasurableSet.univ
    exact (ae_restrict_iff' hmeas).2 (ae_of_all _ fun z hz ↦ hsol.eqθ z.1 (hIco hz.1) z.2)
  · intro φ hφ hφc hφs hφdiv
    exact uniq_classical_weak κ T.Tstar T' hT'lt.le θd p ud fu hsol.smoothu hsol.smoothp
      hsol.smoothθ.continuousOn (fun i ↦ (hfu_sm i).continuousOn) hsol.divFree hsol.equ φ
        hφ hφc hφs hφdiv

/-- The designed data: the initial temperature and velocity have compact support and the flow
starts at rest. -/
theorem designed_data {κ : ℝ} {Pr : Profiles} (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) :
    HasCompactSupport (SolutionConstruction.Designed.theta T 0) ∧
    HasCompactSupport (SolutionConstruction.Designed.vel T 0) ∧
    SolutionConstruction.Designed.vel T 0 = 0 := by
  classical
  have hred1 : T.StateRed 1 := (hT.state 1 le_rfl).1
  have ht0 : T.t 0 = 0 := hred1.t_zero
  have hmono : Monotone T.t := by
    intro a b hab
    rcases eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact ((hT.state (b + 1) (by omega)).1.t_mono (show a ≤ b + 1 by omega)
          (show b ≤ b + 1 by omega) h).le
  have ht1 : 0 < T.t 1 := by
    have := hred1.t_mono (show 0 ≤ 1 from Nat.zero_le _) (show 1 ≤ 1 from le_rfl) (by omega)
    rwa [ht0] at this
  have hins : ∀ m, T.tIn m ≤ 0 ↔ m ≤ 1 := by
    intro m
    unfold TowerData.tIn
    constructor
    · intro h
      by_contra hm
      push Not at hm
      have : T.t 1 ≤ T.t (m - 1) := hmono (by omega)
      linarith
    · intro hm
      have : T.t (m - 1) = T.t 0 := by congr 1; omega
      rw [this, ht0]
  have hvan := SolutionConstruction.layer_vanishes_at_insertion NStar Cg hNuni T hT 1 le_rfl
  have htIn1 : T.tIn 1 = 0 := by unfold TowerData.tIn; simpa using ht0
  have hθ : SolutionConstruction.Designed.theta T 0 = T.θL 0 0 := by
    funext x
    unfold SolutionConstruction.Designed.theta
    rw [tsum_eq_sum (s := Finset.range 2) (fun m hm ↦ ?_)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one, ite_eq_left ((hins 0).2 (by omega)),
          ite_eq_left ((hins 1).2 le_rfl)]
      have : T.θL 1 0 x = 0 := by have := (hvan x).1; rwa [htIn1] at this
      rw [this, add_zero]
    · rw [ite_eq_right ((hins m).not.2 (by have := Finset.mem_range.not.1 hm; omega))]
  have hderiv0 : deriv T.ψ 0 = 0 := by
    by_cases hd : DifferentiableAt ℝ T.ψ 0
    · have hfree := hT.base.free_window
      have hL : 0 < T.base.firstFreeLength / Real.sqrt (κ * T.base.A0) := by
        rw [← hT.base.manStart1]
        have := (hred1.man_mem 1 le_rfl le_rfl).1
        rwa [ht0] at this
      have hconst : T.ψ =ᶠ[𝓝[Ici (0 : ℝ)] 0] fun _ : ℝ ↦ T.ψ 0 := by
        have hmem : Icc 0 (T.base.firstFreeLength / Real.sqrt (κ * T.base.A0)) ∈
            𝓝[Ici (0 : ℝ)] (0 : ℝ) :=
          Icc_mem_nhdsGE hL
        filter_upwards [hmem] with s hs
        rw [hfree s hs, hfree 0 ⟨le_rfl, hL.le⟩]
      have hwithin : derivWithin T.ψ (Ici 0) 0 = 0 := by
        have : derivWithin T.ψ (Ici 0) 0 = derivWithin (fun _ : ℝ ↦ T.ψ 0) (Ici 0) 0 :=
          Filter.EventuallyEq.derivWithin_eq hconst rfl
        rw [this]; simp
      rw [← hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0), hwithin]
    · exact deriv_zero_of_not_differentiableAt hd
  have hOm0 : T.Om0 0 = 0 := by unfold TowerData.Om0; simp
  have hbase : T.uL 0 0 = 0 := by
    funext x
    rw [hT.base.u0 0 le_rfl x]
    have : T.basePsi 0 = fun _ ↦ 0 := by
      funext y; unfold TowerData.basePsi; rw [hOm0]; simp
    rw [this]
    simp [perpGrad, pd]
  have hu : SolutionConstruction.Designed.vel T 0 = 0 := by
    funext x
    unfold SolutionConstruction.Designed.vel
    have hst : T.uSt 0 x = 0 := by
      change deriv T.ψ 0 • perpGrad Pr.H x = 0
      rw [hderiv0, zero_smul]
    rw [tsum_eq_sum (s := Finset.range 2) (fun m hm ↦ ?_)]
    · rw [Finset.sum_range_succ, Finset.sum_range_one, ite_eq_left ((hins 0).2 (by omega)),
          ite_eq_left ((hins 1).2 le_rfl),
        hst, hbase]
      have : T.uL 1 0 x = 0 := by have := (hvan x).2.2; rwa [htIn1] at this
      rw [this]; simp
    · rw [ite_eq_right ((hins m).not.2 (by have := Finset.mem_range.not.1 hm; omega))]
  have hθsupp : HasCompactSupport (T.θL 0 0) := by
    have hfun : T.θL 0 0 = fun x ↦
        T.base.Theta0 * Real.sin (inner ℝ (T.xi 0 0) x) * Pr.χ0 (Tower.rot (-(T.ψ 0)) x) :=
      funext fun x ↦ hT.base.theta0 0 le_rfl x
    rw [hfun]
    have hχ : HasCompactSupport Pr.χ0 := Pr.hχ.compact
    obtain ⟨Rχ, hRχ⟩ : ∃ r, tsupport Pr.χ0 ⊆ Metric.closedBall (0 : R2) r :=
      hχ.isBounded.subset_closedBall 0
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) Rχ) ?_
    intro x hx
    rw [Function.mem_support] at hx
    have hχx : Pr.χ0 (Tower.rot (-(T.ψ 0)) x) ≠ 0 := fun h ↦ hx (by rw [h, mul_zero])
    have hmem : Tower.rot (-(T.ψ 0)) x ∈ tsupport Pr.χ0 :=
      subset_tsupport _ (Function.mem_support.2 hχx)
    have := hRχ hmem
    rw [Metric.mem_closedBall, dist_zero_right,
        TowerEstimates.TowerData.siteJets_base_aux_norm_rot] at this
    rwa [Metric.mem_closedBall, dist_zero_right]
  refine ⟨by rw [hθ]; exact hθsupp, by rw [hu]; exact HasCompactSupport.zero, hu⟩

/-- The designed fields with the force `fu` solve the forced Boussinesq system with some pressure,
are odd with odd forces, lie in the Lipschitz class up to every earlier time, and start from
compactly supported data. -/
theorem designed_pair_solves {κ : ℝ} {Pr : Profiles} (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T)
    (fu : ℝ → R2 → R2) (hfu : ∀ t ∈ Ico 0 T.Tstar, ∀ x, curl2 (fu t) x =
      SolutionConstruction.Designed.fOmega T t x)
    (hfu_odd : ∀ t ∈ Ico 0 T.Tstar, ∀ x, fu t (-x) = -fu t x)
    (hfu_sm : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ fu z.1 z.2 i) (Ico 0 T.Tstar ×ˢ univ)) :
    ∃ p : ℝ → R2 → ℝ,
      ClassicalBoussinesq κ T.Tstar (SolutionConstruction.Designed.theta T) p
        (SolutionConstruction.Designed.vel T) fu
        (SolutionConstruction.Designed.fTheta T) ∧
      (∀ t ∈ Ico 0 T.Tstar, InClassP (SolutionConstruction.Designed.theta T t)
        (SolutionConstruction.Designed.vel T t)) ∧
      (∀ t ∈ Ico 0 T.Tstar, InClassP (SolutionConstruction.Designed.fTheta T t) (fu t)) ∧
      (∀ T' < T.Tstar, 0 < T' →
        InLipschitzClass κ T' (SolutionConstruction.Designed.theta T)
          (SolutionConstruction.Designed.vel T) (SolutionConstruction.Designed.fTheta T) fu) ∧
      HasCompactSupport (SolutionConstruction.Designed.theta T 0) ∧
      HasCompactSupport (SolutionConstruction.Designed.vel T 0) := by
  have hfields := fun τ (hτ0 : 0 < τ) (hτ : τ < T.Tstar) ↦
      SolutionConstruction.contDiffOn_designed_fields NStar Cg hNuni T hT τ hτ0 hτ
  have hθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ SolutionConstruction.Designed.theta T z.1 z.2)
      (Ico 0 T.Tstar ×ˢ univ) :=
    Kit.contDiffOn_Ico_of_Icc T.Tstar (fun z : ℝ × R2 ↦
      SolutionConstruction.Designed.theta T z.1 z.2) fun τ h0 h ↦
      (hfields τ h0 h).1
  have hu : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ SolutionConstruction.Designed.vel T z.1 z.2)
      (Ico 0 T.Tstar ×ˢ univ) :=
    Kit.contDiffOn_Ico_of_Icc T.Tstar (fun z : ℝ × R2 ↦
      SolutionConstruction.Designed.vel T z.1 z.2) fun τ h0 h ↦
      (hfields τ h0 h).2.2
  obtain ⟨p, hsol⟩ := designed_classical NStar Cg hNuni T hT fu hfu hfu_sm hθ hu
  obtain ⟨hclass, hclassF⟩ := designed_parity NStar Cg T hT fu hfu_odd
  have hlip := designed_lipschitz NStar Cg hNuni T hT fu p hsol hfu_sm
  obtain ⟨hθ0, hu0, -⟩ := designed_data NStar Cg hNuni T hT
  exact ⟨p, hsol, hclass, hclassF, hlip, hθ0, hu0⟩

end BoussinesqBlowup
