/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.ModeIntegrals
public import BoussinesqBlowup.Boundary.Stability.CombinedVelocity
public import BoussinesqBlowup.Boundary.Stability.GrowingWeights
public import BoussinesqBlowup.Boundary.Stability.JetDefect
public import BoussinesqBlowup.Boundary.FiniteRank.CoefficientBounds
public import BoussinesqBlowup.Boundary.Stability.SplitState
public import BoussinesqBlowup.Boundary.Analysis.EnergyContinuity
public import BoussinesqBlowup.Boundary.Stability.HolderLinear
public import BoussinesqBlowup.Boundary.Stability.NonlinearHolderForcing
import BoussinesqBlowup.Boundary.Analysis.HolderGap
import BoussinesqBlowup.Boundary.Stability.RemainderTables
import PDE.Analysis.Calculus.HalfSpaceGluing
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets

/-!
# The nonlinear pieces of the modified system within the formula envelopes

## Motivation

Why are the nonlinear terms within their tables? (step 4 of the outline, question `bb-steps`)

## The idea

Part I (5.103)-(5.114) and Appendix D.1 bound these terms through the split (5.92) `Ũ = U_A + U_FM`
of the strain-free velocity and the product estimates of Supplementary material I, Sections 8.2-8.5.
With `E₄ ≤ E_*` at one time, each piece is within its envelope of `Interfaces/NonlinearTables.lean`.

## Main results

* `NonlinearTableInputs`: the velocity hypotheses; `NonlinearTableState`: the facts at one time
  (`E₄ ≤ E_*`, the split stream `ψ = ψ₁ + Ψ̂₂`, the bounds of `Ψ̂₂` and of `Ŵ₂`) (definitions).
* At one point (all states): `NonlinearTableState.abs_strainFreePart_le`,
  `abs_strainFreeGradient_le`, `abs_strainFreeVelocity_le`, `abs_transportRatio_le`.
* At two points (all states): `abs_strainFreeVelocity_sub_le`, `abs_modifiedVelocity_sub_le`,
  `holderStretch_le` (D.14c), `holderTransport_le` (D.14b), `holderFiniteRank_le` (D.14d)-(D.14e).

## Relations

The pointwise inequalities are in `Stability/NonlinearHolderBounds.lean` and
`Stability/NonlinearSupBounds.lean`. `Stability/SplitNonlinearBounds.lean` uses the results.

## What stays open

`NonlinearTableInputs` and `NonlinearTableCertificates` are hypotheses; no table is computed.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (5.92)-(5.114), Appendix D.1, and
  its Supplementary material I, Sections 8.1-8.5.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup
open Set Filter Topology
open PDE.Common
open PDE (partialDerivWithin)

set_option linter.missingDocs true

/-- **The velocity hypotheses of the nonlinear tables**: the velocity certificates of Part II, Lemma
2.3 with `γ ≤ (1/τ₁, g₁(0, 1)/τ₁)`, the coefficient table of the velocity remainder under `E₃ ≤ E`
(Part I (5.60)-(5.61)), nonnegative functional bounds, the Poisson-error certificates and the bound
of `u_A(ε̄₁)` by the forcing table (5.95): `Certificates.nonlinearTableInputs` in the bundle. -/
structure NonlinearTableInputs (P : FrozenProfile) (A : VelocityApproximation)
    (v : VelocityBudget A) (e : PoissonErrorBudget v) (bf : ForcingBudget) : Prop where
  /-- The velocity certificates. -/
  velocity : VelocityCertificates A v
  /-- The parameters of the velocity control. -/
  gamma_le : v.gamma 0 ≤ 1 / holderCoupling ∧
    v.gamma 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling
  /-- The coefficient table of the velocity remainder. -/
  remainder : A.IsRemainderBound bf.vorticityVelocity
  /-- The functional bounds are nonnegative. -/
  functional_nonneg : ∀ i, 0 ≤ v.functional i
  /-- The Poisson-error certificates. -/
  poissonError : PoissonErrorCertificates P A v e
  /-- The remainder of the Poisson error within its forcing table. -/
  poissonVelocity : ∀ g, ∀ y ∈ quadrant,
    |g.supWeight y * A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream g y| ≤
      bf.poissonVelocity g y
  /-- The localized Hölder bound of the weighted remainder of the Poisson error. -/
  poissonHolder : ∀ f i, ∀ a ∈ quadrant, ∀ c ∈ quadrant, a i.rev = c i.rev → a ≠ c →
    |P.poissonVelocityRemainder A f a - P.poissonVelocityRemainder A f c| ≤
      poissonQuotientBound v e f i a c * ‖a - c‖ ^ (1 / 2 : ℝ)

/-- **The facts at one time of the bootstrap that the nonlinear tables use**, for the energy
component `W₁`, the perturbation `W`, the finite-rank part `W₂ = Ŵ₂`, and the streams `ψ₁` of `ω₁`,
`ψ₂ = Ψ̂₂` of `ω̂₂` and `ψ = ψ₁ + ψ₂` of `ω`: `E₄(W₁, W) ≤ E_*`, oddness of `ω₁`, half-plane
streams, the strain identity `u_x(ψ)(0) = c_ω(ω)`, and the bounds of the velocity of `Ψ̂₂`, of `Ŵ₂`
and its derivatives up to order two and of its strain flow `Ŵ_{2,M}` by the tables. Along a split
history these follow from the bounds of the mode integrals
(`SplitHistory.IsSplit.nonlinearTableState`). -/
structure NonlinearTableState (bw : FiniteRankNonlinearBudget) (bn : NonlinearTableBudget)
    (W₁ W W₂ : PerturbationState) (ψ₁ ψ₂ ψ : ℝ^2 → ℝ) : Prop where
  /-- `E₄(W₁, W) ≤ E_*`. -/
  energy_le : energy₄ W₁ W ≤ ENNReal.ofReal energyThreshold
  /-- `ω₁` is odd in `x₁` on the closed upper half-plane. -/
  odd : IsTangentiallyOdd W₁.omega
  /-- `ψ₁` is the half-plane stream of `ω₁`. -/
  stream₁ : IsHalfPlaneStream W₁.omega ψ₁
  /-- `ψ₂` is the half-plane stream of `ω̂₂`. -/
  stream₂ : IsHalfPlaneStream W₂.omega ψ₂
  /-- `ψ = ψ₁ + ψ₂`. -/
  stream_eq : ∀ y, ψ y = ψ₁ y + ψ₂ y
  /-- The strain of `ψ` is `c_ω(ω)`. -/
  strain : streamStrain ψ = strainAtOrigin W.omega
  /-- The velocity quantities of `Ψ̂₂` within the finite-velocity tables. -/
  finiteVelocity_le : ∀ f, ∀ y ∈ quadrant, |strainFreeVelocity ψ₂ f y| ≤ bn.finiteVelocity f y
  /-- Their increments within the increment tables. -/
  finiteVelocity_sub_le : ∀ f, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    |strainFreeVelocity ψ₂ f x - strainFreeVelocity ψ₂ f z| ≤ bn.finiteVelocityIncrement f x z
  /-- The components of `Ŵ₂` are `C³`. -/
  contDiff₂ : ∀ j, ContDiff ℝ 3 (W₂.component j)
  /-- `|Ŵ₂ⱼ|` within the range tables. -/
  range_le : ∀ j, ∀ y ∈ quadrant, |W₂.component j y| ≤ bw.range j y
  /-- `|∂ₗŴ₂ⱼ|` within the range tables. -/
  rangeDeriv_le : ∀ j l, ∀ y ∈ quadrant,
    |partialDerivWithin l (W₂.component j) {y | 0 ≤ y 1} y| ≤ bw.rangeDeriv j l y
  /-- The derivatives of `Ŵ₂ⱼ` of orders one and two on the segments within the maxima. -/
  derivative_le : ∀ j n, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    ∀ y ∈ segment ℝ x z, ‖iteratedFDeriv ℝ (![1, 2] n : ℕ) (W₂.component j) y‖ ≤
      bn.derivativeMax j n x z
  /-- `|Ŵ_{2,j,M}|` within the strain-flow tables. -/
  strainFlow_le : ∀ j, ∀ y ∈ quadrant, |(strainFlowTerm W₂).component j y| ≤ bw.strainFlow j y
  /-- The weighted increments of `Ŵ_{2,j,M}` within the increment tables. -/
  strainFlow_sub_le : ∀ j, ∀ x ∈ quadrant, ∀ z ∈ quadrant, x 0 ≤ z 0 → x ≠ z →
    |(strainFlowTerm W₂).component j x * holderWeight j x -
        (strainFlowTerm W₂).component j z * holderWeight j z| ≤ bn.strainFlowIncrement j x z

private theorem toLp_eq_add (a b : ℝ) :
    (!₂[a, b] : ℝ^2) = a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

/-- **The mean value theorem towards the vertical axis**: a function `C¹` on the closed upper
half-plane that vanishes at `(0, x₂)` is `x₁` times its horizontal derivative at a point
`(s x₁, x₂)` with `0 < s < 1`, for `x` in the open quadrant. -/
theorem exists_eq_mul_partialDerivWithin_zero {Φ : ℝ^2 → ℝ} (hΦ : ContDiffOn ℝ 1 Φ {y | 0 ≤ y 1})
    {x : ℝ^2} (hx : x ∈ quadrant) (h0 : Φ !₂[0, x 1] = 0) :
    ∃ s ∈ Ioo (0 : ℝ) 1, Φ x = x 0 * partialDerivWithin 0 Φ {y | 0 ≤ y 1} !₂[s * x 0, x 1] := by
  set γ : ℝ → ℝ^2 := fun s ↦ !₂[s, x 1] with hγ
  have hγ' : ∀ s, γ s = s • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 :=
    fun s ↦ toLp_eq_add s (x 1)
  have hup : ∀ s, γ s ∈ upperHalfPlane := fun s ↦ by
    change 0 < (γ s) 1; simpa [γ] using hx.2
  have hmem : ∀ s, γ s ∈ {y : ℝ^2 | 0 ≤ y 1} := fun s ↦
    Boussinesq.upperHalfPlane_subset_closed (hup s)
  have hH : ∀ s, {y : ℝ^2 | 0 ≤ y 1} ∈ 𝓝 (γ s) := fun s ↦
    FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (hup s)
  have hd : ∀ s, HasDerivAt (fun r ↦ Φ (γ r)) (partialDerivWithin 0 Φ {y | 0 ≤ y 1} (γ s)) s := by
    intro s
    have hdiff : DifferentiableAt ℝ Φ (γ s) :=
      ((hΦ.differentiableOn one_ne_zero) (γ s) (hmem s)).differentiableAt (hH s)
    have hg : HasDerivAt γ (EuclideanSpace.single 0 1) s := by
      have : γ = fun r ↦ r • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 :=
        funext hγ'
      rw [this]
      simpa using ((hasDerivAt_id s).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
        (x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have := hdiff.hasFDerivAt.comp_hasDerivAt s hg
    rw [PDE.partialDerivWithin_of_mem_nhds 0 (hH s)]
    exact this
  have hc : Continuous (fun r ↦ Φ (γ r)) := by
    refine hΦ.continuousOn.comp_continuous ?_ hmem
    exact (continuous_id.smul continuous_const).add continuous_const |>.congr fun s ↦ (hγ' s).symm
  have hx0 := hx.1
  obtain ⟨c, hc', hcd⟩ := exists_hasDerivAt_eq_slope (fun r ↦ Φ (γ r))
    (fun r ↦ partialDerivWithin 0 Φ {y | 0 ≤ y 1} (γ r)) hx0 hc.continuousOn
    fun s _ ↦ hd s
  have hγx : γ (x 0) = x := by ext i; fin_cases i <;> simp [γ]
  have hγ0 : γ 0 = !₂[0, x 1] := rfl
  refine ⟨c / x 0, ⟨div_pos hc'.1 hx0, (div_lt_one hx0).2 hc'.2⟩, ?_⟩
  rw [div_mul_cancel₀ _ hx0.ne']
  change Φ x = x 0 * partialDerivWithin 0 Φ {y | 0 ≤ y 1} (γ c)
  rw [hcd, hγx, hγ0, h0, sub_zero, sub_zero, mul_div_cancel₀ _ hx0.ne']

/-- **The mean value theorem towards the boundary**: a function `C¹` on the closed upper
half-plane that vanishes at `(x₁, 0)` is `x₂` times its vertical derivative at a point
`(x₁, s x₂)` with `0 < s < 1`, for `x` in the open quadrant. -/
theorem exists_eq_mul_partialDerivWithin_one {Φ : ℝ^2 → ℝ} (hΦ : ContDiffOn ℝ 1 Φ {y | 0 ≤ y 1})
    {x : ℝ^2} (hx : x ∈ quadrant) (h0 : Φ !₂[x 0, 0] = 0) :
    ∃ s ∈ Ioo (0 : ℝ) 1, Φ x = x 1 * partialDerivWithin 1 Φ {y | 0 ≤ y 1} !₂[x 0, s * x 1] := by
  set γ : ℝ → ℝ^2 := fun s ↦ !₂[x 0, s] with hγ
  have hγ' : ∀ s, γ s = x 0 • EuclideanSpace.single 0 1 + s • EuclideanSpace.single 1 1 :=
    fun s ↦ toLp_eq_add (x 0) s
  have hup : ∀ s, 0 < s → γ s ∈ upperHalfPlane := fun s hs ↦ by
    change 0 < (γ s) 1; simpa [γ] using hs
  have hmem : ∀ s, 0 ≤ s → γ s ∈ {y : ℝ^2 | 0 ≤ y 1} := fun s hs ↦ by
    change 0 ≤ (γ s) 1; simpa [γ] using hs
  have hd : ∀ s, 0 < s →
      HasDerivAt (fun r ↦ Φ (γ r)) (partialDerivWithin 1 Φ {y | 0 ≤ y 1} (γ s)) s := by
    intro s hs
    have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (hup s hs)
    have hdiff : DifferentiableAt ℝ Φ (γ s) :=
      ((hΦ.differentiableOn one_ne_zero) (γ s) (hmem s hs.le)).differentiableAt hH
    have hg : HasDerivAt γ (EuclideanSpace.single 1 1) s := by
      have : γ = fun r ↦ x 0 • EuclideanSpace.single 0 1 + r • EuclideanSpace.single 1 1 :=
        funext hγ'
      rw [this]
      simpa using ((hasDerivAt_id s).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
        (x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have := hdiff.hasFDerivAt.comp_hasDerivAt s hg
    rw [PDE.partialDerivWithin_of_mem_nhds 1 hH]
    exact this
  have hγc : Continuous γ :=
    (continuous_const.add (continuous_id.smul continuous_const)).congr fun s ↦ (hγ' s).symm
  have hc : ContinuousOn (fun r ↦ Φ (γ r)) (Icc 0 (x 1)) :=
    hΦ.continuousOn.comp hγc.continuousOn fun s hs ↦ hmem s hs.1
  have hx1 := hx.2
  obtain ⟨c, hc', hcd⟩ := exists_hasDerivAt_eq_slope (fun r ↦ Φ (γ r))
    (fun r ↦ partialDerivWithin 1 Φ {y | 0 ≤ y 1} (γ r)) hx1 hc fun s hs ↦ hd s hs.1
  have hγx : γ (x 1) = x := by ext i; fin_cases i <;> simp [γ]
  have hγ0 : γ 0 = !₂[x 0, 0] := rfl
  refine ⟨c / x 1, ⟨div_pos hc'.1 hx1, (div_lt_one hx1).2 hc'.2⟩, ?_⟩
  rw [div_mul_cancel₀ _ hx1.ne']
  change Φ x = x 1 * partialDerivWithin 1 Φ {y | 0 ≤ y 1} (γ c)
  rw [hcd, hγx, hγ0, h0, sub_zero, sub_zero, mul_div_cancel₀ _ hx1.ne']

/-- **The mean value theorem on a segment, coordinatewise**: if `f` has the derivative `L y` at
every point of the segment `[x, z]` and `|L y e₀| ≤ M₀`, `|L y e₁| ≤ M₁` there, then
`|f x - f z| ≤ |x₁ - z₁| M₀ + |x₂ - z₂| M₁`. -/
theorem abs_sub_le_of_hasFDerivAt_segment {f : ℝ^2 → ℝ} {L : ℝ^2 → ℝ^2 →L[ℝ] ℝ} {x z : ℝ^2}
    {M₀ M₁ : ℝ} (hf : ∀ y ∈ segment ℝ x z, HasFDerivAt f (L y) y)
    (h₀ : ∀ y ∈ segment ℝ x z, |L y (EuclideanSpace.single 0 1)| ≤ M₀)
    (h₁ : ∀ y ∈ segment ℝ x z, |L y (EuclideanSpace.single 1 1)| ≤ M₁) :
    |f x - f z| ≤ |x 0 - z 0| * M₀ + |x 1 - z 1| * M₁ := by
  set γ : ℝ → ℝ^2 := fun s ↦ z + s • (x - z)
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ segment ℝ x z := by
    intro s hs
    rw [segment_symm, segment_eq_image']
    exact ⟨s, hs, rfl⟩
  have hdec : x - z = (x 0 - z 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (x 1 - z 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  have hγ : ∀ s, HasDerivAt γ (x - z) s := fun s ↦ by
    have h := ((hasDerivAt_id s).smul_const (x - z)).const_add z
    simp only [id, one_smul] at h
    exact h
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r ↦ f (γ r)) (L (γ s) (x - z))
      (Icc 0 1) s := fun s hs ↦
    ((hf (γ s) (hseg s hs)).comp_hasDerivAt s (hγ s)).hasDerivWithinAt
  have hb : ∀ s ∈ Ico (0 : ℝ) 1, ‖L (γ s) (x - z)‖ ≤ |x 0 - z 0| * M₀ + |x 1 - z 1| * M₁ := by
    intro s hs
    have hs' : γ s ∈ segment ℝ x z := hseg s (Ico_subset_Icc_self hs)
    rw [hdec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h₀ _ hs') (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h₁ _ hs') (abs_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hb 1 ⟨zero_le_one, le_rfl⟩
  simp only [γ, one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, mul_one,
    Real.norm_eq_abs] at h
  exact h

/-- **The product estimate** (Supplementary material I (8.17)): bounds `df ≥ |f₁ - f₂|`,
`fx ≥ |f₁|`, `fz ≥ |f₂|` and the same for `g` give `|f₁ g₁ - f₂ g₂| ≤ productBound`. -/
theorem abs_mul_sub_mul_le_productBound {f₁ f₂ g₁ g₂ df fx fz dg gx gz : ℝ}
    (hdf : |f₁ - f₂| ≤ df) (hfx : |f₁| ≤ fx) (hfz : |f₂| ≤ fz) (hdg : |g₁ - g₂| ≤ dg)
    (hgx : |g₁| ≤ gx) (hgz : |g₂| ≤ gz) :
    |f₁ * g₁ - f₂ * g₂| ≤ productBound df fx fz dg gx gz := by
  have hdf0 : 0 ≤ df := (abs_nonneg _).trans hdf
  have hfx0 : 0 ≤ fx := (abs_nonneg _).trans hfx
  have hfz0 : 0 ≤ fz := (abs_nonneg _).trans hfz
  refine le_min (le_min ?_ ?_) ?_
  · calc |f₁ * g₁ - f₂ * g₂| = |(f₁ - f₂) * g₁ + f₂ * (g₁ - g₂)| := by ring_nf
      _ ≤ |f₁ - f₂| * |g₁| + |f₂| * |g₁ - g₂| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ df * gx + fz * dg := by
          gcongr
  · calc |f₁ * g₁ - f₂ * g₂| = |(f₁ - f₂) * g₂ + f₁ * (g₁ - g₂)| := by ring_nf
      _ ≤ |f₁ - f₂| * |g₂| + |f₁| * |g₁ - g₂| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ df * gz + fx * dg := by
          gcongr
  · calc |f₁ * g₁ - f₂ * g₂| ≤ |f₁| * |g₁| + |f₂| * |g₂| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ fx * gx + fz * gz := by gcongr

/-- A function `C¹` on the closed upper half-plane has the derivative `fderivWithin` at the
points of the open upper half-plane. -/
theorem hasFDerivAt_fderivWithin_of_contDiffOn {G : ℝ^2 → ℝ}
    (hG : ContDiffOn ℝ 1 G {x | 0 ≤ x 1}) {y : ℝ^2} (hy : y ∈ upperHalfPlane) :
    HasFDerivAt G (fderivWithin ℝ G {x | 0 ≤ x 1} y) y := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy
  have hd := ((hG.differentiableOn one_ne_zero) y
    (Boussinesq.upperHalfPlane_subset_closed hy)).differentiableAt hH
  rw [fderivWithin_of_mem_nhds hH]
  exact hd.hasFDerivAt

/-- From `ofReal (|δ|/r) ≤ ofReal C * ofReal B` with `B ≥ 0`, `r > 0`: `|δ| ≤ max C 0 * B * r`. -/
private theorem abs_le_of_ofReal_div_le' {d C B r : ℝ} (hB : 0 ≤ B) (hr : 0 < r)
    (h : ENNReal.ofReal (|d| / r) ≤ ENNReal.ofReal C * ENNReal.ofReal B) :
    |d| ≤ max C 0 * B * r := by
  rw [show ENNReal.ofReal C = ENNReal.ofReal (max C 0) from by
      rcases le_total C 0 with h0 | h0
      · rw [max_eq_right h0, ENNReal.ofReal_of_nonpos h0, ENNReal.ofReal_zero]
      · rw [max_eq_left h0], ← ENNReal.ofReal_mul (le_max_right _ _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) hB), div_le_iff₀ hr] at h
  exact h

private theorem seminormWeight_gradientComponent (k : Fin 3) :
    (gradientComponent k).seminormWeight = holderWeight 0 := by
  fin_cases k <;> rfl

/-- The Hölder factor `B_j` is positive at distinct points. -/
theorem holderFactor_pos (j : Fin 3) {x z : ℝ^2} (hne : x ≠ z) :
    0 < holderFactor j x z :=
  mul_pos (holderScale_pos j) (holderGap_pos j (sub_ne_zero.2 hne))

/-- The bound `R_j` is nonnegative on the quadrant. -/
theorem holderValue_nonneg (j : Fin 3) {y : ℝ^2} (hy : y ∈ quadrant) :
    0 ≤ holderValue j y :=
  mul_nonneg (div_nonneg (holderWeight_pos j (ne_zero_of_mem_quadrant hy)).le
    ((decayWeight_pos j hy).le.trans (le_max_left _ _))) energyThreshold_nonneg

private theorem seminormWeight_planarComponent (l : Fin 2) :
    (planarComponent l).seminormWeight = velocityHolderWeight := by
  fin_cases l <;> rfl

/-- The weight rate of a velocity field as the sum `Σ_l V_l ∂_lψ/ψ`. -/
private theorem weightRate_eq_sum (V : VelocityComponent → ℝ^2 → ℝ) (j : Fin 3) (y : ℝ^2) :
    weightRate V (holderWeight j) y =
      ∑ l, V (planarComponent l) y * weightRateCoefficient j l y := by
  simp only [weightRate, transportTerm, Fin.sum_univ_two, planarComponent, weightRateCoefficient,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **`|f ψⱼ(y)| ≤ R_j(y)` from the two weighted bounds**: if `|f(y)| φⱼ(y) ≤ E_*` and
`μ_{g,j} |f(y)| φ_{g,j}(y) ≤ E_*`, then `|f(y) ψⱼ(y)| ≤ (ψⱼ/φ_{M,j})(y) E_*`. -/
theorem abs_mul_holderWeight_le_holderValue {f : ℝ^2 → ℝ} (j : Fin 3) {y : ℝ^2}
    (hy : y ∈ quadrant) (hd : |f y| * decayWeight j y ≤ energyThreshold)
    (hg : growScale j * (|f y| * growWeight j y) ≤ energyThreshold) :
    |f y * holderWeight j y| ≤ holderValue j y := by
  have hφ := decayWeight_pos j hy
  have hψ := holderWeight_pos j (ne_zero_of_mem_quadrant hy)
  have hM : 0 < max (decayWeight j y) (growScale j * growWeight j y) :=
    hφ.trans_le (le_max_left _ _)
  have hW : |f y| * max (decayWeight j y) (growScale j * growWeight j y) ≤
      energyThreshold := by
    rw [mul_max_of_nonneg _ _ (abs_nonneg _)]
    exact max_le hd (by linarith)
  rw [holderValue, abs_mul, abs_of_pos hψ, div_mul_eq_mul_div, le_div_iff₀ hM]
  nlinarith

namespace NonlinearTableState

variable {P : FrozenProfile} {A : VelocityApproximation} {v : VelocityBudget A}
  {e : PoissonErrorBudget v} {bf : ForcingBudget} {bw : FiniteRankNonlinearBudget}
  {bn : NonlinearTableBudget} {W₁ W W₂ : PerturbationState} {ψ₁ ψ₂ ψ : ℝ^2 → ℝ}
  (S : NonlinearTableState bw bn W₁ W W₂ ψ₁ ψ₂ ψ)
include S

/-- `ψ = ψ₁ + ψ₂` as functions. -/
theorem stream_eq_fun : ψ = fun y ↦ ψ₁ y + ψ₂ y := funext S.stream_eq

/-- `ψ` is the half-plane stream of `ω₁ + ω̂₂`. -/
theorem isHalfPlaneStream : IsHalfPlaneStream (W₁.omega + W₂.omega) ψ := by
  rw [S.stream_eq_fun]
  exact S.stream₁.add S.stream₂

/-- `ψ` is `C²` on the closed upper half-plane. -/
theorem contDiffOn_stream : ContDiffOn ℝ 2 ψ {x | 0 ≤ x 1} := S.isHalfPlaneStream.contDiffOn

/-- `|U_x(0)| ≤ a`. -/
theorem abs_modifiedStrain_le (hP : P.Spec) : |P.modifiedStrain ψ| ≤ P.strainBound :=
  P.abs_modifiedStrain_le S.strain (hP.streamStrain_poissonErrorStream.trans
    hP.poissonStrain_eq.symm) S.energy_le energyThreshold_nonneg

/-- **Part I (5.92)** for the state: `Ũ = U_A + U_FM` on the closed upper half-plane. -/
theorem strainFreePart_eq (hP : P.Spec) (A : VelocityApproximation) (g : VelocityComponent)
    {y : ℝ^2} (hy : 0 ≤ y 1) :
    strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) g y =
      P.modifiedRemainder A W₁.omega ψ₁ g y + P.finiteModeVelocity A W₁.omega ψ₂ g y := by
  have hv := hP.modifiedVelocity_eq S.contDiffOn_stream hy
  have hs := hP.modifiedStrain_eq S.contDiffOn_stream
  have h1 : strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) g y =
      strainFreeVelocity (fun y ↦ ψ y + P.poissonErrorStream y) g y := by
    cases g <;> simp only [strainFreePart, hv, hs, strainFreeVelocity_u_eq,
      strainFreeVelocity_v_eq, strainFreeVelocity_ux_eq, strainFreeVelocity_uy_eq,
      strainFreeVelocity_vx_eq]
  rw [h1, show (fun y ↦ ψ y + P.poissonErrorStream y) =
      fun y ↦ ψ₁ y + ψ₂ y + P.poissonErrorStream y from funext fun y ↦ by rw [S.stream_eq],
    hP.strainFreeVelocity_combined_eq A (ω₁ := W₁.omega) S.stream₁.contDiffOn
      S.stream₂.contDiffOn g y]

/-- The remainder `U_A = u_A(ω₁) + u_A(ε̄₁)`: `|U_{A,g}(y)| ≤ (C_g(y) E_* + C_ε̄,g(y))/ρ_g(y)`. -/
theorem abs_modifiedRemainder_le (I : NonlinearTableInputs P A v e bf) (g : VelocityComponent)
    {y : ℝ^2} (hy : y ∈ quadrant) :
    |P.modifiedRemainder A W₁.omega ψ₁ g y| ≤
      (bf.vorticityVelocity g y * energyThreshold + bf.poissonVelocity g y) / g.supWeight y := by
  have hw := g.supWeight_pos (ne_zero_of_mem_quadrant hy)
  have h₁ := I.remainder W₁ ψ₁ energyThreshold energyThreshold_nonneg S.odd S.stream₁
    ((le_max_left _ _).trans S.energy_le) y hy g
  have h₂ := I.poissonVelocity g y hy
  rw [abs_mul, abs_of_pos hw] at h₁ h₂
  rw [FrozenProfile.modifiedRemainder, Pi.add_apply, Pi.add_apply, le_div_iff₀ hw]
  calc |A.remainder W₁.omega ψ₁ g y + A.remainder P.poissonErrorRemainder
        P.poissonErrorRemainderStream g y| * g.supWeight y
      ≤ (|A.remainder W₁.omega ψ₁ g y| + |A.remainder P.poissonErrorRemainder
        P.poissonErrorRemainderStream g y|) * g.supWeight y :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) hw.le
    _ ≤ _ := by linarith

/-- The functionals of `ω₁ + ε̄₁`: `|aᵢ(ω₁ + ε̄₁)| ≤ c_i E_* + |aᵢ(ε̄₁)|`-bound. -/
theorem abs_functional_le (I : NonlinearTableInputs P A v e bf) (i : Fin A.rank) :
    |A.functional i (fun y ↦ W₁.omega y + P.poissonErrorRemainder y)| ≤
      NonlinearTableBudget.functionalBound v e i := by
  rw [show (fun y ↦ W₁.omega y + P.poissonErrorRemainder y) =
    W₁.omega + P.poissonErrorRemainder from rfl, map_add]
  exact (abs_add_le _ _).trans (add_le_add (I.velocity.abs_functional_le energyThreshold_nonneg
    S.odd S.energy_le i (I.functional_nonneg i)) (I.poissonError.functional i))

/-- **The finite-mode velocity at a point**: `|U_{FM,g}(y)| ≤ finiteModeValue`. -/
theorem abs_finiteModeVelocity_le (I : NonlinearTableInputs P A v e bf) (g : VelocityComponent)
    {y : ℝ^2} (hy : y ∈ quadrant) :
    |P.finiteModeVelocity A W₁.omega ψ₂ g y| ≤ bn.finiteModeValue v e g y := by
  have happ : |A.approx (fun y ↦ W₁.omega y + P.poissonErrorRemainder y) g y| ≤
      ∑ i, NonlinearTableBudget.functionalBound v e i * |A.mode i g y| := by
    unfold VelocityApproximation.approx
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (S.abs_functional_le I i) (abs_nonneg _)
  have hmix : |mixedDerivAtOrigin P.poissonError * streamVelocity poissonCorrector g y| ≤
      e.mixed * |streamVelocity poissonCorrector g y| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right I.poissonError.mixed (abs_nonneg _)
  have h₂ := S.finiteVelocity_le g y hy
  unfold FrozenProfile.finiteModeVelocity NonlinearTableBudget.finiteModeValue
  have := abs_sub (A.approx (fun y ↦ W₁.omega y + P.poissonErrorRemainder y) g y +
    strainFreeVelocity ψ₂ g y) (mixedDerivAtOrigin P.poissonError *
      streamVelocity poissonCorrector g y)
  have := abs_add_le (A.approx (fun y ↦ W₁.omega y + P.poissonErrorRemainder y) g y)
    (strainFreeVelocity ψ₂ g y)
  linarith

/-- **The finite-mode velocity at two points**: `|δU_{FM,g}| ≤ finiteModeIncrement`. -/
theorem abs_finiteModeVelocity_sub_le (I : NonlinearTableInputs P A v e bf)
    (g : VelocityComponent) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    |P.finiteModeVelocity A W₁.omega ψ₂ g x - P.finiteModeVelocity A W₁.omega ψ₂ g z| ≤
      bn.finiteModeIncrement v e g x z := by
  have happ : |A.approx (fun y ↦ W₁.omega y + P.poissonErrorRemainder y) g x -
      A.approx (fun y ↦ W₁.omega y + P.poissonErrorRemainder y) g z| ≤
      ∑ i, NonlinearTableBudget.functionalBound v e i * |A.mode i g x - A.mode i g z| := by
    unfold VelocityApproximation.approx
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (S.abs_functional_le I i) (abs_nonneg _)
  have hmix : |mixedDerivAtOrigin P.poissonError * streamVelocity poissonCorrector g x -
      mixedDerivAtOrigin P.poissonError * streamVelocity poissonCorrector g z| ≤
      e.mixed * |streamVelocity poissonCorrector g x - streamVelocity poissonCorrector g z| := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right I.poissonError.mixed (abs_nonneg _)
  have h₂ := S.finiteVelocity_sub_le g x hx z hz hxz hne
  unfold FrozenProfile.finiteModeVelocity NonlinearTableBudget.finiteModeIncrement
  set a₁ := A.approx (fun y ↦ W₁.omega y + P.poissonErrorRemainder y) g x
  set a₂ := A.approx (fun y ↦ W₁.omega y + P.poissonErrorRemainder y) g z
  set m₁ := mixedDerivAtOrigin P.poissonError * streamVelocity poissonCorrector g x
  set m₂ := mixedDerivAtOrigin P.poissonError * streamVelocity poissonCorrector g z
  have hs : a₁ + strainFreeVelocity ψ₂ g x - m₁ - (a₂ + strainFreeVelocity ψ₂ g z - m₂) =
      (a₁ - a₂) + (strainFreeVelocity ψ₂ g x - strainFreeVelocity ψ₂ g z) - (m₁ - m₂) := by ring
  rw [hs]
  have := abs_sub ((a₁ - a₂) + (strainFreeVelocity ψ₂ g x - strainFreeVelocity ψ₂ g z)) (m₁ - m₂)
  have := abs_add_le (a₁ - a₂) (strainFreeVelocity ψ₂ g x - strainFreeVelocity ψ₂ g z)
  linarith

/-- **The velocity envelope bounds the strain-free combined velocity** at a point of the
quadrant. -/
theorem abs_strainFreePart_le (hP : P.Spec) (I : NonlinearTableInputs P A v e bf)
    (g : VelocityComponent) {y : ℝ^2} (hy : y ∈ quadrant) :
    |strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) g y| ≤
      bn.velocityEnvelope v e bf g y := by
  rw [S.strainFreePart_eq hP A g hy.2.le, NonlinearTableBudget.velocityEnvelope]
  exact (abs_add_le _ _).trans (add_le_add (S.abs_modifiedRemainder_le I g hy)
    (S.abs_finiteModeVelocity_le I g hy))

/-- The combined stream `ψ + (ψ̄ - φ̄^N)` vanishes on the vertical half-axis and on the boundary
and is `C²` on the closed upper half-plane. -/
private theorem combinedStream (hP : P.Spec) :
    ContDiffOn ℝ 2 (fun y ↦ ψ y + P.poissonErrorStream y) {x | 0 ≤ x 1} ∧
      (∀ q : ℝ^2, q 0 = 0 → 0 < q 1 → ψ q + P.poissonErrorStream q = 0) ∧
      ∀ q : ℝ^2, q 1 = 0 → ψ q + P.poissonErrorStream q = 0 := by
  have hψ := S.isHalfPlaneStream
  have hε := hP.isJetStream_poissonErrorStream
  refine ⟨hψ.contDiffOn.add (hε.contDiffOn.of_le (by norm_num)), fun q hq0 hq1 ↦ ?_,
    fun q hq ↦ ?_⟩
  · have hr : coordinateReflection (0 : Fin 2) q = q := by
      ext j
      fin_cases j
      · simp [coordinateReflection_apply_same, hq0]
      · simp [coordinateReflection_apply_of_ne]
    have h1 := hψ.odd q hq1.le
    have h2 := hε.odd q hq1
    rw [hr] at h1 h2
    linarith
  · have hq' : q = horizontalBoundaryPoint (q 0) := by
      ext j; fin_cases j <;> simp [horizontalBoundaryPoint, hq]
    have h1 := hψ.boundary (q 0)
    rw [← hq'] at h1
    rw [h1, hε.boundary q hq, add_zero]

/-- **`U/x₁` is a value of `U_x`** (the mean value theorem from the axis, where `U = 0` by the
oddness of the combined stream). -/
theorem exists_modifiedVelocity_u_div_eq (hP : P.Spec) {y : ℝ^2} (hy : y ∈ quadrant) :
    ∃ s ∈ Ioo (0 : ℝ) 1, P.modifiedVelocity ψ .u y / y 0 =
      P.modifiedVelocity ψ .ux !₂[s * y 0, y 1] := by
  obtain ⟨hC, hax, -⟩ := S.combinedStream hP
  set Ψ : ℝ^2 → ℝ := fun y ↦ ψ y + P.poissonErrorStream y
  set H : Set (ℝ^2) := {x | 0 ≤ x 1}
  have hU : UniqueDiffOn ℝ H := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have hF : ContDiffOn ℝ 1 (partialDerivWithin 1 Ψ H) H :=
    hC.partialDerivWithin (m := 1) 1 hU (by norm_num)
  have hp : (0 : ℝ) ≤ (!₂[0, y 1] : ℝ^2) 1 := by simpa using hy.2.le
  have h0 : partialDerivWithin 1 Ψ H !₂[0, y 1] = 0 := by
    refine partialDerivWithin_eq_zero_of_ray 1 hp
      ((hC.differentiableOn (by norm_num)) _ hp) fun t ht ↦ hax _ (by simp) ?_
    simp; linarith [hy.2]
  obtain ⟨s, hs, hEq⟩ := exists_eq_mul_partialDerivWithin_zero hF hy h0
  refine ⟨s, hs, ?_⟩
  have hq : (0 : ℝ) ≤ (!₂[s * y 0, y 1] : ℝ^2) 1 := by simpa using hy.2.le
  rw [hP.modifiedVelocity_eq S.contDiffOn_stream hy.2.le,
    hP.modifiedVelocity_eq S.contDiffOn_stream hq]
  change -partialDerivWithin 1 Ψ H y / y 0 = -partialDerivWithin 0 (partialDerivWithin 1 Ψ H) H _
  rw [hEq, neg_div, mul_div_cancel_left₀ _ hy.1.ne']

/-- **`V/x₂` is a value of `-U_x`** (the mean value theorem from the boundary, where `V = 0`, with
`V_y = -U_x`). -/
theorem exists_modifiedVelocity_v_div_eq (hP : P.Spec) {y : ℝ^2} (hy : y ∈ quadrant) :
    ∃ s ∈ Ioo (0 : ℝ) 1, P.modifiedVelocity ψ .v y / y 1 =
      -P.modifiedVelocity ψ .ux !₂[y 0, s * y 1] := by
  obtain ⟨hC, -, hbd⟩ := S.combinedStream hP
  set Ψ : ℝ^2 → ℝ := fun y ↦ ψ y + P.poissonErrorStream y
  set H : Set (ℝ^2) := {x | 0 ≤ x 1}
  have hU : UniqueDiffOn ℝ H := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have hF : ContDiffOn ℝ 1 (partialDerivWithin 0 Ψ H) H :=
    hC.partialDerivWithin (m := 1) 0 hU (by norm_num)
  have hp : (0 : ℝ) ≤ (!₂[y 0, 0] : ℝ^2) 1 := by simp
  have h0 : partialDerivWithin 0 Ψ H !₂[y 0, 0] = 0 := by
    refine partialDerivWithin_eq_zero_of_ray 0 hp
      ((hC.differentiableOn (by norm_num)) _ hp) fun t _ ↦ hbd _ (by simp)
  obtain ⟨s, hs, hEq⟩ := exists_eq_mul_partialDerivWithin_one hF hy h0
  refine ⟨s, hs, ?_⟩
  have hq : (0 : ℝ) ≤ (!₂[y 0, s * y 1] : ℝ^2) 1 := by
    simpa using mul_nonneg hs.1.le hy.2.le
  rw [hP.modifiedVelocity_eq S.contDiffOn_stream hy.2.le,
    hP.modifiedVelocity_eq S.contDiffOn_stream hq]
  change partialDerivWithin 0 Ψ H y / y 1 = -(-partialDerivWithin 0 (partialDerivWithin 1 Ψ H) H _)
  rw [hEq, mul_div_cancel_left₀ _ hy.2.ne', neg_neg,
    partialDerivWithin_partialDerivWithin_comm hC hq]

section Tables

variable {D : FiniteRankData} {v : VelocityBudget D.approx} {e : PoissonErrorBudget v}
  {st : SpaceTimeBudget D} {bh : NonlinearHolderBudget}

/-- `|Ũ_x|`, `|V_x|`, `|U_y|` within the gradient tables. -/
theorem abs_strainFreeGradient_le (hP : P.Spec) (I : NonlinearTableInputs P D.approx v e bf)
    (L : NonlinearTableCertificates P D v e st bf bw bh bn) (k : Fin 3) {y : ℝ^2}
    (hy : y ∈ quadrant) :
    |strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (gradientComponent k) y| ≤
      bf.strainFreeGradient k y :=
  (S.abs_strainFreePart_le hP I _ hy).trans (L.strainFreeGradient_ge k y hy)

/-- `|Ũ|`, `|Ṽ|` within the strain-free velocity tables. -/
theorem abs_strainFreeVelocity_le (hP : P.Spec) (I : NonlinearTableInputs P D.approx v e bf)
    (L : NonlinearTableCertificates P D v e st bf bw bh bn) (l : Fin 2) {y : ℝ^2}
    (hy : y ∈ quadrant) :
    |strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (planarComponent l) y| ≤
      bw.velocity l y :=
  (S.abs_strainFreePart_le hP I _ hy).trans (L.velocity_ge l y hy)

/-- `|U_x| ≤ a + |Ũ_x|`-table at a point of the quadrant. -/
private theorem abs_ux_le (hP : P.Spec) (I : NonlinearTableInputs P D.approx v e bf)
    (L : NonlinearTableCertificates P D v e st bf bw bh bn) {y : ℝ^2} (hy : y ∈ quadrant) :
    |P.modifiedVelocity ψ .ux y| ≤ P.strainBound + bf.strainFreeGradient 0 y := by
  have h := S.abs_strainFreeGradient_le hP I L 0 hy
  have hc := S.abs_modifiedStrain_le hP
  change |P.modifiedVelocity ψ .ux y - P.modifiedStrain ψ| ≤ _ at h
  calc |P.modifiedVelocity ψ .ux y| =
        |(P.modifiedVelocity ψ .ux y - P.modifiedStrain ψ) + P.modifiedStrain ψ| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- **The transport ratios** `|U/x₁|`, `|V/x₂|` within their tables. -/
theorem abs_transportRatio_le (hP : P.Spec) (I : NonlinearTableInputs P D.approx v e bf)
    (L : NonlinearTableCertificates P D v e st bf bw bh bn) {y : ℝ^2} (hy : y ∈ quadrant) :
    |P.modifiedVelocity ψ .u y / y 0| ≤ bf.transportRatio 0 y ∧
      |P.modifiedVelocity ψ .v y / y 1| ≤ bf.transportRatio 1 y := by
  have hc := S.abs_modifiedStrain_le hP
  obtain ⟨h₀, h₁⟩ := L.transportRatio_ge y hy
  constructor
  · rcases h₀ with h | h
    · have hv := S.abs_strainFreeVelocity_le hP I L 0 hy
      change |P.modifiedVelocity ψ .u y - P.modifiedStrain ψ * y 0| ≤ _ at hv
      have hy0 := hy.1
      have : P.modifiedVelocity ψ .u y / y 0 =
          (P.modifiedVelocity ψ .u y - P.modifiedStrain ψ * y 0) / y 0 + P.modifiedStrain ψ := by
        field_simp; ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos hy0]
      have : |P.modifiedVelocity ψ .u y - P.modifiedStrain ψ * y 0| / y 0 ≤
          bw.velocity 0 y / y 0 := div_le_div_of_nonneg_right hv hy0.le
      linarith
    · obtain ⟨s, hs, hEq⟩ := S.exists_modifiedVelocity_u_div_eq hP hy
      have hq : (!₂[s * y 0, y 1] : ℝ^2) ∈ quadrant := ⟨by simpa using mul_pos hs.1 hy.1,
        by simpa using hy.2⟩
      rw [hEq]
      exact (S.abs_ux_le hP I L hq).trans (by linarith [h s hs])
  · rcases h₁ with h | h
    · have hv := S.abs_strainFreeVelocity_le hP I L 1 hy
      change |P.modifiedVelocity ψ .v y + P.modifiedStrain ψ * y 1| ≤ _ at hv
      have hy1 := hy.2
      have : P.modifiedVelocity ψ .v y / y 1 =
          (P.modifiedVelocity ψ .v y + P.modifiedStrain ψ * y 1) / y 1 - P.modifiedStrain ψ := by
        field_simp; ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_of_pos hy1]
      have : |P.modifiedVelocity ψ .v y + P.modifiedStrain ψ * y 1| / y 1 ≤
          bw.velocity 1 y / y 1 := div_le_div_of_nonneg_right hv hy1.le
      linarith
    · obtain ⟨s, hs, hEq⟩ := S.exists_modifiedVelocity_v_div_eq hP hy
      have hq : (!₂[y 0, s * y 1] : ℝ^2) ∈ quadrant := ⟨by simpa using hy.1,
        by simpa using mul_pos hs.1 hy.2⟩
      rw [hEq, abs_neg]
      exact (S.abs_ux_le hP I L hq).trans (by linarith [h s hs])

/-- **The increments of `Ũ` and `Ṽ`**: the endpoint values, or the mean value theorem on the
segment with `DŨ = (Ũ_x, U_y)`, `DṼ = (V_x, -Ũ_x)` of the actual combined velocity and the segment
maxima of the gradient tables. -/
theorem abs_strainFreeVelocity_sub_le (hP : P.Spec) (I : NonlinearTableInputs P D.approx v e bf)
    (L : NonlinearTableCertificates P D v e st bf bw bh bn) (l : Fin 2) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    |strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (planarComponent l) x -
        strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (planarComponent l) z| ≤
      bn.strainFreeIncrement bw l x z := by
  obtain ⟨hC, -, -⟩ := S.combinedStream hP
  have hU : UniqueDiffOn ℝ {x : ℝ^2 | 0 ≤ x 1} := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have hseg : segment ℝ x z ⊆ quadrant := convex_quadrant.segment_subset hx hz
  have hH : ∀ y ∈ segment ℝ x z, y ∈ {x : ℝ^2 | 0 ≤ x 1} := fun y hy ↦
    Boussinesq.upperHalfPlane_subset_closed (hseg hy).2
  have hUeq : ∀ y ∈ {x : ℝ^2 | 0 ≤ x 1}, ∀ g, P.modifiedVelocity ψ g y =
      streamVelocity (fun y ↦ ψ y + P.poissonErrorStream y) g y := fun y hy g ↦
    hP.modifiedVelocity_eq S.contDiffOn_stream hy g
  have hev : ∀ y ∈ upperHalfPlane, ∀ g, (fun y ↦ P.modifiedVelocity ψ g y) =ᶠ[𝓝 y]
      fun y ↦ streamVelocity (fun y ↦ ψ y + P.poissonErrorStream y) g y :=
    fun y hy g ↦ Filter.eventually_of_mem (isOpen_upperHalfPlane.mem_nhds hy) fun y' hy' ↦
      hUeq y' (Boussinesq.upperHalfPlane_subset_closed hy') g
  refine le_min ?_ ?_
  · exact (abs_sub _ _).trans (add_le_add (S.abs_strainFreeVelocity_le hP I L l hx)
      (S.abs_strainFreeVelocity_le hP I L l hz))
  have hG : ∀ k, ∀ y ∈ segment ℝ x z,
      |strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (gradientComponent k) y| ≤
        bn.gradientMax k x z := fun k y hy ↦
    (S.abs_strainFreeGradient_le hP I L k (hseg hy)).trans
      (L.gradientMax_ge k x hx z hz hxz hne y hy)
  have hG0 := hG 0
  have hG1 := hG 1
  have hG2 := hG 2
  simp only [gradientComponent, strainFreePart, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hG0 hG1 hG2
  fin_cases l
  · have hF : ContDiffOn ℝ 1 (partialDerivWithin 1 (fun y ↦ ψ y + P.poissonErrorStream y)
        {x | 0 ≤ x 1}) {x | 0 ≤ x 1} := hC.partialDerivWithin (m := 1) 1 hU (by norm_num)
    have hd : ∀ y ∈ segment ℝ x z, HasFDerivAt
        (fun y ↦ P.modifiedVelocity ψ .u y - P.modifiedStrain ψ * y 0)
        (-fderivWithin ℝ (partialDerivWithin 1 (fun y ↦ ψ y + P.poissonErrorStream y)
          {x | 0 ≤ x 1}) {x | 0 ≤ x 1} y -
          P.modifiedStrain ψ • (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ)) y := by
      intro y hy
      have hy' : y ∈ upperHalfPlane := (hseg hy).2
      have h := ((hasFDerivAt_fderivWithin_of_contDiffOn hF hy').neg).sub
        ((EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).hasFDerivAt.const_smul
          (P.modifiedStrain ψ))
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [hev y hy' .u] with y' h'
      rw [h']
      simp [streamVelocity]
    have key := abs_sub_le_of_hasFDerivAt_segment hd (M₀ := bn.gradientMax 0 x z)
      (M₁ := bn.gradientMax 2 x z) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · simpa [NonlinearTableBudget.strainFreeIncrement, planarComponent, strainFreePart] using key
    · have h := hG0 y hy
      rw [hUeq y (hH y hy) .ux] at h
      convert h using 2
      simp [streamVelocity, PDE.partialDerivWithin]
    · have h := hG2 y hy
      rw [hUeq y (hH y hy) .uy] at h
      convert h using 2
      simp [streamVelocity, PDE.partialDerivWithin]
  · have hF : ContDiffOn ℝ 1 (partialDerivWithin 0 (fun y ↦ ψ y + P.poissonErrorStream y)
        {x | 0 ≤ x 1}) {x | 0 ≤ x 1} := hC.partialDerivWithin (m := 1) 0 hU (by norm_num)
    have hd : ∀ y ∈ segment ℝ x z, HasFDerivAt
        (fun y ↦ P.modifiedVelocity ψ .v y + P.modifiedStrain ψ * y 1)
        (fderivWithin ℝ (partialDerivWithin 0 (fun y ↦ ψ y + P.poissonErrorStream y)
          {x | 0 ≤ x 1}) {x | 0 ≤ x 1} y +
          P.modifiedStrain ψ • (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ)) y := by
      intro y hy
      have hy' : y ∈ upperHalfPlane := (hseg hy).2
      have h := (hasFDerivAt_fderivWithin_of_contDiffOn hF hy').add
        ((EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).hasFDerivAt.const_smul
          (P.modifiedStrain ψ))
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [hev y hy' .v] with y' h'
      rw [h']
      simp [streamVelocity]
    have key := abs_sub_le_of_hasFDerivAt_segment hd (M₀ := bn.gradientMax 1 x z)
      (M₁ := bn.gradientMax 0 x z) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · simpa [NonlinearTableBudget.strainFreeIncrement, planarComponent, strainFreePart] using key
    · have h := hG1 y hy
      rw [hUeq y (hH y hy) .vx] at h
      convert h using 2
      simp [streamVelocity, PDE.partialDerivWithin]
    · have h := hG0 y hy
      rw [hUeq y (hH y hy) .ux] at h
      have hcomm := partialDerivWithin_partialDerivWithin_comm hC (hH y hy)
      rw [← abs_neg]
      convert h using 2
      change -(partialDerivWithin 1 (partialDerivWithin 0 (fun y ↦ ψ y + P.poissonErrorStream y)
        {x | 0 ≤ x 1}) {x | 0 ≤ x 1} y + _) = _
      rw [hcomm]
      simp [streamVelocity]
      ring

end Tables

/-- **The Hölder bound of the weighted remainder on a leg** parallel to the coordinate axis `i`:
`|δ(ψ_f U_{f,A})| ≤ remainderQuotientBound · |a_i - c_i|^{1/2}`. -/
theorem abs_weightedModifiedRemainder_sub_le (I : NonlinearTableInputs P A v e bf)
    (f : VelocityComponent) (i : Fin 2) {a c : ℝ^2} (ha : a ∈ quadrant) (hc : c ∈ quadrant)
    (hac : ∀ k ≠ i, a k = c k) :
    |P.weightedModifiedRemainder A W₁.omega ψ₁ f a -
        P.weightedModifiedRemainder A W₁.omega ψ₁ f c| ≤
      remainderQuotientBound v e f i a c * |a i - c i| ^ (1 / 2 : ℝ) := by
  have hdist : dist a c = |a i - c i| := by
    rw [HolderSpace.dist_eq_dist_apply hac, Real.dist_eq]
  have hr : 0 ≤ |a i - c i| ^ (1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have hμ := growScale_pos 0
  have hmin : |f.seminormWeight a * A.remainder W₁.omega ψ₁ f a -
      f.seminormWeight c * A.remainder W₁.omega ψ₁ f c| ≤
      min (max (v.holder f 0 i a c) 0 * energyThreshold)
        (max (v.holder f 1 i a c) 0 * (energyThreshold / growScale 0)) *
        |a i - c i| ^ (1 / 2 : ℝ) := by
    rcases eq_or_ne a c with rfl | hne
    · simp only [sub_self, abs_zero]
      exact mul_nonneg (le_min (mul_nonneg (le_max_right _ _) energyThreshold_nonneg)
        (mul_nonneg (le_max_right _ _) (div_nonneg energyThreshold_nonneg hμ.le)))
        (Real.rpow_nonneg le_rfl _)
    have hpos : 0 < ‖a - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hnorm : ‖a - c‖ = |a i - c i| := by rw [← dist_eq_norm, hdist]
    have hrev : a i.rev = c i.rev := hac _ (by fin_cases i <;> decide)
    have hE₃ : energy₃ W₁ ≤ ENNReal.ofReal energyThreshold := (le_max_left _ _).trans S.energy_le
    have hc₀ := velocityControl_decayWeight_le I.gamma_le S.odd hE₃ f
    have hc₁ := velocityControl_growWeight_le I.gamma_le S.odd energyThreshold_nonneg hE₃ f
    have h₀ := abs_le_of_ofReal_div_le' energyThreshold_nonneg (Real.rpow_pos_of_pos hpos _)
      ((I.velocity.holder f 0 i W₁.omega ψ₁ S.odd S.stream₁
        (hc₀.trans_lt ENNReal.ofReal_lt_top) a ha c hc hrev hne).trans (mul_le_mul' le_rfl hc₀))
    have h₁ := abs_le_of_ofReal_div_le' (div_nonneg energyThreshold_nonneg hμ.le)
      (Real.rpow_pos_of_pos hpos _)
      ((I.velocity.holder f 1 i W₁.omega ψ₁ S.odd S.stream₁
        (hc₁.trans_lt ENNReal.ofReal_lt_top) a ha c hc hrev hne).trans (mul_le_mul' le_rfl hc₁))
    rw [hnorm] at h₀ h₁
    rw [min_mul_of_nonneg _ _ hr]
    exact le_min h₀ h₁
  have hP2 : |P.poissonVelocityRemainder A f a - P.poissonVelocityRemainder A f c| ≤
      poissonQuotientBound v e f i a c * |a i - c i| ^ (1 / 2 : ℝ) := by
    rcases eq_or_ne a c with rfl | hne
    · simp
    have hrev : a i.rev = c i.rev := hac _ (by fin_cases i <;> decide)
    have h := I.poissonHolder f i a ha c hc hrev hne
    rwa [← dist_eq_norm, hdist] at h
  rw [FrozenProfile.weightedModifiedRemainder_eq, FrozenProfile.weightedModifiedRemainder_eq,
    remainderQuotientBound, add_mul]
  calc |f.seminormWeight a * A.remainder W₁.omega ψ₁ f a + P.poissonVelocityRemainder A f a -
        (f.seminormWeight c * A.remainder W₁.omega ψ₁ f c + P.poissonVelocityRemainder A f c)|
      = |(f.seminormWeight a * A.remainder W₁.omega ψ₁ f a -
          f.seminormWeight c * A.remainder W₁.omega ψ₁ f c) +
          (P.poissonVelocityRemainder A f a - P.poissonVelocityRemainder A f c)| := by
        congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hmin hP2)

/-- **The Hölder bound of the weighted remainder on the rectangular paths**:
`|ψ_f U_{f,A}(x) - ψ_f U_{f,A}(z)| ≤ remainderPathBound`. -/
theorem abs_weightedModifiedRemainder_sub_le_path (I : NonlinearTableInputs P A v e bf)
    (f : VelocityComponent) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) :
    |P.weightedModifiedRemainder A W₁.omega ψ₁ f x -
        P.weightedModifiedRemainder A W₁.omega ψ₁ f z| ≤ remainderPathBound v e f x z := by
  set W := P.weightedModifiedRemainder A W₁.omega ψ₁ f
  have hw : (!₂[z 0, x 1] : ℝ^2) ∈ quadrant := ⟨by simpa using hz.1, by simpa using hx.2⟩
  have hw' : (!₂[x 0, z 1] : ℝ^2) ∈ quadrant := ⟨by simpa using hx.1, by simpa using hz.2⟩
  have l₁ := S.abs_weightedModifiedRemainder_sub_le I f 0 hx hw (c := !₂[z 0, x 1])
    fun k hk ↦ by fin_cases k <;> simp_all
  have l₂ := S.abs_weightedModifiedRemainder_sub_le I f 1 hw hz (a := !₂[z 0, x 1])
    fun k hk ↦ by fin_cases k <;> simp_all
  have l₃ := S.abs_weightedModifiedRemainder_sub_le I f 1 hx hw' (c := !₂[x 0, z 1])
    fun k hk ↦ by fin_cases k <;> simp_all
  have l₄ := S.abs_weightedModifiedRemainder_sub_le I f 0 hw' hz (a := !₂[x 0, z 1])
    fun k hk ↦ by fin_cases k <;> simp_all
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at l₁ l₂ l₃ l₄
  refine le_min ?_ ?_
  · calc |W x - W z| = |(W x - W !₂[z 0, x 1]) + (W !₂[z 0, x 1] - W z)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add l₁ l₂)
  · calc |W x - W z| = |(W x - W !₂[x 0, z 1]) + (W !₂[x 0, z 1] - W z)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add l₃ l₄)

section Increments

variable {D : FiniteRankData} {v : VelocityBudget D.approx} {e : PoissonErrorBudget v}
  {st : SpaceTimeBudget D} {bh : NonlinearHolderBudget}

/-- **The weighted gradient increments** `|δ(ψ₁ Ũ_g)| ≤ weightedGradientIncrement`. -/
theorem abs_weightedGradient_sub_le (hP : P.Spec) (I : NonlinearTableInputs P D.approx v e bf)
    (L : NonlinearTableCertificates P D v e st bf bw bh bn) (k : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    |strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (gradientComponent k) x *
          holderWeight 0 x -
        strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (gradientComponent k) z *
          holderWeight 0 z| ≤ bn.weightedGradientIncrement v e bf k x z := by
  have hψx := holderWeight_pos 0 (ne_zero_of_mem_quadrant hx)
  have hψz := holderWeight_pos 0 (ne_zero_of_mem_quadrant hz)
  refine le_min ?_ ?_
  · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hψx]
      exact mul_le_mul_of_nonneg_right (S.abs_strainFreeGradient_le hP I L k hx) hψx.le
    · rw [abs_mul, abs_of_pos hψz]
      exact mul_le_mul_of_nonneg_right (S.abs_strainFreeGradient_le hP I L k hz) hψz.le
  have hsplit : ∀ y ∈ quadrant,
      strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (gradientComponent k) y *
          holderWeight 0 y =
        P.weightedModifiedRemainder D.approx W₁.omega ψ₁ (gradientComponent k) y +
          P.finiteModeVelocity D.approx W₁.omega ψ₂ (gradientComponent k) y *
            holderWeight 0 y := fun y hy ↦ by
    rw [S.strainFreePart_eq hP D.approx _ hy.2.le, FrozenProfile.weightedModifiedRemainder,
      seminormWeight_gradientComponent]
    ring
  rw [hsplit x hx, hsplit z hz]
  have h₁ := S.abs_weightedModifiedRemainder_sub_le_path I (gradientComponent k) hx hz
  have h₂ := abs_mul_sub_mul_le_productBound
    (S.abs_finiteModeVelocity_sub_le I (gradientComponent k) hx hz hxz hne)
    (S.abs_finiteModeVelocity_le I (gradientComponent k) hx)
    (S.abs_finiteModeVelocity_le I (gradientComponent k) hz)
    (le_refl |holderWeight 0 x - holderWeight 0 z|) (abs_of_pos hψx).le (abs_of_pos hψz).le
  calc _ = |(P.weightedModifiedRemainder D.approx W₁.omega ψ₁ (gradientComponent k) x -
          P.weightedModifiedRemainder D.approx W₁.omega ψ₁ (gradientComponent k) z) +
        (P.finiteModeVelocity D.approx W₁.omega ψ₂ (gradientComponent k) x * holderWeight 0 x -
          P.finiteModeVelocity D.approx W₁.omega ψ₂ (gradientComponent k) z *
            holderWeight 0 z)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-- **The gradient increments** `|δŨ_g| ≤ gradientIncrement`. -/
theorem abs_strainFreeGradient_sub_le (hP : P.Spec) (I : NonlinearTableInputs P D.approx v e bf)
    (L : NonlinearTableCertificates P D v e st bf bw bh bn) (k : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    |strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (gradientComponent k) x -
        strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (gradientComponent k) z| ≤
      bn.gradientIncrement v e bf k x z := by
  set f := strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (gradientComponent k)
  have hψx := holderWeight_pos 0 (ne_zero_of_mem_quadrant hx)
  have hψz := holderWeight_pos 0 (ne_zero_of_mem_quadrant hz)
  have hGx := S.abs_strainFreeGradient_le hP I L k hx
  have hGz := S.abs_strainFreeGradient_le hP I L k hz
  refine le_min ((abs_sub _ _).trans (add_le_add hGx hGz)) ?_
  have hw := S.abs_weightedGradient_sub_le hP I L k hx hz hxz hne
  have heq : f x - f z = (f x * holderWeight 0 x - f z * holderWeight 0 z) / holderWeight 0 x +
      f z * holderWeight 0 z * ((holderWeight 0 x)⁻¹ - (holderWeight 0 z)⁻¹) := by
    field_simp
    ring
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hψx]
    exact div_le_div_of_nonneg_right hw hψx.le
  · rw [abs_mul, abs_mul, abs_of_pos hψz]
    gcongr

/-- **The increments of the combined velocity**: `|U(x) - U(z)|` and `|V(x) - V(z)|` within the
increment envelope. -/
theorem abs_modifiedVelocity_sub_le (hP : P.Spec) (I : NonlinearTableInputs P D.approx v e bf)
    (L : NonlinearTableCertificates P D v e st bf bw bh bn) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    |P.modifiedVelocity ψ .u x - P.modifiedVelocity ψ .u z| ≤
        bn.velocityIncrementEnvelope P bw 0 x z ∧
      |P.modifiedVelocity ψ .v x - P.modifiedVelocity ψ .v z| ≤
        bn.velocityIncrementEnvelope P bw 1 x z := by
  have hc := S.abs_modifiedStrain_le hP
  have h₀ := S.abs_strainFreeVelocity_sub_le hP I L 0 hx hz hxz hne
  have h₁ := S.abs_strainFreeVelocity_sub_le hP I L 1 hx hz hxz hne
  simp only [planarComponent, Matrix.cons_val_zero, Matrix.cons_val_one, strainFreePart] at h₀ h₁
  constructor
  · rw [NonlinearTableBudget.velocityIncrementEnvelope]
    calc |P.modifiedVelocity ψ .u x - P.modifiedVelocity ψ .u z| =
          |(P.modifiedVelocity ψ .u x - P.modifiedStrain ψ * x 0 -
            (P.modifiedVelocity ψ .u z - P.modifiedStrain ψ * z 0)) +
            P.modifiedStrain ψ * (x 0 - z 0)| := by ring_nf
      _ ≤ _ := by
          refine (abs_add_le _ _).trans (add_le_add h₀ ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  · rw [NonlinearTableBudget.velocityIncrementEnvelope]
    calc |P.modifiedVelocity ψ .v x - P.modifiedVelocity ψ .v z| =
          |(P.modifiedVelocity ψ .v x + P.modifiedStrain ψ * x 1 -
            (P.modifiedVelocity ψ .v z + P.modifiedStrain ψ * z 1)) -
            P.modifiedStrain ψ * (x 1 - z 1)| := by ring_nf
      _ ≤ _ := by
          refine (abs_sub _ _).trans (add_le_add h₁ ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

/-- The Hölder energy bounds of `W₁` at two points: `B_j |δ(W₁ⱼ ψⱼ)| ≤ E_*` and
`|W₁ⱼ ψⱼ(y)| ≤ R_j(y)`. -/
theorem holderFactor_mul_abs_sub_le (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant)
    (hz : z ∈ quadrant) (hne : x ≠ z) :
    holderFactor j x z * |W₁.component j x * holderWeight j x -
      W₁.component j z * holderWeight j z| ≤ energyThreshold :=
  holderScale_mul_holderGap_mul_abs_sub_le energyThreshold_nonneg S.energy_le j hx hz hne

/-- `|W₁ⱼ ψⱼ(y)| ≤ R_j(y)`: `E₄` bounds `|W₁ⱼ| φⱼ` and `μ_{g,j} |W₁ⱼ| φ_{g,j}`. -/
theorem abs_mul_holderWeight_le (j : Fin 3) {y : ℝ^2} (hy : y ∈ quadrant) :
    |W₁.component j y * holderWeight j y| ≤ holderValue j y := by
  have hd := EnergyComponent.scale_mul_abs_value_le energyThreshold_nonneg S.energy_le
    (.decay j) (p := y) hy
  have hg := EnergyComponent.scale_mul_abs_value_le energyThreshold_nonneg S.energy_le
    (.grow j) (p := y) hy
  simp only [EnergyComponent.scale, EnergyComponent.value, one_mul] at hd hg
  rw [abs_mul, abs_of_pos (decayWeight_pos j hy)] at hd
  rw [abs_mul, abs_of_pos (growWeight_pos j hy)] at hg
  exact abs_mul_holderWeight_le_holderValue j hy hd hg

/-- **The stretching bound (D.14c) with the energy values within the stretching envelope**: the
bound `stretchHolderBound` with `B_k = μ_{h,k} g_k(x - z)`, `R_k = holderValue k z` and `E = E_*`
is at most `stretchEnvelope`, by the tables of the gradient and its increments. -/
theorem stretchHolderBound_le_stretchEnvelope (hP : P.Spec)
    (I : NonlinearTableInputs P D.approx v e bf)
    (L : NonlinearTableCertificates P D v e st bf bw bh bn) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    stretchHolderBound (P.modifiedVelocity ψ) (P.modifiedStrain ψ) x z
        (fun k ↦ holderFactor k x z) (fun k ↦ holderValue k z) energyThreshold j ≤
      bn.stretchEnvelope v e P bf j x z := by
  have hc := S.abs_modifiedStrain_le hP
  have hE := energyThreshold_nonneg
  have hG : ∀ k, |strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (gradientComponent k)
      x| ≤ bf.strainFreeGradient k x := fun k ↦ S.abs_strainFreeGradient_le hP I L k hx
  have hΔ : ∀ k, |strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (gradientComponent k)
      x - strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (gradientComponent k) z| ≤
      bn.gradientIncrement v e bf k x z := fun k ↦
    S.abs_strainFreeGradient_sub_le hP I L k hx hz hxz hne
  have hB := fun k ↦ (holderFactor_pos k (x := x) (z := z) hne).le
  have hR := fun k ↦ holderValue_nonneg k hz
  have hG0 := hG 0; have hG1 := hG 1; have hG2 := hG 2
  have hΔ0 := hΔ 0; have hΔ1 := hΔ 1; have hΔ2 := hΔ 2
  simp only [gradientComponent, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hG0 hG1 hG2 hΔ0 hΔ1 hΔ2
  have hB12 : 0 ≤ holderFactor 1 x z / holderFactor 2 x z := div_nonneg (hB 1) (hB 2)
  have hB21 : 0 ≤ holderFactor 2 x z / holderFactor 1 x z := div_nonneg (hB 2) (hB 1)
  have hB1 := hB 1; have hB2 := hB 2; have hR1 := hR 1; have hR2 := hR 2
  fin_cases j
  · change |P.modifiedStrain ψ| * energyThreshold ≤ P.strainBound * energyThreshold
    exact mul_le_mul_of_nonneg_right hc hE
  · change |P.modifiedStrain ψ - strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) .ux x| *
          energyThreshold +
        holderFactor 1 x z * |strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) .ux x -
          strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) .ux z| * holderValue 1 z +
        (holderFactor 1 x z / holderFactor 2 x z *
            |strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) .vx x| * energyThreshold +
          holderFactor 1 x z * |strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) .vx x -
            strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) .vx z| * holderValue 2 z) ≤
      (P.strainBound + bf.strainFreeGradient 0 x) * energyThreshold +
        holderFactor 1 x z * bn.gradientIncrement v e bf 0 x z * holderValue 1 z +
      (holderFactor 1 x z / holderFactor 2 x z * bf.strainFreeGradient 1 x * energyThreshold +
        holderFactor 1 x z * bn.gradientIncrement v e bf 1 x z * holderValue 2 z)
    have h1 : |P.modifiedStrain ψ -
        strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) .ux x| ≤
        P.strainBound + bf.strainFreeGradient 0 x := (abs_sub _ _).trans (add_le_add hc hG0)
    gcongr
  · change |3 * P.modifiedStrain ψ +
          strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) .ux x| * energyThreshold +
        holderFactor 2 x z * |strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) .ux x -
          strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) .ux z| * holderValue 2 z +
        (holderFactor 2 x z / holderFactor 1 x z *
            |strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) .uy x| * energyThreshold +
          holderFactor 2 x z * |strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) .uy x -
            strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) .uy z| * holderValue 1 z) ≤
      (3 * P.strainBound + bf.strainFreeGradient 0 x) * energyThreshold +
        holderFactor 2 x z * bn.gradientIncrement v e bf 0 x z * holderValue 2 z +
      (holderFactor 2 x z / holderFactor 1 x z * bf.strainFreeGradient 2 x * energyThreshold +
        holderFactor 2 x z * bn.gradientIncrement v e bf 2 x z * holderValue 1 z)
    have h1 : |3 * P.modifiedStrain ψ +
        strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) .ux x| ≤
        3 * P.strainBound + bf.strainFreeGradient 0 x := by
      refine (abs_add_le _ _).trans (add_le_add ?_ hG0)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    gcongr

/-- **The stretching piece (D.14c) of a state `G`** within the stretching envelope, from the
bounds of `G` at the pair that the energy gives: `B_k |δ(Gₖ ψₖ)| ≤ E_*` and
`|Gₖ ψₖ(z)| ≤ R_k(z)` for every component `k` (the stretching couples `η` and `ξ`). The velocity,
the strain and the tables come from the state `S`; `G` need not be its `W₁`. -/
theorem holderStretch_le_of_bounds (hP : P.Spec) (I : NonlinearTableInputs P D.approx v e bf)
    (L : NonlinearTableCertificates P D v e st bf bw bh bn) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z)
    {G : PerturbationState}
    (hH : ∀ k, holderFactor k x z * |G.component k x * holderWeight k x -
      G.component k z * holderWeight k z| ≤ energyThreshold)
    (hV : ∀ k, |G.component k z * holderWeight k z| ≤ holderValue k z) :
    (holderScale j : ℝ) * holderGap j (x - z) *
        |(stretchTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ) G).component j x *
            holderWeight j x -
          (stretchTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ) G).component j z *
            holderWeight j z| ≤
      bn.stretchEnvelope v e P bf j x z :=
  (mul_abs_stretchTerm_sub_le (P.modifiedVelocity ψ) (P.modifiedStrain ψ) G
    (B := fun j ↦ holderFactor j x z) (R := fun j ↦ holderValue j z) (E := energyThreshold)
    (fun j ↦ holderFactor_pos j hne) hH hV j).trans
    (S.stretchHolderBound_le_stretchEnvelope hP I L j hx hz hxz hne)

/-- **The stretching piece (D.14c)** within the stretching envelope. -/
theorem holderStretch_le (hP : P.Spec) (I : NonlinearTableInputs P D.approx v e bf)
    (L : NonlinearTableCertificates P D v e st bf bw bh bn) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    (holderScale j : ℝ) * holderGap j (x - z) *
        |(stretchTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ) W₁).component j x *
            holderWeight j x -
          (stretchTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ) W₁).component j z *
            holderWeight j z| ≤
      bn.stretchEnvelope v e P bf j x z :=
  S.holderStretch_le_of_bounds hP I L j hx hz hxz hne
    (fun k ↦ S.holderFactor_mul_abs_sub_le k hx hz hne) (fun k ↦ S.abs_mul_holderWeight_le k hz)

/-- **The increment of the strain-free transport rate** `T_A = Ũ·∇ψⱼ/ψⱼ`. -/
theorem abs_weightRate_sub_le (hP : P.Spec) (I : NonlinearTableInputs P D.approx v e bf)
    (L : NonlinearTableCertificates P D v e st bf bw bh bn) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    |weightRate (strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ)) (holderWeight j) x -
        weightRate (strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ))
          (holderWeight j) z| ≤
      bn.transportRateIncrement v e bf bw j x z := by
  rw [weightRate_eq_sum, weightRate_eq_sum, ← Finset.sum_sub_distrib]
  refine le_min ?_ ?_
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    exact abs_mul_sub_mul_le_productBound (S.abs_strainFreeVelocity_sub_le hP I L l hx hz hxz hne)
      (S.abs_strainFreeVelocity_le hP I L l hx) (S.abs_strainFreeVelocity_le hP I L l hz) le_rfl
      le_rfl le_rfl
  · have hsplit : ∀ l, ∀ y ∈ quadrant, strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ)
          (planarComponent l) y * weightRateCoefficient j l y =
        P.weightedModifiedRemainder D.approx W₁.omega ψ₁ (planarComponent l) y *
            remainderRateCoefficient j l y +
          P.finiteModeVelocity D.approx W₁.omega ψ₂ (planarComponent l) y *
            weightRateCoefficient j l y := fun l y hy ↦ by
      have hu := (velocityHolderWeight_pos (ne_zero_of_mem_quadrant hy)).ne'
      rw [S.strainFreePart_eq hP D.approx _ hy.2.le, FrozenProfile.weightedModifiedRemainder,
        seminormWeight_planarComponent, remainderRateCoefficient]
      field_simp
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [hsplit l x hx, hsplit l z hz]
    have hrv : ∀ y ∈ quadrant,
        |P.weightedModifiedRemainder D.approx W₁.omega ψ₁ (planarComponent l) y| ≤
          bf.remainderValue (planarComponent l) y := fun y hy ↦ by
      have hw := (planarComponent l).seminormWeight_pos (ne_zero_of_mem_quadrant hy)
      have hs := (planarComponent l).supWeight_pos (ne_zero_of_mem_quadrant hy)
      rw [FrozenProfile.weightedModifiedRemainder, abs_mul, abs_of_pos hw,
        ForcingBudget.remainderValue, div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (S.abs_modifiedRemainder_le I _ hy) hw.le
    have h₁ := abs_mul_sub_mul_le_productBound (g₁ := remainderRateCoefficient j l x)
      (g₂ := remainderRateCoefficient j l z)
      (S.abs_weightedModifiedRemainder_sub_le_path I (planarComponent l) hx hz)
      (hrv x hx) (hrv z hz) le_rfl le_rfl le_rfl
    have h₂ := abs_mul_sub_mul_le_productBound (g₁ := weightRateCoefficient j l x)
      (g₂ := weightRateCoefficient j l z)
      (S.abs_finiteModeVelocity_sub_le I (planarComponent l) hx hz hxz hne)
      (S.abs_finiteModeVelocity_le I (planarComponent l) hx)
      (S.abs_finiteModeVelocity_le I (planarComponent l) hz) le_rfl le_rfl le_rfl
    calc _ = |(P.weightedModifiedRemainder D.approx W₁.omega ψ₁ (planarComponent l) x *
            remainderRateCoefficient j l x -
          P.weightedModifiedRemainder D.approx W₁.omega ψ₁ (planarComponent l) z *
            remainderRateCoefficient j l z) +
          (P.finiteModeVelocity D.approx W₁.omega ψ₂ (planarComponent l) x *
            weightRateCoefficient j l x -
          P.finiteModeVelocity D.approx W₁.omega ψ₂ (planarComponent l) z *
            weightRateCoefficient j l z)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h₁ h₂)

/-- **The transport piece (D.14b) of a state `G`** within the transport envelope up to endpoint
errors: from the Hölder bound `B_j |δ(Gⱼ ψⱼ)| ≤ E_*` and `|Gⱼ ψⱼ| ≤ R_j + d` at the two points
(`dx`, `dz ≥ 0`), it is at most the envelope plus `B_j |δT_A| dz + B_j |δT_c| (dx + dz)`, with the
strain-free rate `T_A = weightRate Ũ ψⱼ` and the strain rate `T_c = U_x(0) (x ∂ₓψⱼ - y ∂ᵧψⱼ)/ψⱼ`.
The velocity, the strain and the tables come from the state `S`; `G` need not be its `W₁`. -/
theorem holderTransport_le_of_bounds_add (hP : P.Spec)
    (I : NonlinearTableInputs P D.approx v e bf)
    (L : NonlinearTableCertificates P D v e st bf bw bh bn) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z)
    {G : PerturbationState}
    (hH : holderFactor j x z * |G.component j x * holderWeight j x -
      G.component j z * holderWeight j z| ≤ energyThreshold) {dx dz : ℝ} (hdx : 0 ≤ dx)
    (hdz : 0 ≤ dz) (hVx : |G.component j x * holderWeight j x| ≤ holderValue j x + dx)
    (hVz : |G.component j z * holderWeight j z| ≤ holderValue j z + dz) :
    (holderScale j : ℝ) *
        |(holderWeightTransport j (velocityField (P.modifiedVelocity ψ)) x *
              (G.component j x * holderWeight j x) -
            holderWeightTransport j (velocityField (P.modifiedVelocity ψ)) z *
              (G.component j z * holderWeight j z)) * holderGap j (x - z)| ≤
      bn.transportEnvelope v e P bf bw j x z +
        holderFactor j x z *
          |weightRate (strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ))
              (holderWeight j) x -
            weightRate (strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ))
              (holderWeight j) z| * dz +
        holderFactor j x z *
          |P.modifiedStrain ψ * strainWeightRate j x - P.modifiedStrain ψ * strainWeightRate j z| *
            (dx + dz) := by
  set c := P.modifiedStrain ψ
  set V := strainFreePart (P.modifiedVelocity ψ) c
  have hT : ∀ y ∈ quadrant, holderWeightTransport j (velocityField (P.modifiedVelocity ψ)) y =
      c * strainWeightRate j y + weightRate V (holderWeight j) y := fun y hy ↦ by
    rw [holderWeightTransport_eq_weightRate j _ hy.2,
      weightRate_eq_add (V := V) (F := 0) (c := c) (by simp [V, strainFreePart])
        (by simp [V, strainFreePart])]
    simp [weightRate, transportTerm, strainWeightRate, mul_div_assoc]
  have hc := S.abs_modifiedStrain_le hP
  have hE := energyThreshold_nonneg
  have hg := holderGap_nonneg j (x - z)
  rw [hT x hx, hT z hz, abs_mul, abs_of_nonneg hg, mul_comm |_| (holderGap j (x - z)),
    ← mul_assoc]
  change holderFactor j x z * _ ≤ _
  have hmin : min |G.component j x * holderWeight j x| |G.component j z * holderWeight j z| ≤
      min (holderValue j x) (holderValue j z) + (dx + dz) := by
    refine (min_le_min hVx hVz).trans ?_
    rcases le_total (holderValue j x) (holderValue j z) with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
  have h := holderScale_mul_abs_weightTransport_sub_le (holderFactor_pos j hne) hH hVz
    (R' := min (holderValue j x) (holderValue j z) + (dx + dz)) hmin
    (Tcx := c * strainWeightRate j x) (Tcz := c * strainWeightRate j z)
    (Tax := weightRate V (holderWeight j) x) (Taz := weightRate V (holderWeight j) z)
  refine h.trans ?_
  rw [mul_add, mul_add]
  suffices hs : (|weightRate V (holderWeight j) x| +
      max |c * strainWeightRate j x| |c * strainWeightRate j z|) * energyThreshold +
      holderFactor j x z * |weightRate V (holderWeight j) x - weightRate V (holderWeight j) z| *
        holderValue j z +
      holderFactor j x z * |c * strainWeightRate j x - c * strainWeightRate j z| *
        min (holderValue j x) (holderValue j z) ≤ bn.transportEnvelope v e P bf bw j x z by
    linarith
  have hTA : |weightRate V (holderWeight j) x| ≤
      ∑ l, bw.velocity l x * |weightRateCoefficient j l x| := by
    rw [weightRate_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (S.abs_strainFreeVelocity_le hP I L l hx) (abs_nonneg _)
  have hTc : max |c * strainWeightRate j x| |c * strainWeightRate j z| ≤
      P.strainBound * max |strainWeightRate j x| |strainWeightRate j z| := by
    rw [abs_mul, abs_mul, ← mul_max_of_nonneg _ _ (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right hc (le_max_of_le_left (abs_nonneg _))
  have hdTc : |c * strainWeightRate j x - c * strainWeightRate j z| ≤
      P.strainBound * |strainWeightRate j x - strainWeightRate j z| := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have hdTA := S.abs_weightRate_sub_le hP I L j hx hz hxz hne
  have hB := (holderFactor_pos j (x := x) (z := z) hne).le
  have hR := holderValue_nonneg j hz
  have hR' : 0 ≤ min (holderValue j x) (holderValue j z) :=
    le_min (holderValue_nonneg j hx) hR
  rw [NonlinearTableBudget.transportEnvelope]
  gcongr

/-- **The transport piece (D.14b) of a state `G`** within the transport envelope, from the bounds
of the `j`-th component of `G` at the pair that the energy gives: `B_j |δ(Gⱼ ψⱼ)| ≤ E_*` and
`|Gⱼ ψⱼ| ≤ R_j` at both points. The velocity, the strain and the tables come from the state `S`;
`G` need not be its `W₁`. -/
theorem holderTransport_le_of_bounds (hP : P.Spec) (I : NonlinearTableInputs P D.approx v e bf)
    (L : NonlinearTableCertificates P D v e st bf bw bh bn) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z)
    {G : PerturbationState}
    (hH : holderFactor j x z * |G.component j x * holderWeight j x -
      G.component j z * holderWeight j z| ≤ energyThreshold)
    (hVx : |G.component j x * holderWeight j x| ≤ holderValue j x)
    (hVz : |G.component j z * holderWeight j z| ≤ holderValue j z) :
    (holderScale j : ℝ) *
        |(holderWeightTransport j (velocityField (P.modifiedVelocity ψ)) x *
              (G.component j x * holderWeight j x) -
            holderWeightTransport j (velocityField (P.modifiedVelocity ψ)) z *
              (G.component j z * holderWeight j z)) * holderGap j (x - z)| ≤
      bn.transportEnvelope v e P bf bw j x z := by
  have h := S.holderTransport_le_of_bounds_add hP I L j hx hz hxz hne hH le_rfl le_rfl
    (by rwa [add_zero]) (by rwa [add_zero])
  simpa using h

/-- **The transport piece (D.14b)** within the transport envelope. -/
theorem holderTransport_le (hP : P.Spec) (I : NonlinearTableInputs P D.approx v e bf)
    (L : NonlinearTableCertificates P D v e st bf bw bh bn) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    (holderScale j : ℝ) *
        |(holderWeightTransport j (velocityField (P.modifiedVelocity ψ)) x *
              (W₁.component j x * holderWeight j x) -
            holderWeightTransport j (velocityField (P.modifiedVelocity ψ)) z *
              (W₁.component j z * holderWeight j z)) * holderGap j (x - z)| ≤
      bn.transportEnvelope v e P bf bw j x z :=
  S.holderTransport_le_of_bounds hP I L j hx hz hxz hne
    (S.holderFactor_mul_abs_sub_le j hx hz hne) (S.abs_mul_holderWeight_le j hx)
    (S.abs_mul_holderWeight_le j hz)

/-- **The increments of `Ŵ₂ⱼ`** by the mean value theorem on the segment with the first
derivatives. -/
theorem abs_finiteRankPart_sub_le (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant)
    (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    |W₂.component j x - W₂.component j z| ≤ ‖x - z‖ * bn.derivativeMax j 0 x z := by
  have hf := S.contDiff₂ j
  have hb : ∀ y ∈ segment ℝ x z, ‖fderiv ℝ (W₂.component j) y‖ ≤ bn.derivativeMax j 0 x z :=
    fun y hy ↦ by
      rw [← norm_iteratedFDeriv_one]
      exact S.derivative_le j 0 x hx z hz hxz hne y hy
  have h := (convex_segment x z).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ (hf.differentiable (by norm_num)) y) hb (right_mem_segment ℝ x z)
    (left_mem_segment ℝ x z)
  rw [Real.norm_eq_abs, mul_comm] at h
  exact h

/-- **The increments of `∂ₗŴ₂ⱼ`** by the mean value theorem on the segment with the second
derivatives. -/
theorem abs_partialDerivWithin_finiteRankPart_sub_le (j : Fin 3) (l : Fin 2) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    |partialDerivWithin l (W₂.component j) {y | 0 ≤ y 1} x -
        partialDerivWithin l (W₂.component j) {y | 0 ≤ y 1} z| ≤
      ‖x - z‖ * bn.derivativeMax j 1 x z := by
  have hf := S.contDiff₂ j
  have hpd : ∀ y ∈ quadrant, partialDerivWithin l (W₂.component j) {y | 0 ≤ y 1} y =
      fderiv ℝ (W₂.component j) y (EuclideanSpace.single l 1) := fun y hy ↦ by
    rw [PDE.partialDerivWithin_of_mem_nhds l
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy.2)]
    rfl
  have hg : ContDiff ℝ 2 (fderiv ℝ (W₂.component j)) := hf.fderiv_right (by norm_num)
  have hb : ∀ y ∈ segment ℝ x z, ‖fderiv ℝ (fderiv ℝ (W₂.component j)) y‖ ≤
      bn.derivativeMax j 1 x z := fun y hy ↦ by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact S.derivative_le j 1 x hx z hz hxz hne y hy
  have h := (convex_segment x z).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ (hg.differentiable (by norm_num)) y) hb (right_mem_segment ℝ x z)
    (left_mem_segment ℝ x z)
  rw [hpd x hx, hpd z hz]
  change |(fderiv ℝ (W₂.component j) x - fderiv ℝ (W₂.component j) z)
    (EuclideanSpace.single l 1)| ≤ _
  rw [← Real.norm_eq_abs]
  refine ((fderiv ℝ (W₂.component j) x - fderiv ℝ (W₂.component j) z).le_opNorm _).trans ?_
  have h1 : ‖(EuclideanSpace.single l (1 : ℝ) : ℝ^2)‖ = 1 := by simp
  rw [h1, mul_one, mul_comm]
  exact h

/-- The velocity factors of `B_op(Ũ, Ŵ₂)ⱼ ψⱼ` at a point within their bounds. -/
theorem abs_velocityFactor_le (hP : P.Spec) (I : NonlinearTableInputs P D.approx v e bf)
    (L : NonlinearTableCertificates P D v e st bf bw bh bn) (j : Fin 3) {y : ℝ^2}
    (hy : y ∈ quadrant) (q : Fin 4) :
    |velocityFactor (strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ))
        velocityHolderWeight (holderWeight 0) j q y| ≤
      NonlinearTableBudget.velocityFactorValue bf bw j y q := by
  have hu := velocityHolderWeight_pos (ne_zero_of_mem_quadrant hy)
  have hψ := holderWeight_pos 0 (ne_zero_of_mem_quadrant hy)
  have hV := fun l ↦ S.abs_strainFreeVelocity_le hP I L l hy
  have hG := fun k ↦ S.abs_strainFreeGradient_le hP I L k hy
  have hV0 := hV 0; have hV1 := hV 1
  have hG0 := hG 0; have hG1 := hG 1; have hG2 := hG 2
  simp only [planarComponent, gradientComponent, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hV0 hV1 hG0 hG1 hG2
  have key : ∀ {a b c : ℝ}, 0 < c → |a| ≤ b → |a * c| ≤ b * c := fun hc hab ↦ by
    rw [abs_mul, abs_of_pos hc]; exact mul_le_mul_of_nonneg_right hab hc.le
  fin_cases q
  · exact key hu hV0
  · exact key hu hV1
  · fin_cases j
    · simp [velocityFactor, NonlinearTableBudget.velocityFactorValue]
    · exact key hψ hG0
    · exact key hψ hG2
  · fin_cases j
    · simp [velocityFactor, NonlinearTableBudget.velocityFactorValue]
    · exact key hψ hG1
    · exact key hψ hG0

/-- The increments of the velocity factors within their bounds. -/
theorem abs_velocityFactor_sub_le (hP : P.Spec) (I : NonlinearTableInputs P D.approx v e bf)
    (L : NonlinearTableCertificates P D v e st bf bw bh bn) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) (q : Fin 4) :
    |velocityFactor (strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ))
          velocityHolderWeight (holderWeight 0) j q x -
        velocityFactor (strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ))
          velocityHolderWeight (holderWeight 0) j q z| ≤
      bn.velocityFactorIncrement v e bf bw j x z q := by
  have hux := velocityHolderWeight_pos (ne_zero_of_mem_quadrant hx)
  have huz := velocityHolderWeight_pos (ne_zero_of_mem_quadrant hz)
  have hp : ∀ l, |strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (planarComponent l)
        x * velocityHolderWeight x - strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ)
        (planarComponent l) z * velocityHolderWeight z| ≤
      productBound (bn.strainFreeIncrement bw l x z) (bw.velocity l x) (bw.velocity l z)
        |velocityHolderWeight x - velocityHolderWeight z| (velocityHolderWeight x)
        (velocityHolderWeight z) := fun l ↦
    abs_mul_sub_mul_le_productBound (S.abs_strainFreeVelocity_sub_le hP I L l hx hz hxz hne)
      (S.abs_strainFreeVelocity_le hP I L l hx) (S.abs_strainFreeVelocity_le hP I L l hz) le_rfl
      (abs_of_pos hux).le (abs_of_pos huz).le
  have hw := fun k ↦ S.abs_weightedGradient_sub_le hP I L k hx hz hxz hne
  have hp0 := hp 0; have hp1 := hp 1
  have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2
  simp only [planarComponent, gradientComponent, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hp0 hp1 hw0 hw1 hw2
  fin_cases q
  · exact hp0
  · exact hp1
  · fin_cases j
    · simp [velocityFactor, NonlinearTableBudget.velocityFactorIncrement]
    · exact hw0
    · exact hw2
  · fin_cases j
    · simp [velocityFactor, NonlinearTableBudget.velocityFactorIncrement]
    · exact hw1
    · exact hw0

/-- The state factors of `B_op(Ũ, Ŵ₂)ⱼ ψⱼ` at a point within their bounds. -/
theorem abs_stateFactor_le (j : Fin 3) {y : ℝ^2} (hy : y ∈ quadrant) (q : Fin 4) :
    |stateFactor W₂ (holderWeight j) velocityHolderWeight (holderWeight 0) j q y| ≤
      NonlinearTableBudget.stateFactorValue bw j y q := by
  have hu := velocityHolderWeight_pos (ne_zero_of_mem_quadrant hy)
  have hψ := holderWeight_pos 0 (ne_zero_of_mem_quadrant hy)
  have hψj := holderWeight_pos j (ne_zero_of_mem_quadrant hy)
  have hr : 0 ≤ holderWeight j y / velocityHolderWeight y := (div_pos hψj hu).le
  have hr' : 0 ≤ holderWeight j y / holderWeight 0 y := (div_pos hψj hψ).le
  have hd0 := S.rangeDeriv_le j 0 y hy
  have hd1 := S.rangeDeriv_le j 1 y hy
  have hr1 := S.range_le 1 y hy
  have hr2 := S.range_le 2 y hy
  fin_cases q
  · change |-(holderWeight j y * partialDerivWithin 0 (W₂.component j) {x | 0 ≤ x 1} y /
      velocityHolderWeight y)| ≤ _
    rw [abs_neg, mul_div_right_comm, abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hd0 hr
  · change |-(holderWeight j y * partialDerivWithin 1 (W₂.component j) {x | 0 ≤ x 1} y /
      velocityHolderWeight y)| ≤ _
    rw [abs_neg, mul_div_right_comm, abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hd1 hr
  · change |-(holderWeight j y * W₂.eta y / holderWeight 0 y)| ≤ _
    rw [abs_neg, mul_div_right_comm, abs_mul, abs_of_nonneg hr']
    exact mul_le_mul_of_nonneg_left hr1 hr'
  · change |![0, -1, 1] j * (holderWeight j y * W₂.xi y / holderWeight 0 y)| ≤ _
    rw [mul_div_right_comm, abs_mul, abs_mul, abs_of_nonneg hr']
    change _ ≤ |![0, -1, 1] j| * (holderWeight j y / holderWeight 0 y) * bw.range 2 y
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr2 hr') (abs_nonneg _)

/-- The increments of the state factors within their bounds. -/
theorem abs_stateFactor_sub_le (j : Fin 3) {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    (hxz : x 0 ≤ z 0) (hne : x ≠ z) (q : Fin 4) :
    |stateFactor W₂ (holderWeight j) velocityHolderWeight (holderWeight 0) j q x -
        stateFactor W₂ (holderWeight j) velocityHolderWeight (holderWeight 0) j q z| ≤
      bn.stateFactorIncrement bw j x z q := by
  have hux := velocityHolderWeight_pos (ne_zero_of_mem_quadrant hx)
  have huz := velocityHolderWeight_pos (ne_zero_of_mem_quadrant hz)
  have hψx := holderWeight_pos 0 (ne_zero_of_mem_quadrant hx)
  have hψz := holderWeight_pos 0 (ne_zero_of_mem_quadrant hz)
  have hψjx := holderWeight_pos j (ne_zero_of_mem_quadrant hx)
  have hψjz := holderWeight_pos j (ne_zero_of_mem_quadrant hz)
  have hrx : |holderWeight j x / velocityHolderWeight x| ≤
      holderWeight j x / velocityHolderWeight x :=
    (abs_of_pos (div_pos hψjx hux)).le
  have hrz : |holderWeight j z / velocityHolderWeight z| ≤
      holderWeight j z / velocityHolderWeight z :=
    (abs_of_pos (div_pos hψjz huz)).le
  have hrx' : |holderWeight j x / holderWeight 0 x| ≤ holderWeight j x / holderWeight 0 x :=
    (abs_of_pos (div_pos hψjx hψx)).le
  have hrz' : |holderWeight j z / holderWeight 0 z| ≤ holderWeight j z / holderWeight 0 z :=
    (abs_of_pos (div_pos hψjz hψz)).le
  fin_cases q
  · change |-(holderWeight j x * partialDerivWithin 0 (W₂.component j) {x | 0 ≤ x 1} x /
      velocityHolderWeight x) - -(holderWeight j z * partialDerivWithin 0 (W₂.component j)
        {x | 0 ≤ x 1} z / velocityHolderWeight z)| ≤ _
    rw [neg_sub_neg, abs_sub_comm, mul_div_right_comm, mul_div_right_comm (holderWeight j z)]
    exact abs_mul_sub_mul_le_productBound le_rfl hrx hrz
      (S.abs_partialDerivWithin_finiteRankPart_sub_le j 0 hx hz hxz hne)
      (S.rangeDeriv_le j 0 x hx) (S.rangeDeriv_le j 0 z hz)
  · change |-(holderWeight j x * partialDerivWithin 1 (W₂.component j) {x | 0 ≤ x 1} x /
      velocityHolderWeight x) - -(holderWeight j z * partialDerivWithin 1 (W₂.component j)
        {x | 0 ≤ x 1} z / velocityHolderWeight z)| ≤ _
    rw [neg_sub_neg, abs_sub_comm, mul_div_right_comm, mul_div_right_comm (holderWeight j z)]
    exact abs_mul_sub_mul_le_productBound le_rfl hrx hrz
      (S.abs_partialDerivWithin_finiteRankPart_sub_le j 1 hx hz hxz hne)
      (S.rangeDeriv_le j 1 x hx) (S.rangeDeriv_le j 1 z hz)
  · change |-(holderWeight j x * W₂.eta x / holderWeight 0 x) -
      -(holderWeight j z * W₂.eta z / holderWeight 0 z)| ≤ _
    rw [neg_sub_neg, abs_sub_comm, mul_div_right_comm, mul_div_right_comm (holderWeight j z)]
    exact abs_mul_sub_mul_le_productBound le_rfl hrx' hrz'
      (S.abs_finiteRankPart_sub_le 1 hx hz hxz hne) (S.range_le 1 x hx) (S.range_le 1 z hz)
  · change |![0, -1, 1] j * (holderWeight j x * W₂.xi x / holderWeight 0 x) -
      ![0, -1, 1] j * (holderWeight j z * W₂.xi z / holderWeight 0 z)| ≤ _
    rw [← mul_sub, abs_mul, mul_div_right_comm, mul_div_right_comm (holderWeight j z)]
    exact mul_le_mul_of_nonneg_left (abs_mul_sub_mul_le_productBound le_rfl hrx' hrz'
      (S.abs_finiteRankPart_sub_le 2 hx hz hxz hne) (S.range_le 2 x hx) (S.range_le 2 z hz))
      (abs_nonneg _)

/-- **The finite-rank piece (D.14d)-(D.14e)** within the finite-rank envelope. -/
theorem holderFiniteRank_le (hP : P.Spec) (I : NonlinearTableInputs P D.approx v e bf)
    (L : NonlinearTableCertificates P D v e st bf bw bh bn) (j : Fin 3) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) (hxz : x 0 ≤ z 0) (hne : x ≠ z) :
    (holderScale j : ℝ) * holderGap j (x - z) *
        |(jetCorrectedVelocityTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ) W₂).component j x *
            holderWeight j x -
          (jetCorrectedVelocityTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ) W₂).component j z *
            holderWeight j z| ≤
      bn.finiteRankEnvelope v e P bf bw j x z := by
  set V := strainFreePart (P.modifiedVelocity ψ) (P.modifiedStrain ψ)
  have h1 := abs_jetCorrectedVelocityTerm_mul_sub_le (P.modifiedVelocity ψ) (P.modifiedStrain ψ)
    W₂ (holderWeight j) j x z
  have hux := (velocityHolderWeight_pos (ne_zero_of_mem_quadrant hx)).ne'
  have huz := (velocityHolderWeight_pos (ne_zero_of_mem_quadrant hz)).ne'
  have hψx := (holderWeight_pos 0 (ne_zero_of_mem_quadrant hx)).ne'
  have hψz := (holderWeight_pos 0 (ne_zero_of_mem_quadrant hz)).ne'
  rw [velocityTerm_zero_mul_eq_sum V W₂ (holderWeight j) velocityHolderWeight (holderWeight 0) j
      hux hψx,
    velocityTerm_zero_mul_eq_sum V W₂ (holderWeight j) velocityHolderWeight (holderWeight 0) j
      huz hψz, ← Finset.sum_sub_distrib] at h1
  have h2 : |∑ q, (velocityFactor V velocityHolderWeight (holderWeight 0) j q x *
        stateFactor W₂ (holderWeight j) velocityHolderWeight (holderWeight 0) j q x -
      velocityFactor V velocityHolderWeight (holderWeight 0) j q z *
        stateFactor W₂ (holderWeight j) velocityHolderWeight (holderWeight 0) j q z)| ≤
      ∑ q, productBound (bn.velocityFactorIncrement v e bf bw j x z q)
        (NonlinearTableBudget.velocityFactorValue bf bw j x q)
        (NonlinearTableBudget.velocityFactorValue bf bw j z q)
        (bn.stateFactorIncrement bw j x z q) (NonlinearTableBudget.stateFactorValue bw j x q)
        (NonlinearTableBudget.stateFactorValue bw j z q) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    exact abs_mul_sub_mul_le_productBound (S.abs_velocityFactor_sub_le hP I L j hx hz hxz hne q)
      (S.abs_velocityFactor_le hP I L j hx q) (S.abs_velocityFactor_le hP I L j hz q)
      (S.abs_stateFactor_sub_le j hx hz hxz hne q) (S.abs_stateFactor_le j hx q)
      (S.abs_stateFactor_le j hz q)
  have h3 : |P.modifiedStrain ψ| * |(strainFlowTerm W₂).component j x * holderWeight j x -
      (strainFlowTerm W₂).component j z * holderWeight j z| ≤
      P.strainBound * bn.strainFlowIncrement j x z :=
    mul_le_mul (S.abs_modifiedStrain_le hP) (S.strainFlow_sub_le j x hx z hz hxz hne)
      (abs_nonneg _) ((abs_nonneg _).trans (S.abs_modifiedStrain_le hP))
  rw [NonlinearTableBudget.finiteRankEnvelope]
  change holderFactor j x z * _ ≤ _
  exact mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 h3))
    (holderFactor_pos j hne).le

end Increments

end NonlinearTableState

end Boussinesq.BoundaryBlowup
