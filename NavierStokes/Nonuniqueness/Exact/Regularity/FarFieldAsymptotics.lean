/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import NavierStokes.Nonuniqueness.Exact.Regularity.Smoothness
public import NavierStokes.Nonuniqueness.Exact.Regularity.WeightedH1
public import PDE.Fluid.NavierStokes.RieszPressure.Weighted
public import PDE.Fluid.NavierStokes.Stationary.PressureEquation
public import PDE.Fluid.NavierStokes.RieszPressure.Leray
public import PDE.Spaces.Sobolev.Inequalities.Agmon.DyadicDecay
import PDE.FDeriv.Calculus
import PDE.Analysis.Calculus.SymbolDecay.Global

/-!
# Proposition 4 of Hou, Wang and Yang: the far field of the exact profile

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, p. 13:

> **Proposition 4 (Far field asymptotics).** The solution `Ũ` in Proposition 1 satisfies the
> boundary condition (1.7) with the same `A` as that associated with `Ū` in Assumption 1. More
> precisely, `Ũ(ξ) = (1/|ξ|) A(ξ/|ξ|) + O(|ξ|⁻²)`, `|ξ| → ∞`.

The proof is on pp. 13-16, in three steps.

## Motivation

The exact profile `Ũ = Ū + U` is known to be smooth (Proposition 3), but `U` is only known in
`H¹`, which says nothing about a rate at infinity. Does `Ũ` have the far field of `Ū`, and how
fast is it approached? The rate `O(|ξ|⁻²)` is (1.13) of Theorem 2, and Section 2.2 uses it for
`V ∈ L^q`.

## The idea

"Since `U_far` satisfies the desirable far field condition (2.5), we only need to establish
`U_near` has decay `O(|ξ|⁻²)` in the far field." The near field solves (2.17) with the pressure
(2.18). Step 1 gives `|ξ| U_near ∈ L²` and `|ξ| ∇U_near ∈ L²`, Step 2 gives
`|ξ|² ∇U_near ∈ L²` and `|ξ|² ∇²U_near ∈ L²`, and Step 3 turns these into the pointwise rate
with Agmon's inequality on dyadic annuli.

Steps 1 and 2 are proved for every triple `(u, b, P)` with `NearFieldEquation`. Here the triple
is `(U_near, U_far, P)` with `P = Σ RᵢRⱼ(ŨᵢŨⱼ)`. The one hypothesis of Step 2 on the pressure,
`|ξ| ∇P ∈ L²`, holds because the double Riesz transforms are bounded on `L²` with the weight
`|ξ|²` and `|ξ| ∇(Ũ ⊗ Ũ) ∈ L²`.

## Main results

* `NearFieldEquation.isBigO_inv_norm_sq` (scope: all triples with `NearFieldEquation` whose
  pressure has `|ξ| ∇P ∈ L²`): Step 3, `u = O(|ξ|⁻²)`.
* `exists_nearFieldEquation` (all `Ū` with the profile clauses of Assumption 1, all
  divergence-free `U ∈ H¹` such that `Ū + U` is a weak solution): the triple
  `(U_near, U_far, P)` has `NearFieldEquation`.
* `integrable_norm_sq_mul_sq_partialDeriv_rieszPressure_smoothProfile` (the same scope):
  `|ξ| ∇P ∈ L²`.
* `memLp_norm_smul_nearField`, `memLp_norm_sq_smul_fderiv_nearField`, `isBigO_nearField` (the same
  scope): (2.19), (2.22) and `U_near = O(|ξ|⁻²)` for the near field of the paper.
* `NearFieldEquation.laplacian_pressure` (all triples with `NearFieldEquation`) and
  `laplacian_rieszPressure_smoothProfile` (the same scope as `exists_nearFieldEquation`): the first
  half of (2.18), `ΔP = -tr((∇Ũ)²)`, at every point.
* `isLittleO_isBigO_smoothProfile_sub` (all `Ū`, `E_U`, `U` with the profile clauses of Assumption
  1, the weak residual equation and the conclusion of Proposition 1): Proposition 4, both (1.7) and
  the rate.

## Readings

`A(ξ/|ξ|)` is written `A ξ`: the angular datum of Assumption 1 is homogeneous of degree zero.

The statement is about `smoothProfile Ū U`, the smooth member of the class of `Ū + U`
(Proposition 3). A rate at every point makes sense only for it.

The weighted bound of the pressure gradient is not taken from the theory of `A₂` weights that
the paper cites. It is `NavierStokes.integrable_norm_sq_mul_sq_partialDeriv_rieszPressure`,
which is proved with Hardy's inequality on the Fourier side for the weight `|ξ|²`.

## Relations

Uses `NearFieldEquation.integrable_norm_sq_mul` (Step 1),
`NearFieldEquation.integrable_norm_pow_four_mul_norm_fderiv_sq` (Step 2),
`PDE.Analysis.isBigO_inv_norm_sq_of_weighted_moments` (Step 3, on top of `agmon_annulus`), and
`hasSymbolDecay_farField_sub` (2.5). The conclusion is `UnstableProfile.FarFieldRate` for a profile
with `U = smoothProfile Ū U` and the same `A`. `laplacian_rieszPressure_smoothProfile` is
`NavierStokes.laplacian_pressure_eq`, the divergence of the profile equation.

## What stays open

The paper's remark that `∇ᵏU_near = O(|ξ|^{-5/2-k})` is not formalized.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Asymptotics
open PDE.Analysis
open scoped ContDiff Topology Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

/-- **Step 3 of the proof of Proposition 4** (p. 16, "Dyadic rescaling and decay"), in the
setting of the proof: if `|ξ| ∇P ∈ L²`, then `u = O(|ξ|⁻²)` as `|ξ| → ∞`. The weighted bounds
(2.19) and (2.22) give `‖u‖_{L²(A_R)} ≤ C R⁻¹` and `‖∇ᵏu‖_{L²(A_R)} ≤ C R⁻²` for `k = 1, 2`,
and Agmon's inequality on the annulus `A_R` gives `‖u‖_{L∞(A_R)} ≤ C R⁻²`. -/
theorem NearFieldEquation.isBigO_inv_norm_sq {u b : ℝ^3 → ℝ^3} {P : ℝ^3 → ℝ} {M : ℝ}
    (D : NearFieldEquation u b P M)
    (hP : ∀ k : Fin 3, Integrable fun x ↦ ‖x‖ ^ 2 * ∂[k] P x ^ 2) :
    u =O[cocompact (ℝ^3)] fun x ↦ ‖x‖⁻¹ ^ 2 :=
  isBigO_inv_norm_sq_of_weighted_moments (D.contDiff_u.of_le (by simp))
    D.integrable_norm_sq_mul.1 (D.integrable_norm_pow_four_mul_norm_fderiv_sq hP).1
    (D.integrable_norm_pow_four_mul_norm_fderiv_sq hP).2

/-- **Equation (2.18), first half** (p. 13), in the setting of the proof:
`ΔP = -tr((∇Ũ)²)` at every point, with `Ũ = u + b` and `tr((∇Ũ)²) = Σₖⱼ ∂ⱼŨₖ ∂ₖŨⱼ`. The
paper gets it "by taking divergence" of (2.17); here it is
`NavierStokes.laplacian_pressure_eq`, the divergence of the profile equation of `u + b`. -/
theorem NearFieldEquation.laplacian_pressure {u b : ℝ^3 → ℝ^3} {P : ℝ^3 → ℝ} {M : ℝ}
    (D : NearFieldEquation u b P M) (x : ℝ^3) :
    PDE.laplacian P x =
      -∑ k, ∑ j, ∂[j] (fun y ↦ (u y + b y) k) x * ∂[k] (fun y ↦ (u y + b y) j) x :=
  laplacian_pressure_eq (D.contDiff_u.add D.contDiff_b) D.divergence_add D.eq x

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

variable {Ubar A EU : ℝ^3 → ℝ^3} {U : H} {epsU C : ℝ}

/-- **Equation (2.5) as a rate**: `U_far(ξ) - |ξ|⁻¹ A(ξ/|ξ|) = O(|ξ|⁻³)`, hence `O(|ξ|⁻²)`. -/
theorem isBigO_farField_sub (hP : ApproximateSolution.Profile Ubar A) :
    (fun ξ ↦ farField Ubar ξ - ‖ξ‖⁻¹ • A ξ) =O[cocompact (ℝ^3)] fun ξ ↦ ‖ξ‖⁻¹ ^ 2 := by
  have h := (hasSymbolDecay_farField_sub hP.contDiffOn hP.divergenceFree
    hP.farField).isBigO_cocompact
  refine h.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop 1] with ξ hξ
  have h0 : 0 < ‖ξ‖ := by linarith
  have hinv : ‖ξ‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hξ
  have e : ‖ξ‖ ^ (-3 : ℤ) = ‖ξ‖⁻¹ ^ 3 := by rw [zpow_neg, zpow_ofNat, ← inv_pow]
  rw [Real.norm_of_nonneg (zpow_nonneg (norm_nonneg _) _), Real.norm_of_nonneg (by positivity),
    one_mul, e]
  exact pow_le_pow_of_le_one (by positivity) hinv (by norm_num)

section Profile

variable (hP : ApproximateSolution.Profile Ubar A) (hUdiv : Stationary.divergenceCLM U = 0)
  (hweak : WeakProfileEquation (Ubar + Stationary.representative U))
include hP hUdiv hweak

/-- **The setting of the proof of Proposition 4 holds for the exact profile**: the near field
`U_near = Ũ - U_far`, the far field `U_far` and the pressure `P = Σ RᵢRⱼ(ŨᵢŨⱼ)` of (2.18)
satisfy `NearFieldEquation`, with `M` a bound of `Ũ`. So that structure has an instance for
every profile of the paper. -/
theorem exists_nearFieldEquation :
    ∃ M : ℝ, NearFieldEquation (nearField Ubar U) (farField Ubar)
      (rieszPressure (smoothProfile Ubar U)) M := by
  obtain ⟨hUt, hu2, hPr, heq, hdiv⟩ := smoothProfile_spec hP hUdiv hweak
  obtain ⟨-, M, hM⟩ := memLp_four_bounded_smoothProfile hP hUdiv hweak
  have hb : ContDiff ℝ ∞ (farField Ubar) := contDiff_farField hP.contDiffOn
  have hu := contDiff_nearField hP hUdiv hweak
  have hdivb := divergence_farField hP.contDiffOn hP.divergenceFree
  have hsum : ∀ y, nearField Ubar U y + farField Ubar y = smoothProfile Ubar U y := fun y ↦ by
    rw [nearField, Pi.sub_apply, sub_add_cancel]
  have hfun : (fun y ↦ nearField Ubar U y + farField Ubar y) = smoothProfile Ubar U :=
    funext hsum
  have hdivu : ∀ x, PDE.divergence (nearField Ubar U) x = 0 := fun x ↦ by
    have h := PDE.divergence_sub (F := smoothProfile Ubar U) (G := farField Ubar) (x := x)
      (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
        (hUt.differentiable (by simp) x))
      (fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x
        (hb.differentiable (by simp) x))
    rw [hdiv, hdivb, sub_zero] at h
    exact h
  exact ⟨M,
    { contDiff_u := hu
      contDiff_b := hb
      contDiff_P := hPr
      memLp_u := hu2
      divergence_u := hdivu
      divergence_b := hdivb
      decay_b := hasSymbolDecay_farField hP.contDiffOn hP.divergenceFree hP.A_homogeneous
        hP.A_contDiffAt hP.farField
      decay_forcing := hasSymbolDecay_forcing_farField hP.contDiffOn hP.divergenceFree
        hP.A_homogeneous hP.A_contDiffAt hP.farField
      bound := fun x ↦ by
        rw [hsum]
        exact hM x
      memLp_P := memLp_two_rieszPressure _
      memLp_gradP := memLp_fderiv_rieszPressure_smoothProfile hP hUdiv hweak
      eq := fun x ↦ by
        rw [hfun]
        exact heq x }⟩

/-- **Equation (2.18)** (p. 13) for the exact profile: "we can represent the pressure term by
taking divergence and using Riesz transform `Rᵢ` as `ΔP = -tr((∇Ũ)²)`, `P = Σ RᵢRⱼ(ŨᵢŨⱼ)`".
The pressure is `rieszPressure (smoothProfile Ū U)`, which is `Σ RᵢRⱼ(ŨᵢŨⱼ)` by definition,
and at every point `ΔP = -Σₖⱼ ∂ⱼŨₖ ∂ₖŨⱼ`. The proof takes the divergence of the profile
equation of `smoothProfile_spec`: `Ũ + ξ·∇Ũ` and `ΔŨ` are divergence free, and
`div((Ũ·∇)Ũ) = tr((∇Ũ)²)` (`NavierStokes.laplacian_pressure_eq`). -/
theorem laplacian_rieszPressure_smoothProfile (x : ℝ^3) :
    PDE.laplacian (rieszPressure (smoothProfile Ubar U)) x =
      -∑ k, ∑ j, ∂[j] (fun y ↦ smoothProfile Ubar U y k) x *
        ∂[k] (fun y ↦ smoothProfile Ubar U y j) x := by
  obtain ⟨hUt, -, -, heq, hdiv⟩ := smoothProfile_spec hP hUdiv hweak
  exact laplacian_pressure_eq hUt hdiv heq x

/-- **Equation (2.6)** (p. 10) for the smooth profile, at almost every point:

`-½ U_near - ½ ξ·∇U_near + Π(Ũ·∇Ũ) - ΔU_near = F`,

with `Π` the Leray projection of `L²(ℝ³)³`. The convection `Ũ·∇Ũ` of the smooth profile is
square integrable and `Π(Ũ·∇Ũ) = Ũ·∇Ũ + ∇P` with `P = Σ RᵢRⱼ(ŨᵢŨⱼ)`
(`NavierStokes.lerayProjection_advective_ae_eq`), so (2.6) is (2.17), which holds at every
point. -/
theorem nearField_lerayProjection_ae :
    ∃ ha : MemLp (fun x ↦
        PDE.advectiveDerivative (smoothProfile Ubar U) (smoothProfile Ubar U) x) 2
        (SobolevSpace.domainMeasure 3 univ),
      ∀ᵐ x ∂volume, (-(1 / 2) : ℝ) • nearField Ubar U x -
          (1 / 2 : ℝ) • fderiv ℝ (nearField Ubar U) x x +
          IncompressibleFlow.lerayProjection 3 (ha.toLp _) x -
          PDE.laplacian (nearField Ubar U) x = forcing (farField Ubar) x := by
  obtain ⟨M, D⟩ := exists_nearFieldEquation hP hUdiv hweak
  obtain ⟨hc, -, hPr, -, hdiv⟩ := smoothProfile_spec hP hUdiv hweak
  obtain ⟨hd2, -, -, -⟩ := smoothProfile_bounds hP hUdiv hweak
  obtain ⟨h4, Cb, hCb⟩ := memLp_four_bounded_smoothProfile hP hUdiv hweak
  have hgrad : MemLp (fderiv ℝ (smoothProfile Ubar U)) 2 volume := by
    have h := (hd2 1 le_rfl).norm
    simp only [norm_iteratedFDeriv_one] at h
    exact (memLp_norm_iff (hc.continuous_fderiv (by simp)).aestronglyMeasurable).mp h
  obtain ⟨ha, hae⟩ := lerayProjection_advective_ae_eq (hc.of_le (by simp)) h4
    (memLp_top_of_bound hc.continuous.aestronglyMeasurable Cb (.of_forall hCb)) hgrad hdiv
    (hPr.of_le (by simp))
  refine ⟨ha, hae.mono fun x hx ↦ ?_⟩
  have hfun : (fun y ↦ nearField Ubar U y + farField Ubar y) = smoothProfile Ubar U :=
    funext fun y ↦ by rw [nearField, Pi.sub_apply, sub_add_cancel]
  have h17 := nearField_strong_pressure (D.contDiff_u.of_le (by simp)).contDiffAt
    (D.contDiff_b.of_le (by simp)).contDiffAt (D.eq x)
  rw [hfun] at h17
  have hL : IncompressibleFlow.lerayProjection 3 (ha.toLp _) x =
      PDE.advectiveDerivative (smoothProfile Ubar U) (smoothProfile Ubar U) x +
        gradient (rieszPressure (smoothProfile Ubar U)) x := by
    ext i
    rw [hx i, PiLp.add_apply, PDE.gradient_apply_eq_partialDeriv]
  rw [hL, ← add_assoc]
  exact h17

/-- **The weighted bound of the pressure gradient for the exact profile** (p. 15, "the
Calderón–Zygmund theory and the fact that `|ξ|^α` is an `A₂`-weight", for `α = 2`):
`|ξ| ∇P ∈ L²` for `P = Σ RᵢRⱼ(ŨᵢŨⱼ)`. The double Riesz transforms are bounded on `L²` with the
weight `|ξ|²`, and `|ξ| ∇(Ũ ⊗ Ũ) ∈ L²` by (2.19) and the decay of `U_far`. -/
theorem integrable_norm_sq_mul_sq_partialDeriv_rieszPressure_smoothProfile (l : Fin 3) :
    Integrable fun x ↦ ‖x‖ ^ 2 * ∂[l] (rieszPressure (smoothProfile Ubar U)) x ^ 2 := by
  obtain ⟨M, D⟩ := exists_nearFieldEquation hP hUdiv hweak
  obtain ⟨h2, hbd, -, -⟩ := smoothProfile_bounds hP hUdiv hweak
  have hsum : ∀ y, nearField Ubar U y + farField Ubar y = smoothProfile Ubar U y := fun y ↦ by
    rw [nearField, Pi.sub_apply, sub_add_cancel]
  refine (integrable_norm_sq_mul_sq_partialDeriv_rieszPressure
    (smoothProfile_spec hP hUdiv hweak).1 (memLp_four_bounded_smoothProfile hP hUdiv hweak).1 hbd h2
        le_rfl l
    fun i j ↦ ?_).1
  have h := D.integrable_norm_sq_mul_sq_partialDeriv_mul i j l
  have hfun : (fun y ↦ (nearField Ubar U y + farField Ubar y) i *
      (nearField Ubar U y + farField Ubar y) j) =
      fun y ↦ smoothProfile Ubar U y i * smoothProfile Ubar U y j :=
    funext fun y ↦ by rw [hsum y]
  rwa [hfun] at h

/-- **Equation (2.19)** (p. 14) for the near field of the exact profile: `|ξ| U_near ∈ L²` and
`|ξ| ∇U_near ∈ L²`. -/
theorem memLp_norm_smul_nearField : MemLp (fun ξ ↦ ‖ξ‖ • nearField Ubar U ξ) 2 volume ∧
    MemLp (fun ξ ↦ ‖ξ‖ • fderiv ℝ (nearField Ubar U) ξ) 2 volume := by
  obtain ⟨M, D⟩ := exists_nearFieldEquation hP hUdiv hweak
  exact D.memLp_norm_smul

/-- **Equation (2.22)** (p. 16) for the near field of the exact profile: `|ξ|² ∇U_near ∈ L²`
and `|ξ|² ∇²U_near ∈ L²`. -/
theorem memLp_norm_sq_smul_fderiv_nearField : MemLp
    (fun ξ ↦ ‖ξ‖ ^ 2 • fderiv ℝ (nearField Ubar U) ξ) 2 volume ∧
    MemLp (fun ξ ↦ ‖ξ‖ ^ 2 • fderiv ℝ (fderiv ℝ (nearField Ubar U)) ξ) 2 volume := by
  obtain ⟨M, D⟩ := exists_nearFieldEquation hP hUdiv hweak
  exact D.memLp_norm_sq_smul_fderiv
    (integrable_norm_sq_mul_sq_partialDeriv_rieszPressure_smoothProfile hP hUdiv hweak)

/-- **The decay of the near field** (p. 16): "`U_near(ξ) = O(|ξ|⁻²)` as `|ξ| → ∞`, the desired
decay." -/
theorem isBigO_nearField : nearField Ubar U =O[cocompact (ℝ^3)] fun ξ ↦ ‖ξ‖⁻¹ ^ 2 := by
  obtain ⟨M, D⟩ := exists_nearFieldEquation hP hUdiv hweak
  exact D.isBigO_inv_norm_sq
    (integrable_norm_sq_mul_sq_partialDeriv_rieszPressure_smoothProfile hP hUdiv hweak)

/-- The far-field rate of the exact profile: `Ũ(ξ) - |ξ|⁻¹ A(ξ/|ξ|) = O(|ξ|⁻²)`. The near field
is `O(|ξ|⁻²)` and the far field differs from `|ξ|⁻¹ A` by `O(|ξ|⁻³)`. -/
theorem isBigO_smoothProfile_sub :
    (fun ξ ↦ smoothProfile Ubar U ξ - ‖ξ‖⁻¹ • A ξ) =O[cocompact (ℝ^3)] fun ξ ↦ ‖ξ‖⁻¹ ^ 2 := by
  have e : (fun ξ ↦ smoothProfile Ubar U ξ - ‖ξ‖⁻¹ • A ξ) =
      fun ξ ↦ nearField Ubar U ξ + (farField Ubar ξ - ‖ξ‖⁻¹ • A ξ) := funext fun ξ ↦ by
    rw [nearField, Pi.sub_apply]
    abel
  rw [e]
  exact (isBigO_nearField hP hUdiv hweak).add (isBigO_farField_sub hP)

end Profile

/-- **Proposition 4 (Far field asymptotics)** of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 13): "The solution `Ũ` in Proposition 1 satisfies the boundary condition (1.7) with the same
`A` as that associated with `Ū` in Assumption 1. More precisely,
`Ũ(ξ) = (1/|ξ|) A(ξ/|ξ|) + O(|ξ|⁻²)`, `|ξ| → ∞`."

For every `Ū` with the profile clauses of Assumption 1 that satisfies its equation weakly with
the residual `E_U`, and every perturbation `U` with the conclusion of Proposition 1, the smooth
exact profile `Ũ = smoothProfile Ū U` satisfies (1.7), `Ũ(ξ) - |ξ|⁻¹ A = o(|ξ|⁻¹)`, and the
rate `O(|ξ|⁻²)`, which is (1.13).

The proof is the paper's: `U_far` has the far field by (2.5), and `U_near = O(|ξ|⁻²)` by the
weighted estimates (2.19) and (2.22) and Agmon's inequality on dyadic annuli. -/
theorem isLittleO_isBigO_smoothProfile_sub (hP : ApproximateSolution.Profile Ubar A)
    (h1 : ProfilePerturbation Ubar EU epsU C U) (hres : WeakProfileResidual Ubar EU) :
    ((fun ξ ↦ smoothProfile Ubar U ξ - ‖ξ‖⁻¹ • A ξ) =o[cocompact (ℝ^3)] fun ξ ↦ ‖ξ‖⁻¹) ∧
      (fun ξ ↦ smoothProfile Ubar U ξ - ‖ξ‖⁻¹ • A ξ) =O[cocompact (ℝ^3)] fun ξ ↦ ‖ξ‖⁻¹ ^ 2 :=
  have h := isBigO_smoothProfile_sub hP h1.divergenceFree (h1.weakProfileEquation hres)
  ⟨h.trans_isLittleO isLittleO_inv_norm_sq_inv_norm, h⟩

end NavierStokes.Nonuniqueness.Exact
