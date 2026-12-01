/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Analysis.HolderGapRate
public import Mathlib.Tactic.DeriveFintype
import BoussinesqBlowup.Boundary.Analysis.AnisotropicWeight
import BoussinesqBlowup.Boundary.Analysis.HolderGap

/-!
# The sixteen components of the energy `E₄`

## Motivation

How is the energy `E₄` written as a supremum of quantities that each solve a transport equation
along characteristics, so that the maximum principle of Part I, Lemma A.2 applies to it? (step 3
of the outline, the energy; question `bb-steps`)

## The idea

Chen and Hou close their nonlinear estimate by applying Part I, Lemma A.2 to the energy `E₄` of
Part I (5.80), the maximum of sixteen weighted quantities:

* `‖ω₁ φ₁‖`, `‖η₁ φ₂‖`, `‖ξ₁ φ₃‖` (decaying weights, (D.4));
* `τ₁⁻¹ √2 ‖ω₁ φ₄‖` (the axis weight, (D.6));
* `τ₁⁻¹ [ω₁ ψ₁]_{g₁}`, `τ₁⁻¹ μ₁ [η₁ ψ₂]_{g₂}`, `τ₁⁻¹ μ₂ [ξ₁ ψ₃]_{g₃}` (Hölder seminorms, (D.16));
* `τ₂ μ₄ ‖ω₁ φ_{g,1}‖`, `τ₂ ‖η₁ φ_{g,2}‖`, `τ₂ ‖ξ₁ φ_{g,3}‖` (growing weights, (D.10));
* the six scalars `c_ω(ω₁ χ_ode)/μ₅₁`, `c_ω(η₁ χ_ode)/μ₅₂`, `c_ω(ω)/μ₆`, `c_ω(η₁)/μ₆₂`,
  `θ_xxy(0)/μ₇`, `ω_xy(0)/μ₈` ((D.17) and the Taylor inequalities).

Lemma A.2 is a maximum principle for a supremum, over a family of components and over the points
of each, of scaled absolute values of functions that solve transport equations along
characteristics. So each of the sixteen quantities is written in this form. A weighted sup norm is
a supremum over the points of the quadrant. A Hölder seminorm is a supremum over the pairs of
distinct points of the quadrant: the diagonal `x = z` contributes nothing. A scalar has one
point. The Hölder term of `E₁` is the first Hölder term of `E₂` (`μ_{h,1} = τ₁⁻¹`), so it is not
counted twice.

The characteristic form of a Hölder component is Part I, Lemma 2.4 with the gap weights of
(C.1b): if `W₁ᵢ` solves `∂ₜ f + b · ∇f = c f + R`, the two-point quantity
`(W₁ᵢ ψᵢ(x) - W₁ᵢ ψᵢ(z)) gᵢ(x - z)` is transported by the pair of flows `(b(x), b(z))`, and the
derivative of the gap weight along the pair enters the damping.

## Main results

* `EnergyComponent`, with `EnergyComponent.Point`, `EnergyComponent.domain`,
  `EnergyComponent.scale` and `EnergyComponent.value`: the sixteen components, their points (one
  point of the plane, a pair of points, or none), their domains, their couplings and their values
  (definitions).
* `EnergyComponent.scale_pos`: the couplings are positive (all components).
* `ofReal_mul_weightedHolder_eq`: a scaled weighted Hölder seminorm is the supremum over the pairs
  of distinct points of the quadrant (all functions and all factors `μ ≥ 0`).
* `energy₄_eq_iSup`: `E₄` is the supremum over the components and their points of the scaled
  absolute values (all pairs of states `W₁`, `W`).
* `holderWeight_pos`, `ne_zero_of_mem_quadrant`: `ψᵢ > 0` away from the origin, and the points of
  the open quadrant are not the origin (all `i`, all points).
* `EnergyComponent.solvesAlongPaths_holder`: Lemma 2.4. If the transport field is Lipschitz on the
  closed quadrant and tangent to its boundary, and `W₁ᵢ` solves its transport equation in
  differential form with right time derivatives, then the Hölder component solves its transport
  equation along the characteristics of pairs (all such fields and components).

## Relations

The energies `energy₁` to `energy₄`, `weightedNorm`, `weightedHolder` and `scalarFunctional` are
defined in `Interfaces/Energy.lean`, the weights in `Interfaces/Weights.lean`, the couplings in
`Interfaces/Parameters.lean`, and the rate `FrozenProfile.holderGapRate` of the gap weight in
`Interfaces/Certificates.lean`. `solvesAlongPaths_holder` is
`PDE.Hyperbolic.Transport.IsTangentLipschitzField.solvesAlongPaths_weightedDifference` of
PDEAtlas, with the continuity and the right derivative of the gap weight from
`Analysis/HolderGapRate.lean` (`continuousOn_holderGap`, `hasDerivWithinAt_holderGap`) and
`quadrant_eq_openOrthant`. The one-point components come from
`PDE.Hyperbolic.Transport.IsTangentLipschitzField.solvesAlongPaths` of PDEAtlas, applied in
`Stability/WeightedCharacteristics.lean`.

`Stability/Bootstrap.lean` applies Lemma A.2 to `E₄` through `energy₄_eq_iSup`
(`energy₄_lt_of_bootstrap_of_pos`). `Analysis/EnergyContinuity.lean` uses `energy₄_eq_iSup` for
the continuity in time of `E₄`, and `Stability/NonlinearSupBounds.lean` to bound one component by
`E₄`. `Stability/HolderEstimate.lean` uses `solvesAlongPaths_holder` for the Hölder components of
the modified system. The type `EnergyComponent` is used by most modules of `Stability/` and by
the modules of `EulerBlowup/Boundary/Stability/`.

## What stays open

Lemma A.2 itself is not applied in this module. The hypotheses of `solvesAlongPaths_holder` (the
field is Lipschitz and tangent, the component is continuous and solves its equation in
differential form) are proved for the modified system in `Stability/`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (5.80), (5.121)-(5.124),
  Lemma 2.4 and Lemma A.2.
-/

@[expose] public section

noncomputable section

open Set HolderSpace PDE.Hyperbolic.Transport
open scoped ENNReal NNReal

namespace Boussinesq.BoundaryBlowup

/-- The sixteen weighted quantities whose maximum is the energy `E₄` of Part I (5.80): the
decaying-weight norms, the axis-weight norm, the Hölder seminorms, the growing-weight norms and
the six scalar functionals. -/
inductive EnergyComponent where
  /-- `‖W₁ᵢ φᵢ‖`. -/
  | decay (i : Fin 3)
  /-- `τ₁⁻¹ √2 ‖ω₁ φ₄‖`. -/
  | axis
  /-- `μ_{h,i} [W₁ᵢ ψᵢ]_{gᵢ}`. -/
  | holder (i : Fin 3)
  /-- `μ_{g,i} ‖W₁ᵢ φ_{g,i}‖`. -/
  | grow (i : Fin 3)
  /-- The scalar `scalarFunctional W₁ W k / scalarScale k`. -/
  | scalar (k : Fin 6)
  deriving DecidableEq, Fintype

namespace EnergyComponent

/-- The points of a component: a point of `ℝ²` for the weighted sup norms, a pair of points for
the Hölder seminorms, and a single point for the scalars. -/
abbrev Point : EnergyComponent → Type
  | decay _ => ℝ^2
  | axis => ℝ^2
  | holder _ => ℝ^2 × ℝ^2
  | grow _ => ℝ^2
  | scalar _ => Unit

/-- The domain of a component: the open quadrant, the pairs of distinct points of the open
quadrant, or the single point. -/
def domain : (c : EnergyComponent) → Set c.Point
  | decay _ => quadrant
  | axis => quadrant
  | holder _ => {q | q.1 ∈ quadrant ∧ q.2 ∈ quadrant ∧ q.1 ≠ q.2}
  | grow _ => quadrant
  | scalar _ => univ

/-- The coupling of a component in `E₄`: `1`, `√2 / τ₁`, `μ_{h,i}`, `μ_{g,i}` and `1 / μ_k`. -/
def scale : EnergyComponent → ℝ
  | decay _ => 1
  | axis => √2 / holderCoupling
  | holder i => holderScale i
  | grow i => growScale i
  | scalar k => 1 / scalarScale k

/-- The value of a component for the states `W₁` and `W`: `W₁ᵢ φᵢ`, `ω₁ φ₄`,
`(W₁ᵢ ψᵢ(x) - W₁ᵢ ψᵢ(z)) gᵢ(x - z)`, `W₁ᵢ φ_{g,i}` and the scalar functionals. -/
def value (W₁ W : PerturbationState) : (c : EnergyComponent) → c.Point → ℝ
  | decay i => fun x ↦ W₁.component i x * decayWeight i x
  | axis => fun x ↦ W₁.omega x * axisWeight x
  | holder i => fun q ↦ (W₁.component i q.1 * holderWeight i q.1 -
      W₁.component i q.2 * holderWeight i q.2) * holderGap i (q.1 - q.2)
  | grow i => fun x ↦ W₁.component i x * growWeight i x
  | scalar k => fun _ ↦ scalarFunctional W₁ W k

/-- The couplings are positive. Lemma A.2 needs it for each component. Proof: by cases, from the
decimal values of the couplings. -/
theorem scale_pos : ∀ c : EnergyComponent, 0 < c.scale
  | decay _ => one_pos
  | axis => by simp only [scale, holderCoupling]; positivity
  | holder i => by fin_cases i <;> simp [scale, holderScale]
  | grow i => by fin_cases i <;> simp [scale, growScale]
  | scalar k => by fin_cases k <;> simp [scale, scalarScale]

end EnergyComponent

/-- A weighted sup norm as the supremum of the real absolute values. -/
private theorem weightedNorm_eq (f ρ : ℝ^2 → ℝ) :
    weightedNorm f ρ = ⨆ x ∈ quadrant, ENNReal.ofReal (1 * |f x * ρ x|) := by
  simp only [weightedNorm, supNormOn, one_mul, Real.eNorm_eq_ofReal_abs]

/-- A scaled weighted Hölder seminorm as the supremum over pairs of distinct points of the
quadrant: the diagonal contributes zero. This puts the Hölder terms of the energy in the form
of Lemma A.2. Proof: for `x = z` the difference vanishes; for `x ≠ z` the term is one of the
terms of the weighted seminorm. -/
theorem ofReal_mul_weightedHolder_eq (i : Fin 3) (f : ℝ^2 → ℝ) {μ : ℝ} (hμ : 0 ≤ μ) :
    ENNReal.ofReal μ * weightedHolder i f =
      ⨆ q ∈ {q : ℝ^2 × ℝ^2 | q.1 ∈ quadrant ∧ q.2 ∈ quadrant ∧ q.1 ≠ q.2},
        ENNReal.ofReal (μ * |(f q.1 * holderWeight i q.1 - f q.2 * holderWeight i q.2) *
          holderGap i (q.1 - q.2)|) := by
  have hg (h : ℝ^2) : 0 ≤ holderGap i h :=
    anisotropicWeight_nonneg (fun j ↦ holderGapCoeff_pos i j) h
  have hterm (x z : ℝ^2) : ENNReal.ofReal μ * (edist (f x * holderWeight i x)
      (f z * holderWeight i z) * ENNReal.ofReal (holderGap i (x - z))) =
      ENNReal.ofReal (μ * |(f x * holderWeight i x - f z * holderWeight i z) *
        holderGap i (x - z)|) := by
    rw [edist_dist, Real.dist_eq, abs_mul, abs_of_nonneg (hg _), ENNReal.ofReal_mul hμ,
      ENNReal.ofReal_mul (abs_nonneg _)]
  apply le_antisymm
  · simp only [weightedHolder, HolderSpace.weightedSeminorm, ENNReal.mul_iSup]
    refine iSup₂_le fun x hx ↦ iSup₂_le fun z hz ↦ ?_
    rw [hterm]
    by_cases hxz : x = z
    · subst hxz
      simp
    · exact le_iSup₂_of_le (x, z) ⟨hx, hz, hxz⟩ le_rfl
  · refine iSup₂_le fun q hq ↦ ?_
    rw [← hterm]
    have h := HolderSpace.edist_mul_le_weightedSeminorm (g := holderGap i)
      (f := fun x ↦ f x * holderWeight i x) hq.1 hq.2.1
    exact mul_le_mul_of_nonneg_left h zero_le

/-- **`E₄` is the supremum of its sixteen components.** The bootstrap applies Lemma A.2 to this
supremum. Proof: each of the nested maxima `E₁ ≤ E₂ ≤ E₃ ≤ E₄` is a maximum of terms that are
suprema of one component; the Hölder term of `E₁` is the first Hölder term of `E₂` because
`μ_{h,1} = τ₁⁻¹`. -/
theorem energy₄_eq_iSup (W₁ W : PerturbationState) :
    energy₄ W₁ W = ⨆ c : EnergyComponent, ⨆ p ∈ c.domain,
      ENNReal.ofReal (c.scale * |c.value W₁ W p|) := by
  have hτ : (0 : ℝ) ≤ 1 / (holderCoupling : ℝ) := by norm_num [holderCoupling]
  have hscale0 : ((holderScale 0 : ℚ) : ℝ) = 1 / (holderCoupling : ℝ) := by
    norm_num [holderScale, holderCoupling]
  have hh (i : Fin 3) : (0 : ℝ) ≤ holderScale i := (EnergyComponent.scale_pos (.holder i)).le
  have hgs (i : Fin 3) : (0 : ℝ) ≤ growScale i := (EnergyComponent.scale_pos (.grow i)).le
  set R := ⨆ c : EnergyComponent, ⨆ p ∈ c.domain, ENNReal.ofReal (c.scale * |c.value W₁ W p|)
  have hcomp (c : EnergyComponent) : (⨆ p ∈ c.domain,
      ENNReal.ofReal (c.scale * |c.value W₁ W p|)) ≤ R := le_iSup_of_le c le_rfl
  have hdecay (i : Fin 3) : weightedNorm (W₁.component i) (decayWeight i) ≤ R := by
    rw [weightedNorm_eq]
    exact hcomp (.decay i)
  have hholder (i : Fin 3) :
      ENNReal.ofReal (holderScale i) * weightedHolder i (W₁.component i) ≤ R := by
    rw [ofReal_mul_weightedHolder_eq i _ (hh i)]
    exact hcomp (.holder i)
  have haxis : ENNReal.ofReal (1 / holderCoupling) *
      (ENNReal.ofReal √2 * weightedNorm W₁.omega axisWeight) ≤ R := by
    refine le_trans (le_of_eq ?_) (hcomp .axis)
    simp only [weightedNorm, supNormOn, ENNReal.mul_iSup, Real.eNorm_eq_ofReal_abs]
    refine iSup_congr fun x ↦ iSup_congr fun _ ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul hτ]
    simp only [EnergyComponent.scale, EnergyComponent.value]
    ring_nf
  have hgrow (i : Fin 3) :
      ENNReal.ofReal (growScale i) * weightedNorm (W₁.component i) (growWeight i) ≤ R := by
    refine le_trans (le_of_eq ?_) (hcomp (.grow i))
    simp only [weightedNorm, supNormOn, ENNReal.mul_iSup, Real.eNorm_eq_ofReal_abs]
    refine iSup_congr fun x ↦ iSup_congr fun _ ↦ ?_
    rw [← ENNReal.ofReal_mul (hgs i)]
    rfl
  have hscalar : scalarEnergy W₁ W ≤ R := by
    refine iSup_le fun k ↦ le_trans (le_of_eq ?_) (hcomp (.scalar k))
    simp only [EnergyComponent.domain, mem_univ, iSup_pos, ciSup_const, EnergyComponent.scale,
      EnergyComponent.value]
    congr 1
    ring
  have hE₁ : energy₁ W₁ ≤ R := by
    refine max_le (iSup_le hdecay) ?_
    rw [mul_max_of_nonneg _ _ zero_le]
    refine max_le ?_ haxis
    have := hholder 0
    rwa [hscale0] at this
  have hE₂ : energy₂ W₁ ≤ R := max_le hE₁ (iSup_le hholder)
  have hE₃ : energy₃ W₁ ≤ R := max_le hE₂ (iSup_le hgrow)
  refine le_antisymm (max_le hE₃ hscalar) (iSup_le fun c ↦ ?_)
  have h₁₂ : energy₁ W₁ ≤ energy₄ W₁ W :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have h₂₄ : energy₂ W₁ ≤ energy₄ W₁ W := (le_max_left _ _).trans (le_max_left _ _)
  have h₃₄ : energy₃ W₁ ≤ energy₄ W₁ W := le_max_left _ _
  cases c with
  | decay i =>
    exact le_trans (le_of_eq (weightedNorm_eq _ _).symm)
      ((le_iSup_of_le i le_rfl).trans ((le_max_left _ _).trans h₁₂))
  | axis =>
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le).trans
      ((le_max_right _ _).trans h₁₂))
    simp only [weightedNorm, supNormOn, ENNReal.mul_iSup, Real.eNorm_eq_ofReal_abs]
    refine iSup_congr fun x ↦ iSup_congr fun _ ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul hτ]
    simp only [EnergyComponent.scale, EnergyComponent.value]
    ring_nf
  | holder i =>
    rw [show (⨆ p ∈ (EnergyComponent.holder i).domain, ENNReal.ofReal
        ((EnergyComponent.holder i).scale * |(EnergyComponent.holder i).value W₁ W p|)) =
        ENNReal.ofReal (holderScale i) * weightedHolder i (W₁.component i) from
      (ofReal_mul_weightedHolder_eq i _ (hh i)).symm]
    exact (le_iSup_of_le i le_rfl).trans ((le_max_right _ _).trans h₂₄)
  | grow i =>
    refine le_trans (le_of_eq ?_) ((le_iSup_of_le i le_rfl).trans ((le_max_right _ _).trans h₃₄))
    simp only [weightedNorm, supNormOn, ENNReal.mul_iSup, Real.eNorm_eq_ofReal_abs]
    refine iSup_congr fun x ↦ iSup_congr fun _ ↦ ?_
    rw [← ENNReal.ofReal_mul (hgs i)]
    rfl
  | scalar k =>
    refine le_trans (le_of_eq ?_) ((le_iSup_of_le k le_rfl).trans (le_max_right _ _))
    simp only [EnergyComponent.domain, mem_univ, iSup_pos, ciSup_const, EnergyComponent.scale,
      EnergyComponent.value]
    congr 1
    ring

/-- The Hölder weights `ψᵢ` are positive away from the origin. The Hölder components divide by
`ψᵢ`. Proof: `ψᵢ` is a sum of powers of `|x|` with nonnegative coefficients, the first of which
is positive. -/
theorem holderWeight_pos (i : Fin 3) {x : ℝ^2} (hx : x ≠ 0) : 0 < holderWeight i x := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcoeff (k : Fin 4) : (0 : ℝ) ≤ holderWeightCoeff i k := by
    fin_cases i <;> fin_cases k <;> norm_num [holderWeightCoeff]
  have hcoeff₀ : (0 : ℝ) < holderWeightCoeff i 0 := by
    fin_cases i <;> norm_num [holderWeightCoeff]
  refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (hcoeff k) (Real.rpow_nonneg hnorm.le _))
    ⟨0, Finset.mem_univ _, mul_pos hcoeff₀ (Real.rpow_pos_of_pos hnorm _)⟩

/-- Points of the open quadrant are not the origin. -/
theorem ne_zero_of_mem_quadrant {x : ℝ^2} (hx : x ∈ quadrant) : x ≠ 0 := by
  rintro rfl
  have h := hx.1
  simp at h

/-- **The Hölder components along the two-point characteristics** (Part I, Lemma 2.4 with the
gap weights of (C.1b)). Let the transport field `b` be Lipschitz on the closed quadrant and
tangent to its boundary, and let the component `W₁ᵢ` solve `∂ₜ f + b · ∇f = c f + R` in
differential form on the open quadrant, with right time derivatives (`W₁` has time corners at the
stopping times of the modes), and with `ψᵢ` differentiable there. Then the Hölder component
`(W₁ᵢ ψᵢ(x) - W₁ᵢ ψᵢ(z)) gᵢ(x - z)` solves its transport equation along the characteristics of
`(b(x), b(z))` on the pairs of distinct points of the quadrant, with damping
`-(d(x) + holderGapRate i (x - z) (b(x) - b(z)))` and forcing
`(d(x) - d(z)) gᵢ(x - z) (W₁ᵢ ψᵢ)(z) + (R ψᵢ(x) - R ψᵢ(z)) gᵢ(x - z)`, `d = c + b · ∇ψᵢ / ψᵢ`.
Proof: the general lemma for a weighted difference along the characteristics of pairs
(`IsTangentLipschitzField.solvesAlongPaths_weightedDifference` of PDEAtlas), with `ψᵢ ≠ 0` on the
quadrant and the continuity and the right derivative of the gap weight `gᵢ`. -/
theorem EnergyComponent.solvesAlongPaths_holder {W₁ W : ℝ → PerturbationState} {i : Fin 3}
    {b : ℝ → ℝ^2 → ℝ^2} {T : ℝ} {K : ℝ≥0} (hb : IsTangentLipschitzField univ b 0 T K)
    {c R : ℝ^2 → ℝ → ℝ} {f' : ℝ^2 → ℝ → ℝ^2 × ℝ →L[ℝ] ℝ} {ψ' : ℝ^2 → ℝ^2 →L[ℝ] ℝ}
    (hcont : ContinuousOn (Function.uncurry fun x t ↦ (W₁ t).component i x)
      (quadrant ×ˢ Icc 0 T))
    (hf : ∀ t ∈ Ico 0 T, ∀ x ∈ quadrant, HasFDerivWithinAt
      (Function.uncurry fun x t ↦ (W₁ t).component i x) (f' x t) (quadrant ×ˢ Ici t) (x, t))
    (heq : ∀ t ∈ Ico 0 T, ∀ x ∈ quadrant,
      f' x t (b t x, 1) = c x t * (W₁ t).component i x + R x t)
    (hψ : ∀ x ∈ quadrant, HasFDerivAt (holderWeight i) (ψ' x) x) :
    SolvesAlongPaths (holder i).domain
      (fun q t ↦ -(c q.1 t + ψ' q.1 (b t q.1) / holderWeight i q.1 +
        FrozenProfile.holderGapRate i (q.1 - q.2) (b t q.1 - b t q.2)))
      (fun q t ↦ (c q.1 t + ψ' q.1 (b t q.1) / holderWeight i q.1 -
          (c q.2 t + ψ' q.2 (b t q.2) / holderWeight i q.2)) * holderGap i (q.1 - q.2) *
            ((W₁ t).component i q.2 * holderWeight i q.2) +
        (R q.1 t * holderWeight i q.1 - R q.2 t * holderWeight i q.2) * holderGap i (q.1 - q.2))
      (fun q t ↦ (holder i).value (W₁ t) (W t) q) 0 T := by
  rw [quadrant_eq_openOrthant] at hcont hf heq hψ
  have hdom : (holder i).domain = {q : ℝ^2 × ℝ^2 | q.1 ∈ openOrthant univ ∧
      q.2 ∈ openOrthant univ ∧ q.1 ≠ q.2} := by
    simp only [domain, quadrant_eq_openOrthant]
  rw [hdom]
  have hne (x : ℝ^2) (hx : x ∈ openOrthant (univ : Set (Fin 2))) : x ≠ 0 := by
    rintro rfl
    exact lt_irrefl _ (hx 0 (mem_univ _))
  exact hb.solvesAlongPaths_weightedDifference hcont hf heq hψ
    (fun x hx ↦ (holderWeight_pos i (hne x hx)).ne') (continuousOn_holderGap i)
    (fun h δ s hh h0 ↦ hasDerivWithinAt_holderGap hh h0)

end Boussinesq.BoundaryBlowup
