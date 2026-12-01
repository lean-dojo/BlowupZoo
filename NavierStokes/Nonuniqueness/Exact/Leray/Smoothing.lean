/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Leray.RieszSplitting
public import PDE.Fluid.NavierStokes.Selfsimilar.ProfileSemigroupRealOrder
public import PDE.Spaces.Sobolev.Fractional.Integer.SmoothRepresentative

/-!
# The smoothing estimate (2.31)

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes equation*, arXiv:2509.25116v3, Section 2.2, "Smoothing estimates
of `A_s`" (p. 18), display (2.31), and the sentences after it about the unstable eigenspaces.

## Motivation

The fixed point argument of Section 2.2 loses one derivative in the forcing and needs it back
from the linear evolution. The paper states (p. 18): for any `δ > 0`, `σ₂ ⩾ σ₁ ⩾ 0`, there is a
constant such that for any `f_s ∈ X_s ∩ H^{σ₁}` and `τ > 0`,

`‖e^{τA_s} f_s‖_{H^{σ₂}} ≲ τ^{-(σ₂-σ₁)/2} e^{δτ} ‖f_s‖_{H^{σ₁}}`   (2.31).

Which norms are meant for real `σ`, and why does the estimate hold for all `τ > 0` with any
`δ > 0`?

## The idea

The paper says that the proof "combines the `L²` growth bound with a gain of regularity for the
short time". In Lean:

* The `H^σ` norm of a complex field is read on the Fourier side: its square is the energy
  `∫ (1 + |ξ|²)^σ |f̂|²`, a number in `[0, ∞]` (`sobolevEnergy`, `sobolevNorm`).
* For `τ ⩽ 1` the gain of regularity is the estimate of real order for the evolution
  `e^{τL_Ũ}` on `L²`, which is the interpolation of the estimates at integer orders.
* For `τ > 1` write `e^{τL_Ũ} = e^{L_Ũ} e^{(τ-1)L_Ũ}`: the first factor gains `σ₂` derivatives
  from `L²`, the second is bounded by `e^{δ(τ-1)/2}` on `X_s` by (2.29). The loss `τ^{(σ₂-σ₁)/2}`
  against the printed power of `τ` is absorbed by the other half of `δ`.

The same gain at time one shows that `X_j` lies in every `H^σ`: an element of `X_j` is
`e^{L_Ũ}` applied to an element of `L²`, because the evolution is a group on `X_j`.

## Main results

* `exists_sobolevEnergy_linearizedSemigroup_le` (all unstable profiles, all real
  `0 ⩽ σ₁ ⩽ σ₂`, all `t > 0`, all complex fields in `L²`): the gain of regularity for
  `e^{tL_Ũ}`, with `C t^{-(σ₂-σ₁)} e^{ωt}` for the energies.
* `exists_sobolevNorm_stable_le` (all unstable profiles, all `δ > 0`, all real `0 ⩽ σ₁ ⩽ σ₂`, all
  `τ > 0`, all `f ∈ X_s`): (2.31) as printed.
* `sobolevEnergy_lt_top_of_unstableProjection_eq` (all unstable eigenvalues `λ_j`, all `σ ⩾ 0`,
  all `f ∈ X_j`): the elements of `X_j` are in every `H^σ`.
* `exists_sobolevEnergy_unstableFlow_le` (all unstable eigenvalues `λ_j`, all `δ > 0`, all
  `σ ⩾ 0`, all real `τ`, all `f ∈ L²`): the smoothing estimate for `A_j`, from `L²` to `H^σ`.
* `exists_contDiff_ae_eq_of_unstableProjection_eq` (all unstable eigenvalues `λ_j`, all
  `f ∈ X_j`): every component of the real and of the imaginary part of `f` has a `C^∞`
  representative.

## Relations

`exists_sobolevNorm_stable_le` combines
`NavierStokes.Selfsimilar.profileSemigroup_exists_besselEnergy_le` with the stable line of (2.29),
`exists_norm_stable_le`. The existing proof of level 8 uses the estimate at the integer orders
`(2, 3)` only (PDEAtlas `ProfileDichotomy`).

## What stays open

* The basis `f_{j,k}` itself is not chosen: the statements are about every element of `X_j`.

The bound for `P_s` as an operator on `H^σ`, and (2.31) with `P_s` in front, are
`exists_sobolevEnergy_stableProjection_le` and `exists_sobolevEnergy_stableFlow_le` in
`Exact.Leray.RealOrders`.

## Readings

* `‖·‖_{H^σ}` for real `σ` is the Bessel norm on the Fourier side, with the kernel
  `e^{-2πi x·ξ}`: `‖f‖²_{H^σ} = ∫ (1 + |ξ|²)^σ |f̂(ξ)|² dξ`. At integer `σ` it is equivalent to the
  norm with derivatives, not equal.
* The energy of a complex field is the sum of the energies of its real and imaginary parts. For
  the Bessel norm this is an identity, because the transform of a real function is Hermitian and
  the weight is even: the sum is the definition here, and the identity is
  `sobolevEnergy_eq_besselEnergy` in `Exact.Leray.RealOrders`.
* `X_s` is the range of `P_s` in all of complex vector `L²`, as in the reading of the complex
  realization. The estimate is stated for every `f ∈ X_s`: if `f ∉ H^{σ₁}` the right side is
  infinite.
-/

@[expose] public noncomputable section

open MeasureTheory
open PDE.Analysis PDE.Analysis.Complexification PDE.Analysis.Evolution PDE.Analysis.Spectral
open PDE.Analysis.Evolution.StronglyContinuousSemigroup
open NavierStokes.Selfsimilar SobolevSpace SobolevSpace.GraphSpace SobolevSpace.Fractional
open scoped NNReal ENNReal Sobolev

namespace NavierStokes.Nonuniqueness.Exact

/-- Real vector `L²(ℝ³; ℝ³)` as a Hilbert space. -/
local notation "L2" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 Set.univ)

/-! ### Sobolev norms of real order -/

/-- The Sobolev energy of order `σ` of a real vector field in `L²`: the sum over the components
of `∫ (1 + |ξ|²)^σ |f̂ᵢ(ξ)|² dξ`. -/
def fieldEnergy (σ : ℝ) (f : L2) : ℝ≥0∞ :=
  besselEnergy σ (vectorBaseL2 (vectorLpEquivZeroOrder 3 f))

/-- **The square of the `H^σ` norm of a complex vector field in `L²`**, in `[0, ∞]`: the sum of
the energies of the real and the imaginary part. The field is in `H^σ` when it is finite. -/
def sobolevEnergy (σ : ℝ) (z : Complexification L2) : ℝ≥0∞ :=
  fieldEnergy σ z.re + fieldEnergy σ z.im

/-- **The `H^σ` norm of a complex vector field in `L²`**, in `[0, ∞]`. -/
def sobolevNorm (σ : ℝ) (z : Complexification L2) : ℝ≥0∞ :=
  sobolevEnergy σ z ^ (1 / 2 : ℝ)

/-- The energy of order zero of a real field is the square of its `L²` norm. -/
theorem fieldEnergy_zero (f : L2) : fieldEnergy 0 f = ENNReal.ofReal (‖f‖ ^ 2) := by
  have hnorm (u : DerivLp 3 2 Set.univ) : ‖complexifyL2CLM 3 u‖ ^ 2 = ‖u‖ ^ 2 := by
    have h := inner_eq_re_inner_complexifyL2CLM u u
    have h2 : (inner ℂ (complexifyL2CLM 3 u) (complexifyL2CLM 3 u)).re =
        ‖complexifyL2CLM 3 u‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (complexifyL2CLM 3 u)
    rw [real_inner_self_eq_norm_sq, h2] at h
    exact h.symm
  rw [fieldEnergy, besselEnergy_zero, PiLp.norm_sq_eq_of_L2,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ sq_nonneg _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb : vectorBaseL2 (vectorLpEquivZeroOrder 3 f) i = complexifyL2CLM 3 (f i) := by
    change baseL2 (lpToZeroOrder (f i)) = _
    rw [← complexifyL2CLM_base]
    rfl
  rw [hb, hnorm]

/-- **The `H⁰` norm is the `L²` norm.** -/
theorem sobolevEnergy_zero (z : Complexification L2) :
    sobolevEnergy 0 z = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [sobolevEnergy, fieldEnergy_zero, fieldEnergy_zero, norm_sq_eq,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]

/-- The energy grows with the order. -/
theorem sobolevEnergy_mono {σ τ : ℝ} (h : σ ≤ τ) (z : Complexification L2) :
    sobolevEnergy σ z ≤ sobolevEnergy τ z :=
  add_le_add (besselEnergy_mono h _) (besselEnergy_mono h _)

/-! ### The gain of regularity for the linearized evolution -/

variable (D : Nonuniqueness.UnstableProfile)

/-- The real part of `e^{tL_Ũ} z` is the real evolution of the real part. -/
theorem re_linearizedSemigroup (t : ℝ≥0) (z : Complexification L2) :
    (linearizedSemigroup D t z).re = (vectorLpEquivZeroOrder 3).symm
      (profileSemigroup 0 D.transportCoefficients D.stretchingCoefficients
        (D.profileCoefficientBounds 0) t (vectorLpEquivZeroOrder 3 z.re)) := by
  rw [profileSemigroup_zero]
  rfl

/-- The imaginary part of `e^{tL_Ũ} z` is the real evolution of the imaginary part. -/
theorem im_linearizedSemigroup (t : ℝ≥0) (z : Complexification L2) :
    (linearizedSemigroup D t z).im = (vectorLpEquivZeroOrder 3).symm
      (profileSemigroup 0 D.transportCoefficients D.stretchingCoefficients
        (D.profileCoefficientBounds 0) t (vectorLpEquivZeroOrder 3 z.im)) := by
  rw [profileSemigroup_zero]
  rfl

/-- **The gain of regularity for `e^{tL_Ũ}`, at real orders** (p. 18, "a gain of regularity for
the short time"). For all real `0 ⩽ σ₁ ⩽ σ₂` there are `C > 0` and `ω ⩾ 0` such that, for all
`t > 0` and all complex fields `z ∈ L²`,
`‖e^{tL_Ũ} z‖²_{H^{σ₂}} ⩽ C t^{-(σ₂-σ₁)} e^{ωt} ‖z‖²_{H^{σ₁}}`. -/
theorem exists_sobolevEnergy_linearizedSemigroup_le {σ₁ σ₂ : ℝ} (h₁ : 0 ≤ σ₁) (h₁₂ : σ₁ ≤ σ₂) :
    ∃ C ω : ℝ, 0 < C ∧ 0 ≤ ω ∧ ∀ t : ℝ≥0, 0 < t → ∀ z : Complexification L2,
      sobolevEnergy σ₂ (linearizedSemigroup D t z) ≤
        ENNReal.ofReal (C * (t : ℝ) ^ (-(σ₂ - σ₁)) * Real.exp (ω * t)) * sobolevEnergy σ₁ z := by
  obtain ⟨C, ω, hC, hω, h⟩ := profileSemigroup_exists_besselEnergy_le
    (fun k ↦ D.profileCoefficientBounds k) h₁ h₁₂
  refine ⟨C, ω, hC, hω, fun t ht z ↦ ?_⟩
  have hf (f : L2) : fieldEnergy σ₂ ((vectorLpEquivZeroOrder 3).symm
      (profileSemigroup 0 D.transportCoefficients D.stretchingCoefficients
        (D.profileCoefficientBounds 0) t (vectorLpEquivZeroOrder 3 f))) ≤
      ENNReal.ofReal (C * (t : ℝ) ^ (-(σ₂ - σ₁)) * Real.exp (ω * t)) * fieldEnergy σ₁ f := by
    rw [fieldEnergy, LinearIsometryEquiv.apply_symm_apply]
    exact h t ht _
  rw [sobolevEnergy, sobolevEnergy, re_linearizedSemigroup, im_linearizedSemigroup, mul_add]
  exact add_le_add (hf z.re) (hf z.im)

/-! ### The smoothing estimate on the stable subspace -/

/-- A power is dominated by an exponential: `τ^d ⩽ ((d+1)/δ)^{d+1} e^{δτ}` for `τ ⩾ 1`. -/
private theorem rpow_le_mul_exp {d δ τ : ℝ} (hd : 0 ≤ d) (hδ : 0 < δ) (hτ : 1 ≤ τ) :
    τ ^ d ≤ ((d + 1) / δ) ^ (d + 1) * Real.exp (δ * τ) := by
  have hτ0 : 0 < τ := by linarith
  have hp : 0 < d + 1 := by linarith
  have hx : 0 ≤ δ / (d + 1) * τ := by positivity
  have h1 : τ ^ d ≤ τ ^ (d + 1) := Real.rpow_le_rpow_of_exponent_le hτ (by linarith)
  have h2 : τ ^ (d + 1) = ((d + 1) / δ) ^ (d + 1) * (δ / (d + 1) * τ) ^ (d + 1) := by
    rw [← Real.mul_rpow (by positivity) hx]
    congr 1
    field_simp
  have h3 : (δ / (d + 1) * τ) ^ (d + 1) ≤ Real.exp (δ * τ) := by
    have h4 : δ / (d + 1) * τ ≤ Real.exp (δ / (d + 1) * τ) :=
      (by linarith : δ / (d + 1) * τ ≤ δ / (d + 1) * τ + 1).trans (Real.add_one_le_exp _)
    refine (Real.rpow_le_rpow hx h4 hp.le).trans_eq ?_
    rw [← Real.exp_mul]
    congr 1
    field_simp
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

/-- **(2.31), for the squares of the norms.** For every `δ > 0` and all real `0 ⩽ σ₁ ⩽ σ₂` there
is `C > 0` such that, for all `τ > 0` and all `f ∈ X_s`,
`‖e^{τA_s} f‖²_{H^{σ₂}} ⩽ C τ^{-(σ₂-σ₁)} e^{2δτ} ‖f‖²_{H^{σ₁}}`. -/
theorem exists_sobolevEnergy_stable_le {δ σ₁ σ₂ : ℝ} (hδ : 0 < δ) (h₁ : 0 ≤ σ₁)
    (h₁₂ : σ₁ ≤ σ₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ≥0, 0 < τ → ∀ f : Complexification L2, stableProjection D f = f →
      sobolevEnergy σ₂ (linearizedSemigroup D τ f) ≤
        ENNReal.ofReal (C * (τ : ℝ) ^ (-(σ₂ - σ₁)) * Real.exp (2 * δ * τ)) *
          sobolevEnergy σ₁ f := by
  obtain ⟨C₁, ω₁, hC₁, hω₁, H₁⟩ := exists_sobolevEnergy_linearizedSemigroup_le D h₁ h₁₂
  obtain ⟨C₂, ω₂, hC₂, hω₂, H₂⟩ :=
    exists_sobolevEnergy_linearizedSemigroup_le D (le_refl (0 : ℝ)) (h₁.trans h₁₂)
  obtain ⟨Cs, hCs⟩ := exists_norm_stable_le D (half_pos hδ)
  have hd : 0 ≤ σ₂ - σ₁ := by linarith
  set Kp : ℝ := ((σ₂ - σ₁ + 1) / δ) ^ (σ₂ - σ₁ + 1) with hKp
  have hKp0 : 0 ≤ Kp := Real.rpow_nonneg (by positivity) _
  set A : ℝ := C₁ * Real.exp ω₁ with hA
  set B : ℝ := C₂ * Real.exp ω₂ * Cs ^ 2 * Kp with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨A + B, by positivity, fun τ hτ f hf ↦ ?_⟩
  have hτ' : (0 : ℝ) < τ := hτ
  have hpow : 0 ≤ (τ : ℝ) ^ (-(σ₂ - σ₁)) := Real.rpow_nonneg hτ'.le _
  by_cases hτ1 : (τ : ℝ) ≤ 1
  · -- short times: the gain of regularity
    refine (H₁ τ hτ f).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    have he1 : Real.exp (ω₁ * τ) ≤ Real.exp ω₁ := Real.exp_le_exp.2 (by nlinarith)
    have he2 : 1 ≤ Real.exp (2 * δ * τ) := Real.one_le_exp (by positivity)
    calc C₁ * (τ : ℝ) ^ (-(σ₂ - σ₁)) * Real.exp (ω₁ * τ)
        ≤ C₁ * (τ : ℝ) ^ (-(σ₂ - σ₁)) * Real.exp ω₁ :=
          mul_le_mul_of_nonneg_left he1 (by positivity)
      _ = A * (τ : ℝ) ^ (-(σ₂ - σ₁)) * 1 := by
          rw [hA]
          ring
      _ ≤ (A + B) * (τ : ℝ) ^ (-(σ₂ - σ₁)) * Real.exp (2 * δ * τ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hpow) he2 zero_le_one
            (by positivity)
  · -- long times: one unit of smoothing after the growth bound on `X_s`
    have hτ1' : (1 : ℝ) < τ := not_le.1 hτ1
    have h1τ : (1 : ℝ≥0) ≤ τ := by exact_mod_cast hτ1'.le
    obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, τ = 1 + s := ⟨τ - 1, (add_tsub_cancel_of_le h1τ).symm⟩
    have hsτ : (s : ℝ) ≤ τ := by
      rw [hs]
      push_cast
      linarith [s.coe_nonneg]
    have hsemi : linearizedSemigroup D τ f =
        linearizedSemigroup D 1 (linearizedSemigroup D s f) := by
      rw [hs, map_add_apply]
    have hw : sobolevEnergy 0 (linearizedSemigroup D s f) ≤
        ENNReal.ofReal (Cs ^ 2 * Real.exp (δ * s)) * sobolevEnergy σ₁ f := by
      have hn := hCs s f hf
      have hsq : ‖linearizedSemigroup D s f‖ ^ 2 ≤ Cs ^ 2 * Real.exp (δ * s) * ‖f‖ ^ 2 := by
        have h2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        have h3 : Real.exp (δ / 2 * s) ^ 2 = Real.exp (δ * s) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        calc ‖linearizedSemigroup D s f‖ ^ 2
            ≤ (Cs * (Real.exp (δ / 2 * s) * ‖f‖)) ^ 2 := h2
          _ = Cs ^ 2 * Real.exp (δ / 2 * s) ^ 2 * ‖f‖ ^ 2 := by ring
          _ = Cs ^ 2 * Real.exp (δ * s) * ‖f‖ ^ 2 := by rw [h3]
      rw [sobolevEnergy_zero]
      calc ENNReal.ofReal (‖linearizedSemigroup D s f‖ ^ 2)
          ≤ ENNReal.ofReal (Cs ^ 2 * Real.exp (δ * s) * ‖f‖ ^ 2) := ENNReal.ofReal_le_ofReal hsq
        _ = ENNReal.ofReal (Cs ^ 2 * Real.exp (δ * s)) * sobolevEnergy 0 f := by
            rw [ENNReal.ofReal_mul (by positivity), sobolevEnergy_zero]
        _ ≤ ENNReal.ofReal (Cs ^ 2 * Real.exp (δ * s)) * sobolevEnergy σ₁ f :=
            mul_le_mul' le_rfl (sobolevEnergy_mono h₁ f)
    have h2 := H₂ 1 one_pos (linearizedSemigroup D s f)
    rw [NNReal.coe_one, Real.one_rpow, mul_one, mul_one] at h2
    rw [hsemi]
    refine (h2.trans (mul_le_mul' le_rfl hw)).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    -- the constants
    have he1 : Real.exp (δ * s) ≤ Real.exp (δ * τ) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsτ hδ.le)
    have hK := rpow_le_mul_exp hd hδ hτ1'.le
    rw [← hKp] at hK
    have he2 : Real.exp (2 * δ * τ) = Real.exp (δ * τ) * Real.exp (δ * τ) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hinv : (τ : ℝ) ^ (-(σ₂ - σ₁)) * (τ : ℝ) ^ (σ₂ - σ₁) = 1 := by
      rw [← Real.rpow_add hτ', neg_add_cancel, Real.rpow_zero]
    have he3 : Real.exp (δ * τ) ≤ Kp * ((τ : ℝ) ^ (-(σ₂ - σ₁)) * Real.exp (2 * δ * τ)) := by
      have h5 : (τ : ℝ) ^ (-(σ₂ - σ₁)) * (τ : ℝ) ^ (σ₂ - σ₁) * Real.exp (δ * τ) ≤
          (τ : ℝ) ^ (-(σ₂ - σ₁)) * (Kp * Real.exp (δ * τ)) * Real.exp (δ * τ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hpow) (Real.exp_pos _).le
      rw [hinv, one_mul] at h5
      rw [he2]
      linarith [h5]
    calc C₂ * Real.exp ω₂ * (Cs ^ 2 * Real.exp (δ * s))
        = C₂ * Real.exp ω₂ * Cs ^ 2 * Real.exp (δ * s) := by ring
      _ ≤ C₂ * Real.exp ω₂ * Cs ^ 2 * (Kp * ((τ : ℝ) ^ (-(σ₂ - σ₁)) *
            Real.exp (2 * δ * τ))) :=
          mul_le_mul_of_nonneg_left (he1.trans he3) (by positivity)
      _ = B * (τ : ℝ) ^ (-(σ₂ - σ₁)) * Real.exp (2 * δ * τ) := by
          rw [hB]
          ring
      _ ≤ (A + B) * (τ : ℝ) ^ (-(σ₂ - σ₁)) * Real.exp (2 * δ * τ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hpow)
            (Real.exp_pos _).le

/-- **(2.31)** (arXiv:2509.25116v3, p. 18, "Smoothing estimates of `A_s`"): "for any `δ > 0`,
`σ₂ ⩾ σ₁ ⩾ 0`, there exists a constant depending on `δ`, `σ₂`, `σ₁` only, such that for any
`f_s ∈ X_s ∩ H^{σ₁}` and `τ > 0`, we have

`‖e^{τA_s} f_s‖_{H^{σ₂}} ≲ τ^{-(σ₂-σ₁)/2} e^{δτ} ‖f_s‖_{H^{σ₁}}`."

Here `e^{τA_s} f` is `e^{τL_Ũ} f` for `f ∈ X_s`, the range of the stable projection, and the
norms are the Bessel norms of real order on complex vector fields, with values in `[0, ∞]`. The
constant depends on the profile as well. The estimate is the one that gives back the derivative
lost in the forcing: with `(σ₁, σ₂) = (2, 3)` it is the factor `(τ - s)^{-1/2}` of (2.32).

The proof takes square roots in `exists_sobolevEnergy_stable_le`: a gain of regularity for
`τ ⩽ 1`, and for `τ > 1` one unit of smoothing after the `L²` growth bound (2.29) on `X_s`. -/
theorem exists_sobolevNorm_stable_le {δ σ₁ σ₂ : ℝ} (hδ : 0 < δ) (h₁ : 0 ≤ σ₁) (h₁₂ : σ₁ ≤ σ₂) :
    ∃ C : ℝ, ∀ τ : ℝ≥0, 0 < τ → ∀ f : Complexification L2, stableProjection D f = f →
      sobolevNorm σ₂ (linearizedSemigroup D τ f) ≤
        ENNReal.ofReal (C * (τ : ℝ) ^ (-((σ₂ - σ₁) / 2)) * Real.exp (δ * τ)) *
          sobolevNorm σ₁ f := by
  obtain ⟨C, hC, h⟩ := exists_sobolevEnergy_stable_le D hδ h₁ h₁₂
  refine ⟨C ^ (1 / 2 : ℝ), fun τ hτ f hf ↦ ?_⟩
  have hτ' : (0 : ℝ) < τ := hτ
  have hpos : 0 < C * (τ : ℝ) ^ (-(σ₂ - σ₁)) * Real.exp (2 * δ * τ) := by positivity
  have hsq := ENNReal.rpow_le_rpow (h τ hτ f hf) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_rpow_of_pos hpos] at hsq
  have hreal : (C * (τ : ℝ) ^ (-(σ₂ - σ₁)) * Real.exp (2 * δ * τ)) ^ (1 / 2 : ℝ) =
      C ^ (1 / 2 : ℝ) * (τ : ℝ) ^ (-((σ₂ - σ₁) / 2)) * Real.exp (δ * τ) := by
    have e1 : -(σ₂ - σ₁) * (1 / 2) = -((σ₂ - σ₁) / 2) := by ring
    have e2 : 2 * δ * τ * (1 / 2) = δ * τ := by ring
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow hC.le (Real.rpow_nonneg hτ'.le _), ← Real.rpow_mul hτ'.le, ← Real.exp_mul,
      e1, e2]
  rw [hreal] at hsq
  exact hsq

/-! ### The unstable eigenspaces lie in every `H^σ` -/

variable {D}

/-- **The elements of `X_j` are in every `H^σ`** (p. 18, "Similarly, we have a smoothing estimate
for `A_j`, so the basis functions `f_{j,k}` are smooth"). For every eigenvalue `λ_j` with
positive real part, every `f ∈ X_j` and every `σ ⩾ 0`, `‖f‖_{H^σ} < ∞`.

On `X_j` the evolution is a group, so `f = e^{L_Ũ} g` for some `g ∈ L²`, and `e^{L_Ũ}` maps
`L²` into `H^σ`. -/
theorem sobolevEnergy_lt_top_of_unstableProjection_eq {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D)
    {σ : ℝ} (hσ : 0 ≤ σ) {f : Complexification L2} (hf : unstableProjection D μ f = f) :
    sobolevEnergy σ f < ⊤ := by
  obtain ⟨C, ω, hC, hω, H⟩ := exists_sobolevEnergy_linearizedSemigroup_le D (le_refl (0 : ℝ)) hσ
  -- `f = e^{L_Ũ} g`
  have hgroup : unstableProjection D μ =
      (isComplexLinear_linearizedSemigroup D).clm 1 * unstableProjection D μ *
        unstableFlow D μ (-1) := by
    rw [clm_mul_unstableProjection hμ 1, NNReal.coe_one, ← unstableFlow_add hμ, add_neg_cancel,
      unstableFlow_zero]
  have hfg : f = linearizedSemigroup D 1 (unstableProjection D μ (unstableFlow D μ (-1) f)) := by
    conv_lhs => rw [← hf, hgroup]
    rfl
  rw [hfg]
  refine lt_of_le_of_lt (H 1 one_pos _) ?_
  rw [sobolevEnergy_zero]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **The smoothing estimate for `A_j`** (p. 18, "Similarly, we have a smoothing estimate for
`A_j`"). For every eigenvalue `λ_j` with positive real part, every `δ > 0` and every `σ ⩾ 0`
there is `C` such that, for all real `τ` and all `f ∈ L²`,
`‖e^{τA_j} P_{λ_j} f‖²_{H^σ} ⩽ C e^{2(Re(λ_j)τ + δ|τ|)} ‖f‖²_{L²}`.
At `τ = 0` this says that `P_{λ_j}` is bounded from `L²` to `H^σ`.

The flow is a group on `X_j`, so `e^{τA_j} P_{λ_j} = e^{L_Ũ} e^{(τ-1)A_j} P_{λ_j}`; the first
factor maps `L²` into `H^σ`, the second is bounded on `L²` by the first line of (2.29). -/
theorem exists_sobolevEnergy_unstableFlow_le {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D)
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 ≤ σ) :
    ∃ C : ℝ, ∀ (τ : ℝ) (f : Complexification L2),
      sobolevEnergy σ (unstableFlow D μ τ f) ≤
        ENNReal.ofReal (C * Real.exp (2 * (μ.re * τ + δ * |τ|))) * sobolevEnergy 0 f := by
  obtain ⟨C₀, ω, hC₀, hω, H⟩ := exists_sobolevEnergy_linearizedSemigroup_le D (le_refl (0 : ℝ)) hσ
  have : FiniteDimensional ℂ (LinearMap.range (rieszProjection
      (linearizedGenerator D).resolvent μ (contourRadius D)).toLinearMap) :=
    finiteDimensional_range_unstableProjection hμ
  obtain ⟨C₂, h₂⟩ := LinearPMap.exists_norm_rieszGroup_le (contourRadius_pos D)
    (closedBall_diff_subset_resolventSet hμ) hδ
  refine ⟨C₀ * Real.exp ω * (C₂ ^ 2 * Real.exp (2 * (δ - μ.re))), fun τ f ↦ ?_⟩
  -- `e^{τA_j} P = e^{L_Ũ} e^{(τ-1)A_j} P`
  have hgroup : unstableFlow D μ τ =
      (isComplexLinear_linearizedSemigroup D).clm 1 * unstableFlow D μ (τ - 1) := by
    have h1 : unstableFlow D μ (0 + (τ - 1)) =
        unstableProjection D μ * unstableFlow D μ (τ - 1) := by
      rw [unstableFlow_add hμ, unstableFlow_zero]
    rw [zero_add] at h1
    conv_rhs => rw [h1, ← mul_assoc, clm_mul_unstableProjection hμ 1, NNReal.coe_one,
      ← unstableFlow_add hμ]
    congr 1
    ring
  have hfg : unstableFlow D μ τ f = linearizedSemigroup D 1 (unstableFlow D μ (τ - 1) f) := by
    rw [hgroup]
    rfl
  have hnorm : ‖unstableFlow D μ (τ - 1) f‖ ^ 2 ≤
      C₂ ^ 2 * Real.exp (2 * (δ - μ.re)) * Real.exp (2 * (μ.re * τ + δ * |τ|)) * ‖f‖ ^ 2 := by
    have h3 : ‖unstableFlow D μ (τ - 1) f‖ ≤
        C₂ * Real.exp (μ.re * (τ - 1) + δ * |τ - 1|) * ‖f‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (h₂ (τ - 1)) (norm_nonneg _))
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    have h5 : Real.exp (μ.re * (τ - 1) + δ * |τ - 1|) ^ 2 ≤
        Real.exp (2 * (δ - μ.re)) * Real.exp (2 * (μ.re * τ + δ * |τ|)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h6 : |τ - 1| ≤ |τ| + 1 := by
        have := abs_sub τ 1
        simpa using this
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h6 hδ.le]
    calc ‖unstableFlow D μ (τ - 1) f‖ ^ 2
        ≤ (C₂ * Real.exp (μ.re * (τ - 1) + δ * |τ - 1|) * ‖f‖) ^ 2 := h4
      _ = C₂ ^ 2 * Real.exp (μ.re * (τ - 1) + δ * |τ - 1|) ^ 2 * ‖f‖ ^ 2 := by ring
      _ ≤ C₂ ^ 2 * (Real.exp (2 * (δ - μ.re)) * Real.exp (2 * (μ.re * τ + δ * |τ|))) *
            ‖f‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by ring
  have h := H 1 one_pos (unstableFlow D μ (τ - 1) f)
  rw [NNReal.coe_one, Real.one_rpow, mul_one, mul_one, sobolevEnergy_zero] at h
  rw [hfg, sobolevEnergy_zero]
  refine h.trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc C₀ * Real.exp ω * ‖unstableFlow D μ (τ - 1) f‖ ^ 2
      ≤ C₀ * Real.exp ω * (C₂ ^ 2 * Real.exp (2 * (δ - μ.re)) *
          Real.exp (2 * (μ.re * τ + δ * |τ|)) * ‖f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by ring

/-- The energy of one complexified component is at most the energy of the field. -/
theorem besselEnergy_complexifyL2CLM_le_fieldEnergy (σ : ℝ) (g : L2) (i : Fin 3) :
    besselEnergy σ (fun _ : Unit ↦ complexifyL2CLM 3 (g i)) ≤ fieldEnergy σ g := by
  have hb : vectorBaseL2 (vectorLpEquivZeroOrder 3 g) i = complexifyL2CLM 3 (g i) := by
    change baseL2 (lpToZeroOrder (g i)) = _
    rw [← complexifyL2CLM_base]
    rfl
  have h : besselEnergy σ (fun _ : Unit ↦ vectorBaseL2 (vectorLpEquivZeroOrder 3 g) i) ≤
      ∑ j, besselEnergy σ (fun _ : Unit ↦ vectorBaseL2 (vectorLpEquivZeroOrder 3 g) j) :=
    Finset.single_le_sum
      (f := fun j ↦ besselEnergy σ (fun _ : Unit ↦ vectorBaseL2 (vectorLpEquivZeroOrder 3 g) j))
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  rw [hb] at h
  rw [fieldEnergy, besselEnergy_eq_sum σ (vectorBaseL2 (vectorLpEquivZeroOrder 3 g))]
  exact h

/-- **The elements of `X_j` are smooth** (p. 18, "so the basis functions `f_{j,k}` are smooth").
For every eigenvalue `λ_j` with positive real part and every `f ∈ X_j`, each component of the
real part and of the imaginary part of `f` is equal almost everywhere to a `C^∞` function.

The field `f` has finite Sobolev energy of every order
(`sobolevEnergy_lt_top_of_unstableProjection_eq`), and a function with this property has a
`C^∞` representative by the Sobolev embedding. -/
theorem exists_contDiff_ae_eq_of_unstableProjection_eq {μ : ℂ} (hμ : μ ∈ unstableEigenvalues D)
    {f : Complexification L2} (hf : unstableProjection D μ f = f) (i : Fin 3) :
    (∃ v : ℝ^3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧ v =ᵐ[volume] (f.re i : ℝ^3 → ℝ)) ∧
      ∃ w : ℝ^3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ w =ᵐ[volume] (f.im i : ℝ^3 → ℝ) := by
  have hfin (k : ℕ) : sobolevEnergy (k : ℝ) f < ⊤ :=
    sobolevEnergy_lt_top_of_unstableProjection_eq hμ (Nat.cast_nonneg k) hf
  constructor
  · exact exists_contDiff_ae_eq_of_forall_besselEnergy_lt_top (f.re i) fun k ↦
      lt_of_le_of_lt ((besselEnergy_complexifyL2CLM_le_fieldEnergy _ f.re i).trans
        le_self_add) (hfin k)
  · exact exists_contDiff_ae_eq_of_forall_besselEnergy_lt_top (f.im i) fun k ↦
      lt_of_le_of_lt ((besselEnergy_complexifyL2CLM_le_fieldEnergy _ f.im i).trans
        le_add_self) (hfin k)

end NavierStokes.Nonuniqueness.Exact
