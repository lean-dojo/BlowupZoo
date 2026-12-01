/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.WeightPowerSums
public import BoussinesqBlowup.Boundary.Interfaces.FarFieldCertificates
public import PDE.Analysis.Calculus.AxialPowerBounds

/-!
# The damping and transport coefficients of the energy weights

## Motivation

How large can the damping coefficient of a weight of the energy be at a point where no table is
given, far from the origin? This module bounds the damping and the transport coefficients of
every weight of `E₄` at every point of the quadrant by the degrees and exponents of its power
terms (step 4 of the outline, the bootstrap: the far-field forms of the final inequalities rest
on these bounds; question `bb-steps`).

## The idea

Chen and Hou, Supplementary material I, Sections 8.3.1 and 8.6: every weight of the energy `E₄`
is a sum `w = ∑ c_k |x₁|^{a_k} |x|^{b_k}` with nonnegative coefficients
(`holderWeight_eq_axialPowerSum`, `axisWeight_eq_axialPowerSum`, `decayWeight_eq_axialPowerSum`,
`growWeight_eq_axialPowerSum`), and its damping and transport coefficients are controlled at every
point of the quadrant by the degrees and exponents of its terms.

The damping coefficient `d^num_{i,L}(w)` is the logarithmic derivative of `w` along the transport
field `c̄_l x + ū^N` plus the local part `(c̄_ω^N, 2 c̄_ω^N - ū^N_x, 2 c̄_ω^N + ū^N_x)ᵢ`. Euler's
identity makes `x·∇w/w` an average of the degrees `a_k + b_k` of the terms, so
`c̄_l x·∇w/w ≤ c̄_l d` at every point when `c̄_l ≥ 0` and `d` is the largest degree. Along a fixed
ray off the axis the logarithmic derivative tends to the largest degree from below. The part
with `ū^N` is bounded by the slopes: `|x₁ ∂₁w/w| ≤ M₀` when `|a_k| + |b_k| ≤ M₀` and
`|x| |∂₂w|/w ≤ M₁` when `|b_k| ≤ M₁`, for the terms with a nonzero coefficient. Together, for
`c̄_l ≥ 0`,

`d^num_{i,L}(w)(x) ≤ d_{i,M} + |ū^N₁/x₁| M₀ + (|v̄^N|/|x|) M₁ + [i ≠ 1] |ū^N_x|`

with `d_{i,M} = FrozenProfile.limitDamping i d` (Supplement I (8.57)-(8.58)). The same slopes
bound the transport of a weight by a velocity, Part I (5.114): `𝓣_wg(U, w) ≤ r₁ M₀ + r₂ M₁`.
The degrees and slopes of the weights of `E₄` are read off their exponents by a finite check.

## Main results

* `holderWeight_eq_axialPowerSum`, `axisWeight_eq_axialPowerSum`: the Hölder weights `ψᵢ` of
  (C.1a) and the axis weight `φ₄ = ψ₁ |x₁|^{-1/2}` of (5.25) as sums of power terms (family: the
  three Hölder weights and the axis weight).
* `FrozenProfile.dampingCoefficient_le_of_axialPowerSum`: the bound of the damping displayed
  above (all profiles with `c̄_l ≥ 0`, all sums of power terms with nonnegative coefficients of
  which one is positive, all points of the quadrant).
* `FrozenProfile.weightTransportBound_le_of_axialPowerSum`: `𝓣_wg(U, w) ≤ r₁ M₀ + r₂ M₁` (all
  such sums, all `r ≥ 0`, all points of the quadrant).
* `FrozenProfile.dampingCoefficient_decayWeight_le`,
  `FrozenProfile.dampingCoefficient_growWeight_le`,
  `FrozenProfile.dampingCoefficient_axisWeight_le` and
  `FrozenProfile.dampingCoefficient_holderWeight_le`: the bound of the damping for the weights of
  `E₄`, with the degrees `decayDegree`, `growDegree`, `axisDegree`, `holderDegree` and the slopes
  `decaySlope`, `axisSlope`, `holderSlope` (family: the ten weights of `E₄`).
* `weightTransportBound_decayWeight_le`, `weightTransportBound_growWeight_le` and
  `weightTransportBound_axisWeight_le`: the bound of the transport for the decaying, growing and
  axis weights (family: seven weights).

## Relations

The decaying and growing weights are sums of power terms by `decayWeight_eq_axialPowerSum` and
`growWeight_eq_axialPowerSum` (`Stability/WeightPowerSums.lean`). The damping coefficient is
`FrozenProfile.dampingCoefficient` (`Interfaces/Certificates.lean`), the transport bound is
`weightTransportBound` (`Interfaces/ForcingBounds.lean`), and the degrees and slopes are defined
in `Interfaces/FarFieldCertificates.lean`. The bounds of the derivatives of a sum of power terms
are `PDE.Analysis.fderiv_axialPowerSum_apply_self_le`,
`PDE.Analysis.abs_mul_partialDeriv_axialPowerSum_le` and
`PDE.Analysis.norm_mul_abs_partialDeriv_axialPowerSum_le` of PDEAtlas. Each statement for a
weight of `E₄` is a corollary of the general statement.

`Stability/FarFieldInequalities.lean` uses the bounds for the decaying, growing and axis weights
in the one-point inequalities beyond the box, `Stability/HolderFarPairs.lean` uses the bound for
the Hölder weights, and `Stability/FarFieldRatios.lean` uses `axisWeight_eq_axialPowerSum`.

## What stays open

The sizes of `ū^N₁/x₁`, `v̄^N/|x|` and `ū^N_x` are not bounded in this module: they stay on the
right sides, and the far-field certificates bound them (`FarFieldCertificates`, a hypothesis of
the bundle). The sign `c̄_l ≥ 0` is a hypothesis. The limit of the logarithmic derivative along a
ray is not proved here.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Appendix C.1 and Supplementary
  material I, Sections 8.3.1 and 8.6, (8.28)-(8.31), (8.56), (8.57)-(8.58).
-/

@[expose] public noncomputable section

open PDE (fderiv_apply_eq_sum_partialDeriv_mul)

namespace Boussinesq.BoundaryBlowup

open PDE.Analysis

set_option linter.missingDocs true

/-! ### The radial and axis weights as sums of power terms -/

/-- The Hölder weight `ψᵢ` of (C.1a) as a sum of radial powers. -/
theorem holderWeight_eq_axialPowerSum (i : Fin 3) :
    holderWeight i = axialPowerSum 0 (fun k ↦ (holderWeightCoeff i k : ℝ)) (fun _ ↦ 0)
      (fun k ↦ (holderWeightExponent i k : ℝ)) := by
  funext x
  simp [holderWeight, axialPowerSum, axialPower]

/-- The axis weight `φ₄ = ψ₁ |x₁|^{-1/2}` of (5.25) as a sum of axial-radial powers. -/
theorem axisWeight_eq_axialPowerSum :
    axisWeight = axialPowerSum 0 (fun k ↦ (holderWeightCoeff 0 k : ℝ)) (fun _ ↦ -(1 / 2))
      (fun k ↦ (holderWeightExponent 0 k : ℝ)) := by
  funext x
  simp only [axisWeight, holderWeight, axialPowerSum, axialPower, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### The damping of a sum of powers -/

namespace FrozenProfile

variable (P : FrozenProfile)

variable {P}

/-- The local part `(c̄_ω^N, 2 c̄_ω^N - ū^N_x, 2 c̄_ω^N + ū^N_x)ᵢ` of the damping is at most
`cᵢ c̄_ω^N + [i ≠ 1] |ū^N_x|`. -/
theorem localDamping_le (i : Fin 3) (x : ℝ^2) :
    ![P.numericalVorticityRate,
      2 * P.numericalVorticityRate - P.numericalVelocityDeriv 0 0 x,
      2 * P.numericalVorticityRate + P.numericalVelocityDeriv 0 0 x] i ≤
      ![1, 2, 2] i * P.numericalVorticityRate +
        (if i = 0 then 0 else |P.numericalVelocityDeriv 0 0 x|) := by
  fin_cases i
  · simp
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, one_ne_zero, ↓reduceIte]
    linarith [neg_abs_le (P.numericalVelocityDeriv 0 0 x)]
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Fin.reduceEq, ↓reduceIte]
    linarith [le_abs_self (P.numericalVelocityDeriv 0 0 x)]

/-- **The damping of a sum of powers at every point**, Supplement I (8.57)-(8.58): for a weight
`w = ∑ c_k |x₁|^{a_k} |x|^{b_k}` with nonnegative coefficients (one positive), degrees at most
`d`, and `|a_k| + |b_k| ≤ M₀`, `|b_k| ≤ M₁` for the nonzero terms, and `c̄_l ≥ 0`, at every point
of the quadrant
`d^num_{i,L}(w) ≤ c̄_l d + cᵢ c̄_ω^N + |ū^N₁/x₁| M₀ + (|v̄^N|/|x|) M₁ + [i ≠ 1] |ū^N_x|`. It
replaces a table of the damping where no table is given: the right side needs only the size of
the profile velocity. Proof: the transport field is `c̄_l x + ū^N`; Euler's identity bounds the
radial part by `c̄_l d`, the slope bounds of the power terms bound the part with `ū^N`, and
`localDamping_le` bounds the local part. -/
theorem dampingCoefficient_le_of_axialPowerSum (hl : 0 ≤ P.spatialRate) {ι : Type*}
    [Fintype ι] {c a b : ι → ℝ} {k₀ : ι} (hc : ∀ k, 0 ≤ c k) (hk₀ : 0 < c k₀) {d M₀ M₁ : ℝ}
    (hd : ∀ k, c k ≠ 0 → a k + b k ≤ d) (hM₀ : ∀ k, c k ≠ 0 → |a k| + |b k| ≤ M₀)
    (hM₁ : ∀ k, c k ≠ 0 → |b k| ≤ M₁) (i : Fin 3) {x : ℝ^2} (hx : x ∈ quadrant) :
    P.dampingCoefficient i (axialPowerSum 0 c a b) x ≤
      P.limitDamping i d + |P.numericalVelocity x 0 / x 0| * M₀ +
        |P.numericalVelocity x 1| / ‖x‖ * M₁ +
        (if i = 0 then 0 else |P.numericalVelocityDeriv 0 0 x|) := by
  set w := axialPowerSum (0 : Fin 2) c a b
  have h0 : x 0 ≠ 0 := hx.1.ne'
  have hn : 0 < ‖x‖ := norm_pos_iff.2 fun h ↦ h0 (by simp [h])
  have hw : 0 < w x := axialPowerSum_pos 0 hc hk₀ h0
  have hE := fderiv_axialPowerSum_apply_self_le (0 : Fin 2) hc hd h0
  have hS₀ := abs_mul_partialDeriv_axialPowerSum_le (0 : Fin 2) 0 hc
    (M := M₀) (fun k hk ↦ by simpa using hM₀ k hk) h0
  have hS₁ := norm_mul_abs_partialDeriv_axialPowerSum_le (0 : Fin 2) (i := 1) (a := a)
    (by decide) hc hM₁ h0
  set u := P.numericalVelocity x
  -- the transport by `ū^N`
  have hu : |fderiv ℝ w x u| ≤ (|u 0 / x 0| * M₀ + |u 1| / ‖x‖ * M₁) * w x := by
    rw [fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two]
    have e₀ : (∂[(0 : Fin 2)] w) x * u 0 = (x 0 * (∂[(0 : Fin 2)] w) x) * (u 0 / x 0) := by
      field_simp
    have e₁ : |(∂[(1 : Fin 2)] w) x * u 1| = (‖x‖ * |(∂[(1 : Fin 2)] w) x|) * (|u 1| / ‖x‖) := by
      rw [abs_mul]; field_simp
    refine (abs_add_le _ _).trans ?_
    rw [e₀, e₁, abs_mul]
    nlinarith [abs_nonneg (u 0 / x 0), div_nonneg (abs_nonneg (u 1)) hn.le,
      mul_le_mul_of_nonneg_right hS₀ (abs_nonneg (u 0 / x 0)),
      mul_le_mul_of_nonneg_right hS₁ (div_nonneg (abs_nonneg (u 1)) hn.le)]
  have hadv : PDE.advectiveDerivative P.numericalTransport w x =
      P.spatialRate * fderiv ℝ w x x + fderiv ℝ w x u := by
    simp only [PDE.advectiveDerivative, numericalTransport, map_add, map_smul, smul_eq_mul, u]
  have hmain : PDE.advectiveDerivative P.numericalTransport w x / w x ≤
      P.spatialRate * d + (|u 0 / x 0| * M₀ + |u 1| / ‖x‖ * M₁) := by
    rw [div_le_iff₀ hw, hadv]
    have h1 := mul_le_mul_of_nonneg_left hE hl
    have h2 := (le_abs_self (fderiv ℝ w x u)).trans hu
    nlinarith
  have hloc := localDamping_le (P := P) i x
  unfold dampingCoefficient limitDamping
  linarith

/-- **The transport of a weight by a velocity**, Part I (5.114): for `r ≥ 0`,
`𝓣_wg(U, w) = r₁ |x₁ ∂₁w/w| + r₂ |x₂ ∂₂w/w| ≤ r₁ M₀ + r₂ M₁` with the slope bounds of the
terms of `w`. The far-field forms of the nonlinear bounds use it for the transport of the
weights by the perturbation velocity. Proof: `|x_j ∂_j w| ≤ M w` for a sum of power terms whose
exponents are bounded by `M` (`abs_mul_partialDeriv_axialPowerSum_le` of PDEAtlas). -/
theorem weightTransportBound_le_of_axialPowerSum {ι : Type*} [Fintype ι] {c a b : ι → ℝ}
    {k₀ : ι} (hc : ∀ k, 0 ≤ c k) (hk₀ : 0 < c k₀) {M₀ M₁ : ℝ}
    (hM₀ : ∀ k, c k ≠ 0 → |a k| + |b k| ≤ M₀) (hM₁ : ∀ k, c k ≠ 0 → |b k| ≤ M₁)
    {r : Fin 2 → ℝ} (hr : ∀ j, 0 ≤ r j) {x : ℝ^2} (hx : x ∈ quadrant) :
    weightTransportBound r (axialPowerSum 0 c a b) x ≤ r 0 * M₀ + r 1 * M₁ := by
  have h0 : x 0 ≠ 0 := hx.1.ne'
  have hw : 0 < axialPowerSum 0 c a b x := axialPowerSum_pos 0 hc hk₀ h0
  have hS₀ := abs_mul_partialDeriv_axialPowerSum_le (0 : Fin 2) 0 hc
    (M := M₀) (fun k hk ↦ by simpa using hM₀ k hk) h0
  have hS₁ := abs_mul_partialDeriv_axialPowerSum_le (0 : Fin 2) 1 hc (a := a)
    (M := M₁) (fun k hk ↦ by simpa using hM₁ k hk) h0
  unfold weightTransportBound
  rw [abs_div, abs_div, abs_of_pos hw]
  have e₀ := (div_le_iff₀ hw).2 hS₀
  have e₁ := (div_le_iff₀ hw).2 hS₁
  nlinarith [mul_le_mul_of_nonneg_left e₀ (hr 0), mul_le_mul_of_nonneg_left e₁ (hr 1)]

end FrozenProfile

/-! ### The terms of the weights of `E₄` -/

/-- The terms of the decaying weights: nonnegative coefficients, and for the nonzero terms the
degree is at most `decayDegree i` and the slopes are at most `decaySlope i`. -/
private theorem decayTerm_spec (i : Fin 3) (k : Fin 5) :
    0 ≤ (decayCoeff i k : ℝ) ∧ ((decayCoeff i k : ℝ) ≠ 0 →
      decayAxialExponent k + (decayExponent i k : ℝ) ≤ decayDegree i ∧
      |decayAxialExponent k| + |(decayExponent i k : ℝ)| ≤ decaySlope i 0 ∧
      |(decayExponent i k : ℝ)| ≤ decaySlope i 1) := by
  fin_cases i <;> fin_cases k <;>
    norm_num [decayCoeff, decayAxialExponent, decayExponent, decayDegree, decaySlope,
      abs_of_nonneg, abs_of_nonpos]

/-- The two growing terms of `φ_{g,i}`: degree at most `growDegree i`, slopes below those of the
decaying weights. -/
private theorem growTerm_spec (i : Fin 3) (k : Fin 2) :
    ((growCoeff i k : ℝ) ≠ 0 → (growWeightExponent i k : ℝ) ≤ growDegree i ∧
      |(growWeightExponent i k : ℝ)| ≤ decaySlope i 1 ∧ decaySlope i 1 ≤ decaySlope i 0) := by
  fin_cases i <;> fin_cases k <;>
    norm_num [growCoeff, growWeightExponent, growExponent, growDegree, decaySlope,
      abs_of_nonneg]

private theorem decayDegree_le_growDegree (i : Fin 3) : decayDegree i ≤ growDegree i := by
  fin_cases i <;> norm_num [decayDegree, growDegree, growExponent]

/-- The terms of the growing weights. -/
private theorem growTermFull_spec (i : Fin 3) (k : Fin 5 ⊕ Fin 2) :
    (growTermCoeff i k ≠ 0 → growTermAxial k + growTermExponent i k ≤ growDegree i ∧
      |growTermAxial k| + |growTermExponent i k| ≤ decaySlope i 0 ∧
      |growTermExponent i k| ≤ decaySlope i 1) := by
  rcases k with k | k
  · intro hk
    obtain ⟨-, h⟩ := decayTerm_spec i k
    obtain ⟨h₁, h₂, h₃⟩ := h hk
    exact ⟨h₁.trans (decayDegree_le_growDegree i), h₂, h₃⟩
  · intro hk
    obtain ⟨h₁, h₂, h₃⟩ := growTerm_spec i k hk
    simp only [growTermAxial, growTermExponent, Sum.elim_inr, abs_zero, zero_add]
    exact ⟨h₁, h₂.trans h₃, h₂⟩

/-- The terms of the Hölder weights (radial): degree at most `holderDegree i`, slope at most
`holderSlope i`. -/
private theorem holderTerm_spec (i : Fin 3) (k : Fin 4) :
    0 ≤ (holderWeightCoeff i k : ℝ) ∧ ((holderWeightCoeff i k : ℝ) ≠ 0 →
      (holderWeightExponent i k : ℝ) ≤ holderDegree i ∧
      |(holderWeightExponent i k : ℝ)| ≤ holderSlope i) := by
  fin_cases i <;> fin_cases k <;>
    norm_num [holderWeightCoeff, holderWeightExponent, holderDegree, holderSlope,
      abs_of_nonneg, abs_of_nonpos]

/-- The terms of the axis weight `φ₄ = ψ₁ |x₁|^{-1/2}`. -/
private theorem axisTerm_spec (k : Fin 4) :
    ((holderWeightCoeff 0 k : ℝ) ≠ 0 → -(1 / 2) + (holderWeightExponent 0 k : ℝ) ≤ axisDegree ∧
      |(-(1 / 2) : ℝ)| + |(holderWeightExponent 0 k : ℝ)| ≤ axisSlope 0 ∧
      |(holderWeightExponent 0 k : ℝ)| ≤ axisSlope 1) := by
  fin_cases k <;>
    norm_num [holderWeightCoeff, holderWeightExponent, axisDegree, axisSlope, abs_of_nonneg,
      abs_of_nonpos]

private theorem decayCoeff_zero_pos (i : Fin 3) : 0 < (decayCoeff i 0 : ℝ) := by
  fin_cases i <;> norm_num [decayCoeff]

private theorem holderWeightCoeff_zero_pos (i : Fin 3) : 0 < (holderWeightCoeff i 0 : ℝ) := by
  fin_cases i <;> norm_num [holderWeightCoeff]

namespace FrozenProfile

variable {P : FrozenProfile}

/-- **The damping of the decaying weights at every point**: for `c̄_l ≥ 0`,
`d^num_{i,L}(φᵢ) ≤ c̄_l dᵢ + cᵢ c̄_ω^N + |ū^N₁/x₁| M₁ + (|v̄^N|/|x|) M₂ + [i ≠ 1] |ū^N_x|`,
`dᵢ = (-1/6, 1/7, 1/7)`. -/
theorem dampingCoefficient_decayWeight_le (hl : 0 ≤ P.spatialRate) (i : Fin 3) {x : ℝ^2}
    (hx : x ∈ quadrant) :
    P.dampingCoefficient i (decayWeight i) x ≤
      P.limitDamping i (decayDegree i) + |P.numericalVelocity x 0 / x 0| * decaySlope i 0 +
        |P.numericalVelocity x 1| / ‖x‖ * decaySlope i 1 +
        (if i = 0 then 0 else |P.numericalVelocityDeriv 0 0 x|) := by
  rw [decayWeight_eq_axialPowerSum]
  exact dampingCoefficient_le_of_axialPowerSum hl (k₀ := 0) (fun k ↦ (decayTerm_spec i k).1)
    (decayCoeff_zero_pos i) (fun k hk ↦ ((decayTerm_spec i k).2 hk).1)
    (fun k hk ↦ ((decayTerm_spec i k).2 hk).2.1) (fun k hk ↦ ((decayTerm_spec i k).2 hk).2.2) i hx

/-- **The damping of the growing weights at every point**: for `c̄_l ≥ 0`,
`d^num_{i,L}(φ_{g,i}) ≤ c̄_l dᵢ + cᵢ c̄_ω^N + |ū^N₁/x₁| M₁ + (|v̄^N|/|x|) M₂ + [i ≠ 1] |ū^N_x|`,
`dᵢ = (1/16, α_{g,n}, α_{g,n})`, with the slopes of the decaying weights. -/
theorem dampingCoefficient_growWeight_le (hl : 0 ≤ P.spatialRate) (i : Fin 3) {x : ℝ^2}
    (hx : x ∈ quadrant) :
    P.dampingCoefficient i (growWeight i) x ≤
      P.limitDamping i (growDegree i) + |P.numericalVelocity x 0 / x 0| * decaySlope i 0 +
        |P.numericalVelocity x 1| / ‖x‖ * decaySlope i 1 +
        (if i = 0 then 0 else |P.numericalVelocityDeriv 0 0 x|) := by
  rw [growWeight_eq_axialPowerSum]
  exact dampingCoefficient_le_of_axialPowerSum hl (k₀ := Sum.inl 0) (growTermCoeff_nonneg i)
    (by simpa [growTermCoeff] using decayCoeff_zero_pos i)
    (fun k hk ↦ (growTermFull_spec i k hk).1) (fun k hk ↦ (growTermFull_spec i k hk).2.1)
    (fun k hk ↦ (growTermFull_spec i k hk).2.2) i hx

/-- **The damping of the axis weight at every point**: for `c̄_l ≥ 0`,
`d^num_{1,L}(φ₄) ≤ -2 c̄_l/3 + c̄_ω^N + |ū^N₁/x₁| (5/2) + (|v̄^N|/|x|) 2`. -/
theorem dampingCoefficient_axisWeight_le (hl : 0 ≤ P.spatialRate) {x : ℝ^2}
    (hx : x ∈ quadrant) :
    P.dampingCoefficient 0 axisWeight x ≤
      P.limitDamping 0 axisDegree + |P.numericalVelocity x 0 / x 0| * axisSlope 0 +
        |P.numericalVelocity x 1| / ‖x‖ * axisSlope 1 := by
  rw [axisWeight_eq_axialPowerSum]
  have h := dampingCoefficient_le_of_axialPowerSum (P := P) hl (k₀ := 0)
    (c := fun k ↦ (holderWeightCoeff 0 k : ℝ)) (a := fun _ ↦ -(1 / 2))
    (b := fun k ↦ (holderWeightExponent 0 k : ℝ)) (d := axisDegree) (M₀ := axisSlope 0)
    (M₁ := axisSlope 1) (fun k ↦ (holderTerm_spec 0 k).1) (holderWeightCoeff_zero_pos 0)
    (fun k hk ↦ (axisTerm_spec k hk).1) (fun k hk ↦ (axisTerm_spec k hk).2.1)
    (fun k hk ↦ (axisTerm_spec k hk).2.2) 0 hx
  simpa using h

/-- **The damping of the Hölder weights at every point**: for `c̄_l ≥ 0`,
`d^num_{i,L}(ψᵢ) ≤ c̄_l dᵢ + cᵢ c̄_ω^N + (|ū^N₁/x₁| + |v̄^N|/|x|) M + [i ≠ 1] |ū^N_x|`,
`dᵢ = (-1/6, 1/6, 1/6)`, `M = (2, 5/2, 5/2)ᵢ`. -/
theorem dampingCoefficient_holderWeight_le (hl : 0 ≤ P.spatialRate) (i : Fin 3) {x : ℝ^2}
    (hx : x ∈ quadrant) :
    P.dampingCoefficient i (holderWeight i) x ≤
      P.limitDamping i (holderDegree i) + |P.numericalVelocity x 0 / x 0| * holderSlope i +
        |P.numericalVelocity x 1| / ‖x‖ * holderSlope i +
        (if i = 0 then 0 else |P.numericalVelocityDeriv 0 0 x|) := by
  rw [holderWeight_eq_axialPowerSum]
  exact dampingCoefficient_le_of_axialPowerSum hl (k₀ := 0) (fun k ↦ (holderTerm_spec i k).1)
    (holderWeightCoeff_zero_pos i) (fun k hk ↦ by simpa using ((holderTerm_spec i k).2 hk).1)
    (fun k hk ↦ by simpa using ((holderTerm_spec i k).2 hk).2)
    (fun k hk ↦ ((holderTerm_spec i k).2 hk).2) i hx

end FrozenProfile

/-! ### The transport of the weights -/

/-- `𝓣_wg(U, φᵢ) ≤ r₁ M₁ + r₂ M₂` with the slopes of the decaying weights, for `r ≥ 0`. -/
theorem weightTransportBound_decayWeight_le (i : Fin 3) {r : Fin 2 → ℝ} (hr : ∀ j, 0 ≤ r j)
    {x : ℝ^2} (hx : x ∈ quadrant) :
    weightTransportBound r (decayWeight i) x ≤ r 0 * decaySlope i 0 + r 1 * decaySlope i 1 := by
  rw [decayWeight_eq_axialPowerSum]
  exact FrozenProfile.weightTransportBound_le_of_axialPowerSum (k₀ := 0)
    (fun k ↦ (decayTerm_spec i k).1) (decayCoeff_zero_pos i)
    (fun k hk ↦ ((decayTerm_spec i k).2 hk).2.1) (fun k hk ↦ ((decayTerm_spec i k).2 hk).2.2)
    hr hx

/-- `𝓣_wg(U, φ_{g,i}) ≤ r₁ M₁ + r₂ M₂` with the slopes of the decaying weights, for `r ≥ 0`. -/
theorem weightTransportBound_growWeight_le (i : Fin 3) {r : Fin 2 → ℝ} (hr : ∀ j, 0 ≤ r j)
    {x : ℝ^2} (hx : x ∈ quadrant) :
    weightTransportBound r (growWeight i) x ≤ r 0 * decaySlope i 0 + r 1 * decaySlope i 1 := by
  rw [growWeight_eq_axialPowerSum]
  exact FrozenProfile.weightTransportBound_le_of_axialPowerSum (k₀ := Sum.inl 0)
    (growTermCoeff_nonneg i) (by simpa [growTermCoeff] using decayCoeff_zero_pos i)
    (fun k hk ↦ (growTermFull_spec i k hk).2.1) (fun k hk ↦ (growTermFull_spec i k hk).2.2) hr hx

/-- `𝓣_wg(U, φ₄) ≤ r₁ (5/2) + r₂ 2` for `r ≥ 0`. -/
theorem weightTransportBound_axisWeight_le {r : Fin 2 → ℝ} (hr : ∀ j, 0 ≤ r j) {x : ℝ^2}
    (hx : x ∈ quadrant) :
    weightTransportBound r axisWeight x ≤ r 0 * axisSlope 0 + r 1 * axisSlope 1 := by
  rw [axisWeight_eq_axialPowerSum]
  exact FrozenProfile.weightTransportBound_le_of_axialPowerSum (k₀ := 0)
    (fun k ↦ (holderTerm_spec 0 k).1) (holderWeightCoeff_zero_pos 0)
    (fun k hk ↦ (axisTerm_spec k hk).2.1) (fun k hk ↦ (axisTerm_spec k hk).2.2) hr hx

end Boussinesq.BoundaryBlowup
