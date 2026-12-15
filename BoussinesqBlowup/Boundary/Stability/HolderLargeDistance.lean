/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.HolderFarFieldCertificates
public import BoussinesqBlowup.Boundary.Stability.HolderEstimate
public import BoussinesqBlowup.Boundary.Stability.FarFieldInequalities
public import PDE.Analysis.Calculus.CoordinatePaths

/-!
# The two-point stability condition at large distance and in the far field

## Motivation

How does the two-point stability condition (D.16) follow, on pairs of points that are far apart,
from bounds at each of the two points alone? This module proves the properties of the gap weights
that make this possible, and (D.16) on the separated pairs (step 4 of the outline, the bootstrap;
question `bb-steps`).

## The idea

Chen and Hou, Supplementary material I, Sections 8.7-8.8, for the two-point stability condition
(D.16) of Part I, Appendix D.1. The Hölder components of the energy are the differences
`(J(x) - J(z)) gⱼ(x - z)` with `J = W₁ⱼ ψⱼ`. Three properties of the gap weights `gⱼ` carry the
argument.

* The gap weights are `(-1/2)`-homogeneous, so the dilation part of the transport gives the
  damping `-c̄_l/2` exactly (Supplement I (8.60)): `holderGapRate_smul_self`. Hence the gap rate
  `r` of the numerical transport `b^N = c̄_l x + ū^N` satisfies
  `r(h, b^N(x) - b^N(z)) ≤ -c̄_l/2 + κ(h, ū^N(x) - ū^N(z))`
  (`FrozenProfile.holderGapRate_numericalTransport_le`), where the modulus `κ` bounds the change
  of the rate when an increment is added to the velocity difference.
* The modulus is of order `1/|h|`: `|h| κⱼ(h, e) ≤ K₁ |e₁| + K₂ |e₂|`
  (`holderGapRateModulus_mul_norm_le`). With a Lipschitz bound `Λ` of `ū^N` on the pairs
  considered, the gap rate is at most `-c̄_l/2 + (K₁ + K₂) Λ`. The separated-pair consumer
  uses the tighter common-direction charge `separatedGapPrice` with distinct component caps.
* The weight is of order `|h|^{-1/2}`: `gⱼ(h) |h|^{1/2} ≤ Gⱼ` with `Gⱼ = gⱼ(0, 1)`
  (`holderGap_mul_sqrt_norm_le`). At distance at least `ρ` a difference
  `|F(x) - F(z)| gⱼ(x - z)` is then at most `Gⱼ ρ^{-1/2} (|F(x)| + |F(z)|)`: the Hölder estimate
  follows from sup bounds at the two points and the triangle inequality.

So on distant pairs the forcing is bounded point by point. By its sup alternatives, the linear
two-point coefficient is at most `μ_{h,j} gⱼ(h) (S(x) + S(z) + (D(x) + D(z)) Q(p') E)` with the
per-point quantities `S = holderPointBound`, `D = holderDampingGap` and `Q = holderWeightRatio`,
where `p'` is the point other than the base point
(`FrozenProfile.linearHolderBound_le_pointBound`). The nonlinear forcing enters through a table of
the same form, `μ_{h,j} gⱼ(x - z) (N(x) + N(z)) + Θⱼ E_*` (`separatedNonlinearHolder`), with a
per-point table `N` of the weight transport and nonlinear terms and a number `Θⱼ` for the change
of the gap rate (Supplement I (8.66)).

A separated pair has distance at least `ρ` and one point in `[0, Y₂]²` (case (c) of Supplement I,
Section 8). Each of its points lies in the box `[0, Y]²`, where the per-point quantities have sup
bounds, or beyond it, where they have bounds after division by `|y|^{1/2}`. A point `y` beyond
the box has its partner in `[0, Y₂]²`, so `|y| ≤ Y/(Y - √2 Y₂) |x - z|` (Supplement I (8.67)), and
the factor `gⱼ(x - z)` absorbs `|y|^{1/2}`. Then (D.16) on all separated pairs follows from one
inequality at each base point of the box and one inequality between numbers for the base points
beyond the box.

## Main results

* `holderGapRate_smul_self`: `holderGapRate i h (c h) = -c/2` (all `h ≠ 0` and `c`, the three gap
  weights).
* `FrozenProfile.holderGapRate_numericalTransport_le`:
  `r(x - z, b^N(x) - b^N(z)) ≤ -c̄_l/2 + κ(x - z, ū^N(x) - ū^N(z))` (all profiles, all pairs of
  distinct points).
* `holderGapRateModulus_mul_norm_le`: `|h| κⱼ(h, e) ≤ K₁ |e₁| + K₂ |e₂|` with the constants
  `holderGapLipschitz` (all `h ≠ 0` and `e`). `holderGapRateModulus_le_of_lipschitz` is its
  corollary `κⱼ(h, e) ≤ (K₁ + K₂) Λ` when `|e_k| ≤ Λ |h|`.
* `anisotropicWeight_mul_sqrt_norm_le`: `g(h) |h|^{1/2} ≤ g(0, 1)` for the weight with parameters
  `q` (all positive `q` with `√q₁ + q₃ ≤ 1 + q₃ √q₂`, all `h`). `holderGap_mul_sqrt_norm_le` is
  the case of the three gap weights, `gⱼ(h) |h|^{1/2} ≤ Gⱼ` (all `h`), and
  `holderGap_le_div_sqrt` is its form `gⱼ(h) ≤ Gⱼ / |h|^{1/2}`.
* `FrozenProfile.linearHolderBound_le_pointBound`: the linear two-point coefficient is at most
  `μ_{h,j} gⱼ(x - z) (S(x) + S(z) + (D(x) + D(z)) Q(p') E)` (all profiles, velocity approximations
  and budgets, all pairs of the quadrant, `E ≥ 0`).
* `norm_le_farFactor_mul`: `|q| ≤ Y/(Y - √2 Y₂) |p - q|` for `p ∈ [0, Y₂]²` and `q ∉ [0, Y]²`,
  Supplement I (8.67) (all `√2 Y₂ < Y`).
* `FrozenProfile.holderDampingCoefficient_le_of_lipschitz`: the two-point damping is at most
  `d^num(p) - c̄_l/2 + (K₁ + K₂) Λ` on a pair where `Λ` is a Lipschitz bound of `ū^N` (all
  profiles, base points and such pairs).
* `SeparatedPairCertificates.of_component_secants` (all): upper-principal comparisons and
  componentwise secants suffice for the first-base margin on the ordered separated pairs.
* `SeparatedEndpointTables.upperPrincipal_le` (all): the four optional endpoint comparisons
  pay the upper principal at either base; `toSeparatedPairCertificates` selects the first.

## Relations

The gap rate `FrozenProfile.holderGapRate`, its modulus `holderGapRateModulus` and the two-point
damping `FrozenProfile.holderDampingCoefficient` are defined in `Interfaces/Certificates.lean`,
the weight `anisotropicWeight` in `Analysis/AnisotropicWeight.lean`, and the linear coefficient
`FrozenProfile.linearHolderBound` in `Interfaces/HolderBounds.lean`. The per-point quantities, the
constants `holderGapBound` and `holderGapLipschitz`, the table `separatedNonlinearHolder` and the
hypothesis `SeparatedPairCertificates` are defined in
`Interfaces/HolderFarFieldCertificates.lean`. The proofs use `abs_holderGapRate_add_sub_le`
(`Analysis/HolderGapRate.lean`) and `PDE.Analysis.norm_le_div_sub_mul_norm_sub` of PDEAtlas.

Later modules use these results as follows. `Stability/HolderFarPairs.lean` proves
`FarPairCertificates.holder_le`, (D.16) on pairs outside `[0, Y₂]²` (case (b)), from
`FrozenProfile.holderGapRate_numericalTransport_le` and `holderGapRateModulus_mul_norm_le`.
`inequalityCertificates_glue` (`Stability/FarFieldGlue.lean`) uses
`SeparatedPairCertificates.holder` and the H1 damping floor on the
separated pairs, and the region lemmas `boxRegion_mono`, `mem_boxRegion_or_mem_farRegion` and
`not_mem_boxRegion_of_mem_farRegion` of this module; it gives `Certificates.inequality`, which the
bootstrap uses. For 3D Euler, `EulerBlowup/Boundary/Stability/ComponentBounds.lean`,
`EulerBlowup/Boundary/Stability/TwoPointBounds.lean`,
`EulerBlowup/Boundary/Stability/FarXiLinear.lean` and five more modules of that folder use
`holderGap_mul_sqrt_norm_le` to pass from a bound of order `|x - z|^{1/2}` of a difference to the
weighted Hölder seminorm; the third of them also uses `holderGap_le_div_sqrt`, and
`EulerBlowup/Boundary/Stability/VelocityDifference.lean` uses
`holderGapRateModulus_le_of_lipschitz`. The other results are used only in this module.

## What stays open

The hypothesis `SeparatedPairCertificates` is not proved here; in the bundle it is the field
`NumericalBounds.separatedPair`, with `Y = B.boxEdge` and `Y₂ = B.innerEdge`. Its numbers and
tables are not computed: the sup bounds of the per-point quantities on the box and beyond it, the
condition at every base point of the box, and the scalar condition for the base points beyond the
box. These endpoint comparisons and the secant estimate (8.68) are an optional constructor,
not separate inputs to the rate test. The actual nominal damping and the two forcing costs
must satisfy one margin at the same ordered pair.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Appendix D.1, (D.12)-(D.16), and
  Supplementary material I, Sections 8.6.1, 8.7 and 8.8, (8.60), (8.63)-(8.69).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE.Analysis

set_option linter.missingDocs true

/-! ### The gap rate of the dilation -/

/-- **The dilation damps the gap weights at the rate one half**: for `h ≠ 0` and every `c`,
`holderGapRate i h (c h) = -c/2`, since `gᵢ` is `(-1/2)`-homogeneous; on the gap axes both the
coordinate of `h` and that of `c h` vanish. With `c = c̄_l` this is the damping `-c̄_l/2` that the
dilation part `c̄_l x` of the transport contributes to every two-point damping. Proof: along
`h' = c h` the right derivative of `|hⱼ|` is `c |hⱼ|`, and the denominator of `gᵢ` is homogeneous
of degree `1/2` in `(|h₁|, |h₂|)`, so Euler's identity gives the rate. -/
theorem holderGapRate_smul_self (i : Fin 3) {h : ℝ^2} (hh : h ≠ 0) (c : ℝ) :
    FrozenProfile.holderGapRate i h (c • h) = -(c / 2) := by
  have hq₁ := holderGapCoeff_pos i 0
  have hq₂ := holderGapCoeff_pos i 1
  have hq₃ := holderGapCoeff_pos i 2
  -- along `h' = c h` the right derivative of `|hⱼ|` is `c |hⱼ|`, also where `hⱼ = 0`
  have hr : ∀ j : Fin 2, (if h j = 0 then |(c • h) j| else if 0 < h j then (c • h) j
      else -(c • h) j) = c * |h j| := by
    intro j
    simp only [PiLp.smul_apply, smul_eq_mul]
    split_ifs with h0 hp
    · simp [h0]
    · rw [abs_of_pos hp]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hp) h0)]; ring
  set a := |h 0|
  set b := |h 1|
  have hA : 0 < a + (holderGapCoeff i 0 : ℝ) * b := (holderGap_radicands_pos i hh).1
  have hB : 0 < b + (holderGapCoeff i 1 : ℝ) * a := (holderGap_radicands_pos i hh).2
  have hs₁ := Real.sqrt_pos.2 hA
  have hs₂ := Real.sqrt_pos.2 hB
  have e₁ := Real.sq_sqrt hA.le
  have e₂ := Real.sq_sqrt hB.le
  unfold FrozenProfile.holderGapRate
  simp only [hr]
  set s₁ := √(a + (holderGapCoeff i 0 : ℝ) * b)
  set s₂ := √(b + (holderGapCoeff i 1 : ℝ) * a)
  set q₁ := (holderGapCoeff i 0 : ℝ)
  set q₂ := (holderGapCoeff i 1 : ℝ)
  set q₃ := (holderGapCoeff i 2 : ℝ)
  have hden : 0 < s₁ + q₃ * s₂ := by positivity
  -- Euler's identity: the numerator of the rate is `(c/2) (s₁ + q₃ s₂)`
  have hnum : (1 / (2 * s₁) + q₃ * q₂ / (2 * s₂)) * (c * a) +
      (q₁ / (2 * s₁) + q₃ / (2 * s₂)) * (c * b) = c / 2 * (s₁ + q₃ * s₂) := by
    field_simp
    linear_combination (-(c * s₂)) * e₁ + (-(c * q₃ * s₁)) * e₂
  rw [hnum, div_neg, mul_div_assoc, div_self hden.ne', mul_one]

/-- **The gap rate of the numerical transport**, Supplement I (8.60), (8.69): for `x ≠ z`,
`r(x - z, b^N(x) - b^N(z)) ≤ -c̄_l/2 + κ(x - z, ū^N(x) - ū^N(z))`, `b^N = c̄_l x + ū^N`. It
separates the gap part of the two-point damping into the rate of the dilation and a term that a
Lipschitz bound of the profile velocity controls; the bounds of the damping on far pairs and on
separated pairs start from it. Proof: `b^N(x) - b^N(z) = c̄_l (x - z) + (ū^N(x) - ū^N(z))`; the
rate of the first part is `-c̄_l/2` (`holderGapRate_smul_self`), and adding the second part changes
the rate by at most `κ` (`abs_holderGapRate_add_sub_le`). -/
theorem FrozenProfile.holderGapRate_numericalTransport_le (P : FrozenProfile) (i : Fin 3)
    {x z : ℝ^2} (hxz : x ≠ z) :
    FrozenProfile.holderGapRate i (x - z) (P.numericalTransport x - P.numericalTransport z) ≤
      -(P.spatialRate / 2) +
        holderGapRateModulus i (x - z) (P.numericalVelocity x - P.numericalVelocity z) := by
  have he : P.numericalTransport x - P.numericalTransport z =
      P.spatialRate • (x - z) + (P.numericalVelocity x - P.numericalVelocity z) := by
    simp only [FrozenProfile.numericalTransport, smul_sub]
    abel
  rw [he]
  have h := abs_holderGapRate_add_sub_le i (x - z) (P.spatialRate • (x - z))
    (P.numericalVelocity x - P.numericalVelocity z)
  rw [holderGapRate_smul_self i (sub_ne_zero.2 hxz)] at h
  set r := FrozenProfile.holderGapRate i (x - z)
    (P.spatialRate • (x - z) + (P.numericalVelocity x - P.numericalVelocity z))
  linarith [le_abs_self (r - -(P.spatialRate / 2))]

/-! ### The modulus of the gap rate and the size of the gap weights -/

/-- The modulus of the gap rate for general parameters `q₂ ≤ q₁ ≤ 1`, `q₃ > 0`, and a lower bound
`σ ≤ √q₂`: `|h| κ(h, e) ≤ (1/(2(q₁ + q₃σ)) + 1/2) |e₁| + (1/2 + q₃/(2σ)) |e₂|`. -/
private theorem modulus_mul_norm_le {q₁ q₂ q₃ σ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hq₃ : 0 < q₃)
    (h₂₁ : q₂ ≤ q₁) (h₁ : q₁ ≤ 1) (hσ : 0 < σ) (hσ₂ : σ ≤ √q₂) {h : ℝ^2} (hh : h ≠ 0)
    (e : ℝ^2) :
    ((1 / (2 * √(|h 0| + q₁ * |h 1|)) + q₃ * q₂ / (2 * √(|h 1| + q₂ * |h 0|))) * |e 0| +
        (q₁ / (2 * √(|h 0| + q₁ * |h 1|)) + q₃ / (2 * √(|h 1| + q₂ * |h 0|))) * |e 1|) /
      (√(|h 0| + q₁ * |h 1|) + q₃ * √(|h 1| + q₂ * |h 0|)) * ‖h‖ ≤
      (1 / (2 * (q₁ + q₃ * σ)) + 1 / 2) * |e 0| + (1 / 2 + q₃ / (2 * σ)) * |e 1| := by
  set a := |h 0|
  set b := |h 1|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hn : 0 < ‖h‖ := norm_pos_iff.2 hh
  have hnab : ‖h‖ ≤ a + b := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
    simp only [Real.norm_eq_abs]
    have e := add_sq a b
    have := mul_nonneg ha hb
    linarith
  have hn2 : ‖h‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    simp [a, b, sq_abs]
  -- `s₁² ≥ q₁ |h|` and `s₂² ≥ q₂ |h|`, from `|h| ≤ a + b` and `q₂ ≤ q₁ ≤ 1`
  have hA : q₁ * ‖h‖ ≤ a + q₁ * b := by
    have := mul_le_mul_of_nonneg_left hnab hq₁.le
    have := mul_le_of_le_one_left ha h₁
    linarith
  have hB : q₂ * ‖h‖ ≤ b + q₂ * a := by
    have := mul_le_mul_of_nonneg_left hnab hq₂.le
    have := mul_le_of_le_one_left hb (h₂₁.trans h₁)
    linarith
  have hApos : 0 < a + q₁ * b := lt_of_lt_of_le (by positivity) hA
  have hBpos : 0 < b + q₂ * a := lt_of_lt_of_le (by positivity) hB
  set s₁ := √(a + q₁ * b)
  set s₂ := √(b + q₂ * a)
  have hs₁ : 0 < s₁ := Real.sqrt_pos.2 hApos
  have hs₂ : 0 < s₂ := Real.sqrt_pos.2 hBpos
  have e₁ : s₁ ^ 2 = a + q₁ * b := Real.sq_sqrt hApos.le
  have e₂ : s₂ ^ 2 = b + q₂ * a := Real.sq_sqrt hBpos.le
  -- `s₁ s₂ ≥ √q₂ |h| ≥ σ |h|`
  have hprod : σ * ‖h‖ ≤ s₁ * s₂ := by
    have hsq : (σ * ‖h‖) ^ 2 ≤ (s₁ * s₂) ^ 2 := by
      have hσsq : σ ^ 2 ≤ q₂ := by
        have := mul_le_mul hσ₂ hσ₂ hσ.le (Real.sqrt_nonneg _)
        rwa [Real.mul_self_sqrt hq₂.le, ← sq] at this
      rw [mul_pow, mul_pow, e₁, e₂, hn2]
      have : q₂ * (a ^ 2 + b ^ 2) ≤ (a + q₁ * b) * (b + q₂ * a) := by
        have hab := mul_nonneg ha hb
        have hb2 := mul_le_mul_of_nonneg_right h₂₁ (sq_nonneg b)
        have h3 : 0 ≤ q₁ * q₂ * (a * b) := by positivity
        have e : (a + q₁ * b) * (b + q₂ * a) = a * b + q₂ * a ^ 2 + q₁ * b ^ 2 +
            q₁ * q₂ * (a * b) := by ring
        linarith
      linarith [mul_le_mul_of_nonneg_right hσsq (by positivity : 0 ≤ a ^ 2 + b ^ 2)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hsq
  set D := s₁ + q₃ * s₂
  have hD : 0 < D := by positivity
  -- the left side has four coefficients, each a multiple of `|h|/(s₁ D)` or of `|h|/(s₂ D)`
  have hsplit : ((1 / (2 * s₁) + q₃ * q₂ / (2 * s₂)) * |e 0| +
        (q₁ / (2 * s₁) + q₃ / (2 * s₂)) * |e 1|) / D * ‖h‖ =
      (‖h‖ / (2 * s₁ * D) + q₃ * q₂ * ‖h‖ / (2 * s₂ * D)) * |e 0| +
        (q₁ * ‖h‖ / (2 * s₁ * D) + q₃ * ‖h‖ / (2 * s₂ * D)) * |e 1| := by
    field_simp
  have hs₁D : s₁ * D = s₁ ^ 2 + q₃ * (s₁ * s₂) := by ring
  have hs₂D : s₂ * D = s₁ * s₂ + q₃ * s₂ ^ 2 := by ring
  have hp₁ : 0 ≤ q₃ * (s₁ * s₂) := by positivity
  have hp₂ : 0 ≤ s₁ * s₂ := by positivity
  have k₁ : 2 * s₁ * D = 2 * (s₁ ^ 2 + q₃ * (s₁ * s₂)) := by rw [mul_assoc, hs₁D]
  have k₂ : 2 * s₂ * D = 2 * (s₁ * s₂ + q₃ * s₂ ^ 2) := by rw [mul_assoc, hs₂D]
  -- each coefficient is bounded with `s₁² ≥ q₁ |h|`, `s₂² ≥ q₂ |h|` and `s₁ s₂ ≥ σ |h|`
  have t₁ : ‖h‖ / (2 * s₁ * D) ≤ 1 / (2 * (q₁ + q₃ * σ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), k₁]
    have := mul_le_mul_of_nonneg_left hprod hq₃.le
    linarith
  have t₂ : q₃ * q₂ * ‖h‖ / (2 * s₂ * D) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), k₂]
    have := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ q₃)
    have e₂' : q₃ * s₂ ^ 2 = q₃ * (b + q₂ * a) := by rw [e₂]
    linarith
  have t₃ : q₁ * ‖h‖ / (2 * s₁ * D) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), k₁]
    linarith
  have t₄ : q₃ * ‖h‖ / (2 * s₂ * D) ≤ q₃ / (2 * σ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), k₂]
    have := mul_le_mul_of_nonneg_left hprod hq₃.le
    have : 0 ≤ q₃ * (q₃ * s₂ ^ 2) := by positivity
    linarith
  rw [hsplit]
  exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add t₁ t₂) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (add_le_add t₃ t₄) (abs_nonneg _))

/-- **The modulus of the gap rate is of order `1/|h|`**: for `h ≠ 0`,
`|h| κᵢ(h, e) ≤ K₁ |e₁| + K₂ |e₂|` with `(K₁, K₂) = (4.4, 1.75)` for `g₁` and `(3.9, 2.5)` for
`g₂ = g₃` (`holderGapLipschitz`). So a Lipschitz bound of a velocity difference bounds the change
of the gap rate by a number, at every distance. Proof: the bound for general parameters
`q₂ ≤ q₁ ≤ 1` with a lower bound `σ ≤ √q₂`, applied with `σ = 1/10` for `g₁` and
`σ = 707/10000` for `g₂ = g₃`; the constants `K` are upper bounds of the resulting ones. -/
theorem holderGapRateModulus_mul_norm_le (i : Fin 3) {h : ℝ^2} (hh : h ≠ 0) (e : ℝ^2) :
    holderGapRateModulus i h e * ‖h‖ ≤
      holderGapLipschitz i 0 * |e 0| + holderGapLipschitz i 1 * |e 1| := by
  have hσ₁ : (1 / 10 : ℝ) ≤ √(1 / 100) := Real.le_sqrt_of_sq_le (by norm_num)
  have hσ₂ : (707 / 10000 : ℝ) ≤ √(5 / 1000) := Real.le_sqrt_of_sq_le (by norm_num)
  have h0 := abs_nonneg (e 0)
  have h1 := abs_nonneg (e 1)
  fin_cases i
  · have h := modulus_mul_norm_le (q₁ := 12 / 100) (q₂ := 1 / 100) (q₃ := 25 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hσ₁ hh e
    simp only [holderGapRateModulus, holderGapLipschitz, holderGapCoeff, Fin.zero_eta,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    push_cast
    refine h.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ h0)
      (mul_le_mul_of_nonneg_right ?_ h1)) <;> norm_num
  · have h := modulus_mul_norm_le (q₁ := 14 / 100) (q₂ := 5 / 1000) (q₃ := 27 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hσ₂ hh e
    simp only [holderGapRateModulus, holderGapLipschitz, holderGapCoeff, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    push_cast
    refine h.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ h0)
      (mul_le_mul_of_nonneg_right ?_ h1)) <;> norm_num
  · have h := modulus_mul_norm_le (q₁ := 14 / 100) (q₂ := 5 / 1000) (q₃ := 27 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hσ₂ hh e
    simp only [holderGapRateModulus, holderGapLipschitz, holderGapCoeff, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    push_cast
    refine h.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ h0)
      (mul_le_mul_of_nonneg_right ?_ h1)) <;> norm_num

/-- **The size of the anisotropic weights**: for `0 < q` and `√q₁ + q₃ ≤ 1 + q₃ √q₂`,
`g(h) |h|^{1/2} ≤ g(0, 1)`: the supremum over directions is attained on the vertical axis. This is
the general form of `holderGap_mul_sqrt_norm_le`. Proof: by `1/2`-homogeneity it suffices to
compare on the chord `|h₁| + |h₂| = 1`, where the denominator of `g` is concave in the position
and so at least its value at an end; the condition on `q` says that the smaller end value is the
one on the vertical axis. -/
theorem anisotropicWeight_mul_sqrt_norm_le {q : Fin 3 → ℝ} (hq : ∀ k, 0 < q k)
    (hq₂ : √(q 0) + q 2 ≤ 1 + q 2 * √(q 1)) (h : ℝ^2) :
    anisotropicWeight q h * √‖h‖ ≤ anisotropicWeight q (EuclideanSpace.single 1 1) := by
  rw [anisotropicWeight_single_one]
  have hq0 := hq 0
  have hq1 := hq 1
  have hq2 := hq 2
  set a := |h 0|
  set b := |h 1|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hN : 0 ≤ 1 + q 2 * √(q 1) := by positivity
  have hc : 0 < √(q 0) + q 2 := by positivity
  rcases eq_or_ne h 0 with rfl | hh
  · simp only [norm_zero, Real.sqrt_zero, mul_zero]
    positivity
  have hn : ‖h‖ ≤ a + b := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
    simp only [Real.norm_eq_abs]
    have e := add_sq a b
    have := mul_nonneg ha hb
    linarith
  have hnpos : 0 < ‖h‖ := norm_pos_iff.2 hh
  have hs : 0 < a + b := hnpos.trans_le hn
  have hss : 0 < √(a + b) := Real.sqrt_pos.2 hs
  set u := √(a + q 0 * b)
  set w := √(b + q 1 * a)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have e₀ := Real.sq_sqrt hq0.le
  have e₁ := Real.sq_sqrt hq1.le
  have eu : u ^ 2 = a + q 0 * b := Real.sq_sqrt (by positivity)
  have ew : w ^ 2 = b + q 1 * a := Real.sq_sqrt (by positivity)
  have es : √(a + b) ^ 2 = a + b := Real.sq_sqrt hs.le
  -- the concavity on the chord, in homogeneous form
  have k₀ : a + b * √(q 0) ≤ u * √(a + b) := by
    have hsq : (a + b * √(q 0)) ^ 2 ≤ (u * √(a + b)) ^ 2 := by
      rw [mul_pow, eu, es]
      have h0 : 0 ≤ a * b * (1 - √(q 0)) ^ 2 := by positivity
      have i₁ : (a + b * √(q 0)) ^ 2 = a ^ 2 + 2 * (a * b * √(q 0)) + b ^ 2 * √(q 0) ^ 2 := by
        ring
      have i₂ : a * b * (1 - √(q 0)) ^ 2 = a * b - 2 * (a * b * √(q 0)) +
          a * b * √(q 0) ^ 2 := by ring
      rw [e₀] at i₁ i₂
      have i₃ : (a + q 0 * b) * (a + b) = a ^ 2 + a * b + q 0 * (a * b) + q 0 * b ^ 2 := by ring
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hsq
  have k₁ : b + a * √(q 1) ≤ w * √(a + b) := by
    have hsq : (b + a * √(q 1)) ^ 2 ≤ (w * √(a + b)) ^ 2 := by
      rw [mul_pow, ew, es]
      have h0 : 0 ≤ a * b * (1 - √(q 1)) ^ 2 := by positivity
      have i₁ : (b + a * √(q 1)) ^ 2 = b ^ 2 + 2 * (a * b * √(q 1)) + a ^ 2 * √(q 1) ^ 2 := by
        ring
      have i₂ : a * b * (1 - √(q 1)) ^ 2 = a * b - 2 * (a * b * √(q 1)) +
          a * b * √(q 1) ^ 2 := by ring
      rw [e₁] at i₁ i₂
      have i₃ : (b + q 1 * a) * (a + b) = b ^ 2 + a * b + q 1 * (a * b) + q 1 * a ^ 2 := by ring
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 hsq
  -- so the denominator `u + q₃ w` of `g` is at least `(√q₁ + q₃) (a + b)^{1/2}`
  have hD : (√(q 0) + q 2) * √(a + b) ≤ u + q 2 * w := by
    have h3 : (a + b) * (√(q 0) + q 2) ≤ (u + q 2 * w) * √(a + b) := by
      have := mul_le_mul_of_nonneg_left k₁ hq2.le
      have := mul_le_mul_of_nonneg_left hq₂ ha
      linarith
    have e : (a + b) * (√(q 0) + q 2) = ((√(q 0) + q 2) * √(a + b)) * √(a + b) := by
      rw [mul_assoc, ← sq, es]; ring
    rw [e] at h3
    exact le_of_mul_le_mul_right h3 hss
  -- and `|h| ≤ a + b`
  have hD' : (√(q 0) + q 2) * √‖h‖ ≤ u + q 2 * w :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) hc.le).trans hD
  have hDpos : 0 < u + q 2 * w := lt_of_lt_of_le (by positivity) hD'
  change (1 + q 2 * √(q 1)) / (u + q 2 * w) * √‖h‖ ≤ (1 + q 2 * √(q 1)) / (√(q 0) + q 2)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hDpos hc]
  linarith [mul_le_mul_of_nonneg_left hD' hN]

/-- **The size of the gap weights**: `gⱼ(h) |h|^{1/2} ≤ Gⱼ = gⱼ(0, 1)` for every `h`, where
`gⱼ(0, 1) = (1 + q₃ √q₂)/(√q₁ + q₃)` for the parameters `q` of `gⱼ`. It turns a bound of order
`|x - z|^{1/2}` of a two-point difference into a bound of the weighted Hölder seminorm; the
separated pairs and the 3D Euler estimates use it. Proof: `anisotropicWeight_mul_sqrt_norm_le`,
whose condition holds for the three gap weights because `√q₁ ≤ 1 - q₃`. -/
theorem holderGap_mul_sqrt_norm_le (j : Fin 3) (h : ℝ^2) :
    holderGap j h * √‖h‖ ≤ holderGapBound j := by
  have hq : ∀ k, 0 < (holderGapCoeff j k : ℝ) := holderGapCoeff_pos j
  refine anisotropicWeight_mul_sqrt_norm_le hq ?_ h
  have h₂ : (0 : ℝ) ≤ (holderGapCoeff j 2 : ℝ) * √(holderGapCoeff j 1 : ℝ) := by
    have := hq 2; positivity
  have h₃ : √(holderGapCoeff j 0 : ℝ) ≤ 1 - (holderGapCoeff j 2 : ℝ) := by
    rw [Real.sqrt_le_left (by fin_cases j <;> norm_num [holderGapCoeff])]
    fin_cases j <;> norm_num [holderGapCoeff]
  linarith

/-- `gⱼ(h) ≤ Gⱼ / |h|^{1/2}` for `h ≠ 0`: the bound `holderGap_mul_sqrt_norm_le` divided by
`|h|^{1/2}`, the form used at distance at least `ρ`. -/
theorem holderGap_le_div_sqrt (j : Fin 3) {h : ℝ^2} (hh : h ≠ 0) :
    holderGap j h ≤ holderGapBound j / √‖h‖ := by
  rw [le_div_iff₀ (Real.sqrt_pos.2 (norm_pos_iff.2 hh))]
  exact holderGap_mul_sqrt_norm_le j h

/-! ### The linear two-point bound by per-point quantities -/

/-- `ψⱼ/φⱼ ≥ 0` on the quadrant. -/
theorem holderWeightRatio_nonneg (j : Fin 3) {y : ℝ^2} (hy : y ∈ quadrant) :
    0 ≤ holderWeightRatio j y := by
  have hy0 : y ≠ 0 := fun h ↦ by simpa [h] using hy.1
  exact div_nonneg (holderWeight_pos j hy0).le (decayWeight_pos j hy).le

/-- **The sup alternatives of the linear two-point bound**, Part I (D.15) and Supplement I (8.66):
on the quadrant, with `E ≥ 0`, `linearHolderBound j base x z E ≤
μ_{h,j} gⱼ(x - z) (S(x) + S(z) + (D(x) + D(z)) Q(p') E)`, where `S = holderPointBound`,
`D = holderDampingGap`, `Q = ψⱼ/φⱼ` and `p'` is the point other than the base point. On distant
pairs this replaces the Hölder estimate of the linear terms by bounds at the two points; the
separated pairs use it. Proof: `|d(x) - d(z)| ≤ D(x) + D(z)` for the damping `d = d^num_{j,L}(ψⱼ)`,
by the triangle inequality through the limit `d_{j,M}`; the nonlocal and the local bound are
minima whose last alternative is the sup bound at the two points. -/
theorem FrozenProfile.linearHolderBound_le_pointBound (P : FrozenProfile)
    (A : VelocityApproximation) (v : VelocityBudget A) (j : Fin 3) (base : Bool) {x z : ℝ^2}
    (hx : x ∈ quadrant) (hz : z ∈ quadrant) {E : ℝ} (hE : 0 ≤ E) :
    P.linearHolderBound A v j base x z E ≤ holderScale j * holderGap j (x - z) *
      (P.holderPointBound A v j x E + P.holderPointBound A v j z E +
        (P.holderDampingGap j x + P.holderDampingGap j z) *
          holderWeightRatio j (if base then z else x) * E) := by
  have hμ := holderScale_nonneg j
  have hg := holderGap_nonneg j (x - z)
  have hQ : 0 ≤ holderWeightRatio j (if base then z else x) := by
    split_ifs
    · exact holderWeightRatio_nonneg j hz
    · exact holderWeightRatio_nonneg j hx
  set L := P.limitDamping j (holderDegree j)
  -- the damping difference: `|d(x) - d(z)| ≤ D(x) + D(z)` through the limit `d_{j,M}`
  have hd : |P.dampingCoefficient j (holderWeight j) x - P.dampingCoefficient j (holderWeight j) z|
      ≤ P.holderDampingGap j x + P.holderDampingGap j z := by
    unfold FrozenProfile.holderDampingGap
    exact abs_sub_le _ L _ |>.trans_eq (by rw [abs_sub_comm L])
  have h₁ : P.dampingDifferenceBound j base x z E ≤ holderGap j (x - z) *
      (P.holderDampingGap j x + P.holderDampingGap j z) *
        holderWeightRatio j (if base then z else x) * E := by
    unfold FrozenProfile.dampingDifferenceBound holderWeightRatio
    gcongr
  -- the nonlocal and the local terms: the sup alternative of each minimum
  have h₂ : P.nonlocalHolderBound A v j x z E ≤
      P.nonlocalSupBound A v j x E + P.nonlocalSupBound A v j z E := min_le_right _ _
  have h₃ : P.localHolderBound j x z E ≤ holderGap j (x - z) *
      (|P.couplingCoefficient j x| *
          (holderWeight (couplingIndex j) x / decayWeight (couplingIndex j) x) +
        |P.couplingCoefficient j z| *
          (holderWeight (couplingIndex j) z / decayWeight (couplingIndex j) z)) * E :=
    min_le_right _ _
  unfold FrozenProfile.linearHolderBound FrozenProfile.holderPointBound
  have h₂' := mul_le_mul_of_nonneg_left h₂ hg
  calc (holderScale j : ℝ) * (P.dampingDifferenceBound j base x z E +
        holderGap j (x - z) * P.nonlocalHolderBound A v j x z E + P.localHolderBound j x z E)
      ≤ holderScale j * (holderGap j (x - z) *
          (P.holderDampingGap j x + P.holderDampingGap j z) *
            holderWeightRatio j (if base then z else x) * E +
          holderGap j (x - z) * (P.nonlocalSupBound A v j x E + P.nonlocalSupBound A v j z E) +
          holderGap j (x - z) *
            (|P.couplingCoefficient j x| *
                (holderWeight (couplingIndex j) x / decayWeight (couplingIndex j) x) +
              |P.couplingCoefficient j z| *
                (holderWeight (couplingIndex j) z / decayWeight (couplingIndex j) z)) * E) :=
        mul_le_mul_of_nonneg_left (by linarith) hμ
    _ = _ := by ring

/-- The per-point bound `S` is nonnegative on the quadrant for `E ≥ 0`. -/
theorem FrozenProfile.holderPointBound_nonneg (P : FrozenProfile) (A : VelocityApproximation)
    (v : VelocityBudget A) (j : Fin 3) {y : ℝ^2} (hy : y ∈ quadrant) {E : ℝ} (hE : 0 ≤ E) :
    0 ≤ P.holderPointBound A v j y E := by
  have hy0 : y ≠ 0 := fun h ↦ by simpa [h] using hy.1
  unfold FrozenProfile.holderPointBound FrozenProfile.nonlocalSupBound
  refine add_nonneg (Finset.sum_nonneg fun m _ ↦ mul_nonneg ?_ (abs_nonneg _)) ?_
  · unfold FrozenProfile.velocitySupBound
    have h₁ := VelocityComponent.seminormWeight_pos (velocityComponents m) hy0
    have h₂ := VelocityComponent.supWeight_pos (velocityComponents m) hy0
    have h₃ := le_max_right (v.sup (velocityComponents m) 0 y) 0
    positivity
  · have := holderWeight_pos (couplingIndex j) hy0
    have := decayWeight_pos (couplingIndex j) hy
    positivity

/-! ### The modulus of the gap rate under a Lipschitz bound -/

/-- The modulus of the gap rate under a Lipschitz bound `|e_k| ≤ Λ |h|` of the increment:
`κⱼ(h, e) ≤ (K₁ + K₂) Λ`. A corollary of `holderGapRateModulus_mul_norm_le`; the 3D Euler
estimates use it for the change of the gap rate by a velocity difference. -/
theorem holderGapRateModulus_le_of_lipschitz (j : Fin 3) {h e : ℝ^2} (hh : h ≠ 0) {Λ : ℝ}
    (he : ∀ k, |e k| ≤ Λ * ‖h‖) :
    holderGapRateModulus j h e ≤ (holderGapLipschitz j 0 + holderGapLipschitz j 1) * Λ := by
  have hn : 0 < ‖h‖ := norm_pos_iff.2 hh
  have hm := holderGapRateModulus_mul_norm_le j hh e
  have hK₀ : 0 ≤ holderGapLipschitz j 0 := by fin_cases j <;> norm_num [holderGapLipschitz]
  have hK₁ : 0 ≤ holderGapLipschitz j 1 := by fin_cases j <;> norm_num [holderGapLipschitz]
  have h₀ := mul_le_mul_of_nonneg_left (he 0) hK₀
  have h₁ := mul_le_mul_of_nonneg_left (he 1) hK₁
  rw [← mul_le_mul_iff_of_pos_right hn]
  linarith

/-- The old uniform directional majorants also bound the single-direction price. -/
theorem separatedGapPrice_le_uniform (j : Fin 3) (L : ℝ^2) :
    separatedGapPrice j L ≤ holderGapLipschitz j 0 * |L 0| + holderGapLipschitz j 1 * |L 1| := by
  have : Nonempty {h : ℝ^2 // h ≠ 0} := by
    exact ⟨⟨!₂[1, 0], by intro h; have := congrArg (· 0) h; norm_num at this⟩⟩
  exact ciSup_le (fun h ↦ holderGapRateModulus_mul_norm_le j h.property L)

/-- Componentwise Lipschitz bounds control the modulus on one direction. -/
theorem holderGapRateModulus_le_separatedGapPrice (j : Fin 3) {h e L : ℝ^2} (hh : h ≠ 0)
    (he : ∀ k, |e k| ≤ L k * ‖h‖) : holderGapRateModulus j h e ≤ separatedGapPrice j L := by
  have ub : BddAbove (Set.range (fun u : {u : ℝ^2 // u ≠ 0} ↦
      holderGapRateModulus j u L * ‖u.val‖)) :=
    ⟨_, by rintro _ ⟨u, rfl⟩; exact holderGapRateModulus_mul_norm_le j u.property L⟩
  have hcoord (k : Fin 2) : |e k| ≤ (‖h‖ • L) k := by simpa [PiLp.smul_apply, mul_comm] using he k
  calc _ ≤ holderGapRateModulus j h (‖h‖ • L) :=
          holderGapRateModulus_le_of_abs_le j h (hcoord 0) (hcoord 1)
       _ = holderGapRateModulus j h L * ‖h‖ := by
          rw [holderGapRateModulus_smul j h L (norm_nonneg _), mul_comm]
       _ ≤ _ := le_ciSup ub (⟨h, hh⟩ : {u : ℝ^2 // u ≠ 0})

/-- The full non-dilation velocity is charged once, also when a displacement coordinate vanishes. -/
theorem holderGapRate_le_of_joint_velocity (j : Fin 3) {h e L : ℝ^2} (hh : h ≠ 0)
    (c : ℝ) (he : ∀ k, |e k| ≤ L k * ‖h‖) :
    FrozenProfile.holderGapRate j h (c • h + e) ≤ -(c / 2) + separatedGapPrice j L := by
  have bound := (le_abs_self _).trans (abs_holderGapRate_add_sub_le j h (c • h) e)
  rw [holderGapRate_smul_self j hh] at bound
  linarith only [bound, holderGapRateModulus_le_separatedGapPrice j hh he]

/-- On a separated pair the two numerical velocity caps use a common displacement direction. -/
theorem FrozenProfile.holderDampingCoefficient_le_of_component_lipschitz (P : FrozenProfile)
    (j : Fin 3) (p : ℝ^2) {x z L : ℝ^2} (hxz : x ≠ z)
    (hL : ∀ k, |P.numericalVelocity x k - P.numericalVelocity z k| ≤ L k * ‖x - z‖) :
    P.holderDampingCoefficient j p x z ≤ P.dampingCoefficient j (holderWeight j) p +
      (-(P.spatialRate / 2) + separatedGapPrice j L) := by
  have hd := P.holderGapRate_numericalTransport_le j hxz
  have hm := holderGapRateModulus_le_separatedGapPrice j (sub_ne_zero.mpr hxz)
    (e := P.numericalVelocity x - P.numericalVelocity z) hL
  unfold holderDampingCoefficient
  linarith only [hd, hm]

/-! ### Regions -/

/-- The box regions grow with the side: a point of `boxRegion Y₂` is in `boxRegion Y` when `Y₂ ≤ Y`.
-/
theorem boxRegion_mono {Y₂ Y : ℝ} (h : Y₂ ≤ Y) {x : ℝ^2} (hx : x ∈ boxRegion Y₂) :
    x ∈ boxRegion Y :=
  ⟨hx.1, hx.2.1.trans h, hx.2.2.trans h⟩

/-- Every point of the quadrant is in the box region or in the far region of the side `Y`. -/
theorem mem_boxRegion_or_mem_farRegion {Y : ℝ} {x : ℝ^2} (hx : x ∈ quadrant) :
    x ∈ boxRegion Y ∨ x ∈ farRegion Y := by
  by_cases h₀ : x 0 ≤ Y
  · by_cases h₁ : x 1 ≤ Y
    · exact Or.inl ⟨hx, h₀, h₁⟩
    · exact Or.inr ⟨hx, Or.inr (lt_of_not_ge h₁)⟩
  · exact Or.inr ⟨hx, Or.inl (lt_of_not_ge h₀)⟩

/-- A point of the far region of the side `Y` is not in the box region of that side. -/
theorem not_mem_boxRegion_of_mem_farRegion {Y : ℝ} {x : ℝ^2} (hx : x ∈ farRegion Y) :
    x ∉ boxRegion Y := fun h ↦ by
  rcases hx.2 with h' | h'
  · exact absurd h.2.1 (not_le.2 h')
  · exact absurd h.2.2 (not_le.2 h')

/-- A point of the box `[0, Y]²` has `|x| ≤ √2 Y`. -/
theorem norm_le_of_mem_boxRegion {Y : ℝ} {x : ℝ^2} (hx : x ∈ boxRegion Y) : ‖x‖ ≤ √2 * Y := by
  have hY : 0 ≤ Y := hx.1.1.le.trans hx.2.1
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity), mul_pow,
    Real.sq_sqrt (by norm_num)]
  simp only [Real.norm_eq_abs, sq_abs]
  have h₀ := pow_le_pow_left₀ hx.1.1.le hx.2.1 2
  have h₁ := pow_le_pow_left₀ hx.1.2.le hx.2.2 2
  linarith

/-- **Supplement I (8.67)**: if `p ∈ [0, Y₂]²`, `q ∉ [0, Y]²` and `√2 Y₂ < Y`, then
`|q| ≤ Y/(Y - √2 Y₂) |p - q|`. With it the factor `gⱼ(p - q)` absorbs the growth `|q|^{1/2}` of
the per-point bounds beyond the box. Proof: `|p| ≤ √2 Y₂ < Y < |q|` and
`PDE.Analysis.norm_le_div_sub_mul_norm_sub`. -/
theorem norm_le_farFactor_mul {Y Y₂ : ℝ} (hY : √2 * Y₂ < Y) {p q : ℝ^2}
    (hp : p ∈ boxRegion Y₂) (hq : q ∈ farRegion Y) :
    ‖q‖ ≤ SeparatedPairBudget.farFactor Y Y₂ * ‖p - q‖ :=
  norm_le_div_sub_mul_norm_sub (norm_le_of_mem_boxRegion hp) hY
    (lt_norm_of_mem_farRegion hq).le

/-- With the factor of (8.67), `g(h) ≤ G √c / |q|^{1/2}`. -/
private theorem holderGap_le_far {Y Y₂ : ℝ} (hY : √2 * Y₂ < Y) (j : Fin 3) {p q : ℝ^2}
    (hp : p ∈ boxRegion Y₂) (hq : q ∈ farRegion Y) (hpq : p ≠ q) :
    holderGap j (p - q) ≤
      holderGapBound j * √(SeparatedPairBudget.farFactor Y Y₂) / √‖q‖ := by
  have hY₂ : 0 ≤ Y₂ := hp.1.1.le.trans hp.2.1
  have hY0 : 0 < Y := lt_of_le_of_lt (by positivity) hY
  have hqn : 0 < ‖q‖ := hY0.trans (lt_norm_of_mem_farRegion hq)
  have hh : p - q ≠ 0 := sub_ne_zero.2 hpq
  have hhn : 0 < ‖p - q‖ := norm_pos_iff.2 hh
  have hc := norm_le_farFactor_mul hY hp hq
  have hcpos : 0 < SeparatedPairBudget.farFactor Y Y₂ := by
    unfold SeparatedPairBudget.farFactor
    exact div_pos hY0 (by linarith)
  have hsq : √‖q‖ ≤ √(SeparatedPairBudget.farFactor Y Y₂) * √‖p - q‖ := by
    rw [← Real.sqrt_mul hcpos.le]
    exact Real.sqrt_le_sqrt hc
  have hG : 0 ≤ holderGapBound j := (mul_nonneg (holderGap_nonneg j (p - q))
    (Real.sqrt_nonneg _)).trans (holderGap_mul_sqrt_norm_le j (p - q))
  refine (holderGap_le_div_sqrt j hh).trans ?_
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 hhn) (Real.sqrt_pos.2 hqn), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hG

/-- Two nonnegative endpoint costs obey the exterior gap bound in (8.67). -/
theorem holderGap_mul_add_le_exterior {Y Y₂ M N : ℝ} (hY : √2 * Y₂ < Y) (j : Fin 3)
    {p q : ℝ^2} (hp : p ∈ boxRegion Y₂) (hq : q ∈ farRegion Y) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : a ≤ M) (hN : b / √‖q‖ ≤ N) :
    holderGap j (p - q) * (a + b) ≤
      holderGapBound j * √(SeparatedPairBudget.farFactor Y Y₂) * (M / √Y + N) := by
  have hY₂ := hp.1.1.le.trans hp.2.1
  have hy : 0 < Y := lt_of_le_of_lt (by positivity) hY
  have hr := lt_norm_of_mem_farRegion hq
  have hpq : p ≠ q := fun he ↦ (not_lt_of_ge (norm_le_of_mem_boxRegion hp))
    (he.symm ▸ hY.trans hr : √2 * Y₂ < ‖p‖)
  have hG := holderGap_le_far hY j hp hq hpq
  let C := holderGapBound j * √(SeparatedPairBudget.farFactor Y Y₂)
  have hgn : 0 ≤ C := by
    simpa using (le_div_iff₀ (Real.sqrt_pos.2 (hy.trans hr))).mp ((holderGap_nonneg j _).trans hG)
  have hdiv := div_le_div_of_nonneg_left (ha.trans hM) (Real.sqrt_pos.2 hy)
    (Real.sqrt_le_sqrt hr.le)
  calc _ ≤ C / √‖q‖ * (a + b) := mul_le_mul_of_nonneg_right hG (add_nonneg ha hb)
       _ = C * (a / √‖q‖ + b / √‖q‖) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
         ((div_le_div_of_nonneg_right hM (Real.sqrt_nonneg _)).trans hdiv) hN) hgn

/-- Supplement I (8.67) for the assembled forcing field itself. The inner value and the
normalized exterior value suffice; no triangle inequality between its summands is needed. -/
theorem holderGap_mul_abs_sub_le_of_exterior {Y Y₂ M N : ℝ} (hY : √2 * Y₂ < Y) (j : Fin 3)
    {p q : ℝ^2} (hp : p ∈ boxRegion Y₂) (hq : q ∈ farRegion Y) (F : ℝ^2 → ℝ)
    (hM : |F p| ≤ M) (hN : |F q| / √‖q‖ ≤ N) :
    holderGap j (p - q) * |F p - F q| ≤
      holderGapBound j * √(SeparatedPairBudget.farFactor Y Y₂) * (M / √Y + N) := by
  exact (mul_le_mul_of_nonneg_left (abs_sub ..) (holderGap_nonneg j _)).trans
    (holderGap_mul_add_le_exterior hY j hp hq (abs_nonneg _) (abs_nonneg _) hM hN)

/-! ### Separated pairs -/

/-- The bound of the two-point damping with the numerical transport on a pair with
`|ū^N_k(x) - ū^N_k(z)| ≤ Λ |x - z|`: `d^num(p) - c̄_l/2 + (K₁ + K₂) Λ`, for every base point `p`.
It is the damping term of (D.16) on separated pairs. Proof:
`FrozenProfile.holderGapRate_numericalTransport_le` for the gap rate, and
`holderGapRateModulus_mul_norm_le` for the modulus of the increment of `ū^N`. -/
theorem FrozenProfile.holderDampingCoefficient_le_of_lipschitz (P : FrozenProfile) (j : Fin 3)
    (p : ℝ^2) {x z : ℝ^2} (hxz : x ≠ z) {Λ : ℝ}
    (hΛ : ∀ k, |P.numericalVelocity x k - P.numericalVelocity z k| ≤ Λ * ‖x - z‖) :
    P.holderDampingCoefficient j p x z ≤ P.dampingCoefficient j (holderWeight j) p +
      (-(P.spatialRate / 2) + (holderGapLipschitz j 0 + holderGapLipschitz j 1) * Λ) := by
  have hr := P.holderGapRate_numericalTransport_le j hxz
  have hm := holderGapRateModulus_le_of_lipschitz j
    (e := P.numericalVelocity x - P.numericalVelocity z)
    (sub_ne_zero.mpr hxz) hΛ
  unfold holderDampingCoefficient
  linarith only [hr, hm]

private theorem sum_le_of_three {μ g Tp Tq Dp Qq E α β γ : ℝ} (hμ : 0 ≤ μ)
    (hD : 0 ≤ Dp) (hE : 0 ≤ E) (hα : g * Tp ≤ α) (hβ : g * Tq ≤ β) (hγ : g * Qq ≤ γ) :
    μ * g * (Tp + Tq + Dp * Qq * E) ≤ μ * (α + β + Dp * γ * E) := by
  have h₃ : g * (Dp * Qq * E) ≤ Dp * γ * E := by
    calc g * (Dp * Qq * E) = Dp * (g * Qq) * E := by ring
      _ ≤ Dp * γ * E := by gcongr
  calc μ * g * (Tp + Tq + Dp * Qq * E) = μ * (g * Tp + g * Tq + g * (Dp * Qq * E)) := by ring
    _ ≤ μ * (α + β + Dp * γ * E) := by gcongr

namespace SeparatedPairCertificates

variable {P : FrozenProfile} {A : VelocityApproximation} {v : VelocityBudget A}
  {b : SeparatedPairBudget} {rate Y Y₂ : ℝ}

/-- The upper-principal check together with the component secants implies the physical margin.
Neither independent velocity comparison is required by the physical test. -/
theorem of_component_secants (domain : SeparatedPairDomain b Y Y₂)
    (hv : b.IsVelocityLipschitz P Y₂)
    (paid : ∀ j x z, IsSeparatedPair b.separation Y₂ x z → x 0 ≤ z 0 → x ≠ z →
      rate * energyThreshold ≤ -(P.dampingCoefficient j (holderWeight j) x +
        b.toSeparatedPairGeometry.gapDamping P j) * energyThreshold -
        P.linearHolderBound A v j true x z energyThreshold - b.nonlinear j x z) :
    SeparatedPairCertificates P A v b rate Y Y₂ := by
  refine ⟨domain, fun j x z hsep order distinct ↦ ?_⟩
  have upper := P.holderDampingCoefficient_le_of_component_lipschitz j x distinct (hv x z hsep)
  change _ ≤ P.dampingCoefficient j (holderWeight j) x + b.toSeparatedPairGeometry.gapDamping P j
    at upper
  linarith only [paid j x z hsep order distinct, mul_le_mul_of_nonneg_right upper
    energyThreshold_nonneg]

/-- An error in the archived row may consume part of its remainder, but not the target rate.
Price the error at the same ordered pair and the fixed bootstrap threshold. -/
theorem of_archive_residual (domain : SeparatedPairDomain b Y Y₂)
    (principal movement cost excess : Fin 3 → ℝ)
    (checked : ∀ j, principal j + movement j + cost j + excess j ≤ -rate)
    (transfer : ∀ j x z, IsSeparatedPair b.separation Y₂ x z → x 0 ≤ z 0 → x ≠ z →
      (P.holderDampingCoefficient j x x z - (principal j + movement j)) * energyThreshold +
        P.linearHolderBound A v j true x z energyThreshold +
        b.nonlinear j x z ≤ (cost j + excess j) * energyThreshold) :
    SeparatedPairCertificates P A v b rate Y Y₂ := by
  refine ⟨domain, fun j x z hsep order hne ↦ ?_⟩
  linarith only [transfer j x z hsep order hne,
    mul_le_mul_of_nonneg_right (checked j) energyThreshold_nonneg]

/-- Three strictly positive remainders after the physical comparison give one positive
rate on the separated region. The other regions must still admit the same rate. -/
theorem exists_rate_of_archive_residual (domain : SeparatedPairDomain b Y Y₂)
    (principal movement cost excess : Fin 3 → ℝ)
    (paid : ∀ j, excess j < -(principal j + movement j + cost j))
    (transfer : ∀ j x z, IsSeparatedPair b.separation Y₂ x z → x 0 ≤ z 0 → x ≠ z →
      (P.holderDampingCoefficient j x x z - (principal j + movement j)) * energyThreshold +
        P.linearHolderBound A v j true x z energyThreshold +
        b.nonlinear j x z ≤ (cost j + excess j) * energyThreshold) :
    ∃ rate > 0, SeparatedPairCertificates P A v b rate Y Y₂ := by
  let remainder (j : Fin 3) := -(principal j + movement j + cost j) - excess j
  let rate := Finset.univ.inf' Finset.univ_nonempty remainder
  refine ⟨rate, (Finset.lt_inf'_iff _).mpr (fun j _ ↦ sub_pos.mpr (paid j)),
    of_archive_residual domain principal movement cost excess (fun j ↦ ?_) transfer⟩
  have least : rate ≤ remainder j := Finset.inf'_le remainder (Finset.mem_univ j)
  dsimp [remainder] at least
  linarith only [least]

end SeparatedPairCertificates

namespace SeparatedEndpointTables

variable {P : FrozenProfile} {A : VelocityApproximation} {v : VelocityBudget A}
  {b : SeparatedEndpointBudget} {rate Y Y₂ : ℝ}

/-- The separate endpoint tables already pay the upper principal, before using a velocity
secant. The base in the box uses its own damping; outside it the table bounds that damping. -/
theorem upperPrincipal_le (tables : SeparatedEndpointTables P A v b rate Y Y₂)
    (hS : SeparatedPairDomain b.toSeparatedPairBudget Y Y₂) (j : Fin 3) {x z : ℝ^2}
    (hxz : x ≠ z) (hsep : IsSeparatedPair b.separation Y₂ x z) (base : Bool) :
    rate * energyThreshold ≤ -(P.dampingCoefficient j (holderWeight j)
      (if base then x else z) + b.gapDamping P j) * energyThreshold -
      P.linearHolderBound A v j base x z energyThreshold -
      separatedNonlinearHolder b.nonlinearPoint b.gapModulus j x z := by
  obtain ⟨hx, hz, hρ, hbox⟩ := hsep
  have hE : (0 : ℝ) < energyThreshold := by norm_num [energyThreshold]
  have hμ := holderScale_nonneg j
  have hg := holderGap_nonneg j (x - z)
  have hh : x - z ≠ 0 := sub_ne_zero.2 hxz
  have hhn : 0 < ‖x - z‖ := norm_pos_iff.2 hh
  have hρ0 := hS.separation_pos
  have hsρ : √b.separation ≤ √‖x - z‖ := Real.sqrt_le_sqrt hρ
  have hG : 0 ≤ holderGapBound j := (mul_nonneg hg (Real.sqrt_nonneg _)).trans
    (holderGap_mul_sqrt_norm_le j (x - z))
  -- at distance at least `ρ` the gap weight is at most `G/√ρ`
  have hgρ : holderGap j (x - z) ≤ holderGapBound j / √b.separation :=
    (holderGap_le_div_sqrt j hh).trans (div_le_div_of_nonneg_left hG (Real.sqrt_pos.2 hρ0) hsρ)
  have hY₂Y : Y₂ ≤ Y := by linarith [hS.cover]
  -- the base point and the partner
  set p := if base then x else z with hp_def
  set q := if base then z else x with hq_def
  have hp : p ∈ quadrant := by rw [hp_def]; split_ifs <;> assumption
  have hq : q ∈ quadrant := by rw [hq_def]; split_ifs <;> assumption
  have hgsym : holderGap j (x - z) = holderGap j (p - q) := by
    rw [hp_def, hq_def]; split_ifs <;> [rfl; exact (holderGap_sub_comm j x z).symm]
  have hpq : p ≠ q := by rw [hp_def, hq_def]; split_ifs <;> [exact hxz; exact hxz.symm]
  -- the linear and nonlinear bounds as per-point terms at `p` and `q`
  have hlin := P.linearHolderBound_le_pointBound A v j base hx hz hE.le
  have htot : P.linearHolderBound A v j base x z energyThreshold +
      separatedNonlinearHolder b.nonlinearPoint b.gapModulus j x z ≤
      holderScale j * holderGap j (x - z) *
        (b.baseTotal P A v j p + b.pointTotal P A v j q +
          P.holderDampingGap j p * holderWeightRatio j q * energyThreshold) +
        b.gapModulus j * energyThreshold := by
    unfold separatedNonlinearHolder SeparatedEndpointBudget.pointTotal
      SeparatedEndpointBudget.baseTotal
    have : P.holderPointBound A v j x energyThreshold + P.holderPointBound A v j z energyThreshold
        + (P.holderDampingGap j x + P.holderDampingGap j z) * holderWeightRatio j q *
          energyThreshold + (b.nonlinearPoint j x + b.nonlinearPoint j z) =
        P.holderPointBound A v j p energyThreshold + b.nonlinearPoint j p +
          (P.holderPointBound A v j q energyThreshold + b.nonlinearPoint j q +
            P.holderDampingGap j q * holderWeightRatio j q * energyThreshold) +
          P.holderDampingGap j p * holderWeightRatio j q * energyThreshold := by
      rw [hp_def, hq_def]; split_ifs <;> ring
    have e := congrArg (fun t ↦ (holderScale j : ℝ) * holderGap j (x - z) * t) this
    linarith
  have hDp : 0 ≤ P.holderDampingGap j p := abs_nonneg _
  have hTp : 0 ≤ b.baseTotal P A v j p :=
    add_nonneg (P.holderPointBound_nonneg A v j hp hE.le) (tables.nonneg j p hp)
  have hTq : 0 ≤ b.pointTotal P A v j q := add_nonneg
    (add_nonneg (P.holderPointBound_nonneg A v j hq hE.le) (tables.nonneg j q hq))
    (mul_nonneg (mul_nonneg (abs_nonneg _) (holderWeightRatio_nonneg j hq)) hE.le)
  have hQq : 0 ≤ holderWeightRatio j q := holderWeightRatio_nonneg j hq
  rcases mem_boxRegion_or_mem_farRegion (Y := Y) hp with hpY | hpY
  · -- the base point lies in the box
    have hcond := tables.boxCondition j p hpY
    -- the term of the base point, with the gap weight at most `G/√ρ`
    have hα : holderGap j (x - z) * b.baseTotal P A v j p ≤
        holderGapBound j * (b.baseTotal P A v j p / √b.separation) := by
      calc holderGap j (x - z) * b.baseTotal P A v j p
          ≤ holderGapBound j / √b.separation * b.baseTotal P A v j p :=
            mul_le_mul_of_nonneg_right hgρ hTp
        _ = _ := by ring
    -- the partner: in the box by the sup bounds, beyond it by the bounds divided by `|q|^{1/2}`
    have hβγ : holderGap j (x - z) * b.pointTotal P A v j q ≤
          holderGapBound j * b.otherTerm Y Y₂ j ∧
        holderGap j (x - z) * holderWeightRatio j q ≤ holderGapBound j * b.crossRatio Y Y₂ j := by
      rcases mem_boxRegion_or_mem_farRegion (Y := Y) hq with hqY | hqY
      · obtain ⟨hb₁, hb₂, -⟩ := tables.box j q hqY
        constructor
        · calc holderGap j (x - z) * b.pointTotal P A v j q
              ≤ holderGapBound j / √b.separation * b.boxPoint j :=
                mul_le_mul hgρ hb₁ hTq (by positivity)
            _ = holderGapBound j * (b.boxPoint j / √b.separation) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hG
        · calc holderGap j (x - z) * holderWeightRatio j q
              ≤ holderGapBound j / √b.separation * b.boxRatio j :=
                mul_le_mul hgρ hb₂ hQq (by positivity)
            _ = holderGapBound j * (b.boxRatio j / √b.separation) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) hG
      · -- then `p` lies in the inner box
        have hpY₂ : p ∈ boxRegion Y₂ := by
          rcases hbox with h | h
          · rcases (show p = x ∨ p = z by rw [hp_def]; split_ifs <;> simp) with e | e
            · rw [e]; exact h
            · exfalso
              have : q = x := by rw [hq_def]; rw [hp_def] at e; split_ifs at e ⊢ <;> simp_all
              exact not_mem_boxRegion_of_mem_farRegion hqY
                (this ▸ boxRegion_mono hY₂Y h)
          · rcases (show p = x ∨ p = z by rw [hp_def]; split_ifs <;> simp) with e | e
            · exfalso
              have : q = z := by rw [hq_def]; rw [hp_def] at e; split_ifs at e ⊢ <;> simp_all
              exact not_mem_boxRegion_of_mem_farRegion hqY (this ▸ boxRegion_mono hY₂Y h)
            · rw [e]; exact h
        -- by (8.67) the gap weight is at most `G √c/|q|^{1/2}`
        have hgq := holderGap_le_far hS.farFactor_pos j hpY₂ hqY hpq
        rw [← hgsym] at hgq
        obtain ⟨hf₁, hf₂, -, -, -⟩ := tables.far j q hqY
        have hqn : 0 < √‖q‖ := Real.sqrt_pos.2 (lt_of_le_of_lt (by
          have := mul_nonneg (Real.sqrt_nonneg 2) hS.inner_pos.le; linarith [hS.farFactor_pos])
          (lt_norm_of_mem_farRegion hqY))
        constructor
        · calc holderGap j (x - z) * b.pointTotal P A v j q
              ≤ holderGapBound j * √(SeparatedPairBudget.farFactor Y Y₂) / √‖q‖ *
                  b.pointTotal P A v j q := mul_le_mul_of_nonneg_right hgq hTq
            _ = holderGapBound j * (√(SeparatedPairBudget.farFactor Y Y₂) *
                  (b.pointTotal P A v j q / √‖q‖)) := by ring
            _ ≤ holderGapBound j * (√(SeparatedPairBudget.farFactor Y Y₂) * b.farPoint j) := by
                gcongr
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hG
        · calc holderGap j (x - z) * holderWeightRatio j q
              ≤ holderGapBound j * √(SeparatedPairBudget.farFactor Y Y₂) / √‖q‖ *
                  holderWeightRatio j q :=
                mul_le_mul_of_nonneg_right hgq hQq
            _ = holderGapBound j * (√(SeparatedPairBudget.farFactor Y Y₂) *
                  (holderWeightRatio j q / √‖q‖)) := by
                ring
            _ ≤ holderGapBound j * (√(SeparatedPairBudget.farFactor Y Y₂) * b.farRatio j) := by
                gcongr
            _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hG
    have hsum := sum_le_of_three hμ hDp hE.le hα hβγ.1 hβγ.2
    -- the condition at the base point `p` of the box
    unfold SeparatedEndpointBudget.BoxCondition at hcond
    have h₂ : (holderScale j : ℝ) * (holderGapBound j * (b.baseTotal P A v j p /
        √b.separation) + holderGapBound j * b.otherTerm Y Y₂ j + P.holderDampingGap j p *
          (holderGapBound j * b.crossRatio Y Y₂ j) * energyThreshold) =
        holderScale j * holderGapBound j * (b.baseTotal P A v j p / √b.separation +
          b.otherTerm Y Y₂ j + P.holderDampingGap j p * b.crossRatio Y Y₂ j *
            energyThreshold) := by
      ring
    linarith
  · -- the base point lies beyond the box, so its partner lies in `[0, Y₂]²`
    have hqY₂ : q ∈ boxRegion Y₂ := by
      have hpn : p ∉ boxRegion Y₂ := fun h ↦
        not_mem_boxRegion_of_mem_farRegion hpY (boxRegion_mono hY₂Y h)
      rcases hbox with h | h
      · have : q = x := by
          rw [hq_def]; split_ifs with hb
          · exfalso; exact hpn (by simpa [hp_def, hb] using h)
          · rfl
        rw [this]; exact h
      · have : q = z := by
          rw [hq_def]; split_ifs with hb
          · rfl
          · exfalso; exact hpn (by simpa [hp_def, hb] using h)
        rw [this]; exact h
    have hqY : q ∈ boxRegion Y := boxRegion_mono hY₂Y hqY₂
    have hcond := tables.farCondition j
    obtain ⟨-, -, hfb, hfd, hfg⟩ := tables.far j p hpY
    obtain ⟨hb₁, hb₂, -⟩ := tables.box j q hqY
    -- by (8.67) the gap weight is at most `G √c/|p|^{1/2}`
    have hgp : holderGap j (x - z) ≤
        holderGapBound j * √(SeparatedPairBudget.farFactor Y Y₂) / √‖p‖ := by
      have h := holderGap_le_far hS.farFactor_pos j hqY₂ hpY hpq.symm
      rwa [← neg_sub, holderGap_neg, ← hgsym] at h
    have hpn : 0 < √‖p‖ := Real.sqrt_pos.2 (lt_of_le_of_lt (by
      have := mul_nonneg (Real.sqrt_nonneg 2) hS.inner_pos.le; linarith [hS.farFactor_pos])
      (lt_norm_of_mem_farRegion hpY))
    -- the term of the base point by its far bound, the terms of the partner by the box bounds
    have hα : holderGap j (x - z) * b.baseTotal P A v j p ≤
        holderGapBound j * (√(SeparatedPairBudget.farFactor Y Y₂) * b.farBase j) :=
      calc holderGap j (x - z) * b.baseTotal P A v j p
          ≤ holderGapBound j * √(SeparatedPairBudget.farFactor Y Y₂) / √‖p‖ *
              b.baseTotal P A v j p := mul_le_mul_of_nonneg_right hgp hTp
        _ = holderGapBound j * (√(SeparatedPairBudget.farFactor Y Y₂) *
              (b.baseTotal P A v j p / √‖p‖)) := by ring
        _ ≤ _ := by gcongr
    have hβ : holderGap j (x - z) * b.pointTotal P A v j q ≤
        holderGapBound j * (b.boxPoint j / √b.separation) :=
      calc holderGap j (x - z) * b.pointTotal P A v j q
          ≤ holderGapBound j / √b.separation * b.boxPoint j :=
            mul_le_mul hgρ hb₁ hTq (by positivity)
        _ = _ := by ring
    have hγ : holderGap j (x - z) * holderWeightRatio j q ≤
        holderGapBound j * (b.boxRatio j / √b.separation) :=
      calc holderGap j (x - z) * holderWeightRatio j q
          ≤ holderGapBound j / √b.separation * b.boxRatio j :=
            mul_le_mul hgρ hb₂ hQq (by positivity)
        _ = _ := by ring
    have hsum := sum_le_of_three hμ hDp hE.le hα hβ hγ
    have hγ0 : 0 ≤ holderGapBound j * (b.boxRatio j / √b.separation) := by
      have : 0 ≤ b.boxRatio j := hQq.trans hb₂
      positivity
    -- the cross term: the damping gap of the base point is at most its far bound
    have hcross : P.holderDampingGap j p * (holderGapBound j * (b.boxRatio j / √b.separation)) *
        energyThreshold ≤ b.farDampingGap j * (holderGapBound j *
          (b.boxRatio j / √b.separation)) * energyThreshold :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfg hγ0) hE.le
    -- the scalar condition for the base points beyond the box
    unfold SeparatedEndpointBudget.FarCondition at hcond
    have h₁ := mul_le_mul_of_nonneg_right (add_le_add_right hfd (b.gapDamping P j)) hE.le
    have h₂ : (holderScale j : ℝ) * (holderGapBound j * (√(SeparatedPairBudget.farFactor Y Y₂) *
        b.farBase j) + holderGapBound j * (b.boxPoint j / √b.separation) + b.farDampingGap j *
          (holderGapBound j * (b.boxRatio j / √b.separation)) * energyThreshold) =
        holderScale j * holderGapBound j * (√(SeparatedPairBudget.farFactor Y Y₂) *
          b.farBase j + b.boxPoint j / √b.separation +
            b.farDampingGap j * (b.boxRatio j / √b.separation) * energyThreshold) := by
      ring
    have := mul_le_mul_of_nonneg_left hcross hμ
    linarith

/-- Select the first base of the older sufficient endpoint estimate without adding any
spatial supremum or requiring the bootstrap to store the optional endpoint prices. -/
theorem toSeparatedPairCertificates (tables : SeparatedEndpointTables P A v b rate Y Y₂)
    (domain : SeparatedPairDomain b.toSeparatedPairBudget Y Y₂)
    (secants : b.toSeparatedPairBudget.IsVelocityLipschitz P Y₂) :
    SeparatedPairCertificates P A v b.toSeparatedPairBudget rate Y Y₂ :=
  .of_component_secants domain secants fun j _ _ hsep _ hne ↦
    tables.upperPrincipal_le domain j hne hsep true

end SeparatedEndpointTables

end Boussinesq.BoundaryBlowup
