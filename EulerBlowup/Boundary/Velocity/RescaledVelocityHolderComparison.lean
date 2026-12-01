/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.RescaledVelocityComparison
public import EulerBlowup.Boundary.Velocity.RescaledVelocityHolder

/-!
# The two-point comparison of the 3D velocity of a source with its planar velocity

## Motivation

The Hölder part of the energy compares velocity gradients at two points. How far is the gradient
of the 3D velocity from the gradient of the planar velocity of the same vorticity in the
`1/2`-Hölder sense, with and without the weight `ψ₁`? The difference must again be small, of
the size `C_l S + C_l R` on a disc of radius `R` (step 2 of the Euler outline, the elliptic
estimates; question `bb-euler`).

## The idea

On the disc `|x| ≤ R` with `C_l R ≤ 1/512` (inside `B(0, R₄)`) the gradient of the 3D velocity
`u` of a rescaled stream `φ` and the gradient of the planar velocity `∇^⊥ψ` of a half-plane
stream `ψ` of the same vorticity `ω` differ by

`∂ₖu₀ - ∂ₖ(∇^⊥ψ)₀ = -(E w + F (w - 1)) + Lₖ`, `∂ₖu₁ - ∂ₖ(∇^⊥ψ)₁ = E' w + F' (w - 1) + L'ₖ`,

with `w = r^{-1/2}`, `E = ∂ₖ∂₁(P - ψ)`, `F = ∂ₖ∂₁ψ` (and `E'`, `F'` with `∂₀`), and the
lower-order parts `Lₖ`, `L'ₖ` of `RescaledVelocityHolder.lean`. Near `x`, `P - ψ` is the stream
of `Ω - ω` plus the correction `Ψ₂` (`nearStream_sub_eq`), and `w - 1 = O(C_l R)`,
`L = O(C_l R M)` on the disc. For `X₁` sources `E` is small with `‖Ω - ω‖_{X₁} ≲ C_l S M` by
(6.42); this gives the two-point forms of Part I, Sections 6.4.4 and 6.4.9 with the constant
`C M (C_l S + C_l R)`.

The two-point bound of such an expression is algebra: the increment of a product is the
increment of one factor times the other factor, plus the reverse. The Hölder and sup bounds of
`E` and `F` come from the two-point forms of the Hessian of a quadrant potential, `w` is
Lipschitz with the constant `8 C_l`, and a Lipschitz bound `C_l |x - z|` on the disc is at most
`2 C_l R |x - z|^{1/2}`.

## Main results

* `abs_weighted_sub_le_of_decomposition`: the two-point algebra of `s (E w + F (w - 1)) + L`
  with weights (**all** real numbers with the stated bounds); `abs_sub_le_of_decomposition` is
  its case without weights.
* `exists_rescaledVelocity_sub_planarStreamVelocity_holder`: for `X₁` sources, the unweighted
  form for `|x|, |z| ≤ 2` and the `ψ₁`-weighted form for `|x|, |z| ≥ 1`, with the constant
  `C M (C_l S + C_l R)` (**all** supported rescaled streams with `C_l (1 + S) < ν` and
  `‖ω‖_{X₁} ≤ M`, all half-plane streams `ψ` of `ω`, all `R ≥ 1` with `C_l R ≤ 1/512`).
* `exists_rescaledVelocity_sub_planarStreamVelocity_holder_of_mul`: for sources of the weighted
  class `‖|x|²/⟨x⟩² ω‖_{X₁} ≤ M` with a global `1/2`-Hölder bound `L` (the truncated profile, the
  finite-rank part), the unweighted form for all pairs of the disc and the `ψ₁`-weighted form for
  `|x|, |z| ≥ 1`, with `C (M + L) (C_l S + C_l R)`: here `E` is small in `C^{1/2}` by the Hölder
  form of (6.42) and by (6.60), and the weighted form follows from the unweighted one, the sup
  bounds and the Hölder bound of `ψ₁` beyond the unit circle.
* `hessian_streamCorrection_eq`: the Hessian of `Ψ₂` is `-a C_l² φ_xy(0) ∇²κ`.

## Relations

The germ of `P - ψ` (`nearStream_sub_eq`) is in `RescaledVelocityComparison.lean`. The
lower-order parts `lowerU`, `lowerV` with their increments, the Hölder bound of `∇²κ`
(`exists_holder_hessian_correctionProfile`), the two-point forms of the Hessian of an `X₁`
potential and the bounds of `ψ₁` outside the unit disc are in `RescaledVelocityHolder.lean`. The
source transfer (6.42) enters through `exists_mainSource_chain`
(`RescaledVelocityEstimates.lean`) and, in the weighted class, through
`exists_sourceNorm_weight_mainSource_sub_le` and `exists_abs_mainSource_sub_holder_le`
(`MainTermsWeighted.lean`); (6.60) is `exists_abs_hessian_sub_le_of_holder_of_mul`
(`HessianExpansion.lean`).

`Stability/InnerComparisons.lean` uses the `X₁` form. `Stability/FiniteRankNonlocalVelocity.lean`,
`Stability/PerturbationHolderComparison.lean` and `Stability/ProfileVelocityHolder.lean` use the
weighted form. This module is the Hölder counterpart of the pointwise comparison of
`RescaledVelocityComparison.lean`.

## What stays open

Nothing in this module. The thresholds and the constants are not computed. In the weighted class
the Hölder constant `L` of the vorticity and the bound `|ω(y)| ≤ M |y|` are hypotheses.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.42), (6.45)-(6.49), (6.62),
  Sections 6.4.4 and 6.4.9.
-/

@[expose] public section

noncomputable section

open Set Filter Metric IncompressibleFlow Boussinesq Boussinesq.BoundaryBlowup GreenFunction
open scoped Topology

open PDE (partialDeriv_const_smul partialDeriv_neg)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-- **The two-point algebra of the velocity-gradient difference**: for
`V = s (E w + F (w - 1)) + L` at `x` and `z` with `|s| = 1` and weights `p`, if the weighted
values of `E` and `F` are `e`- and `f`-Hölder and bounded, `w` is `8 C_l`-Lipschitz, bounded by
`2` with `|w(x) - 1| ≤ 2 C_l R`, and `L` is `20 A C_l`-Lipschitz with `|L(x)| ≤ 20 A C_l R`, then
`|p(x) V(x) - p(z) V(z)| ≤ (18 e + (18 f + 8080 A) C_l R) |x - z|^{1/2}`.

Both comparison theorems of this module apply it to each entry of the velocity gradient, so the
analysis is reduced to the bounds of `E`, `F`, `w` and `L`. Proof: the difference is split into
three groups, one for each of `E w`, `F (w - 1)` and `L`, and in each group the increment of a
product is bounded factor by factor. -/
theorem abs_weighted_sub_le_of_decomposition {s px pz Ex Ez Fx Fz wx wz Lx Lz e f A c R d : ℝ}
    (hs : |s| = 1) (he : 0 ≤ e) (hf : 0 ≤ f) (hA : 0 ≤ A) (hcR : c * R ≤ 1)
    (hE : |px * Ex - pz * Ez| ≤ e * d ^ (1 / 2 : ℝ)) (hE0 : |pz * Ez| ≤ e)
    (hF : |px * Fx - pz * Fz| ≤ f * d ^ (1 / 2 : ℝ)) (hF0 : |pz * Fz| ≤ f)
    (hw : |wx - wz| ≤ 8 * c * d) (hwx : |wx| ≤ 2) (hw1 : |wx - 1| ≤ 2 * (c * R))
    (hL : |Lx - Lz| ≤ 20 * A * c * d) (hLx : |Lx| ≤ 20 * A * (c * R))
    (hp : |px - pz| ≤ 400 * d ^ (1 / 2 : ℝ)) (hpz : |pz| ≤ 2)
    (hcd : c * d ≤ 2 * (c * R) * d ^ (1 / 2 : ℝ)) :
    |px * (s * (Ex * wx + Fx * (wx - 1)) + Lx) - pz * (s * (Ez * wz + Fz * (wz - 1)) + Lz)| ≤
      (18 * e + (18 * f + 8080 * A) * (c * R)) * d ^ (1 / 2 : ℝ) := by
  set q := d ^ (1 / 2 : ℝ) with hq
  have hq0 : 0 ≤ q := by
    rw [hq]
    rcases le_or_gt 0 d with hd | hd
    · exact Real.rpow_nonneg hd _
    · have : 0 ≤ |px - pz| := abs_nonneg _
      have h0 : 0 ≤ 400 * q := this.trans hp
      linarith
  -- the difference as three groups: the terms with `E w`, with `F (w - 1)` and with `L`
  have e1 : px * (s * (Ex * wx + Fx * (wx - 1)) + Lx) - pz * (s * (Ez * wz + Fz * (wz - 1)) + Lz) =
      s * ((px * Ex - pz * Ez) * wx + pz * Ez * (wx - wz)) +
        s * ((px * Fx - pz * Fz) * (wx - 1) + pz * Fz * (wx - wz)) +
        ((px - pz) * Lx + pz * (Lx - Lz)) := by ring
  rw [e1]
  -- the first group: the Hölder bound of the weighted `E` times `|w| ≤ 2`, and the sup bound of
  -- the weighted `E` times the increment of `w`
  have T1 : |(px * Ex - pz * Ez) * wx + pz * Ez * (wx - wz)| ≤
      2 * e * q + 16 * e * (c * R) * q := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 := mul_le_mul hE hwx (abs_nonneg _) (by positivity)
    have a2 := mul_le_mul hE0 (hw.trans (by linarith : 8 * c * d ≤ 8 * (2 * (c * R) * q)))
      (abs_nonneg _) he
    nlinarith
  -- the second group: here the factor `w - 1` is of size `C_l R`
  have T2 : |(px * Fx - pz * Fz) * (wx - 1) + pz * Fz * (wx - wz)| ≤ 18 * f * (c * R) * q := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 := mul_le_mul hF hw1 (abs_nonneg _) (by positivity)
    have a2 := mul_le_mul hF0 (hw.trans (by linarith : 8 * c * d ≤ 8 * (2 * (c * R) * q)))
      (abs_nonneg _) hf
    nlinarith
  -- the third group: the Hölder bound of the weight times `|L|`, and the weight times the
  -- increment of `L`
  have T3 : |(px - pz) * Lx + pz * (Lx - Lz)| ≤ 8080 * A * (c * R) * q := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 := mul_le_mul hp hLx (abs_nonneg _) (by positivity)
    have a2 := mul_le_mul hpz (hL.trans (by nlinarith : 20 * A * c * d ≤
      20 * A * (2 * (c * R) * q))) (abs_nonneg _) (by norm_num)
    nlinarith
  calc _ ≤ |s * ((px * Ex - pz * Ez) * wx + pz * Ez * (wx - wz))| +
        |s * ((px * Fx - pz * Fz) * (wx - 1) + pz * Fz * (wx - wz))| +
        |(px - pz) * Lx + pz * (Lx - Lz)| := abs_add_three _ _ _
    _ = |(px * Ex - pz * Ez) * wx + pz * Ez * (wx - wz)| +
        |(px * Fx - pz * Fz) * (wx - 1) + pz * Fz * (wx - wz)| +
        |(px - pz) * Lx + pz * (Lx - Lz)| := by rw [abs_mul, abs_mul, hs, one_mul, one_mul]
    _ ≤ 2 * e * q + 16 * e * (c * R) * q + 18 * f * (c * R) * q + 8080 * A * (c * R) * q := by
        linarith
    _ ≤ (18 * e + (18 * f + 8080 * A) * (c * R)) * q := by
        have : 16 * e * (c * R) * q ≤ 16 * e * q := by
          have := mul_le_mul_of_nonneg_left hcR (by positivity : 0 ≤ 16 * e)
          nlinarith
        nlinarith

/-- The unweighted form of `abs_weighted_sub_le_of_decomposition`. -/
theorem abs_sub_le_of_decomposition {s Ex Ez Fx Fz wx wz Lx Lz e f A c R d : ℝ}
    (hs : |s| = 1) (he : 0 ≤ e) (hf : 0 ≤ f) (hA : 0 ≤ A) (hcR : c * R ≤ 1)
    (hE : |Ex - Ez| ≤ e * d ^ (1 / 2 : ℝ)) (hE0 : |Ez| ≤ e)
    (hF : |Fx - Fz| ≤ f * d ^ (1 / 2 : ℝ)) (hF0 : |Fz| ≤ f)
    (hw : |wx - wz| ≤ 8 * c * d) (hwx : |wx| ≤ 2) (hw1 : |wx - 1| ≤ 2 * (c * R))
    (hL : |Lx - Lz| ≤ 20 * A * c * d) (hLx : |Lx| ≤ 20 * A * (c * R))
    (hq : 0 ≤ d ^ (1 / 2 : ℝ)) (hcd : c * d ≤ 2 * (c * R) * d ^ (1 / 2 : ℝ)) :
    |(s * (Ex * wx + Fx * (wx - 1)) + Lx) - (s * (Ez * wz + Fz * (wz - 1)) + Lz)| ≤
      (18 * e + (18 * f + 8080 * A) * (c * R)) * d ^ (1 / 2 : ℝ) := by
  have h := abs_weighted_sub_le_of_decomposition (px := 1) (pz := 1) hs he hf hA hcR
    (by simpa only [one_mul] using hE) (by simpa only [one_mul] using hE0)
    (by simpa only [one_mul] using hF) (by simpa only [one_mul] using hF0) hw hwx hw1 hL hLx
    (by rw [sub_self, abs_zero]; positivity) (by norm_num) hcd
  simpa only [one_mul] using h

/-- The second derivatives of the correction `Ψ₂ = -a C_l² φ_xy(0) κ`. -/
theorem hessian_streamCorrection_eq (c : ℝ) (φ : ℝ^2 → ℝ) (i k : Fin 2) (y : ℝ^2) :
    (∂[k] (∂[i] (streamCorrection c φ))) y =
      -(3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0) *
        (∂[k] (∂[i] correctionProfile)) y := by
  set a := -(3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0)
  have h1 : ∂[i] (streamCorrection c φ) = fun y ↦ a * (∂[i] correctionProfile) y := by
    funext y
    exact partialDeriv_const_smul a (f := correctionProfile)
  rw [h1]
  exact partialDeriv_const_smul a (f := ∂[i] correctionProfile)

/-- The horizontal velocity gradient difference as `-(E w + F (w - 1)) + Lₖ`. -/
private theorem velocityGradient_sub_eq_zero {c S : ℝ} {ω φ ψ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S ω φ) (hψ : IsHalfPlaneStream ω ψ)
    (hω : IsHalfPlaneStream ω (quadrantPotential ω))
    (hΩ : IsHalfPlaneStream (mainSource c ω φ) (quadrantPotential (mainSource c ω φ)))
    (hD : IsHalfPlaneStream (fun z ↦ mainSource c ω φ z - ω z)
      (quadrantPotential (fun z ↦ mainSource c ω φ z - ω z)))
    {y : ℝ^2} (hy1 : 0 < y 1) (hyR : ‖y‖ < cutoffRadius c 4) (k : Fin 2) :
    (∂[k] fun y ↦ rescaledVelocity c φ y 0) y - (∂[k] fun y ↦ planarStreamVelocity ψ y 0) y =
      -1 * (((∂[k] (∂[(1 : Fin 2)]
            (quadrantPotential (fun z ↦ mainSource c ω φ z - ω z)))) y +
          (∂[k] (∂[(1 : Fin 2)] (streamCorrection c φ))) y) * inverseFactor c y +
        (∂[k] (∂[(1 : Fin 2)] (quadrantPotential ω))) y * (inverseFactor c y - 1)) +
        lowerU c φ k y := by
  obtain ⟨hcmp, -, hψd2, -⟩ := nearStream_sub_eq hS hψ hω hΩ hD hy1
  have h1 := (hcmp 1).2 k
  have h2 := hψd2 1 k
  have hpv : (∂[k] fun y ↦ planarStreamVelocity ψ y 0) y = -(∂[k] (∂[(1 : Fin 2)] ψ)) y := by
    have : (fun y ↦ planarStreamVelocity ψ y 0) = -(∂[(1 : Fin 2)] ψ) := by
      funext y; simp
    rw [this, partialDeriv_neg]
  rw [partialDeriv_rescaledVelocity_zero_eq_lower hS.scale_pos hS.stream.contDiff hyR k, hpv]
  linear_combination (-(inverseFactor c y)) * h1 + (1 - inverseFactor c y) * h2

/-- The vertical velocity gradient difference as `E' w + F' (w - 1) + L'ₖ`. -/
private theorem velocityGradient_sub_eq_one {c S : ℝ} {ω φ ψ : ℝ^2 → ℝ}
    (hS : IsSupportedRescaledStream c S ω φ) (hψ : IsHalfPlaneStream ω ψ)
    (hω : IsHalfPlaneStream ω (quadrantPotential ω))
    (hΩ : IsHalfPlaneStream (mainSource c ω φ) (quadrantPotential (mainSource c ω φ)))
    (hD : IsHalfPlaneStream (fun z ↦ mainSource c ω φ z - ω z)
      (quadrantPotential (fun z ↦ mainSource c ω φ z - ω z)))
    {y : ℝ^2} (hy1 : 0 < y 1) (hyR : ‖y‖ < cutoffRadius c 4) (k : Fin 2) :
    (∂[k] fun y ↦ rescaledVelocity c φ y 1) y - (∂[k] fun y ↦ planarStreamVelocity ψ y 1) y =
      1 * (((∂[k] (∂[(0 : Fin 2)]
            (quadrantPotential (fun z ↦ mainSource c ω φ z - ω z)))) y +
          (∂[k] (∂[(0 : Fin 2)] (streamCorrection c φ))) y) * inverseFactor c y +
        (∂[k] (∂[(0 : Fin 2)] (quadrantPotential ω))) y * (inverseFactor c y - 1)) +
        lowerV c φ k y := by
  obtain ⟨hcmp, -, hψd2, -⟩ := nearStream_sub_eq hS hψ hω hΩ hD hy1
  have h1 := (hcmp 0).2 k
  have h2 := hψd2 0 k
  have hpv : (∂[k] fun y ↦ planarStreamVelocity ψ y 1) y = (∂[k] (∂[(0 : Fin 2)] ψ)) y := by
    have : (fun y ↦ planarStreamVelocity ψ y 1) = ∂[(0 : Fin 2)] ψ := by
      funext y; simp
    rw [this]
  rw [partialDeriv_rescaledVelocity_one_eq_lower hS.scale_pos hS.stream.contDiff hyR k, hpv]
  linear_combination inverseFactor c y * h1 + (inverseFactor c y - 1) * h2

/-- **Two-point bounds of the Hessian of an `X₁` potential plus a multiple of `∇²κ`**: for
`G = ∂ₖ∂ᵢΨ + a ∂ₖ∂ᵢκ`, `Ψ = quadrantPotential f`, `‖f‖_{X₁} ≤ M`, `|a| ≤ B`: the unweighted
two-point and sup bounds for `|x|, |z| ≤ 2` and the `ψ₁`-weighted ones for `|x|, |z| ≥ 1`, all
with `C (M + B)`. -/
private theorem exists_hessian_add_correction_bounds : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃f : ℝ^2 → ℝ⦄ ⦃M a B : ℝ⦄, IsSource f M → |a| ≤ B → ∀ (i k : Fin 2) (x z : ℝ^2),
      0 < x 1 → 0 < z 1 →
      (‖x‖ ≤ 2 → ‖z‖ ≤ 2 →
        |((∂[k] (∂[i] (quadrantPotential f))) x + a * (∂[k] (∂[i] correctionProfile)) x) -
            ((∂[k] (∂[i] (quadrantPotential f))) z + a * (∂[k] (∂[i] correctionProfile)) z)| ≤
          C * (M + B) * ‖x - z‖ ^ (1 / 2 : ℝ) ∧
        |(∂[k] (∂[i] (quadrantPotential f))) z + a * (∂[k] (∂[i] correctionProfile)) z| ≤
          C * (M + B)) ∧
      (1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
        |holderWeight 0 x * ((∂[k] (∂[i] (quadrantPotential f))) x +
              a * (∂[k] (∂[i] correctionProfile)) x) -
            holderWeight 0 z * ((∂[k] (∂[i] (quadrantPotential f))) z +
              a * (∂[k] (∂[i] correctionProfile)) z)| ≤
          C * (M + B) * ‖x - z‖ ^ (1 / 2 : ℝ) ∧
        |holderWeight 0 z * ((∂[k] (∂[i] (quadrantPotential f))) z +
            a * (∂[k] (∂[i] correctionProfile)) z)| ≤ C * (M + B)) := by
  obtain ⟨Cd, hCd, hdec⟩ := exists_decay_of_source
  obtain ⟨Cn, hCn, hnear⟩ := exists_abs_hessian_sub_le_of_norm_le_two
  obtain ⟨Cf, hCf, hfar⟩ := exists_abs_weighted_hessian_sub_le_of_one_le
  obtain ⟨K, hK, hκ⟩ := exists_holder_hessian_correctionProfile
  refine ⟨Cn + Cf + 2 * Cd + 402 * K, by positivity,
    fun f M a B h ha i k x z hx hz ↦ ⟨fun hx2 hz2 ↦ ?_, fun hx1 hz1 ↦ ?_⟩⟩
  all_goals
    have hM := h.nonneg
    have hB : 0 ≤ B := (abs_nonneg a).trans ha
    have hq : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
    have hsup : |(∂[k] (∂[i] (quadrantPotential f))) z| ≤ Cd * M :=
      ((hdec h z hz).1 i k).trans (mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by norm_num)))
    have hκz : |a * (∂[k] (∂[i] correctionProfile)) z| ≤ B * K := by
      rw [abs_mul]; exact mul_le_mul ha (hκ i k z z).1 (abs_nonneg _) hB
  · have h1 := hnear h i k x z hx hz hx2 hz2
    have h2 : |a * (∂[k] (∂[i] correctionProfile)) x - a * (∂[k] (∂[i] correctionProfile)) z| ≤
        B * (K * ‖x - z‖ ^ (1 / 2 : ℝ)) := by
      rw [← mul_sub, abs_mul]; exact mul_le_mul ha (hκ i k x z).2 (abs_nonneg _) hB
    constructor
    · calc _ = |((∂[k] (∂[i] (quadrantPotential f))) x - (∂[k] (∂[i] (quadrantPotential f))) z) +
            (a * (∂[k] (∂[i] correctionProfile)) x - a * (∂[k] (∂[i] correctionProfile)) z)| := by
            ring_nf
        _ ≤ Cn * M * ‖x - z‖ ^ (1 / 2 : ℝ) + B * (K * ‖x - z‖ ^ (1 / 2 : ℝ)) :=
            (abs_add_le _ _).trans (add_le_add h1 h2)
        _ ≤ (Cn + Cf + 2 * Cd + 402 * K) * (M + B) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
            have e : (Cn + Cf + 2 * Cd + 402 * K) * (M + B) * ‖x - z‖ ^ (1 / 2 : ℝ) =
                Cn * M * ‖x - z‖ ^ (1 / 2 : ℝ) + B * (K * ‖x - z‖ ^ (1 / 2 : ℝ)) +
                  ((Cf + 2 * Cd + 402 * K) * M + (Cn + Cf + 2 * Cd + 401 * K) * B) *
                    ‖x - z‖ ^ (1 / 2 : ℝ) := by ring
            rw [e]
            have : 0 ≤ ((Cf + 2 * Cd + 402 * K) * M + (Cn + Cf + 2 * Cd + 401 * K) * B) *
                ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
            linarith only [this]
    · calc _ ≤ |(∂[k] (∂[i] (quadrantPotential f))) z| +
            |a * (∂[k] (∂[i] correctionProfile)) z| := abs_add_le _ _
        _ ≤ Cd * M + B * K := add_le_add hsup hκz
        _ ≤ (Cn + Cf + 2 * Cd + 402 * K) * (M + B) := by
            have e : (Cn + Cf + 2 * Cd + 402 * K) * (M + B) = Cd * M + B * K +
                ((Cn + Cf + Cd + 402 * K) * M + (Cn + Cf + 2 * Cd + 401 * K) * B) := by ring
            rw [e]
            have : 0 ≤ (Cn + Cf + Cd + 402 * K) * M + (Cn + Cf + 2 * Cd + 401 * K) * B := by
              positivity
            linarith only [this]
  · have h1 := hfar h i k x z hx hz hx1 hz1
    have hp := abs_holderWeight_zero_sub_le_sqrt hx1 hz1
    have hpz := holderWeight_zero_le_two hz1
    have hpz0 := holderWeight_zero_nonneg z
    have h2 : |holderWeight 0 x * (a * (∂[k] (∂[i] correctionProfile)) x) -
        holderWeight 0 z * (a * (∂[k] (∂[i] correctionProfile)) z)| ≤
        B * (402 * K * ‖x - z‖ ^ (1 / 2 : ℝ)) := by
      rw [show holderWeight 0 x * (a * (∂[k] (∂[i] correctionProfile)) x) -
          holderWeight 0 z * (a * (∂[k] (∂[i] correctionProfile)) z) =
        a * ((holderWeight 0 x - holderWeight 0 z) * (∂[k] (∂[i] correctionProfile)) x +
          holderWeight 0 z * ((∂[k] (∂[i] correctionProfile)) x -
            (∂[k] (∂[i] correctionProfile)) z)) by ring, abs_mul]
      refine mul_le_mul ha ?_ (abs_nonneg _) hB
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hpz0]
      have a1 := mul_le_mul hp (hκ i k x x).1 (abs_nonneg _) (by positivity)
      have a2 := mul_le_mul hpz (hκ i k x z).2 (abs_nonneg _) (by norm_num)
      linarith only [a1, a2]
    constructor
    · calc _ = |(holderWeight 0 x * (∂[k] (∂[i] (quadrantPotential f))) x -
              holderWeight 0 z * (∂[k] (∂[i] (quadrantPotential f))) z) +
            (holderWeight 0 x * (a * (∂[k] (∂[i] correctionProfile)) x) -
              holderWeight 0 z * (a * (∂[k] (∂[i] correctionProfile)) z))| := by ring_nf
        _ ≤ Cf * M * ‖x - z‖ ^ (1 / 2 : ℝ) + B * (402 * K * ‖x - z‖ ^ (1 / 2 : ℝ)) :=
            (abs_add_le _ _).trans (add_le_add h1 h2)
        _ ≤ (Cn + Cf + 2 * Cd + 402 * K) * (M + B) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
            have e : (Cn + Cf + 2 * Cd + 402 * K) * (M + B) * ‖x - z‖ ^ (1 / 2 : ℝ) =
                Cf * M * ‖x - z‖ ^ (1 / 2 : ℝ) + B * (402 * K * ‖x - z‖ ^ (1 / 2 : ℝ)) +
                  ((Cn + 2 * Cd + 402 * K) * M + (Cn + Cf + 2 * Cd) * B) *
                    ‖x - z‖ ^ (1 / 2 : ℝ) := by ring
            rw [e]
            have : 0 ≤ ((Cn + 2 * Cd + 402 * K) * M + (Cn + Cf + 2 * Cd) * B) *
                ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
            linarith only [this]
    · rw [abs_mul, abs_of_nonneg hpz0]
      calc holderWeight 0 z * |(∂[k] (∂[i] (quadrantPotential f))) z +
            a * (∂[k] (∂[i] correctionProfile)) z|
          ≤ 2 * (Cd * M + B * K) :=
            mul_le_mul hpz ((abs_add_le _ _).trans (add_le_add hsup hκz)) (abs_nonneg _)
              (by norm_num)
        _ ≤ (Cn + Cf + 2 * Cd + 402 * K) * (M + B) := by
            have e : (Cn + Cf + 2 * Cd + 402 * K) * (M + B) = 2 * (Cd * M + B * K) +
                ((Cn + Cf + 402 * K) * M + (Cn + Cf + 2 * Cd + 400 * K) * B) := by ring
            rw [e]
            have : 0 ≤ (Cn + Cf + 402 * K) * M + (Cn + Cf + 2 * Cd + 400 * K) * B := by
              positivity
            linarith only [this]

/-- The distance facts of the disc of radius `R ≥ 1`: `C_l |x - z| ≤ 2 C_l R |x - z|^{1/2}`. -/
private theorem mul_dist_le_of_norm_le {c R : ℝ} (hc : 0 ≤ c) (hR1 : 1 ≤ R) {x z : ℝ^2}
    (hxR : ‖x‖ ≤ R) (hzR : ‖z‖ ≤ R) :
    c * ‖x - z‖ ≤ 2 * (c * R) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
  have hd0 : 0 ≤ ‖x - z‖ := norm_nonneg _
  have hq0 : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hd0 _
  have hd2R : ‖x - z‖ ≤ 2 * R := (norm_sub_le x z).trans (by linarith)
  have hdq : ‖x - z‖ = ‖x - z‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add' hd0 (by norm_num)]; norm_num
  have hq2R : ‖x - z‖ ^ (1 / 2 : ℝ) ≤ 2 * R := by
    have h1 : ‖x - z‖ ^ (1 / 2 : ℝ) ≤ (2 * R) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hd0 hd2R (by norm_num)
    have h2 : (2 * R) ^ (1 / 2 : ℝ) ≤ 2 * R := by
      have : 1 ≤ 2 * R := by linarith
      calc (2 * R) ^ (1 / 2 : ℝ) ≤ (2 * R) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le this (by norm_num)
        _ = 2 * R := Real.rpow_one _
    exact h1.trans h2
  have h := mul_le_mul_of_nonneg_left hq2R (mul_nonneg hc hq0)
  calc c * ‖x - z‖ = c * ‖x - z‖ ^ (1 / 2 : ℝ) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
        rw [mul_assoc, ← hdq]
    _ ≤ c * ‖x - z‖ ^ (1 / 2 : ℝ) * (2 * R) := h
    _ = 2 * (c * R) * ‖x - z‖ ^ (1 / 2 : ℝ) := by ring

/-- **The two-point comparison of the 3D velocity of an `X₁` source with the planar velocity of
its half-plane streams**, Part I, Sections 6.4.4 and 6.4.9 with (6.62): there are `ν > 0` and `C`
such that for a rescaled stream `φ` of `ω` with support size `S`, `C_l (1 + S) < ν`,
`‖ω‖_{X₁} ≤ M`, every half-plane stream `ψ` of `ω`, and `R ≥ 1` with `C_l R ≤ 1/512`, at points
`x`, `z` of the open upper half-plane in the disc of radius `R` the gradients `∂ₖ(u - ∇^⊥ψ)ⱼ`
satisfy the unweighted two-point bound for `|x|, |z| ≤ 2` and the `ψ₁`-weighted one for
`|x|, |z| ≥ 1`, both with `C M (C_l S + C_l R) |x - z|^{1/2}`.

It is the Hölder form of the statement that the cylinder is a small perturbation of the
half-plane. Proof: each entry is `±(E w + F (w - 1)) + L` with `E` a second derivative of the
potential of `Ω - ω` plus a multiple of `∇²κ` and `F` a second derivative of the potential of
`ω`; `E` is small by (6.42), and `abs_weighted_sub_le_of_decomposition` gives the bound. -/
theorem exists_rescaledVelocity_sub_planarStreamVelocity_holder :
    ∃ ν C : ℝ, 0 < ν ∧ 0 ≤ C ∧ ∀ ⦃c S M R : ℝ⦄ ⦃ω φ ψ : ℝ^2 → ℝ⦄,
      IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν → 0 ≤ M →
      sourceNorm ω ≤ ENNReal.ofReal M → IsHalfPlaneStream ω ψ → 1 ≤ R → c * R ≤ 1 / 512 →
      ∀ x z : ℝ^2, 0 < x 1 → 0 < z 1 → ‖x‖ ≤ R → ‖z‖ ≤ R → ∀ k j : Fin 2,
        (‖x‖ ≤ 2 → ‖z‖ ≤ 2 →
          |((∂[k] fun y ↦ rescaledVelocity c φ y j) x -
              (∂[k] fun y ↦ planarStreamVelocity ψ y j) x) -
            ((∂[k] fun y ↦ rescaledVelocity c φ y j) z -
              (∂[k] fun y ↦ planarStreamVelocity ψ y j) z)| ≤
            C * M * (c * S + c * R) * ‖x - z‖ ^ (1 / 2 : ℝ)) ∧
        (1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
          |holderWeight 0 x * ((∂[k] fun y ↦ rescaledVelocity c φ y j) x -
              (∂[k] fun y ↦ planarStreamVelocity ψ y j) x) -
            holderWeight 0 z * ((∂[k] fun y ↦ rescaledVelocity c φ y j) z -
              (∂[k] fun y ↦ planarStreamVelocity ψ y j) z)| ≤
            C * M * (c * S + c * R) * ‖x - z‖ ^ (1 / 2 : ℝ)) := by
  obtain ⟨ν, C₁, hν, hν32, hC₁, hchain⟩ := exists_mainSource_chain
  obtain ⟨C₀, hC₀1, hcon⟩ := exists_velocityHolder_constants
  obtain ⟨CH, hCH, hhess⟩ := exists_hessian_add_correction_bounds
  have hC₀ : 0 ≤ C₀ := by linarith
  refine ⟨ν, 36 * CH * C₁ + 18 * CH + 8080 * (C₀ * C₁), hν, by positivity,
    fun c S M R ω φ ψ hS hcS hM0 hω hψ hR1 hcR x z hx1 hz1 hxR hzR k j ↦ ?_⟩
  have hc := hS.scale_pos
  have hφ := hS.stream.contDiff
  have hc1 : c ≤ 1 := hS.scale_le_one hν32 hcS
  have hS1 := hS.one_le
  obtain ⟨hφxy, -, hΩ, hdiff⟩ := hchain hS hcS hM0 hω
  have hωs : IsSource ω M := hS.isSource hM0 hω
  have hDs : IsSource (fun y ↦ mainSource c ω φ y - ω y) (C₁ * c * S * M) := by
    refine ⟨by positivity, (continuous_mainSource hS).continuousOn.sub
      hS.continuous.continuousOn, fun y hy ↦ ?_, hdiff⟩
    rw [mainSource_coordinateReflection hS hy, hS.odd y hy]
    ring
  obtain ⟨hN, -, -, -⟩ := hcon hS hc1 hΩ
  have hA0 : 0 ≤ C₀ * (C₁ * M) := by positivity
  -- the disc lies in `B(0, R₄)`
  have hR4 : ∀ y : ℝ^2, ‖y‖ ≤ R → ‖y‖ < cutoffRadius c 4 := by
    intro y hy
    have h2 : c * cutoffRadius c 4 = 1 / 256 := by rw [mul_cutoffRadius hc.ne']; norm_num
    have h3 : c * ‖y‖ < c * cutoffRadius c 4 := by
      have := mul_le_mul_of_nonneg_left hy hc.le; linarith
    exact lt_of_mul_lt_mul_left h3 hc.le
  have hxR4 := hR4 x hxR
  have hzR4 := hR4 z hzR
  -- the coefficient of the correction
  have hκc : |-(3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0)| ≤
      C₁ * M * (c * S) := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
      abs_of_pos (by positivity : 0 < c ^ 2)]
    have hc2 : c ^ 2 ≤ c * S := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hc1.trans hS1) hc.le
    have h1 := mul_le_mul hc2 hφxy (abs_nonneg _) (by positivity)
    calc 3 / 4 * c ^ 2 * |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0|
        ≤ c ^ 2 * |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0| := by
          have : 0 ≤ c ^ 2 * |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0| := by positivity
          linarith only [this]
      _ ≤ c * S * (C₁ * M) := h1
      _ = C₁ * M * (c * S) := by ring
  -- the factor `w` and the lower-order parts
  obtain ⟨hwx0, hwx2, -⟩ := inverseFactor_bounds hc hxR4
  have hwx : |inverseFactor c x| ≤ 2 := by rw [abs_of_pos hwx0]; exact hwx2
  have hw1 : |inverseFactor c x - 1| ≤ 2 * (c * R) := by
    refine (abs_inverseFactor_sub_one_le_of_norm_lt hc hxR4 hx1.le).trans ?_
    have h : x 1 ≤ R :=
      ((le_abs_self _).trans (by simpa using PiLp.norm_apply_le x 1 : |x 1| ≤ ‖x‖)).trans hxR
    have := mul_le_mul_of_nonneg_left h hc.le
    linarith only [this]
  have hw := (abs_increments_le hc hφ hN hx1 hxR4 hz1 hzR4 k).2.2.1
  obtain ⟨hLU, hLV, -, -⟩ := abs_lower_sub_le hc hφ hA0 hN hx1 hxR4 hz1 hzR4 k
  obtain ⟨hLUx, hLVx⟩ := abs_lower_le_mul_norm hc hA0 hN hx1 hxR4 k
  have hcx : 20 * (C₀ * (C₁ * M)) * c * ‖x‖ ≤ 20 * (C₀ * (C₁ * M)) * (c * R) := by
    have := mul_le_mul_of_nonneg_left hxR (by positivity : 0 ≤ 20 * (C₀ * (C₁ * M)) * c)
    calc _ ≤ 20 * (C₀ * (C₁ * M)) * c * R := this
      _ = _ := by ring
  have hLV' : |lowerV c φ k x - lowerV c φ k z| ≤ 20 * (C₀ * (C₁ * M)) * c * ‖x - z‖ := by
    have : 0 ≤ (C₀ * (C₁ * M)) * c * ‖x - z‖ := by positivity
    linarith only [hLV, this]
  have hcd := mul_dist_le_of_norm_le hc.le hR1 hxR hzR
  have hcR1 : c * R ≤ 1 := by linarith
  have hq0 : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
  -- the constant
  set e := CH * (C₁ * c * S * M + C₁ * M * (c * S)) with hedef
  set f := CH * M with hfdef
  have he0 : 0 ≤ e := by rw [hedef]; positivity
  have hf0 : 0 ≤ f := by rw [hfdef]; positivity
  have hfin : (18 * e + (18 * f + 8080 * (C₀ * (C₁ * M))) * (c * R)) * ‖x - z‖ ^ (1 / 2 : ℝ) ≤
      (36 * CH * C₁ + 18 * CH + 8080 * (C₀ * C₁)) * M * (c * S + c * R) *
        ‖x - z‖ ^ (1 / 2 : ℝ) := by
    have key : (36 * CH * C₁ + 18 * CH + 8080 * (C₀ * C₁)) * M * (c * S + c * R) *
          ‖x - z‖ ^ (1 / 2 : ℝ) -
        (18 * e + (18 * f + 8080 * (C₀ * (C₁ * M))) * (c * R)) * ‖x - z‖ ^ (1 / 2 : ℝ) =
        (36 * CH * C₁ * M * (c * R) + (18 * CH + 8080 * (C₀ * C₁)) * M * (c * S)) *
          ‖x - z‖ ^ (1 / 2 : ℝ) := by
      rw [hedef, hfdef]; ring
    have : 0 ≤ (36 * CH * C₁ * M * (c * R) + (18 * CH + 8080 * (C₀ * C₁)) * M * (c * S)) *
        ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
    linarith only [key, this]
  -- the identities and the Hessian bounds
  have hκe := fun (i : Fin 2) (y : ℝ^2) ↦ hessian_streamCorrection_eq c φ i k y
  have hE := fun i : Fin 2 ↦ hhess hDs hκc i k x z hx1 hz1
  have hF := fun i : Fin 2 ↦ hhess hωs (a := 0) (B := 0) (by simp) i k x z hx1 hz1
  simp only [zero_mul, add_zero] at hF
  have hV0 := fun (y : ℝ^2) (hy1 : 0 < y 1) (hyR : ‖y‖ < cutoffRadius c 4) ↦
    velocityGradient_sub_eq_zero hS hψ hωs.isHalfPlaneStream hΩ.isHalfPlaneStream
      hDs.isHalfPlaneStream hy1 hyR k
  have hV1 := fun (y : ℝ^2) (hy1 : 0 < y 1) (hyR : ‖y‖ < cutoffRadius c 4) ↦
    velocityGradient_sub_eq_one hS hψ hωs.isHalfPlaneStream hΩ.isHalfPlaneStream
      hDs.isHalfPlaneStream hy1 hyR k
  simp only [hκe] at hV0 hV1
  have hpz : 1 ≤ ‖z‖ → |holderWeight 0 z| ≤ 2 := fun hz' ↦ by
    rw [abs_of_nonneg (holderWeight_zero_nonneg z)]; exact holderWeight_zero_le_two hz'
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]
    refine ⟨fun hx2 hz2 ↦ ?_, fun hx' hz' ↦ ?_⟩
    · rw [hV0 x hx1 hxR4, hV0 z hz1 hzR4]
      obtain ⟨hE1, hE0⟩ := (hE 1).1 hx2 hz2
      obtain ⟨hF1, hF0⟩ := (hF 1).1 hx2 hz2
      exact (abs_sub_le_of_decomposition (by norm_num) he0 hf0 hA0 hcR1 hE1 hE0 hF1 hF0 hw hwx
        hw1 hLU (hLUx.trans hcx) hq0 hcd).trans hfin
    · rw [hV0 x hx1 hxR4, hV0 z hz1 hzR4]
      obtain ⟨hE1, hE0⟩ := (hE 1).2 hx' hz'
      obtain ⟨hF1, hF0⟩ := (hF 1).2 hx' hz'
      exact (abs_weighted_sub_le_of_decomposition (by norm_num) he0 hf0 hA0 hcR1 hE1 hE0 hF1 hF0
        hw hwx hw1 hLU (hLUx.trans hcx) (abs_holderWeight_zero_sub_le_sqrt hx' hz') (hpz hz')
        hcd).trans hfin
  · simp only [Fin.mk_one, Fin.isValue]
    refine ⟨fun hx2 hz2 ↦ ?_, fun hx' hz' ↦ ?_⟩
    · rw [hV1 x hx1 hxR4, hV1 z hz1 hzR4]
      obtain ⟨hE1, hE0⟩ := (hE 0).1 hx2 hz2
      obtain ⟨hF1, hF0⟩ := (hF 0).1 hx2 hz2
      exact (abs_sub_le_of_decomposition (by norm_num) he0 hf0 hA0 hcR1 hE1 hE0 hF1 hF0 hw hwx
        hw1 hLV' (hLVx.trans hcx) hq0 hcd).trans hfin
    · rw [hV1 x hx1 hxR4, hV1 z hz1 hzR4]
      obtain ⟨hE1, hE0⟩ := (hE 0).2 hx' hz'
      obtain ⟨hF1, hF0⟩ := (hF 0).2 hx' hz'
      exact (abs_weighted_sub_le_of_decomposition (by norm_num) he0 hf0 hA0 hcR1 hE1 hE0 hF1 hF0
        hw hwx hw1 hLV' (hLVx.trans hcx) (abs_holderWeight_zero_sub_le_sqrt hx' hz') (hpz hz')
        hcd).trans hfin

/-! ### Sources of the weighted class with a Hölder bound -/

/-- **Two-point bounds of the Hessian of a potential of the weighted class plus a multiple of
`∇²κ`**: for `G = ∂ₖ∂ᵢΨ + a ∂ₖ∂ᵢκ`, `Ψ = quadrantPotential f`, `‖w₂ f‖_{X₁} ≤ M`, `f` globally
`1/2`-Hölder with constant `L` on the closed half-plane and `|a| ≤ B`: the unweighted two-point and
sup bounds at all points of the open half-plane, and the `ψ₁`-weighted ones for `|x|, |z| ≥ 1`
(from the unweighted ones, `ψ₁ ≤ 2` and the Hölder bound of `ψ₁` there), all with
`C (M + L + B)`. -/
private theorem exists_hessian_add_correction_bounds_of_mul : ∃ C : ℝ, 0 ≤ C ∧
    ∀ ⦃f : ℝ^2 → ℝ⦄ ⦃M L a B : ℝ⦄, 0 ≤ M → ContinuousOn f {y | 0 ≤ y 1} →
      (∀ y, 0 ≤ y 1 → f (PDE.Common.coordinateReflection 0 y) = -f y) →
      sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * f x) ≤ ENNReal.ofReal M →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ L * ‖y - z‖ ^ (1 / 2 : ℝ)) →
      |a| ≤ B → ∀ (i k : Fin 2) (x z : ℝ^2), 0 < x 1 → 0 < z 1 →
      (|((∂[k] (∂[i] (quadrantPotential f))) x + a * (∂[k] (∂[i] correctionProfile)) x) -
            ((∂[k] (∂[i] (quadrantPotential f))) z + a * (∂[k] (∂[i] correctionProfile)) z)| ≤
          C * (M + L + B) * ‖x - z‖ ^ (1 / 2 : ℝ) ∧
        |(∂[k] (∂[i] (quadrantPotential f))) z + a * (∂[k] (∂[i] correctionProfile)) z| ≤
          C * (M + L + B)) ∧
      (1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
        |holderWeight 0 x * ((∂[k] (∂[i] (quadrantPotential f))) x +
              a * (∂[k] (∂[i] correctionProfile)) x) -
            holderWeight 0 z * ((∂[k] (∂[i] (quadrantPotential f))) z +
              a * (∂[k] (∂[i] correctionProfile)) z)| ≤
          C * (M + L + B) * ‖x - z‖ ^ (1 / 2 : ℝ) ∧
        |holderWeight 0 z * ((∂[k] (∂[i] (quadrantPotential f))) z +
            a * (∂[k] (∂[i] correctionProfile)) z)| ≤ C * (M + L + B)) := by
  obtain ⟨Cd, hCd, hdec⟩ := exists_decay_of_mul
  obtain ⟨CH, hCH, hhol⟩ := exists_abs_hessian_sub_le_of_holder_of_mul
  obtain ⟨K, hK, hκ⟩ := exists_holder_hessian_correctionProfile
  refine ⟨2 * CH + 402 * Cd + 402 * K, by positivity,
    fun f M L a B hM hf hodd hn hL ha i k x z hx hz ↦ ?_⟩
  have hL0 : 0 ≤ L := IncompressibleFlow.nonneg_of_holder_upper hL
  have hB : 0 ≤ B := (abs_nonneg a).trans ha
  set d := ‖x - z‖ ^ (1 / 2 : ℝ) with hd
  have hq : 0 ≤ d := by positivity
  set Hx := (∂[k] (∂[i] (quadrantPotential f))) x
  set Hz := (∂[k] (∂[i] (quadrantPotential f))) z
  set κx := (∂[k] (∂[i] correctionProfile)) x
  set κz := (∂[k] (∂[i] correctionProfile)) z
  have hsup : |Hz| ≤ Cd * M :=
    ((hdec hM hf hodd hn z hz).1 i k).trans (mul_le_of_le_one_right (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by norm_num)))
  have hH : |Hx - Hz| ≤ CH * L * d := hhol hM hf hodd hn hL x z hx hz i k
  have hκz : |a * κz| ≤ B * K := by
    rw [abs_mul]; exact mul_le_mul ha (hκ i k z z).1 (abs_nonneg _) hB
  have hκd : |a * κx - a * κz| ≤ B * (K * d) := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul ha (hκ i k x z).2 (abs_nonneg _) hB
  have hGd : |(Hx + a * κx) - (Hz + a * κz)| ≤ CH * L * d + B * (K * d) := by
    rw [show (Hx + a * κx) - (Hz + a * κz) = (Hx - Hz) + (a * κx - a * κz) by ring]
    exact (abs_add_le _ _).trans (add_le_add hH hκd)
  have hGz : |Hz + a * κz| ≤ Cd * M + B * K := (abs_add_le _ _).trans (add_le_add hsup hκz)
  have hMLB : 0 ≤ M + L + B := by positivity
  refine ⟨⟨hGd.trans ?_, hGz.trans ?_⟩, fun hx1 hz1 ↦ ?_⟩
  · have e : (2 * CH + 402 * Cd + 402 * K) * (M + L + B) * d = CH * L * d + B * (K * d) +
        ((2 * CH + 402 * Cd + 402 * K) * M + (CH + 402 * Cd + 402 * K) * L +
          (2 * CH + 402 * Cd + 401 * K) * B) * d := by ring
    rw [e]
    have : 0 ≤ ((2 * CH + 402 * Cd + 402 * K) * M + (CH + 402 * Cd + 402 * K) * L +
        (2 * CH + 402 * Cd + 401 * K) * B) * d := by positivity
    linarith only [this]
  · have e : (2 * CH + 402 * Cd + 402 * K) * (M + L + B) = Cd * M + B * K +
        ((2 * CH + 401 * Cd + 402 * K) * M + (2 * CH + 402 * Cd + 402 * K) * L +
          (2 * CH + 402 * Cd + 401 * K) * B) := by ring
    rw [e]
    have : 0 ≤ (2 * CH + 401 * Cd + 402 * K) * M + (2 * CH + 402 * Cd + 402 * K) * L +
        (2 * CH + 402 * Cd + 401 * K) * B := by positivity
    linarith only [this]
  · have hp := abs_holderWeight_zero_sub_le_sqrt hx1 hz1
    have hpx := holderWeight_zero_le_two hx1
    have hpz := holderWeight_zero_le_two hz1
    have hpx0 := holderWeight_zero_nonneg x
    have hpz0 := holderWeight_zero_nonneg z
    have h1 : |holderWeight 0 x * (Hx + a * κx) - holderWeight 0 z * (Hz + a * κz)| ≤
        2 * (CH * L * d + B * (K * d)) + 400 * d * (Cd * M + B * K) := by
      rw [show holderWeight 0 x * (Hx + a * κx) - holderWeight 0 z * (Hz + a * κz) =
          holderWeight 0 x * ((Hx + a * κx) - (Hz + a * κz)) +
            (holderWeight 0 x - holderWeight 0 z) * (Hz + a * κz) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hpx0]
      have a1 := mul_le_mul hpx hGd (abs_nonneg _) (by norm_num)
      have a2 := mul_le_mul hp hGz (abs_nonneg _) (by positivity)
      linarith only [a1, a2]
    constructor
    · refine h1.trans ?_
      have e : (2 * CH + 402 * Cd + 402 * K) * (M + L + B) * d =
          2 * (CH * L * d + B * (K * d)) + 400 * d * (Cd * M + B * K) +
            ((2 * CH + 2 * Cd + 402 * K) * M + (402 * Cd + 402 * K) * L +
              (2 * CH + 402 * Cd) * B) * d := by ring
      rw [e]
      have : 0 ≤ ((2 * CH + 2 * Cd + 402 * K) * M + (402 * Cd + 402 * K) * L +
          (2 * CH + 402 * Cd) * B) * d := by positivity
      linarith only [this]
    · rw [abs_mul, abs_of_nonneg hpz0]
      refine (mul_le_mul hpz hGz (abs_nonneg _) (by norm_num)).trans ?_
      have e : (2 * CH + 402 * Cd + 402 * K) * (M + L + B) = 2 * (Cd * M + B * K) +
          ((2 * CH + 400 * Cd + 402 * K) * M + (2 * CH + 402 * Cd + 402 * K) * L +
            (2 * CH + 402 * Cd + 400 * K) * B) := by ring
      rw [e]
      have : 0 ≤ (2 * CH + 400 * Cd + 402 * K) * M + (2 * CH + 402 * Cd + 402 * K) * L +
          (2 * CH + 402 * Cd + 400 * K) * B := by positivity
      linarith only [this]

/-- **The two-point comparison of the 3D velocity of a source of the weighted class with the
planar velocity of its half-plane streams**: the form of
`exists_rescaledVelocity_sub_planarStreamVelocity_holder` for sources with `‖w₂ ω‖_{X₁} ≤ M`,
`w₂ = |x|²/(1 + |x|²)`, `|ω(y)| ≤ M |y|` and a global `1/2`-Hölder bound `L` on the closed upper
half-plane, such as the truncated profile (not in `X₁`: it vanishes only to first order at the
origin) and the finite-rank part (whose quadratic jet need not vanish). There are `ν > 0` and `C`
such that for a rescaled stream `φ` of `ω` with support size `S`, `C_l (1 + S) < ν`, every
half-plane stream `ψ` of `ω`, and `R ≥ 1` with `C_l R ≤ 1/512`, at points `x`, `z` of the open
upper half-plane in the disc of radius `R` the gradients `∂ₖ(u - ∇^⊥ψ)ⱼ` satisfy the unweighted
two-point bound, and for `|x|, |z| ≥ 1` the `ψ₁`-weighted one, both with
`C (M + L) (C_l S + C_l R) |x - z|^{1/2}`. The Hessian of the
potential of `Ω - ω` is small in `C^{1/2}` by (6.42) in the Hölder form
(`exists_abs_mainSource_sub_holder_le`) and (6.60) (`exists_abs_hessian_sub_le_of_holder_of_mul`);
the weighted form follows from the unweighted one and the sup bounds. -/
theorem exists_rescaledVelocity_sub_planarStreamVelocity_holder_of_mul :
    ∃ ν C : ℝ, 0 < ν ∧ 0 ≤ C ∧ ∀ ⦃c S M L R : ℝ⦄ ⦃ω φ ψ : ℝ^2 → ℝ⦄,
      IsSupportedRescaledStream c S ω φ → c * (1 + S) < ν →
      sourceNorm (fun x ↦ ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) * ω x) ≤ ENNReal.ofReal M →
      (∀ y : ℝ^2, 0 < y 1 → |ω y| ≤ M * ‖y‖) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |ω y - ω z| ≤ L * ‖y - z‖ ^ (1 / 2 : ℝ)) →
      IsHalfPlaneStream ω ψ → 1 ≤ R → c * R ≤ 1 / 512 →
      ∀ x z : ℝ^2, 0 < x 1 → 0 < z 1 → ‖x‖ ≤ R → ‖z‖ ≤ R → ∀ k j : Fin 2,
        |((∂[k] fun y ↦ rescaledVelocity c φ y j) x -
            (∂[k] fun y ↦ planarStreamVelocity ψ y j) x) -
          ((∂[k] fun y ↦ rescaledVelocity c φ y j) z -
            (∂[k] fun y ↦ planarStreamVelocity ψ y j) z)| ≤
          C * (M + L) * (c * S + c * R) * ‖x - z‖ ^ (1 / 2 : ℝ) ∧
        (1 ≤ ‖x‖ → 1 ≤ ‖z‖ →
          |holderWeight 0 x * ((∂[k] fun y ↦ rescaledVelocity c φ y j) x -
              (∂[k] fun y ↦ planarStreamVelocity ψ y j) x) -
            holderWeight 0 z * ((∂[k] fun y ↦ rescaledVelocity c φ y j) z -
              (∂[k] fun y ↦ planarStreamVelocity ψ y j) z)| ≤
            C * (M + L) * (c * S + c * R) * ‖x - z‖ ^ (1 / 2 : ℝ)) := by
  obtain ⟨ν₁, C₁, hν₁, hν₁32, hC₁, hJ⟩ := exists_sourceNorm_weight_mainSource_sub_le
  obtain ⟨ν₂, C₂, hν₂, -, hC₂, hJ2⟩ :=
    exists_abs_mainSource_sub_holder_le (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C₀, hC₀1, hcon⟩ := exists_velocityHolder_constants_of_mul
  obtain ⟨CH, hCH, hhess⟩ := exists_hessian_add_correction_bounds_of_mul
  have hC₀ : 0 ≤ C₀ := by linarith
  set C := 18 * CH * (C₁ + C₂ + C₀ * C₁) + 18 * CH + 8080 * (C₀ * C₁) with hCdef
  refine ⟨min ν₁ ν₂, C, lt_min hν₁ hν₂, by positivity,
    fun c S M L R ω φ ψ hS hcS hω hlin hL hψ hR1 hcR x z hx1 hz1 hxR hzR k j ↦ ?_⟩
  have hcS₁ : c * (1 + S) < ν₁ := hcS.trans_le (min_le_left _ _)
  have hcS₂ : c * (1 + S) < ν₂ := hcS.trans_le (min_le_right _ _)
  have hc := hS.scale_pos
  have hφ := hS.stream.contDiff
  have hc1 : c ≤ 1 := hS.scale_le_one hν₁32 hcS₁
  have hS1 := hS.one_le
  have hM0 : 0 ≤ M := by
    have h := hlin (EuclideanSpace.single 1 1) (by simp)
    rw [PiLp.norm_single, norm_one, mul_one] at h
    exact (abs_nonneg _).trans h
  have hL0 : 0 ≤ L := IncompressibleFlow.nonneg_of_holder_upper hL
  obtain ⟨hDn, hΩn⟩ := hJ hS hcS₁ hω hlin
  obtain ⟨-, hDh, -⟩ := hJ2 hS hcS₂ hω hlin hL
  set Ω := mainSource c ω φ with hΩdef
  -- the three sources
  have hωc : ContinuousOn ω {y | 0 ≤ y 1} := hS.continuous.continuousOn
  have hΩc : ContinuousOn Ω {y | 0 ≤ y 1} := (continuous_mainSource hS).continuousOn
  have hΩo : IsTangentiallyOdd Ω := fun y hy ↦ mainSource_coordinateReflection hS hy
  have hDc : ContinuousOn (fun z ↦ Ω z - ω z) {y | 0 ≤ y 1} := hΩc.sub hωc
  have hDo : IsTangentiallyOdd fun z ↦ Ω z - ω z :=
    fun y hy ↦ by simp only [hΩo y hy, hS.odd y hy]; ring
  have hM₁ : 0 ≤ C₁ * M := by positivity
  have hM₂ : 0 ≤ C₁ * c * S * M := by positivity
  have hωs := isHalfPlaneStream_quadrantPotential_of_mul hM0 hωc hS.odd hω
  have hΩs := isHalfPlaneStream_quadrantPotential_of_mul hM₁ hΩc hΩo hΩn
  have hDs := isHalfPlaneStream_quadrantPotential_of_mul hM₂ hDc hDo hDn
  have hDh' : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |(fun z ↦ Ω z - ω z) y - (fun z ↦ Ω z - ω z) z| ≤
      C₂ * c * S * (L + M) * ‖y - z‖ ^ (1 / 2 : ℝ) := fun y z hy hz ↦ hDh y z hy hz
  obtain ⟨hN, hφxy, -⟩ := hcon hS hc1 hM₁ hΩn
  have hA0 : 0 ≤ C₀ * (C₁ * M) := by positivity
  -- the disc lies in `B(0, R₄)`
  have hR4 : ∀ y : ℝ^2, ‖y‖ ≤ R → ‖y‖ < cutoffRadius c 4 := by
    intro y hy
    have h2 : c * cutoffRadius c 4 = 1 / 256 := by rw [mul_cutoffRadius hc.ne']; norm_num
    have h3 : c * ‖y‖ < c * cutoffRadius c 4 := by
      have := mul_le_mul_of_nonneg_left hy hc.le; linarith
    exact lt_of_mul_lt_mul_left h3 hc.le
  have hxR4 := hR4 x hxR
  have hzR4 := hR4 z hzR
  -- the coefficient of the correction
  have hκc : |-(3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0)| ≤
      C₀ * C₁ * M * (c * S) := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
      abs_of_pos (by positivity : 0 < c ^ 2)]
    have hc2 : c ^ 2 ≤ c * S := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hc1.trans hS1) hc.le
    have h1 := mul_le_mul hc2 hφxy (abs_nonneg _) (by positivity)
    calc 3 / 4 * c ^ 2 * |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0|
        ≤ c ^ 2 * |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0| := by
          have : 0 ≤ c ^ 2 * |(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0| := by positivity
          linarith only [this]
      _ ≤ c * S * (C₀ * (C₁ * M)) := h1
      _ = C₀ * C₁ * M * (c * S) := by ring
  -- the factor `w` and the lower-order parts
  obtain ⟨hwx0, hwx2, -⟩ := inverseFactor_bounds hc hxR4
  have hwx : |inverseFactor c x| ≤ 2 := by rw [abs_of_pos hwx0]; exact hwx2
  have hw1 : |inverseFactor c x - 1| ≤ 2 * (c * R) := by
    refine (abs_inverseFactor_sub_one_le_of_norm_lt hc hxR4 hx1.le).trans ?_
    have h : x 1 ≤ R :=
      ((le_abs_self _).trans (by simpa using PiLp.norm_apply_le x 1 : |x 1| ≤ ‖x‖)).trans hxR
    have := mul_le_mul_of_nonneg_left h hc.le
    linarith only [this]
  have hw := (abs_increments_le hc hφ hN hx1 hxR4 hz1 hzR4 k).2.2.1
  obtain ⟨hLU, hLV, -, -⟩ := abs_lower_sub_le hc hφ hA0 hN hx1 hxR4 hz1 hzR4 k
  obtain ⟨hLUx, hLVx⟩ := abs_lower_le_mul_norm hc hA0 hN hx1 hxR4 k
  have hcx : 20 * (C₀ * (C₁ * M)) * c * ‖x‖ ≤ 20 * (C₀ * (C₁ * M)) * (c * R) := by
    have := mul_le_mul_of_nonneg_left hxR (by positivity : 0 ≤ 20 * (C₀ * (C₁ * M)) * c)
    calc _ ≤ 20 * (C₀ * (C₁ * M)) * c * R := this
      _ = _ := by ring
  have hLV' : |lowerV c φ k x - lowerV c φ k z| ≤ 20 * (C₀ * (C₁ * M)) * c * ‖x - z‖ := by
    have : 0 ≤ (C₀ * (C₁ * M)) * c * ‖x - z‖ := by positivity
    linarith only [hLV, this]
  have hcd := mul_dist_le_of_norm_le hc.le hR1 hxR hzR
  have hcR1 : c * R ≤ 1 := by linarith
  have hq0 : 0 ≤ ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
  -- the constant
  set e := CH * (C₁ * c * S * M + C₂ * c * S * (L + M) + C₀ * C₁ * M * (c * S)) with hedef
  set f := CH * (M + L) with hfdef
  have he0 : 0 ≤ e := by rw [hedef]; positivity
  have hf0 : 0 ≤ f := by rw [hfdef]; positivity
  have hfin : (18 * e + (18 * f + 8080 * (C₀ * (C₁ * M))) * (c * R)) * ‖x - z‖ ^ (1 / 2 : ℝ) ≤
      C * (M + L) * (c * S + c * R) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
    have key : C * (M + L) * (c * S + c * R) * ‖x - z‖ ^ (1 / 2 : ℝ) -
        (18 * e + (18 * f + 8080 * (C₀ * (C₁ * M))) * (c * R)) * ‖x - z‖ ^ (1 / 2 : ℝ) =
        ((18 * CH * (C₁ + C₀ * C₁) * L + 18 * CH * (M + L) + 8080 * (C₀ * C₁) * (M + L)) *
            (c * S) + (18 * CH * (C₁ + C₂ + C₀ * C₁) * (M + L) + 8080 * (C₀ * C₁) * L) *
            (c * R)) * ‖x - z‖ ^ (1 / 2 : ℝ) := by
      rw [hedef, hfdef, hCdef]; ring
    have : 0 ≤ ((18 * CH * (C₁ + C₀ * C₁) * L + 18 * CH * (M + L) + 8080 * (C₀ * C₁) * (M + L)) *
        (c * S) + (18 * CH * (C₁ + C₂ + C₀ * C₁) * (M + L) + 8080 * (C₀ * C₁) * L) *
        (c * R)) * ‖x - z‖ ^ (1 / 2 : ℝ) := by positivity
    linarith only [key, this]
  -- the identities and the Hessian bounds
  have hκe := fun (i : Fin 2) (y : ℝ^2) ↦ hessian_streamCorrection_eq c φ i k y
  have hE := fun i : Fin 2 ↦ hhess hM₂ hDc hDo hDn hDh' hκc i k x z hx1 hz1
  have hF := fun i : Fin 2 ↦ hhess hM0 hωc hS.odd hω hL (a := 0) (B := 0) (by simp) i k x z
    hx1 hz1
  simp only [zero_mul, add_zero] at hF
  have hV0 := fun (y : ℝ^2) (hy1 : 0 < y 1) (hyR : ‖y‖ < cutoffRadius c 4) ↦
    velocityGradient_sub_eq_zero hS hψ hωs hΩs hDs hy1 hyR k
  have hV1 := fun (y : ℝ^2) (hy1 : 0 < y 1) (hyR : ‖y‖ < cutoffRadius c 4) ↦
    velocityGradient_sub_eq_one hS hψ hωs hΩs hDs hy1 hyR k
  simp only [hκe] at hV0 hV1
  have hpz : 1 ≤ ‖z‖ → |holderWeight 0 z| ≤ 2 := fun hz' ↦ by
    rw [abs_of_nonneg (holderWeight_zero_nonneg z)]; exact holderWeight_zero_le_two hz'
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [hV0 x hx1 hxR4, hV0 z hz1 hzR4]
    obtain ⟨⟨hE1, hE0⟩, hEw⟩ := hE 1
    obtain ⟨⟨hF1, hF0⟩, hFw⟩ := hF 1
    refine ⟨(abs_sub_le_of_decomposition (by norm_num) he0 hf0 hA0 hcR1 hE1 hE0 hF1 hF0 hw hwx
      hw1 hLU (hLUx.trans hcx) hq0 hcd).trans hfin, fun hx' hz' ↦ ?_⟩
    obtain ⟨hE1', hE0'⟩ := hEw hx' hz'
    obtain ⟨hF1', hF0'⟩ := hFw hx' hz'
    exact (abs_weighted_sub_le_of_decomposition (by norm_num) he0 hf0 hA0 hcR1 hE1' hE0' hF1'
      hF0' hw hwx hw1 hLU (hLUx.trans hcx) (abs_holderWeight_zero_sub_le_sqrt hx' hz') (hpz hz')
      hcd).trans hfin
  · simp only [Fin.mk_one, Fin.isValue]
    rw [hV1 x hx1 hxR4, hV1 z hz1 hzR4]
    obtain ⟨⟨hE1, hE0⟩, hEw⟩ := hE 0
    obtain ⟨⟨hF1, hF0⟩, hFw⟩ := hF 0
    refine ⟨(abs_sub_le_of_decomposition (by norm_num) he0 hf0 hA0 hcR1 hE1 hE0 hF1 hF0 hw hwx
      hw1 hLV' (hLVx.trans hcx) hq0 hcd).trans hfin, fun hx' hz' ↦ ?_⟩
    obtain ⟨hE1', hE0'⟩ := hEw hx' hz'
    obtain ⟨hF1', hF0'⟩ := hFw hx' hz'
    exact (abs_weighted_sub_le_of_decomposition (by norm_num) he0 hf0 hA0 hcR1 hE1' hE0' hF1'
      hF0' hw hwx hw1 hLV' (hLVx.trans hcx) (abs_holderWeight_zero_sub_le_sqrt hx' hz') (hpz hz')
      hcd).trans hfin

end Euler.BoundaryBlowup
