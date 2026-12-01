/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/WavePressureCenter.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.OscillatoryHierarchySolve
public import Euler.Torus.Hierarchy.PhaseJetBounds
public import Euler.Torus.Phase.WaveProfile
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# The Hessian of the pressure of a wave is bounded above

In the Hessian of the leading pressure `-c P_h(φ)`, the term `-c F_h'(φ) κ ⊗ κ` is large in norm but
small from above. `TorusEuler.wavePrimaryPressure_leading_upper`: for `0 < h ≤ 1` and `c ≥ 0`, its
quadratic form is at most `(h/2) c |κ|² |v|²`, because `F_h' ≥ -h/2`. With `h = N^(-1/2)` and the
sizes of `κ`, `M` and the seed as hypotheses, the bound becomes `2 D³ N^(-1/4) |v|²`, and
`TorusEuler.wavePressure_hessian_upper_of_scales` adds given norm bounds for the other terms.
`Euler.Torus.Hierarchy.PrimaryPressureCenter` and `Euler.Torus.Launch.FirstWavePrimaryPressureBound`
apply them to the leading waves.

## Motivation

In the proof of Theorem 1.1 every step solves an endpoint problem over the velocity of the
step before. That problem needs an upper bound for the Hessian of the pressure, because the
pressure Hessian enters the quadratic form of the displacement with a minus sign.
Does the pressure that a new wave adds have a Hessian that is small from above, although the
wave has a large gradient? Lemma 5.9 of the paper (Section 5.6) says yes:
`D²𝖯 ≤ C_step λ^(-1/4) Id`, estimate (5.49), for the pressure `𝖯` of the expansion read on the
torus. This module holds the pointwise identities and inequalities of that proof: the Hessian
(5.51) of the leading pressure, its signed leading term, the size of its other terms, the
gradient and the Hessian (5.52) of the higher oscillatory pressures, and the final sum.

## The idea

The leading pressure is `-c P_h(φ)`, where `φ` is the transported phase with gradient `κ`,
`P_h` is the primitive of the profile `F_h`, and `c = 2 χ̃ g (κ·M 𝐚)/|κ|²` is a coefficient that
varies slowly. Its Hessian separates the signed phase term `-c F_h'(φ) κ ⊗ κ`, in which both
derivatives fall on the phase, from the terms that contain a spatial derivative of the
coefficient or of the wave vector. The phase term is large, of size `c |κ|²`, but it has a
sign: `c ≥ 0` because `κ·M 𝐚 > 0` on the envelope, and the profile has `F_h' ≥ -h/2`, a narrow
positive bump and a shallow negative part. So the phase term is at most `(h/2) c |κ|²` as a
quadratic form. With `h = λ^(-1/2)`, `|κ| ≤ D² λ`, `|M| ≤ D` and `|𝐚| ≤ 2 λ^(-3/4)` this is
`2 D³ λ^(-1/4)`. The other terms of the leading Hessian have one phase derivative less and are
of size `λ^(-3/4)`. For the higher oscillatory pressures two derivatives would cost `λ³`, too
much; instead the first derivative is computed from the transverse equation,
`κ ∂ₛ𝗽 = P_κ (f - 2 M V)`, and only the second derivative costs `λ^(3/2)`, which turns a gradient
of size `λ^(-23/12)` into a Hessian of size `λ^(-5/12)`. The Hessian of the mean pressures is of
size `λ^(-5/2)`. Adding the one-sided bound and the three bounds in norm gives the result.

## Main results

* **definition** `TorusEuler.wavePressureCoefficient`: the coefficient
  `c = 2 cutoff (κ·M a)/|κ|²` of the leading pressure at a fixed time.
* **lemma** `TorusEuler.oscillatoryPhasePressure_primary_eq`: for every `κ`, `a`, `M`, the
  pressure of the transverse equation with source zero and velocity `cutoff F_h(s) a` is
  `-c P_h(s)`.
* **lemma** `TorusEuler.wavePrimaryPressure_hessian`: for `0 < h ≤ 1` and `C²` functions `c` and
  `φ` on `ℝ³`, the Hessian of `-c P_h(φ)` is `-c F_h'(φ) κ ⊗ κ` minus
  `F_h(φ) (∇c ⊗ κ + κ ⊗ ∇c + c D²φ)` minus `P_h(φ) D²c`, with `κ = ∇φ`. This is (5.51).
* **lemma** `TorusEuler.wavePrimaryPressure_leading_upper` and
  `TorusEuler.wavePrimaryPressure_leading_upper_of_scale`: for `c ≥ 0` the quadratic form of
  `-c F_h'(s) κ ⊗ κ` is at most `(h/2) c |κ|² |v|²`; with the coefficient above, `κ ≠ 0`,
  `cutoff` in `[0, 1]`, `κ·M a ≥ 0`, `h = N^(-1/2)`, `N ≥ 1`, `|κ| ≤ D² N`, `|M| ≤ D` and
  `|a| ≤ 2 N^(-3/4)` it is at most `2 D³ N^(-1/4) |v|²`.
* **lemma** `TorusEuler.norm_wavePrimaryPressure_geometricRemainder_le_at_hierarchy_scale`: under
  bounds for `κ`, `D²φ`, `F_h ∇c`, `F_h c` and `P_h D²c` in terms of `D`, `N ≥ 1` and a number
  `B ≤ K N^(-9/4)`, the other terms of the leading Hessian have norm at most
  `(3 D² + D) K N^(-3/4)`.
* **lemma** `TorusEuler.hasGradientAt_transportedOscillatoryPressure`: the spatial gradient of an
  oscillatory pressure read on the torus is the label gradient plus
  `P_κ (src - 2 M V)`, when the phase derivative of the pressure is the one of (5.16).
* **lemma** `TorusEuler.norm_higherOscillatory_hessian_le_at_hierarchy_scale`: if the gradient of
  a pressure is the reading of a profile whose weighted derivatives of order at most one are at
  most `K N^(-23/12)`, and one spatial derivative costs at most `D N^(3/2)`, then its Hessian
  has norm at most `D K N^(-5/12)`. This is (5.52).
* **lemma** `TorusEuler.wavePressure_hessian_upper_of_scales`: if `H = L + G + O + M` with the
  quadratic form of `L` at most `a N^(-1/4) |v|²` and the norms of `G`, `O`, `M` at most
  `b N^(-3/4)`, `c N^(-5/12)`, `d N^(-5/2)`, `N ≥ 1`, then the quadratic form of `H` is at most
  `(a + b + c + d) N^(-1/4) |v|²`. This is the last step of (5.49).

## Relations

The profile `TorusEuler.waveProfile`, its slope `TorusEuler.waveSlope`, the primitive
`TorusEuler.wavePressurePrimitive` and the bound `-h/2 ≤ F_h'`
(`TorusEuler.deriv_waveProfile_bounds`) are in `Euler.Torus.Phase.WaveProfile`, the Lean form of
Lemma 3.1. The pressure of the transverse equation is `TorusEuler.oscillatoryPhasePressure`
(`Euler.Torus.Hierarchy.OscillatoryHierarchySolve`). The reading of a profile on the torus and
its chain rule are `TorusEuler.transportedProfile` (`Euler.Torus.Flow.TransportedPhase`) and
`TorusEuler.norm_iteratedFDeriv_transportedProfile_le` (`Euler.Torus.Hierarchy.PhaseJetBounds`).

The statements on the leading pressure are applied to a later wave in
`Euler.Torus.Hierarchy.PrimaryPressureCenter` and to the first wave in
`Euler.Torus.Launch.FirstWavePrimaryPressureBound`. The statements on the higher pressures are
applied in `Euler.Torus.Hierarchy.HigherPressure`. The sum of the four contributions, in the
form `TorusEuler.wavePressure_hessian_quadratic_upper`, is applied in
`Euler.Torus.Hierarchy.PhysicalPressureBounds`, which proves (5.49) for the expansion. The
coefficient `wavePressureCoefficient` is also used where the leading wave and its pressure are
defined, in the folders `Amplification` and `Launch`.

## What stays open

All statements are at one point and take the sizes of the coefficient, of the wave vector, of
the seed and of the profiles as hypotheses. That `κ·M 𝐚 ≥ 0` on the envelope is a hypothesis
too; it comes from the second condition of (5.5) through Lemma 5.3. The bound for the Hessian
of the mean pressures, which needs the Poisson equation on the torus, is not in this module.
The second conclusion of Lemma 5.9, the gradient of the new velocity at the origin, is proved
elsewhere.
-/

@[expose] public section

open ContinuousLinearMap InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "Hess[" f "]" => fderiv ℝ (gradient f)

/-- At fixed time the coefficient of the primary pressure in the lifted cell: the number
`c = 2 cutoff (κ·M a)/|κ|²`, for the wave vector `κ`, the seed `a`, the strain `M` and a factor
`cutoff`, which in the paper is the product `χ̃ g` of the switch in time and the envelope. The
leading pressure is `-c P_h`, and `c |κ|²` is the size of the signed term of its Hessian. In the
paper it is `c_𝐚` in the proof of Lemma 5.9, and `p_w` of (3.3) times the cutoff. -/
def wavePressureCoefficient (cutoff : ℝ) (κ a : Vec3) (M : Vec3 →L[ℝ] Vec3) : ℝ :=
  2 * cutoff * ⟪κ, M a⟫_ℝ / ‖κ‖ ^ 2

/-- At each fixed label, the actual mean-zero oscillatory pressure of the
primary seed is precisely the profile used in the physical Hessian. That is: for all `h`,
`cutoff`, `κ`, `a` and `M`, the pressure of the transverse equation with source zero and
velocity `s ↦ cutoff F_h(s) a` is `s ↦ -c P_h(s)` with `c = wavePressureCoefficient cutoff κ a M`.
This is the formula `𝗽_1 = -c_𝐚 P_h` with which the proof of Lemma 5.9 of the paper starts; the
leading waves of the first and of the later steps use it to identify their pressure. The proof
computes the phase derivative of the pressure, which is `c` times `F_h`, and takes the
primitive with mean zero. -/
theorem oscillatoryPhasePressure_primary_eq (h cutoff : ℝ) (κ a : Vec3)
    (M : Vec3 →L[ℝ] Vec3) :
    oscillatoryPhasePressure M κ (fun _ => 0)
      (fun s => (cutoff * waveProfile h s) • a) =
      fun s => (-wavePressureCoefficient cutoff κ a M) * wavePressurePrimitive h s := by
  let c := -wavePressureCoefficient cutoff κ a M
  have hslope : (fun s => oscillatoryPressureSlope M κ 0 ((cutoff * waveProfile h s) • a)) =
      fun s => c • waveProfile h s := by
    funext s
    simp [c, oscillatoryPressureSlope, wavePressureCoefficient, real_inner_smul_right]
    ring
  unfold oscillatoryPhasePressure wavePressurePrimitive
  rw [hslope]
  funext s
  change phasePrimitive (fun r => c • waveProfile h r) s = c • phasePrimitive (waveProfile h) s
  simp only [phasePrimitive, phaseOscillation, intervalIntegral.integral_smul,
    phaseMean_const_smul, smul_sub]

private theorem differentiable_gradient {f : Vec3 → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (gradient f) := by
  let R := (InnerProductSpace.toDual ℝ Vec3).symm.toContinuousLinearEquiv
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  exact R.differentiable.comp hdf

private theorem hasGradientAt_wavePressureProduct {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    {c phase : Vec3 → ℝ} {x gc κ : Vec3}
    (hc : HasGradientAt c gc x) (hphase : HasGradientAt phase κ x) :
    HasGradientAt (fun y => -(c y * wavePressurePrimitive h (phase y)))
      (-(waveProfile h (phase x) • (c x • κ) + wavePressurePrimitive h (phase x) • gc)) x := by
  have hp := (hasDerivAt_wavePressurePrimitive hh hh₁ (phase x)).comp_hasFDerivAt x
    hphase.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hc.hasFDerivAt.mul hp).neg.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, map_neg, map_add, map_smul,
    toDual_apply_apply, Function.comp_apply]
  ring

/-- The exact Eulerian Hessian of the leading pressure, with `phase` the
transported phase and `c` its slowly varying coefficient. In detail: for `0 < h ≤ 1` and
functions `c` and `phase` of class `C²` on `ℝ³`, with `κ = ∇phase` and `gc = ∇c` at the point
`x`, the Hessian of `y ↦ -c(y) P_h(phase y)` at `x` is
`-c F_h'(phase) κ ⊗ κ - F_h(phase) (gc ⊗ κ + κ ⊗ gc + c D²phase) - P_h(phase) D²c`. This is the
identity (5.51) of the paper: the first term has both derivatives on the phase and carries a
sign, and the others contain a derivative of the coefficient or of the wave vector. The bound
for the Hessian of the pressure treats the two groups separately. The proof differentiates the
product twice, with `P_h' = F_h`. -/
theorem wavePrimaryPressure_hessian {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    {c phase : Vec3 → ℝ} (hc : ContDiff ℝ 2 c) (hphase : ContDiff ℝ 2 phase)
    (x : Vec3) :
    let κ := gradient phase x
    let gc := gradient c x
    Hess[fun y => -(c y * wavePressurePrimitive h (phase y))] x =
      (-(c x * waveSlope h (phase x))) • rankOne ℝ κ κ -
      waveProfile h (phase x) • (rankOne ℝ gc κ + rankOne ℝ κ gc + c x • Hess[phase] x) -
      wavePressurePrimitive h (phase x) • Hess[c] x := by
  have hc₁ (y : Vec3) := (hc.differentiable (by norm_num) y).hasGradientAt
  have hφ₁ (y : Vec3) := (hphase.differentiable (by norm_num) y).hasGradientAt
  have hgrad := gradient_eq (fun y => hasGradientAt_wavePressureProduct hh hh₁ (hc₁ y) (hφ₁ y))
  rw [hgrad]
  have hg := (differentiable_gradient hc x).hasFDerivAt
  have hk := (differentiable_gradient hphase x).hasFDerivAt
  have hF := (hasDerivAt_waveProfile hh hh₁ (phase x)).comp_hasFDerivAt x
    (hφ₁ x).hasFDerivAt
  have hP := (hasDerivAt_wavePressurePrimitive hh hh₁ (phase x)).comp_hasFDerivAt x
    (hφ₁ x).hasFDerivAt
  change fderiv ℝ (-(waveProfile h ∘ phase • c • gradient phase +
    wavePressurePrimitive h ∘ phase • gradient c)) x = _
  rw [(((hF.smul ((hc₁ x).hasFDerivAt.smul hk)).add (hP.smul hg)).neg).fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp only [sub_apply, add_apply, neg_apply, _root_.smul_apply, rankOne_apply,
    smulRight_apply, smul_eq_mul, toDual_apply_apply, Function.comp_apply, Pi.smul_apply', smul_smul]
  module

/-- In the active support the sign of the coupling makes the upper bound
gain the factor `h` from the small negative tail of the profile slope. That is: for `0 < h ≤ 1`,
`c ≥ 0`, every phase `s` and all vectors `κ`, `v`, the quadratic form of `-c F_h'(s) κ ⊗ κ` at `v`
is at most `(h/2) c |κ|² |v|²`. Without the sign the term would be of size `c |κ|²`, which is
large; this gain is the reason for the choice of the profile `F_h` in the paper. The proof uses
`F_h' ≥ -h/2` and the Cauchy-Schwarz inequality. -/
theorem wavePrimaryPressure_leading_upper {h c : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (hc : 0 ≤ c) (s : ℝ) (κ v : Vec3) :
    ⟪v, ((-(c * waveSlope h s)) • rankOne ℝ κ κ) v⟫_ℝ ≤
      (h / 2 * c * ‖κ‖ ^ 2) * ‖v‖ ^ 2 := by
  rw [smul_apply, real_inner_smul_right, rankOne_apply, real_inner_smul_right,
    real_inner_comm v κ, ← pow_two]
  have hs := (deriv_waveProfile_bounds hh hh₁ s).1
  rw [(hasDerivAt_waveProfile hh hh₁ s).deriv] at hs
  have hc' : -(c * waveSlope h s) ≤ h / 2 * c := by
    have := mul_le_mul_of_nonneg_left hs hc
    linarith
  have hi : ⟪v, κ⟫_ℝ ^ 2 ≤ ‖κ‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [mul_comm (‖κ‖ ^ 2), ← mul_pow, ← sq_abs ⟪v, κ⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v κ) 2
  calc
    _ ≤ (h / 2 * c) * ⟪v, κ⟫_ℝ ^ 2 :=
      mul_le_mul_of_nonneg_right hc' (sq_nonneg _)
    _ ≤ (h / 2 * c) * (‖κ‖ ^ 2 * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

/-- For `κ ≠ 0`, `cutoff` in `[0, 1]` and `κ·M a ≥ 0`, the coefficient
`c = wavePressureCoefficient cutoff κ a M` is nonnegative and `c |κ|² ≤ 2 |κ| ‖M‖ |a|`. This is the
bound `0 ≤ c_𝐚 |κ|² ≤ 2 |κ| |M| |𝐚|` in the proof of Lemma 5.9 of the paper. -/
theorem wavePressureCoefficient_mul_norm_sq_le
    {cutoff : ℝ} {κ a : Vec3} {M : Vec3 →L[ℝ] Vec3} (hκ : κ ≠ 0)
    (hcutoff : cutoff ∈ Set.Icc (0 : ℝ) 1) (hν : 0 ≤ ⟪κ, M a⟫_ℝ) :
    0 ≤ wavePressureCoefficient cutoff κ a M ∧
      wavePressureCoefficient cutoff κ a M * ‖κ‖ ^ 2 ≤ 2 * ‖κ‖ * ‖M‖ * ‖a‖ := by
  have hk := norm_pos_iff.mpr hκ
  have hcutoff₀ : 0 ≤ cutoff := hcutoff.1
  refine ⟨by unfold wavePressureCoefficient; positivity, ?_⟩
  rw [wavePressureCoefficient, div_mul_cancel₀ _ (pow_ne_zero 2 hk.ne')]
  calc
    _ ≤ 2 * ⟪κ, M a⟫_ℝ := by nlinarith [mul_le_mul_of_nonneg_right hcutoff.2 hν]
    _ ≤ 2 * (‖κ‖ * ‖M a‖) := by
      gcongr
      exact le_trans (le_abs_self _) (abs_real_inner_le_norm κ (M a))
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc]
      gcongr
      exact M.le_opNorm a

private theorem norm_wavePressureGeometricTerms_le (F P c : ℝ) (κ gc : Vec3)
    (Hφ Hc : Vec3 →L[ℝ] Vec3) :
    ‖- (F • (rankOne ℝ gc κ + rankOne ℝ κ gc + c • Hφ)) - P • Hc‖ ≤
      2 * (‖F‖ * ‖gc‖) * ‖κ‖ + (‖F‖ * ‖c‖) * ‖Hφ‖ + ‖P • Hc‖ := by
  rw [norm_sub_rev]
  calc
    _ ≤ ‖P • Hc‖ + ‖-(F • (rankOne ℝ gc κ + rankOne ℝ κ gc + c • Hφ))‖ :=
      norm_sub_le _ _
    _ = ‖P • Hc‖ + ‖F‖ * ‖rankOne ℝ gc κ + rankOne ℝ κ gc + c • Hφ‖ := by
      simp only [norm_neg, norm_smul]
    _ ≤ ‖P • Hc‖ + ‖F‖ * (‖rankOne ℝ gc κ‖ + ‖rankOne ℝ κ gc‖ + ‖c • Hφ‖) := by
      gcongr
      exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ = _ := by
      simp only [norm_rankOne, norm_smul]
      ring

/-- The four geometric terms of the primary Hessian only use one fast
phase derivative. Their individual jet bounds cost at most `√λ`, and at
most one geometric phase coefficient costs `λ`. -/
theorem norm_wavePrimaryPressure_geometricRemainder_le {N B D : ℝ}
    (hN : 1 ≤ N) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (F P c : ℝ) (κ gc : Vec3) (Hφ Hc : Vec3 →L[ℝ] Vec3)
    (hκ : ‖κ‖ ≤ D * N) (hφ : ‖Hφ‖ ≤ D * N)
    (hgc : ‖F‖ * ‖gc‖ ≤ D * Real.sqrt N * B)
    (hF : ‖F‖ * ‖c‖ ≤ D * Real.sqrt N * B)
    (hP : ‖P • Hc‖ ≤ D * B) :
    ‖- (F • (rankOne ℝ gc κ + rankOne ℝ κ gc + c • Hφ)) - P • Hc‖ ≤
      (3 * D ^ 2 + D) * (N * Real.sqrt N * B) := by
  have hroot : 1 ≤ Real.sqrt N := by
    simpa using Real.sqrt_le_sqrt hN
  have hone : 1 ≤ N * Real.sqrt N := by
    exact one_le_mul_of_one_le_of_one_le hN hroot
  have hP' : ‖P • Hc‖ ≤ D * B * (N * Real.sqrt N) :=
    hP.trans (le_mul_of_one_le_right (mul_nonneg hD hB) hone)
  calc
    _ ≤ 2 * (‖F‖ * ‖gc‖) * ‖κ‖ + (‖F‖ * ‖c‖) * ‖Hφ‖ + ‖P • Hc‖ :=
      norm_wavePressureGeometricTerms_le F P c κ gc Hφ Hc
    _ ≤ 2 * (D * Real.sqrt N * B) * (D * N) +
        (D * Real.sqrt N * B) * (D * N) + D * B * (N * Real.sqrt N) := by
      gcongr
    _ = _ := by ring

/-- An upper quadratic-form bound for the total pressure from the primary
one-sided bound and the operator-norm bounds for the primary geometric,
higher oscillatory and mean Hessians. -/
theorem wavePressure_hessian_quadratic_upper {H L G O M : Vec3 →L[ℝ] Vec3}
    {a b c d : ℝ} (hH : H = L + G + O + M)
    (hL : ∀ v, ⟪v, L v⟫_ℝ ≤ a * ‖v‖ ^ 2)
    (hG : ‖G‖ ≤ b) (hO : ‖O‖ ≤ c) (hM : ‖M‖ ≤ d) (v : Vec3) :
    ⟪v, H v⟫_ℝ ≤ (a + b + c + d) * ‖v‖ ^ 2 := by
  have hop (A : Vec3 →L[ℝ] Vec3) {q : ℝ} (hq : ‖A‖ ≤ q) :
      ⟪v, A v⟫_ℝ ≤ q * ‖v‖ ^ 2 := calc
    _ ≤ ‖v‖ * ‖A v‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ ‖v‖ * (q * ‖v‖) := by
      gcongr
      exact (A.le_opNorm v).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
    _ = _ := by ring
  rw [hH]
  simp only [add_apply, inner_add_right, add_mul]
  exact add_le_add (add_le_add (add_le_add (hL v) (hop G hG)) (hop O hO)) (hop M hM)

/-- The first physical derivative of an oscillatory pressure uses the
projected transverse source and one slow label derivative of the pressure. In detail: let the
map `A t` from positions to labels have the derivative `Ax` at `x`, and let the profile `p t`
have, at the label `A t x` and the phase `k·A t x`, the label derivative `fa` and the phase
derivative `oscillatoryPressureSlope M κ src V`, with `κ = Axᵀ k`. Then the reading of `p` on
the torus has at `x` the gradient `Axᵀ ∇_a p + P_κ (src - 2 M V)`, where `P_κ` is the projection
onto `κ`. This is the formula `∇ₓ𝗽 = (d𝗽 + κ ∂ₛ𝗽)` with `κ ∂ₛ𝗽 = P_κ (f - 2 M V)` that the proof of
Lemma 5.9 of the paper uses to avoid a second phase derivative of the higher pressures. The
proof is the chain rule along the graph of the phase. -/
theorem hasGradientAt_transportedOscillatoryPressure {A : Velocity}
    {p : ℝ → Vec3 → ℝ → ℝ} {t : ℝ} {x k src V : Vec3}
    {Ax M : Vec3 →L[ℝ] Vec3} {fa : Vec3 →L[ℝ] ℝ}
    (hA : HasFDerivAt (A t) Ax x)
    (hp : HasFDerivAt (fun z : Vec3 × ℝ => p t z.1 z.2)
      (fa.coprod (toSpanSingleton ℝ
        (oscillatoryPressureSlope M (Ax.adjoint k) src V))) (A t x, ⟪k, A t x⟫_ℝ)) :
    let κ := Ax.adjoint k
    HasGradientAt (transportedProfile A k p t)
      (Ax.adjoint ((InnerProductSpace.toDual ℝ Vec3).symm fa) +
        (‖κ‖ ^ 2)⁻¹ • rankOne ℝ κ κ (src - (2 : ℝ) • M V)) x := by
  let κ := Ax.adjoint k
  let g := (InnerProductSpace.toDual ℝ Vec3).symm fa
  have hg : innerSL ℝ g = fa := (InnerProductSpace.toDual ℝ Vec3).apply_symm_apply fa
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_transportedProfile hA hp).congr_fderiv ?_
  have hproj : oscillatoryPressureSlope M κ src V • κ =
      (‖κ‖ ^ 2)⁻¹ • rankOne ℝ κ κ (src - (2 : ℝ) • M V) := by
    simp only [oscillatoryPressureSlope, rankOne_apply, inner_sub_right, real_inner_smul_right,
      smul_smul, div_eq_mul_inv]
    rw [mul_comm]
  rw [← hproj]
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply, comp_apply, smulRight_apply, innerSL_apply_apply,
    toDual_apply_apply, inner_add_left, real_inner_smul_left, adjoint_inner_left]
  have hfa : fa (Ax v) = ⟪g, Ax v⟫_ℝ := by rw [← hg]; rfl
  rw [hfa]
  simp only [κ, adjoint_inner_left, smul_eq_mul, mul_comm, g]

/-- One physical derivative of the exact gradient profile gives the
higher oscillatory Hessian at the phase-graph point. -/
theorem norm_higherOscillatory_hessian_le {A : Velocity} {k : Vec3}
    {t ℓ h C budget : ℝ} {B : Vec3 → Vec3 →L[ℝ] Vec3}
    {p : Vec3 → ℝ} {G : ℝ → Vec3 → ℝ → Vec3}
    (hℓ : 0 < ℓ) (hh : 0 < h) (hC : 0 ≤ C) (hbudget : 0 ≤ budget)
    (hA : ContDiff ℝ ∞ (A t))
    (hB : ∀ x, B (A t x) = fderiv ℝ (A t) x) (hBreg : ContDiff ℝ ∞ B)
    (hGreg : ContDiff ℝ ∞ (Function.uncurry (G t)))
    (hcoeff : ∀ j ≤ 1, ∀ a, ℓ ^ j * ‖iteratedFDeriv ℝ j B a‖ ≤ C)
    (hG : PhaseJetBound 1 budget (scaledPhaseProfile ℓ h (G t)))
    (hgrad : gradient p = transportedProfile A k G t) (x : Vec3) :
    ‖Hess[p] x‖ ≤ 6 * ((ℓ⁻¹ + h⁻¹ * ‖k‖) * C) * budget := by
  have H := norm_iteratedFDeriv_transportedProfile_le
    (k := k) (γ := 1) (M := budget) hℓ hh hC zero_le_one hbudget hA hB hBreg hGreg 1 hcoeff
    (by simpa only [one_mul] using hG) x
  rw [norm_iteratedFDeriv_one, ← hgrad] at H
  simpa only [pow_one, one_mul, ← mul_assoc, show (3 : ℝ) * 2 = 6 by norm_num] using H

/-- The hierarchy supplies a gradient budget of order `λ^(-23/12)`.
One physical derivative costs `λ^(3/2)`, leaving the claimed negative Hessian
exponent. In detail: let the gradient of `p` be the reading on the torus, through a smooth map
`A t` with derivative `B` in labels, of a smooth profile `G t`. Let the weighted derivatives of
order at most one of `B` be at most `C`, those of the scaled profile at most `budget`, and let
`6 (ℓ⁻¹ + h⁻¹ |k|) C ≤ D N^(3/2)` and `budget ≤ K N^(-23/12)`, with `N > 0`. Then the Hessian of
`p` has norm at most `D K N^(-5/12)` at every point. With `N = λ` this is the bound (5.52) of the
paper for the higher oscillatory pressures. It is `norm_higherOscillatory_hessian_le` with the
two numerical bounds inserted. -/
theorem norm_higherOscillatory_hessian_le_at_hierarchy_scale {A : Velocity} {k : Vec3}
    {t ℓ h C budget N K D : ℝ} {B : Vec3 → Vec3 →L[ℝ] Vec3}
    {p : Vec3 → ℝ} {G : ℝ → Vec3 → ℝ → Vec3}
    (hN : 0 < N) (hℓ : 0 < ℓ) (hh : 0 < h) (hC : 0 ≤ C) (hbudget : 0 ≤ budget)
    (hA : ContDiff ℝ ∞ (A t))
    (hB : ∀ x, B (A t x) = fderiv ℝ (A t) x) (hBreg : ContDiff ℝ ∞ B)
    (hGreg : ContDiff ℝ ∞ (Function.uncurry (G t)))
    (hcoeff : ∀ j ≤ 1, ∀ a, ℓ ^ j * ‖iteratedFDeriv ℝ j B a‖ ≤ C)
    (hG : PhaseJetBound 1 budget (scaledPhaseProfile ℓ h (G t)))
    (hgrad : gradient p = transportedProfile A k G t)
    (hcost : 6 * ((ℓ⁻¹ + h⁻¹ * ‖k‖) * C) ≤ D * N ^ (3 / 2 : ℝ))
    (hjet : budget ≤ K * N ^ (-23 / 12 : ℝ)) (x : Vec3) :
    ‖Hess[p] x‖ ≤ D * K * N ^ (-5 / 12 : ℝ) := by
  have hcost₀ : 0 ≤ 6 * ((ℓ⁻¹ + h⁻¹ * ‖k‖) * C) := by positivity
  calc
    _ ≤ 6 * ((ℓ⁻¹ + h⁻¹ * ‖k‖) * C) * budget :=
      norm_higherOscillatory_hessian_le hℓ hh hC hbudget hA hB hBreg hGreg hcoeff hG hgrad x
    _ ≤ (D * N ^ (3 / 2 : ℝ)) * (K * N ^ (-23 / 12 : ℝ)) :=
      mul_le_mul hcost hjet hbudget (hcost₀.trans hcost)
    _ = _ := by
      rw [show (-5 / 12 : ℝ) = 3 / 2 + (-23 / 12) by norm_num, Real.rpow_add hN]
      ring

/-- The actual coefficient, wave vector and amplitude scales yield the
`λ^(-1/4)` one-sided bound for the primary phase term of Lemma 5.9. In detail: let `N ≥ 1`,
`κ ≠ 0`, `cutoff` in `[0, 1]`, `κ·M a ≥ 0`, `|κ| ≤ D² N`, `‖M‖ ≤ D` and `|a| ≤ 2 N^(-3/4)`. With
`c = wavePressureCoefficient cutoff κ a M` and `h = N^(-1/2)`, the quadratic form of
`-c F_h'(s) κ ⊗ κ` at `v` is at most `2 D³ N^(-1/4) |v|²`, for every phase `s`. With `N = λ` these
are the sizes of the wave vector, of the strain and of the seed on the envelope, and the result
is the bound `C D³ λ^(-1/4) Id` for the first tensor of (5.51) in the paper, with `C = 2`. The
proof combines `wavePrimaryPressure_leading_upper` with
`wavePressureCoefficient_mul_norm_sq_le`. -/
theorem wavePrimaryPressure_leading_upper_of_scale {N D cutoff : ℝ} (hN : 1 ≤ N)
    {κ a : Vec3} {M : Vec3 →L[ℝ] Vec3} (hκ : κ ≠ 0)
    (hcutoff : cutoff ∈ Set.Icc (0 : ℝ) 1) (hν : 0 ≤ ⟪κ, M a⟫_ℝ)
    (hκScale : ‖κ‖ ≤ D ^ 2 * N) (hM : ‖M‖ ≤ D)
    (ha : ‖a‖ ≤ 2 * N ^ (-3 / 4 : ℝ)) (s : ℝ) (v : Vec3) :
    let c := wavePressureCoefficient cutoff κ a M
    let h := N ^ (-1 / 2 : ℝ)
    ⟪v, ((-(c * waveSlope h s)) • rankOne ℝ κ κ) v⟫_ℝ ≤
      (2 * D ^ 3 * N ^ (-1 / 4 : ℝ)) * ‖v‖ ^ 2 := by
  let c := wavePressureCoefficient cutoff κ a M
  let h := N ^ (-1 / 2 : ℝ)
  have hN₀ : 0 < N := by linarith
  have hD : 0 ≤ D := (norm_nonneg _).trans hM
  have hh : 0 < h := Real.rpow_pos_of_pos hN₀ _
  have hh₁ : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num)
  obtain ⟨hc, hck⟩ := wavePressureCoefficient_mul_norm_sq_le hκ hcutoff hν
  have hcScale : c * ‖κ‖ ^ 2 ≤ 4 * D ^ 3 * N ^ (1 / 4 : ℝ) := calc
    _ ≤ 2 * ‖κ‖ * ‖M‖ * ‖a‖ := hck
    _ ≤ 2 * (D ^ 2 * N) * D * (2 * N ^ (-3 / 4 : ℝ)) := by gcongr
    _ = _ := by
      rw [show (1 / 4 : ℝ) = 1 + (-3 / 4) by norm_num, Real.rpow_add hN₀, Real.rpow_one]
      ring
  have heq : h / 2 * (4 * D ^ 3 * N ^ (1 / 4 : ℝ)) =
      2 * D ^ 3 * N ^ (-1 / 4 : ℝ) := by
    rw [show (-1 / 4 : ℝ) = (-1 / 2 : ℝ) + 1 / 4 by norm_num, Real.rpow_add hN₀]
    dsimp [h]
    ring
  change ⟪v, ((-(c * waveSlope h s)) • rankOne ℝ κ κ) v⟫_ℝ ≤ _
  refine (wavePrimaryPressure_leading_upper hh hh₁ hc s κ v).trans ?_
  change h / 2 * c * ‖κ‖ ^ 2 * ‖v‖ ^ 2 ≤ _
  rw [mul_assoc (h / 2) c, ← heq]
  gcongr

/-- The pressure geometric remainder at the primary hierarchy scale. The
geometric terms have norm of order `λ^(-3/4)`. In detail: let `N ≥ 1`, `D ≥ 0`, `0 ≤ B` and
`B ≤ K N^(-9/4)`. For numbers `F`, `P`, `c`, vectors `κ`, `gc` and operators `Hφ`, `Hc` with
`|κ| ≤ D N`, `‖Hφ‖ ≤ D N`, `|F| |gc| ≤ D √N B`, `|F| |c| ≤ D √N B` and `‖P Hc‖ ≤ D B`, the operator
`-F (gc ⊗ κ + κ ⊗ gc + c Hφ) - P Hc` has norm at most `(3 D² + D) K N^(-3/4)`. With `F = F_h(φ)`,
`P = P_h(φ)`, `gc = ∇c`, `Hφ = D²φ`, `Hc = D²c` these are the terms of (5.51) other than the
signed one, and the result is the paper's bound `C D^C λ^(-3/4)` for their sum. It is
`norm_wavePrimaryPressure_geometricRemainder_le` with the bound for `B` inserted. -/
theorem norm_wavePrimaryPressure_geometricRemainder_le_at_hierarchy_scale
    {N B D K : ℝ} (hN : 1 ≤ N) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hbudget : B ≤ K * N ^ (-9 / 4 : ℝ))
    (F P c : ℝ) (κ gc : Vec3) (Hφ Hc : Vec3 →L[ℝ] Vec3)
    (hκ : ‖κ‖ ≤ D * N) (hφ : ‖Hφ‖ ≤ D * N)
    (hgc : ‖F‖ * ‖gc‖ ≤ D * Real.sqrt N * B)
    (hF : ‖F‖ * ‖c‖ ≤ D * Real.sqrt N * B)
    (hP : ‖P • Hc‖ ≤ D * B) :
    ‖- (F • (rankOne ℝ gc κ + rankOne ℝ κ gc + c • Hφ)) - P • Hc‖ ≤
      ((3 * D ^ 2 + D) * K) * N ^ (-3 / 4 : ℝ) := by
  have hN₀ : 0 < N := by linarith
  calc
    _ ≤ (3 * D ^ 2 + D) * (N * Real.sqrt N * B) :=
      norm_wavePrimaryPressure_geometricRemainder_le hN hB hD F P c κ gc Hφ Hc
        hκ hφ hgc hF hP
    _ ≤ (3 * D ^ 2 + D) * (N * Real.sqrt N * (K * N ^ (-9 / 4 : ℝ))) := by gcongr
    _ = _ := by
      rw [Real.sqrt_eq_rpow, show (-3 / 4 : ℝ) = 1 + 1 / 2 + (-9 / 4) by norm_num,
        Real.rpow_add hN₀, Real.rpow_add hN₀, Real.rpow_one]
      ring

/-- The four pressure contributions in the order of the proof of (5.49).
The higher oscillatory Hessian carries the decay from its gradient, and
the mean Hessian carries the decay from the mean equation. In detail: let `N ≥ 1` and
`b, c, d ≥ 0`. If `H = L + G + O + M`, where the quadratic form of `L` at every `v` is at most
`a N^(-1/4) |v|²` and the norms of `G`, `O`, `M` are at most `b N^(-3/4)`, `c N^(-5/12)` and
`d N^(-5/2)`, then the quadratic form of `H` at `v` is at most `(a + b + c + d) N^(-1/4) |v|²`. Here
`L` is the signed term of the leading Hessian, `G` its other terms, `O` the Hessian of the
higher oscillatory pressures and `M` that of the mean pressures; the conclusion is the bound
(5.49) of Lemma 5.9 of the paper at one point. The proof replaces the three smaller powers of
`N` by `N^(-1/4)` and applies `wavePressure_hessian_quadratic_upper`. -/
theorem wavePressure_hessian_upper_of_scales {H L G O M : Vec3 →L[ℝ] Vec3}
    {N a b c d : ℝ} (hN : 1 ≤ N)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hH : H = L + G + O + M)
    (hL : ∀ v, ⟪v, L v⟫_ℝ ≤ (a * N ^ (-1 / 4 : ℝ)) * ‖v‖ ^ 2)
    (hG : ‖G‖ ≤ b * N ^ (-3 / 4 : ℝ))
    (hO : ‖O‖ ≤ c * N ^ (-5 / 12 : ℝ))
    (hM : ‖M‖ ≤ d * N ^ (-5 / 2 : ℝ)) (v : Vec3) :
    ⟪v, H v⟫_ℝ ≤ ((a + b + c + d) * N ^ (-1 / 4 : ℝ)) * ‖v‖ ^ 2 := by
  have hG' := hG.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN (show (-3 / 4 : ℝ) ≤ -1 / 4 by norm_num)) hb)
  have hO' := hO.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN (show (-5 / 12 : ℝ) ≤ -1 / 4 by norm_num)) hc)
  have hM' := hM.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hN (show (-5 / 2 : ℝ) ≤ -1 / 4 by norm_num)) hd)
  simpa only [add_mul] using wavePressure_hessian_quadratic_upper hH hL hG' hO' hM' v

end

end TorusEuler
