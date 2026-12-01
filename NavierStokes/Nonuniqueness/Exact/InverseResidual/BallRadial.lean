/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallAssembly
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallEnergy
public import PDE.Analysis.MeasureTheory.Integral.CollarEstimate

/-!
# The pairing of the fields `Q ψ̄_a + P_a` is invariant under the rotations and integrable

## Motivation

The radial rule for the Gram matrix on the ball of the fields `P_a + Q ψ̄_a` of the certificate
of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the integrand
`inversePairingFun a b` to be invariant under the rotations about the axis and integrable on
the ball. Are these two hypotheses of `abs_integral_ball_inversePairing_sub_le` true?

## The idea

A table field is an axisymmetric field, which commutes with the rotations about the axis at
every point off the axis. The smooth function of an eigenfunction is a combination of Bessel
fields, which commutes with them everywhere, and `Q` is the operator of a matrix in the
spherical frame, which commutes with them off the axis. So `P_a + Q ψ̄_a` commutes with the
rotations off the axis; on the axis a rotation moves nothing. The pairing of two such fields is
invariant. Both fields are square integrable on the ball: the table field on `ℝ³`, and
`Q ψ̄_a` because it agrees almost everywhere on the ball with `Q` of the class `psiEven a`.

## Main results

* `FiniteRank.tableField_axisRotation` (all scales, all tables): off the axis a table field
  commutes with the rotations about the axis.
* `Forcing.isInvariantUnderAxisRotation_inner_of_off_axis` (all pairs of fields that commute
  with the rotations off the axis): their pairing is invariant.
* `Forcing.frameOperator_apply_axisRotation` (all frame matrices, all equivariant fields): the
  image of the field commutes with the rotations off the axis.
* `inverseYFun_axisRotation`, `isInvariantUnderAxisRotation_inversePairingFun`,
  `memLp_two_inverseYFun`, `integrableOn_inversePairingFun` (one example).
* `abs_integral_ball_inversePairing_sub_le_of_radial` (one example, conditional): the statement
  of `abs_integral_ball_inversePairing_sub_le` with the radial function as its only hypothesis
  on the integrand.

## Relations

Level 8's `axisymmetricField_axisRotation`, `isInvariantUnderAxisRotation_normSq_sub` (the case
of the norm of a difference, `Profile/FiniteRank/IntermediateBallEnergy.lean`),
`axisRotation_of_mem_symmetryAxis`, `isEquivariantUnderAxisRotation_combination`; PDEAtlas's
`frameOperator_axialRotation` (staged), `inner_axisRotation_axisRotation`,
`isInvariantUnderAxisRotation_inner` (both fields equivariant everywhere),
`MeasureTheory.integrable_inner_of_memLp_two`; `memLp_two_tableField`, `memLp_two_Q_psiEven`,
`psiEven_ae`.

## What stays open

The radial function `f` of the integrand, its smoothness and the bounds of its derivatives of
orders `64` and `1` on `[0, 32]`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real Finset CAS.Numerics
open PDE.Analysis (TrigPoly2)
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball (axisRotation_of_mem_symmetryAxis
  isEquivariantUnderAxisRotation_combination evenMode evenRoot)
open scoped ContDiff RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.FiniteRank

/-- **Off the axis a table field commutes with the rotations about the axis**, for every scale
and every table. Level 8's `intermediateField_axisRotation` is the case of its tables, times
the normalization of its fields. -/
theorem tableField_axisRotation {Dβ Dθ : ℕ} (s : ℝ) (p : Fin 3 → TrigPoly2 Dβ Dθ ℝ) (φ : ℝ)
    {x : ℝ^3} (hx : x ∉ symmetryAxis) :
    tableField s p (axisRotation φ x) = axisRotation φ (tableField s p x) := by
  simp only [tableField, compactifiedFrameField]
  exact axisymmetricField_axisRotation _ φ hx

end NavierStokes.Nonuniqueness.FiniteRank

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-- **The pairing of two fields that commute with the rotations off the axis is invariant
under the rotations.** On the axis a rotation fixes the point. This is PDEAtlas's
`isInvariantUnderAxisRotation_inner` with the hypothesis off the axis only, and level 8's
`isInvariantUnderAxisRotation_normSq_sub` is the case of a difference paired with itself. -/
theorem isInvariantUnderAxisRotation_inner_of_off_axis {u v : ℝ^3 → ℝ^3}
    (hu : ∀ φ x, x ∉ symmetryAxis → u (axisRotation φ x) = axisRotation φ (u x))
    (hv : ∀ φ x, x ∉ symmetryAxis → v (axisRotation φ x) = axisRotation φ (v x)) :
    IsInvariantUnderAxisRotation fun x ↦ ⟪u x, v x⟫ := by
  intro φ x
  by_cases hx : x ∈ symmetryAxis
  · simp only [axisRotation_of_mem_symmetryAxis hx]
  · simp only [hu φ x hx, hv φ x hx, inner_axisRotation_axisRotation]

/-- **The image of an equivariant field under the operator of a frame matrix commutes with the
rotations off the axis**: `K(R x) (u (R x)) = R (K(x) (u x))` for `x` off the axis. -/
theorem frameOperator_apply_axisRotation (S : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    {u : ℝ^3 → ℝ^3} (hu : IsEquivariantUnderAxisRotation u) (φ : ℝ) {x : ℝ^3}
    (hx : x ∉ symmetryAxis) :
    frameOperator S (axisRotation φ x) (u (axisRotation φ x)) =
      axisRotation φ (frameOperator S x (u x)) := by
  have hS := frameOperator_axialRotation S φ hx (axisRotation φ (u x))
  have hinv : (axialRotation φ).symm (axisRotation φ (u x)) = u x := by
    rw [← coe_axialRotation, LinearIsometryEquiv.symm_apply_apply]
  simp only [coe_axialRotation, hinv] at hS
  rw [hu φ x]
  exact hS

end NavierStokes.Nonuniqueness.Exact.Forcing

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.FiniteRank (tableField tableField_axisRotation
  memLp_two_tableField)

/-- The smooth function of a retained even eigenfunction commutes with the rotations about the
axis. -/
theorem isEquivariantUnderAxisRotation_evenPsiFun (a : Fin 18) :
    IsEquivariantUnderAxisRotation (evenPsiFun a) := by
  have h := isEquivariantUnderAxisRotation_combination (fun m : Fin 1257 ↦ (evenMode m).kind)
    (fun m ↦ (evenMode m).degree) evenRoot (fun m ↦ evenCoeff m a)
  intro ψ y
  rw [evenPsiFun_eq, evenPsiFun_eq]
  exact h ψ y

/-- **Off the axis the smooth function `P_a + Q ψ̄_a` commutes with the rotations about the
axis.** -/
theorem inverseYFun_axisRotation (a : Fin 18) (φ : ℝ) {x : ℝ^3} (hx : x ∉ symmetryAxis) :
    inverseYFun a (axisRotation φ x) = axisRotation φ (inverseYFun a x) := by
  have hQ : Q (axisRotation φ x) (evenPsiFun a (axisRotation φ x)) =
      axisRotation φ (Q x (evenPsiFun a x)) :=
    frameOperator_apply_axisRotation (compensation.matrix 32)
      (isEquivariantUnderAxisRotation_evenPsiFun a) φ hx
  unfold inverseYFun
  rw [tableField_axisRotation 22 _ φ hx, hQ, ← coe_axialRotation, _root_.map_add]

/-- **The pairing of the smooth functions of two fields `P_c + Q ψ̄_c` is invariant under the
rotations about the axis.** -/
theorem isInvariantUnderAxisRotation_inversePairingFun (a b : Fin 18) :
    IsInvariantUnderAxisRotation (inversePairingFun a b) :=
  isInvariantUnderAxisRotation_inner_of_off_axis
    (fun φ _ hx ↦ inverseYFun_axisRotation a φ hx)
    (fun φ _ hx ↦ inverseYFun_axisRotation b φ hx)

/-- **The smooth function `P_a + Q ψ̄_a` is square integrable on the ball of radius `32`.** -/
theorem memLp_two_inverseYFun (a : Fin 18) :
    MemLp (inverseYFun a) 2 (volume.restrict (ball (0 : ℝ^3) 32)) := by
  have h1 : MemLp (fun y ↦ tableField 22 (inverseTable a) y + Q y (psiEven a y)) 2 volume :=
    (memLp_two_tableField (s := 22) (by norm_num) (velocityParity_inverseTable a)).add
      (memLp_two_Q_psiEven a)
  refine (h1.restrict _).ae_eq ?_
  filter_upwards [psiEven_ae a] with y hy
  unfold inverseYFun
  rw [hy]

/-- **The pairing of the smooth functions of two fields `P_c + Q ψ̄_c` is integrable on the
ball of radius `32`.** -/
theorem integrableOn_inversePairingFun (a b : Fin 18) :
    IntegrableOn (inversePairingFun a b) (ball (0 : ℝ^3) 32) :=
  integrable_inner_of_memLp_two (memLp_two_inverseYFun a) (memLp_two_inverseYFun b)

/-- **The Gram entries on the ball of the fields `P_a + Q ψ̄_a` from the node family, with the
radial function as the only hypothesis on the integrand (conditional).** Let the flag of the
kernel be `1` and the test of the table sums pass at all `1280` nodes, and let `f` be smooth,
equal to `r² ∫₀^π inversePairingFun a b (point r θ 0) sin θ dθ` on `(0, 32)`, with bounds `B`
and `D` of its derivatives of orders `64` and `1` on `[0, 32]` and the remainder constant `c`.
Then the conclusion of `abs_integral_ball_inversePairing_sub_le` holds for `a ≤ b`. -/
theorem abs_integral_ball_inversePairing_sub_le_of_radial
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut p i) = 1)
    (habs : ∀ p < 40, ∀ i < 32, inverseBallAbsOk p i = true) {a b : Fin 18} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfF : ∀ r ∈ Ioo (0 : ℝ) 32,
      r ^ 2 * ∫ θ in (0 : ℝ)..π, inversePairingFun a b (point r θ 0) * sin θ = f r)
    {B D c : ℝ} (hB : ∀ x ∈ Icc (0 : ℝ) 32, |iteratedDeriv 64 f x| ≤ B)
    (hD : ∀ x ∈ Icc (0 : ℝ) 32, |deriv f x| ≤ D)
    (hc : 40 * ((32 / 40 / 2 : ℝ) ^ 2 * D * (1 / 10 ^ 29) +
      (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * (B / ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ c) :
    |(∫ y in ball (0 : ℝ^3) 32, inversePairing a b y) - tabGramValue 18 inverseBallOut a b| ≤
      tabGramErrorOf (1280 * (6 * (1 / 32 : ℝ) ^ 2 + inverseBallRE) / 2 ^ 65) inverseBallRE
          inverseBallRho (tabGramValue 18 inverseBallOut a a)
          (tabGramValue 18 inverseBallOut b b) + 2 * π * c :=
  abs_integral_ball_inversePairing_sub_le hflags habs hab
    (isInvariantUnderAxisRotation_inversePairingFun a b) (integrableOn_inversePairingFun a b)
    hf hfF hB hD hc

end NavierStokes.Nonuniqueness.Exact.November
