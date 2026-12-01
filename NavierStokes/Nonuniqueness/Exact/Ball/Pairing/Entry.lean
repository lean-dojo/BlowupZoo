/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.Weights
public import NavierStokes.Nonuniqueness.Ball.QMatrix.RemainderBounds

/-!
# An entry of the matrix (6.6) from the exact sum of a block, for any expansion

## Motivation

An entry of the matrix `A` of (6.6) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 63) is the
integral `∫_{B(0,32)} ⟪ψ, Q ψ'⟫` of two ball modes against the compensation matrix. The kernel
computes an integer for it, the exact sum of a block. How far is `2π κ κ'` times that integer
from the integral, for the `Q` of any expansion with the bases of p. 61?

## The idea

After the integral in the polar angle the entry is `2π ∫₀³² f` for a smooth radial function `f`.
The integral is replaced by a composite rule on `24` panels with `32` nodes each, the rule of
level 8: its nodes are the Gauss-Legendre nodes rounded to rational numbers, and its error is a
multiple of the derivative of order `64` of `f`. At a node, `h w f` is a sum over the frame pairs
of a weight times two radial factors, and the kernel has all three within known errors: the weight
within an error `η` (`Pairing/Weights.lean`: `900 / 2 ^ 48` from the slots of the angular rows,
`311 / 2 ^ 48` from the bound `100` of the angular integrals) and the factors within the errors of
level 8's node tables. The derivatives of `f` are bounded by rates: a mode of `Q` has rate at most
`(2m + 2) π / 64`, and the radial factors of the ball modes have the rates of level 8. So the
remainder is a constant `c` times the amplitudes of the two modes, where `c` comes from two sums
of absolute coefficients of `Q`, of order `1` and of order `64`.

This is not the quadrature of the paper. Section 7.2 uses the composite seven-point rule with
the derivative of order `8`, and the authors' code uses `18001` nodes in the radius. The rule
here has `768` nodes and proves the same statement about the same integral: it is the rule for
which level 8 has kernel-checked tables of the radial factors of all `2517` ball modes.

## Main results

All for every expansion of size `300` by `150` with a Dirichlet radial family, every table of
radial combinations and every pair of groups of degrees below `100` (scope: all).

* `Expansion.radialCoefficient`, `Expansion.iteratedDerivBoundOn_radialFunction_rates`: the
  derivatives of the radial integrand, with one rate for each radial mode.
* `Expansion.integral_ball_inner_besselBasis_operator_mem`: the pairing of two Bessel fields
  from a valid Hermite rule.
* `abs_node_sub_le`: one node, for node weights within `η` of the real weights.
* `integral_block_entry_le_of_weight`: the pairing of two modes is
  `2π κ κ' blockExact / 2 ^ 144` up to the errors of the factors, of the weights (`η`) and of
  the rule.
* `integral_block_entry_le`: the case `η = 900 / 2 ^ 48`, for every table of radial
  combinations.

## Relations

`integral_block_entry_le` is level 8's theorem of that name
(`NavierStokes/Nonuniqueness/Ball/QMatrix/BlockEntry.lean`) with the expansion and its two
budgets as arguments, and `integral_block_entry_le_of_weight` has the error of a node weight
as one more argument; level 8's constant `1 / 2 ^ 44` is the case of the budget `6 · 10 ^ 98`.
`rowFactor`, `colFactor`, `abs_prod_sub_le`, `sum_frame_eq_sum_fp`, `radialRule` and the
derivative bounds of the radial factors are level 8's. The entry as a radial integral is
`Expansion.integral_ball_inner_besselBasis_operator_eq_radial`. The certificate of the
November matrix in `ExactCert/Ball/` uses the theorem for every block.

## What stays open

The paper's own rule for an entry, with its remainder in closed form, is
`Expansion.abs_integral_ball_sub_composite_le_bound` (`Compensation/EntryQuadrature.lean`). No
table of the radial factors at its nodes exists, so no certificate uses it.
-/

@[expose] public section

open Finset Real Set PDE.Fluid.Stokes.Ball PDE.Analysis CAS.Numerics CAS.Continuum
open NavierStokes.SpectralProfile
open scoped RealInnerProductSpace ContDiff
open NavierStokes.Nonuniqueness.Ball (ModeGroup fpCount fpI fpJ fpRow fpCol nodeRowAt
  compensationSlot nodeR nodeWAt nodeW rowFactor colFactor sum_panels_eq nodeR_eq nodeWAt_eq
  abs_prod_sub_le sum_frame_eq_sum_fp frameSupported_basisFrameRadial
  frameSupported_basisRadialAmplitude
  basisFrameRadial contDiff_basisFrameRadial basisRadialAmplitude basisRadialAmplitude_nonneg
  basisRadialRate basisRadialRate_nonneg iteratedDerivBoundOn_basisFrameRadial radialRule
  radialRule_valid radialRule_weight_pos radialRule_slopeMass_le
  radialRule_nodalSquareIntegral_le ballQuadratureValue ballQuadratureError panelPoint_mem
  IteratedDerivBoundOn.finsetSum IteratedDerivBoundOn.mul_pow_expSum BasisParameters)

namespace NavierStokes.Nonuniqueness.Exact

namespace Expansion

variable {M L : ℕ} (Q : Expansion M L)

/-! ### The derivatives of the radial integrand -/

/-- The coefficient `∑ₙ qₘₙ Aₙ` of the radial mode `m` in the factor of the frame pair `(i, j)`
of two modes, with the angular integrals `Aₙ` of the pair. -/
noncomputable def radialCoefficient (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ)
    (i j : Fin 3) (m : Fin M) : ℝ :=
  ∑ n : Fin L, Q.coefficient (compensationSlot i j) m n * Q.angularIntegral k l k' l' i j n

/-- The radial integrand with the radial modes collected. -/
theorem radialFunction_eq_radialCoefficient (R₀ : ℝ) (k : ModeKind) (l : ℕ) (α : ℝ)
    (k' : ModeKind) (l' : ℕ) (α' r : ℝ) :
    Q.radialFunction R₀ k l α k' l' α' r =
      r ^ 2 * ∑ i, ∑ j, basisFrameRadial R₀ k l α r i * basisFrameRadial R₀ k' l' α' r j *
        ∑ m : Fin M, Q.radialCoefficient k l k' l' i j m *
          (Q.radial (compensationSlot i j)).mode m (π * r / (2 * R₀)) := by
  unfold radialFunction radialCoefficient
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine sum_congr rfl fun m _ ↦ ?_
  rw [sum_mul]
  exact sum_congr rfl fun n _ ↦ by ring

/-- The functions of the four families have the rate `(2m + 2) π / 64` in `r` on the ball of
radius `32`. -/
theorem _root_.NavierStokes.Nonuniqueness.Exact.TrigFamily.iteratedDerivBoundOn_mode_rate
    (f : TrigFamily) (m : ℕ) (s : Set ℝ) :
    IteratedDerivBoundOn (fun r ↦ f.mode m (π * r / (2 * 32))) s
      fun k ↦ 1 * ((2 * m + 2) * π / 64) ^ k := by
  have hcos (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 2 * m + 2) :
      IteratedDerivBoundOn (fun r ↦ cos (c * π / 64 * r)) s
        fun k ↦ 1 * ((2 * m + 2) * π / 64) ^ k :=
    (iteratedDerivBoundOn_cos_mul _ s).mono fun k ↦ by
      rw [one_mul]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
      rw [abs_of_nonneg (by positivity)]
      have := pi_pos
      gcongr
  have hsin (c : ℝ) (hc0 : 0 ≤ c) (hc : c ≤ 2 * m + 2) :
      IteratedDerivBoundOn (fun r ↦ sin (c * π / 64 * r)) s
        fun k ↦ 1 * ((2 * m + 2) * π / 64) ^ k :=
    (iteratedDerivBoundOn_sin_mul _ s).mono fun k ↦ by
      rw [one_mul]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
      rw [abs_of_nonneg (by positivity)]
      have := pi_pos
      gcongr
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  cases f
  · have e : (fun r : ℝ ↦ TrigFamily.cosEven.mode m (π * r / (2 * 32))) =
        fun r ↦ cos (2 * (m : ℝ) * π / 64 * r) := by
      funext r; simp only [TrigFamily.mode]; ring_nf
    rw [e]
    exact hcos _ (by positivity) (by linarith)
  · have e : (fun r : ℝ ↦ TrigFamily.sinEven.mode m (π * r / (2 * 32))) =
        fun r ↦ sin ((2 * (m : ℝ) + 2) * π / 64 * r) := by
      funext r; simp only [TrigFamily.mode]; ring_nf
    rw [e]
    exact hsin _ (by positivity) le_rfl
  · have e : (fun r : ℝ ↦ TrigFamily.sinOdd.mode m (π * r / (2 * 32))) =
        fun r ↦ sin ((2 * (m : ℝ) + 1) * π / 64 * r) := by
      funext r; simp only [TrigFamily.mode]; ring_nf
    rw [e]
    exact hsin _ (by positivity) (by linarith)
  · have e : (fun r : ℝ ↦ TrigFamily.cosOdd.mode m (π * r / (2 * 32))) =
        fun r ↦ cos ((2 * (m : ℝ) + 1) * π / 64 * r) := by
      funext r; simp only [TrigFamily.mode]; ring_nf
    rw [e]
    exact hcos _ (by positivity) (by linarith)

/-- **Derivative bounds with one rate for each radial mode.** The radial integrand of the
pairing on the ball of radius `32` has, on `[0, 32]`, the bound
`32² ∑ᵢⱼ aᵢ a'ⱼ ∑ₘ |cᵢⱼₘ| (2 / 32 + ρ + ρ' + (2m + 2) π / 64) ^ n` for its derivative of order
`n`, with the amplitudes `a`, `a'` and the rates `ρ`, `ρ'` of the radial factors of the two
modes. -/
theorem iteratedDerivBoundOn_radialFunction_rates (k : ModeKind) (l : ℕ) (α : ℝ) (k' : ModeKind)
    (l' : ℕ) (α' : ℝ) :
    IteratedDerivBoundOn (Q.radialFunction 32 k l α k' l' α') (Icc 0 32) fun n ↦
      32 ^ 2 * ∑ i, ∑ j, basisRadialAmplitude k l α i * basisRadialAmplitude k' l' α' j *
        ∑ m : Fin M, |Q.radialCoefficient k l k' l' i j m| *
          (2 / 32 + (basisRadialRate 32 l α + basisRadialRate 32 l' α' +
            (2 * (m : ℝ) + 2) * π / 64)) ^ n := by
  have h32 : (0 : ℝ) < 32 := by norm_num
  have hpow := iteratedDerivBoundOn_pow h32 (s := Icc 0 32)
    (fun x hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2) 2
  have hmodec (i j : Fin 3) (m : Fin M) : ContDiff ℝ ∞ fun r : ℝ ↦
      Q.radialCoefficient k l k' l' i j m *
        (Q.radial (compensationSlot i j)).mode m (π * r / (2 * 32)) :=
    contDiff_const.mul (((Q.radial _).contDiff_mode m).comp (by fun_prop))
  have hG (i j : Fin 3) : IteratedDerivBoundOn (fun r ↦ ∑ m : Fin M,
      Q.radialCoefficient k l k' l' i j m *
        (Q.radial (compensationSlot i j)).mode m (π * r / (2 * 32))) (Icc 0 32)
      (expSum (fun m : Fin M ↦ |Q.radialCoefficient k l k' l' i j m|)
        fun m ↦ (2 * (m : ℝ) + 2) * π / 64) := by
    refine (IteratedDerivBoundOn.finsetSum (t := Finset.univ) (fun m _ ↦ hmodec i j m)
      fun m _ ↦ (((Q.radial (compensationSlot i j)).iteratedDerivBoundOn_mode_rate m
        (Icc (0 : ℝ) 32)).const_mul (Q.radialCoefficient k l k' l' i j m))).mono
      fun n ↦ le_of_eq ?_
    simp only [expSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hR (i j : Fin 3) := (iteratedDerivBoundOn_basisFrameRadial h32 k l α i).mul_pow
    (contDiff_basisFrameRadial 32 k l α i) (contDiff_basisFrameRadial 32 k' l' α' j)
    (iteratedDerivBoundOn_basisFrameRadial h32 k' l' α' j)
  have hRc (i j : Fin 3) : ContDiff ℝ ∞ fun r ↦
      basisFrameRadial 32 k l α r i * basisFrameRadial 32 k' l' α' r j :=
    (contDiff_basisFrameRadial 32 k l α i).mul (contDiff_basisFrameRadial 32 k' l' α' j)
  have hGc (i j : Fin 3) : ContDiff ℝ ∞ fun r ↦ ∑ m : Fin M,
      Q.radialCoefficient k l k' l' i j m *
        (Q.radial (compensationSlot i j)).mode m (π * r / (2 * 32)) :=
    ContDiff.sum fun m _ ↦ hmodec i j m
  have hterm (i j : Fin 3) :=
    IteratedDerivBoundOn.mul_pow_expSum (hRc i j) (hGc i j) (hR i j) (hG i j)
  have hsq : ContDiff ℝ ∞ fun x : ℝ ↦ x ^ 2 := by fun_prop
  have htc (i j : Fin 3) : ContDiff ℝ ∞ fun r ↦
      basisFrameRadial 32 k l α r i * basisFrameRadial 32 k' l' α' r j *
        ∑ m : Fin M, Q.radialCoefficient k l k' l' i j m *
          (Q.radial (compensationSlot i j)).mode m (π * r / (2 * 32)) :=
    (hRc i j).mul (hGc i j)
  have hfull (i j : Fin 3) := IteratedDerivBoundOn.mul_pow_expSum hsq (htc i j) hpow (hterm i j)
  have hall := IteratedDerivBoundOn.finsetSum (t := Finset.univ)
    (f := fun i r ↦ ∑ j, r ^ 2 * (basisFrameRadial 32 k l α r i *
      basisFrameRadial 32 k' l' α' r j * ∑ m : Fin M,
        Q.radialCoefficient k l k' l' i j m *
          (Q.radial (compensationSlot i j)).mode m (π * r / (2 * 32))))
    (fun i _ ↦ ContDiff.sum fun j _ ↦ hsq.mul (htc i j))
    fun i _ ↦ IteratedDerivBoundOn.finsetSum (t := Finset.univ)
      (fun j _ ↦ hsq.mul (htc i j)) fun j _ ↦ hfull i j
  refine (hall.congr ?_).mono fun n ↦ le_of_eq ?_
  · funext r
    rw [radialFunction_eq_radialCoefficient, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    push_cast
    ring

/-! ### The rule -/

/-- **Certified quadrature for the pairing of two Bessel fields** through the matrix of an
expansion on `B(0, 32)`: the integral lies in `[2π (c - ε), 2π (c + ε)]` for the value `c` and
the error budget `ε` of a valid Hermite rule applied to the radial integrand. -/
theorem integral_ball_inner_besselBasis_operator_mem (h : Q.RadialDirichlet) {n : ℕ}
    (q : HermiteRule n) (hq : q.Valid) {P : ℕ} (hP : 0 < P) {k k' : ModeKind} {l l' : ℕ}
    {α α' : ℝ} (hk : BasisParameters k l α) (hk' : BasisParameters k' l' α') (B D : ℕ → ℝ)
    (hB : ∀ p < P, ∀ x ∈ Icc (HermiteRule.panelPoint 0 32 P p)
      (HermiteRule.panelPoint 0 32 P (p + 1)),
      |iteratedDeriv (2 * n) (Q.radialFunction 32 k l α k' l' α') x| ≤ B p)
    (hD : ∀ p < P, ∀ x ∈ Icc (HermiteRule.panelPoint 0 32 P p)
      (HermiteRule.panelPoint 0 32 P (p + 1)),
      |deriv (Q.radialFunction 32 k l α k' l' α') x| ≤ D p)
    (y e : ℕ → Fin n → ℝ)
    (hy : ∀ p < P, ∀ i,
      |Q.radialFunction 32 k l α k' l' α' (q.panelNode 0 32 P p i) - y p i| ≤ e p i) :
    ∫ x in Metric.ball (0 : ℝ^3) 32, ⟪besselBasis 32 k l α x,
        Q.operator 32 x (besselBasis 32 k' l' α' x)⟫ ∈
      Icc (2 * π * (ballQuadratureValue q 32 P y - ballQuadratureError q 32 P B D e))
        (2 * π * (ballQuadratureValue q 32 P y + ballQuadratureError q 32 P B D e)) := by
  rw [Q.integral_ball_inner_besselBasis_operator_eq_radial h (by norm_num) hk hk']
  have hc := q.abs_integral_sub_composite_le hq
    (Q.contDiff_radialFunction 32 k l α k' l' α') (by norm_num : (0 : ℝ) < 32) hP B D
    hB hD y e hy
  simp only [sub_zero] at hc
  have h' := abs_le.mp hc
  have hpi : 0 ≤ 2 * π := by positivity
  constructor
  · exact mul_le_mul_of_nonneg_left (by unfold ballQuadratureValue ballQuadratureError; linarith)
      hpi
  · exact mul_le_mul_of_nonneg_left (by unfold ballQuadratureValue ballQuadratureError; linarith)
      hpi

end Expansion

namespace Ball.Pairing

variable {Q : Expansion 300 150} {g : ℕ → Fin 6 → ℕ}

/-! ### The exact sum of a block and one node -/

/-- Dividing the exact block integer by `2 ^ 144` gives the real weighted sum over the `768`
nodes and the frame slot pairs of the node weight times the two stored factors. -/
theorem blockExact_div (g : ℕ → Fin 6 → ℕ) (nodeRow : ℕ → ℕ → ℕ → ℕ) (G G' : ModeGroup)
    (t : List (ℕ × ℕ)) (x y : ℕ) :
    (blockExact (weightAt g G G' t) nodeRow G G' x y : ℝ) / 2 ^ 144 =
      ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
        weightReal g G G' t k j * rowFactor nodeRow G G' x k j * colFactor nodeRow G G' y k j := by
  unfold blockExact weightReal rowFactor colFactor
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_div]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

/-- **One node.** At node `k` the weighted integrand `h wᵢ f(xₖ)` is within `E_k` of
`κ κ' ∑ⱼ cⱼ aⱼ bⱼ` for the computed node weights and the stored factors, when every node weight
of the node is within `η` of the real weight. -/
theorem abs_node_sub_le {G G' : ModeGroup} {nodeRow : ℕ → ℕ → ℕ → ℕ}
    {x y k : ℕ} {α α' κ κ' δ δ' μ μ' η : ℝ}
    (hW : ∀ j < fpCount G.kind G'.kind,
      |((weightAt g G G' (blockAngularRows Q.angular G G') k j : ℝ) - 2 ^ 140) / 2 ^ 48 -
        nodeWAt k * Q.pairFactor 32 G.kind G.degree G'.kind G'.degree
          (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j) (nodeR k)| ≤ η)
    (hA : ∀ j < fpCount G.kind G'.kind, |basisFrameRadial 32 G.kind G.degree α (nodeR k)
      (fpI G.kind G'.kind j) - κ * rowFactor nodeRow G G' x k j| ≤ |κ| * δ)
    (hB : ∀ j < fpCount G.kind G'.kind, |basisFrameRadial 32 G'.kind G'.degree α' (nodeR k)
      (fpJ G.kind G'.kind j) - κ' * colFactor nodeRow G G' y k j| ≤ |κ'| * δ')
    (hμ : ∀ j < fpCount G.kind G'.kind, |rowFactor nodeRow G G' x k j| ≤ μ)
    (hμ' : ∀ j < fpCount G.kind G'.kind, |colFactor nodeRow G G' y k j| ≤ μ')
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') :
    |nodeWAt k * ∑ i, ∑ j, basisFrameRadial 32 G.kind G.degree α (nodeR k) i *
        basisFrameRadial 32 G'.kind G'.degree α' (nodeR k) j *
          Q.pairFactor 32 G.kind G.degree G'.kind G'.degree i j (nodeR k) -
        κ * κ' * ∑ j ∈ range (fpCount G.kind G'.kind),
          weightReal g G G' (blockAngularRows Q.angular G G') k j * rowFactor nodeRow G G' x k j *
            colFactor nodeRow G G' y k j| ≤
      ∑ j ∈ range (fpCount G.kind G'.kind), |κ * κ'| * ((δ * (μ' + δ') + μ * δ') *
        (|weightReal g G G' (blockAngularRows Q.angular G G') k j| + η) +
          μ * μ' * η) := by
  rw [sum_frame_eq_sum_fp (frameSupported_basisFrameRadial _ _ _ _ _)
    (frameSupported_basisFrameRadial _ _ _ _ _), mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_)
  have hj' := mem_range.mp hj
  have hC := hW j hj'
  have h := abs_prod_sub_le (hA j hj') (hB j hj') (hμ j hj') (hμ' j hj') hC hδ hδ'
  calc _ = |basisFrameRadial 32 G.kind G.degree α (nodeR k) (fpI G.kind G'.kind j) *
        basisFrameRadial 32 G'.kind G'.degree α' (nodeR k) (fpJ G.kind G'.kind j) *
          (nodeWAt k * Q.pairFactor 32 G.kind G.degree G'.kind G'.degree
            (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j) (nodeR k)) -
        κ * κ' * (weightReal g G G' (blockAngularRows Q.angular G G') k j *
          rowFactor nodeRow G G' x k j * colFactor nodeRow G G' y k j)| := by ring_nf
    _ ≤ _ := h

/-! ### Derivatives of the integrand from the budgets -/

/-- The angular integrals of a checked frame slot pair are below `513`. -/
theorem abs_angularIntegral_le {G G' : ModeGroup} (hl : G.degree < 100) (hl' : G'.degree < 100)
    (hang : blockAngularCheck Q.angular G G' = true) {j : ℕ} (hj : j < fpCount G.kind G'.kind)
    {n : ℕ} (hn : n < 150) :
    |Q.angularIntegral G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
      (fpJ G.kind G'.kind j) n| ≤ 513 := by
  obtain ⟨-, hT⟩ := Q.angularRow_spec hl hl' (angularRow_ne_zero_of_check hang hj)
  obtain ⟨h1, h2⟩ := hT n hn
  set A := Q.angularIntegral G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
    (fpJ G.kind G'.kind j) n
  set T : ℝ := (Q.angularFixed G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
    (fpJ G.kind G'.kind j) n : ℝ)
  have h3 : |(2 : ℝ) ^ 54 * A| ≤ 2 ^ 63 + 7 := by
    calc |(2 : ℝ) ^ 54 * A| = |T - (T - 2 ^ 54 * A)| := by ring_nf
      _ ≤ |T| + |T - 2 ^ 54 * A| := abs_sub _ _
      _ ≤ 2 ^ 63 + 7 := add_le_add h1.le h2
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 54)] at h3
  have : (2 : ℝ) ^ 54 * 513 ≥ 2 ^ 63 + 7 := by norm_num
  nlinarith [abs_nonneg A]

/-- **Derivative bounds from the coefficient budgets.** If the weighted budgets
`∑ₘ (∑ₙ |qₘₙ|) (ρ₀ + (2m + 2) π / 64) ^ k` with `ρ₀ = 2 / 32 + ρ + ρ'` are at most `K` for every
entry, the derivative of order `k` of the radial integrand is at most
`32² (|κ| a) (|κ'| a') 513 K` on `[0, 32]`. -/
theorem abs_iteratedDeriv_radialFunction_le_of_budget {G G' : ModeGroup} {α α' κ κ' AQ AQ' K : ℝ}
    (hl : G.degree < 100) (hl' : G'.degree < 100) (hang : blockAngularCheck Q.angular G G' = true)
    (hamp : ∑ i, basisRadialAmplitude G.kind G.degree α i ≤ |κ| * AQ)
    (hamp' : ∑ i, basisRadialAmplitude G'.kind G'.degree α' i ≤ |κ'| * AQ') (k : ℕ)
    (hK : ∀ s : Fin 6, ∑ m : Fin 300, (∑ n : Fin 150, |Q.coefficient s m n|) *
      (2 / 32 + (basisRadialRate 32 G.degree α + basisRadialRate 32 G'.degree α') +
        (2 * (m : ℝ) + 2) * π / 64) ^ k ≤ K) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 32) :
    |iteratedDeriv k (Q.radialFunction 32 G.kind G.degree α G'.kind G'.degree α') x| ≤
      32 ^ 2 * (|κ| * AQ) * (|κ'| * AQ') * 513 * K := by
  have hb := Q.iteratedDerivBoundOn_radialFunction_rates G.kind G.degree α G'.kind G'.degree α'
    k x hx
  refine hb.trans ?_
  beta_reduce
  set ρ0 := 2 / 32 + (basisRadialRate 32 G.degree α + basisRadialRate 32 G'.degree α')
  have hρ0 : 0 ≤ ρ0 := by
    have := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) G.degree α
    have := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) G'.degree α'
    positivity
  set amp := basisRadialAmplitude G.kind G.degree α
  set amp' := basisRadialAmplitude G'.kind G'.degree α'
  have hamp0 : ∀ i, 0 ≤ amp i := basisRadialAmplitude_nonneg _ _ _
  have hamp0' : ∀ i, 0 ≤ amp' i := basisRadialAmplitude_nonneg _ _ _
  set X : Fin 3 → Fin 3 → ℝ := fun i j ↦ ∑ m : Fin 300,
    |Q.radialCoefficient G.kind G.degree G'.kind G'.degree i j m| *
      (2 / 32 + (basisRadialRate 32 G.degree α + basisRadialRate 32 G'.degree α' +
        (2 * (m : ℝ) + 2) * π / 64)) ^ k with hXdef
  have hX : ∀ j < fpCount G.kind G'.kind, X (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j) ≤
      513 * K := by
    intro j hj
    set s := compensationSlot (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j)
    have hcoef : ∀ m : Fin 300, |Q.radialCoefficient G.kind G.degree G'.kind G'.degree
        (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j) m| ≤
        513 * ∑ n : Fin 150, |Q.coefficient s m n| := by
      intro m
      unfold Expansion.radialCoefficient
      calc _ ≤ ∑ n : Fin 150, |Q.coefficient s m n *
            Q.angularIntegral G.kind G.degree G'.kind G'.degree (fpI G.kind G'.kind j)
              (fpJ G.kind G'.kind j) n| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ n : Fin 150, 513 * |Q.coefficient s m n| := by
            refine sum_le_sum fun n _ ↦ ?_
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (abs_angularIntegral_le hl hl' hang hj n.isLt)
              (abs_nonneg _)
        _ = 513 * ∑ n : Fin 150, |Q.coefficient s m n| := by rw [← mul_sum]
    calc X (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j)
        ≤ ∑ m : Fin 300, 513 * (∑ n : Fin 150, |Q.coefficient s m n|) *
            (ρ0 + (2 * (m : ℝ) + 2) * π / 64) ^ k := by
          refine sum_le_sum fun m _ ↦ ?_
          rw [show 2 / 32 + (basisRadialRate 32 G.degree α + basisRadialRate 32 G'.degree α' +
            (2 * (m : ℝ) + 2) * π / 64) = ρ0 + (2 * (m : ℝ) + 2) * π / 64 by ring]
          exact mul_le_mul_of_nonneg_right (hcoef m) (by positivity)
      _ = 513 * ∑ m : Fin 300, (∑ n : Fin 150, |Q.coefficient s m n|) *
            (ρ0 + (2 * (m : ℝ) + 2) * π / 64) ^ k := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ ↦ ?_
          ring
      _ ≤ 513 * K := mul_le_mul_of_nonneg_left (hK s) (by norm_num)
  have hsum : ∑ j ∈ range (fpCount G.kind G'.kind), amp (fpI G.kind G'.kind j) *
      amp' (fpJ G.kind G'.kind j) ≤ (|κ| * AQ) * (|κ'| * AQ') := by
    have e := sum_frame_eq_sum_fp (frameSupported_basisRadialAmplitude G.kind G.degree α)
      (frameSupported_basisRadialAmplitude G'.kind G'.degree α') (fun _ _ ↦ 1)
    simp only [mul_one] at e
    rw [← e, ← sum_mul_sum]
    exact mul_le_mul hamp hamp' (sum_nonneg fun i _ ↦ hamp0' i)
      ((sum_nonneg fun i _ ↦ hamp0 i).trans hamp)
  rw [sum_frame_eq_sum_fp (frameSupported_basisRadialAmplitude G.kind G.degree α)
    (frameSupported_basisRadialAmplitude G'.kind G'.degree α') X]
  calc (32 : ℝ) ^ 2 * ∑ j ∈ range (fpCount G.kind G'.kind), amp (fpI G.kind G'.kind j) *
        amp' (fpJ G.kind G'.kind j) * X (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j)
      ≤ 32 ^ 2 * ∑ j ∈ range (fpCount G.kind G'.kind), amp (fpI G.kind G'.kind j) *
        amp' (fpJ G.kind G'.kind j) * (513 * K) := by
        gcongr with j hj
        · exact mul_nonneg (hamp0 _) (hamp0' _)
        · exact hX j (mem_range.mp hj)
    _ = 32 ^ 2 * (∑ j ∈ range (fpCount G.kind G'.kind), amp (fpI G.kind G'.kind j) *
        amp' (fpJ G.kind G'.kind j)) * (513 * K) := by rw [← sum_mul]; ring
    _ ≤ 32 ^ 2 * ((|κ| * AQ) * (|κ'| * AQ')) * (513 * K) := by
        have hK0 : 0 ≤ 513 * K := by
          refine le_trans ?_ (hX 0 ?_)
          · refine sum_nonneg fun m _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg ?_ k)
            have h1 := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) G.degree α
            have h2 := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) G'.degree α'
            have h3 : (0 : ℝ) ≤ (2 * ((m : ℕ) : ℝ) + 2) * π / 64 := by positivity
            linarith
          · cases G.kind <;> cases G'.kind <;> simp [fpCount]
        gcongr
    _ = _ := by ring

/-! ### The entry bound -/

/-- **The entry of a block**, for any expansion with a Dirichlet radial family. Let the rates of
the two modes add up to at most `R`, let the two weighted budgets of the coefficients be at most
`516` (order `1`) and `B` (order `64`) for base rates up to `1 / 16 + R`, and let `c` bound the
remainder constant of the rule with `24` panels for these budgets. For checked angular rows,
node factors within `δ`, `δ'` of the radial factors in units of the frame weights `κ`, `κ'`,
magnitudes `μ`, `μ'`, the sum `Γ` of the absolute node weights and amplitude bounds `a`, `a'`,
the pairing of the two modes is `2π κ κ' blockExact / 2 ^ 144` up to
`2π |κ κ'| ((δ (μ' + δ') + μ δ') (Γ + 3072 η) + 3072 η μ μ' + a a' c)`, where `η` bounds the
error of every node weight of the block. The budget `B`, and with it `c`, is much smaller for
a pair of modes of low rate, and `η` is `900 / 2 ^ 48` from the slots of the angular rows
(`abs_weightAt_sub_le`) and `311 / 2 ^ 48` from the bound `100` of the angular integrals
(`abs_weightAt_sub_le_fine`). -/
theorem integral_block_entry_le_of_weight (hD : Q.RadialDirichlet) {R B c : ℝ}
    (h1 : ∀ s : Fin 6, ∀ ρ : ℝ, ρ ≤ 1 / 16 + R →
      ∑ m : Fin 300, (∑ n : Fin 150, |Q.coefficient s m n|) *
        (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ 1 ≤ 516)
    (h64 : ∀ s : Fin 6, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 / 16 + R →
      ∑ m : Fin 300, (∑ n : Fin 150, |Q.coefficient s m n|) *
        (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ (2 * 32) ≤ B)
    (hc : 24 * ((32 / 24 / 2 : ℝ) ^ 2 * (32 ^ 2 * 513 * 516) * (1 / 10 ^ 29) +
      (32 / 24 / 2 : ℝ) ^ (2 * 32 + 1) * ((32 ^ 2 * 513 * B) /
        ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ c)
    {G G' : ModeGroup} {nodeRow : ℕ → ℕ → ℕ → ℕ} {x y : ℕ}
    {α α' κ κ' δ δ' μ μ' Γ AQ AQ' η : ℝ} (hη : 0 ≤ η)
    (hW : ∀ k < 768, ∀ j < fpCount G.kind G'.kind,
      |((weightAt g G G' (blockAngularRows Q.angular G G') k j : ℝ) - 2 ^ 140) / 2 ^ 48 -
        nodeWAt k * Q.pairFactor 32 G.kind G.degree G'.kind G'.degree
          (fpI G.kind G'.kind j) (fpJ G.kind G'.kind j) (nodeR k)| ≤ η)
    (hP : BasisParameters G.kind G.degree α) (hP' : BasisParameters G'.kind G'.degree α')
    (hl : G.degree < 100) (hl' : G'.degree < 100) (hang : blockAngularCheck Q.angular G G' = true)
    (hA : ∀ k < 768, ∀ j < fpCount G.kind G'.kind, |basisFrameRadial 32 G.kind G.degree α
      (nodeR k) (fpI G.kind G'.kind j) - κ * rowFactor nodeRow G G' x k j| ≤ |κ| * δ)
    (hB : ∀ k < 768, ∀ j < fpCount G.kind G'.kind, |basisFrameRadial 32 G'.kind G'.degree α'
      (nodeR k) (fpJ G.kind G'.kind j) - κ' * colFactor nodeRow G G' y k j| ≤ |κ'| * δ')
    (hμ : ∀ k < 768, ∀ j < fpCount G.kind G'.kind, |rowFactor nodeRow G G' x k j| ≤ μ)
    (hμ' : ∀ k < 768, ∀ j < fpCount G.kind G'.kind, |colFactor nodeRow G G' y k j| ≤ μ')
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (hΓ : ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
      |weightReal g G G' (blockAngularRows Q.angular G G') k j| ≤ Γ)
    (hamp : ∑ i, basisRadialAmplitude G.kind G.degree α i ≤ |κ| * AQ)
    (hamp' : ∑ i, basisRadialAmplitude G'.kind G'.degree α' i ≤ |κ'| * AQ')
    (hrate : basisRadialRate 32 G.degree α + basisRadialRate 32 G'.degree α' ≤ R) :
    |(∫ z in Metric.ball (0 : ℝ^3) 32, ⟪besselBasis 32 G.kind G.degree α z,
        Q.operator 32 z (besselBasis 32 G'.kind G'.degree α' z)⟫) -
        2 * π * (κ * κ' * ((blockExact (weightAt g G G' (blockAngularRows Q.angular G G')) nodeRow
          G G' x y : ℝ) / 2 ^ 144))| ≤
      2 * π * (|κ * κ'| * ((δ * (μ' + δ') + μ * δ') * (Γ + 3072 * η) +
        3072 * η * (μ * μ') + AQ * AQ' * c)) := by
  set f := Q.radialFunction 32 G.kind G.degree α G'.kind G'.degree α'
  set t := blockAngularRows Q.angular G G'
  set S : ℕ → ℝ := fun k ↦ ∑ j ∈ range (fpCount G.kind G'.kind),
    weightReal g G G' t k j * rowFactor nodeRow G G' x k j * colFactor nodeRow G G' y k j
  set E : ℕ → ℝ := fun k ↦ ∑ j ∈ range (fpCount G.kind G'.kind), |κ * κ'| *
    ((δ * (μ' + δ') + μ * δ') * (|weightReal g G G' t k j| + η) + μ * μ' * η)
  set yv : ℕ → Fin 32 → ℝ := fun p i ↦
    κ * κ' * S (32 * p + i) / (32 / 24 / 2 * radialRule.weight i)
  set ev : ℕ → Fin 32 → ℝ := fun p i ↦ E (32 * p + i) / (32 / 24 / 2 * radialRule.weight i)
  set c0 : ℝ := 32 ^ 2 * (|κ| * AQ) * (|κ'| * AQ')
  have hc0 : 0 ≤ c0 := by
    have h1 := (sum_nonneg fun i _ ↦ basisRadialAmplitude_nonneg G.kind G.degree α i).trans hamp
    have h2 := (sum_nonneg fun i _ ↦ basisRadialAmplitude_nonneg G'.kind G'.degree α' i).trans
      hamp'
    positivity
  have hwpos : ∀ i : Fin 32, (0 : ℝ) < 32 / 24 / 2 * radialRule.weight i := fun i ↦ by
    have := radialRule_weight_pos i
    have : (0 : ℝ) < radialRule.weight i := by exact_mod_cast this
    positivity
  have hρ0 : 0 ≤ 2 / 32 + (basisRadialRate 32 G.degree α + basisRadialRate 32 G'.degree α') := by
    have := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) G.degree α
    have := basisRadialRate_nonneg (by norm_num : (0 : ℝ) < 32) G'.degree α'
    positivity
  have hρ1 : 2 / 32 + (basisRadialRate 32 G.degree α + basisRadialRate 32 G'.degree α') ≤
      1 / 16 + R := by linarith
  have hBd : ∀ p < 24, ∀ z ∈ Set.Icc (HermiteRule.panelPoint 0 32 24 p)
      (HermiteRule.panelPoint 0 32 24 (p + 1)),
      |iteratedDeriv (2 * 32) f z| ≤ c0 * 513 * B := fun p hp z hz ↦
    abs_iteratedDeriv_radialFunction_le_of_budget hl hl' hang hamp hamp' (2 * 32)
      (fun s' ↦ h64 s' _ hρ0 hρ1) (panelPoint_mem hp hz)
  have hDd : ∀ p < 24, ∀ z ∈ Set.Icc (HermiteRule.panelPoint 0 32 24 p)
      (HermiteRule.panelPoint 0 32 24 (p + 1)),
      |deriv f z| ≤ c0 * 513 * 516 := fun p hp z hz ↦ by
    rw [← iteratedDeriv_one]
    exact abs_iteratedDeriv_radialFunction_le_of_budget hl hl' hang hamp hamp' 1
      (fun s' ↦ h1 s' _ hρ1) (panelPoint_mem hp hz)
  have hyv : ∀ p < 24, ∀ i, |f (radialRule.panelNode 0 32 24 p i) - yv p i| ≤ ev p i := by
    intro p hp i
    have hk : 32 * p + i < 768 := by omega
    have hn := abs_node_sub_le (hW _ hk) (hA _ hk) (hB _ hk) (hμ _ hk) (hμ' _ hk) hδ hδ'
    rw [← nodeR_eq p i]
    have hf : (32 / 24 / 2 * radialRule.weight i) * f (nodeR (32 * p + i)) =
        nodeWAt (32 * p + i) * ∑ i', ∑ j', basisFrameRadial 32 G.kind G.degree α
          (nodeR (32 * p + i)) i' *
            basisFrameRadial 32 G'.kind G'.degree α' (nodeR (32 * p + i)) j' *
              Q.pairFactor 32 G.kind G.degree G'.kind G'.degree i' j' (nodeR (32 * p + i)) := by
      simp only [f]
      rw [Q.radialFunction_eq_pairFactor, nodeWAt_eq]
      ring
    have hw := hwpos i
    have e : f (nodeR (32 * p + i)) - yv p i =
        ((32 / 24 / 2 * radialRule.weight i) * f (nodeR (32 * p + i)) - κ * κ' * S (32 * p + i)) /
          (32 / 24 / 2 * radialRule.weight i) := by
      simp only [yv]
      rw [sub_div, mul_div_cancel_left₀ _ hw.ne']
    rw [e, hf, abs_div, abs_of_pos hw]
    exact div_le_div_of_nonneg_right hn hw.le
  have hmem := Q.integral_ball_inner_besselBasis_operator_mem hD
    radialRule radialRule_valid (P := 24) (by norm_num) hP hP'
    (fun _ ↦ c0 * 513 * B) (fun _ ↦ c0 * 513 * 516) hBd hDd yv ev hyv
  have hV : ballQuadratureValue radialRule 32 24 yv =
      κ * κ' * ((blockExact (weightAt g G G' t) nodeRow G G' x y : ℝ) / 2 ^ 144) := by
    unfold ballQuadratureValue
    simp only [Nat.cast_ofNat]
    have h1 : ∀ p ∈ range 24, (32 : ℝ) / 24 / 2 * ∑ i, (radialRule.weight i : ℝ) * yv p i =
        ∑ i : Fin 32, κ * κ' * S (32 * p + i) := fun p _ ↦ by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      have hw0 : (radialRule.weight i : ℝ) ≠ 0 := by
        have := radialRule_weight_pos i
        have : (0 : ℝ) < radialRule.weight i := by exact_mod_cast this
        exact this.ne'
      simp only [yv]
      field_simp
    rw [sum_congr rfl h1, sum_panels_eq (fun k ↦ κ * κ' * S k) 24, ← mul_sum, blockExact_div]
  have hE : ∑ k ∈ range 768, E k ≤ |κ * κ'| * ((δ * (μ' + δ') + μ * δ') * (Γ + 3072 * η) +
      3072 * η * (μ * μ')) := by
    have hμ0 : 0 ≤ μ := (abs_nonneg _).trans (hμ 0 (by norm_num) 0 (by
      cases G.kind <;> cases G'.kind <;> simp [fpCount]))
    have hμ0' : 0 ≤ μ' := (abs_nonneg _).trans (hμ' 0 (by norm_num) 0 (by
      cases G.kind <;> cases G'.kind <;> simp [fpCount]))
    have hcount : fpCount G.kind G'.kind ≤ 4 := by
      cases G.kind <;> cases G'.kind <;> simp [fpCount]
    set a := δ * (μ' + δ') + μ * δ'
    have ha : 0 ≤ a := by positivity
    have e : ∑ k ∈ range 768, E k = |κ * κ'| * (a * (∑ k ∈ range 768, ∑ j ∈ range
        (fpCount G.kind G'.kind), |weightReal g G G' t k j|) +
          (768 * fpCount G.kind G'.kind : ℕ) * (a * η + μ * μ' * η)) := by
      calc ∑ k ∈ range 768, E k = ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
            (|κ * κ'| * a * |weightReal g G G' t k j| + |κ * κ'| * (a * η + μ * μ' * η)) := by
            simp only [E]
            exact sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ by ring
        _ = |κ * κ'| * a * (∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
            |weightReal g G G' t k j|) + ((768 * fpCount G.kind G'.kind : ℕ) : ℝ) *
              (|κ * κ'| * (a * η + μ * μ' * η)) := by
            simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
            push_cast
            ring
        _ = _ := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hcc : ((768 * fpCount G.kind G'.kind : ℕ) : ℝ) ≤ 3072 := by
      have : 768 * fpCount G.kind G'.kind ≤ 3072 := by omega
      exact_mod_cast this
    have hε0 : 0 ≤ η := hη
    have h1 : a * (∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
        |weightReal g G G' t k j|) ≤ a * Γ := mul_le_mul_of_nonneg_left hΓ ha
    have h2 : ((768 * fpCount G.kind G'.kind : ℕ) : ℝ) * (a * η + μ * μ' * η) ≤
        3072 * (a * η + μ * μ' * η) := mul_le_mul_of_nonneg_right hcc (by positivity)
    nlinarith
  have hR : ∑ p ∈ range 24, ((32 / 24 / 2 : ℝ) ^ 2 * (c0 * 513 * 516) * radialRule.slopeMass +
      (32 / 24 / 2 : ℝ) ^ (2 * 32 + 1) * (c0 * 513 * B / ((2 * 32).factorial : ℝ) *
        radialRule.nodalSquareIntegral)) ≤ |κ * κ'| * (AQ * AQ' * c) := by
    rw [sum_const, card_range, nsmul_eq_mul]
    have hs : (radialRule.slopeMass : ℝ) ≤ 1 / 10 ^ 29 := by
      have h := (Rat.cast_le (K := ℝ)).mpr radialRule_slopeMass_le
      push_cast at h
      exact h
    have hn : (radialRule.nodalSquareIntegral : ℝ) ≤ 17 / 10 ^ 20 := by
      have h := (Rat.cast_le (K := ℝ)).mpr radialRule_nodalSquareIntegral_le
      push_cast at h
      exact h
    have hB0 : 0 ≤ B := by
      refine le_trans ?_ (h64 0 0 le_rfl (hρ0.trans hρ1))
      exact sum_nonneg fun m _ ↦ mul_nonneg (sum_nonneg fun n _ ↦ abs_nonneg _) (by positivity)
    have e : c0 = 32 ^ 2 * (|κ * κ'| * (AQ * AQ')) := by simp only [c0, abs_mul]; ring
    have hk : 0 ≤ |κ * κ'| * (AQ * AQ') := by
      have : 0 ≤ 32 ^ 2 * (|κ * κ'| * (AQ * AQ')) := e ▸ hc0
      linarith
    calc ((24 : ℕ) : ℝ) * ((32 / 24 / 2 : ℝ) ^ 2 * (c0 * 513 * 516) * radialRule.slopeMass +
          (32 / 24 / 2 : ℝ) ^ (2 * 32 + 1) * (c0 * 513 * B /
            ((2 * 32).factorial : ℝ) * radialRule.nodalSquareIntegral))
        ≤ 24 * ((32 / 24 / 2 : ℝ) ^ 2 * (c0 * 513 * 516) * (1 / 10 ^ 29) +
          (32 / 24 / 2 : ℝ) ^ (2 * 32 + 1) * (c0 * 513 * B /
            ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) := by
          push_cast
          gcongr
      _ = |κ * κ'| * (AQ * AQ') * (24 * ((32 / 24 / 2 : ℝ) ^ 2 * (32 ^ 2 * 513 * 516) *
          (1 / 10 ^ 29) + (32 / 24 / 2 : ℝ) ^ (2 * 32 + 1) * ((32 ^ 2 * 513 * B) /
            ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20)))) := by rw [e]; ring
      _ ≤ |κ * κ'| * (AQ * AQ') * c := mul_le_mul_of_nonneg_left hc hk
      _ = _ := by ring
  have hErr : ballQuadratureError radialRule 32 24 (fun _ ↦ c0 * 513 * B)
      (fun _ ↦ c0 * 513 * 516) ev ≤ |κ * κ'| * ((δ * (μ' + δ') + μ * δ') *
        (Γ + 3072 * η) + 3072 * η * (μ * μ') + AQ * AQ' * c) := by
    unfold ballQuadratureError
    simp only [Nat.cast_ofNat]
    rw [sum_add_distrib]
    have h1 : ∑ p ∈ range 24, (32 : ℝ) / 24 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * ev p i =
        ∑ k ∈ range 768, E k := by
      have h1' : ∀ p ∈ range 24, (32 : ℝ) / 24 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * ev p i =
          ∑ i : Fin 32, E (32 * p + i) := fun p _ ↦ by
        rw [mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        have hw' : (0 : ℝ) < radialRule.weight i := by exact_mod_cast radialRule_weight_pos i
        rw [abs_of_pos hw']
        simp only [ev]
        field_simp
      rw [sum_congr rfl h1', sum_panels_eq E 24]
    rw [h1]
    refine (add_le_add hE hR).trans (le_of_eq ?_)
    ring
  obtain ⟨hlo, hhi⟩ := hmem
  rw [hV] at hlo hhi
  have hmul := mul_le_mul_of_nonneg_left hErr (by positivity : (0 : ℝ) ≤ 2 * π)
  have e₁ (V Err : ℝ) : 2 * π * (V - Err) - 2 * π * V = -(2 * π * Err) := by ring
  have e₂ (V Err : ℝ) : 2 * π * (V + Err) - 2 * π * V = 2 * π * Err := by ring
  rw [abs_le]
  constructor
  · have h := sub_le_sub_right hlo (2 * π * (κ * κ' *
      ((blockExact (weightAt g G G' t) nodeRow G G' x y : ℝ) / 2 ^ 144)))
    rw [e₁] at h
    exact (neg_le_neg hmul).trans h
  · have h := sub_le_sub_right hhi (2 * π * (κ * κ' *
      ((blockExact (weightAt g G G' t) nodeRow G G' x y : ℝ) / 2 ^ 144)))
    rw [e₂] at h
    exact h.trans hmul

/-- **The entry of a block, with the slots of the angular rows.** The case
`η = 900 / 2 ^ 48` of `integral_block_entry_le_of_weight`, for a table of radial combinations
of the expansion: the pairing of the two modes is `2π κ κ' blockExact / 2 ^ 144` up to
`2π |κ κ'| ((δ (μ' + δ') + μ δ') (Γ + 3072 ε) + 3072 ε μ μ' + a a' c)`, `ε = 900 / 2 ^ 48`.
This is level 8's `integral_block_entry_le` with the expansion and the bound `R` of the rates
as arguments; level 8 has `R = 25 / 2`, the bound for all pairs of modes below the cut `100`. -/
theorem integral_block_entry_le (hD : Q.RadialDirichlet) (hg : RadialTable Q g) {R B c : ℝ}
    (h1 : ∀ s : Fin 6, ∀ ρ : ℝ, ρ ≤ 1 / 16 + R →
      ∑ m : Fin 300, (∑ n : Fin 150, |Q.coefficient s m n|) *
        (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ 1 ≤ 516)
    (h64 : ∀ s : Fin 6, ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 / 16 + R →
      ∑ m : Fin 300, (∑ n : Fin 150, |Q.coefficient s m n|) *
        (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ (2 * 32) ≤ B)
    (hc : 24 * ((32 / 24 / 2 : ℝ) ^ 2 * (32 ^ 2 * 513 * 516) * (1 / 10 ^ 29) +
      (32 / 24 / 2 : ℝ) ^ (2 * 32 + 1) * ((32 ^ 2 * 513 * B) /
        ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ c)
    {G G' : ModeGroup} {nodeRow : ℕ → ℕ → ℕ → ℕ} {x y : ℕ}
    {α α' κ κ' δ δ' μ μ' Γ AQ AQ' : ℝ}
    (hP : BasisParameters G.kind G.degree α) (hP' : BasisParameters G'.kind G'.degree α')
    (hl : G.degree < 100) (hl' : G'.degree < 100) (hang : blockAngularCheck Q.angular G G' = true)
    (hA : ∀ k < 768, ∀ j < fpCount G.kind G'.kind, |basisFrameRadial 32 G.kind G.degree α
      (nodeR k) (fpI G.kind G'.kind j) - κ * rowFactor nodeRow G G' x k j| ≤ |κ| * δ)
    (hB : ∀ k < 768, ∀ j < fpCount G.kind G'.kind, |basisFrameRadial 32 G'.kind G'.degree α'
      (nodeR k) (fpJ G.kind G'.kind j) - κ' * colFactor nodeRow G G' y k j| ≤ |κ'| * δ')
    (hμ : ∀ k < 768, ∀ j < fpCount G.kind G'.kind, |rowFactor nodeRow G G' x k j| ≤ μ)
    (hμ' : ∀ k < 768, ∀ j < fpCount G.kind G'.kind, |colFactor nodeRow G G' y k j| ≤ μ')
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (hΓ : ∑ k ∈ range 768, ∑ j ∈ range (fpCount G.kind G'.kind),
      |weightReal g G G' (blockAngularRows Q.angular G G') k j| ≤ Γ)
    (hamp : ∑ i, basisRadialAmplitude G.kind G.degree α i ≤ |κ| * AQ)
    (hamp' : ∑ i, basisRadialAmplitude G'.kind G'.degree α' i ≤ |κ'| * AQ')
    (hrate : basisRadialRate 32 G.degree α + basisRadialRate 32 G'.degree α' ≤ R) :
    |(∫ z in Metric.ball (0 : ℝ^3) 32, ⟪besselBasis 32 G.kind G.degree α z,
        Q.operator 32 z (besselBasis 32 G'.kind G'.degree α' z)⟫) -
        2 * π * (κ * κ' * ((blockExact (weightAt g G G' (blockAngularRows Q.angular G G')) nodeRow
          G G' x y : ℝ) / 2 ^ 144))| ≤
      2 * π * (|κ * κ'| * ((δ * (μ' + δ') + μ * δ') * (Γ + 3072 * (900 / 2 ^ 48)) +
        3072 * (900 / 2 ^ 48) * (μ * μ') + AQ * AQ' * c)) :=
  integral_block_entry_le_of_weight hD h1 h64 hc (by positivity)
    (fun _ hk _ hj ↦ abs_weightAt_sub_le hg hk hj hl hl' (angularRow_ne_zero_of_check hang hj))
    hP hP' hl hl' hang hA hB hμ hμ' hδ hδ' hΓ hamp hamp' hrate

end Ball.Pairing

end NavierStokes.Nonuniqueness.Exact
