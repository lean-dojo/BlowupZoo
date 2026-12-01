/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.NodeEnclosure
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.TotalSums
import NavierStokes.Nonuniqueness.Exact.BallRule.ScaledWeightSum
import NavierStokes.Nonuniqueness.Exact.BallRule.TableWeightSum
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rule over the nodes for a pair of fields of the ball family

## Motivation

The bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the integrals over the
ball of radius `32` of the pairings of the fields of five blocks of 30 fields. The node theorem
of the ball family gives, at each of the `2048` nodes of the radial rule with `64` panels, the
value of a pair of fields of a block within a Cauchy-Schwarz error of the angular pairing at
the radius of the node. Which enclosure of the integral of a pair follows from the rule over
the nodes, and which numbers bound the three sums of the node errors that the rule asks for?

## The idea

The rule `BallRule.abs_integral_ball_sub_panelGramValue_le` takes the statement about a node
at the radius `radialRule.panelNode`, and a node theorem states it at the radius `32 u / v`, a
quotient of natural numbers. The first theorem here is the rule with the radius written as
this quotient, for any integrand, any outputs, any scales and any node errors.

For a pair of fields of a block of the family the outputs are `ballBlockOut g`, the scale of
the panel `p` is `panelScale p = 4 ^ familyShift p`, the rounding at a node is
`nodeRoundErr (familyShift p)`, and the pointwise error of the rows of the entry `k` is
`nodeRho (familyShift p) (W / 2 ^ familyShift p) k` with the weight `W = cos² β / sin β` of the
tables at the node. The checks of the nodes give the statement about every node
(`ballBlockOut_cs`), and its last part bounds the values of the pairs by
`6 · 4² + sectorQRE 4`.

The rule then asks for three sums over the nodes. Which panels run at which scale does not
enter them: only `familyShift p ≤ 8` and one number, `scaledWeightBound`, are used.

* The scales of the `64` panels add up to at most `64 · 4^8`.
* The weights `ω` of the rule times the scales of their panels add up to at most
  `scaledWeightBound + 1`: each integer weight is within `2^-65` of the weight of the rule
  after the division by `2^64`, the scaled integer weights add up to at most
  `scaledWeightBound · 2^64`, and the `32` errors of a panel count with its scale.
* The rounding at a node is the scale of its panel times `sectorQRE 4`, so its sum with the
  weights of the rule is at most `sectorQRE 4 · (scaledWeightBound + 1)`.
* The pointwise error of the rows of an entry is affine in the weight:
  `nodeRho s (W / 2^s) k = nodeRho s 0 k + nodeRhoSlope k · W`. The constant part is
  nonnegative and at most `2^s · nodeRhoUnit k`, where `nodeRhoUnit k` has the bound
  `22 / 10^14` of the error of the entry rows at every scale. With
  `(x + y)² ≤ 2 x² + 2 y²` the sum of `ω ρ²` is at most `2 (nodeRhoUnit k)²` times the sum of
  `ω 4^s` plus `2 (nodeRhoSlope k)²` times the sum of `ω W²`. At a node of radius `r` the
  compactified radius is `β = arctan (r / 22)`, so `r W = 22 cos β`: the factor `r²` of the
  weight of the rule cancels the growth of `W²` at the origin, and the sum of `ω W²` over the
  nodes is at most `484 · 32` (`BallRule.sum_panelRuleWeight_mul_sq_cos_sq_div_sin_ballBeta_le`).

## Main results

* `abs_integral_ball_sub_panelGramValue_le_of_gramNode` (all axisymmetric integrands with a
  smooth radial function, all numbers of panels, all outputs, scales and node errors; the
  statement about the nodes is a hypothesis): the rule with the radius of the node `i` of the
  panel `p` written `32 gramNodeU p i / gramNodeV P i`.
* `panelScale_cast`, `sum_panelScale_le` (the scales of the family): the scale of a panel as a
  real number, and the bound `64 · 4^8` of the sum of the `64` scales.
* `nodeWeightReal p i` (definition): the weight `cos² β / sin β` of the tables at a node.
* `abs_integral_ball_inner_blockField_sub_panelGramValue_le_of_sum_le` (one example, the rule
  with `64` panels and the November data; every block `g < 5`, all entries `a ≤ b < 30`, all
  families `T` of table parts; conditional on the checks of the `2048` nodes, on the frame
  components of the table parts at the nodes, on the radial function of the pair and on bounds
  `Z`, `Ra`, `Rb` of the three sums): the integral of `⟨X_a, X_b⟩` over the ball is within
  `panelGramError … + 2π η` of `panelGramValue panelScale 64 30 (ballBlockOut g) a b`.
* `sum_panelRuleWeight_mul_panelScale_le`, `sum_panelRuleWeight_mul_nodeRoundErr_le` (the
  family): the sum of `ω · panelScale p` is at most `scaledWeightBound + 1`, and the sum of the
  rounding is at most `sectorQRE 4 · (scaledWeightBound + 1)`.
* `nodeRhoSlope k` (definition), `nodeRho_eq_add_slope_mul`, `nodeRho_div_two_pow` (all
  scales, weights and entries): the pointwise error is affine in the weight.
* `columnTableDist_nonneg`, `columnTableBound_nonneg`, `nodeRho_nonneg`,
  `blockRho_le_blockRho` (all scales, all weights `w ≥ 0`, all entries): the signs of the
  error functions and the monotonicity of `blockRho` in the error of the entry rows.
* `nodeRhoUnit k` (definition), `nodeRho_zero_le` (all scales, all entries):
  `nodeRho s 0 k ≤ 2^s · nodeRhoUnit k`.
* `nodeRhoSqBound k` (definition), `nodeRhoSqBound_nonneg`,
  `sum_panelRuleWeight_mul_nodeRho_sq_le` (all entries `k`):
  `∑ ω ρ_k² ≤ 2 (nodeRhoUnit k)² (scaledWeightBound + 1) + 2 (nodeRhoSlope k)² · 484 · 32`.
* `abs_integral_ball_inner_blockField_sub_panelGramValue_le` (the scope of the rule
  for a pair; conditional on the checks of the nodes, on the frame components of the table
  parts and on the radial function only): the enclosure with the three sums replaced by
  their bounds.

## Relations

`BallRule.abs_integral_ball_sub_panelGramValue_le`, `panelNode_eq_of_lt`,
`panelRuleWeight_nonneg`, `panelGramError_mono` (`Exact/BallRule/PanelRule.lean`);
`BallRule.sum_panelRuleWeight_mul_scale_le` (`Exact/BallRule/ScaledWeightSum.lean`);
`BallRule.sum_panelRuleWeight_mul_sq_cos_sq_div_sin_ballBeta_le`
(`Exact/BallRule/TableWeightSum.lean`); `ballBlockOut_cs`, `nodeRho`, `nodeRoundErr`,
`entryRowErr`, `entryRowErr_nonneg`, `entryRowErr_le`, `columnTableDist`, `columnTableBound`,
`four_pow_eq_sq` (`NodeEnclosure.lean`); `familyShift`, `familyShift_le` (`FamilyShift.lean`);
`scaledWeightBound`, `sum_scaledNodeWeight_le` (`TotalSums.lean`); `blockField`, `blockRho`,
`blockRho_of_lt`, `blockRho_of_le`, `blockRho_nonneg` (`ColumnNode.lean`); `panelScale`
(`PanelSums.lean`); `NodeChecks`, `ballBlockOut` (`NodeFacts.lean`); `sectorQRE_nonneg`
(`Exact/Forcing/SectorQNode.lean`); `November.oddRowError_nonneg`
(`Exact/Forcing/OddQRule.lean`); level 8's `tableRowErr` (`Ball/QGram/TableFieldError.lean`);
`rowTableErr` (`Exact/OddBall/TableRowSound.lean`). The first theorem uses
`Exact/BallRule/PanelRule.lean` only. The ball family of the residual of the solve bounds
its three sums in the same way (`ExactCert/AuxSolve/BallNodeErrors.lean`).
`inner_frame_columnTableField_point_eq_mul_sub` (`ColumnEnclosures.lean`) states the
frame components of the table parts `columnTableField` of the columns with the stored
eigenfunction in the form of the hypothesis on `T`.

## What stays open

The checks of the nodes (`NodeChecks`), the frame components of the table parts on the
meridians of the nodes and the facts about the radial function of a pair (smoothness, the
bounds of its derivatives of order `64` and `1`) are hypotheses here. The numbers
`sectorQRE 4`, `nodeRhoUnit k` and `nodeRhoSlope k` are not evaluated here. (4.78) is not
proved here.
-/

@[expose] public noncomputable section

open MeasureTheory Real Finset
open PDE.Analysis (TrigPoly2)
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Determinant (ballBeta)
open NavierStokes.Nonuniqueness.Exact.BallRule
open scoped RealInnerProductSpace ContDiff

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-! ### The rule with the radius of a node as a quotient -/

/-- **The integral of an axisymmetric integrand from the sums of the pair slots, with the
radius of a node as a quotient of natural numbers.** Under the hypotheses of
`BallRule.abs_integral_ball_sub_panelGramValue_le` on `F`, `f`, `B`, `D`, `P`, `η`, on the
outputs `out p i`, the scales `c p` and the numbers `RE`, `ρa`, `ρb`, `Z`, `Ra`, `Rb`, `T`, let
the statement about the node `i` of the panel `p` hold at the radius
`32 gramNodeU p i / gramNodeV P i`:

`|c K_ab - 2π ∫₀^π F(point (32 u / v) θ 0) sin θ dθ| ≤
  RE + √6 (ρb √(c K_aa + RE) + ρa √(c K_bb + RE)) + 6 ρa ρb`.

Then

`|∫_{B(0,32)} F - G_ab| ≤ panelGramError (32 (∑ₚ c p) T / 2 ^ 65) Z Ra Rb G_aa G_bb + 2π η`,

with `G = panelGramValue c P n out`. The radius of the node of the rule is this quotient
(`BallRule.panelNode_eq_of_lt`), so a node theorem stated at the quotient applies as it
stands. -/
theorem abs_integral_ball_sub_panelGramValue_le_of_gramNode {F : ℝ^3 → ℝ}
    (hrot : IsInvariantUnderAxisRotation F) (hF : IntegrableOn F (Metric.ball (0 : ℝ^3) 32))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfF : ∀ r ∈ Set.Ioo (0 : ℝ) 32,
      r ^ 2 * ∫ θ in (0 : ℝ)..π, F (point r θ 0) * sin θ = f r)
    {B D η : ℝ} (hB : ∀ x ∈ Set.Icc (0 : ℝ) 32, |iteratedDeriv 64 f x| ≤ B)
    (hD : ∀ x ∈ Set.Icc (0 : ℝ) 32, |deriv f x| ≤ D) {P : ℕ} (hP : 0 < P)
    (hη : panelRemainder P B D ≤ η) (c : ℕ → ℕ) (n : ℕ) (out : ℕ → ℕ → ℕ) (a b : ℕ)
    (RE ρa ρb : ℕ → Fin 32 → ℝ)
    (hnode : ∀ p < P, ∀ i : Fin 32,
      |c p * tabPairValue n (out p i) a b - 2 * π * ∫ θ in (0 : ℝ)..π,
          F (point (32 * gramNodeU p i / gramNodeV P i) θ 0) * sin θ| ≤
        RE p i + √6 * (ρb p i * √(c p * tabPairValue n (out p i) a a + RE p i) +
          ρa p i * √(c p * tabPairValue n (out p i) b b + RE p i)) + 6 * ρa p i * ρb p i)
    (ha : ∀ p < P, ∀ i : Fin 32, 0 ≤ c p * tabPairValue n (out p i) a a + RE p i)
    (hb : ∀ p < P, ∀ i : Fin 32, 0 ≤ c p * tabPairValue n (out p i) b b + RE p i)
    {Z Ra Rb : ℝ} (hRa : 0 ≤ Ra) (hRb : 0 ≤ Rb)
    (hZ : ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * RE p i ≤ Z)
    (hρa : ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * ρa p i ^ 2 ≤ Ra ^ 2)
    (hρb : ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * ρb p i ^ 2 ≤ Rb ^ 2) {T : ℝ}
    (hTab : ∀ p < P, ∀ i < 32, |tabPairValue n (out p i) a b| ≤ T)
    (hTa : ∀ p < P, ∀ i < 32, |tabPairValue n (out p i) a a| ≤ T)
    (hTb : ∀ p < P, ∀ i < 32, |tabPairValue n (out p i) b b| ≤ T) :
    |(∫ x in Metric.ball (0 : ℝ^3) 32, F x) - panelGramValue c P n out a b| ≤
      panelGramError (32 * (∑ p ∈ range P, (c p : ℝ)) * T / 2 ^ 65) Z Ra Rb
        (panelGramValue c P n out a a) (panelGramValue c P n out b b) + 2 * π * η := by
  refine abs_integral_ball_sub_panelGramValue_le hrot hF hf hfF hB hD hP hη c n out a b RE ρa
    ρb (fun p hp i ↦ ?_) ha hb hRa hRb hZ hρa hρb hTab hTa hTb
  rw [panelNode_eq_of_lt hp i]
  exact hnode p hp i

/-! ### The scales of the panels -/

/-- The scale of the panel `p` as a real number is `4 ^ familyShift p`. -/
theorem panelScale_cast (p : ℕ) : (panelScale p : ℝ) = 4 ^ familyShift p := by
  unfold panelScale
  rw [Nat.pow_eq, Nat.cast_pow, Nat.cast_ofNat]

/-- **The scales of the `64` panels add up to at most `64 · 4^8`**: the scale of every panel
is `4 ^ familyShift p`, and `familyShift p ≤ 8`. -/
theorem sum_panelScale_le : ∑ p ∈ range 64, (panelScale p : ℝ) ≤ 64 * 4 ^ 8 := by
  have h : ∀ p ∈ range 64, (panelScale p : ℝ) ≤ 4 ^ 8 := fun p _ ↦ by
    rw [panelScale_cast p]
    exact pow_le_pow_right₀ (by norm_num) (familyShift_le p)
  have h2 := Finset.sum_le_card_nsmul (range 64) (fun p ↦ (panelScale p : ℝ)) (4 ^ 8) h
  rw [Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat] at h2
  exact h2

/-! ### The rule for a pair of fields of a block -/

/-- **The weight of the tables at the node `i` of the panel `p` of the rule with `64`
panels**: `cos² β / sin β` at the compactified radius
`β = ballBeta (gramNodeU p i) (gramNodeV 64 i)` of the node. The table part of a column has
this number times its table as frame components on the meridian of the node. -/
def nodeWeightReal (p i : ℕ) : ℝ :=
  Real.cos (ballBeta (gramNodeU p i) (gramNodeV 64 i)) ^ 2 /
    Real.sin (ballBeta (gramNodeU p i) (gramNodeV 64 i))

/-- **The rule over the `2048` nodes for a pair of fields of a block of the ball family.** Let
every node `i < 32` of every panel `p < 64` of the rule with `64` panels have its checks
(`NodeChecks`), and let `T c`, `c < 25`, be fields whose frame components on the meridian of
every node are `cos² β / sin β` times the table of the residual of the odd inverse field `c`
less `μ_c` times the weighted velocity table of the eigenfunction,
`μ_c = multiplierNumerator c / 2^61`. For a block `g < 5` and entries `a ≤ b < 30` let
`F = ⟨X_a, X_b⟩` with `X_k = blockField T g k`. Let `F` be integrable on `B(0, 32)` and
invariant under the rotations about the axis, with a smooth radial function
`f r = r² ∫₀^π F(point r θ 0) sin θ dθ` whose derivatives of order `64` and `1` are at most `B`
and `D` on `[0, 32]`, and let `η` bound `panelRemainder 64 B D`. Let `Z`, `Ra ≥ 0`, `Rb ≥ 0`
bound the three sums over the nodes with the weights `ω` of the rule:
`∑ ω · nodeRoundErr (familyShift p) ≤ Z` and `∑ ω ρ_k² ≤ R_k²` for `k = a, b`, where
`ρ_k = nodeRho (familyShift p) (nodeWeightReal p i / 2 ^ familyShift p) k`. Then

`|∫_{B(0,32)} F - G_ab| ≤
  panelGramError (32 (∑ₚ panelScale p) (6 · 4² + sectorQRE 4) / 2 ^ 65) Z Ra Rb G_aa G_bb
    + 2π η`,

with `G = panelGramValue panelScale 64 30 (ballBlockOut g)`. It is
`abs_integral_ball_sub_panelGramValue_le_of_gramNode` with the statement about a node from
`ballBlockOut_cs`. -/
theorem abs_integral_ball_inner_blockField_sub_panelGramValue_le_of_sum_le {T : Fin 25 → ℝ^3 → ℝ^3}
    (hchecks : ∀ p < 64, ∀ i < 32, ∃ out, NodeChecks p i out)
    (hT : ∀ p < 64, ∀ i < 32, ∀ (c : Fin 25) (k : Fin 3), ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      ⟪frame θ 0 k, T c (point (32 * gramNodeU p i / gramNodeV 64 i) θ 0)⟫ =
        Real.cos (ballBeta (gramNodeU p i) (gramNodeV 64 i)) ^ 2 /
            Real.sin (ballBeta (gramNodeU p i) (gramNodeV 64 i)) *
          (((November.rawInverseOdd c).rawResidualTrig November.profile
              November.rawEigenvalue k : TrigPoly2 2007 1001 ℝ).eval
              (ballBeta (gramNodeU p i) (gramNodeV 64 i)) θ -
            (multiplierNumerator c : ℝ) / 2 ^ 61 *
              (November.rawEigenfunction.weightedVelocityTrig k).eval
                (ballBeta (gramNodeU p i) (gramNodeV 64 i)) θ))
    {g : ℕ} (hg : g < 5) {a b : ℕ} (hab : a ≤ b) (hb : b < 30)
    (hrot : IsInvariantUnderAxisRotation fun x ↦ ⟪blockField T g a x, blockField T g b x⟫)
    (hF : IntegrableOn (fun x ↦ ⟪blockField T g a x, blockField T g b x⟫)
      (Metric.ball (0 : ℝ^3) 32))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfF : ∀ r ∈ Set.Ioo (0 : ℝ) 32, r ^ 2 * ∫ θ in (0 : ℝ)..π,
      ⟪blockField T g a (point r θ 0), blockField T g b (point r θ 0)⟫ * sin θ = f r)
    {B D η : ℝ} (hB : ∀ x ∈ Set.Icc (0 : ℝ) 32, |iteratedDeriv 64 f x| ≤ B)
    (hD : ∀ x ∈ Set.Icc (0 : ℝ) 32, |deriv f x| ≤ D) (hη : panelRemainder 64 B D ≤ η)
    {Z Ra Rb : ℝ} (hRa : 0 ≤ Ra) (hRb : 0 ≤ Rb)
    (hZ : ∑ p ∈ range 64, ∑ i : Fin 32,
      panelRuleWeight 64 p i * nodeRoundErr (familyShift p) ≤ Z)
    (hρa : ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i *
      nodeRho (familyShift p) (nodeWeightReal p i / 2 ^ familyShift p) a ^ 2 ≤ Ra ^ 2)
    (hρb : ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i *
      nodeRho (familyShift p) (nodeWeightReal p i / 2 ^ familyShift p) b ^ 2 ≤ Rb ^ 2) :
    |(∫ x in Metric.ball (0 : ℝ^3) 32, ⟪blockField T g a x, blockField T g b x⟫) -
        panelGramValue panelScale 64 30 (ballBlockOut g) a b| ≤
      panelGramError
          (32 * (∑ p ∈ range 64, (panelScale p : ℝ)) * (6 * 4 ^ 2 + sectorQRE 4) / 2 ^ 65)
          Z Ra Rb (panelGramValue panelScale 64 30 (ballBlockOut g) a a)
          (panelGramValue panelScale 64 30 (ballBlockOut g) b b) + 2 * π * η := by
  have key := fun (p : ℕ) (hp : p < 64) (i : ℕ) (hi : i < 32) (a' b' : ℕ) (hab' : a' ≤ b')
      (hb' : b' < 30) ↦
    ballBlockOut_cs hp hi (hchecks p hp i hi).choose_spec (hT p hp i hi) hg hab' hb'
  have hval : ∀ p < 64, ∀ i < 32, ∀ a' b' : ℕ, a' ≤ b' → b' < 30 →
      |tabPairValue 30 (ballBlockOut g p i) a' b'| ≤ 6 * 4 ^ 2 + sectorQRE 4 :=
    fun p hp i hi a' b' hab' hb' ↦ by
      have h := (key p hp i hi a' b' hab' hb').2.2.2
      have h4 : (0 : ℝ) < 4 ^ familyShift p := by positivity
      rw [abs_mul, abs_of_pos h4] at h
      exact le_of_mul_le_mul_left h h4
  refine abs_integral_ball_sub_panelGramValue_le_of_gramNode (P := 64) hrot hF hf hfF hB hD
    (by norm_num) hη panelScale 30 (ballBlockOut g) a b
    (fun p _ ↦ nodeRoundErr (familyShift p))
    (fun p i ↦ nodeRho (familyShift p) (nodeWeightReal p i / 2 ^ familyShift p) a)
    (fun p i ↦ nodeRho (familyShift p) (nodeWeightReal p i / 2 ^ familyShift p) b)
    (fun p hp i ↦ ?_) (fun p hp i ↦ ?_) (fun p hp i ↦ ?_) hRa hRb hZ hρa hρb
    (fun p hp i hi ↦ hval p hp i hi a b hab hb)
    (fun p hp i hi ↦ hval p hp i hi a a le_rfl (lt_of_le_of_lt hab hb))
    (fun p hp i hi ↦ hval p hp i hi b b le_rfl hb)
  · rw [panelScale_cast p]
    exact (key p hp i i.isLt a b hab hb).1
  · rw [panelScale_cast p]
    exact (key p hp i i.isLt a b hab hb).2.1
  · rw [panelScale_cast p]
    exact (key p hp i i.isLt a b hab hb).2.2.1

/-! ### The weights of the rule times the scales of the panels -/

/-- **The weights of the rule times the scales of their panels add up to at most
`scaledWeightBound + 1`** over the `2048` nodes of the family: the scaled integer weights add
up to at most `scaledWeightBound · 2^64`, every scale is at most `4^8`, and
`32 · 64 · 4^8 / 2^65` is below `1` (`BallRule.sum_panelRuleWeight_mul_scale_le`). -/
theorem sum_panelRuleWeight_mul_panelScale_le :
    ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i * (panelScale p : ℝ) ≤
      scaledWeightBound + 1 := by
  have hc : ∀ p < 64, panelScale p ≤ 4 ^ 8 := fun p _ ↦
    Nat.pow_le_pow_right (by norm_num) (familyShift_le p)
  have h := BallRule.sum_panelRuleWeight_mul_scale_le hc sum_scaledNodeWeight_le
  have e : ((scaledWeightBound * 2 ^ 64 : ℕ) : ℝ) / 2 ^ 64 = scaledWeightBound := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 64 two_ne_zero)
  rw [e] at h
  exact h.trans (add_le_add le_rfl (by norm_num))

/-- **The sum of the rounding of the pairings over the nodes is at most
`sectorQRE 4 · (scaledWeightBound + 1)`**: the rounding at a node of the panel `p` is
`panelScale p · sectorQRE 4`. -/
theorem sum_panelRuleWeight_mul_nodeRoundErr_le :
    ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i * nodeRoundErr (familyShift p) ≤
      sectorQRE 4 * (scaledWeightBound + 1) := by
  have hq : 0 ≤ sectorQRE 4 := sectorQRE_nonneg (by norm_num)
  have e : ∑ p ∈ range 64, ∑ i : Fin 32,
        panelRuleWeight 64 p i * nodeRoundErr (familyShift p) =
      sectorQRE 4 *
        ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i * (panelScale p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [panelScale_cast p]
    unfold nodeRoundErr
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left sum_panelRuleWeight_mul_panelScale_le hq

/-! ### The pointwise error is affine in the weight -/

/-- **The coefficient of the weight of the node in the pointwise error of the rows of the
entry `k`**: for a column `k < 25` with the multiplier `μ_k = multiplierNumerator k / 2^61`,

`(2 / 2^60 + √(2π)) · 2 (14 / 10^13 + |μ_k| / 2^51)`,

and `0` for the entries from `25` on. The second factor is the coefficient of the weight in
`columnTableDist`. The first factor collects the three places of the distance of the table in
`blockRho`: once with the factor `√(2π)`, and twice with the factor `2^-60`, as the distance
and inside the bound of the table. -/
def nodeRhoSlope (k : ℕ) : ℝ :=
  (2 / 2 ^ 60 + √(2 * π)) * (Set.Iio 25).indicator
    (fun c ↦ 2 * (14 / 10 ^ 13 + |(multiplierNumerator c : ℝ) / 2 ^ 61| * (1 / 2 ^ 51))) k

/-- **The pointwise error of the rows of an entry is affine in the weight of the node.** For
every scale `s`, every weight `w` and every entry `k`,
`nodeRho s w k = nodeRho s 0 k + nodeRhoSlope k · (2^s w)`: the weight enters `nodeRho`
through the distance `columnTableDist w μ_k` of the table of a column only, and this distance
is affine in `w`. -/
theorem nodeRho_eq_add_slope_mul (s : ℕ) (w : ℝ) (k : ℕ) :
    nodeRho s w k = nodeRho s 0 k + nodeRhoSlope k * (2 ^ s * w) := by
  unfold nodeRho nodeRhoSlope
  by_cases hk : k < 25
  · rw [blockRho_of_lt _ _ _ hk, blockRho_of_lt _ _ _ hk,
      Set.indicator_of_mem (Set.mem_Iio.mpr hk)]
    unfold tableRowErr columnTableBound columnTableDist rowTableErr
    ring
  · have hk' : k ∉ Set.Iio 25 := fun h ↦ hk (Set.mem_Iio.mp h)
    rw [blockRho_of_le _ _ _ (Nat.not_lt.mp hk), blockRho_of_le _ _ _ (Nat.not_lt.mp hk),
      Set.indicator_of_notMem hk']
    ring

/-- **The pointwise error of the rows of an entry at the weight `W / 2^s`**, the form of the
node theorem of the family: `nodeRho s (W / 2^s) k = nodeRho s 0 k + nodeRhoSlope k · W`, for
every scale `s`, every real `W` and every entry `k`. -/
theorem nodeRho_div_two_pow (s : ℕ) (W : ℝ) (k : ℕ) :
    nodeRho s (W / 2 ^ s) k = nodeRho s 0 k + nodeRhoSlope k * W := by
  rw [nodeRho_eq_add_slope_mul, mul_div_cancel₀ W (pow_ne_zero s two_ne_zero)]

/-! ### The pointwise error at the weight zero, uniformly in the scale -/

/-- The distance of the field of the table rows of a column from its exact table is
nonnegative, for every weight `w ≥ 0` and every multiplier. -/
theorem columnTableDist_nonneg {w : ℝ} (hw : 0 ≤ w) (μ : ℝ) : 0 ≤ columnTableDist w μ := by
  unfold columnTableDist rowTableErr
  positivity

/-- The bound of the exact table of a column is nonnegative, for every weight `w ≥ 0` and
every multiplier. -/
theorem columnTableBound_nonneg {w : ℝ} (hw : 0 ≤ w) (μ : ℝ) : 0 ≤ columnTableBound w μ := by
  have h := columnTableDist_nonneg hw μ
  unfold columnTableBound
  positivity

/-- **The pointwise error of the rows of an entry is nonnegative**, for every scale, every
weight `w ≥ 0` and every entry. -/
theorem nodeRho_nonneg {w : ℝ} (hw : 0 ≤ w) (s k : ℕ) : 0 ≤ nodeRho s w k := by
  unfold nodeRho
  exact mul_nonneg (by positivity) (blockRho_nonneg (entryRowErr_nonneg s)
    (fun c _ ↦ columnTableDist_nonneg hw ((multiplierNumerator c : ℝ) / 2 ^ 61))
    (fun c _ ↦ columnTableBound_nonneg hw ((multiplierNumerator c : ℝ) / 2 ^ 61)) k)

/-- **The pointwise error of the rows of an entry of a block grows with the error of the entry
rows**: for `εQ ≤ εQ'` and all errors and bounds of the tables,
`blockRho εQ εt τ k ≤ blockRho εQ' εt τ k`. The difference is `(εQ' - εQ) (2 + 3 oddRowError)`. -/
theorem blockRho_le_blockRho {εQ εQ' : ℝ} (h : εQ ≤ εQ') (εt τ : ℕ → ℝ) (k : ℕ) :
    blockRho εQ εt τ k ≤ blockRho εQ' εt τ k := by
  have e : blockRho εQ' εt τ k - blockRho εQ εt τ k =
      (εQ' - εQ) * (2 + 3 * November.oddRowError) := by
    unfold blockRho tableRowErr
    ring
  rw [← sub_nonneg, e]
  exact mul_nonneg (sub_nonneg.mpr h)
    (add_nonneg (by norm_num) (mul_nonneg (by norm_num) November.oddRowError_nonneg))

/-- **The pointwise error of the rows of the entry `k` at the weight zero, for one unit of the
scale**: `blockRho` with the bound `22 / 10^14` of the error of the entry rows at every scale
(`entryRowErr_le`) and, for a column `c < 25` with the multiplier
`μ_c = multiplierNumerator c / 2^61`, the distance `columnTableDist 0 μ_c` and the bound
`columnTableBound 0 μ_c` of its table at the weight zero. At every scale `s` the error at the
weight zero is at most `2^s` times this number. -/
def nodeRhoUnit (k : ℕ) : ℝ :=
  blockRho (22 / 10 ^ 14)
    (fun c ↦ columnTableDist 0 ((multiplierNumerator c : ℝ) / 2 ^ 61))
    (fun c ↦ columnTableBound 0 ((multiplierNumerator c : ℝ) / 2 ^ 61)) k

/-- **The pointwise error at the weight zero is at most `2^s · nodeRhoUnit k`**, for every
scale `s` and every entry `k`: the error of the entry rows at the scale `s` is at most
`22 / 10^14`. -/
theorem nodeRho_zero_le (s k : ℕ) : nodeRho s 0 k ≤ 2 ^ s * nodeRhoUnit k := by
  unfold nodeRho nodeRhoUnit
  exact mul_le_mul_of_nonneg_left
    (blockRho_le_blockRho (entryRowErr_le s) _ _ k) (by positivity)

/-! ### The sum of the squares of the pointwise errors -/

/-- **The bound of the sum over the nodes of the squares of the pointwise errors of the rows of
the entry `k`**, with the weights of the rule:
`2 (nodeRhoUnit k)² (scaledWeightBound + 1) + 2 (nodeRhoSlope k)² · 484 · 32`. -/
def nodeRhoSqBound (k : ℕ) : ℝ :=
  2 * nodeRhoUnit k ^ 2 * (scaledWeightBound + 1) + 2 * nodeRhoSlope k ^ 2 * (484 * 32)

/-- The bound of the sum of the squares of the pointwise errors is nonnegative. -/
theorem nodeRhoSqBound_nonneg (k : ℕ) : 0 ≤ nodeRhoSqBound k := by
  unfold nodeRhoSqBound
  positivity

/-- **The sum of the squares of the pointwise errors of the rows of an entry over the nodes.**
For every entry `k`, the sum over the `2048` nodes of `ω ρ²` with the weights `ω` of the rule
and `ρ = nodeRho (familyShift p) (nodeWeightReal p i / 2 ^ familyShift p) k` is at most
`nodeRhoSqBound k`. The error is `nodeRho s 0 k` plus `nodeRhoSlope k` times the weight of the
tables, the square of a sum is at most twice the sum of the squares, the first part is
nonnegative and at most `2^s · nodeRhoUnit k`, the weights of the rule times the scales `4^s`
of their panels add up to at most `scaledWeightBound + 1`, and the weights of the rule times
the squares of the weights of the tables add up to at most `484 · 32`. -/
theorem sum_panelRuleWeight_mul_nodeRho_sq_le (k : ℕ) :
    ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i *
        nodeRho (familyShift p) (nodeWeightReal p i / 2 ^ familyShift p) k ^ 2 ≤
      nodeRhoSqBound k := by
  have hpt : ∀ (p : ℕ) (i : Fin 32),
      panelRuleWeight 64 p i *
          nodeRho (familyShift p) (nodeWeightReal p i / 2 ^ familyShift p) k ^ 2 ≤
        2 * nodeRhoUnit k ^ 2 * (panelRuleWeight 64 p i * (panelScale p : ℝ)) +
          2 * nodeRhoSlope k ^ 2 * (panelRuleWeight 64 p i * nodeWeightReal p i ^ 2) :=
    fun p i ↦ by
      have hsq := pow_le_pow_left₀ (nodeRho_nonneg (le_refl (0 : ℝ)) (familyShift p) k)
        (nodeRho_zero_le (familyShift p) k) 2
      have hω := panelRuleWeight_nonneg 64 p i
      have h := mul_le_mul_of_nonneg_left
        (_root_.add_sq_le (a := nodeRho (familyShift p) 0 k)
          (b := nodeRhoSlope k * nodeWeightReal p i)) hω
      have h' : panelRuleWeight 64 p i * (2 * (nodeRho (familyShift p) 0 k ^ 2 +
            (nodeRhoSlope k * nodeWeightReal p i) ^ 2)) ≤
          panelRuleWeight 64 p i * (2 * ((2 ^ familyShift p * nodeRhoUnit k) ^ 2 +
            (nodeRhoSlope k * nodeWeightReal p i) ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add hsq le_rfl) (by norm_num)) hω
      rw [nodeRho_div_two_pow, panelScale_cast p, four_pow_eq_sq (familyShift p)]
      exact (h.trans h').trans_eq (by ring)
  have h1 := mul_le_mul_of_nonneg_left sum_panelRuleWeight_mul_panelScale_le
    (by positivity : (0 : ℝ) ≤ 2 * nodeRhoUnit k ^ 2)
  have hW : ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i * nodeWeightReal p i ^ 2 ≤
      484 * 32 := sum_panelRuleWeight_mul_sq_cos_sq_div_sin_ballBeta_le (by norm_num)
  have h2 := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ 2 * nodeRhoSlope k ^ 2)
  unfold nodeRhoSqBound
  calc ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i *
        nodeRho (familyShift p) (nodeWeightReal p i / 2 ^ familyShift p) k ^ 2
      ≤ ∑ p ∈ range 64, ∑ i : Fin 32,
          (2 * nodeRhoUnit k ^ 2 * (panelRuleWeight 64 p i * (panelScale p : ℝ)) +
            2 * nodeRhoSlope k ^ 2 * (panelRuleWeight 64 p i * nodeWeightReal p i ^ 2)) :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun i _ ↦ hpt p i
    _ = 2 * nodeRhoUnit k ^ 2 *
            (∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i * (panelScale p : ℝ)) +
          2 * nodeRhoSlope k ^ 2 *
            ∑ p ∈ range 64, ∑ i : Fin 32, panelRuleWeight 64 p i * nodeWeightReal p i ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ 2 * nodeRhoUnit k ^ 2 * (scaledWeightBound + 1) +
          2 * nodeRhoSlope k ^ 2 * (484 * 32) := add_le_add h1 h2

/-! ### The rule for a pair of fields with the sums in closed form -/

/-- **The rule over the `2048` nodes for a pair of fields of a block, with the three sums of
the node errors replaced by their bounds.** Under the hypotheses of
`abs_integral_ball_inner_blockField_sub_panelGramValue_le_of_sum_le` on the checks of the nodes, the
table parts `T`, the block `g < 5`, the entries `a ≤ b < 30` and the radial function of
`F = ⟨X_a, X_b⟩`,

`|∫_{B(0,32)} F - G_ab| ≤ panelGramError δ Z Ra Rb G_aa G_bb + 2π η`,

with `G = panelGramValue panelScale 64 30 (ballBlockOut g)`,
`δ = 32 (64 · 4^8) (6 · 4² + sectorQRE 4) / 2 ^ 65`,
`Z = sectorQRE 4 · (scaledWeightBound + 1)`, `Ra = √(nodeRhoSqBound a)` and
`Rb = √(nodeRhoSqBound b)`. No sum over the nodes is left: the sum of the scales in `δ` is
replaced by its bound `64 · 4^8` (`panelGramError_mono`). -/
theorem abs_integral_ball_inner_blockField_sub_panelGramValue_le
    {T : Fin 25 → ℝ^3 → ℝ^3} (hchecks : ∀ p < 64, ∀ i < 32, ∃ out, NodeChecks p i out)
    (hT : ∀ p < 64, ∀ i < 32, ∀ (c : Fin 25) (k : Fin 3), ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      ⟪frame θ 0 k, T c (point (32 * gramNodeU p i / gramNodeV 64 i) θ 0)⟫ =
        Real.cos (ballBeta (gramNodeU p i) (gramNodeV 64 i)) ^ 2 /
            Real.sin (ballBeta (gramNodeU p i) (gramNodeV 64 i)) *
          (((November.rawInverseOdd c).rawResidualTrig November.profile
              November.rawEigenvalue k : TrigPoly2 2007 1001 ℝ).eval
              (ballBeta (gramNodeU p i) (gramNodeV 64 i)) θ -
            (multiplierNumerator c : ℝ) / 2 ^ 61 *
              (November.rawEigenfunction.weightedVelocityTrig k).eval
                (ballBeta (gramNodeU p i) (gramNodeV 64 i)) θ))
    {g : ℕ} (hg : g < 5) {a b : ℕ} (hab : a ≤ b) (hb : b < 30)
    (hrot : IsInvariantUnderAxisRotation fun x ↦ ⟪blockField T g a x, blockField T g b x⟫)
    (hF : IntegrableOn (fun x ↦ ⟪blockField T g a x, blockField T g b x⟫)
      (Metric.ball (0 : ℝ^3) 32))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfF : ∀ r ∈ Set.Ioo (0 : ℝ) 32, r ^ 2 * ∫ θ in (0 : ℝ)..π,
      ⟪blockField T g a (point r θ 0), blockField T g b (point r θ 0)⟫ * sin θ = f r)
    {B D η : ℝ} (hB : ∀ x ∈ Set.Icc (0 : ℝ) 32, |iteratedDeriv 64 f x| ≤ B)
    (hD : ∀ x ∈ Set.Icc (0 : ℝ) 32, |deriv f x| ≤ D) (hη : panelRemainder 64 B D ≤ η) :
    |(∫ x in Metric.ball (0 : ℝ^3) 32, ⟪blockField T g a x, blockField T g b x⟫) -
        panelGramValue panelScale 64 30 (ballBlockOut g) a b| ≤
      panelGramError (32 * (64 * 4 ^ 8) * (6 * 4 ^ 2 + sectorQRE 4) / 2 ^ 65)
          (sectorQRE 4 * (scaledWeightBound + 1)) (√(nodeRhoSqBound a))
          (√(nodeRhoSqBound b)) (panelGramValue panelScale 64 30 (ballBlockOut g) a a)
          (panelGramValue panelScale 64 30 (ballBlockOut g) b b) + 2 * π * η := by
  have hT0 : (0 : ℝ) ≤ 6 * 4 ^ 2 + sectorQRE 4 :=
    add_nonneg (by norm_num) (sectorQRE_nonneg (by norm_num))
  have hδ : 32 * (∑ p ∈ range 64, (panelScale p : ℝ)) * (6 * 4 ^ 2 + sectorQRE 4) / 2 ^ 65 ≤
      32 * (64 * 4 ^ 8) * (6 * 4 ^ 2 + sectorQRE 4) / 2 ^ 65 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left sum_panelScale_le (by norm_num)) hT0) (by positivity)
  have h := abs_integral_ball_inner_blockField_sub_panelGramValue_le_of_sum_le hchecks hT hg hab
    hb hrot hF hf hfF hB hD hη (Real.sqrt_nonneg (nodeRhoSqBound a))
    (Real.sqrt_nonneg (nodeRhoSqBound b)) sum_panelRuleWeight_mul_nodeRoundErr_le
    ((sum_panelRuleWeight_mul_nodeRho_sq_le a).trans_eq
      (Real.sq_sqrt (nodeRhoSqBound_nonneg a)).symm)
    ((sum_panelRuleWeight_mul_nodeRho_sq_le b).trans_eq
      (Real.sq_sqrt (nodeRhoSqBound_nonneg b)).symm)
  exact h.trans (add_le_add (panelGramError_mono hδ le_rfl (Real.sqrt_nonneg _) le_rfl
    (Real.sqrt_nonneg _) le_rfl le_rfl le_rfl) le_rfl)

end NavierStokes.Nonuniqueness.Exact.OddBall
