/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyLevelBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.FiniteHierarchyConstruction

/-!
# The induction over the levels of Theorem 5.6

The bounds of all levels follow from a recurrence between their norms, kept as a table of
nonnegative numbers. `TorusEuler.hierarchy_level_bounds`: if the table satisfies
`TorusEuler.HierarchyNormRecurrence` through the order `H` and `L^6 freq^{-1/12} ≤ 1`, then every
level `1 ≤ p ≤ P` satisfies `TorusEuler.HierarchyLevelBound` at orders `n` with
`n + 3(p - 1) + 1 ≤ H`. Here `freq, L, K ≥ 1`, and the oscillation of level `p` is bounded by a
constant times `L freq^{-5/4 - 2(p-1)/3}`. `Euler.Torus.Hierarchy.ConcreteRecurrence` derives the
recurrence from bounds for solves and source terms.

## Motivation

Why does each level of the expansion gain the factor `λ^{-2/3}`, with constants that do not
collect powers of the parent bound as the depth grows? This module is the quantitative induction
for the finite expansion of Theorem 5.6 of the paper (Section 5.5): it derives the bounds (5.34)
to (5.36) for the oscillation, the mean and the divergence correction of every level from a
recurrence between their norms. The norm inequalities for the two analytic solves, for the
completion and for the source terms are inputs. The bounds of the levels give the size of the new
velocity and of the remainder, and so the residual estimate of one step of the construction of
Theorem 1.1.

## The idea

The norms are kept as a table of nonnegative numbers, indexed by the derivative order and the
level: the oscillation with `freq` times its pressure, the mean, the divergence correction, the
two sources, and the sums `Y` and `Z`. The recurrence says how each entry is bounded by entries
of lower levels. It tracks the actual derivative orders and frequency costs: a solve of the mean
and a divergence correction lose one order each, an advection of the phase costs `freq^{3/2}`,
the divergence correction gains `freq^{-1}`, and every inequality has the constant `K L`, where
`K` bounds the constants that depend on the order and `L ≥ 1` is one loss, a power of the parent
bound.

The induction over the level follows the proof in the paper. For the source of the transverse
equation and for the mean it carries a bound with no factor `L`: this is the induction claim
(5.40). Every term of a source is a product of bounds of lower levels. It carries at most six
factors `L`, and its power of `freq` is below the power of the level by at least `freq^{-1/12}`.
The condition `L^6 freq^{-1/12} ≤ 1` absorbs the losses. From the bound of the source without
loss, the solves give the oscillation with one factor `L`, the correction with `L²` and the mean
with `L^6` in the form (5.35). Since the bounds that pass to the next level have no factor `L`,
the powers of `L` do not grow with the depth. Each level uses the levels below it at three
orders more.

## Main results

* **definition** `TorusEuler.HierarchyMeasuredLevels`: the table of norms.
* **definition** `TorusEuler.HierarchyNormRecurrence`: the recurrence for a table, a frequency
  `freq`, a loss `L`, a constant `K`, a depth `P` and a highest order `H`: the bound of the
  leading wave, the two source inequalities, the bounds of the two solves and of the divergence
  correction, and the two inequalities for `Y` and `Z`.
* **definition** `TorusEuler.HierarchyLevelBound`: the bounds of one order `n` and level `p` with
  a constant `A`: the transverse source at most `A freq^e`, the oscillation `A L freq^e`, the
  correction `A L² freq^{e-1}`, `Y` and `Z` at most `A L² freq^e`, the mean at most
  `A freq^{e-1/2}` and `A L^6 freq^m`, and the mean source `A L^5 freq^m`, where
  `e = -5/4 - 2(p-1)/3` and `m = -5/2 - 2(p-2)/3`.
* **lemma** `TorusEuler.hierarchy_level_bounds`: for every table that satisfies the recurrence,
  with `freq ≥ 1`, `L ≥ 1`, `K ≥ 1` and `L^6 freq^{-1/12} ≤ 1`: every level `1 ≤ p ≤ P` satisfies
  `HierarchyLevelBound` with the constant `hierarchyLevelConstant P K p` at every order `n` with
  `n + 3(p - 1) + 1 ≤ H`.
* **lemma** `TorusEuler.hierarchy_level_bounds_withResidualLoss`: the same when the residual of
  the parent in the mean source of level two carries its own loss, of size at most `L^5`.
* **lemma** `TorusEuler.hierarchy_correction_level_bound_withResidualLoss`: the step of the
  induction: if the levels `1 ≤ i < p` satisfy the bounds with a constant `A ≥ 1` at all orders
  up to `N ≤ H`, then level `p` satisfies them with the constant `hierarchyStepCap P p K A` at
  every order `n` with `n + 3 ≤ N`.
* **definition** `TorusEuler.hierarchyLevelConstant`: the constants `C_{n,p}` of the theorem as a
  function of the depth, of `K` and of the level.
* **definition** `TorusEuler.HierarchyMeasuredLevels.ofProfiles`: the table of the norms of given
  profiles and of their two sources, for seminorms chosen for the oscillatory and for the mean
  profiles.

## Relations

The exponents and the absorption lemma `TorusEuler.hierarchy_absorb_parent_loss` come from
`Euler.Torus.Hierarchy.Exponents`, and the sources that `ofProfiles` measures from
`Euler.Torus.Hierarchy.Cancellation`. `hierarchy_level_bounds` is the corollary of
`hierarchy_level_bounds_withResidualLoss` for a residual without loss.
`Euler.Torus.Hierarchy.ConcreteRecurrence` proves the recurrence for the profiles of the ordered
construction, from the estimates of the solves and of the source terms.
`Euler.Torus.Hierarchy.FiniteOrderBudget` states the result for all levels up to the depth with
one constant. `Euler.Torus.Hierarchy.DepthAssembly`, `Euler.Torus.Hierarchy.DepthTail` and
`Euler.Torus.Hierarchy.HigherPressure` use `HierarchyLevelBound` for the sums, the remainder and
the pressure Hessian. The statement of Theorem 5.6 is in `Euler.Torus.Paper.HierarchyDepth` and
`Euler.Torus.Paper.TruncatedHierarchyBounds`; the variant with residual loss is used for time
derivatives in `Euler.Torus.Terminal.SelectedHierarchyTime`.

## What stays open

The recurrence is a hypothesis. It contains all the analysis: the mean inverse (5.12), the
transverse inverse (5.21), the size of the leading wave (5.22), the completion and relay bounds
(5.31) and (5.32), and the product estimates (5.39). The module is arithmetic with nonnegative
numbers. The paper states the theorem with an unspecified exponent `C` in `D^C λ^{-1/12} ≤ 1` and
at every order; here the condition is `L^6 freq^{-1/12} ≤ 1` for the loss `L` of the recurrence,
and level `p` at order `n` needs the recurrence through the order `n + 3(p - 1) + 1`.
-/

@[expose] public section

namespace TorusEuler

/-- Norms of the profiles and sources, indexed by derivative order and level.
`osc` measures the oscillation plus frequency times its pressure. `Z`
is a budget for centered slow terms, taking the weighted oscillation
plus the unweighted mean, so it can supply either factor in the product.

The fields are functions of the order `n` and the level `p` with nonnegative values: `oscSource`
for the source `f_p + f_p^S` of the transverse equation, `meanSource` for the source `f̄_p` of the
mean equation, `osc` for `V_p` and `freq` times `𝗽_p`, `mean` for `B_p`, `completion` for `C_p`, and
`Y`, `Z` for `Y_p` and `Z_p`. In the paper these are the norms `‖·‖_[n],γ` of the oscillatory
profiles and `‖·‖_[n]` of the means. Here they are numbers; the induction over the levels uses no
other property of the profiles. -/
structure HierarchyMeasuredLevels where
  oscSource : ℕ → ℕ → ℝ
  meanSource : ℕ → ℕ → ℝ
  osc : ℕ → ℕ → ℝ
  mean : ℕ → ℕ → ℝ
  completion : ℕ → ℕ → ℝ
  Y : ℕ → ℕ → ℝ
  Z : ℕ → ℕ → ℝ
  nonneg : ∀ n p, 0 ≤ oscSource n p ∧ 0 ≤ meanSource n p ∧
    0 ≤ osc n p ∧ 0 ≤ mean n p ∧ 0 ≤ completion n p ∧ 0 ≤ Y n p ∧ 0 ≤ Z n p

/-- The quadratic pairs contributing to the retained source at level `p`. -/
def hierarchyLevelPairs (P shift p : ℕ) : Finset (ℕ × ℕ) :=
  (hierarchyAdvectionPairs P shift).filter fun ij => hierarchyAdvectionLevel shift ij = p

private theorem hierarchyLevelPairs_spec {P shift p : ℕ} {ij : ℕ × ℕ}
    (hij : ij ∈ hierarchyLevelPairs P shift p) :
    shift + 1 ≤ ij.1 ∧ 1 ≤ ij.2 ∧ ij.1 + ij.2 = p + shift :=
  hierarchy_indices_of_mem_level hij

/-- The level-two parent residual may carry its own parent-scale factor. -/
noncomputable def hierarchyParentResidualConstant (K : ℝ) : Option ℝ → ℝ
  | none => K
  | some loss => K * loss

/-- The norm recurrence supplied by the analytic estimates. `K` bounds the
order-dependent constants up to order `H`, and `L` bounds each primitive
parent loss. The factor `freq ^ (3 / 2)` occurs only in the transverse fast
terms. In the mean source, phase integration by parts has removed it.

The fields, for the levels `2 ≤ p ≤ P` unless said otherwise: `seed`, the leading wave is at
most `K L freq^{-5/4}` at the orders `n ≤ H`, as in (5.22); `seedZeros`, level one has no sources
and no mean and level zero no correction; `meanForcing`, the mean source of order `n` is at most
`K L` times the sum over `i + j = p` of `Y_i Y_j + osc_i Y_j + mean_i mean_j` at the order `n + 1`,
plus at `p = 2` the bound `K freq^{-5/2}` of the residual of the parent, as in (5.10);
`meanSolve`, the mean of order `n` is at most `K L` times its source of order `n + 1`, as in
(5.12); `oscForcing`, the transverse source is at most `K L` times the sum of the linear term
`freq^{-1} (osc + oscSource)` of level `p - 1`, the products `Z_i Z_j` with `i + j = p`, and
`freq^{3/2}` times the products of a correction or a mean with `Y_j` for `i + j = p + 1`, as in
(5.32) and (5.39); `oscSolve`, the oscillation is at most `K L` times its source, as in (5.21);
`complete`, the correction of order `n` is at most `K L freq^{-1}` times the oscillation of order
`n + 1`, for `1 ≤ p ≤ P`, as in (5.31); and `Ybound`, `Zbound`, the triangle inequalities for
`Y_p = V_p + C_{p-1}` and `Z_p = Y_p + B_p`. The optional `meanResidualLoss` multiplies the bound
of the residual by a further loss. Theorem 5.6 follows from these inequalities alone
(`hierarchy_level_bounds`). -/
structure HierarchyNormRecurrence (s : HierarchyMeasuredLevels) (freq L K : ℝ) (P H : ℕ)
    (meanResidualLoss : Option ℝ := none) : Prop where
  seed : ∀ n ≤ H, s.osc n 1 ≤ K * L * freq ^ hierarchyOscExponent 1
  seedZeros : ∀ n, s.oscSource n 1 = 0 ∧ s.meanSource n 1 = 0 ∧
    s.mean n 1 = 0 ∧ s.completion n 0 = 0
  meanForcing : ∀ n, n + 1 ≤ H → ∀ p ∈ Finset.Icc 2 P,
    s.meanSource n p ≤ K * L *
      (∑ ij ∈ hierarchyLevelPairs P 0 p,
        (s.Y (n + 1) ij.1 * s.Y (n + 1) ij.2 +
          s.osc (n + 1) ij.1 * s.Y (n + 1) ij.2 +
          s.mean (n + 1) ij.1 * s.mean (n + 1) ij.2)) +
      (if p = 2 then hierarchyParentResidualConstant K meanResidualLoss * freq ^ hierarchyMeanExponent 2 else 0)
  meanSolve : ∀ n, n + 1 ≤ H → ∀ p ∈ Finset.Icc 2 P,
    s.mean n p ≤ K * L * s.meanSource (n + 1) p
  oscForcing : ∀ n, n + 1 ≤ H → ∀ p ∈ Finset.Icc 2 P,
    s.oscSource n p ≤ K * L *
      (freq ^ (-1 : ℝ) * (s.osc (n + 1) (p - 1) + s.oscSource (n + 1) (p - 1)) +
      (∑ ij ∈ hierarchyLevelPairs P 0 p, s.Z (n + 1) ij.1 * s.Z (n + 1) ij.2) +
      freq ^ (3 / 2 : ℝ) * (∑ ij ∈ hierarchyLevelPairs P 1 p,
        (s.completion n (ij.1 - 1) * s.Y (n + 1) ij.2 +
          s.mean n ij.1 * s.Y (n + 1) ij.2)))
  oscSolve : ∀ n ≤ H, ∀ p ∈ Finset.Icc 2 P, s.osc n p ≤ K * L * s.oscSource n p
  complete : ∀ n, n + 1 ≤ H → ∀ p ∈ Finset.Icc 1 P,
    s.completion n p ≤ K * L * freq ^ (-1 : ℝ) * s.osc (n + 1) p
  Ybound : ∀ n ≤ H, ∀ p ∈ Finset.Icc 1 P,
    s.Y n p ≤ s.osc n p + s.completion n (p - 1)
  Zbound : ∀ n ≤ H, ∀ p ∈ Finset.Icc 1 P, s.Z n p ≤ s.Y n p + s.mean n p

/-- The propagated and reconstructed bounds at one derivative order and
level. In particular, the source and the mean used as next-level inputs
carry no parent loss.

With `e = -5/4 - 2(p-1)/3` and `m = -5/2 - 2(p-2)/3`, the fields say that at the order `n` and
the level `p`: `oscSource ≤ A freq^e` and `mean ≤ A freq^{e-1/2}`, the two bounds of the induction
claim (5.40), with no power of `L`; `osc ≤ A L freq^e`, the bound (5.34);
`meanSource ≤ A L^5 freq^m` and `mean ≤ A L^6 freq^m`, the bound (5.35);
`completion ≤ A L² freq^{e-1}`, the bound (5.36); and `Y, Z ≤ A L² freq^e`, the bound (5.41). So `L`
plays the role of the factor `D^C` of Theorem 5.6, with explicit powers. -/
structure HierarchyLevelBound (s : HierarchyMeasuredLevels) (freq L A : ℝ) (n p : ℕ) : Prop where
  oscSource : s.oscSource n p ≤ A * freq ^ hierarchyOscExponent p
  meanSource : s.meanSource n p ≤ A * L ^ 5 * freq ^ hierarchyMeanExponent p
  osc : s.osc n p ≤ A * L * freq ^ hierarchyOscExponent p
  mean : s.mean n p ≤ A * freq ^ hierarchyInductiveMeanExponent p
  meanStrong : s.mean n p ≤ A * L ^ 6 * freq ^ hierarchyMeanExponent p
  completion : s.completion n p ≤ A * L ^ 2 * freq ^ hierarchyCompletionExponent p
  Y : s.Y n p ≤ A * L ^ 2 * freq ^ hierarchyOscExponent p
  Z : s.Z n p ≤ A * L ^ 2 * freq ^ hierarchyOscExponent p

private theorem bound_mul {freq L a b x y u v : ℝ} {i j : ℕ}
    (hf : 0 < freq) (ha : 0 ≤ a) (hL : 0 ≤ L) (hy : 0 ≤ y)
    (hx : x ≤ a * L ^ i * freq ^ u) (hy' : y ≤ b * L ^ j * freq ^ v) :
    x * y ≤ (a * b) * L ^ (i + j) * freq ^ (u + v) := by
  refine (mul_le_mul hx hy' hy (by positivity)).trans_eq ?_
  rw [pow_add, Real.rpow_add hf]
  ring

private theorem factor_absorb {freq L a e gap : ℝ} {i : ℕ}
    (hf : 1 ≤ freq) (hL : 1 ≤ L) (ha : 0 ≤ a)
    (hs : L ^ 6 * freq ^ (-1 / 12 : ℝ) ≤ 1)
    (hi : i ≤ 6) (hg : 1 / 12 ≤ gap) :
    a * L ^ i * freq ^ (e - gap) ≤ a * freq ^ e := by
  have hpow : L ^ i * freq ^ (-1 / 12 : ℝ) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hi) ?_).trans hs
    exact Real.rpow_nonneg (zero_le_one.trans hf) _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hierarchy_absorb_parent_loss hf (pow_nonneg (zero_le_one.trans hL) _) hpow hg) ha

private theorem mean_factor_absorb {freq L a : ℝ} (p : ℕ)
    (hf : 1 ≤ freq) (hL : 1 ≤ L) (ha : 0 ≤ a)
    (hs : L ^ 6 * freq ^ (-1 / 12 : ℝ) ≤ 1) :
    a * L ^ 6 * freq ^ hierarchyMeanExponent p ≤ a * freq ^ hierarchyInductiveMeanExponent p := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hierarchy_absorb_mean_parent_loss hf (pow_nonneg (zero_le_one.trans hL) _) hs p) ha

private theorem mono_factor {freq L a b e : ℝ} {i j : ℕ}
    (hf : 0 ≤ freq) (hL : 1 ≤ L) (hb : 0 ≤ b) (hab : a ≤ b) (hij : i ≤ j) :
    a * L ^ i * freq ^ e ≤ b * L ^ j * freq ^ e := by
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hab (pow_le_pow_right₀ hL hij) (pow_nonneg (zero_le_one.trans hL) _) hb)
    (Real.rpow_nonneg hf _)

private theorem mono_exponent {freq L a e e' : ℝ} {i : ℕ}
    (hf : 1 ≤ freq) (hL : 0 ≤ L) (ha : 0 ≤ a) (he : e ≤ e') :
    a * L ^ i * freq ^ e ≤ a * L ^ i * freq ^ e' :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hf he) (by positivity)

private theorem sum_mul_bound {ι : Type*} (S : Finset ι) {f : ι → ℝ} {M : ℝ}
    (h : ∀ i ∈ S, f i ≤ M) : ∑ i ∈ S, f i ≤ (S.card : ℝ) * M := by
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

private theorem add_cost_mul {freq L K a x u v : ℝ} {i : ℕ}
    (hf : 0 < freq) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hx : x ≤ a * L ^ i * freq ^ u) :
    K * L * (freq ^ v * x) ≤ K * a * L ^ (i + 1) * freq ^ (v + u) := by
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hf.le v)) (mul_nonneg hK hL)).trans_eq ?_
  rw [pow_succ, Real.rpow_add hf]
  ring

/-- Increasing the order- and level-dependent constant preserves all bounds. -/
theorem HierarchyLevelBound.mono {s : HierarchyMeasuredLevels} {freq L A A' : ℝ} {n p : ℕ}
    (h : HierarchyLevelBound s freq L A n p) (hf : 1 ≤ freq) (hL : 1 ≤ L) (hA : A ≤ A') :
    HierarchyLevelBound s freq L A' n p := by
  have hf₀ : 0 ≤ freq := zero_le_one.trans hf
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  exact ⟨h.oscSource.trans (by gcongr), h.meanSource.trans (by gcongr), h.osc.trans (by gcongr),
    h.mean.trans (by gcongr), h.meanStrong.trans (by gcongr), h.completion.trans (by gcongr),
    h.Y.trans (by gcongr), h.Z.trans (by gcongr)⟩

/-- The constant in the bound of the mean source of a level: `K · slow · 3A² + K`, where `A` is
the constant of the lower levels and `slow` the number of pairs of label advections. -/
def hierarchyMeanCap (K A slow : ℝ) : ℝ := K * slow * (3 * (A * A)) + K

/-- The constant in the bound of the transverse source of a level: `2KA` for the linear term,
`slow · KA²` for the label advections and `fast · (KA² + KBA)` for the two advections of the
phase, where `B` bounds the constants of the means. -/
def hierarchyOscSourceCap (K A slow fast B : ℝ) : ℝ :=
  2 * K * A + slow * (K * (A * A)) + fast * (K * (A * A) + K * (B * A))

/-- The order-dependent constants grow with depth through finitely many
terms, independently of the frequency and parent loss. -/
noncomputable def hierarchyStepCap (P p : ℕ) (K A : ℝ) : ℝ :=
  let slow : ℝ := (hierarchyLevelPairs P 0 p).card
  let fast : ℝ := (hierarchyLevelPairs P 1 p).card
  let M := hierarchyMeanCap K A slow
  let B := K * M
  let F := hierarchyOscSourceCap K A slow fast (A + B)
  let O := K * F
  A + M + B + F + O + K * O + (O + A + B)

/-- One correction step of Theorem 5.6. The three-order reserve accounts
for differentiating the source of the current mean, then the current
oscillation inside its completion.

Statement: let the table `s` satisfy the recurrence through the order `H`, with `freq ≥ 1`,
`L ≥ 1`, `K ≥ 1`, `A ≥ 1`, `L^6 freq^{-1/12} ≤ 1` and a residual constant of at most `K L^5`. Let
`2 ≤ p ≤ P`, `N ≤ H` and `n + 3 ≤ N`. If every level `1 ≤ i < p` satisfies `HierarchyLevelBound`
with the constant `A` at all orders `m ≤ N`, then level `p` satisfies it at the order `n` with
the constant `hierarchyStepCap P p K A`.

This is the induction step in the proof of Theorem 5.6. The proof follows the paper: it bounds
the mean source by products of lower levels, then the mean, in the form (5.35) and, after
absorbing `L^6`, in the form of (5.40); then the three parts of the transverse source, each with
a spare power of at least `freq^{-1/12}` that absorbs its factors `L`; then the oscillation, the
correction, `Y` and `Z`. -/
theorem hierarchy_correction_level_bound_withResidualLoss
    {s : HierarchyMeasuredLevels} {freq L K A : ℝ} {meanResidualLoss : Option ℝ}
    {P H N p n : ℕ} (recurrence : HierarchyNormRecurrence s freq L K P H meanResidualLoss)
    (hf : 1 ≤ freq) (hL : 1 ≤ L) (hK : 1 ≤ K) (hA : 1 ≤ A)
    (hResidualLoss : hierarchyParentResidualConstant K meanResidualLoss ≤ K * L ^ 5)
    (hsmall : L ^ 6 * freq ^ (-1 / 12 : ℝ) ≤ 1)
    (hN : N ≤ H) (hp : p ∈ Finset.Icc 2 P) (hn : n + 3 ≤ N)
    (prev : ∀ i, 1 ≤ i → i < p → ∀ m ≤ N, HierarchyLevelBound s freq L A m i) :
    HierarchyLevelBound s freq L (hierarchyStepCap P p K A) n p := by
  obtain ⟨hp₂, hpP⟩ := Finset.mem_Icc.mp hp
  let slow := hierarchyLevelPairs P 0 p
  let fast := hierarchyLevelPairs P 1 p
  let M := hierarchyMeanCap K A (slow.card : ℝ)
  let B := K * M
  let F := hierarchyOscSourceCap K A (slow.card : ℝ) (fast.card : ℝ) (A + B)
  let O := K * F
  have hf₀ : 0 < freq := zero_lt_one.trans_le hf
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hM₀ : 0 ≤ M := by dsimp [M, hierarchyMeanCap]; positivity
  have hB₀ : 0 ≤ B := mul_nonneg hK₀ hM₀
  have hF₀ : 0 ≤ F := by dsimp [F, hierarchyOscSourceCap]; positivity
  have hO₀ : 0 ≤ O := mul_nonneg hK₀ hF₀
  have hOsc₂ (m i : ℕ) (hi : 1 ≤ i) (hip : i < p) (hm : m ≤ N) :
      s.osc m i ≤ A * L ^ 2 * freq ^ hierarchyOscExponent i := by
    apply (prev i hi hip m hm).osc.trans
    simpa only [pow_one] using
      (mono_factor (i := 1) (j := 2) (e := hierarchyOscExponent i) hf₀.le hL hA₀ le_rfl
        (by decide : 1 ≤ 2))
  -- the mean source: products of two lower levels, and the residual of the parent at `p = 2`
  have hMeanSrc (m : ℕ) (hm : m + 1 ≤ N) :
      s.meanSource m p ≤ M * L ^ 5 * freq ^ hierarchyMeanExponent p := by
    have hsum : (∑ ij ∈ slow,
        (s.Y (m + 1) ij.1 * s.Y (m + 1) ij.2 +
          s.osc (m + 1) ij.1 * s.Y (m + 1) ij.2 +
          s.mean (m + 1) ij.1 * s.mean (m + 1) ij.2)) ≤
        slow.card * (3 * ((A * A) * L ^ 4 * freq ^ hierarchyMeanExponent p)) := by
      refine sum_mul_bound slow fun ij hij => ?_
      obtain ⟨hi, hj, hgrade⟩ := hierarchyLevelPairs_spec hij
      simp only [Nat.zero_add, Nat.add_zero] at hi hgrade
      obtain ⟨hip, hjp⟩ := hierarchy_label_inputs_previous hi hj hgrade
      have li := prev ij.1 hi hip (m + 1) hm
      have lj := prev ij.2 hj hjp (m + 1) hm
      have hY₂ := (s.nonneg (m + 1) ij.2).2.2.2.2.2.1
      have hB₂ := (s.nonneg (m + 1) ij.2).2.2.2.1
      have hyy := bound_mul hf₀ hA₀ hL₀ hY₂ li.Y lj.Y
      have hoy := bound_mul hf₀ hA₀ hL₀ hY₂ (hOsc₂ _ _ hi hip hm) lj.Y
      rw [(hierarchy_label_product_exponent ij.1 ij.2).1, hgrade] at hyy hoy
      have hbi : s.mean (m + 1) ij.1 ≤ A * L ^ 0 * freq ^ hierarchyInductiveMeanExponent ij.1 := by
        simpa only [pow_zero, mul_one] using li.mean
      have hbj : s.mean (m + 1) ij.2 ≤ A * L ^ 0 * freq ^ hierarchyInductiveMeanExponent ij.2 := by
        simpa only [pow_zero, mul_one] using lj.mean
      have hbb := bound_mul hf₀ hA₀ hL₀ hB₂ hbi hbj
      rw [hierarchy_mean_product_exponent, hgrade] at hbb
      have hbb' := (hbb.trans (mono_exponent hf hL₀ (mul_nonneg hA₀ hA₀)
        (by linarith : hierarchyMeanExponent p - 1 ≤ hierarchyMeanExponent p))).trans
        (mono_factor hf₀.le hL (mul_nonneg hA₀ hA₀) le_rfl (by decide : 0 + 0 ≤ 4))
      exact (add_le_add (add_le_add hyy hoy) hbb').trans_eq (by norm_num; ring)
    have hparent : (if p = 2 then hierarchyParentResidualConstant K meanResidualLoss * freq ^ hierarchyMeanExponent 2 else 0) ≤
        K * L ^ 5 * freq ^ hierarchyMeanExponent p := by
      by_cases h2 : p = 2
      · subst p
        simp only [ite_true]
        exact mul_le_mul_of_nonneg_right hResidualLoss (Real.rpow_nonneg hf₀.le _)
      · simp only [ite_eq_right h2]
        positivity
    calc
      _ ≤ K * L * (slow.card * (3 * ((A * A) * L ^ 4 * freq ^ hierarchyMeanExponent p))) +
          K * L ^ 5 * freq ^ hierarchyMeanExponent p :=
        (recurrence.meanForcing m (hm.trans hN) p hp).trans
          (add_le_add (mul_le_mul_of_nonneg_left hsum (mul_nonneg hK₀ hL₀)) hparent)
      _ = _ := by dsimp [M, hierarchyMeanCap]; ring
  -- the mean, by the mean solve: the bound (5.35), with `L^6`
  have hMeanStrong (m : ℕ) (hm : m + 2 ≤ N) :
      s.mean m p ≤ B * L ^ 6 * freq ^ hierarchyMeanExponent p := by
    calc
      _ ≤ K * L * (M * L ^ 5 * freq ^ hierarchyMeanExponent p) :=
        (recurrence.meanSolve m (by omega) p hp).trans
          (mul_le_mul_of_nonneg_left (hMeanSrc (m + 1) (by omega)) (mul_nonneg hK₀ hL₀))
      _ = _ := by dsimp [B]; ring
  -- the same mean with the weaker exponent and no loss: the form of (5.40)
  have hMean (m : ℕ) (hm : m + 2 ≤ N) :
      s.mean m p ≤ B * freq ^ hierarchyInductiveMeanExponent p :=
    (hMeanStrong m hm).trans (mean_factor_absorb p hf hL hB₀ hsmall)
  -- the transverse source, with no loss: the linear term, the label advections and the two
  -- advections of the phase, the second of which uses the new mean
  have hOscSource (m : ℕ) (hm : m + 2 ≤ N) :
      s.oscSource m p ≤ F * freq ^ hierarchyOscExponent p := by
    have hprev := prev (p - 1) (by omega) (by omega) (m + 1) (by omega)
    have hForcingPrev : s.oscSource (m + 1) (p - 1) ≤
        A * L * freq ^ hierarchyOscExponent (p - 1) := by
      apply hprev.oscSource.trans
      simpa only [pow_zero, pow_one, mul_one] using
        (mono_factor (i := 0) (j := 1) (e := hierarchyOscExponent (p - 1))
          hf₀.le hL hA₀ le_rfl (by decide : 0 ≤ 1))
    have hrelay : K * L * (freq ^ (-1 : ℝ) *
        (s.osc (m + 1) (p - 1) + s.oscSource (m + 1) (p - 1))) ≤
        (2 * K * A) * freq ^ hierarchyOscExponent p := by
      have hsum : s.osc (m + 1) (p - 1) + s.oscSource (m + 1) (p - 1) ≤
          (2 * A) * L ^ 1 * freq ^ hierarchyOscExponent (p - 1) := by
        rw [pow_one]
        linarith [hprev.osc, hForcingPrev]
      have h := add_cost_mul (v := -1) hf₀ hL₀ hK₀ hsum
      rw [show -1 + hierarchyOscExponent (p - 1) = hierarchyCompletionExponent (p - 1) by
        unfold hierarchyCompletionExponent; ring, hierarchy_completion_previous (by omega : 1 ≤ p)] at h
      exact h.trans ((factor_absorb hf hL (by positivity) hsmall
        (by decide : 1 + 1 ≤ 6) (by norm_num : (1 / 12 : ℝ) ≤ 1 / 3)).trans_eq (by ring))
    have hslow : K * L * (∑ ij ∈ slow, s.Z (m + 1) ij.1 * s.Z (m + 1) ij.2) ≤
        slow.card * ((K * (A * A)) * freq ^ hierarchyOscExponent p) := by
      rw [Finset.mul_sum]
      refine sum_mul_bound slow fun ij hij => ?_
      obtain ⟨hi, hj, hgrade⟩ := hierarchyLevelPairs_spec hij
      simp only [Nat.zero_add, Nat.add_zero] at hi hgrade
      obtain ⟨hip, hjp⟩ := hierarchy_label_inputs_previous hi hj hgrade
      have hterm := bound_mul hf₀ hA₀ hL₀ (s.nonneg (m + 1) ij.2).2.2.2.2.2.2
        (prev ij.1 hi hip (m + 1) (by omega)).Z (prev ij.2 hj hjp (m + 1) (by omega)).Z
      rw [(hierarchy_label_product_exponent ij.1 ij.2).2, hgrade] at hterm
      have h := add_cost_mul (v := 0) hf₀ hL₀ hK₀ hterm
      simp only [Real.rpow_zero, one_mul, zero_add] at h
      exact h.trans (factor_absorb hf hL (by positivity) hsmall (by decide : 2 + 2 + 1 ≤ 6)
        (by norm_num : (1 / 12 : ℝ) ≤ 7 / 12))
    have hfast : K * L * (freq ^ (3 / 2 : ℝ) * (∑ ij ∈ fast,
        (s.completion m (ij.1 - 1) * s.Y (m + 1) ij.2 +
          s.mean m ij.1 * s.Y (m + 1) ij.2))) ≤
        fast.card * ((K * (A * A) + K * ((A + B) * A)) * freq ^ hierarchyOscExponent p) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine sum_mul_bound fast fun ij hij => ?_
      obtain ⟨hi, hj, hgrade⟩ := hierarchyLevelPairs_spec hij
      obtain ⟨hip, hjp, hip', _⟩ := hierarchy_phase_inputs_previous hi hj hgrade
      have hjbound := (prev ij.2 hj hjp (m + 1) (by omega)).Y
      have hy₀ := (s.nonneg (m + 1) ij.2).2.2.2.2.2.1
      have hC := bound_mul hf₀ hA₀ hL₀ hy₀
        (prev (ij.1 - 1) (by omega) hip m (by omega)).completion hjbound
      have hC' := add_cost_mul (v := 3 / 2) hf₀ hL₀ hK₀ hC
      rw [← add_assoc, hierarchy_fast_completion_exponent (by omega : 1 ≤ ij.1) hgrade] at hC'
      have hC'' := hC'.trans (factor_absorb hf hL (by positivity) hsmall
        (by decide : 2 + 2 + 1 ≤ 6) le_rfl)
      have hB : s.mean m ij.1 ≤ (A + B) * L ^ 0 * freq ^ hierarchyInductiveMeanExponent ij.1 := by
        simp only [pow_zero, mul_one]
        rcases lt_or_eq_of_le hip' with hlt | heq
        · exact (prev ij.1 (by omega) hlt m (by omega)).mean.trans
            (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hf₀.le _))
        · subst p
          exact (hMean m hm).trans
            (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hf₀.le _))
      have hb := bound_mul hf₀ (add_nonneg hA₀ hB₀) hL₀ hy₀ hB hjbound
      have hb' := add_cost_mul (v := 3 / 2) hf₀ hL₀ hK₀ hb
      rw [← add_assoc, hierarchy_fast_mean_exponent hgrade] at hb'
      have hb'' := hb'.trans (factor_absorb hf hL (by positivity) hsmall
        (by decide : 0 + 2 + 1 ≤ 6) (by norm_num : (1 / 12 : ℝ) ≤ 1 / 4))
      rw [mul_add, mul_add, add_mul]
      exact add_le_add hC'' hb''
    calc
      _ ≤ _ := recurrence.oscForcing m (by omega) p hp
      _ ≤ F * freq ^ hierarchyOscExponent p := by
        rw [mul_add, mul_add]
        dsimp [F, hierarchyOscSourceCap]
        rw [add_mul, add_mul]
        exact add_le_add (add_le_add hrelay (hslow.trans_eq (by ring))) (hfast.trans_eq (by ring))
  -- the oscillation, by the transverse solve: the bound (5.34)
  have hOsc (m : ℕ) (hm : m + 2 ≤ N) :
      s.osc m p ≤ O * L * freq ^ hierarchyOscExponent p := by
    exact (recurrence.oscSolve m (by omega) p hp).trans
      ((mul_le_mul_of_nonneg_left (hOscSource m hm) (mul_nonneg hK₀ hL₀)).trans_eq (by dsimp [O]; ring))
  -- the divergence correction: the bound (5.36), with one more order of the oscillation
  have hC : s.completion n p ≤ (K * O) * L ^ 2 * freq ^ hierarchyCompletionExponent p := by
    refine (recurrence.complete n (by omega) p (Finset.mem_Icc.mpr ⟨by omega, hpP⟩)).trans ?_
    rw [mul_assoc (K * L)]
    have h := add_cost_mul (v := -1) hf₀ hL₀ hK₀
      (show s.osc (n + 1) p ≤ O * L ^ 1 * freq ^ hierarchyOscExponent p by
        simpa only [pow_one] using hOsc (n + 1) (by omega))
    simpa only [hierarchyCompletionExponent, sub_eq_add_neg, add_comm (-1 : ℝ)] using h
  -- `Y_p` and `Z_p`: the bound (5.41)
  have hY : s.Y n p ≤ (O + A) * L ^ 2 * freq ^ hierarchyOscExponent p := by
    have ho : s.osc n p ≤ O * L ^ 2 * freq ^ hierarchyOscExponent p := by
      apply (hOsc n (by omega)).trans
      simpa only [pow_one] using (mono_factor (i := 1) (j := 2) (e := hierarchyOscExponent p)
        hf₀.le hL hO₀ le_rfl (by decide : 1 ≤ 2))
    have hcp := (prev (p - 1) (by omega) (by omega) n (by omega)).completion
    rw [hierarchy_completion_previous (by omega : 1 ≤ p)] at hcp
    have hcp' := hcp.trans (mono_exponent hf hL₀ hA₀
      (by linarith : hierarchyOscExponent p - 1 / 3 ≤ hierarchyOscExponent p))
    exact (recurrence.Ybound n (by omega) p (Finset.mem_Icc.mpr ⟨by omega, hpP⟩)).trans
      ((add_le_add ho hcp').trans_eq (by ring))
  have hZ : s.Z n p ≤ (O + A + B) * L ^ 2 * freq ^ hierarchyOscExponent p := by
    have hb0 : s.mean n p ≤ B * freq ^ hierarchyOscExponent p := (hMean n (by omega)).trans (by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hf _) hB₀
      unfold hierarchyInductiveMeanExponent
      linarith)
    have hb := hb0.trans (by
      simpa only [pow_zero, mul_one] using (mono_factor (i := 0) (j := 2)
        (e := hierarchyOscExponent p) hf₀.le hL hB₀ le_rfl (by decide : 0 ≤ 2)))
    exact (recurrence.Zbound n (by omega) p (Finset.mem_Icc.mpr ⟨by omega, hpP⟩)).trans
      ((add_le_add hY hb).trans_eq (by ring))
  change HierarchyLevelBound s freq L (A + M + B + F + O + K * O + (O + A + B)) n p
  have hKO : 0 ≤ K * O := mul_nonneg hK₀ hO₀
  refine ⟨(hOscSource n (by omega)).trans ?_, (hMeanSrc n (by omega)).trans ?_,
    (hOsc n (by omega)).trans ?_, (hMean n (by omega)).trans ?_,
    (hMeanStrong n (by omega)).trans ?_, hC.trans ?_, hY.trans ?_, hZ.trans ?_⟩
  all_goals
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hf₀.le _)
    first
    | exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    | linarith

private theorem hierarchyStepCap_ge {P p : ℕ} {K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) :
    A ≤ hierarchyStepCap P p K A := by
  let M := hierarchyMeanCap K A ((hierarchyLevelPairs P 0 p).card : ℝ)
  let B := K * M
  let F := hierarchyOscSourceCap K A ((hierarchyLevelPairs P 0 p).card : ℝ)
    ((hierarchyLevelPairs P 1 p).card : ℝ) (A + B)
  let O := K * F
  have hM : 0 ≤ M := by dsimp [M, hierarchyMeanCap]; positivity
  have hB : 0 ≤ B := mul_nonneg hK hM
  have hF : 0 ≤ F := by dsimp [F, hierarchyOscSourceCap]; positivity
  have hO : 0 ≤ O := mul_nonneg hK hF
  have hKO : 0 ≤ K * O := mul_nonneg hK hO
  change A ≤ A + M + B + F + O + K * O + (O + A + B)
  linarith

/-- Constants for the full finite hierarchy. Their only quantitative inputs
are the derivative-order constant bound, the depth and the level.

`hierarchyLevelConstant P K p` is defined by recursion on the level: `1 + K + K²` at level zero,
and at each next level the constant `hierarchyStepCap` of one step of the induction. It is the
constant `C_{n,p}` of Theorem 5.6, with the dependence on the order contained in `K`. It does not
depend on the frequency or on the loss `L`. -/
noncomputable def hierarchyLevelConstant (P : ℕ) (K : ℝ) : ℕ → ℝ
  | 0 => 1 + K + K * K
  | p + 1 => hierarchyStepCap P (p + 1) K (hierarchyLevelConstant P K p)

/-- For `K ≥ 0` the constant of every level is at least one. -/
theorem hierarchyLevelConstant_one_le {P : ℕ} {K : ℝ} (hK : 0 ≤ K) (p : ℕ) :
    1 ≤ hierarchyLevelConstant P K p := by
  induction p with
  | zero => change 1 ≤ 1 + K + K * K; nlinarith
  | succ p ih => exact ih.trans (hierarchyStepCap_ge hK (zero_le_one.trans ih))

/-- For `K ≥ 0` the constants of the levels increase with the level. So the constant of the
depth serves for all levels. -/
theorem hierarchyLevelConstant_monotone {P : ℕ} {K : ℝ} (hK : 0 ≤ K) :
    Monotone (hierarchyLevelConstant P K) :=
  monotone_nat_of_le_succ fun p =>
    hierarchyStepCap_ge hK (zero_le_one.trans (hierarchyLevelConstant_one_le hK p))

private theorem hierarchy_seed_level_bound {s : HierarchyMeasuredLevels} {freq L K A : ℝ}
    {meanResidualLoss : Option ℝ} {P H n : ℕ}
    (recurrence : HierarchyNormRecurrence s freq L K P H meanResidualLoss)
    (hf : 1 ≤ freq) (hL : 1 ≤ L) (hK : 1 ≤ K) (hA : K ≤ A) (hA₂ : K * K ≤ A)
    (hP : 1 ≤ P) (hn : n + 1 ≤ H) :
    HierarchyLevelBound s freq L A n 1 := by
  have hf₀ := zero_lt_one.trans_le hf
  have hL₀ := zero_le_one.trans hL
  have hK₀ := zero_le_one.trans hK
  have hA₀ := hK₀.trans hA
  have hP₁ : 1 ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr ⟨le_rfl, hP⟩
  obtain ⟨hF, hM, hB, hC₀⟩ := recurrence.seedZeros n
  have hOsc : s.osc n 1 ≤ A * L * freq ^ hierarchyOscExponent 1 := by
    exact (recurrence.seed n (by omega)).trans (by gcongr)
  have hY : s.Y n 1 ≤ A * L ^ 2 * freq ^ hierarchyOscExponent 1 := by
    have h := recurrence.Ybound n (by omega) 1 hP₁
    rw [Nat.sub_self, hC₀, add_zero] at h
    exact (h.trans hOsc).trans (by
      simpa only [pow_one] using (mono_factor (i := 1) (j := 2)
        (e := hierarchyOscExponent 1) hf₀.le hL hA₀ le_rfl (by decide : 1 ≤ 2)))
  have hZ : s.Z n 1 ≤ A * L ^ 2 * freq ^ hierarchyOscExponent 1 := by
    have h := recurrence.Zbound n (by omega) 1 hP₁
    rw [hB, add_zero] at h
    exact h.trans hY
  have hC : s.completion n 1 ≤ A * L ^ 2 * freq ^ hierarchyCompletionExponent 1 := by
    refine (recurrence.complete n hn 1 hP₁).trans ?_
    rw [mul_assoc (K * L)]
    have h := add_cost_mul (v := -1) hf₀ hL₀ hK₀
      (show s.osc (n + 1) 1 ≤ K * L ^ 1 * freq ^ hierarchyOscExponent 1 by
        simpa only [pow_one] using recurrence.seed (n + 1) hn)
    apply h.trans
    change K * K * L ^ 2 * freq ^ (-1 + hierarchyOscExponent 1) ≤ _
    rw [hierarchyCompletionExponent, sub_eq_add_neg, add_comm (hierarchyOscExponent 1)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA₂ (pow_nonneg hL₀ _))
      (Real.rpow_nonneg hf₀.le _)
  refine ⟨?_, ?_, hOsc, ?_, ?_, hC, hY, hZ⟩
  · rw [hF]; positivity
  · rw [hM]; positivity
  · rw [hB]; positivity
  · rw [hB]; positivity

/-- Iterate the measured hierarchy through any retained level. Three
additional derivative orders per correction level, plus one for the seed
completion, suffice when the analytic constants are known through `H`.

Statement: let the table `s` satisfy `HierarchyNormRecurrence s freq L K P H meanResidualLoss`,
with `freq ≥ 1`, `L ≥ 1`, `K ≥ 1`, a residual constant of at most `K L^5`, and
`L^6 freq^{-1/12} ≤ 1`. Then for every level `1 ≤ p ≤ P` and every order `n` with
`n + 3(p - 1) + 1 ≤ H`, `HierarchyLevelBound s freq L (hierarchyLevelConstant P K p) n p` holds.

This is Theorem 5.6 of the paper for a table of norms: the bounds (5.34) to (5.36) at every
level, with a constant that depends on the depth, on `K` and on the level, and with fixed powers
of the loss `L`. The proof is a strong induction on the level: level one is the leading wave
with its correction, and each later level is `hierarchy_correction_level_bound_withResidualLoss`
with three orders in reserve. -/
theorem hierarchy_level_bounds_withResidualLoss {s : HierarchyMeasuredLevels} {freq L K : ℝ} {P H : ℕ}
    {meanResidualLoss : Option ℝ}
    (recurrence : HierarchyNormRecurrence s freq L K P H meanResidualLoss)
    (hf : 1 ≤ freq) (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hResidualLoss : hierarchyParentResidualConstant K meanResidualLoss ≤ K * L ^ 5)
    (hsmall : L ^ 6 * freq ^ (-1 / 12 : ℝ) ≤ 1) :
    ∀ p, 1 ≤ p → p ≤ P → ∀ n, n + 3 * (p - 1) + 1 ≤ H →
      HierarchyLevelBound s freq L (hierarchyLevelConstant P K p) n p := by
  have hK₀ := zero_le_one.trans hK
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp hpP n hn
    by_cases hp₁ : p = 1
    -- level one: the leading wave and its divergence correction
    · subst p
      have hcap : hierarchyLevelConstant P K 0 ≤ hierarchyLevelConstant P K 1 :=
        hierarchyLevelConstant_monotone hK₀ (by omega)
      have h0 : K ≤ hierarchyLevelConstant P K 0 := by
        change K ≤ 1 + K + K * K
        nlinarith
      have h0' : K * K ≤ hierarchyLevelConstant P K 0 := by
        change K * K ≤ 1 + K + K * K
        linarith
      exact hierarchy_seed_level_bound recurrence hf hL hK (h0.trans hcap) (h0'.trans hcap) hpP (by omega)
    -- a level `p ≥ 2`: the step of the induction, with the lower levels at three orders more
    · have hp₂ : 2 ≤ p := by omega
      let N := H - (3 * (p - 2) + 1)
      have hN : N ≤ H := Nat.sub_le _ _
      have hNn : n + 3 ≤ N := by omega
      let A := hierarchyLevelConstant P K (p - 1)
      have hA : 1 ≤ A := hierarchyLevelConstant_one_le hK₀ _
      have hprev (i : ℕ) (hi : 1 ≤ i) (hip : i < p) (m : ℕ) (hm : m ≤ N) :
          HierarchyLevelBound s freq L A m i :=
        (ih i hip hi (by omega) m (by omega)).mono hf hL
          (hierarchyLevelConstant_monotone hK₀ (by omega))
      have hstep := hierarchy_correction_level_bound_withResidualLoss recurrence hf hL hK hA
        hResidualLoss hsmall hN
        (Finset.mem_Icc.mpr ⟨hp₂, hpP⟩) hNn hprev
      have hindex : p - 1 + 1 = p := by omega
      have hcap : hierarchyLevelConstant P K p = hierarchyStepCap P p K A := by
        conv_lhs => rw [← hindex]
        rw [hierarchyLevelConstant, hindex]
      rw [hcap]
      exact hstep

/-- Retained level estimates for the spatial recurrence.

Statement: let the table `s` satisfy `HierarchyNormRecurrence s freq L K P H`, with `freq ≥ 1`,
`L ≥ 1`, `K ≥ 1` and `L^6 freq^{-1/12} ≤ 1`. Then for every level `1 ≤ p ≤ P` and every order `n`
with `n + 3(p - 1) + 1 ≤ H`, `HierarchyLevelBound s freq L (hierarchyLevelConstant P K p) n p`
holds. This is the form of Theorem 5.6 that the estimates of a step use: the residual of the
parent is bounded by `K freq^{-5/2}`, as in (5.10). It is the corollary of
`hierarchy_level_bounds_withResidualLoss` for a residual without loss. -/
theorem hierarchy_level_bounds {s : HierarchyMeasuredLevels} {freq L K : ℝ} {P H : ℕ}
    (recurrence : HierarchyNormRecurrence s freq L K P H)
    (hf : 1 ≤ freq) (hL : 1 ≤ L) (hK : 1 ≤ K)
    (hsmall : L ^ 6 * freq ^ (-1 / 12 : ℝ) ≤ 1) :
    ∀ p, 1 ≤ p → p ≤ P → ∀ n, n + 3 * (p - 1) + 1 ≤ H →
      HierarchyLevelBound s freq L (hierarchyLevelConstant P K p) n p :=
  hierarchy_level_bounds_withResidualLoss recurrence hf hL hK
    (le_mul_of_one_le_right (zero_le_one.trans hK) (one_le_pow₀ hL)) hsmall

section ActualSources

variable {E Q : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup Q] [Module ℝ Q]

/-- Measure the exact profiles and right-hand sides of the finite solve.
The three supplied norm functions may use different time intervals for
the weighted oscillatory profiles and the unweighted means.

For operators `A`, profiles `u`, a depth `P` and nonnegative functions `unweighted n`,
`weighted n` on the velocity profiles and `pressureWeighted n` on the pressures, the entries of
the table are: `osc n p = weighted n (V_p) + freq · pressureWeighted n (𝗽_p)`,
`mean n p = unweighted n (B_p)`, `completion n p = weighted n (C_p)`, `Y n p = weighted n (Y_p)`,
`Z n p = weighted n (Y_p) + unweighted n (B_p)`, and for `p ≠ 1` the weighted size of the
transverse source `-(H_p - ⟨H_p⟩) - ∑ (B_i·κ) ∂ₛY_j` and the unweighted size of the mean source
`-⟨H_p⟩`, minus the residual at `p = 2`; both sources are zero at `p = 1`. The induction over the
levels is applied to this table, with the norms of Appendix D
(`HierarchyTwistedProfile.actualMeasuredLevels`). -/
def HierarchyMeasuredLevels.ofProfiles (A : HierarchyOperators E Q)
    (u : HierarchyProfiles E Q) (P : ℕ) (completionSwitch parentResidual : E)
    (freq : ℝ) (hf : 0 ≤ freq) (unweighted weighted : ℕ → E → ℝ)
    (pressureWeighted : ℕ → Q → ℝ)
    (hu : ∀ n a, 0 ≤ unweighted n a) (hw : ∀ n a, 0 ≤ weighted n a)
    (hq : ∀ n a, 0 ≤ pressureWeighted n a) : HierarchyMeasuredLevels where
  oscSource n p :=
    let H := A.sourceBeforeMean u P completionSwitch p
    if p = 1 then 0 else weighted n (-(H - A.average H) -
      hierarchyAdvectionAtLevel P 1 p (A.meanPhaseProduct u))
  meanSource n p :=
    let H := A.sourceBeforeMean u P completionSwitch p
    if p = 1 then 0 else unweighted n (-A.average H - (if p = 2 then parentResidual else 0))
  osc n p := weighted n (u.V p) + freq * pressureWeighted n (u.p p)
  mean n p := unweighted n (u.B p)
  completion n p := weighted n (u.C p)
  Y n p := weighted n (u.Y p)
  Z n p := weighted n (u.Y p) + unweighted n (u.B p)
  nonneg n p := by
    refine ⟨?_, ?_, add_nonneg (hw _ _) (mul_nonneg hf (hq _ _)),
      hu _ _, hw _ _, hw _ _, add_nonneg (hw _ _) (hu _ _)⟩
    · split <;> first | exact le_rfl | exact hw _ _
    · split <;> first | exact le_rfl | exact hu _ _

end ActualSources

end TorusEuler
