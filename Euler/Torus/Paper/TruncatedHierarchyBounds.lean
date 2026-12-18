/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperTruncatedHierarchyBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.ParentResidualEstimates
public import Euler.Torus.Hierarchy.NormalizedTransverseBudget
public import Euler.Torus.Hierarchy.PhysicalMeanBounds
public import Euler.Torus.Hierarchy.SelectedDepthTail
public import Euler.Torus.Hierarchy.SelectedRecurrence
public import Euler.Torus.Hierarchy.StageCoefficientCaps
public import Euler.Torus.Hierarchy.TwistedCoefficientNorms
public import Euler.Torus.Induction.ParentVelocityEstimates

/-!
# The hypotheses of Subsection 5.1 as a record, and the recurrence of the norms over any parent

## Motivation

Which estimates carry the induction of Theorem 5.6, and do they hold over every parent?
Theorem 5.6 of the paper is proved by induction on the level of the expansion, and the
induction rests on a handful of estimates that hold for every parent with the standing
hypotheses of Subsection 5.1: the mean inverse (5.12), the transverse inverse (5.21), the size
of the leading wave (5.22), the divergence correction and its linear term (5.31) and (5.32), the
advection estimates (5.39), and the bound (5.10) for the residual of the parent. This module
collects the standing hypotheses in one record and proves, for every parent with them and
every expansion over it whose level one has its bound, that the norms of the levels satisfy
the recurrence from which the induction runs, and that the remainder `R_P` has the bound (5.38).
It is the analytic input of the paper-facing form of Theorem 5.6.

## The idea

Fix a finite order `H`. Each of the estimates above holds at every order `r ≤ H` with a constant
that depends on `r` and a power of `D` that does not: a derivative that falls on a coefficient is
paid for by the radius `ℓ = D⁻ᵃ` of the envelope. Let `K_H` be one plus the sum of these constants
over `r ≤ H`, and let `L = D^(2a + b₀)` dominate all the powers of `D`. Then the norms of the levels
obey a recurrence with the single constant `K_H L`: the source of the mean at level `p` is bounded
by products of norms at lower levels at one order more, plus the residual of the parent at
`p = 2`; the mean by its source at one order more; the oscillatory source by the linear term,
the products and, with the factor `λ^(3/2)`, the advections of the phase; the oscillation by its
source; the divergence correction by `λ⁻¹` times the oscillation at one order more. The
induction over the levels turns this into the bounds of the theorem, and the remainder is
estimated like one more level. Because a level uses three more orders than the one before,
bounds at the order `n` for a depth `P` need the recurrence up to `H ≥ n + 1 + 3P`.

## Main results

* **definition** `TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent`: the hypotheses
  of Subsection 5.1 for a parent `U` with flow `X`, pressure `p` and numbers `D`, `λ`: `T ≤ 1`,
  `D ≥ 2`, `λ ≥ 1`; `U` smooth and periodic; `|D_aX|`, `|(D_aX)⁻¹|`, `|∇U| ≤ D`, which is (5.1);
  frequencies at most `2D` for `U` and `4D` for its residual; and `|R_U| ≤ λ^(-5/2)`, which is
  (5.6). The inequality (5.2) is contained in the coefficient record of the parent.
* **family**
  `TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_velocityJetBounds`: there
  is a table `V` such that every such parent has `|DʲU| ≤ V n · Dʲ` for `1 ≤ j ≤ n`.
* **family**
  `TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_profileBounds_at_order`:
  there are `a₀ ≥ 30`, `b₀ ≥ 32` and, for every table `seedCost`, constants `K H ≥ 1` such that for
  every such parent, `a ≥ a₀`, order `H`, depth `P ≥ 2`, central wave with (5.5) and `γ ≤ 1`, and
  every expansion of depth `P` whose level one vanishes before `t₀` and outside the envelope and
  satisfies `‖V_1‖_[r],γ + λ ‖𝗽_1‖_[r],γ ≤ seedCost r · D²⁰ λ^(-5/4)` for `r ≤ H`: if
  `L⁶ λ^(-1/12) ≤ 1` with `L = D^(2a + b₀)`, then the norms of the levels satisfy the recurrence
  with the constants `K H` and `L` up to the order `H`, and for every `n` with `n + 1 + 3P ≤ H`,
  `‖R_P‖_[n] ≤ c λ^(-5/4 - 2P/3)` with a constant `c` that depends on `K H` and `P` only.

## Relations

The six inputs are `TorusEuler.HierarchyTwistedProfile.exists_physicalTransverseSolveBudget`
(`Euler.Torus.Hierarchy.TransverseBudgets`),
`TorusEuler.HierarchyTwistedProfile.exists_physicalSolvers_meanSeminormBound`
(`Euler.Torus.Hierarchy.PhysicalMeanBounds`), `TorusEuler.exists_parentResidualLabelJetBounds`
(`Euler.Torus.Flow.ParentResidualEstimates`), `TorusEuler.exists_parent_coefficientJetBounds`
(`Euler.Torus.Flow.ParentCoframeEstimates`),
`TorusEuler.HierarchyTwistedProfile.exists_transportedWaveRelayCoefficientBudget`
(`Euler.Torus.Hierarchy.TwistedRelayCoefficientBudget`) and
`TorusEuler.exists_parentVelocityJetBounds` (`Euler.Torus.Induction.ParentVelocityEstimates`).
The recurrence is assembled by
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.selectedNormRecurrence`
(`Euler.Torus.Hierarchy.SelectedRecurrence`), and the remainder by
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.unweightedSeminorm_remainder_le`
(`Euler.Torus.Hierarchy.SelectedDepthTail`) with the level bounds of
`TorusEuler.hierarchy_level_bounds` (`Euler.Torus.Hierarchy.LevelBounds`).
`Euler.Torus.Paper.HierarchyDepthGeneral` derives Theorem 5.6 from `exists_profileBounds_at_order`.
The record is the hypothesis of the paper-facing theorems of this folder for Section 5, and
`Euler.Torus.Paper.PhysicalParentInputs` builds it from a velocity. Neither main theorem uses
this module: the induction proves the same recurrence for its own stages.

## What stays open

The bound for level one, its support, the two conditions (5.5) and `γ ≤ 1` are hypotheses of
`exists_profileBounds_at_order`. The constants `K H` are sums of the constants of the six inputs
and are not computed; they grow with the order budget `H`. The condition
`L⁶ λ^(-1/12) ≤ 1` has `L = D^(2a + b₀)`, where the paper writes `D^C` with an absolute exponent.
The Poisson equation for the pressure of the parent is not among the hypotheses of the record.
-/

@[expose] public section

open Set UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {U : Velocity} {X : ℝ → Velocity} {p : Pressure} {T : ℝ} {k : Vec3} {hT : 0 < T}

local notation "I" => Icc 0 T
local notation "Labels" => UnitAddTorus (Fin 3)

/-- The band, flow, and residual hypotheses in §5.1 for the hierarchy of a
physical truncated parent. The parent geometry has already incorporated
the momentum-Hessian hypothesis.

For a parent `U` with flow `X`, coefficient record `d`, pressure `p` and numbers `D`, `freq`, the
record holds: `T ≤ 1`, `D ≥ 2`, `freq ≥ 1`; `X` is the label flow of `U`; `U` is smooth on
`[0, T] × ℝ³` and periodic; `|D_aX| ≤ D`, `|(D_aX)⁻¹| ≤ D` and `|∇U| ≤ D`, which is (5.1); the
bounds of the coefficient record are at most `D`; continuous fields on the torus that represent
`U(t)` and the residual `R = ∂ₜU + (U·∇)U + ∇p`; `U(t)` has Fourier modes of size at most `2D`
only and `R(t)` of size at most `4D` only; and `|R| ≤ freq^(-5/2)`, which is (5.6). The
inequality `D²p - ∇R ≤ Id` of (5.2) is not a field: it enters through `d`, in the form
`H# ≤ Id`. -/
structure TruncatedHierarchyParent (d : ParentGeometry hT U X k) (p : Pressure) (D freq : ℝ) where
  time_le_one : T ≤ 1
  scale_ge_two : 2 ≤ D
  frequency_ge_one : 1 ≤ freq
  flow : IsLabelFlowOn U X I
  velocity_smooth : ContDiffOn ℝ ∞ (Function.uncurry U) (I ×ˢ (univ : Set Vec3))
  velocity_periodic : ∀ t ∈ I, SpatiallyPeriodic (U t)
  deformation_le : ∀ t ∈ I, ∀ x, ‖fderiv ℝ (X 0 t) x‖ ≤ D
  inverse_deformation_le : ∀ t ∈ I, ∀ x, ‖fderiv ℝ (X t 0) (X 0 t x)‖ ≤ D
  velocity_gradient_le : ∀ t ∈ I, ∀ x, ‖fderiv ℝ (U t) x‖ ≤ D
  mean_inverse_le : d.mean.inverse_bound ≤ D
  mean_strain_le : d.mean.strain_bound ≤ D
  torusVelocity : ℝ → C(Labels, Vec3)
  torusResidual : ℝ → C(Labels, Vec3)
  velocity_lift : ∀ t ∈ I, (fun x => torusVelocity t (toUnitTorus x)) = U t
  residual_lift : ∀ t ∈ I, ∀ x, torusResidual t (toUnitTorus x) = momentumResidual I U p t x
  velocity_band : ∀ t ∈ I, RealTorusFourierBand (2 * D) (torusVelocity t)
  residual_band : ∀ t ∈ I, RealTorusFourierBand (4 * D) (torusResidual t)
  residual_size : ∀ t ∈ I, ‖torusResidual t‖ ≤ freq ^ (-5 / 2 : ℝ)

namespace TruncatedHierarchyParent

open PhysicalApproximationData

/-- The parent's finite Fourier band controls all velocity jets at the
Bernstein scale, with constants independent of the parent.

Statement: there is a table `V ≥ 0` such that for every parent with the hypotheses of
Subsection 5.1 and the number `D`, `|DʲU(t)| ≤ V n · Dʲ` for `1 ≤ j ≤ n` on `[0, T]`. This is
Bernstein's inequality (B.1) for a field with frequencies at most `2D` and gradient at most `D`;
the coefficient estimates of this folder take the derivatives of the parent in this form. -/
theorem exists_velocityJetBounds :
    ∃ V : ℕ → ℝ, (∀ n, 0 ≤ V n) ∧
      ∀ {U : Velocity} {X : ℝ → Velocity} {p : Pressure} {T D freq : ℝ}
        {hT : 0 < T} {k : Vec3} {d : ParentGeometry hT U X k},
        TruncatedHierarchyParent d p D freq →
        ∀ n j, 1 ≤ j → j ≤ n → ∀ t ∈ Icc 0 T, ∀ x,
          ‖iteratedFDeriv ℝ j (U t) x‖ ≤ V n * D ^ j := by
  obtain ⟨V, hV, hVelocity⟩ := exists_parentVelocityJetBounds
  refine ⟨V, hV, ?_⟩
  intro U X p T D freq hT k d data n j hj hjn t ht x
  have hD := one_le_two.trans data.scale_ge_two
  have hD₀ := zero_le_one.trans hD
  rw [← data.velocity_lift t ht]
  apply hVelocity (data.torusVelocity t) hD ?_ ?_ n j hj hjn x
  · intro q hq
    apply data.velocity_band t ht q
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) hD₀).trans_lt hq
  · intro x
    rw [data.velocity_lift t ht]
    exact data.velocity_gradient_le t ht x

open InductiveEulerStage in
/-- The two advection costs of the recurrence from one coefficient cost. Let `D ≥ 1`,
`freq ≥ 0`, `a + 1 ≤ b`, `2 ≤ b`, `C j ≥ 0`, `stageSourceCoefficientCost C m ≤ K` and `X ≥ 0`.
The slow advection cost, twice three times the square of the product constant times
`stageCoefficientOrderConstant C m * D ^ (a + 1)`, is at most `K * D ^ b`; and if `X` is at most
`stageCoefficientOrderConstant C m * D ^ 2 * freq ^ (3/2)`, the fast advection cost, twice the
square of the product constant times `X`, is at most `K * D ^ b * freq ^ (3/2)`. The last two
parts are the same bounds without the factor `2`. -/
private theorem advectionCosts_le {D freq K X : ℝ} {C : ℕ → ℝ} {a b m : ℕ} (hD : 1 ≤ D)
    (hfreq : 0 ≤ freq) (hab : a + 1 ≤ b) (hb : 2 ≤ b) (hC : ∀ j, 0 ≤ C j)
    (hK : stageSourceCoefficientCost C m ≤ K) (hX₀ : 0 ≤ X)
    (hX : X ≤ stageCoefficientOrderConstant C m * D ^ (2 : ℕ) * freq ^ (3 / 2 : ℝ)) :
    2 * (3 * hierarchyQuadraticConstant (Fin 4) m ^ 2 *
      (stageCoefficientOrderConstant C m * D ^ (a + 1))) ≤ K * D ^ b ∧
    (2 * hierarchyQuadraticConstant (Fin 4) m ^ 2) * X ≤ K * D ^ b * freq ^ (3 / 2 : ℝ) ∧
    3 * hierarchyQuadraticConstant (Fin 4) m ^ 2 *
      (stageCoefficientOrderConstant C m * D ^ (a + 1)) ≤ K * D ^ b ∧
    hierarchyQuadraticConstant (Fin 4) m ^ 2 * X ≤ K * D ^ b * freq ^ (3 / 2 : ℝ) := by
  let Q := hierarchyQuadraticConstant (Fin 4) m
  have hJ := stageCoefficientOrderConstant_nonneg C hC m
  suffices h : 2 * (3 * Q ^ 2 * (stageCoefficientOrderConstant C m * D ^ (a + 1))) ≤ K * D ^ b ∧
      (2 * Q ^ 2) * X ≤ K * D ^ b * freq ^ (3 / 2 : ℝ) by
    refine ⟨h.1, h.2, (le_mul_of_one_le_left (by positivity) one_le_two).trans h.1,
      (le_mul_of_one_le_left (mul_nonneg (sq_nonneg Q) hX₀) one_le_two).trans ?_⟩
    simpa only [mul_assoc] using h.2
  have hA : 2 * Q ^ 2 * stageCoefficientOrderConstant C m ≤ K :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 6 by norm_num) (sq_nonneg Q)) hJ).trans hK
  constructor
  · calc
      _ = stageSourceCoefficientCost C m * D ^ (a + 1) := by
        dsimp [stageSourceCoefficientCost]; ring
      _ ≤ _ := ordered_power hD (stageSourceCoefficientCost_nonneg C hC m) hK hab
  · calc
      _ ≤ (2 * Q ^ 2) * (stageCoefficientOrderConstant C m * D ^ (2 : ℕ) * freq ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
      _ = (2 * Q ^ 2 * stageCoefficientOrderConstant C m) * D ^ (2 : ℕ) * freq ^ (3 / 2 : ℝ) := by
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (ordered_power hD (by positivity) hA hb)
        (Real.rpow_nonneg hfreq _)

/-- A relay coefficient squared: if `c * (2 * B) ^ 2 ≤ K` with `0 ≤ c * (2 * B) ^ 2`, `D ≥ 1` and
`(15 + a) * 2 ≤ b`, then `c * (2 * B * D ^ (15 + a)) ^ 2 ≤ K * D ^ b`. -/
private theorem relayCost_sq_le {D c B K : ℝ} {a b : ℕ} (hD : 1 ≤ D) (hc : 0 ≤ c * (2 * B) ^ 2)
    (hK : c * (2 * B) ^ 2 ≤ K) (hb : (15 + a) * 2 ≤ b) :
    c * (2 * B * D ^ (15 + a)) ^ 2 ≤ K * D ^ b := by
  calc
    _ = c * (2 * B) ^ 2 * D ^ ((15 + a) * 2) := by rw [mul_pow (2 * B), ← pow_mul]; ring
    _ ≤ _ := ordered_power hD hc hK hb

open InductiveEulerStage in
/-- The row `i` of a coframe profile `G` divided by `ℓ`, for `ℓ⁻¹ = D ^ a` with `ℓ * D ^ 7 ≤ 1`:
if the label jets of `G` of order `j` are at most `C j * D ^ (7 j + 1)`, its norm of order `r` is
at most `stageCoefficientOrderConstant C r * D ^ (a + 1)`. -/
private theorem scaledCoframeRow_le_of_jets {T : ℝ} {k : Vec3} (hT : 0 < T)
    (G : HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3))
    (hphase : HierarchyPeriodicProfile.PhaseIndependent G.val.val) {ℓ h D : ℝ} {a : ℕ}
    {C : ℕ → ℝ} (hℓ : ℓ⁻¹ = D ^ a) (hℓ₀ : 0 ≤ ℓ) (hD : 0 ≤ D) (hscale : ℓ * D ^ 7 ≤ 1)
    (hC : ∀ j, 0 ≤ C j)
    (hjets : ∀ t ∈ Icc 0 T, ∀ j x,
      ‖iteratedFDeriv ℝ j (fun b => G.val.val.val (t, b, 0)) x‖ ≤ C j * D ^ (7 * j + 1))
    (r : ℕ) (i : Fin 3) :
    unweightedSeminorm False ℓ h r hT (scaledCoframeRowProfile ℓ G i) ≤
      stageCoefficientOrderConstant C r * D ^ (a + 1) := by
  refine (unweightedSeminorm_scaledCoframeRowProfile_le_of_parent_power_bound
    (n := r) (h := h) (D := D) (L := 1) (q := 7) (p := 1) (C := C) hT G hphase hℓ₀ hD zero_le_one
    hscale (fun j _ => hC j) ?_ i).trans_eq ?_
  · intro t ht j _ x
    simpa only [mul_one] using hjets t ht j x
  · rw [hℓ, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hD _), mul_one, pow_one,
      stageCoefficientOrderConstant, pow_succ]
    ring

/-- The residual of the parent in labels, (5.10): if the residual of the parent, read in labels
through the torus field of `data`, is smooth with label jets of order `j` at most
`J j * A * D ^ (6 j)`, and `ℓ * D ^ 6 ≤ 1`, then its norm of order `r` is at most the number of
words of order `r` times `(∑ j ≤ r, J j) * A`. -/
private theorem parentResidual_seminorm_le {d : ParentGeometry hT U X k} {D freq ℓ h A : ℝ}
    {depth : ℕ} (data : TruncatedHierarchyParent d p D freq)
    (cfg : PhysicalApproximationData d p depth) {J : ℕ → ℝ} (hJ : ∀ j, 0 ≤ J j) (hℓ : 0 ≤ ℓ)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hscale : ℓ * D ^ 6 ≤ 1)
    (hRaw : ∀ t ∈ Icc 0 T,
      ContDiff ℝ ∞ (fun a => data.torusResidual t (toUnitTorus (X 0 t a))) ∧
      ∀ m : ℕ, ∀ a : Vec3,
        ‖iteratedFDeriv ℝ m (fun b => data.torusResidual t (toUnitTorus (X 0 t b))) a‖ ≤
          J m * A * D ^ (6 * m)) (r : ℕ) :
    unweightedSeminorm False ℓ h r hT cfg.parentResidual ≤
      (hierarchyAdmissibleWords (Fin 4) r).card * ((∑ j ∈ Finset.range (r + 1), J j) * A) := by
  let R (t : Icc (0 : ℝ) T) (a : Vec3) := data.torusResidual t (toUnitTorus (X 0 t a))
  have hval (t : Icc (0 : ℝ) T) (x : Vec3 × ℝ) :
      cfg.parentResidual.val.val.val (t,x) = R t x.1 :=
    (cfg.parentResidual_value (t,x) ⟨t.property, mem_univ _⟩).trans
      (data.residual_lift t t.property (X 0 t x.1)).symm
  have hcap := HierarchyRelayCoefficientJets.of_parent_power_bound (h := h) (q := 6) (n := r)
    (c := R) hℓ hD hA hscale (fun t => (hRaw t t.property).1)
    (fun j _ => hJ j) (fun t j _ x => (hRaw t t.property).2 j x)
  exact unweightedSeminorm_le_of_labelCoefficientJets hT ℓ h r cfg.parentResidual R hval hcap

set_option maxHeartbeats 10000000 in
/-- The actual selected hierarchy has its measured recurrence and the
all-order tail for the physical assumptions of §5.1. The analytic costs
are chosen independently of the particular truncated parent and depth.

Statement. There are exponents `a₀ ≥ 30`, `b₀ ≥ 32` and, for every table `seedCost ≥ 0`, constants
`K H ≥ 1` with the following property. Let `data` be the hypotheses of Subsection 5.1 for a
parent with the numbers `D`, `freq`; let `a ≥ a₀`, `H` an order, `depth ≥ 2`, `0 ≤ t₀ < T`,
`ℓ = D⁻ᵃ`, `h = freq^(-1/2)`, `L = D^(2a + b₀)` and `γ(t) = freq^(3/4) |center t|`. Let `cfg` be an
expansion of depth `depth` with the normalizations of its level one (`LeadingRelayData`) whose
level one vanishes before `t₀` and outside the support of the envelope of radius `ℓ`. Assume
`|κ(t₀, 0)| = freq`, the two conditions (5.5) for `center` with `D`, `γ` continuous and positive
with `γ ≤ 1` on `[t₀, T]`, the bound
`‖V_1‖_[r],γ + freq ‖𝗽_1‖_[r],γ ≤ seedCost r · D²⁰ freq^(-5/4)` for all `r ≤ H`, and
`L⁶ freq^(-1/12) ≤ 1`. Then the table of the norms of the levels of `cfg` satisfies the recurrence
`HierarchyNormRecurrence` with the constants `freq`, `L`, `K H` at the depth `depth` up to the
order `H`; and for every `n` with `n + 1 + 3·depth ≤ H` the remainder satisfies
`‖R_P‖_[n] ≤ 2 K H (C + 1)² (1 + N₀ + 2N₁) freq^(-5/4 - 2·depth/3)`, where `C` is the level constant
of the depth and `N₀`, `N₁` count the products of the remainder.

Use. `exists_paper_hierarchy_depth` obtains Theorem 5.6 from this theorem by the induction over
the levels.

Proof. Six working theorems give, at each order, the constants of the transverse solve, of the
mean solve, of the residual of the parent, of the coefficients of the advections, of the
divergence correction and of its linear term. `K H` is one plus their sum over the orders up to
`H`, and every power of `D` that occurs is at most `L`. With these the clauses of the recurrence
are verified one by one, and the remainder is bounded from the level bounds at the order
`n + 1`. -/
theorem exists_profileBounds_at_order :
    ∃ a₀ b₀ : ℕ, 30 ≤ a₀ ∧ 32 ≤ b₀ ∧
      ∀ seedCost : ℕ → ℝ, (∀ m, 0 ≤ seedCost m) →
      ∃ K : ℕ → ℝ, (∀ H, 1 ≤ K H) ∧
        ∀ {U : Velocity} {X : ℝ → Velocity} {p : Pressure} {T t₀ D freq : ℝ}
          {hT : 0 < T} {k : Vec3} {center : ℝ → Vec3} {d : ParentGeometry hT U X k},
          (data : TruncatedHierarchyParent d p D freq) →
          ∀ (a : ℕ), a₀ ≤ a → ∀ (H : ℕ) {depth : ℕ}, 2 ≤ depth →
          ∀ (cfg : PhysicalApproximationData d p depth) (_lead : LeadingRelayData cfg)
            (ht₀ : 0 ≤ t₀) (htT : t₀ < T),
          let ℓ := (D ^ a)⁻¹;
          let h := freq ^ (-1 / 2 : ℝ);
          let L := D ^ (2 * a + b₀);
          let γ (t : ℝ) := freq ^ (3 / 4 : ℝ) * ‖center t‖;
          ‖labelWaveVector X 0 0 k t₀‖ = freq →
          LocalizedAmplitude.CenterWaveOn (fun t => fderiv ℝ (U t) (X 0 t 0))
            (fun t => labelWaveVector X 0 0 k t) center t₀ T D →
          cfg.leading.Inactive t₀ (tsupport (periodizeCentered (radialEnvelope ℓ))) →
          ∀ (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t),
          (∀ t ∈ Icc t₀ T, γ t ≤ 1) →
          (∀ r ≤ H,
            amplitudeSeminorm False ℓ h r hT ht₀ htT.le γ hγ hpos cfg.leading.output.V +
              freq * amplitudeSeminorm False ℓ h r hT ht₀ htT.le γ hγ hpos cfg.leading.output.p ≤
            seedCost r * D ^ (20 : ℕ) * freq ^ hierarchyOscExponent 1) →
          L ^ 6 * freq ^ (-1 / 12 : ℝ) ≤ 1 →
          let s := actualMeasuredLevels cfg.operators cfg.profiles depth cfg.leading.completionSwitch
            cfg.parentResidual freq (zero_le_one.trans data.frequency_ge_one)
            ℓ h hT ht₀ htT.le γ hγ hpos;
          let C := hierarchyLevelConstant depth (K H) depth;
          HierarchyNormRecurrence s freq L (K H) depth H ∧
            ∀ n : ℕ, n + 1 + 3 * depth ≤ H →
              unweightedSeminorm False ℓ h n hT (cfg.operators.remainder cfg.profiles depth) ≤
                2 * K H * (C + 1) ^ 2 *
                  (1 + ((hierarchyTailPairs depth 0).card : ℝ) + 2 * ((hierarchyTailPairs depth 1).card : ℝ)) *
                    freq ^ hierarchyOscExponent (depth + 1) := by
  -- the six inputs: derivatives of the parent, transverse solve, mean solve, residual of the
  -- parent in labels, coefficients of the parent, coefficients of the divergence correction
  obtain ⟨V, hV, hVelocity⟩ := exists_velocityJetBounds
  obtain ⟨aT, CT, haT, hCT, hTrans⟩ := exists_physicalTransverseSolveBudget V hV
  obtain ⟨pM, aM, CM, hCM, hMean⟩ := exists_physicalSolvers_meanSeminormBound V hV
  obtain ⟨JR, hJR, hResidual⟩ := exists_parentResidualLabelJetBounds V hV
  obtain ⟨CC, hCC, hCaps⟩ := exists_parent_coefficientJetBounds V hV
  obtain ⟨CL, hCL, hRelay⟩ := exists_transportedWaveRelayCoefficientBudget V hV
  -- the thresholds for the radius exponent and for the power of the parent bound
  let a₀ := max aT aM
  let b₀ := pM + 32
  refine ⟨a₀, b₀, haT.trans (le_max_left _ _), by dsimp [b₀]; omega, ?_⟩
  intro seedCost hSeedCost
  -- the cost of one order, and `K H`: one plus the sum of the costs of the orders up to `H`
  let CR (r : ℕ) := (hierarchyAdmissibleWords (Fin 4) r).card * ∑ j ∈ Finset.range (r + 1), JR j
  let rowCost (r : ℕ) := InductiveEulerStage.stageCoefficientOrderConstant CC r
  let advCost (r : ℕ) := InductiveEulerStage.stageSourceCoefficientCost CC r
  let completionCost (r : ℕ) := completionOrderConstant r * (2 * CL r) ^ 2
  let relayCost (r : ℕ) := waveRelayOrderConstant r * (2 * CL r) ^ 2
  let orderCost (r : ℕ) := CT r + CM r + CR r + advCost r + completionCost r + relayCost r + seedCost r
  let K (H : ℕ) := 1 + ∑ r ∈ Finset.range (H + 1), orderCost r
  have hCR (r : ℕ) : 0 ≤ CR r :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => hJR j)
  have hCompletionCost (r : ℕ) : 0 ≤ completionCost r := by
    dsimp [completionCost, completionOrderConstant]; positivity
  have hRelayCost (r : ℕ) : 0 ≤ relayCost r := by
    dsimp [relayCost, waveRelayOrderConstant]; positivity
  have hOrderCost (r : ℕ) : 0 ≤ orderCost r :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (hCT r) (hCM r)
      ) (hCR r)) (InductiveEulerStage.stageSourceCoefficientCost_nonneg CC hCC r)) (hCompletionCost r))
      (hRelayCost r)) (hSeedCost r)
  have hK (H : ℕ) : 1 ≤ K H := le_add_of_nonneg_right (Finset.sum_nonneg fun r _ => hOrderCost r)
  refine ⟨K, hK, ?_⟩
  intro U X p T t₀ D freq hT k center d data a ha H depth hDepth cfg lead ht₀ htT
    ℓ h L γ hCarrier hCenter inactive hγ hpos hγle hSeed hsmall s C
  have hD := data.scale_ge_two
  have hD₁ : 1 ≤ D := one_le_two.trans hD
  have hDpos : 0 < D := zero_lt_one.trans_le hD₁
  have hL : 1 ≤ L := one_le_pow₀ hD₁
  have hf := data.frequency_ge_one
  have hfpos := zero_lt_one.trans_le hf
  have hℓ : 0 < ℓ := inv_pos.mpr (pow_pos hDpos _)
  have hh : 0 < h := Real.rpow_pos_of_pos hfpos _
  have ht₀T : t₀ ∈ Icc 0 T := ⟨ht₀, htT.le⟩
  have haT' : aT ≤ a := (le_max_left _ _).trans ha
  have haM' : aM ≤ a := (le_max_right _ _).trans ha
  have ha₃₀ : 30 ≤ a := haT.trans haT'
  have hRadius : ℓ ≤ (D ^ aT)⁻¹ := inv_anti₀ (pow_pos hDpos _) (pow_le_pow_right₀ hD₁ haT')
  have hScale {j : ℕ} (hj : j ≤ a) : ℓ * D ^ j ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD₁ hj) hℓ.le).trans
      (inv_mul_cancel₀ (pow_ne_zero _ hDpos.ne')).le
  have hSquareExp : (15 + a) * 2 ≤ 2 * a + b₀ := by dsimp only [b₀]; omega
  have hOscExp : 20 ≤ 2 * a + b₀ := by dsimp only [b₀]; omega
  have hH (r : ℕ) (hr : r ≤ H) :
      CT r ≤ K H ∧ CM r ≤ K H ∧ CR r ≤ K H ∧ advCost r ≤ K H ∧
        completionCost r ≤ K H ∧ relayCost r ≤ K H ∧ seedCost r ≤ K H := by
    have ht : orderCost r ≤ K H :=
      (Finset.single_le_sum (fun i _ => hOrderCost i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))).trans
        (le_add_of_nonneg_left zero_le_one)
    have := hCT r; have := hCM r; have := hCR r; have := hCompletionCost r; have := hRelayCost r
    have := InductiveEulerStage.stageSourceCoefficientCost_nonneg CC hCC r; have := hSeedCost r
    dsimp only [orderCost, advCost] at ht ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hVel := hVelocity data
  have hG (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec3) :
      d.inverse.val.val.val (t,x,0) = fderiv ℝ (X t 0) (X 0 t x) :=
    d.inverse_value (t,x,0) ⟨ht, mem_univ _⟩
  have hκ (t : ℝ) (ht : t ∈ Icc 0 T) (x : Vec3) :
      d.covector.val.val.val (t,x,0) = labelWaveVector X 0 x k t :=
    d.covector_value (t,x,0) ⟨ht, mem_univ _⟩
  have hJets := hCaps hT data.time_le_one hD₁ data.flow data.velocity_smooth data.velocity_periodic
    data.deformation_le data.inverse_deformation_le hVel k hfpos ht₀T hCarrier
  let rowCap (r : ℕ) := rowCost r * D ^ (a + 1)
  let relayCap (r : ℕ) := 2 * CL r * D ^ (15 + a)
  -- the coefficient of a label derivative in an advection: the rows of `(D_aX)⁻¹` over `ℓ`
  have hRow (r : ℕ) (i : Fin 3) :=
    scaledCoframeRow_le_of_jets (h := h) hT d.inverse d.mean.inverse_independent (inv_inv _) hℓ.le
      hDpos.le (hScale (by omega : 7 ≤ a)) hCC
      (fun t ht j x => by simpa only [hG t ht] using (hJets j t ht x).2.1) r i
  -- the coefficient of a phase derivative in an advection: `κ / h`, of size `D² λ^(3/2)`
  have hSource (r : ℕ) (hr : r ≤ H) :=
    advectionCosts_le (a := a) (b := 2 * a + b₀) (m := r) hD₁ hfpos.le (by omega) (by omega) hCC
      (hH r hr).2.2.2.1 (apply_nonneg _ _)
      (unweightedSeminorm_scaledPhaseCoefficient_le_of_normalizedJets hT d.covector
        d.oscillation.covector_independent hℓ.le hDpos.le (hScale (by omega : 7 ≤ a)) hfpos rfl
        r CC (fun j _ => hCC j) fun j _ t ht x => by
          simpa only [hκ t ht] using (hJets j t ht x).2.2.2.2.1)
  have hWidth : ‖ℓ⁻¹‖ ≤ D ^ a := (Real.norm_of_nonneg (inv_nonneg.2 hℓ.le)).trans_le (inv_inv _).le
  -- the coefficients of the divergence correction and of its linear term, (5.31) and (5.32)
  have hCoefficient (r : ℕ) :=
    (hRelay hT data.time_le_one hD₁ data.flow data.velocity_smooth data.velocity_periodic
      data.deformation_le data.inverse_deformation_le hVel hfpos ht₀T hCarrier
      d.inverse d.strain d.covector hG
      (fun t ht x => d.strain_value (t,x,0) ⟨ht, mem_univ _⟩) hκ
      (Icc_subset_Icc_left ht₀) (h := h) hℓ.le (hScale (by omega : 16 ≤ a)) r).absorb_inverse_width
        hD₁ (hCL r) hWidth
  have hComplete (r : ℕ) (hr : r ≤ H) : completionOrderConstant r * relayCap r ^ 2 ≤ K H * L :=
    relayCost_sq_le hD₁ (hCompletionCost r) (hH r hr).2.2.2.2.1 hSquareExp
  have hRelayCap (r : ℕ) (hr : r ≤ H) : waveRelayOrderConstant r * relayCap r ^ 2 ≤ K H * L :=
    relayCost_sq_le hD₁ (hRelayCost r) (hH r hr).2.2.2.2.2.1 hSquareExp
  -- the residual of the parent in labels, (5.10)
  have hA : 0 ≤ freq ^ (-5 / 2 : ℝ) := Real.rpow_nonneg hfpos.le _
  have hRaw := hResidual hT data.time_le_one hD₁ hA data.flow data.velocity_smooth
    data.velocity_periodic data.deformation_le data.inverse_deformation_le
    (fun n _ j hj => hVel n j (by omega)) data.torusResidual data.residual_size data.residual_band
  have hRes (r : ℕ) (hr : r ≤ H) :
      unweightedSeminorm False ℓ h r hT cfg.parentResidual ≤ K H * freq ^ hierarchyMeanExponent 2 :=
    (parentResidual_seminorm_le data cfg hJR hℓ.le hDpos.le hA (hScale (by omega : 6 ≤ a)) hRaw
      r).trans (by
        rw [show hierarchyMeanExponent 2 = -5 / 2 by norm_num [hierarchyMeanExponent], ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hH r hr).2.2.1 hA)
  -- level one, (5.22), with the constants of the recurrence
  have hSeed' (r : ℕ) (hr : r ≤ H) :
      amplitudeSeminorm False ℓ h r hT ht₀ htT.le γ hγ hpos cfg.leading.output.V +
        freq * amplitudeSeminorm False ℓ h r hT ht₀ htT.le γ hγ hpos cfg.leading.output.p ≤
      K H * L * freq ^ hierarchyOscExponent 1 :=
    (hSeed r hr).trans (mul_le_mul_of_nonneg_right
      (ordered_power hD₁ (hSeedCost r) (hH r hr).2.2.2.2.2.2 hOscExp)
      (Real.rpow_nonneg hfpos.le _))
  -- the mean solve, (5.12): one order more on the source
  have hSolveMean (r : ℕ) (hr : r ≤ H) (F : HierarchyTwistedProfile T k Vec3)
      (hF : cfg.operators.average F = F) :
      unweightedSeminorm False ℓ h r hT (cfg.solvers.solveMean F hF).val.B ≤
        K H * L * unweightedSeminorm False ℓ h (r + 1) hT F := by
    refine (hMean hT cfg.time_le_one hD data.flow data.velocity_smooth data.velocity_periodic
      data.deformation_le data.inverse_deformation_le hVel d.inverse d.strain d.covector d.mean
      data.mean_inverse_le data.mean_strain_le (fun _ ht x => d.deformation_value _ ht x)
      (fun t ht x => (d.mean.strain_value (t,x,0) ⟨ht,mem_univ _⟩).symm.trans
        (d.strain_value (t,x,0) ⟨ht,mem_univ _⟩)) d.oscillation a haM' h r F hF).trans ?_
    exact mul_le_mul_of_nonneg_right (ordered_power hD₁ (hCM r) (hH r hr).2.1
      (by dsimp only [b₀]; omega)) (apply_nonneg _ _)
  have hDepth₁ : 1 ≤ depth := by omega
  have hγraw : ContinuousOn (fun t => ‖center t‖) (Icc t₀ T) :=
    (HasDerivWithinAt.continuousOn hCenter.amplitude).norm
  have hγraw₀ (t : ℝ) (ht : t ∈ Icc t₀ T) : 0 < ‖center t‖ :=
    norm_pos_iff.mpr (hCenter.nonzero t ht).2.1
  have hc : 0 < freq ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hfpos _
  -- the transverse solve, (5.21), at each level
  have hTransverse := hTrans (h := h) ht₀ htT hD hℓ hRadius hfpos hCarrier d data.flow
    data.velocity_smooth data.velocity_periodic data.deformation_le data.inverse_deformation_le
    data.velocity_gradient_le hVel hCenter cfg hDepth₁ inactive hγraw hγraw₀
  have hSolveOsc (r : ℕ) (hr : r ≤ H) (i : ℕ) (hi : i ∈ Finset.Icc 2 depth) :
      s.osc r i ≤ K H * L * s.oscSource r i := by
    have he := actualMeasuredLevels_mul_weight_osc cfg.operators cfg.profiles depth
      cfg.leading.completionSwitch cfg.parentResidual freq hfpos.le ℓ h hT ht₀ htT.le
      (fun t => ‖center t‖) hγraw hγraw₀ hc hγ hpos r i
    dsimp only at he
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (ordered_power hD₁ (hCT r) (hH r hr).1 hOscExp) (s.nonneg r i).1)
    dsimp only [s]; rw [he.1, he.2]
    simpa only [mul_left_comm] using
      mul_le_mul_of_nonneg_left (hTransverse r i hi) (inv_nonneg.mpr hc.le)
  have hEnvelope := isClosed_tsupport (periodizeCentered (radialEnvelope ℓ))
  -- the recurrence between the norms of the levels
  have hrec : HierarchyNormRecurrence s freq L (K H) depth H :=
    cfg.selectedNormRecurrence lead hDepth₁ data.flow data.velocity_smooth data.velocity_periodic ht₀ htT.le
      hEnvelope inactive ℓ h hℓ.ne' hh.ne' γ hγ hpos hγle hfpos
      (zero_le_one.trans hL) (zero_le_one.trans (hK H)) rowCap relayCap
      (fun r _ i => hRow r i)
      (fun r hr => (hSource r (Nat.le_of_succ_le hr)).1)
      (fun r hr => (hSource r (Nat.le_of_succ_le hr)).2.1)
      (fun r _ => hCoefficient r)
      (fun r hr => hComplete r (Nat.le_of_succ_le hr))
      (fun r hr => hRelayCap r (Nat.le_of_succ_le hr))
      (fun r hr => hRes r (Nat.le_of_succ_le hr)) hSeed'
      (fun r hr => hSolveMean r (Nat.le_of_succ_le hr)) hSolveOsc
  refine ⟨hrec, fun n hn => ?_⟩
  -- the remainder, from the level bounds at the order `n + 1`
  have hHn : n ≤ H := by omega
  exact cfg.unweightedSeminorm_remainder_le hDepth data.flow (data.velocity_smooth.of_le (by simp))
    data.velocity_periodic ℓ h hℓ.ne' hh.ne' n hf hL (zero_le_one.trans (hK H))
    (zero_le_one.trans (hierarchyLevelConstant_one_le (zero_le_one.trans (hK H)) depth))
    hsmall ht₀ htT.le γ hγ hpos hγle hEnvelope inactive (hRow n)
    (hSource n hHn).2.2.1 (hSource n hHn).2.2.2
    (hCoefficient n) (hRelayCap n hHn) fun i hi => by
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
      exact (hierarchy_level_bounds hrec hf hL (hK H) hsmall i hlo hhi (n + 1) (by omega)).mono
        hf hL (hierarchyLevelConstant_monotone (zero_le_one.trans (hK H)) hhi)

end TruncatedHierarchyParent
end
end TorusEuler.HierarchyTwistedProfile
