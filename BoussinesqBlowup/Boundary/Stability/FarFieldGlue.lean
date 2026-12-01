/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Bundle
public import BoussinesqBlowup.Boundary.Stability.HolderFarPairs

/-!
# The stability certificates of the whole quadrant from the box

## Motivation

The bootstrap needs the final inequalities (D.4), (D.6), (D.10) and (D.16) at every point and
every pair of points of the open quadrant, but a check cell by cell covers only a bounded box. How
do tables on the box and finitely many far-field numbers give the inequalities on the whole
quadrant? This module glues the tables and proves it (step 4 of the outline, the bootstrap;
question `bb-steps`).

## The idea

The final inequalities of Chen and Hou, Part I, Appendix D.1 (`InequalityCertificates`) and the
links of their tables to the operators (`DecayingWeightLinks`, `GrowingWeightLinks`,
`HolderLinearCertificates`) are stated on the whole open quadrant. Numerical checks can cover only
a bounded region, and Supplementary material I, Section 8 treats the rest by estimates.
`StabilityTables.glue` extends tables given on the box `[0, Y]²` and on the box pairs at distance
below `ρ` (`BoxCertificates`) by the actual bound formulas:

* at points beyond the box: the damping coefficients and the bounds (D.2)-(D.3), (D.5),
  (D.7)-(D.9) themselves, with `nonlinearGrow = growNonlinearBound / μ_{g,i}`;
* at the other pairs (`x₁ ≤ z₁`): the base point `x`, the two-point damping coefficient, the
  linear coefficient `linearHolderBound`, and the nonlinear table `separatedNonlinearHolder` on
  separated pairs (distance at least `ρ`, one point in `[0, Y₂]²`, Supplement I, case (c)) or the
  constant of `FarPairCertificates` on far pairs (both points outside `[0, Y₂]²`, case (b));
* the off-diagonal bound is the largest of the box bound and the far-field bounds.

Beyond the box the glued damping tables are the damping coefficients, and the glued linear and
one-point nonlinear tables are the bound formulas. So the links hold there by definition, and the
final inequalities there are inequalities between the damping coefficients and the bound formulas.
These follow from finitely many numbers and per-point tables: at the points beyond the box from
`FarFieldCertificates`, on the separated pairs from `SeparatedPairCertificates`, on the far pairs
from `FarPairCertificates`. If `Y₂ + ρ ≤ Y`, every pair of the quadrant is a box pair, a separated
pair or a far pair (`isBoxPair_or_isSeparatedPair_or_far`), so the three cases cover all pairs.

Off the box pairs the nonlinear two-point tables are per-point tables or numbers. That they bound
the nonlinear Hölder forcing under the bootstrap assumption (the hypothesis `hNF` of
`FrozenProfile.holder_budget`) is not proved here: it remains the obligation of the nonlinear
estimates.

## Main results

* `isBoxPair_or_isSeparatedPair_or_far`: the cover of the pairs (all `Y`, `Y₂` and `ρ ≥ 0` with
  `Y₂ + ρ ≤ Y`; all pairs of points of the quadrant).
* `inequalityCertificates_glue`: the glued tables satisfy the final inequalities
  `InequalityCertificates` on the whole quadrant (all profiles, budgets, tables and edges with the
  hypotheses `BoxCertificates`, `FarFieldCertificates`, `SeparatedPairCertificates`,
  `FarPairCertificates` and nonnegative forcing tables).
* `decayingWeightLinks_glue`, `growingWeightLinks_glue`, `holderLinearCertificates_glue`: the
  links of the glued tables on the whole quadrant from the links on the box (all tables with the
  hypothesis `BoxCertificates`; the growing-weight links need nonnegative forcing tables, the
  Hölder links the parameter condition of the velocity control).
* `nonlinearHolderCertificates_glue`: the nonlinear Hölder link of the glued tables from its three
  cases, on the box pairs, the separated pairs and the far pairs (all nonlinear Hölder budgets and
  tables, all `Y`, `Y₂` and `ρ ≥ 0` with `Y₂ + ρ ≤ Y`).
* `Certificates.inequality`, `Certificates.decayingWeight`, `Certificates.growingWeight`,
  `Certificates.holderLinear`, `Certificates.nonlinearHolder`: the same five statements for the
  tables `B.stability` of the certificate bundle (all profiles, finite-rank data and budgets with
  the hypothesis `Certificates P D B`).

## Relations

`StabilityTables.glue`, `BoxCertificates`, `IsBoxPair` and `farOffDiagonal` are defined in
`Interfaces/BoxCertificates.lean`, `FarFieldCertificates` in
`Interfaces/FarFieldCertificates.lean`, and `SeparatedPairCertificates`, `FarPairCertificates`,
`IsSeparatedPair` and `separatedNonlinearHolder` in `Interfaces/HolderFarFieldCertificates.lean`.
Beyond the box `inequalityCertificates_glue` uses `FarFieldCertificates.decay_le`,
`FarFieldCertificates.axis_le` and `FarFieldCertificates.grow_le` with the six far-field bounds of
`Stability/FarFieldInequalities.lean`, `SeparatedPairCertificates.holder_le` and
`SeparatedPairCertificates.offDiagonal_le` (`Stability/HolderLargeDistance.lean`), and
`FarPairCertificates.holder_le` (`Stability/HolderFarPairs.lean`).

The five theorems of the bundle are the corollaries of the five glue theorems for the tables of
the bundle. They use the definition `FiniteRankData.Spec.stability_eq` of `B.stability` as the
glued tables with `Y = B.boxEdge`, `Y₂ = B.innerEdge` and `ρ = B.separatedPair.separation`, and
the fields `box`, `farField`, `separatedPair`, `farPair`, `forcing_nonneg`, `velocityGamma_le`,
`nonlinearHolder_box`, `nonlinearHolder_separated` and `nonlinearHolder_far` of `NumericalBounds`
(`Interfaces/Bundle.lean`). The glue theorems are used only in this module.

Later modules use the theorems of the bundle as follows. The bootstrap
`FrozenProfile.Spec.energy₄_lt_of_isBootstrapState` (`Stability/Bootstrap.lean`) uses
`Certificates.inequality`, `Certificates.decayingWeight`, `Certificates.growingWeight` and
`Certificates.holderLinear` for the budgets of the one-point and Hölder components of `E₄`, and
`SplitHistory.IsSplit.holderNonlinear` (`Stability/FiniteRankStability.lean`) uses
`Certificates.nonlinearHolder`. `Certificates.componentBudget_le` (`Stability/Margins.lean`) uses
`Certificates.inequality`, `Stability/BudgetNonneg.lean` uses the four links, and
`Certificates.nonlinearHolder_relax` (`Stability/RelaxedTables.lean`) uses
`Certificates.nonlinearHolder`. For 3D Euler, `EulerBlowup/Boundary/Stability/OnePointBounds.lean`
uses the decaying-weight and growing-weight links; `Certificates.holderLinear` is used in
`EulerBlowup/Boundary/Stability/TwoPointBounds.lean`,
`EulerBlowup/Boundary/Stability/PlanarTables.lean` and
`EulerBlowup/Boundary/Stability/FarXiForcing.lean`, and `Certificates.nonlinearHolder` in the
first of these.

## What stays open

The four hypotheses on the tables are not proved here: `BoxCertificates` (the inequalities and the
links on the box and on its close pairs), `FarFieldCertificates`, `SeparatedPairCertificates` and
`FarPairCertificates`. In the bundle they are the fields `NumericalBounds.box`,
`NumericalBounds.farField`, `NumericalBounds.separatedPair` and `NumericalBounds.farPair`. No table
and no far-field number is computed. That the tables of the whole quadrant are the glued tables is
the field `FiniteRankData.Spec.stability_eq`, a definition and not an inequality. The three cases
of the nonlinear Hölder link are the fields `NumericalBounds.nonlinearHolder_box`,
`NumericalBounds.nonlinearHolder_separated` and `NumericalBounds.nonlinearHolder_far`. That the
glued nonlinear table bounds the nonlinear Hölder forcing of a solution is proved along a split
history in `Stability/FiniteRankStability.lean`, not here.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Appendix D.1, and Supplementary
  material I, Section 8.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-! ### The cover of the pairs -/

/-- **The cover of the pairs**: if `Y₂ + ρ ≤ Y` and `ρ ≥ 0`, every pair of the quadrant is a box
pair, a separated pair or a pair of points outside `[0, Y₂]²`. So the three hypotheses on pairs
leave no pair of the quadrant out. Proof: a pair at distance at least `ρ` is a separated pair if
one of its points lies in `[0, Y₂]²`, and a far pair otherwise. For a pair at distance below `ρ`
with a point in `[0, Y₂]²`, each coordinate of the other point is below `Y₂ + ρ ≤ Y`, so it is a
box pair; if neither point lies in `[0, Y₂]²`, it is a far pair. -/
theorem isBoxPair_or_isSeparatedPair_or_far {Y Y₂ ρ : ℝ} (hcover : Y₂ + ρ ≤ Y) (hρ : 0 ≤ ρ)
    {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant) :
    IsBoxPair Y ρ x z ∨ IsSeparatedPair ρ Y₂ x z ∨ (x ∈ farRegion Y₂ ∧ z ∈ farRegion Y₂) := by
  have hY₂Y : Y₂ ≤ Y := by linarith
  have hcoord : ∀ (k : Fin 2), |x k - z k| ≤ ‖x - z‖ := fun k ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - z) k
  by_cases hd : ρ ≤ ‖x - z‖
  · by_cases hb : x ∈ boxRegion Y₂ ∨ z ∈ boxRegion Y₂
    · exact Or.inr (Or.inl ⟨hx, hz, hd, hb⟩)
    · push Not at hb
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · exact (mem_boxRegion_or_mem_farRegion hx).resolve_left hb.1
      · exact (mem_boxRegion_or_mem_farRegion hz).resolve_left hb.2
  · push Not at hd
    by_cases hb : x ∈ boxRegion Y₂ ∨ z ∈ boxRegion Y₂
    · left
      -- the partner of a point of `[0, Y₂]²` within `ρ` lies in `[0, Y]²`
      have h₀ := hcoord 0
      have h₁ := hcoord 1
      rcases hb with h | h
      · refine ⟨boxRegion_mono hY₂Y h, ⟨hz, ?_, ?_⟩, hd⟩
        · have := (le_abs_self _).trans (abs_sub_comm (x 0) (z 0) ▸ h₀); linarith [h.2.1]
        · have := (le_abs_self _).trans (abs_sub_comm (x 1) (z 1) ▸ h₁); linarith [h.2.2]
      · refine ⟨⟨hx, ?_, ?_⟩, boxRegion_mono hY₂Y h, hd⟩
        · have := (le_abs_self _).trans h₀; linarith [h.2.1]
        · have := (le_abs_self _).trans h₁; linarith [h.2.2]
    · push Not at hb
      refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · exact (mem_boxRegion_or_mem_farRegion hx).resolve_left hb.1
      · exact (mem_boxRegion_or_mem_farRegion hz).resolve_left hb.2

/-! ### The certificates of the whole quadrant -/

section Glue

variable {P : FrozenProfile} {br : ResidualBudget} {bf : ForcingBudget}
  {A : VelocityApproximation} {v : VelocityBudget A} {rate Y Y₂ : ℝ} {b : StabilityTables}
  {bF : FarFieldBudget} {bS : SeparatedPairBudget} {bP : FarPairBudget}

private theorem mem_farRegion_of_not_mem {x : ℝ^2} (hx : x ∈ quadrant) (h : x ∉ boxRegion Y) :
    x ∈ farRegion Y :=
  (mem_boxRegion_or_mem_farRegion hx).resolve_left h

private theorem le_glueOffDiagonal {c : ℝ} (h : c ≤ farOffDiagonal P Y Y₂ bF bS bP) :
    c ≤ max b.offDiagonalBound (farOffDiagonal P Y Y₂ bF bS bP) :=
  h.trans (le_max_right _ _)

/-- **The final inequalities on the whole quadrant**: from the inequalities on the box
(`BoxCertificates`), the far-field certificate of the pointwise conditions, the separated-pair and
the far-pair certificates, and nonnegative forcing tables, the glued tables satisfy
`InequalityCertificates`. This reduces (D.4), (D.6), (D.10) and (D.16) on the whole quadrant,
which the bootstrap uses, to the box and to finitely many numbers and per-point tables. Proof:
field by field. On the box and on its close pairs every field is a field of `BoxCertificates`.
Beyond the box the glued damping tables are the damping coefficients, and the inequalities are
`FarFieldCertificates.decay_le`, `FarFieldCertificates.axis_le` and
`FarFieldCertificates.grow_le` at the points, `SeparatedPairCertificates.holder_le` on the
separated pairs and `FarPairCertificates.holder_le` on the far pairs. The common bound is the
larger of the box bound and `farOffDiagonal`. -/
theorem inequalityCertificates_glue (hB : BoxCertificates P br bf A v rate b Y bS.separation)
    (hF : FarFieldCertificates P br bf bF rate Y)
    (hS : SeparatedPairCertificates P A v bS rate Y Y₂)
    (hP : FarPairCertificates P A v bP rate Y₂) (hbf : bf.Nonneg) :
    InequalityCertificates P rate (b.glue P br bf A v Y Y₂ bF bS bP) := by
  have hE : (0 : ℝ) < energyThreshold := by norm_num [energyThreshold]
  have hcover := hS.cover
  have hρ0 := hS.separation_pos.le
  have hfarSep : ∀ x z, x ∈ farRegion Y₂ → z ∈ farRegion Y₂ →
      ¬ IsSeparatedPair bS.separation Y₂ x z := fun x z hx hz h ↦ by
    rcases h.2.2.2 with h' | h'
    · exact not_mem_boxRegion_of_mem_farRegion hx h'
    · exact not_mem_boxRegion_of_mem_farRegion hz h'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- the damping tables of `φᵢ`, `φ₄`, `φ_{g,i}`: beyond the box they are the damping coefficients
  · intro i x hx
    simp only [StabilityTables.glue]
    split_ifs with h
    · exact hB.dampDecay_le i x h
    · exact le_rfl
  · intro x hx
    simp only [StabilityTables.glue]
    split_ifs with h
    · exact hB.dampAxis_le x h
    · exact le_rfl
  · intro i x hx
    simp only [StabilityTables.glue]
    split_ifs with h
    · exact hB.dampGrow_le i x h
    · exact le_rfl
  -- the two-point damping table: off the box pairs it is the two-point damping with base point `x`
  · intro i x hx z hz hxz₀ hxz
    by_cases h : IsBoxPair Y bS.separation x z
    · simp only [StabilityTables.glue, h, ↓reduceIte]
      exact hB.dampHolder_le i x z h hxz₀ hxz
    · simp only [StabilityTables.glue, h, ↓reduceIte]
      exact le_rfl
  -- (D.4): the inequality of the box on the box, the far-field inequality of the bounds beyond it
  · intro i x hx
    simp only [StabilityTables.glue]
    split_ifs with h
    · exact hB.decay i x h
    · exact hF.decay_le hbf i (mem_farRegion_of_not_mem hx h)
  -- (D.6), in the same way
  · intro x hx
    simp only [StabilityTables.glue]
    split_ifs with h
    · exact hB.axis x h
    · exact hF.axis_le hbf (mem_farRegion_of_not_mem hx h)
  -- (D.10): beyond the box the glued nonlinear table is the scaled bound divided by `μ_{g,i}`
  · intro i x hx
    simp only [StabilityTables.glue]
    split_ifs with h
    · exact hB.grow i x h
    · have h' := hF.grow_le hbf i (mem_farRegion_of_not_mem hx h)
      have hμ := growScale_pos i
      rw [mul_add, mul_div_cancel₀ _ hμ.ne']
      linarith
  -- (D.16): the box pairs, the separated pairs and the far pairs, which cover all pairs
  · intro i x hx z hz hxz₀ hxz
    simp only [StabilityTables.glue]
    split_ifs with h hsep
    · exact hB.holder i x z h hxz₀ hxz
    · simpa using hS.holder_le i hxz hsep true
    · rcases isBoxPair_or_isSeparatedPair_or_far hcover hρ0 hx hz with h' | h' | h'
      · exact absurd h' h
      · exact absurd h' hsep
      · simpa using hP.holder_le i h'.1 h'.2 hxz₀ hxz true
  -- the common bound `M`: the bound of the box on the box, one of the far-field numbers beyond it
  · refine ⟨fun i x hx ↦ ⟨?_, ?_⟩, fun x hx ↦ ?_, fun i x hx z hz hxz₀ hxz ↦ ?_⟩
    · simp only [StabilityTables.glue]
      split_ifs with h
      · exact ((hB.bounded.1 i x h).1).trans (le_max_left _ _)
      · have hx' := mem_farRegion_of_not_mem hx h
        refine le_glueOffDiagonal ?_
        refine le_trans ?_ (le_max_left _ _)
        refine le_trans ?_ (le_max3 (fun i ↦ bF.linearDecay energyThreshold i +
          bF.nonlinearDecay P.strainBound energyThreshold i) i)
        exact add_le_add (hF.decayLinearBound_le i hx') (hF.decayNonlinearBound_le hbf i hx')
    · simp only [StabilityTables.glue]
      split_ifs with h
      · exact ((hB.bounded.1 i x h).2).trans (le_max_left _ _)
      · have hx' := mem_farRegion_of_not_mem hx h
        refine le_glueOffDiagonal ?_
        refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
        refine le_trans ?_ (le_max3 (fun i ↦ bF.linearGrow energyThreshold i +
          bF.nonlinearGrow P.strainBound energyThreshold i / growScale i) i)
        exact add_le_add (hF.growLinearBound_le i hx')
          (div_le_div_of_nonneg_right (hF.growNonlinearBound_le hbf i hx') (growScale_pos i).le)
    · simp only [StabilityTables.glue]
      split_ifs with h
      · exact (hB.bounded.2.1 x h).trans (le_max_left _ _)
      · have hx' := mem_farRegion_of_not_mem hx h
        refine le_glueOffDiagonal ?_
        refine le_trans ?_ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        exact add_le_add (hF.axisLinearBound_le hx') (hF.axisNonlinearBound_le hbf hx')
    · simp only [StabilityTables.glue]
      split_ifs with h hsep
      · exact (hB.bounded.2.2 i x z h hxz₀ hxz).trans (le_max_left _ _)
      · refine le_glueOffDiagonal ?_
        refine le_trans ?_ ((((le_max_left _ _).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _))
        exact (hS.offDiagonal_le i hxz hsep true).trans
          (le_max3 (fun i ↦ bS.offDiagonal Y Y₂ i) i)
      · rcases isBoxPair_or_isSeparatedPair_or_far hcover hρ0 hx hz with h' | h' | h'
        · exact absurd h' h
        · exact absurd h' hsep
        · refine le_glueOffDiagonal ?_
          refine le_trans ?_ ((((le_max_right _ _).trans (le_max_right _ _)).trans
            (le_max_right _ _)).trans (le_max_right _ _))
          refine le_trans ?_ (le_max3 (fun i ↦ bP.linear i + bP.nonlinear i) i)
          linarith [hP.linear i x h'.1 z h'.2 hxz₀ hxz true]

/-- **The decaying-weight links on the whole quadrant** for the glued tables: the glued tables
`linearDecay`, `nonlinearDecay`, `linearAxis` and `nonlinearAxis` dominate the bounds (D.2), (D.3)
and (D.5) at every point of the quadrant, if the tables of the box do so on the box. The
estimates of the forcing in the decaying weights take this hypothesis on the whole quadrant.
Proof: on the box it is the link of `BoxCertificates`; beyond the box the glued table is the bound
itself. -/
theorem decayingWeightLinks_glue (hB : BoxCertificates P br bf A v rate b Y bS.separation) :
    DecayingWeightLinks P br bf (b.glue P br bf A v Y Y₂ bF bS bP) := by
  refine ⟨fun i x hx ↦ ?_, fun i x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
    simp only [StabilityTables.glue] <;> split_ifs with h
  · exact hB.linearDecay i x h
  · exact le_rfl
  · exact hB.nonlinearDecay i x h
  · exact le_rfl
  · exact hB.linearAxis x h
  · exact le_rfl
  · exact hB.nonlinearAxis x h
  · exact le_rfl

/-- **The growing-weight links on the whole quadrant** for the glued tables, with nonnegative
forcing tables: the glued tables `linearGrow` and `nonlinearGrow` dominate the bounds (D.7) and
(D.9) at every point of the quadrant, if the tables of the box do so on the box. The estimates
of the forcing in the growing weights take this hypothesis on the whole quadrant. Proof: on the
box it is the link of `BoxCertificates`; beyond the box the glued linear table is the bound, and
`μ_{g,i}` times the glued nonlinear table is the scaled bound. -/
theorem growingWeightLinks_glue (hB : BoxCertificates P br bf A v rate b Y bS.separation)
    (hbf : bf.Nonneg) : GrowingWeightLinks P br bf (b.glue P br bf A v Y Y₂ bF bS bP) := by
  refine ⟨hbf, fun i x hx ↦ ?_, fun i x hx ↦ ?_⟩ <;>
    simp only [StabilityTables.glue] <;> split_ifs with h
  · exact hB.linearGrow i x h
  · exact le_rfl
  · exact hB.nonlinearGrow i x h
  · rw [mul_div_cancel₀ _ (growScale_pos i).ne']
    exact le_rfl

/-- **The linear Hölder links on the whole quadrant** for the glued tables, with the parameter
condition of the velocity control: on every ordered pair of distinct points of the quadrant the
glued table `linearHolder` dominates the linear two-point coefficient `linearHolderBound` at the
level `E_*`, with the glued base point, if the table of the box does so on the box pairs. The
Hölder estimate of the bootstrap takes this hypothesis on all ordered pairs. Proof: on the box
pairs it is the link of `BoxCertificates`; on the other pairs the glued table is the coefficient
with base point `x`. -/
theorem holderLinearCertificates_glue (hB : BoxCertificates P br bf A v rate b Y bS.separation)
    (hγ : v.gamma 0 ≤ 1 / holderCoupling ∧
      v.gamma 1 ≤ holderGap 0 (EuclideanSpace.single 1 1) / holderCoupling) :
    HolderLinearCertificates P A v (b.glue P br bf A v Y Y₂ bF bS bP) := by
  refine ⟨hγ, fun i x hx z hz hxz₀ hxz ↦ ?_⟩
  simp only [StabilityTables.glue]
  split_ifs with h
  · exact hB.linearHolder i x z h hxz₀ hxz
  · exact le_rfl

/-- **The nonlinear Hölder link for the glued tables**: the bound of a nonlinear Hölder budget
`bh` is below the glued nonlinear table on all ordered pairs if it is below the box table on the
box pairs, below `separatedNonlinearHolder` on the separated pairs and below the far-pair constant
on the far pairs. With this link the nonlinear Hölder forcing is within the glued table once its
pieces are within the tables of `bh` (`FrozenProfile.holderNonlinearForcing_le`). Proof: the glued
nonlinear table is defined by these three cases, and a pair that is neither a box pair nor a
separated pair is a far pair (`isBoxPair_or_isSeparatedPair_or_far`). -/
theorem nonlinearHolderCertificates_glue {bh : NonlinearHolderBudget}
    (hcover : Y₂ + bS.separation ≤ Y) (hρ : 0 ≤ bS.separation)
    (hbox : ∀ j x z, IsBoxPair Y bS.separation x z → x 0 ≤ z 0 → x ≠ z →
      bh.bound j x z ≤ b.nonlinearHolder j x z)
    (hsep : ∀ j x z, IsSeparatedPair bS.separation Y₂ x z → x 0 ≤ z 0 → x ≠ z →
      bh.bound j x z ≤ separatedNonlinearHolder bS.nonlinearPoint bS.gapModulus j x z)
    (hfar : ∀ j x z, x ∈ farRegion Y₂ → z ∈ farRegion Y₂ → x 0 ≤ z 0 → x ≠ z →
      bh.bound j x z ≤ bP.nonlinear j) :
    NonlinearHolderCertificates bh (b.glue P br bf A v Y Y₂ bF bS bP) := by
  refine ⟨fun j x hx z hz hxz₀ hxz ↦ ?_⟩
  simp only [StabilityTables.glue]
  split_ifs with h hs
  · exact hbox j x z h hxz₀ hxz
  · exact hsep j x z hs hxz₀ hxz
  · rcases isBoxPair_or_isSeparatedPair_or_far hcover hρ hx hz with h' | h' | h'
    · exact absurd h' h
    · exact absurd h' hs
    · exact hfar j x z h'.1 h'.2 hxz₀ hxz

end Glue

/-! ### The certificates of the bundle -/

namespace Certificates

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- **The final inequalities of the bundle** on the whole quadrant, (D.4), (D.6), (D.10), (D.16):
the tables `B.stability` satisfy `InequalityCertificates` with the rate `B.rate`. The bootstrap
`FrozenProfile.Spec.energy₄_lt_of_isBootstrapState` takes the margin `λ E_*` of the one-point and
Hölder components from this statement. Proof: `B.stability` is the glued tables
(`FiniteRankData.Spec.stability_eq`), so this is `inequalityCertificates_glue` with the fields
`box`, `farField`, `separatedPair`, `farPair` and `forcing_nonneg` of the numerical bounds. -/
theorem inequality (C : Certificates P D B) : InequalityCertificates P B.rate B.stability := by
  rw [C.stability_eq]
  exact inequalityCertificates_glue C.box C.farField C.separatedPair C.farPair C.forcing_nonneg

/-- **The decaying-weight links of the bundle**, (D.2), (D.3), (D.5): the tables `B.stability`
dominate the bounds of the forcing in the decaying weights and in the axis weight at every point
of the quadrant. The bootstrap uses them for the decaying-weight and axis components
(`decayBudget`, `axisBudget`). Proof: `decayingWeightLinks_glue` for the glued tables, with the
field `box` of the numerical bounds. -/
theorem decayingWeight (C : Certificates P D B) :
    DecayingWeightLinks P B.residual B.forcing B.stability := by
  rw [C.stability_eq]
  exact decayingWeightLinks_glue C.box

/-- **The growing-weight links of the bundle**, (D.7), (D.9), with nonnegative forcing tables: the
tables `B.stability` dominate the bounds of the forcing in the growing weights at every point of
the quadrant. The bootstrap uses them for the growing-weight components (`growBudget`). Proof:
`growingWeightLinks_glue` for the glued tables, with the fields `box` and `forcing_nonneg` of the
numerical bounds. -/
theorem growingWeight (C : Certificates P D B) :
    GrowingWeightLinks P B.residual B.forcing B.stability := by
  rw [C.stability_eq]
  exact growingWeightLinks_glue C.box C.forcing_nonneg

/-- **The linear Hölder links of the bundle**, (D.12), (D.13) and the first line of (D.15): on
every ordered pair of distinct points of the quadrant the table `linearHolder` of `B.stability`
dominates the linear two-point coefficient at the level `E_*`. The bootstrap uses them for the
Hölder components (`FrozenProfile.holder_budget`). Proof: `holderLinearCertificates_glue` for the
glued tables, with the fields `box` and `velocityGamma_le` of the numerical bounds. -/
theorem holderLinear (C : Certificates P D B) :
    HolderLinearCertificates P D.approx B.velocity B.stability := by
  rw [C.stability_eq]
  exact holderLinearCertificates_glue C.box C.velocityGamma_le

/-- **The nonlinear Hölder link of the bundle**: the bound of the nonlinear Hölder forcing (D.14)
is within the nonlinear table of (D.16) on all ordered pairs. `SplitHistory.IsSplit.holderNonlinear`
uses it to bound the nonlinear Hölder forcing along a split history. Proof:
`nonlinearHolderCertificates_glue` for the glued tables, with the fields `nonlinearHolder_box`,
`nonlinearHolder_separated` and `nonlinearHolder_far` of the numerical bounds and the conditions
`Y₂ + ρ ≤ Y` and `ρ > 0` of the separated-pair certificate. -/
theorem nonlinearHolder (C : Certificates P D B) :
    NonlinearHolderCertificates B.nonlinearHolder B.stability := by
  rw [C.stability_eq]
  exact nonlinearHolderCertificates_glue C.separatedPair.cover
    C.separatedPair.separation_pos.le C.nonlinearHolder_box C.nonlinearHolder_separated
    C.nonlinearHolder_far

end Certificates

end Boussinesq.BoundaryBlowup
