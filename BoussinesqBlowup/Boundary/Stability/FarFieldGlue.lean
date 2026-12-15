/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Bundle
public import BoussinesqBlowup.Boundary.Stability.HolderFarPairs
public import BoussinesqBlowup.Boundary.Stability.FarFieldPolar
public import Upstream.PDEAtlas.Analysis.Scalar.FiniteRadius
public import BoussinesqBlowup.Boundary.Stability.ProfileTransportBounds
import BoussinesqBlowup.Boundary.Stability.ExteriorPairFloor
import BoussinesqBlowup.Boundary.Stability.SignedAxis.Formal.OnePointAllocation
import Upstream.PDEAtlas.Analysis.Approximation.RectanglePrefix
import PDE.Analysis.Calculus.HalfSpaceGluing
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets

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
below `ρ` (`BoxCertificates`). On the box the two one-point entries share the same total; the
signed transfer pays their physical costs without changing any final sum. Outside it we use:

* at points beyond the box: the damping coefficients and the bounds (D.2)-(D.3), (D.5),
  (D.7)-(D.9) themselves, with `nonlinearGrow = growNonlinearBound / μ_{g,i}`;
* at the other pairs (`x₁ ≤ z₁`): the base point `x`, the two-point damping coefficient, the
  linear coefficient `linearHolderBound`, and the joint nonlinear price on
  separated pairs (distance at least `ρ`, one point in `[0, Y₂]²`, Supplement I, case (c)) or the
  pair price of `FarPairCertificates` on far pairs (both points outside `[0, Y₂]²`, case (b));
* the off-diagonal bound is the largest of the box bound and the far-field bounds.

Beyond the box the glued damping tables are the damping coefficients, and the glued linear and
one-point nonlinear tables are the bound formulas. So the links hold there by definition, and the
final inequalities there are inequalities between the damping coefficients and the bound formulas.
These follow from finitely many numbers and per-point tables: at the points beyond the box from
`FarFieldCertificates`, on the separated pairs from `SeparatedPairCertificates`, on the far pairs
from `FarPairCertificates`. If `Y₂ + ρ ≤ Y`, every pair of the quadrant is a box pair, a separated
pair or a far pair (`isBoxPair_or_isSeparatedPair_or_far`), so the three cases cover all pairs.

All three regional margins include the assembled charge on the ordered pair. Checking them
against the signed quantities of the source remains a separate numerical comparison.

## Main results

* `isBoxPair_or_isSeparatedPair_or_far`: the cover of the pairs (all `Y`, `Y₂` and `ρ ≥ 0` with
  `Y₂ + ρ ≤ Y`; all pairs of points of the quadrant).
* `inequalityCertificates_glue`: the glued tables satisfy the final inequalities
  `InequalityCertificates` on the whole quadrant (all profiles, budgets, tables and edges with the
  hypotheses `BoxCertificates`, `FarFieldCertificates`, `SeparatedPairCertificates`,
  `FarPairCertificates`, the one-point velocity bounds `FarFieldBudget.IsVelocityBound`, and
  nonnegative forcing tables).
* `ProfileVelocityBounds.farField`: the one-point velocity bounds outside the box from the polar
  comparisons. `ProfileVelocityBounds.separatedPair` also gives a componentwise secant if the
  optional small-square height, mesh gradient and partner comparisons of (8.68) hold.
* `FrozenProfile.Spec.numericalStream_axis`, `FrozenProfile.Spec.numericalVelocity_axis`,
  `FrozenProfile.Spec.contDiffOn_numericalVelocity`: `φ̄^N` and `ū^N₀` vanish on the vertical
  axis, and `ū^N` is `C¹` on the closed upper half-plane (all profiles with `P.Spec`).
* `exists_eq_mul_partialDerivWithin_zero`, `exists_eq_mul_partialDerivWithin_one`: the mean value
  theorem towards the vertical axis and towards the wall, for functions `C¹` on the closed upper
  half-plane.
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
  the hypothesis `Certificates P D B`; `Certificates.inequality` also with `P.Spec`).
  `Certificates.profileVelocity_bounds` supplies the exterior one-point caps.

## Relations

`StabilityTables.glue`, `BoxCertificates`, `IsBoxPair` and `farOffDiagonal` are defined in
`Interfaces/BoxCertificates.lean`, `FarFieldCertificates` in
`Interfaces/FarFieldCertificates.lean`, and `SeparatedPairCertificates`, `FarPairCertificates`,
`IsSeparatedPair` and `separatedNonlinearHolder` in `Interfaces/HolderFarFieldCertificates.lean`.
Beyond the box `inequalityCertificates_glue` uses `FarFieldCertificates.decay_le`,
`FarFieldCertificates.axis_le` and `FarFieldCertificates.grow_le` with the six far-field bounds of
`Stability/FarFieldInequalities.lean`, `SeparatedPairCertificates.holder` and
`FrozenProfile.pairCost_le_holderAllowance` (`Stability/ExteriorPairFloor.lean`), and
`FarPairCertificates.holder` with `FrozenProfile.exteriorPairCost_le_cap`.

The five theorems of the bundle are the corollaries of the five glue theorems for the tables of
the bundle. They use the definition `FiniteRankData.Spec.stability_eq` of `B.stability` as the
glued tables with `Y = B.boxEdge`, `Y₂ = B.innerEdge` and `ρ = B.separatedPair.separation`, and
the numerical fields `box`, `farField`, `separatedPair`, `farPair`, `profileVelocity`,
`velocityGamma_le`, together with the three allocations defined in
`Interfaces/Bundle.lean` and the theorem
`Certificates.forcing_nonneg`. The glue theorems are used only in this module.
The mean value theorems towards the axis and the wall are also used in
`Stability/NonlinearTables.lean` and `EulerBlowup/Boundary/Stability/FarXiLinear.lean`, which
also uses `FrozenProfile.Spec.numericalVelocity_axis` and
`FrozenProfile.Spec.contDiffOn_numericalVelocity`. `Certificates.profileVelocity_bounds` is also
used in `farDampingMargin_pos` (`EulerBlowup/Boundary/Stability/NonlinearStability.lean`).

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
and no far-field number is computed. The bounds of the profile velocity are proved here from the
field `NumericalBounds.profileVelocity`, which holds the polar form (8.51) of the numerical stream
outside the inner box and the bounds of its angular profile (from which
`Stability/FarFieldPolar.lean` proves the decay bounds (8.52)) and the comparisons at the
outer edge. The (8.68) mesh estimates are needed only by the optional secant constructor.
That the tables of the whole quadrant are the glued tables is the field
`FiniteRankData.Spec.stability_eq`, a definition and not an inequality. The three regional
allocations give the nonlinear links. That the
glued nonlinear table bounds the nonlinear Hölder forcing of a solution is proved along a split
history in `Stability/FiniteRankStability.lean`, not here.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, Appendix D.1, and Supplementary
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

/-! ### The bounds of the profile velocity -/

section ProfileVelocity

open Set Filter Topology
open PDE (partialDerivWithin)

namespace FrozenProfile.Spec

variable {P : FrozenProfile}

/-- The physical horizontal velocity selects a continuous representative of the signed angular
factor on the closed quadrant arc. Its vertical-axis trace is zero even when the stored angular
function was specified only on the open arc. -/
theorem exists_continuous_horizontalFactor (hP : P.Spec) {Y₂ : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ farRegion Y₂, P.numericalStream x =
      ‖x‖ ^ (2 + P.farFieldExponent) * f (Real.arctan (x 1 / x 0))) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc 0 (Real.pi / 2)) ∧ F (Real.pi / 2) = 0 ∧
      EqOn F (PolarStream.velocityFactor f P.farFieldExponent 0) (Ioo 0 (Real.pi / 2)) := by
  obtain ⟨R, hR, γ, hγc, hnorm, haxis, hclosed, hmem, harc⟩ := exists_exterior_polar_arc Y₂
  refine ⟨fun β ↦ P.numericalVelocity (γ β) 0 / R ^ (1 + P.farFieldExponent),
    (((hP.contDiffOn_numericalVelocity 0).continuousOn.comp hγc.continuous.continuousOn
      hclosed).div_const _), ?_, ?_⟩
  · simp [haxis, hP.numericalVelocity_axis hR]
  · intro β hβ
    simp only
    rw [ProfileVelocityBounds.numericalVelocity_eq_polar hP hf (hmem β hβ), hnorm,
      harc β hβ, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hR _).ne']

/-- Any continuous knot representative of the horizontal angular factor has the physical zero
trace. Its value at the endpoint is not inferred by evaluating `arctan` on the axis. -/
theorem horizontalFactor_trace (hP : P.Spec) {Y₂ : ℝ} {f F : ℝ → ℝ}
    (hf : ∀ x ∈ farRegion Y₂, P.numericalStream x =
      ‖x‖ ^ (2 + P.farFieldExponent) * f (Real.arctan (x 1 / x 0)))
    (hc : ContinuousOn F (Icc 0 (Real.pi / 2)))
    (agree : EqOn F (PolarStream.velocityFactor f P.farFieldExponent 0) (Ioo 0 (Real.pi / 2))) :
    F (Real.pi / 2) = 0 := by
  obtain ⟨G, hG, hz, hgf⟩ := hP.exists_continuous_horizontalFactor hf
  have equality := (agree.trans hgf.symm).of_subset_closure hc hG Ioo_subset_Icc_self
    (by rw [closure_Ioo Real.pi_div_two_pos.ne])
  exact (equality ⟨Real.pi_div_two_pos.le, le_rfl⟩).trans hz

end FrozenProfile.Spec

/-- For a one-point exterior row, a uniform sum of power remainders and its value at the mesh
edge imply the row throughout the exterior. The limiting value alone is insufficient. -/
theorem farRegion_le_of_radial_remainder {ι : Type*} (terms : Finset ι) {Y L M : ℝ}
    {F : ℝ^2 → ℝ} {a p : ι → ℝ} (hY : 0 < Y) (ha : ∀ k ∈ terms, 0 ≤ a k)
    (hp : ∀ k ∈ terms, p k ≤ 0) (hF : ∀ x ∈ farRegion Y,
      F x ≤ L + ∑ k ∈ terms, a k * ‖x‖ ^ p k) (hM : L + ∑ k ∈ terms, a k * Y ^ p k ≤ M) :
    ∀ x ∈ farRegion Y, F x ≤ M := fun x hx ↦
  (PDE.Analysis.le_at_radius_of_le_rpow_sum terms hY ha
    (fun _ _ ↦ (lt_norm_of_mem_farRegion hx).le) hp (hF x hx)).trans hM

/-- On the near square in (8.68), the maximum over the two enclosing knot prefixes
of one velocity component's stream-derivative table pays for precisely that component. -/
theorem FrozenProfile.numericalVelocity_near_le_of_cells (P : FrozenProfile) (k : Fin 2)
    {m n : ℕ} {a : Fin (m + 2) → ℝ} {b : Fin (n + 2) → ℝ} (ha : Monotone a) (hb : Monotone b)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) {s : ℝ}
    (haend : s ≤ a (Fin.last (m + 1))) (hbend : s ≤ b (Fin.last (n + 1)))
    (price : Fin (m + 1) × Fin (n + 1) → ℝ)
    (cells : ∀ i j, ∀ u ∈ Set.Icc (a i.castSucc) (a i.succ),
      ∀ v ∈ Set.Icc (b j.castSucc) (b j.succ), |P.numericalVelocity !₂[u, v] k| ≤ price (i, j))
    {y : ℝ^2} (hy : y ∈ quadrant) (hy₀ : y 0 ≤ s) (hy₁ : y 1 ≤ s) :
    |P.numericalVelocity y k| ≤ Finset.univ.sup' Finset.univ_nonempty price := by
  have hp : !₂[y 0, y 1] = y := by ext i; fin_cases i <;> rfl
  calc |P.numericalVelocity y k| = |P.numericalVelocity !₂[y 0, y 1] k| := by rw [hp]
       _ ≤ _ := by
         exact PDE.Analysis.le_of_rectangle_prefix (f := fun u v ↦ |P.numericalVelocity !₂[u,v] k|)
           ha hb cells (fun i j ↦ Finset.le_sup' price (Finset.mem_univ (i, j)))
           ⟨ha0.le.trans hy.1.le, hy₀.trans haend⟩ ⟨hb0.le.trans hy.2.le, hy₁.trans hbend⟩

namespace ProfileVelocityBounds

variable {P : FrozenProfile} {a : ProfileVelocityBudget} {bF : FarFieldBudget}
  {bS : SeparatedPairBudget} {bP : FarPairBudget} {Y Y₂ : ℝ}

private theorem partialDeriv_numericalVelocity {y : ℝ^2} (hy : 0 < y 1) (i k : Fin 2) :
    (∂[i] fun w ↦ P.numericalVelocity w k) y = P.numericalVelocityDeriv i k y := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show y ∈ upperHalfPlane from hy)
  rw [FrozenProfile.numericalVelocityDeriv, PDE.partialDerivWithin_of_mem_nhds i hH]

private theorem abs_le_mul_rpow_of_le {f c r Z e : ℝ} (hZ : 0 < Z) (hr : Z ≤ r) (he : e ≤ 0)
    (h : |f| ≤ c * r ^ e) : |f| ≤ c * Z ^ e :=
  h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hZ hr he)
    (nonneg_of_mul_nonneg_left ((abs_nonneg f).trans h)
      (Real.rpow_pos_of_pos (hZ.trans_le hr) e)))

private theorem mem_farRegion_of_le {Z : ℝ} (hZ : Y₂ ≤ Z) {x : ℝ^2} (hx : x ∈ farRegion Z) :
    x ∈ farRegion Y₂ :=
  ⟨hx.1, hx.2.imp hZ.trans_lt hZ.trans_lt⟩

/-- **The bounds of the profile velocity outside a box**, Supplement I (8.52)-(8.58): outside
`[0, Z]²`, `Z ≥ Y₂ > 0`, the ratio `|ū^N₁/x₁|` is at most `max(a₀₀, √2^{1+ᾱ} a₀) Z^ᾱ`, the ratio
`|v̄^N|/|x|` at most `a₁ Z^ᾱ`, and each coordinate derivative `|∂ⱼū^N_k|` at most `aⱼₖ Z^ᾱ`, from
the stored bounds `|ū^N_k| ≤ a_k |x|^{1+ᾱ}` and `|∂ⱼū^N_k| ≤ aⱼₖ |x|^ᾱ` outside `[0, Y₂]²`, with
the exponent `ᾱ < 0` of the profile. Proof: the derivative bounds decrease along `|x| > Z`. For the
ratio, if `x₂ > Z` the mean value theorem towards the axis, where `ū^N₁` vanishes, writes
`ū^N₁(x)/x₁` as `∂₁ū^N₁` at a point outside `[0, Z]²`; otherwise `x₁ > Z ≥ x₂`, so
`|x| ≤ √2 x₁` and `|ū^N₁|/x₁ ≤ a₀ √2^{1+ᾱ} x₁^ᾱ`. -/
theorem velocity_le (hP : P.Spec) (hV : ProfileVelocityBounds P a bF Y Y₂) {Z : ℝ}
    (hZ : 0 < Z) (hZ₂ : Y₂ ≤ Z) {x : ℝ^2} (hx : x ∈ farRegion Z) :
    |P.numericalVelocity x 0 / x 0| ≤
        max (a.gradient 0 0) (√2 ^ (1 + P.farFieldExponent) * a.value 0) *
          Z ^ P.farFieldExponent ∧
      |P.numericalVelocity x 1| / ‖x‖ ≤ a.value 1 * Z ^ P.farFieldExponent ∧
      ∀ j k, |P.numericalVelocityDeriv j k x| ≤ a.gradient j k * Z ^ P.farFieldExponent := by
  set α := P.farFieldExponent with hα_def
  have hα := hP.farFieldExponent_mem
  have hα0 : α ≤ 0 := by linarith [hα.2]
  have hZx := lt_norm_of_mem_farRegion hx
  have hx₂ := mem_farRegion_of_le hZ₂ hx
  have hxn : 0 < ‖x‖ := hZ.trans hZx
  have hZα : 0 ≤ Z ^ α := (Real.rpow_pos_of_pos hZ α).le
  have hx0 := hx.1.1
  have hx1 := hx.1.2
  refine ⟨?_, ?_, fun j k ↦ abs_le_mul_rpow_of_le hZ hZx.le hα0 (hV.gradient_le hP x hx₂ j k)⟩
  · rcases lt_or_ge Z (x 1) with h1 | h1
    · obtain ⟨s, hs, hEq⟩ := exists_eq_mul_partialDerivWithin_zero
        (hP.contDiffOn_numericalVelocity 0) hx.1 (hP.numericalVelocity_axis hx1)
      have hp : (!₂[s * x 0, x 1] : ℝ^2) ∈ farRegion Z :=
        ⟨⟨by simpa using mul_pos hs.1 hx0, by simpa using hx1⟩, Or.inr (by simpa using h1)⟩
      have hd := abs_le_mul_rpow_of_le hZ (lt_norm_of_mem_farRegion hp).le hα0
        (hV.gradient_le hP _ (mem_farRegion_of_le hZ₂ hp) 0 0)
      rw [FrozenProfile.numericalVelocityDeriv] at hd
      rw [hEq, mul_div_cancel_left₀ _ hx0.ne']
      exact hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hZα)
    · have h0 : Z < x 0 := hx.2.resolve_right (not_lt.2 h1)
      have hnx : ‖x‖ ≤ √2 * x 0 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
          sq_abs, show √2 * x 0 = √(2 * x 0 ^ 2) by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hx0.le]]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hv := hV.value_le hP x hx₂ 0
      have ha : 0 ≤ a.value 0 :=
        nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hv) (Real.rpow_pos_of_pos hxn _)
      have h1α : 0 ≤ 1 + α := by linarith [hα.1]
      calc |P.numericalVelocity x 0 / x 0| = |P.numericalVelocity x 0| / x 0 := by
            rw [abs_div, abs_of_pos hx0]
        _ ≤ a.value 0 * (√2 * x 0) ^ (1 + α) / x 0 := by
            gcongr
            exact hv.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) hnx h1α) ha)
        _ = √2 ^ (1 + α) * a.value 0 * x 0 ^ α := by
            rw [Real.mul_rpow (by positivity) hx0.le, add_comm 1 α, Real.rpow_add hx0,
              Real.rpow_one]
            field_simp
        _ ≤ √2 ^ (1 + α) * a.value 0 * Z ^ α :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hZ h0.le hα0) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hZα
  · have hv := hV.value_le hP x hx₂ 1
    have ha : 0 ≤ a.value 1 :=
      nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hv) (Real.rpow_pos_of_pos hxn _)
    rw [div_le_iff₀ hxn]
    calc |P.numericalVelocity x 1| ≤ a.value 1 * ‖x‖ ^ (1 + α) := hv
      _ = a.value 1 * ‖x‖ ^ α * ‖x‖ := by rw [add_comm 1 α, Real.rpow_add hxn, Real.rpow_one]; ring
      _ ≤ a.value 1 * Z ^ α * ‖x‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hZ hZx.le hα0) ha) hxn.le

/-- **The velocity bounds of the far-field certificate are proved**: outside `[0, Y]²`, `Y > 0`,
`Y ≥ Y₂`, the five cell heights bound the nominal velocity terms (`FarFieldBudget.IsVelocityBound`),
Supplement I (8.57)-(8.58). Use the two polar quotients at the outer edge and the three Hessian
prices in the same angular cell; the negative radial power can only decrease. -/
theorem farField (hP : P.Spec) (hV : ProfileVelocityBounds P a bF Y Y₂) (hY : 0 < Y)
    (hY₂ : Y₂ ≤ Y) : bF.IsVelocityBound P Y := by
  intro x hx
  obtain ⟨h₀, h₁⟩ := hV.polarVelocityQuotients hP (mem_farRegion_of_le hY₂ hx)
  have hα : P.farFieldExponent ≤ 0 := by linarith [hP.farFieldExponent_mem.2]
  have hr := (lt_norm_of_mem_farRegion hx).le
  have hscale := Real.rpow_le_rpow_of_nonpos hY hr hα
  have hθ := angle_mem_Ioo_of_mem_quadrant hx.1
  have h₂ (j k : Fin 2) := abs_le_mul_rpow_of_le hY (lt_norm_of_mem_farRegion hx).le
    (show P.farFieldExponent ≤ 0 by linarith [hP.farFieldExponent_mem.2])
    (hV.angularGradient_le hP x (mem_farRegion_of_le hY₂ hx) j k)
  have hval := (hV.angular_le _ hθ).1 1
  exact ⟨(h₀.le.trans (mul_le_mul_of_nonneg_left hscale
    (div_nonneg (abs_nonneg _) (Real.cos_arctan_pos _).le))).trans (hV.farField_ratio _ hθ),
    (h₁.trans (mul_le_mul_of_nonneg_left hscale ((abs_nonneg _).trans hval))).trans
      (hV.farField_radial _ hθ),
    (h₂ 0 0).trans (hV.farField_strain _ hθ), (h₂ 0 1).trans (hV.farField_shear _ hθ).1,
    (h₂ 1 0).trans (hV.farField_shear _ hθ).2⟩

/-- **The velocity bounds of the far-pair certificate are proved**: outside `[0, Y₂]²`, `Y₂ > 0`,
three numbers of the far-pair budget bound `|ū^N₁/x₁|`, `|v̄^N|/|x|` and `|ū^N_x|`, both components
of `ū^N` are differentiable, and four matrix entries bound their respective coordinate derivatives
(`FarPairBudget.IsVelocityBound`), Supplement I, Section 8.7.3. Proof: `velocity_le` at `Z = Y₂`,
separate hypotheses on both velocity quotients, the strain and the gradient, and the
regularity of `φ̄^N` on the closed upper half-plane. -/
theorem farPair (hP : P.Spec) (hV : ProfileVelocityBounds P a bF Y Y₂) (hY₂ : 0 < Y₂)
    (ratio : max (a.gradient 0 0) (√2 ^ (1 + P.farFieldExponent) * a.value 0) *
      Y₂ ^ P.farFieldExponent ≤ bP.velocityRatio)
    (radial : a.value 1 * Y₂ ^ P.farFieldExponent ≤ bP.velocityRadial)
    (strain : a.gradient 0 0 * Y₂ ^ P.farFieldExponent ≤ bP.velocityStrain)
    (grad : ∀ j k, a.gradient j k * Y₂ ^ P.farFieldExponent ≤ bP.velocityGradient j k) :
    bP.IsVelocityBound P Y₂ := by
  refine ⟨fun x hx ↦ ?_, fun x hx k ↦ ?_⟩
  · obtain ⟨h₀, h₁, h₂⟩ := hV.velocity_le hP hY₂ le_rfl hx
    exact ⟨h₀.trans ratio, h₁.trans radial,
      (h₂ 0 0).trans strain⟩
  · have hH :=
      FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show x ∈ upperHalfPlane from hx.1.2)
    refine ⟨((hP.contDiffOn_numericalVelocity k).contDiffAt hH).differentiableAt one_ne_zero,
      fun i ↦ ?_⟩
    rw [partialDeriv_numericalVelocity hx.1.2]
    exact ((hV.velocity_le hP hY₂ le_rfl hx).2.2 i k).trans (grad i k)

/-- At a small separated endpoint, a retained mesh quotient or the polar height at its
partner gives the component price per unit gap. No global mask coverage is assumed. -/
theorem partner_le_of_mesh_or_polar {p q : ℝ^2} {s ρ factor : ℝ} (k : Fin 2)
    (hp : p ∈ quadrant) (hq : q ∈ quadrant) (hs0 : p 0 < s) (hs1 : p 1 < s)
    (hd : ρ ≤ ‖p - q‖) (hf : 1 ≤ factor) (hs : √2 * s ≤ (factor - 1) * ρ)
    (hY : 0 < Y) (hα : P.farFieldExponent ≤ 0)
    (mesh : q ∈ boxRegion Y → |P.numericalVelocity q k| ≤ a.ratio k * ‖q‖)
    (polar : q ∈ farRegion Y → |P.numericalVelocity q k| ≤
      a.value k * ‖q‖ ^ (1 + P.farFieldExponent)) :
    |P.numericalVelocity q k| ≤
      (factor * max (a.ratio k) (a.value k * Y ^ P.farFieldExponent)) * ‖p - q‖ := by
  apply PDE.Analysis.abs_le_gap_of_radial_partner hp.1 hp.2 hs0 hs1 hq.1 hd hf hs
  obtain inside | outside := mem_boxRegion_or_mem_farRegion (Y := Y) hq
  · exact (mesh inside).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have hr := lt_norm_of_mem_farRegion outside
    have hqpos := hY.trans hr
    have height := polar outside
    have hval := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans height)
      (Real.rpow_pos_of_pos hqpos _)
    rw [add_comm 1, Real.rpow_add hqpos, Real.rpow_one, ← mul_assoc] at height
    exact height.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hY hr.le hα) hval).trans
        (le_max_right _ _)) hqpos.le)


/-- For a separated pair with one endpoint in the inner box, the nominal velocity increment
is at most the component price times the gap, Supplement I (8.68). Two exterior endpoints
use the directional derivatives. At a small endpoint use either the observed increment or
the height prefix and the partner price. Polar estimates cover the path beyond the mesh. -/
theorem separatedPair (hP : P.Spec) (hV : ProfileVelocityBounds P a bF Y Y₂)
    (mesh : ProfileVelocityMesh P a bS Y Y₂) (hρ : 0 < bS.separation)
    (hY : 0 < Y) (hcut : Y₂ ≤ Y) : bS.IsVelocityLipschitz P Y₂ := by
  intro x z hxz k
  set α := P.farFieldExponent with hα_def
  have hα0 : α ≤ 0 := by linarith [hP.farFieldExponent_mem.2]
  have rev : IsSeparatedPair bS.separation Y₂ z x :=
    ⟨hxz.2.1, hxz.1, by simpa only [norm_sub_rev z x] using hxz.2.2.1, hxz.2.2.2.symm⟩
  refine (PDE.Analysis.abs_sub_le_of_switch_prices (f := fun y ↦ P.numericalVelocity y k)
    (A := fun j ↦ max (a.boxGradient j k) (a.gradient j k * Y ^ α)) (s := a.smallSide)
    (B := a.near k) (W := a.partnerFactor * max (a.ratio k) (a.value k * Y ^ α)) hρ ?_ ?_ ?_
    hxz.1.1 hxz.1.2 hxz.2.1.1 hxz.2.1.2 hxz.2.2.1 (mesh.separated k)
    (fun h0 h1 ↦ mesh.ratio_le x z hxz h0 h1 k) (fun h0 h1 ↦ mesh.ratio_le z x rev h0 h1 k))
  · intro y _ hy1 _
    have hH :=
      FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show y ∈ upperHalfPlane from hy1)
    exact ((hP.contDiffOn_numericalVelocity k).contDiffAt hH).differentiableAt one_ne_zero
  · intro y hy0 hy1 hs i
    rw [partialDeriv_numericalVelocity hy1]
    by_cases hb : y ∈ boxRegion Y
    · exact (mesh.boxGradient_le y hb hs i k).trans (le_max_left _ _)
    · have hy := (mem_boxRegion_or_mem_farRegion (Y := Y) ⟨hy0, hy1⟩).resolve_left hb
      have h := abs_le_mul_rpow_of_le hY (lt_norm_of_mem_farRegion hy).le hα0
        (hV.gradient_le hP y (mem_farRegion_of_le hcut hy) i k)
      exact h.trans (le_max_right _ _)
  · intro y hy0 hy1 hs0 hs1
    exact mesh.near_le y ⟨hy0, hy1⟩ hs0 hs1 k

end ProfileVelocityBounds

end ProfileVelocity

/-! ### The certificates of the whole quadrant -/

section Glue

variable {P : FrozenProfile} {br : ResidualBudget} {bf : ForcingBudget}
  {A : VelocityApproximation} {v : VelocityBudget A} {rate Y Y₂ : ℝ} {b : StabilityTables}
  {bF : FarFieldBudget} {bS : SeparatedPairBudget} {bP : FarPairBudget}

private theorem mem_farRegion_of_not_mem {x : ℝ^2} (hx : x ∈ quadrant) (h : x ∉ boxRegion Y) :
    x ∈ farRegion Y :=
  (mem_boxRegion_or_mem_farRegion hx).resolve_left h

private theorem le_glueOffDiagonal {c cap : ℝ} (h : c ≤ farOffDiagonal P A v rate Y₂ bP) :
    c ≤ max cap (farOffDiagonal P A v rate Y₂ bP) := h.trans (le_max_right _ _)

private theorem boxCap_bounds (spec : P.Spec)
    (hB : BoxCertificates P br bf A v rate b Y bS.separation) :
    b.offDiagonalBound ≤ b.boxCap P br bf rate Y ∧
      ∀ (w : SupWeight) (x : ℝ^2), x ∈ boxRegion Y →
        (w.observation P br bf b x).forcing energyThreshold w.forcingScale rate ≤
          b.boxCap P br bf rate Y := by
  obtain ⟨cap, bound⟩ := SupWeight.exists_forcing_cap spec br bf b rate (boxRegion Y)
    (fun _ hx ↦ hx.1) (fun w _ hx ↦ hB.onePointPaid w hx)
  have bounded : BddAbove {price | ∃ (w : SupWeight) (x : ℝ^2), x ∈ boxRegion Y ∧
      price = (w.observation P br bf b x).forcing energyThreshold w.forcingScale rate} := by
    refine ⟨cap, ?_⟩
    rintro _ ⟨w, x, hx, rfl⟩
    exact bound w x hx
  exact ⟨le_csSup (bounded.insert _) (Set.mem_insert _ _), fun w x hx ↦
    le_csSup (bounded.insert _) (Set.mem_insert_of_mem _ ⟨w, x, hx, rfl⟩)⟩

private theorem pairAllocation (hB : BoxCertificates P br bf A v rate b Y bS.separation)
    (i : Fin 3) {x z : ℝ^2} (h : IsBoxPair Y bS.separation x z) (ho : x 0 ≤ z 0) (hne : x ≠ z) :
    let row := b.pairObservation P A v i x z
    let entries := b.pairEntries P A v rate i x z
    row.damp ≤ entries.1 ∧ row.linear ≤ entries.2 ∧
      rate * energyThreshold ≤ -entries.1 * energyThreshold - entries.2 - row.nonlinear ∧
      entries.2 + row.nonlinear = row.forcing energyThreshold 1 rate := by
  let row := b.pairObservation P A v i x z
  obtain ⟨hd, hl, hn, paid⟩ := row.covers energyThreshold 1 rate energyThreshold_pos
    zero_lt_one (hB.holder i x z h ho hne)
  have keep : row.allocatedNonlinear energyThreshold 1 rate = row.nonlinear := by
    simp [row, PDE.Analysis.WeightedAllowance.allocatedNonlinear, PDE.Analysis.jointNonlinear,
      PDE.Analysis.selectAllowance, StabilityTables.pairObservation]
  rw [keep] at hl
  simp only [StabilityTables.pairEntries, ite_eq_left (And.intro ho hne)]
  refine ⟨hd, hl, ?_, sub_add_cancel ..⟩
  simpa only [sub_sub, sub_add_cancel, one_mul] using paid

private theorem compactTotal_le_cap (spec : P.Spec)
    (hB : BoxCertificates P br bf A v rate b Y bS.separation) (i : Fin 3) {x z : ℝ^2}
    (h : IsBoxPair Y bS.separation x z) (ho : x 0 ≤ z 0) (hne : x ≠ z) :
    (b.pairObservation P A v i x z).forcing energyThreshold 1 rate ≤
      sSup (b.compactPairCosts P A v rate Y bS.separation) := by
  obtain ⟨upper, _, bound⟩ := spec.exists_abs_holderDampingCoefficient_le
  have mem : (b.pairObservation P A v i x z).forcing energyThreshold 1 rate ∈
      b.compactPairCosts P A v rate Y bS.separation := by
    unfold StabilityTables.compactPairCosts
    apply Set.mem_insert_of_mem
    exact ⟨i, x, z, h, ho, hne, rfl⟩
  apply le_csSup _ mem
  refine ⟨max b.offDiagonalBound ((upper - rate) * energyThreshold), ?_⟩
  rintro price (rfl | ⟨j, y, w, inside, order, distinct, rfl⟩)
  · exact le_max_left _ _
  · apply le_trans _ (le_max_right _ _)
    have base : (if b.basePoint j y w then y else w) ∈ quadrant := by
      split <;> first | exact inside.1.1 | exact inside.2.1.1
    have hd := (abs_le.mp (bound j _ base y inside.1.1 w inside.2.1.1 distinct)).1
    simpa only [div_one] using (b.pairObservation P A v j y w).forcing_le energyThreshold 1 rate
      energyThreshold_nonneg zero_lt_one (hB.holder j y w inside order distinct) hd

private theorem boxAllocation (hB : BoxCertificates P br bf A v rate b Y bS.separation)
    (w : SupWeight) {x : ℝ^2} (hx : x ∈ boxRegion Y) :
    let row := w.observation P br bf b x
    let total := row.forcing energyThreshold w.forcingScale rate
    let nonlinear := row.allocatedNonlinear energyThreshold w.forcingScale rate
    let damping := row.allocatedDamp energyThreshold w.forcingScale rate
    row.damp ≤ damping ∧ row.linear ≤ total - nonlinear ∧ row.nonlinear ≤ nonlinear ∧
      rate * energyThreshold ≤ -damping * energyThreshold - w.forcingScale * total :=
  (w.observation P br bf b x).covers energyThreshold w.forcingScale rate energyThreshold_pos
    w.forcingScale_pos (hB.onePointPaid w hx)

/-- **The final inequalities on the whole quadrant**: from the inequalities on the box
(`BoxCertificates`), the far-field certificate of the pointwise conditions, the separated-pair and
the far-pair certificates, and nonnegative forcing tables, the glued tables satisfy
`InequalityCertificates`. This reduces (D.4), (D.6), (D.10) and (D.16) on the whole quadrant,
which the bootstrap uses, to the box and to finitely many numbers and per-point tables. Proof:
field by field. On the box and on its close pairs every field is a field of `BoxCertificates`.
Beyond the box the glued damping tables are the damping coefficients, and the inequalities are
`FarFieldCertificates.decay_le`, `FarFieldCertificates.axis_le` and
`FarFieldCertificates.grow_le` at the points, `SeparatedPairCertificates.holder` on the
separated pairs and `FarPairCertificates.holder_le` on the far pairs. The common bound is the
larger of the box bound and `farOffDiagonal`. -/
theorem inequalityCertificates_glue (spec : P.Spec)
    (hB : BoxCertificates P br bf A v rate b Y bS.separation)
    (hF : FarFieldCertificates P br bf bF rate Y)
    (hS : SeparatedPairCertificates P A v bS rate Y Y₂)
    (hP : FarPairCertificates P A v bP rate Y₂) (hvF : bF.IsVelocityBound P Y)
    (hbf : bf.Nonneg) :
    InequalityCertificates P rate (b.glue P br bf A v rate Y Y₂ bS bP) := by
  have hcover := hS.cover
  have hρ0 := hS.separation_pos.le
  obtain ⟨_, cap⟩ := boxCap_bounds spec hB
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
    · exact (boxAllocation hB (.decay i) h).1
    · exact le_rfl
  · intro x hx
    simp only [StabilityTables.glue]
    split_ifs with h
    · exact (boxAllocation hB .axis h).1
    · exact le_rfl
  · intro i x hx
    simp only [StabilityTables.glue]
    split_ifs with h
    · exact (boxAllocation hB (.grow i) h).1
    · exact le_rfl
  -- the two-point damping table: off the box pairs it is the two-point damping with base point `x`
  · intro i x hx z hz hxz₀ hxz
    by_cases h : IsBoxPair Y bS.separation x z
    · simp only [StabilityTables.glue, h, ↓reduceIte]
      exact (pairAllocation hB i h hxz₀ hxz).1
    · simp only [StabilityTables.glue, h, ↓reduceIte]
      exact le_rfl
  -- (D.4): the inequality of the box on the box, the far-field inequality of the bounds beyond it
  · intro i x hx
    simp only [StabilityTables.glue]
    split_ifs with h
    · rw [sub_sub, sub_add_cancel]
      have paid := (boxAllocation hB (.decay i) h).2.2.2
      rw [show (SupWeight.decay i).forcingScale = 1 from rfl, one_mul] at paid
      exact paid
    · exact hF.decay_le hvF hbf i (mem_farRegion_of_not_mem hx h)
  -- (D.6), in the same way
  · intro x hx
    simp only [StabilityTables.glue]
    split_ifs with h
    · rw [sub_add_cancel]
      exact (boxAllocation hB .axis h).2.2.2
    · exact hF.axis_le hvF hbf (mem_farRegion_of_not_mem hx h)
  -- (D.10): beyond the box the glued nonlinear table is the scaled bound divided by `μ_{g,i}`
  · intro i x hx
    simp only [StabilityTables.glue]
    split_ifs with h
    · rw [sub_add_cancel]
      exact (boxAllocation hB (.grow i) h).2.2.2
    · have h' := hF.grow_le hvF hbf i (mem_farRegion_of_not_mem hx h)
      have hμ := growScale_pos i
      rw [mul_add, mul_div_cancel₀ _ hμ.ne']
      linarith
  -- (D.16): the box pairs, the separated pairs and the far pairs, which cover all pairs
  · intro i x hx z hz hxz₀ hxz
    simp only [StabilityTables.glue]
    split_ifs with h hsep
    · exact (pairAllocation hB i h hxz₀ hxz).2.2.1
    · exact hS.holder i x z hsep hxz₀ hxz
    · rcases isBoxPair_or_isSeparatedPair_or_far hcover hρ0 hx hz with h' | h' | h'
      · exact absurd h' h
      · exact absurd h' hsep
      · exact hP.holder i x h'.1 z h'.2 hxz₀ hxz
  -- the common bound `M`: the bound of the box on the box, one of the far-field numbers beyond it
  · refine ⟨fun i x hx ↦ ⟨?_, ?_⟩, fun x hx ↦ ?_, fun i x hx z hz hxz₀ hxz ↦ ?_⟩
    · simp only [StabilityTables.glue]
      split_ifs with h
      · rw [sub_add_cancel]
        exact (cap (.decay i) x h).trans ((le_max_left _ _).trans (le_max_left _ _))
      · have hx' := mem_farRegion_of_not_mem hx h
        refine le_glueOffDiagonal ?_
        refine le_trans ?_ (le_max_left _ _)
        exact (hF.decayTotal_le hvF hbf i hx').trans
          (le_max3 (fun i ↦ P.exteriorAllowance i (decayDegree i) rate 1) i)
    · simp only [StabilityTables.glue]
      split_ifs with h
      · rw [sub_add_cancel]
        exact (cap (.grow i) x h).trans ((le_max_left _ _).trans (le_max_left _ _))
      · have hx' := mem_farRegion_of_not_mem hx h
        refine le_glueOffDiagonal ?_
        refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
        exact (hF.growTotal_le hvF hbf i hx').trans
          (le_max3 (fun i ↦ P.exteriorAllowance i (growDegree i) rate (growScale i)) i)
    · simp only [StabilityTables.glue]
      split_ifs with h
      · rw [sub_add_cancel]
        exact (cap .axis x h).trans ((le_max_left _ _).trans (le_max_left _ _))
      · have hx' := mem_farRegion_of_not_mem hx h
        refine le_glueOffDiagonal ?_
        refine le_trans ?_ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        exact hF.axisTotal_le hvF hbf hx'
    · simp only [StabilityTables.glue]
      split_ifs with h hsep
      · change (b.pairEntries P A v rate i x z).2 + (b.pairObservation P A v i x z).nonlinear ≤ _
        rw [(pairAllocation hB i h hxz₀ hxz).2.2.2]
        exact (compactTotal_le_cap spec hB i h hxz₀ hxz).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      · refine le_glueOffDiagonal ?_
        refine le_trans ?_ ((((le_max_left _ _).trans (le_max_right _ _)).trans
          (le_max_right _ _)).trans (le_max_right _ _))
        exact P.pairCost_le_holderAllowance spec i hx hz hxz (hS.holder i x z hsep hxz₀ hxz)
      · rcases isBoxPair_or_isSeparatedPair_or_far hcover hρ0 hx hz with h' | h' | h'
        · exact absurd h' h
        · exact absurd h' hsep
        · refine le_glueOffDiagonal ?_
          refine le_trans ?_ ((((le_max_right _ _).trans (le_max_right _ _)).trans
            (le_max_right _ _)).trans (le_max_right _ _))
          exact P.exteriorPairCost_le_cap spec hP.holder (Set.mem_insert_of_mem _
            ⟨i, x, h'.1, z, h'.2, hxz₀, hxz, rfl⟩)

/-- **The decaying-weight links on the whole quadrant** for the glued tables: the glued tables
`linearDecay`, `nonlinearDecay`, `linearAxis` and `nonlinearAxis` dominate the bounds (D.2), (D.3)
and (D.5) at every point of the quadrant, if the tables of the box do so on the box. The
estimates of the forcing in the decaying weights take this hypothesis on the whole quadrant.
Proof: transfer between the two entries on the box. Beyond it the table is the bound
itself. -/
theorem decayingWeightLinks_glue (hB : BoxCertificates P br bf A v rate b Y bS.separation) :
    DecayingWeightLinks P br bf (b.glue P br bf A v rate Y Y₂ bS bP) := by
  refine ⟨fun i x hx ↦ ?_, fun i x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
    simp only [StabilityTables.glue] <;> split_ifs with h
  · exact (boxAllocation hB (.decay i) h).2.1
  · exact le_rfl
  · exact (boxAllocation hB (.decay i) h).2.2.1
  · exact le_rfl
  · exact (boxAllocation hB .axis h).2.1
  · exact le_rfl
  · exact (boxAllocation hB .axis h).2.2.1
  · exact le_rfl

/-- **The growing-weight links on the whole quadrant** for the glued tables, with nonnegative
forcing tables: the glued tables `linearGrow` and `nonlinearGrow` dominate the bounds (D.7) and
(D.9) at every point of the quadrant, if the tables of the box do so on the box. The estimates
of the forcing in the growing weights take this hypothesis on the whole quadrant. Proof: on the
box both prices fit after transfer. Beyond the box the linear table is the bound, and
`μ_{g,i}` times the glued nonlinear table is the scaled bound. -/
theorem growingWeightLinks_glue (hB : BoxCertificates P br bf A v rate b Y bS.separation)
    (hbf : bf.Nonneg) : GrowingWeightLinks P br bf (b.glue P br bf A v rate Y Y₂ bS bP) := by
  refine ⟨hbf, fun i x hx ↦ ?_, fun i x hx ↦ ?_⟩ <;>
    simp only [StabilityTables.glue] <;> split_ifs with h
  · exact (boxAllocation hB (.grow i) h).2.1
  · exact le_rfl
  · have paid := (div_le_iff₀ (growScale_pos i)).mp
      ((boxAllocation hB (.grow i) h).2.2.1)
    exact paid.trans_eq (mul_comm _ _)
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
    HolderLinearCertificates P A v (b.glue P br bf A v rate Y Y₂ bS bP) := by
  refine ⟨hγ, fun i x hx z hz hxz₀ hxz ↦ ?_⟩
  simp only [StabilityTables.glue]
  split_ifs with h
  · exact (pairAllocation hB i h hxz₀ hxz).2.1
  · exact le_rfl

/-- **The nonlinear Hölder link for the glued tables**: the bound of a nonlinear Hölder budget
`bh` is below the glued nonlinear table on all ordered pairs if it is below the box table on the
box pairs, below `separatedNonlinearHolder` on the separated pairs and below the exterior charge
on the far pairs. With this link the nonlinear Hölder forcing is within the glued table once its
pieces are within the tables of `bh` (`FrozenProfile.holderNonlinearForcing_le`). Proof: the glued
nonlinear table is defined by these three cases, and a pair that is neither a box pair nor a
separated pair is a far pair (`isBoxPair_or_isSeparatedPair_or_far`). -/
theorem nonlinearHolderCertificates_glue {bh : NonlinearHolderBudget}
    (hcover : Y₂ + bS.separation ≤ Y) (hρ : 0 ≤ bS.separation)
    (hbox : ∀ j x z, IsBoxPair Y bS.separation x z → x 0 ≤ z 0 → x ≠ z →
      bh.bound j x z ≤ b.nonlinearHolder j x z)
    (hsep : ∀ j x z, IsSeparatedPair bS.separation Y₂ x z → x 0 ≤ z 0 → x ≠ z →
      bh.bound j x z ≤ bS.nonlinear j x z)
    (hfar : ∀ j x z, x ∈ farRegion Y₂ → z ∈ farRegion Y₂ → x 0 ≤ z 0 → x ≠ z →
      bh.bound j x z ≤ bP.nonlinear j x z) :
    NonlinearHolderCertificates bh (b.glue P br bf A v rate Y Y₂ bS bP) := by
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

/-- The exterior one-point caps follow from the polar comparisons; the physical separated
margin needs no independent numerical velocity modulus. -/
theorem profileVelocity_bounds (hP : P.Spec) (C : Certificates P D B) :
    B.farField.IsVelocityBound P B.boxEdge := by
  have inner := C.separatedPair.inner_pos
  have outer : B.innerEdge ≤ B.boxEdge := by
    linarith [C.separatedPair.cover, C.separatedPair.separation_pos]
  exact C.profileVelocity.farField hP (inner.trans_le outer) outer

/-- **The final inequalities of the bundle** on the whole quadrant, (D.4), (D.6), (D.10), (D.16):
the tables `B.stability` satisfy `InequalityCertificates` with the rate `B.rate`. The bootstrap
`FrozenProfile.Spec.energy₄_lt_of_isBootstrapState` takes the margin `λ E_*` of the one-point and
Hölder components from this statement. Proof: `B.stability` is the glued tables
(`FiniteRankData.Spec.stability_eq`), so this is `inequalityCertificates_glue` with the fields
`box`, `farField`, `separatedPair` and `farPair` of the numerical bounds, the nonnegativity of
the forcing tables `forcing_nonneg` and the bounds of the profile velocity
`profileVelocity_bounds`. -/
theorem inequality (hP : P.Spec) (C : Certificates P D B) :
    InequalityCertificates P B.rate B.stability := by
  have hvF := C.profileVelocity_bounds hP
  rw [C.stability_eq]
  exact inequalityCertificates_glue hP C.box C.farField C.separatedPair C.farPair hvF
    C.forcing_nonneg

/-- **The decaying-weight links of the bundle**, (D.2), (D.3), (D.5): the tables `B.stability`
dominate the bounds of the forcing in the decaying weights and in the axis weight at every point
of the quadrant. The bootstrap uses them for the decaying-weight and axis components
(`decayBudget`, `axisBudget`). Proof: `decayingWeightLinks_glue` for the glued tables, with the
field `box` of the numerical bounds. -/
theorem decayingWeight (C : Certificates P D B) :
    DecayingWeightLinks P (B.residual P) B.forcing B.stability := by
  rw [C.stability_eq]
  exact decayingWeightLinks_glue C.box

/-- **The growing-weight links of the bundle**, (D.7), (D.9), with nonnegative forcing tables: the
tables `B.stability` dominate the bounds of the forcing in the growing weights at every point of
the quadrant. The bootstrap uses them for the growing-weight components (`growBudget`). Proof:
`growingWeightLinks_glue` for the glued tables, with the field `box` of the numerical bounds and
the nonnegativity of the forcing tables `forcing_nonneg`. -/
theorem growingWeight (C : Certificates P D B) :
    GrowingWeightLinks P (B.residual P) B.forcing B.stability := by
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
`nonlinearHolderCertificates_glue` uses the three regional allocations and the covering
and separation conditions
`Y₂ + ρ ≤ Y` and `ρ > 0` of the separated-pair certificate. -/
theorem nonlinearHolder (C : Certificates P D B) :
    NonlinearHolderCertificates (B.nonlinearHolder P) B.stability := by
  rw [C.stability_eq]
  exact nonlinearHolderCertificates_glue C.separatedPair.cover
    C.separatedPair.separation_pos.le (fun j _x _z pair ordered distinct ↦
      B.boxInput.le_withCompactCharge (B.nonlinearHolder P).bound j pair ordered distinct)
    (fun j _x _z pair ordered distinct ↦ le_chargeOnOrderedPairs
      (region := IsSeparatedPair B.separatedPair.separation B.innerEdge) B.separatedPair.nonlinear
      (B.nonlinearHolder P).bound j pair ordered distinct)
    (fun j _x _z hx hz ordered distinct ↦ le_chargeOnOrderedPairs
      (region := fun x z ↦ x ∈ farRegion B.innerEdge ∧ z ∈ farRegion B.innerEdge)
      B.farPairInput.nonlinear (B.nonlinearHolder P).bound j ⟨hx, hz⟩ ordered distinct)

end Certificates

end Boussinesq.BoundaryBlowup
