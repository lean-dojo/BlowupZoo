module

public import BoussinesqBlowup.Boundary.Stability.FiniteRadius.Formal.SeparatedMesh
public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.Separated
import BoussinesqBlowup.Boundary.Analysis.HolderGap

/-!
# The two endpoint prices versus the first damping base

## Motivation
Does centering both endpoint charges at the final radial degree pay the first-base damping?

## The idea
Subtract the reference damping before taking the two endpoint absolute values. This leaves a
specific signed difference at the first base. Use the finite-square estimate on the endpoint
sum and the same direction for both movement terms.

## Main results
* `separatedBaseDebt_le` (all): the sharp uniform-in-the-partner correction.
* `SeparatedWriterRow.margin` (all): the signed large-distance test with the two endpoints.
* `SeparatedPairCertificates.of_writerRows` (all): the certificate at the shorter last mesh side.

## Relations
Uses `holderGap_mul_add_le_separated_mesh` and expands `FrozenProfile.dampingDifferenceBound`.
The conclusion is `SeparatedPairCertificates.holder` at the actual nominal motion. The
optional endpoint estimate uses `SeparatedEndpointBudget` instead.

## What stays open
Neither the first-base excess nor the numerical value of the positive rate is certified here.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open PDE.Analysis

/-- Difference between the first-base damping price and the two centered endpoint charges. -/
def separatedBaseDebt (first partner firstWeight partnerWeight : ℝ) : ℝ :=
  first + partnerWeight * |first - partner| - firstWeight * |first| - partnerWeight * |partner|

/-- Sharp in the other endpoint (take it to be zero): the same two endpoint weights need not
pay the first-base price, even when they price both endpoint damping deviations separately. -/
theorem separatedBaseDebt_le (first partner firstWeight : ℝ) {partnerWeight : ℝ}
    (hw : 0 ≤ partnerWeight) :
    separatedBaseDebt first partner firstWeight partnerWeight ≤
      first + (partnerWeight - firstWeight) * |first| := by
  unfold separatedBaseDebt
  linarith only [mul_le_mul_of_nonneg_left (abs_sub first partner) hw]

/-- A universal no-overshoot claim on the two damping values has an exact weight criterion. -/
theorem separatedBaseDebt_nonpos_iff (firstWeight : ℝ) {partnerWeight : ℝ}
    (hw : 0 ≤ partnerWeight) :
    (∀ first partner, separatedBaseDebt first partner firstWeight partnerWeight ≤ 0) ↔
      1 + partnerWeight ≤ firstWeight := by
  constructor
  · intro hall
    simpa [separatedBaseDebt, sub_nonpos] using hall 1 0
  · intro h first partner
    apply (separatedBaseDebt_le first partner firstWeight hw).trans
    linarith only [le_abs_self first, mul_le_mul_of_nonneg_right h (abs_nonneg first)]

/-- One component of the large-distance writer. Mesh cells are in the retained rectangle;
the two direction charts use the 400 consecutive bins, not 400 independent coordinate bounds. -/
structure SeparatedWriterRow (cells : Type) where
  principal : ℝ
  scale : ℝ
  lower : cells → ℝ
  upper : cells → ℝ
  ratio : cells → ℝ
  pointCost : cells → ℝ
  spatial : ℝ
  velocity : Fin 2 → ℝ
  motionKnots : Fin 401 → ℝ
  gapKnots : Fin 101 → ℝ
  gap : ℝ^2 → ℝ
  gapDerivativeRatio : Fin 2 → ℝ^2 → ℝ
  exteriorHeight : ℝ
  residualHeight : ℝ

namespace SeparatedWriterRow

variable {cells : Type} [Fintype cells] [Nonempty cells] (row : SeparatedWriterRow cells)

/-- The maximum is taken after adding the two costs on the same spatial cell. -/
def meshHeight : ℝ := Finset.univ.sup' Finset.univ_nonempty fun cell ↦
  row.scale * row.ratio cell *
    max |row.upper cell - row.principal| |row.lower cell - row.principal| +
      row.scale * row.pointCost cell

/-- Both velocity components multiply the gap derivatives of the same direction bin. -/
def movementAt (bin : Bool × Fin 400) : ℝ :=
  let lower := directionCorner bin.1 (row.motionKnots bin.2.castSucc)
  let upper := directionCorner bin.1 (row.motionKnots bin.2.succ)
  (-(row.spatial / 2)) + row.velocity 0 * (‖upper‖ * |row.gapDerivativeRatio 0 lower|) +
    row.velocity 1 * (‖upper‖ * |row.gapDerivativeRatio 1 lower|)

/-- Only the sum at one bin is maximized. -/
def movement : ℝ := Finset.univ.sup' Finset.univ_nonempty row.movementAt

/-- The two 100-bin gap charts are separate from the two 400-bin movement charts. -/
def gapCap : ℝ := Finset.univ.sup' Finset.univ_nonempty fun bin : Bool × Fin 100 ↦
  row.gap (directionCorner bin.1 (row.gapKnots bin.2.castSucc)) *
    √‖directionCorner bin.1 (row.gapKnots bin.2.succ)‖

omit [Fintype cells] [Nonempty cells] in
/-- The first vertical bin already covers the physical cap if its lower-corner gap pays
the physical vertical value. The upper corner has one coordinate equal to one. -/
theorem physicalGap_le (j : Fin 3)
    (axis : holderGapBound j ≤ row.gap (directionCorner false (row.gapKnots 0))) :
    holderGapBound j ≤ row.gapCap := by
  let upper := directionCorner false (row.gapKnots (0 : Fin 100).succ)
  have norm : 1 ≤ ‖upper‖ := by
    simpa [upper, directionCorner] using EuclideanSpace.abs_apply_le_norm upper (1 : Fin 2)
  have positive := (holderGap_nonneg j _ : 0 ≤ holderGapBound j).trans axis
  apply axis.trans ((le_mul_of_one_le_right positive (Real.one_le_sqrt.mpr norm)).trans ?_)
  unfold gapCap
  exact Finset.le_sup' (fun bin : Bool × Fin 100 ↦
    row.gap (directionCorner bin.1 (row.gapKnots bin.2.castSucc)) *
      √‖directionCorner bin.1 (row.gapKnots bin.2.succ)‖) (Finset.mem_univ (false, 0))

omit [Fintype cells] [Nonempty cells] in
/-- A finite joint comparison pays the nominal supremum and the perturbative modulus. It
does not require separating the two velocity budgets inside the writer's maximum. -/
theorem splitMotion_le (P : FrozenProfile) (b : SeparatedEndpointBudget) (j : Fin 3) {extra : ℝ}
    (mono : Monotone row.motionKnots) (first : row.motionKnots 0 = 0)
    (last : row.motionKnots (Fin.last 400) = 1) (bins : ∀ bin : Bool × Fin 400,
      let lower := directionCorner bin.1 (row.motionKnots bin.2.castSucc)
      let upper := directionCorner bin.1 (row.motionKnots bin.2.succ)
      (-(P.spatialRate / 2)) + holderGapRateModulus j lower b.velocityLipschitz * ‖upper‖ +
        b.gapModulus j ≤ row.movementAt bin + extra) :
    b.gapDamping P j + b.gapModulus j ≤ row.movement + extra := by
  have cap := separatedGapPrice_le_of_chart (n := 399) j b.velocityLipschitz mono first last
    (bound := row.movement + extra + P.spatialRate / 2 - b.gapModulus j) (by
      intro chart idx
      have paid := bins (chart, idx)
      have le := Finset.le_sup' row.movementAt (Finset.mem_univ (chart, idx))
      change row.movementAt (chart, idx) ≤ row.movement at le
      dsimp only at paid
      linarith only [paid, le])
  unfold SeparatedPairGeometry.gapDamping
  linarith only [cap]

/-- The far residual is normalized at the last common mesh knot, not at the inner edge. -/
def endpointCost (outer inner : ℝ) : ℝ := max (2 * row.meshHeight * row.gapCap / √5000)
  (row.gapCap * (row.meshHeight / √outer +
    (row.exteriorHeight + row.scale * row.residualHeight / √outer)) / √(1 - √2 * inner / outer))

/-- The endpoint estimate can reverse the endpoints when the second is inner. This does not
reverse the principal or change the gap used by the consumer. -/
theorem endpoints_le {outer inner : ℝ} (hi : 0 < inner) (hY : √2 * inner < outer)
    (j : Fin 3) {x z : ℝ^2} (pair : IsSeparatedPair 5000 inner x z) {height : ℝ^2 → ℝ}
    (hg : holderGapBound j ≤ row.gapCap) (hm : 0 ≤ row.meshHeight) (hn : 0 ≤ row.exteriorHeight)
    (hf : 0 ≤ row.scale * row.residualHeight) (positive : ∀ y ∈ quadrant, 0 ≤ height y)
    (mesh : ∀ y ∈ boxRegion outer, height y ≤ row.meshHeight)
    (exterior : ∀ y ∈ farRegion outer,
      (height y - row.scale * row.residualHeight) / √‖y‖ ≤ row.exteriorHeight) :
    holderGap j (x - z) * (height x + height z) ≤ row.endpointCost outer inner := by
  have ho : 0 < outer := (mul_pos (Real.sqrt_pos.2 (by norm_num)) hi).trans hY
  have hfactor : √(SeparatedPairBudget.farFactor outer inner) = 1 / √(1 - √2 * inner / outer) := by
    conv_rhs => lhs; rw [← Real.sqrt_one]
    rw [← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1)]
    congr 1
    unfold SeparatedPairBudget.farFactor
    field_simp [ho.ne', (sub_pos.2 hY).ne']
  have raw := fun {p q} (hp : p ∈ boxRegion inner) (hq : q ∈ quadrant) (hs : 5000 ≤ ‖p - q‖) ↦
    holderGap_mul_add_le_separated_mesh hY (by norm_num : (0 : ℝ) < 5000) hf j hp hq hs
      positive mesh exterior
  obtain ⟨hx, hz, hs, hinner⟩ := pair
  have obs : holderGap j (x - z) * (height x + height z) ≤
      max (holderGapBound j / √5000 * (2 * row.meshHeight))
        (holderGapBound j * √(SeparatedPairBudget.farFactor outer inner) *
          (row.meshHeight / √outer +
            (row.exteriorHeight + row.scale * row.residualHeight / √outer))) := by
    rcases hinner with h | h
    · exact raw h hz hs
    · have hr := raw h hx (by rwa [norm_sub_rev])
      rwa [← neg_sub x z, holderGap_neg, add_comm (height z)] at hr
  refine obs.trans (max_le_max ?_ ?_)
  · calc _ = 2 * row.meshHeight * holderGapBound j / √5000 := by ring
         _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity))
           (Real.sqrt_nonneg _)
  · rw [hfactor]
    calc _ = holderGapBound j * (row.meshHeight / √outer +
                (row.exteriorHeight + row.scale * row.residualHeight / √outer)) /
              √(1 - √2 * inner / outer) := by ring
         _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hg (by positivity))
           (Real.sqrt_nonneg _)

/-- The centered endpoint charge, before multiplication by the pair's gap. -/
def endpointHeight (P : FrozenProfile) (j : Fin 3) (other : ℝ^2 → ℝ) (y : ℝ^2) : ℝ :=
  other y + holderScale j * holderWeightRatio j y *
    |P.dampingCoefficient j (holderWeight j) y - row.principal|

/-- Physical energy not allocated to the principal, motion and two endpoint charges. -/
def unallocated (P : FrozenProfile) (A : VelocityApproximation) (v : VelocityBudget A)
    (j : Fin 3) (x z : ℝ^2) (other : ℝ^2 → ℝ) (motion nonlinear : ℝ) : ℝ :=
  let deviation y := P.dampingCoefficient j (holderWeight j) y - row.principal
  let gap := holderGap j (x - z)
  let weight y := holderScale j * gap * holderWeightRatio j y
  (motion - row.movement + separatedBaseDebt (deviation x) (deviation z) (weight x) (weight z) -
    gap * (other x + other z)) * energyThreshold + holderScale j *
    (gap * P.nonlocalHolderBound A v j x z energyThreshold +
      P.localHolderBound j x z energyThreshold) + nonlinear

omit [Fintype cells] [Nonempty cells] in
/-- With the sup alternatives at both endpoints only the first-base debt and the difference
of the full movement prices remain. The endpoint test pays a sum, not four suprema. -/
theorem unallocated_le_of_point_cost (P : FrozenProfile) (A : VelocityApproximation)
    (v : VelocityBudget A)
    (b : SeparatedEndpointBudget) (j : Fin 3) (x z : ℝ^2) (other : ℝ^2 → ℝ)
    (paid : holderScale j * (P.holderPointBound A v j x energyThreshold + b.nonlinearPoint j x +
      (P.holderPointBound A v j z energyThreshold + b.nonlinearPoint j z)) ≤
        (other x + other z) * energyThreshold) :
    let deviation y := P.dampingCoefficient j (holderWeight j) y - row.principal
    let weight y := holderScale j * holderGap j (x - z) * holderWeightRatio j y
    row.unallocated P A v j x z other (b.gapDamping P j)
      (separatedNonlinearHolder b.nonlinearPoint b.gapModulus j x z) ≤
      (b.gapDamping P j - row.movement + b.gapModulus j +
        separatedBaseDebt (deviation x) (deviation z) (weight x) (weight z)) * energyThreshold := by
  have gap := holderGap_nonneg j (x - z)
  have nloc : P.nonlocalHolderBound A v j x z energyThreshold ≤
      P.nonlocalSupBound A v j x energyThreshold + P.nonlocalSupBound A v j z energyThreshold :=
    min_le_right _ _
  have loc : P.localHolderBound j x z energyThreshold ≤ holderGap j (x - z) *
      (|P.couplingCoefficient j x| * holderWeightRatio (couplingIndex j) x +
       |P.couplingCoefficient j z| * holderWeightRatio (couplingIndex j) z) * energyThreshold :=
    min_le_right _ _
  unfold FrozenProfile.holderPointBound at paid
  dsimp only [unallocated, separatedNonlinearHolder]
  unfold holderWeightRatio at loc ⊢
  linarith only [mul_le_mul_of_nonneg_left nloc (mul_nonneg (holderScale_nonneg j) gap),
    mul_le_mul_of_nonneg_left loc (holderScale_nonneg j), mul_le_mul_of_nonneg_left paid gap]

/-- Pay the remaining physical terms and the exact recentering debt with the same scalar
remainder. The motion and nonlinear price are parameters so either regional glue can use it. -/
theorem margin (P : FrozenProfile) (A : VelocityApproximation) (v : VelocityBudget A)
    (j : Fin 3) (x z : ℝ^2) (other : ℝ^2 → ℝ) (motion nonlinear outer inner rate excess : ℝ)
    (receipt : rate + excess ≤ -row.principal - row.movement - row.endpointCost outer inner)
    (endpoint : let height := row.endpointHeight P j other
      holderGap j (x - z) * (height x + height z) ≤ row.endpointCost outer inner)
    (transfer : let height := row.endpointHeight P j other
      row.unallocated P A v j x z other motion nonlinear ≤
        (max 0 (row.endpointCost outer inner - holderGap j (x - z) * (height x + height z)) +
          excess) * energyThreshold) :
    rate * energyThreshold ≤ -(P.dampingCoefficient j (holderWeight j) x + motion) *
      energyThreshold - P.linearHolderBound A v j true x z energyThreshold - nonlinear := by
  have hr := mul_le_mul_of_nonneg_right receipt energyThreshold_nonneg
  dsimp only at transfer endpoint
  rw [max_eq_right (sub_nonneg.mpr endpoint)] at transfer
  dsimp only [endpointHeight, unallocated] at transfer
  unfold separatedBaseDebt at transfer
  rw [sub_sub_sub_cancel_right] at transfer
  simp only [FrozenProfile.linearHolderBound, FrozenProfile.dampingDifferenceBound, ite_true,
    holderWeightRatio] at transfer ⊢
  linarith only [hr, transfer]

end SeparatedWriterRow

/-- Use the shorter last mesh side for the endpoint estimate and the horizontal side in the
bundle. Only the two geometric upper edges increase; the ordered pair and its price do not. -/
theorem SeparatedPairCertificates.of_writerRows {cells : Type} [Fintype cells] [Nonempty cells]
    {P : FrozenProfile} {A : VelocityApproximation} {v : VelocityBudget A} {b : SeparatedPairBudget}
    {rate : ℝ} (radii : Fin 2 → Fin 748 → ℝ) (rows : Fin 3 → SeparatedWriterRow cells)
    (other : Fin 3 → ℝ^2 → ℝ) (excess : Fin 3 → ℝ) (separation : b.separation = 5000)
    (domain : SeparatedPairDomain b (min (radii 0 747) (radii 1 747)) (radii 0 729))
    (caps : ∀ j, holderGapBound j ≤ (rows j).gapCap ∧ 0 ≤ (rows j).meshHeight ∧
      0 ≤ (rows j).exteriorHeight ∧ 0 ≤ (rows j).scale * (rows j).residualHeight)
    (positive : ∀ j, ∀ y ∈ quadrant, 0 ≤ (rows j).endpointHeight P j (other j) y)
    (mesh : ∀ j, ∀ y ∈ boxRegion (min (radii 0 747) (radii 1 747)),
      (rows j).endpointHeight P j (other j) y ≤ (rows j).meshHeight)
    (exterior : ∀ j, ∀ y ∈ farRegion (min (radii 0 747) (radii 1 747)),
      ((rows j).endpointHeight P j (other j) y - (rows j).scale * (rows j).residualHeight) / √‖y‖ ≤
        (rows j).exteriorHeight)
    (receipt : ∀ j, rate + excess j ≤ -(rows j).principal - (rows j).movement -
      (rows j).endpointCost (min (radii 0 747) (radii 1 747)) (radii 0 729))
    (transfer : ∀ j x z, IsSeparatedPair b.separation (radii 0 729) x z → x 0 ≤ z 0 → x ≠ z →
      let row := rows j
      let height := row.endpointHeight P j (other j)
      row.unallocated P A v j x z (other j)
        (FrozenProfile.holderGapRate j (x - z) (P.numericalTransport x - P.numericalTransport z))
        (b.nonlinear j x z) ≤
          (max 0 (row.endpointCost (min (radii 0 747) (radii 1 747)) (radii 0 729) -
            holderGap j (x - z) * (height x + height z)) + excess j) * energyThreshold) :
    SeparatedPairCertificates P A v b rate (radii 0 747) (radii 0 729) := by
  have edge := min_le_left (radii 0 747) (radii 1 747)
  refine ⟨⟨domain.separation_pos, domain.cover.trans edge, domain.farFactor_pos.trans_le edge,
    domain.inner_pos⟩, ?_⟩
  intro j x z pair ordered distinct
  obtain ⟨hg, hm, hn, hf⟩ := caps j
  exact (rows j).margin P A v j x z (other j) _ _ _ _ _ _ (receipt j)
    ((rows j).endpoints_le domain.inner_pos domain.farFactor_pos j (separation ▸ pair) hg hm hn hf
      (positive j) (mesh j) (exterior j)) (transfer j x z pair ordered distinct)

end Boussinesq.BoundaryBlowup
