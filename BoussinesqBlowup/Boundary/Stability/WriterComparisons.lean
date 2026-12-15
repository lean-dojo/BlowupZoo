module

public import BoussinesqBlowup.Boundary.Interfaces.CellChecks
public import BoussinesqBlowup.Boundary.Interfaces.StrainBudget
public import BoussinesqBlowup.Boundary.Stability.FiniteRadius.Formal.FrozenAxis
public import BoussinesqBlowup.Boundary.Stability.NominalForcing.Formal.ExteriorMode

/-!
# The finite comparisons in the compact, exterior-axis and strain tests

## Motivation
What remains to check once a cell price bounds the physical quantity at its observation?

## The idea
Minimize the signed reserve after its debit on active records only. For the exterior axis,
square the two prices of the last square. For strain, sum upper masses on a cover and
charge the origin only once.

## Main results
* `CellChecks.boxCertificates_of_active_reserves` (all): one adjusted rate for points and pairs.
* `FrozenProfile.axisRow_of_squared_allowance` (all): one test for both exterior regions.
* `StrainBounds.joint_le_of_cell_masses` (all): one sum for each of the four strain slots.
* `FrozenProfile.nominalFiniteRankPrice_of_retained_min` (family): recover a sufficient
  forcing allowance from a combined price whose companion was subsequently minimized.

## Relations
Uses `CellChecks.boxCertificates`, `FrozenProfile.axisRow_of_square_tables` and
`MeasureTheory.lintegral_iUnion_le`. The conclusions are the existing certificate fields.

## What stays open
The debit, common-weight table enclosures and integrated cell prices are not numerical results.
-/

public noncomputable section

open PDE Set MeasureTheory CAS.Numerics.CellPairs

namespace Boussinesq.BoundaryBlowup

/-- A combined price can pay the nominal forcing even when its original companion is not
stored. Recover the discarded excess over the saved minimum for one compatible witness,
subtract an upper bound on that witness, and use the resulting allowance on the support. -/
theorem FrozenProfile.nominalFiniteRankPrice_of_retained_min {Cell : Type*}
    {P : FrozenProfile} {D : FiniteRankData} (caps : D.Mode → ℝ) {radius : ℝ}
    (hjet : (nonlinearCutoffScale 1 : ℝ) ≤ radius)
    (modes : ∀ m s j (y : ℝ^2), 0 ≤ s → 0 ≤ y 1 → (radius < |y 0| ∨ radius < y 1) →
      (D.solution m s).component j y = 0)
    (cell : ℝ^2 → Cell) (factor : Fin 3 → ℝ) (nonneg : ∀ idx, 0 ≤ factor idx)
    (height total portion side kept excess : Fin 3 → Cell → ℝ)
    (witness : ∀ idx entry, ∃ base modified alternative other : ℝ,
      min (base + modified) (base + alternative) ≤ kept idx entry ∧
      modified - alternative ≤ excess idx entry ∧ other ≤ side idx entry ∧
      total idx entry ≤ other + factor idx * (base + modified) + portion idx entry)
    (test : ∀ idx entry, height idx entry ≤ energyThreshold ^ 2 * (total idx entry -
      (side idx entry + factor idx * (kept idx entry + max 0 (excess idx entry)))))
    (physical : P.HasNominalFiniteRankPriceOn D caps (fun idx x ↦ height idx (cell x))
      (boxRegion radius)) :
    P.HasNominalFiniteRankPrice D caps (fun idx ↦ (boxRegion radius).indicator
      (fun x ↦ energyThreshold ^ 2 * portion idx (cell x))) := by
  apply (FrozenProfile.nominalFiniteRankPrice_zero_extension_iff (P := P) caps _ hjet modes).2
  intro time ht coeff rem whole first both hc hb energy odd stream split strain idx x hx
  obtain ⟨base, modified, alternative, other, save, gap, bound, sum⟩ := witness idx (cell x)
  have old : base + modified ≤ kept idx (cell x) + max 0 (excess idx (cell x)) := by
    rcases le_total (base + modified) (base + alternative) with win | lose
    · rw [min_eq_left win] at save
      exact save.trans (le_add_of_nonneg_right (le_max_left _ _))
    · rw [min_eq_right lose] at save
      linarith [gap.trans (le_max_right 0 _)]
  have upper := add_le_add bound (mul_le_mul_of_nonneg_left old (nonneg idx))
  have leftOver : total idx (cell x) - (side idx (cell x) + factor idx *
      (kept idx (cell x) + max 0 (excess idx (cell x)))) ≤ portion idx (cell x) := by
    linarith only [upper, sum]
  have paid := (test idx (cell x)).trans (mul_le_mul_of_nonneg_left leftOver
    (sq_nonneg (energyThreshold : ℝ)))
  exact (physical time ht coeff rem whole first both hc hb energy odd stream split strain idx x
    hx).trans paid

/-- A lower reserve and an upper debit on the same active record give the compact certificate
at any rate below the minimum adjusted reserve. Coverage refers to the actual observation,
including its ordered base and retained nonlinear entry in the pair case. -/
theorem CellChecks.boxCertificates_of_active_reserves {Bin : Type*} (active : Finset Bin)
    (live : active.Nonempty) (reserve debit : Bin → ℝ) {rate : ℝ}
    (receipt : rate ≤ active.inf' live (fun bin ↦ reserve bin - debit bin))
    {P : FrozenProfile} {br : ResidualBudget} {bf : ForcingBudget}
    {A : VelocityApproximation} {vel : VelocityBudget A} {mesh : ℕ → ℝ} {size : ℕ}
    (first : mesh 0 = 0) (positive : 0 < size) (tables : CellTables) (separation : ℝ)
    (point : ∀ kind : SupWeight, ∀ hor < size, ∀ ver < size, ∀ x ∈ boxRegion (mesh size),
      x ∈ box mesh mesh size size hor ver → ∃ bin ∈ active,
        let costs := kind.forcingCosts P br bf x
        (costs.1 + costs.2) * kind.forcingScale +
          P.dampingCoefficient kind.component kind.weight x * energyThreshold ≤
            (debit bin - reserve bin) * energyThreshold)
    (pair : ∀ component hor ver hor' ver' x z,
      IsCellPair mesh size separation hor ver hor' ver' x z → ∃ bin ∈ active,
        let base := tables.basePoint component hor ver hor' ver'
        P.linearHolderBound A vel component base x z energyThreshold +
          tables.nonlinearHolder component hor ver hor' ver' +
          P.holderDampingCoefficient component (if base then x else z) x z * energyThreshold ≤
            (debit bin - reserve bin) * energyThreshold) :
    BoxCertificates P br bf A vel rate (tables.toTables mesh size) (mesh size) separation := by
  have paid {cost : ℝ} (covered : ∃ bin ∈ active,
      cost ≤ (debit bin - reserve bin) * energyThreshold) : cost ≤ -rate * energyThreshold := by
    obtain ⟨bin, member, bound⟩ := covered
    have lower := receipt.trans (Finset.inf'_le (fun idx ↦ reserve idx - debit idx) member)
    exact bound.trans (mul_le_mul_of_nonneg_right (by linarith) energyThreshold_nonneg)
  apply CellChecks.boxCertificates first positive
  exact ⟨fun component hor hh ver hv x hx hc ↦
    paid (point (.decay component) hor hh ver hv x hx hc),
    fun hor hh ver hv x hx hc ↦ paid (point .axis hor hh ver hv x hx hc),
    fun component hor hh ver hv x hx hc ↦ paid (point (.grow component) hor hh ver hv x hx hc),
    fun component hor ver hor' ver' x z h ↦ paid (pair component hor ver hor' ver' x z h)⟩

/-- The original exterior allowance can be kept if the squared geometric mean and the
squared right-side price both fit. Neither a second equation's height nor a derivative
at the terminal point alone is used. -/
theorem FrozenProfile.axisRow_of_squared_allowance (P : FrozenProfile) (A : VelocityApproximation)
    (price : ℝ^2 → ℝ) {radius height slope allowance : ℝ} (hr : 0 < radius)
    (hh : 0 ≤ height) (hs : 0 ≤ slope) (ha : 0 ≤ allowance)
    (receipt : max (height * slope) (height ^ 2 / radius) ≤ allowance ^ 2) :
    let field := fun x ↦ (P.localResidual A).omega x * holderWeight 0 x
    let line := fun y coord : ℝ ↦ field !₂[coord, y]
    (∀ x ∈ boxRegion radius, |field x| ≤ price x * √(x 0)) →
    (∀ x ∈ farRegion radius, |field x| ≤ height ∧ allowance ≤ price x) →
    (∀ x ∈ quadrant, radius < x 1 → line (x 1) 0 = 0 ∧
      ContinuousOn (line (x 1)) (Icc 0 (x 0)) ∧ DifferentiableOn ℝ (line (x 1)) (Ioo 0 (x 0)) ∧
      ∀ coord ∈ Ioo 0 (x 0), |deriv (line (x 1)) coord| ≤ slope) →
    ∀ x ∈ quadrant, |(P.localResidual A).omega x| * holderWeight 0 x ≤ price x * √(x 0) := by
  intro field line compact exterior top
  obtain ⟨product, quotient⟩ := max_le_iff.mp receipt
  have right := Real.sqrt_le_iff.mpr ⟨ha, quotient⟩
  rw [Real.sqrt_div (sq_nonneg _) _, Real.sqrt_sq hh] at right
  apply P.axisRow_of_square_tables A price hr hh hs compact (fun x hx ↦ (exterior x hx).1)
  · intro x hx above
    obtain ⟨zero, cont, diff, deriv⟩ := top x hx above
    exact ⟨zero, cont, diff, deriv,
      (Real.sqrt_le_iff.mpr ⟨ha, product⟩).trans (exterior x ⟨hx, .inr above⟩).2⟩
  · exact fun x hx beyond _ ↦ right.trans (exterior x ⟨hx, .inl beyond⟩).2

/-- Integral enclosures of the fixed density on a finite cover and one origin allowance
suffice for the joint strain field. The cover need not be disjoint or have bounded pieces. -/
theorem StrainBounds.joint_le_of_cell_masses {Idx : Type*} [Fintype Idx]
    (P : FrozenProfile) (br : ResidualBudget) (bf : ForcingBudget) (budget : ScalarBudget)
    (cell : Idx → Set (ℝ^2)) (cover : quadrant ⊆ ⋃ idx, cell idx)
    (height : Fin 4 → Idx → ℝ) (point : Fin 4 → ℝ)
    (positive : ∀ slot idx, 0 ≤ height slot idx) (hp : ∀ slot, 0 ≤ point slot)
    (receipt : ∀ slot, (∑ idx, height slot idx) + point slot ≤
      budget.strainLinear slot + budget.strainNonlinear slot) :
    let density := fun slot y ↦ ENNReal.ofReal (max (P.strainLinearIntegrand bf slot y) 0 +
      strainNonlinearIntegrand br bf slot y)
    let origin := fun slot ↦ strainEnergyScale slot *
      (scalarScale 2 * energyThreshold + |P.poissonStrain|) * energyThreshold
    (∀ slot idx, ∫⁻ y in cell idx, density slot y ≤ ENNReal.ofReal (height slot idx)) →
    (∀ slot, origin slot ≤ point slot) →
    ∀ slot, (∫⁻ y in quadrant, density slot y) + ENNReal.ofReal (origin slot) ≤
      ENNReal.ofReal (budget.strainLinear slot + budget.strainNonlinear slot) := by
  intro density origin mass atOrigin slot
  have bound : ∫⁻ y in quadrant, density slot y ≤ ∑ idx, ENNReal.ofReal (height slot idx) := by
    apply (lintegral_mono_set cover).trans ((lintegral_iUnion_le cell _).trans ?_)
    rw [tsum_fintype]
    exact Finset.sum_le_sum (fun idx _ ↦ mass slot idx)
  have both := add_le_add bound (ENNReal.ofReal_le_ofReal (atOrigin slot))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun idx _ ↦ positive slot idx),
    ← ENNReal.ofReal_add (Finset.sum_nonneg (fun idx _ ↦ positive slot idx)) (hp slot)] at both
  exact both.trans (ENNReal.ofReal_le_ofReal (receipt slot))

end Boussinesq.BoundaryBlowup
