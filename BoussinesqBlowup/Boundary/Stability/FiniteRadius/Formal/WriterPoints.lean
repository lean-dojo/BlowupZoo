module

public import BoussinesqBlowup.Boundary.Interfaces.OnePointObservation
public import BoussinesqBlowup.Boundary.Interfaces.FarFieldCertificates

/-!
# The three finite-radius maxima in the exterior point tests

## Motivation
How much of a change in a physical one-point row can the tested scalar remainder pay?

## The idea
Leave the local and nonlocal terms in one bin. Subtract the physical transport, coupling and
residual prices from their respective budgets only after evaluating all three at the point.
The unused part of the angular maxima is available even if a single block overshoots.

## Main results
* `FarFieldCertificates.of_writerRows` (all): the three signed checks with a priced excess.
* `stretchBound_third_writer_difference` (all): the mixed origin height minus 15 in writer units.

## Relations
Uses `SupWeight`, `FarFieldBudget.angularLinear`, and the three `ResidualBudget` exterior rests.
Returns all the hypotheses used by `FarFieldCertificates` without changing the physical weights.

## What stays open
The cell enclosures, their excess at the printed weights, and the target rate are not receipts.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- Normalized upper prices at the penultimate radial knot, with a separate residual array
beyond the last knot. The residual scale is the writer's, not a rounded-to-exact coercion. -/
structure ExteriorWriterRow (cuts : ℕ) where
  reaction : ℝ
  transport : Fin (cuts + 1) → ℝ
  localCost : Fin (cuts + 1) → ℝ
  nonlocalCost : Fin (cuts + 1) → ℝ
  residualCuts : ℕ
  residual : Fin (residualCuts + 1) → ℝ
  scale : ℝ

namespace ExteriorWriterRow

variable {cuts : ℕ} (row : ExteriorWriterRow cuts)

/-- Model of the subtraction at `Nonlin_asym.m:352`. For the axis the writer's frozen
allowance need not bound the physical quotient; its difference belongs in `transfer`. -/
def residualCost : ℝ := row.scale * Finset.univ.sup' Finset.univ_nonempty row.residual

/-- The signed remainder before the final minimum over equations. -/
def remainder : ℝ := -row.reaction - Finset.univ.sup' Finset.univ_nonempty row.transport -
  Finset.univ.sup' Finset.univ_nonempty (fun bin ↦ row.localCost bin + row.nonlocalCost bin) -
  row.residualCost

/-- Only two maxima release angular slack: the residual maximum is already paid in full. -/
def angularCredit (bin : Fin (cuts + 1)) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty row.transport - row.transport bin) +
  (Finset.univ.sup' Finset.univ_nonempty (fun idx ↦ row.localCost idx + row.nonlocalCost idx) -
    (row.localCost bin + row.nonlocalCost bin))

/-- A physical observation can use the difference to each maximum without exchanging extrema. -/
theorem angularCredit_nonneg (bin : Fin (cuts + 1)) : 0 ≤ row.angularCredit bin :=
  add_nonneg (sub_nonneg.2 (Finset.le_sup' row.transport (Finset.mem_univ bin)))
    (sub_nonneg.2 (Finset.le_sup' (fun idx ↦ row.localCost idx + row.nonlocalCost idx)
      (Finset.mem_univ bin)))

end ExteriorWriterRow

/-- Inputs to a single pass. The frozen axis array has an equation index and uses the
zeroth derivative of both equations. Its cells need not index the evolution residual. -/
structure ExteriorWriterTables (cuts : ℕ) where
  vorticityRate : ℝ
  dilation : ℝ
  profileTransport : Fin (cuts + 1) → ℝ
  perturbationTransport : Fin (cuts + 1) → ℝ
  localCost : Fin (cuts + 1) → ℝ
  nonlocalCost : Fin (cuts + 1) → ℝ
  residualCuts : ℕ
  evolution : Fin (residualCuts + 1) → ℝ
  frozen : Fin (residualCuts + 1) → ℝ
  axisCuts : ℕ
  frozenAxis : Fin 2 → Fin (axisCuts + 1) → ℝ

/-- Real expression enclosed by the writer. Keep its binary growth parameters separate from
the printed scale. Only the first component of the axis pass is used. -/
def ExteriorWriterTables.row {cuts : ℕ} (tables : ExteriorWriterTables cuts)
    (kind : SupWeight) (tau mix : ℝ) : ExteriorWriterRow cuts where
  reaction := (if kind.component = 0 then 1 else 2) * tables.vorticityRate
  transport bin := tables.dilation +
    (tables.profileTransport bin + tables.perturbationTransport bin)
  localCost := tables.localCost
  nonlocalCost := tables.nonlocalCost
  residualCuts := tables.residualCuts
  residual bin := tables.evolution bin + (match kind with
    | .axis => min (Finset.univ.sup' Finset.univ_nonempty (tables.frozenAxis 1))
        (Finset.univ.sup' Finset.univ_nonempty (tables.frozenAxis 0))
    | _ => tables.frozen bin) / energyThreshold
  scale := match kind with
    | .decay _ => 1
    | .axis => √2 / 5
    | .grow i => if i = 0 then tau * mix else tau

/-- Transport (including reaction), local-plus-nonlocal forcing, and residual, in physical
energy units. Move the nominal strain from damping to the local block exactly once. -/
def SupWeight.exteriorPrices (P : FrozenProfile) (br : ResidualBudget) (bf : ForcingBudget)
    (b : FarFieldBudget) (x : ℝ^2) (kind : SupWeight) : ℝ × ℝ × ℝ :=
  let energy : ℝ := energyThreshold
  let tr (slope : Fin 2 → ℝ) := bf.transportRatio 0 x * slope 0 + bf.transportRatio 1 x * slope 1
  let strain (i : Fin 3) := if i = 0 then 0 else b.velocityStrain (b.binAt x)
  let linear := b.angularLinear P kind.weight
  let rem := bf.remainderBound energy x
  match kind with
  | .decay i =>
    ⟨(b.decayDamping P i x - strain i + tr (decaySlope i)) * energy,
     strain i * energy + linear (decayCoupling i energy x) rem i x +
       stretchBound P.strainBound (fun j ↦ bf.strainFreeGradient j x)
         (fun j ↦ decayRatioBound i j * energy) i, br.exteriorDecayRest bf i x⟩
  | .grow i =>
    ⟨(b.growDamping P i x - strain i + tr (decaySlope i)) * energy,
     strain i * energy + growScale i * (linear (fun j ↦ growRatio j i x * energy) rem i x +
       stretchBound P.strainBound (fun j ↦ bf.strainFreeGradient j x)
         (fun j ↦ growRatioBound i j * energy) i), growScale i * br.exteriorGrowRest bf i x⟩
  | .axis =>
    let height := holderCoupling / √2 * energy
    ⟨b.axisDamping P x * energy + kind.forcingScale * (tr axisSlope * height),
     kind.forcingScale * (linear (axisCoupling energy x) rem 0 x + P.strainBound * height),
     kind.forcingScale * br.exteriorAxisRest bf x⟩

/-- The writer's three maxima imply the three old exterior tests if their actual excess fits.
The function producing rows takes R and Y separately: residual prices need not hold at R. -/
theorem FarFieldCertificates.of_writerRows {P : FrozenProfile} {br : ResidualBudget}
    {bf : ForcingBudget} {b : FarFieldBudget} {rate : ℝ} (knots : Fin 748 → ℝ)
    (tables : ℝ → ℝ → SupWeight → ExteriorWriterTables b.angularCuts) (tau mix : ℝ)
    (excess : SupWeight → ℝ)
    (radius : 2 ^ 45 ≤ knots 747) (spatial : 0 ≤ P.spatialRate)
    (receipt : ∀ kind, let row := (tables (knots 746) (knots 747) kind).row kind tau mix
      rate + excess kind ≤ row.remainder)
    (transfer : ∀ kind, ∀ x ∈ farRegion (knots 747),
      let row := (tables (knots 746) (knots 747) kind).row kind tau mix
      let bin := b.binAt x
      let price := kind.exteriorPrices P br bf b x
      (price.1 - (row.reaction + row.transport bin) * energyThreshold) +
        (price.2.1 - (row.localCost bin + row.nonlocalCost bin) * energyThreshold) +
        (price.2.2 - row.residualCost * energyThreshold) ≤
          (row.angularCredit bin + excess kind) * energyThreshold) :
    FarFieldCertificates P br bf b rate (knots 747) := by
  have total (kind : SupWeight) (x : ℝ^2) (hx : x ∈ farRegion (knots 747)) :
      let price := kind.exteriorPrices P br bf b x
      price.1 + price.2.1 + price.2.2 ≤ -(rate * energyThreshold) := by
    have hr := mul_le_mul_of_nonneg_right (receipt kind) energyThreshold_nonneg
    have ht := transfer kind x hx
    dsimp only at ht ⊢
    unfold ExteriorWriterRow.angularCredit at ht
    unfold ExteriorWriterRow.remainder at hr
    linarith only [ht, hr]
  refine ⟨radius, spatial, ?_, ?_, ?_⟩
  · intro i x hx
    have h := total (.decay i) x hx
    dsimp only [SupWeight.exteriorPrices, SupWeight.weight] at h
    unfold ResidualBudget.nonlinearDecay
    linarith only [h]
  · intro x hx
    have h := total .axis x hx
    dsimp only [SupWeight.exteriorPrices, SupWeight.weight, SupWeight.forcingScale] at h
    unfold ResidualBudget.nonlinearAxis
    linarith only [h]
  · intro i x hx
    have h := total (.grow i) x hx
    dsimp only [SupWeight.exteriorPrices, SupWeight.weight] at h
    unfold ResidualBudget.nonlinearGrow
    linarith only [h]

/-- The two angular derivative tables share their far and Poisson terms. With the same caps,
subtracting the recombined third row therefore leaves the corrected origin height minus 15,
times the normalization and the state height. No upper bound on that origin height follows. -/
theorem stretchBound_third_writer_difference (common originError mixed shear unit : ℝ)
    (heights : Fin 3 → ℝ) :
    stretchBound ((61 + originError) * unit)
        ![(common + mixed) * unit, 0, shear] heights 2 -
      (shear * heights 1 + (2 * (61 + originError) + (common + 76 + originError)) * unit *
        heights 2) = (mixed - 15) * unit * heights 2 := by
  simp [stretchBound]; ring

end Boussinesq.BoundaryBlowup
