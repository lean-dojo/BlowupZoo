import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.CellEnergy
import BoussinesqBlowup.Boundary.FiniteRank.PureEnergy
import Mathlib.LinearAlgebra.Dual.Lemmas
import Upstream.PDEAtlas.Analysis.Approximation.NodalWindow

/-!
# The energy domain of the evolved Poisson error

## Motivation
Can the global velocity functional be evaluated on the time integral, not just on its samples?

## The idea
Separate a vector subspace by algebraic linear forms. On every active slab a form that
annihilates the nodal errors annihilates the integral, by the finite separated formula.
For finite energy, a nonzero actual history supplies the positive cap needed at its nodes.

## Main results
* `SeparatedSolution.modeErrorSum_mem_of_slabs` (family): algebraic subspace membership.
* `energy₃_nodal_modeErrorSum_lt_top` (construction): finite energy for the physical sum.

## Relations
Uses `SeparatedSolution.map_modeErrorSum_eq_of_slabs` and `energy₃_nodal_sample_lt_top`.

## What stays open
The stored grids, slab and support tests have not been instantiated for the authors' data.
No uniform operator bound follows from energy-domain membership.
-/

open CAS.Numerics.TensorSpline PDE Set
open scoped ContDiff ENNReal

namespace Boussinesq.BoundaryBlowup

/-- Each active mode is tested only at the prescribed nodes. No closedness of the
subspace and no continuity of its annihilating linear forms are needed. -/
theorem FiniteRankData.SeparatedSolution.modeErrorSum_mem_of_slabs {D : FiniteRankData} {n : ℕ}
    (R : D.SeparatedSolution) (hreg : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hnum : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k))
    {count : D.Mode → ℕ} (slab : ∀ m, Fin (count m) → D.PolynomialSlab m n)
    (knots : D.Mode → Set ℝ) (hknots : ∀ m, (knots m).Countable)
    (cover : ∀ m, ∀ u ∈ Ioo 0 (D.stoppingTime m), u ∉ knots m → ∃ j, u ∈ (slab m j).times)
    (V : Submodule ℝ (ℝ^2 → ℝ)) {a : D.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hnodes : ∀ m, (∃ s ∈ Ioo 0 t, a m s ≠ 0) → ∀ j i,
      D.modeErrorRemainder m ((slab m j).node i) ∈ V) (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) :
    D.modeErrorSum a t ∈ V := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1
  intro L hL
  exact R.map_modeErrorSum_eq_of_slabs hreg hnum slab knots hknots cover L 0 ht
    (fun m hm j i ↦ (V.mem_dualAnnihilator L).1 hL _ (hnodes m hm j i)) hc

namespace FiniteRankData

/-- Independent spatial tests on the vorticity grid and the enlarged numerical stream grid. -/
structure NodalErrorGeometry (vorticity stream : Reconstruction ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  firstVorticity : vorticity.Separated 0 radius 0 radius
  firstStream : stream.Separated 0 radius 0 radius
  weightsVorticity : ∀ i, ContDiff ℝ ∞ (vorticity.weight i)
  weightsStream : ∀ i, ContDiff ℝ ∞ (stream.weight i)
  exterior : ℚ
  outsideVorticity : vorticity.VanishesOutside exterior exterior
  outsideStream : stream.VanishesOutside exterior exterior
  correctors : modeErrorCutoffScale 1 ≤ exterior

/-- The finite rational knot tests furnish both spatial windows. There is no test on
unused knots, and the stream and vorticity need not have the same mesh. -/
theorem nonempty_nodalErrorGeometry {vorticity stream : Reconstruction ℝ}
    (hv : vorticity.checkTerms (fun n K t ↦ t.reflectedKnotsOK n K) = true)
    (hs : stream.checkTerms (fun n K t ↦ t.reflectedKnotsOK n K) = true)
    (hw : ∀ i, ContDiff ℝ ∞ (vorticity.weight i)) (hp : ∀ i, ContDiff ℝ ∞ (stream.weight i)) :
    Nonempty (NodalErrorGeometry vorticity stream) := by
  obtain ⟨r, Y, hr, hb, hω, hφ, hωY, hφY⟩ := vorticity.exists_joint_window stream
    (modeErrorCutoffScale 1) hv hs
  exact ⟨⟨r, by exact_mod_cast hr, hω, hφ, hw, hp, Y, hωY, hφY, hb⟩⟩

variable (base : FiniteRankData) (vorticity stream : base.Mode → Reconstruction ℝ)

local notation "𝒟" => base.withNodalEvolution vorticity stream

/-- The time-convolved corrected error lies in the domain of the finite-energy velocity
identification. Only nonzero histories require a positive cap. The price is not estimated. -/
theorem energy₃_nodal_modeErrorSum_lt_top {P : FrozenProfile} {n : ℕ}
    (geometry : ∀ m, NodalErrorGeometry (vorticity m) (stream m)) (R : (𝒟).SeparatedSolution)
    (hreg : ∀ m k j, ContDiff ℝ 3 ((R.field m k).component j))
    (hnum : ∀ m k, ContDiff ℝ 4 (R.numericalStream m k))
    {bs : SpaceTimeBudget (𝒟)} (hS : SpaceTimeSpec P (𝒟) bs)
    (hN : ∀ m k, IsHalfPlaneStream (fun x ↦ -laplacian (R.numericalStream m k) x)
      (R.numericalStream m k)) {count : base.Mode → ℕ}
    (slab : ∀ m, Fin (count m) → (𝒟).PolynomialSlab m n)
    (knots : base.Mode → Set ℝ) (hknots : ∀ m, (knots m).Countable)
    (cover : ∀ m, ∀ u ∈ Ioo 0 (base.stoppingTime m), u ∉ knots m → ∃ j, u ∈ (slab m j).times)
    (nodes : ∀ m j i, ∃ l z, l < z ∧ Icc l z ⊆ (slab m j).times ∧ (slab m j).node i ∈ Icc l z)
    {b : LocalEvolutionBudget (𝒟)} (hb : LocalEvolutionBounds P (𝒟) b) {γ : Fin 2 → ℝ}
    {C : base.Mode → ℝ} (hfin : b.modeErrorControl γ C < ⊤)
    {a : base.Mode → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hC : ∀ m, ∀ s ∈ Icc 0 t, |a m s| ≤ C m)
    (hc : ∀ m, ContinuousOn (a m) (Icc 0 t)) : energy₃ ⟨(𝒟).modeErrorSum a t, 0, 0⟩ < ⊤ := by
  change (𝒟).modeErrorSum a t ∈ finiteVorticityEnergy
  refine R.modeErrorSum_mem_of_slabs hreg hnum slab knots hknots cover finiteVorticityEnergy
    ht ?_ hc
  rintro m ⟨s, hs, hne⟩ j i
  have hpos := (abs_pos.mpr hne).trans_le (hC m s ⟨hs.1.le, hs.2.le⟩)
  obtain ⟨l, z, hlz, hinc, hnode⟩ := nodes m j i
  have ho := isTangentiallyOdd_modeErrorRemainder hS R hnum hN m
    ((slab m j).active ((slab m j).inside i)).1.le
  let G := geometry m
  exact base.energy₃_nodal_sample_lt_top vorticity stream (slab m j) R
    (fun k ↦ (hreg m k 0).of_le (by norm_num)) (hnum m) hb hlz hinc hpos hfin hnode ho
    G.radius_pos G.firstVorticity G.firstStream G.weightsVorticity G.weightsStream
    G.outsideVorticity G.outsideStream G.correctors

end FiniteRankData
end Boussinesq.BoundaryBlowup
