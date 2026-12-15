module

public import BoussinesqBlowup.Boundary.FiniteRank.ResidualPaths.Formal.Observed
public import Upstream.PDEAtlas.Analysis.Approximation.ExteriorCorner

/-!
# The exterior corner for the residual increment

## Motivation
Do two exterior directional estimates cover a pair which straddles the last mesh square?

## The idea
Select the mixed corner retaining an exterior coordinate. Bound the fixed and evolving
prices at the same time on both legs, then multiply by the original two-point weight.

## Main results
* `Budgets.residualPair_of_exterior_legs` (all): complete-path price at one finite radius.

## Relations
Uses `PDE.Analysis.min_path_cost_le_of_exterior` and `Budgets.residualPair_of_rectangle`.

## What stays open
Both directional checks must cover a leg with just one exterior endpoint. The one-point
damping and the other forcing terms do not follow.
-/

@[expose] public noncomputable section

open PDE
open scoped ENNReal
namespace Boussinesq.BoundaryBlowup

/-- Directional prices on legs with at least one exterior endpoint pay the assembled
residual row at the original finite radius. The final gap is that of the original pair. -/
theorem Budgets.residualPair_of_exterior_legs {D : FiniteRankData} (B : Budgets D)
    (P : FrozenProfile) (j : Fin 3) {Y : ℝ} {x z : ℝ^2} (hx : x ∈ quadrant) (hz : z ∈ quadrant)
    (ho : x ∈ farRegion Y ∨ z ∈ farRegion Y) (horizontal vertical : ℝ≥0∞) :
    let profile := fun y ↦ (P.localResidual D.approx).component j y * holderWeight j y
    let weight := ENNReal.ofReal (holderScale j * holderGap j (x - z))
    let leg := fun t a b ↦ ENNReal.ofReal |profile a - profile b| + ENNReal.ofReal
      (D.prefixEdgePrice P (fun m ↦ B.spaceTime.coefficient m * energyThreshold) t j a b)
    (∀ t, 0 ≤ t → ∀ u ∈ quadrant, ∀ v ∈ quadrant, (u ∈ farRegion Y ∨ v ∈ farRegion Y) →
      (u 1 = v 1 → leg t u v ≤ horizontal * ENNReal.ofReal (Real.sqrt |u 0 - v 0|)) ∧
      (u 0 = v 0 → leg t u v ≤ vertical * ENNReal.ofReal (Real.sqrt |u 1 - v 1|))) →
    weight * (ENNReal.ofReal |profile x - profile z| + B.assembledResidualPairBound P j x z) ≤
      weight * (horizontal * ENNReal.ofReal (Real.sqrt |x 0 - z 0|) +
        vertical * ENNReal.ofReal (Real.sqrt |x 1 - z 1|)) := by
  intro profile weight leg hlegs
  apply B.residualPair_of_rectangle P j x z
  intro t ht
  apply mul_le_mul' le_rfl
  have eta (u : ℝ^2) : !₂[u 0, u 1] = u := by ext i; fin_cases i <;> rfl
  let cost := fun a b c d ↦ leg t !₂[a, b] !₂[c, d]
  suffices h : min (cost (x 0) (x 1) (z 0) (x 1) + cost (z 0) (x 1) (z 0) (z 1))
      (cost (x 0) (x 1) (x 0) (z 1) + cost (x 0) (z 1) (z 0) (z 1)) ≤
      horizontal * ENNReal.ofReal (Real.sqrt |x 0 - z 0|) +
        vertical * ENNReal.ofReal (Real.sqrt |x 1 - z 1|) by simpa only [cost, eta] using h
  apply PDE.Analysis.min_path_cost_le_of_exterior (outX := fun a ↦ Y < a) (outY := fun b ↦ Y < b)
  · intro y hy hout
    have ypos : 0 < y := hy.elim (fun h ↦ h.symm ▸ hx.2) (fun h ↦ h.symm ▸ hz.2)
    have ha : !₂[x 0, y] ∈ quadrant := ⟨hx.1, ypos⟩
    have hb : !₂[z 0, y] ∈ quadrant := ⟨hz.1, ypos⟩
    apply (hlegs t ht _ ha _ hb ?_).1 rfl
    rcases hout with hh | hh | hh
    · exact Or.inl ⟨ha, Or.inl hh⟩
    · exact Or.inr ⟨hb, Or.inl hh⟩
    · exact Or.inl ⟨ha, Or.inr hh⟩
  · intro a ha hout
    have apos : 0 < a := ha.elim (fun h ↦ h.symm ▸ hx.1) (fun h ↦ h.symm ▸ hz.1)
    have hc : !₂[a, x 1] ∈ quadrant := ⟨apos, hx.2⟩
    have hd : !₂[a, z 1] ∈ quadrant := ⟨apos, hz.2⟩
    apply (hlegs t ht _ hc _ hd ?_).2 rfl
    rcases hout with hh | hh | hh
    · exact Or.inl ⟨hc, Or.inr hh⟩
    · exact Or.inr ⟨hd, Or.inr hh⟩
    · exact Or.inl ⟨hc, Or.inl hh⟩
  · exact ho.imp And.right And.right

end Boussinesq.BoundaryBlowup
