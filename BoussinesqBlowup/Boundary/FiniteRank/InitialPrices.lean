module

public import BoussinesqBlowup.Boundary.Blowup.InitialData
public import BoussinesqBlowup.Boundary.Interfaces.Certificates

/-!
# Initial mismatch prices from unweighted endpoint jets

## Motivation

How do raw endpoint estimates give all three printed norms without changing a strict budget?

## The idea

Taylor and exterior powers control the weighted first jet, with an ordinary bound on the annulus
between them. A first jet bounds both sup weights and the increments at the printed Hölder weight.
Choose these prices independently for each mode before any rank-weighted sum.

## Main results

* `IsSmallJet.modeNorm_le` (all): a component jet prices all three mode norms.
* `FiniteRankData.exists_initial_prices_of_jets` (construction): per-label initial budgets.

## Relations

`exists_isSmallJet_of_radial_enclosures` supplies the input; `SpaceTimeBounds.initial_le`
has exactly the output at the chosen prices.

## What stays open

The individual endpoint prices do not price a sum in the strict residual margins.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- A first jet bound prices each of the three exact mode norms. The constants depend on
the component, not the spatial point or the numerical mesh. -/
theorem IsSmallJet.modeNorm_le (n j : Fin 3) {δ : ℝ} {f : ℝ^2 → ℝ}
    (h : IsSmallJet (jetExponent j) δ f) : modeNorm n j f ≤ ENNReal.ofReal
      (![decayConstant j, growConstant j, holderConstant j] n * δ) := by
  fin_cases n
  · exact h.weightedNorm_decay_le j
  · exact h.weightedNorm_grow_le j
  · exact h.weightedHolder_component_le j

/-- The unweighted component jets give finite initial mismatch prices, independently for
each label; no prescribed price or strict margin is spent by this choice. -/
theorem FiniteRankData.exists_initial_prices_of_jets (D : FiniteRankData) (P : FrozenProfile)
    (hj : ∀ m j, ∃ δ, IsSmallJet (jetExponent j) δ
      ((D.solution m 0 - D.range P m).component j)) :
    ∃ initial : D.Mode → Fin 3 → Fin 3 → ℝ, ∀ m n j,
      modeNorm n j ((D.solution m 0 - D.range P m).component j) ≤
        ENNReal.ofReal (initial m n j) := by
  choose size hsize using hj
  exact ⟨fun m n j ↦ ![decayConstant j, growConstant j, holderConstant j] n * size m j,
    fun m n j ↦ (hsize m j).modeNorm_le n j⟩

end Boussinesq.BoundaryBlowup
