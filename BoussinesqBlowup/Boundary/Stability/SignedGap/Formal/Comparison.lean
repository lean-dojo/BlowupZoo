module

public import BoussinesqBlowup.Boundary.Stability.Bootstrap
public import Upstream.PDEAtlas.Analysis.Evolution.SignedDamping

/-!
# Signed comparison of the evolving two-point field

## Motivation
Does a favorable change in the gap rate consume the two-point forcing budget?

## The idea
Keep the exact correction in the damping coefficient and compare the residual forcing alone.

## Main results
* `energy₄_lt_of_signed_rows` (all): strict joint rows for the planar energy.
* `FrozenProfile.holder_abs_le_max_of_signed_row` (all): comparison from a signed velocity row.

## Relations
Applies `holderGapRate_add_sub_le_signed` to `FrozenProfile.solvesAlongPaths_holder_table`'s
characteristic equation via `SolvesAlongPaths.abs_le_max_of_signed_rate`.

## What stays open
The joint bootstrap still needs tables for the forcing with the gap correction removed.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set PDE.Hyperbolic.Transport
open scoped ENNReal

/-- Joint signed rows for all sixteen components close the planar positive-time bootstrap.
Charge the active rows against a uniform bound and a common positive margin;
no bound on the absolute change of damping is required. -/
theorem energy₄_lt_of_signed_rows {W₁ W : ℝ → PerturbationState} {T ε₀ M : ℝ}
    {a F g : (c : EnergyComponent) → c.Point → ℝ → ℝ}
    (hsol : ∀ ε, 0 < ε → ε ≤ T → ∀ c, SolvesAlongPaths c.domain (a c) (F c)
      (fun p t ↦ c.value (W₁ t) (W t) p) ε T)
    (hE : ContinuousOn (fun t ↦ energy₄ (W₁ t) (W t)) (Icc 0 T))
    (hrow : ∀ t ∈ Icc 0 T, runningMax (fun s ↦ energy₄ (W₁ s) (W s)) t <
      ENNReal.ofReal energyThreshold → ∀ c, ∀ p ∈ c.domain,
      (c.value (W₁ t) (W t) p ≠ 0 ∨ F c p t ≠ 0) →
      let cost := c.scale * |F c p t - g c p t * c.value (W₁ t) (W t) p|
      cost ≤ M ∧ cost ≤ (a c p t - g c p t) * energyThreshold - ε₀)
    (hε₀ : 0 < ε₀) (hM : 0 ≤ M)
    (h0 : energy₄ (W₁ 0) (W 0) < ENNReal.ofReal energyThreshold) :
    ∀ t ∈ Icc 0 T, energy₄ (W₁ t) (W t) < ENNReal.ofReal energyThreshold := by
  let rate (c : EnergyComponent) (p : c.Point) (t : ℝ) := correctionOnActiveRow
    (a c p t) (g c p t) (c.value (W₁ t) (W t) p) (F c p t) energyThreshold ε₀
  exact energy₄_lt_of_bootstrap_of_pos (fun ε hε hT c ↦ (hsol ε hε hT c).transferRate (rate c)) hE
    (fun t ht hr c p hp ↦ ⟨le_rfl, corrected_row_of_active energyThreshold_pos hM
      (hrow t ht hr c p hp)⟩) hε₀ hM h0

namespace FrozenProfile

/-- A signed row gives the scalar bound along the actual pair paths. The row compares the
remaining forcing, not the absolute size of a favorable perturbation, with the damping margin. -/
theorem holder_abs_le_max_of_signed_row (P : FrozenProfile) (j : Fin 3)
    {D : Set (ℝ^2 × ℝ^2)} {a F f : (ℝ^2 × ℝ^2) → ℝ → ℝ} {U : ℝ → ℝ^2 → ℝ^2}
    {b : (ℝ^2 × ℝ^2) → ℝ → ℝ^2} {t₀ T t K M : ℝ} (h : SolvesAlongPaths D a F f t₀ T)
    (ht : t ∈ Icc t₀ T) {p : ℝ^2 × ℝ^2} (hp : p ∈ D) (hK : 0 ≤ K)
    (hinit : ∀ q ∈ D, |f q t₀| ≤ M)
    (hrow : ∀ u ∈ Ico t₀ t, ∀ q ∈ D,
      (∀ k, |(U u q.1 - U u q.2) k| ≤ b q u k) ∧
      let gap := q.1 - q.2
      let inc := P.numericalTransport q.1 - P.numericalTransport q.2
      let loss := holderGapRateModulus j gap (WithLp.toLp 2 fun k ↦
        if gap k = 0 then min |inc k| (b q u k) else b q u k)
      loss ≤ a q u ∧ |F q u - P.holderGapCorrection j (U u) q.1 q.2 * f q u| ≤
        (a q u - loss) * K) : |f p t| ≤ max M K := by
  apply h.abs_le_max_of_signed_rate (g := fun q u ↦ P.holderGapCorrection j (U u) q.1 q.2)
    (s := fun q u ↦ holderGapRateModulus j (q.1 - q.2) (WithLp.toLp 2 fun k ↦
      if (q.1 - q.2) k = 0 then min |(P.numericalTransport q.1 - P.numericalTransport q.2) k|
        (b q u k) else b q u k)) ht hp hK hinit
  intro u hu q hq
  obtain ⟨hb, hrow'⟩ := hrow u hu q hq
  refine ⟨?_, hrow'⟩
  unfold holderGapCorrection
  rw [show P.numericalTransport q.1 + U u q.1 - (P.numericalTransport q.2 + U u q.2) =
    (P.numericalTransport q.1 - P.numericalTransport q.2) + (U u q.1 - U u q.2) by abel]
  exact holderGapRate_add_sub_le_signed j _ _ _ _ hb

end FrozenProfile

end Boussinesq.BoundaryBlowup
