/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.Rate
public import PDE.Hyperbolic.Transport.Outgoing
import BoussinesqBlowup.Boundary.Analysis.HolderGapRate

/-!
# Characteristics of the particle field in the inner domains

## Motivation

The two norms of `ξ₁` in the inner part of the Euler energy are taken only inside the disc
`|x| < ν/2`. Why does a characteristic that ends in this disc stay in it backward in time, so
that the estimate inside the disc does not need the values outside? (step 4 of the Euler
outline, the use of Assumption 2; questions `bb-steps` and `bb-euler`)

## The idea

The one-point components of `E_{4,m}` live on the open quadrant, the two norms of `ξ₁` only on
its part inside `|x| < ν/2`. Along a bootstrap history the backward characteristics of the
particle field stay in these domains: in the open quadrant because the field is tangent to its
faces, and in the disc `|x| < ν/2` because by Assumption 2 the transport field `c_l x + u_tot`
points out of the disc on its boundary, where it is the particle field (the circle lies inside
the agreement disc of radius `1 / (8 C_l)` under Assumption 1' and `S(0) ≥ ν`). So the solution in
`|x| < ν/2` does not depend on its values outside (Chen and Hou, Part I, Section 6.5), and a
one-point component in differential form solves its equation along these characteristics.

## Main results

* `SplitHistory.IsSupportedHistory.scale_mul_lt` and
  `SplitHistory.IsSupportedHistory.half_lt_agreementRadius`: `4 C_l(t) ν < 1`, so
  `ν/2 < 1 / (8 C_l(t))` on the horizon (all supported histories).
* `SplitHistory.IsBootstrapHistory.exists_backward_characteristic`: every point of
  `ℝ²₊₊ ∩ {b → |x| < ν/2}` at a time `t` is the endpoint of a characteristic of the particle
  field on `[ε, t]` that stays in this domain (all bootstrap histories, all conditions `b`).
* `SplitHistory.IsBootstrapHistory.solvesAlongPaths_of_hasFDerivWithinAt`: a one-point function
  in differential form along the particle field solves its equation along paths in that domain
  (all bootstrap histories).

## Relations

The particle field is `IsRescaledParticleField` (`RescaledParticleField.lean`), with its
backward characteristics from `IsTangentLipschitzField.exists_backward_characteristic` of
PDEAtlas; the equation along paths is `SolvesAlongPaths` of PDEAtlas. Assumption 2 is the field
`outgoing` of `SplitHistory.IsBootstrapHistory` (`SplitHistory.lean`).
`SplitHistory.IsBootstrapHistory.solvesAlongPaths_weighted` (`RemainderTendency.lean`) uses the
last result for the weighted one-point components of the energy. No other module uses the
results of this module.

## What stays open

Nothing in this module. Assumption 2 is a part of the hypothesis `IsBootstrapHistory`; its
persistence is proved in `Persistence.lean` and `Closing.lean`.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Assumptions 1', 2 and Section 6.5.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Boussinesq Boussinesq.BoundaryBlowup PDE.Hyperbolic.Transport
open Boussinesq.HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped NNReal ENNReal

set_option linter.missingDocs true

namespace SplitHistory

variable {S : SplitHistory} {P : FrozenProfile} {D : FiniteRankData} {χ : ℝ → ℝ}
  {ν ν₂ δ : ℝ}

/-- Under Assumption 1' and `S(0) ≥ ν`, `4 C_l(t) ν < 1` on the horizon: the circle
`|x| = ν/2` lies inside the agreement disc `|x| < 1 / (8 C_l(t))` of the particle field. -/
theorem IsSupportedHistory.scale_mul_lt (h : S.IsSupportedHistory P D χ ν ν₂ δ) {t : ℝ}
    (ht : t ∈ Icc 0 S.horizon) : 4 * (S.scale t * ν) < 1 := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have hpos := hA.solution.scale_pos t (Icc_subset_lifeSpan hT ht)
  have hs : S.scale t * (1 + S.support t) < 1 / 4 ^ 6 :=
    (h.support t ht).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hνS : ν ≤ S.support t := h.support_ge.trans (support_zero_le S t)
  have h1 : S.scale t * ν ≤ S.scale t * (1 + S.support t) :=
    mul_le_mul_of_nonneg_left (by linarith) hpos.le
  linarith

/-- The circle `|x| = ν/2` is inside the agreement disc of the particle field. -/
theorem IsSupportedHistory.half_lt_agreementRadius (h : S.IsSupportedHistory P D χ ν ν₂ δ)
    {t : ℝ} (ht : t ∈ Icc 0 S.horizon) : ν / 2 < 1 / (8 * S.scale t) := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  have hpos := hA.solution.scale_pos t (Icc_subset_lifeSpan hT ht)
  have h4 := h.scale_mul_lt ht
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-- **Backward characteristics in the inner domains.** For a bootstrap history, a particle field
`v` that is a tangent Lipschitz field on `[ε, T₀]` (`0 ≤ ε`), and a condition `b`, every point
of `ℝ²₊₊ ∩ {b → |x| < ν/2}` at a time `t ∈ [ε, T₀]` is the endpoint of a characteristic
`γ' = v(γ)` on `[ε, t]` that stays in this domain. The disc is kept by Assumption 2. -/
theorem IsBootstrapHistory.exists_backward_characteristic
    (h : S.IsBootstrapHistory P D χ ν ν₂ δ) {T : ℝ≥0∞}
    (hT : S.horizon ∈ lifeSpan T) {v : ℝ → ℝ^2 → ℝ^2}
    (hv : IsRescaledParticleField S.sol S.scale S.cl T v) {ε : ℝ} (hε : 0 ≤ ε) {K : ℝ≥0}
    (hK : IsTangentLipschitzField univ v ε S.horizon K) (b : Prop) {t : ℝ}
    (ht : t ∈ Icc ε S.horizon) {p : ℝ^2} (hp : p ∈ {x | x ∈ quadrant ∧ (b → ‖x‖ < ν / 2)}) :
    ∃ γ : ℝ → ℝ^2, γ t = p ∧ ∀ s ∈ Icc ε t,
      γ s ∈ {x | x ∈ quadrant ∧ (b → ‖x‖ < ν / 2)} ∧ HasDerivAt γ (v s (γ s)) s := by
  have hpo : p ∈ openOrthant (univ : Set (Fin 2)) := by rw [← quadrant_eq_openOrthant]; exact hp.1
  obtain ⟨γ, hγt, hγ, hγo⟩ := hK.exists_backward_characteristic ht
    (openOrthant_subset_closedOrthant hpo)
  have hq : ∀ s ∈ Icc ε t, γ s ∈ quadrant := fun s hs ↦ by
    rw [quadrant_eq_openOrthant]; exact hγo hpo s hs
  refine ⟨γ, hγt, fun s hs ↦ ⟨⟨hq s hs, fun hb ↦ ?_⟩, (hγ s hs).2⟩⟩
  -- the disc is kept: the field points outward on its boundary
  refine norm_lt_of_inner_pos (fun u hu ↦ (hγ u hu).2) (fun u hu hu2 ↦ ?_)
    (by rw [hγt]; exact hp.2 hb) s hs
  have huI : u ∈ Icc 0 S.horizon := ⟨hε.trans hu.1, hu.2.le.trans ht.2⟩
  have hx1 : 0 ≤ γ u 1 := (hq u (Ico_subset_Icc_self hu)).2.le
  have hr : ‖γ u‖ < 1 / (8 * S.scale u) :=
    hu2 ▸ h.toIsSupportedHistory.half_lt_agreementRadius huI
  have hagree := hv.eq_transportField u (Icc_subset_lifeSpan hT huI) (γ u) hx1 hr
  have hout := h.outgoing u huI (γ u) hx1 hu2
  rw [hagree, transportField]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, star_trivial]
  linarith

/-- **A one-point function in differential form solves its equation along the particle field.**
Let `f` be continuous on `D × [ε, T₀]` for `D = ℝ²₊₊ ∩ {b → |x| < ν/2}`, with a joint derivative
`f'(p, t)` within `ℝ²₊₊ × [t, ∞)` at every `(p, t)`, `t ∈ [ε, T₀)`, `p ∈ D`, and
`f'(p, t)(v(t, p), 1) = -a f + F` there. Then `f` solves its equation along paths in `D` on
`[ε, T₀]`. -/
theorem IsBootstrapHistory.solvesAlongPaths_of_hasFDerivWithinAt
    (h : S.IsBootstrapHistory P D χ ν ν₂ δ) {T : ℝ≥0∞}
    (hT : S.horizon ∈ lifeSpan T) {v : ℝ → ℝ^2 → ℝ^2}
    (hv : IsRescaledParticleField S.sol S.scale S.cl T v) {ε : ℝ} (hε : 0 ≤ ε) (b : Prop)
    {f a F : ℝ^2 → ℝ → ℝ} {f' : ℝ^2 → ℝ → ℝ^2 × ℝ →L[ℝ] ℝ}
    (hcont : ContinuousOn (Function.uncurry f)
      ({x | x ∈ quadrant ∧ (b → ‖x‖ < ν / 2)} ×ˢ Icc ε S.horizon))
    (hf : ∀ t ∈ Ico ε S.horizon, ∀ p ∈ {x | x ∈ quadrant ∧ (b → ‖x‖ < ν / 2)},
      HasFDerivWithinAt (Function.uncurry f) (f' p t) (quadrant ×ˢ Ici t) (p, t))
    (heq : ∀ t ∈ Ico ε S.horizon, ∀ p ∈ {x | x ∈ quadrant ∧ (b → ‖x‖ < ν / 2)},
      f' p t (v t p, 1) = -a p t * f p t + F p t) :
    SolvesAlongPaths {x | x ∈ quadrant ∧ (b → ‖x‖ < ν / 2)} a F f ε S.horizon := by
  obtain ⟨K, hK⟩ := hv.exists_isTangentLipschitzField hε hT
  refine SolvesAlongPaths.of_hasFDerivWithinAt (v := v)
    (fun t ht p hp ↦ h.exists_backward_characteristic hT hv hε hK b ht hp) hcont
    (fun t ht p hp ↦ (hf t ht p hp).mono (prod_mono (fun x hx ↦ hx.1) subset_rfl)) heq

end SplitHistory

end Euler.BoundaryBlowup
