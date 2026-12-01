/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoercivePieceDensityPassageDiffBoundMu
import PDE.Analysis.Scalar.Inequalities

/-!
# Rest bounds for the edge terms of an `eps` piece

The rest term of an `eps` piece at a mode is the weight times the curl amplitude times four edge
sums over the harmonics of the profile.
`Breakdown.Coercive.Internal.PiecePassageDiffBoundEps.epsRest_bound` shows that the family
`pieceEpsRestMode` is a rest bound `IsRestBound` at every `(v, G, H)`, for admissible piece weights
and a decaying profile. A rest bound says that the term depends continuously on the amplitudes of
the perturbation, which the passage to the limit needs.
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassageDiffBound` uses the theorem.

## Motivation

The rest term of an `eps` piece at a mode is the weight times the curl amplitude times four
edge sums, in which a harmonic of the profile couples the mode with a mode outside the piece.
The passage to the limit needs this term to depend continuously on the amplitudes, in the
quantitative form of a rest bound. This module proves it. It serves the coercive estimate of a
certificate (question `unforced`); the coercive and cell chains reach it.

## The idea

An edge sum at the mode `ι` is a sum over the finitely many harmonics `α` of the profile of
`X_α g(ι ∓ α)`, with conditions on `ι` and `ι ∓ α` that take the values zero or one. So a
factor times an amplitude at `ι` times an edge sum is a finite sum of products of two
amplitudes at shifted modes, with coefficients that are bounded when the factor times `X_α` is
bounded (`mul_edgeSum_eq`). Each product is a rest bound by the product lemma of the passage
for mode weights, and finite sums of rest bounds are rest bounds (`edge_bound`). In the rest
term of an `eps` piece the harmonics `X_α` are amplitudes of the profile and of its
derivatives, which the decay of the profile bounds, and the weight is bounded. Where the
velocity amplitude of the perturbation occurs, a factor `1 + |y|` is moved from the harmonic
of the profile to the amplitude (`edgeSum_scale`), since the totals carry the velocity with the
weight `1/(1 + |y|)`.

## Main results

* **all** `Breakdown.Coercive.Internal.PiecePassageDiffBoundEps.epsRest_bound`: for admissible
  piece weights and a profile with the decay, the family `pieceEpsRestMode` of the `eps` piece
  `β` is a rest bound at every `(v, G, H)`.
* **all** `Breakdown.Coercive.Internal.PiecePassageDiffBoundEps.edge_bound`: for amplitudes
  `A`, `B`, nonnegative `k` and `X_α` with `k X_α ≤ M`, the family
  `k · A(ι) · edgeSum(X, B)(ι)` is a rest bound.
* **general lemma** `Breakdown.Coercive.Internal.PiecePassageDiffBoundEps.edgeSum_scale`: for
  `c ≠ 0`, the edge sum of `X` and `g` equals the edge sum of `X c` and `g/c`.

## Relations

The module uses `Breakdown.Coercive.Internal.PiecePassageDiffBoundMu.mul_edgeSum_eq` and the
product and sum lemmas for `Breakdown.Coercive.Internal.DensityPassageRestBound.IsRestBound`.
The theorem on the rest term is used in
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassageDiffBound`; the general edge bound and
the scaling lemma are used in `NavierStokes.Unforced.Cert.ExtendedCoercivePassageDiff`.

The module uses the shared lemmas `PDE.Analysis.abs_mul_le_of_le_one` of
`PDE.Analysis.Scalar.Inequalities`.

## What stays open

The bound is for given piece weights and a given profile. Admissible weights and the decay of
the profile are hypotheses, which a certificate supplies.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.PiecePassageDiffBoundEps

open DensityPassageRestBound PiecePassageDiffBoundMu

open Classical in
/-- For `c ≠ 0`, `edgeSum h T X g ι = edgeSum h T (fun α => X α * c) (fun κ => g κ / c) ι`. That is,
the edge sum does not change when `X` is multiplied by `c` and `g` is divided by `c`. Here
`edgeSum h T X g ι` sums `X β * g (ι - β)` over the harmonics `β` of `h` with `ι - β ∉ T` if
`ι ∈ T`, sums `X β * g (ι + β)` over those with `-ι - β ∉ T` if `ι ∉ T` and `-ι ∈ T`, and is zero
otherwise. -/
theorem edgeSum_scale (h : HarmonicBounds) (T : Set (ℤ × ℤ)) (X g : ℤ × ℤ → ℝ) (ι : ℤ × ℤ) {c : ℝ}
    (hc : c ≠ 0) : edgeSum h T X g ι = edgeSum h T (fun α => X α * c) (fun κ => g κ / c) ι := by
  unfold edgeSum
  split_ifs
  · refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs
    · rfl
    · field_simp
  · refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs
    · rfl
    · field_simp
  · rfl

/-- For amplitudes `A`, `Bm` (`IsAmp`), nonnegative `k` and `X α` with `k X α ≤ M`, the family
`k · A(ι) · edgeSum h T X Bm ι` has a rest bound (`IsRestBound`). A rest bound is
`Σ_ι |R(v) ι| ≤ K ampTotal v G H` together with `Σ_ι |R(u) ι - R(v) ι| ≤ K (1 + 1/t) diffTotal u Gu
Hu v G H + K t ampTotal v G H` for every `t > 0`, for some `K ≥ 0`. -/
theorem edge_bound {A Bm : (ℝ → Space → Space) → (ℝ → Space → (Space →L[ℝ] Space)) →
    (ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) → ℤ × ℤ → ℝ → Space → ℝ}
    (hA : IsAmp A) (hB : IsAmp Bm) (h : HarmonicBounds) (T : Set (ℤ × ℤ)) (X : ℤ × ℤ → ℝ → Space → ℝ)
    (k : ℝ → Space → ℝ) {M : ℝ} (hM : 0 ≤ M) (hk : ∀ σ y, 0 ≤ k σ y) (hX : ∀ α σ y, 0 ≤ X α σ y)
    (hkX : ∀ α σ y, k σ y * X α σ y ≤ M) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) :
    IsRestBound (fun v G H ι σ y => k σ y * A v G H ι σ y
      * edgeSum h T (fun α => X α σ y) (fun κ => Bm v G H κ σ y) ι) v G H := by
  classical
  have h1 : IsRestBound (fun v G H ι σ y => ∑ α ∈ h.harmonics,
      ((k σ y * X α σ y * (if ι ∉ T then 0 else if ι - α ∈ T then 0 else 1))
          * (A v G H (ι - 0) σ y * Bm v G H (ι - α) σ y)
        + (k σ y * X α σ y * (if ι ∈ T then 0 else if -ι ∈ T then (if -ι - α ∈ T then 0 else 1) else 0))
          * (A v G H (ι - 0) σ y * Bm v G H (ι - -α) σ y))) v G H := by
    refine isRestBound_finsetSum _ fun α _ => IsRestBound.add ?_ ?_
    · refine isRestBound_prod hA hB _ hM (fun ι σ y => ?_) 0 α v G H
      exact abs_mul_le_of_le_one (mul_nonneg (hk σ y) (hX α σ y)) (hkX α σ y) (by split_ifs <;> norm_num)
        (by split_ifs <;> norm_num)
    · refine isRestBound_prod hA hB _ hM (fun ι σ y => ?_) 0 (-α) v G H
      exact abs_mul_le_of_le_one (mul_nonneg (hk σ y) (hX α σ y)) (hkX α σ y) (by split_ifs <;> norm_num)
        (by split_ifs <;> norm_num)
  refine isRestBound_congr h1 fun v' G' H' ι σ y => ?_
  simp only [sub_zero]
  rw [mul_edgeSum_eq]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

variable {C : Type} {nE nM : ℕ} {m : PieceWeights C nE nM} {P : ℝ} {h : HarmonicBounds}
  {w : Space → ℝ} {W : ℝ → Space → Space} {w₀ epsSup epsGradSup ratio : ℝ}

theorem epsRest_bound (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (β : Fin nE) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) :
    IsRestBound (fun v G H ι σ y => pieceEpsRestMode m h W v G H β ι σ y) v G H := by
  obtain ⟨D, hD⟩ := hWdecay
  have hD0 : 0 ≤ D := by
    have h0 := hD 0 0 0 (by norm_num)
    rw [norm_zero, add_zero, zero_add, pow_one, div_one] at h0
    exact (norm_nonneg _).trans h0
  have hy1 : ∀ y : Space, 1 ≤ 1 + ‖y‖ := fun y => le_add_of_nonneg_right (norm_nonneg y)
  have hw0 : ∀ y, 0 ≤ (m.epsP β).wt y := fun y => hm.eps_wt_nonneg β y
  have hwE : ∀ y, (m.epsP β).wt y ≤ epsSup := fun y =>
    (Finset.single_le_sum (f := fun b => (m.epsP β).wt y |> fun _ => (m.epsP b).wt y)
      (fun b _ => hm.eps_wt_nonneg b y) (Finset.mem_univ β)).trans (hm.eps_sum_le y)
  have hE0 : 0 ≤ epsSup := (hw0 0).trans (hwE 0)
  have hle : ∀ (y : Space) (j : ℕ), D / (1 + ‖y‖) ^ j ≤ D := fun y j =>
    div_le_self hD0 (one_le_pow₀ (hy1 y))
  have hA := isAmp_vort
  have b1 := edge_bound hA isAmp_vortGrad h (m.epsP β).modes (fun α σ y => velAmp W α σ y)
    (fun σ y => (m.epsP β).wt y) (M := epsSup * (3 * D)) (by positivity) (fun σ y => hw0 y)
    (fun α σ y => Real.sqrt_nonneg _)
    (fun α σ y => mul_le_mul (hwE y) ((SmoothPieceEps.velAmp_le W hD α σ y).trans (by
      have := hle y 1; rw [pow_one] at this; linarith)) (Real.sqrt_nonneg _) hE0) v G H
  have b2 := edge_bound hA hA h (m.epsP β).modes (fun α σ y => gradAmp (gradField W) α σ y)
    (fun σ y => (m.epsP β).wt y) (M := epsSup * (9 * D)) (by positivity) (fun σ y => hw0 y)
    (fun α σ y => Real.sqrt_nonneg _)
    (fun α σ y => mul_le_mul (hwE y) ((SmoothPieceEps.gradAmp_le W hD α σ y).trans (by
      have := hle y 2; linarith)) (Real.sqrt_nonneg _) hE0) v G H
  have b3 := edge_bound hA isAmp_vel h (m.epsP β).modes
    (fun α σ y => vortGradAmp (secondDerivField W) α σ y * (1 + ‖y‖))
    (fun σ y => (m.epsP β).wt y) (M := epsSup * (27 * (27 * D))) (by positivity) (fun σ y => hw0 y)
    (fun α σ y => mul_nonneg (Real.sqrt_nonneg _) (by positivity))
    (fun α σ y => by
      have h1 := SmoothPieceEps.vortGradAmp_le W hD α σ y
      have hp : 0 < 1 + ‖y‖ := by positivity
      have h2 : vortGradAmp (secondDerivField W) α σ y * (1 + ‖y‖) ≤ 27 * (27 * D) := by
        have e : 27 * (27 * (D / (1 + ‖y‖) ^ 3)) * (1 + ‖y‖) = 27 * (27 * (D / (1 + ‖y‖) ^ 2)) := by
          field_simp
        have := hle y 2
        nlinarith [mul_le_mul_of_nonneg_right h1 hp.le]
      exact mul_le_mul (hwE y) h2 (mul_nonneg (Real.sqrt_nonneg _) hp.le) hE0) v G H
  have b4 := edge_bound hA isAmp_grad h (m.epsP β).modes (fun α σ y => vortAmp (gradField W) α σ y)
    (fun σ y => (m.epsP β).wt y) (M := epsSup * (16 * (9 * D))) (by positivity) (fun σ y => hw0 y)
    (fun α σ y => Real.sqrt_nonneg _)
    (fun α σ y => mul_le_mul (hwE y) ((SmoothPieceEps.vortAmp_le W hD α σ y).trans (by
      have := hle y 2; nlinarith)) (Real.sqrt_nonneg _) hE0) v G H
  refine isRestBound_congr (((b1.neg.add b2.neg).add b3.neg).add b4.neg) fun v' G' H' ι σ y => ?_
  have hp : (0 : ℝ) < 1 + ‖y‖ := by positivity
  unfold pieceEpsRestMode
  rw [edgeSum_scale h (m.epsP β).modes (fun α => vortGradAmp (secondDerivField W) α σ y) (fun κ => velAmp v' κ σ y) ι
    hp.ne']
  ring

end Internal.PiecePassageDiffBoundEps

end Coercive

end Breakdown
