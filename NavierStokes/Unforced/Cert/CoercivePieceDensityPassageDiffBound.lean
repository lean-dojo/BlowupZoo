/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveDensityPassageRestBound
public import NavierStokes.Unforced.Cert.CoerciveSmoothPieceDensityBase
public import NavierStokes.Unforced.Cert.CoercivePieceDensityPassageDiffBoundBlock
import PDE.Analysis.ENNReal.Basic
import PDE.Analysis.Scalar.Inequalities
import PDE.Analysis.Scalar.Inequalities.Basic
import PDE.Analysis.Scalar.Sums
import PDE.Analysis.Topology.Series

/-!
# The rest and block terms of piece weights depend continuously on the mode amplitudes

The rest and block terms of piece weights must converge in `L¹` in the passage to the limit, but
they are quadratic in mode amplitudes that converge only in `L²`.
`Breakdown.Coercive.Internal.PiecePassageDiffBound.rest_diff_bound` gives the bound for this: for
admissible piece weights, a bounded `w` and a `C²` profile that decays, the family `pieceRest` is a
rest bound (`IsRestBound`). `Breakdown.Coercive.Internal.PiecePassageDiffBound.block_diff_bound` is
the same for the block term `pieceBlock`, placed at the mode `(0, 0)`.
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassageSubsequence` uses both.

## Motivation

In the passage to the limit the rest terms and the block terms of the approximants must
converge, in `L¹` over one period, to those of the limit. These terms are quadratic in the mode
amplitudes, and the approximants converge only in `L²`. This module proves the quantitative
bound that makes the convergence work. It serves the coercive estimate of a certificate
(question `unforced`); the coercive and cell chains reach it.

## The idea

At a point `(σ, y)` let `A(v)` be the sum over the modes of the squares of the five amplitudes
of `v`, with the velocity amplitude divided by `1 + |y|` (`ampTotal`), and let `D(u, v)` be the
same sum for the differences of the modes (`diffTotal`). A family `R(v)_ι` of real functions is
called a rest bound (`IsRestBound`) if there is `K` with `Σ_ι |R(v)_ι| ≤ K A(v)` and, for every
`t > 0` and every `u`, `Σ_ι |R(u)_ι - R(v)_ι| ≤ K (1 + 1/t) D(u, v) + K t A(v)`. A product of
two amplitudes with a bounded coefficient has this property: write
`a'b' - ab = (a' - a)(b' - b) + a (b' - b) + (a' - a) b` and use the Young inequality with the
parameter `t` on the two mixed terms. Rest bounds are stable under finite sums. The module
shows that the values of the base density, the rest terms of each `eps` and `mu` piece and the
block terms are rest bounds. A block term has no mode index; it is placed at the mode `(0, 0)`
(`atOrigin`).

## Main results

The piece weights are admissible, the profile `W` is twice continuously differentiable and
decays, and the weight is bounded where stated.

* **all** `Breakdown.Coercive.Internal.PiecePassageDiffBound.rest_diff_bound`: the family
  `pieceRest` is a rest bound at every `(v, G, H)`.
* **all** `Breakdown.Coercive.Internal.PiecePassageDiffBound.block_diff_bound`: the block term
  `pieceBlock`, placed at the mode `(0, 0)`, is a rest bound.
* **all** `Breakdown.Coercive.Internal.PiecePassageDiffBound.base_bound`,
  `Breakdown.Coercive.Internal.PiecePassageDiffBound.base_coeff_bounds`: the values of the base
  density form a rest bound; its five coefficients are bounded uniformly in the mode and in
  `y`, the last one after multiplication by `(1 + |y|)²`.
* **all** `Breakdown.Coercive.Internal.PiecePassageDiffBound.epsRest_bound`,
  `Breakdown.Coercive.Internal.PiecePassageDiffBound.muRest_bound`,
  `Breakdown.Coercive.Internal.PiecePassageDiffBound.epsBlock_bound`,
  `Breakdown.Coercive.Internal.PiecePassageDiffBound.muBlock_bound`: the four kinds of terms of
  one piece are rest bounds; these restate theorems of the three modules named under
  Relations.
* **definition** `Breakdown.Coercive.Internal.PiecePassageDiffBound.atOrigin`: the family that
  equals a given function at the mode `(0, 0)` and zero at the other modes.
* **general lemma** `Breakdown.Coercive.Internal.PiecePassageDiffBound.isRestBound_sum`,
  `Breakdown.Coercive.Internal.PiecePassageDiffBound.isRestBound_congr`,
  `Breakdown.Coercive.Internal.DensityPassageRestBound.restBound_of_zero` (in
  `NavierStokes.Unforced.Cert.CoerciveDensityPassageRestBound`): finite sums of rest bounds, equal
  families and the zero family are rest bounds.

## Relations

The notion `Breakdown.Coercive.Internal.DensityPassageRestBound.IsRestBound` and the product
lemma are defined in `NavierStokes.Unforced.Cert.CoerciveDensityPassageRestBound`. The four
bounds for one piece come from
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassageDiffBoundEps`,
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassageDiffBoundMu` and
`NavierStokes.Unforced.Cert.CoercivePieceDensityPassageDiffBoundBlock`. The two end theorems
are used in `NavierStokes.Unforced.Cert.CoercivePieceDensityPassageSubsequence`;
`NavierStokes.Unforced.Cert.ExtendedCoercivePassageDiff` reuses the lemmas for a model with a
weak second derivative.

## What stays open

The bounds are for given piece weights and a given profile. That the weights are admissible
and that the profile decays are hypotheses, which a certificate supplies.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.PiecePassageDiffBound

open DensityPassageRestBound

section General

variable {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
  {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}

theorem isRestBound_congr {R R' : (ℝ → Space → Space) → (ℝ → Space → (Space →L[ℝ] Space)) →
    (ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) → ℤ × ℤ → ℝ → Space → ℝ}
    (hR : IsRestBound R v G H) (e : ∀ v G H ι σ y, R v G H ι σ y = R' v G H ι σ y) :
    IsRestBound R' v G H := by
  have : R = R' := by
    funext a b c ι σ y
    exact e a b c ι σ y
  subst this
  exact hR

theorem isRestBound_sum {κ : Type} (s : Finset κ)
    {R : κ → (ℝ → Space → Space) → (ℝ → Space → (Space →L[ℝ] Space)) →
      (ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) → ℤ × ℤ → ℝ → Space → ℝ}
    (hR : ∀ i ∈ s, IsRestBound (R i) v G H) :
    IsRestBound (fun v G H ι σ y => ∑ i ∈ s, R i v G H ι σ y) v G H := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact DensityPassageRestBound.restBound_of_zero _ _ _
  | insert a s ha ih =>
    have hs := (hR a (Finset.mem_insert_self a s)).add (ih fun i hi => hR i (Finset.mem_insert_of_mem hi))
    refine isRestBound_congr hs fun _ _ _ _ _ _ => ?_
    rw [Finset.sum_insert ha]

/-- The family that equals a given function at the mode `(0, 0)` and zero at the other modes. -/
def atOrigin (B : (ℝ → Space → Space) → (ℝ → Space → (Space →L[ℝ] Space)) →
    (ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) → ℝ → Space → ℝ)
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (ι : ℤ × ℤ) (σ : ℝ) (y : Space) : ℝ :=
  if ι = 0 then B v G H σ y else 0

end General

section Pieces

variable {C : Type} {nE nM : ℕ} {m : PieceWeights C nE nM} {P : ℝ} {h : HarmonicBounds}
  {w : Space → ℝ} {W : ℝ → Space → Space} {w₀ epsSup epsGradSup ratio : ℝ}

theorem base_coeff_bounds (hA : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hwB : ∃ B, ∀ y, w y ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (ι : ℤ × ℤ) (y : Space),
      |m.convD (m.classOf ι) y - m.c| ≤ M ∧ |1 - m.convD (m.classOf ι) y| ≤ M ∧
      |1 / 4 - m.convZ (m.classOf ι) y| ≤ M ∧
      |m.convZ (m.classOf ι) y - ModeWeights.secondDerivNorm (m.convD (m.classOf ι)) y - m.c * w y| ≤ M ∧
      |ModeWeights.secondDerivNorm (m.convZ (m.classOf ι)) y * (1 + ‖y‖) ^ 2| ≤ M := by
  obtain ⟨BD, hBD⟩ := hA.convD_decay
  obtain ⟨BZ, hBZ⟩ := hA.convZ_decay
  obtain ⟨HD, -, hHD⟩ := SmoothPieceDensity.secondDerivNorm_convD_bound_base m P h w W hA
  obtain ⟨Bw, hBw⟩ := hwB
  refine ⟨1 + |BD| + |BZ| + |HD| + |Bw|, by positivity, fun ι y => ?_⟩
  set cl := m.classOf ι
  have hc0 := hA.c_pos
  have hc1 := hA.c_lt_one
  have hd0 := hA.convD_nonneg cl y
  have hdB : m.convD cl y ≤ |BD| := by
    have := hBD cl y 0 (by norm_num)
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_abs_self _))
  have hz : |m.convZ cl y| ≤ |BZ| := by
    have := hBZ cl y 0 (by norm_num)
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this.trans (le_abs_self _)
  have hhz : (1 + ‖y‖) ^ 2 * ModeWeights.secondDerivNorm (m.convZ cl) y ≤ |BZ| :=
    (hBZ cl y 2 le_rfl).trans (le_abs_self _)
  have hhz0 : 0 ≤ ModeWeights.secondDerivNorm (m.convZ cl) y := norm_nonneg _
  have hhd0 : 0 ≤ ModeWeights.secondDerivNorm (m.convD cl) y := norm_nonneg _
  have hhd : ModeWeights.secondDerivNorm (m.convD cl) y ≤ |HD| := (hHD cl y).trans (le_abs_self _)
  have hw0 : 0 ≤ w y := hA.weight_pos.le.trans (hA.weight_lower y)
  have hwb : w y ≤ |Bw| := (hBw y).trans (le_abs_self _)
  have hcw : 0 ≤ m.c * w y := mul_nonneg hc0.le hw0
  have hcw' : m.c * w y ≤ |Bw| := by nlinarith
  have a1 := abs_nonneg BD
  have a2 := abs_nonneg BZ
  have a3 := abs_nonneg HD
  have a4 := abs_nonneg Bw
  have hz' := abs_le.1 hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_of_nonneg (by positivity), mul_comm]; linarith

theorem base_bound (hA : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hwB : ∃ B, ∀ y, w y ≤ B) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) :
    IsRestBound (fun v G H ι σ y => modeVals v G H ι σ y (baseDensity m.convD m.convZ (m.classOf ι) m.c w y))
      v G H := by
  obtain ⟨M, hM0, hM⟩ := base_coeff_bounds hA hwB
  refine ⟨2 * M, by positivity, fun σ y => ?_, fun t ht u Gu Hu σ y => ?_⟩
  · unfold ampTotal
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun ι => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨c1, c2, c3, c4, c5⟩ := hM ι y
    have hy : 0 < 1 + ‖y‖ := by positivity
    have ex : ModeWeights.secondDerivNorm (m.convZ (m.classOf ι)) y * velAmp v ι σ y ^ 2
        = (ModeWeights.secondDerivNorm (m.convZ (m.classOf ι)) y * (1 + ‖y‖) ^ 2) * (velAmp v ι σ y / (1 + ‖y‖)) ^ 2 := by
      field_simp
    have hv2 : (velAmp v ι σ y / (1 + ‖y‖)) ^ 2 = cnormSq (modeVel ι v σ y) / (1 + ‖y‖) ^ 2 := by
      rw [div_pow, velAmp, sqrt_cnormSq_sq]
    unfold modeVals baseDensity
    dsimp only
    rw [ex]
    have t1 := abs_mul_sq_le_of_abs_le (a := secondDerivAmp H ι σ y) c1
    have t2 := abs_mul_sq_le_of_abs_le (a := vortGradAmp H ι σ y) c2
    have t3 := abs_mul_sq_le_of_abs_le (a := vortAmp G ι σ y) c3
    have t4 := abs_mul_sq_le_of_abs_le (a := gradAmp G ι σ y) c4
    have t5 := abs_mul_sq_le_of_abs_le (a := velAmp v ι σ y / (1 + ‖y‖)) c5
    rw [secondDerivAmp, sqrt_cnormSq_sq] at t1
    rw [vortGradAmp, sqrt_cnormSq_sq] at t2
    rw [vortAmp, sqrt_cnormSq_sq] at t3
    rw [gradAmp, sqrt_cnormSq_sq] at t4
    rw [hv2] at t5
    rw [secondDerivAmp, vortGradAmp, vortAmp, gradAmp, sqrt_cnormSq_sq, sqrt_cnormSq_sq, sqrt_cnormSq_sq,
      sqrt_cnormSq_sq, hv2]
    have p1 := cnorm_nonneg (modeSecondDeriv ι H σ y)
    have p2 := cnorm_nonneg (curlGradOfSecondDeriv (modeSecondDeriv ι H σ y))
    have p3 := cnorm_nonneg (modeGrad ι G σ y)
    have p4 := cnorm_nonneg (curlOfGrad (modeGrad ι G σ y))
    have p5 : 0 ≤ cnormSq (modeVel ι v σ y) / (1 + ‖y‖) ^ 2 :=
      div_nonneg (cnorm_nonneg _) (by positivity)
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)) t5) |>.trans ?_
    nlinarith
  · unfold ampTotal diffTotal
    refine tsum_le_mul_tsum_add_mul_tsum fun ι => ?_
    obtain ⟨c1, c2, c3, c4, c5⟩ := hM ι y
    have hy : 0 < 1 + ‖y‖ := by positivity
    have exu : ModeWeights.secondDerivNorm (m.convZ (m.classOf ι)) y * velAmp u ι σ y ^ 2
        = (ModeWeights.secondDerivNorm (m.convZ (m.classOf ι)) y * (1 + ‖y‖) ^ 2) * (velAmp u ι σ y / (1 + ‖y‖)) ^ 2 := by
      field_simp
    have exv : ModeWeights.secondDerivNorm (m.convZ (m.classOf ι)) y * velAmp v ι σ y ^ 2
        = (ModeWeights.secondDerivNorm (m.convZ (m.classOf ι)) y * (1 + ‖y‖) ^ 2) * (velAmp v ι σ y / (1 + ‖y‖)) ^ 2 := by
      field_simp
    unfold modeVals baseDensity
    dsimp only
    rw [exu, exv]
    have q0 : 0 < t := ht
    have t1 := abs_mul_sq_sub_mul_sq_le (a := secondDerivAmp H ι σ y) (a' := secondDerivAmp Hu ι σ y) c1 (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (Breakdown.Coercive.Internal.DensityPassageRestBound.sqrt_cnormSq_sub_le _ _) q0
    have t2 := abs_mul_sq_sub_mul_sq_le (a := vortGradAmp H ι σ y) (a' := vortGradAmp Hu ι σ y) c2 (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (Breakdown.Coercive.Internal.DensityPassageRestBound.sqrt_cnormSq_sub_le _ _) q0
    have t3 := abs_mul_sq_sub_mul_sq_le (a := vortAmp G ι σ y) (a' := vortAmp Gu ι σ y) c3 (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (Breakdown.Coercive.Internal.DensityPassageRestBound.sqrt_cnormSq_sub_le _ _) q0
    have t4 := abs_mul_sq_sub_mul_sq_le (a := gradAmp G ι σ y) (a' := gradAmp Gu ι σ y) c4 (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (Breakdown.Coercive.Internal.DensityPassageRestBound.sqrt_cnormSq_sub_le _ _) q0
    have t5 := abs_mul_sq_sub_mul_sq_le (a := velAmp v ι σ y / (1 + ‖y‖)) (a' := velAmp u ι σ y / (1 + ‖y‖)) c5
      (div_nonneg (Real.sqrt_nonneg _) hy.le) (div_nonneg (Real.sqrt_nonneg _) hy.le) (amp_sub_div_le _ _ hy) q0
    have p1 := cnorm_nonneg (modeSecondDeriv ι H σ y)
    have p2 := cnorm_nonneg (curlGradOfSecondDeriv (modeSecondDeriv ι H σ y))
    have p3 := cnorm_nonneg (modeGrad ι G σ y)
    have p4 := cnorm_nonneg (curlOfGrad (modeGrad ι G σ y))
    have p5 : 0 ≤ cnormSq (modeVel ι v σ y) / (1 + ‖y‖) ^ 2 :=
      div_nonneg (cnorm_nonneg _) (by positivity)
    have d1 := cnorm_nonneg (modeSecondDeriv ι Hu σ y - modeSecondDeriv ι H σ y)
    have d2 := cnorm_nonneg (curlGradOfSecondDeriv (modeSecondDeriv ι Hu σ y) - curlGradOfSecondDeriv (modeSecondDeriv ι H σ y))
    have d3 := cnorm_nonneg (modeGrad ι Gu σ y - modeGrad ι G σ y)
    have d4 := cnorm_nonneg (curlOfGrad (modeGrad ι Gu σ y) - curlOfGrad (modeGrad ι G σ y))
    have d5 : 0 ≤ cnormSq (modeVel ι u σ y - modeVel ι v σ y) / (1 + ‖y‖) ^ 2 :=
      div_nonneg (cnorm_nonneg _) (by positivity)
    refine ofReal_abs_le_ofReal_mul_add (by positivity) (by positivity) (by linarith) (by linarith) ?_
    rw [sum_five_mul_sq_sub_eq]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)) t5) |>.trans (le_of_eq ?_)
    simp only [secondDerivAmp, vortGradAmp, vortAmp, gradAmp, velAmp, div_pow, sqrt_cnormSq_sq]
    ring

theorem epsRest_bound (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (_hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2))
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (β : Fin nE) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) :
    IsRestBound (fun v G H ι σ y => pieceEpsRestMode m h W v G H β ι σ y) v G H :=
  PiecePassageDiffBoundEps.epsRest_bound hm hWdecay β v G H

theorem muRest_bound (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (_hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2))
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (β : Fin nM) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) :
    IsRestBound (fun v G _ ι σ y => pieceMuRestMode m h W v G β ι σ y) v G H :=
  PiecePassageDiffBoundMu.muRest_bound hm hWdecay β v G H

theorem epsBlock_bound (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2))
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (β : Fin nE) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) :
    IsRestBound (atOrigin fun v G H σ y => pieceEpsBlock m W v G H β σ y) v G H :=
  PiecePassageDiffBoundBlock.epsBlock_bound hm hW hWdecay β v G H

theorem muBlock_bound (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (_hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2))
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (β : Fin nM) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) :
    IsRestBound (atOrigin fun v G _ σ y => pieceMuBlock m W v G β σ y) v G H :=
  PiecePassageDiffBoundBlock.muBlock_bound hm hWdecay β v G H

theorem rest_diff_bound (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2))
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (hwb : ∃ B, ∀ y, w y ≤ B) (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) :
    IsRestBound (fun v G H ι σ y => pieceRest m h w W v G H ι σ y) v G H :=
  ((base_bound hm hwb v G H).add (isRestBound_sum Finset.univ fun β _ => epsRest_bound hm hW hWdecay β v G H)).add
    (isRestBound_sum Finset.univ fun β _ => muRest_bound hm hW hWdecay β v G H)

theorem block_diff_bound (hm : m.IsAdmissible P h w W w₀ epsSup epsGradSup ratio)
    (hW : ContDiff ℝ 2 (fun z : ℝ × Space => W z.1 z.2))
    (hWdecay : ∃ D, ∀ σ y, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (W σ) y‖ ≤ D / (1 + ‖y‖) ^ (j + 1))
    (v : ℝ → Space → Space) (G : ℝ → Space → (Space →L[ℝ] Space))
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) :
    IsRestBound (atOrigin fun v G H σ y => pieceBlock m W v G H σ y) v G H := by
  refine isRestBound_congr ((isRestBound_sum Finset.univ fun β _ => epsBlock_bound hm hW hWdecay β v G H).add
    (isRestBound_sum Finset.univ fun β _ => muBlock_bound hm hW hWdecay β v G H)) fun a b c ι σ y => ?_
  unfold atOrigin pieceBlock
  by_cases h0 : ι = 0
  · simp only [ite_eq_left h0]
  · simp only [ite_eq_right h0, Finset.sum_const_zero, add_zero]

end Pieces

end Internal.PiecePassageDiffBound

end Coercive

end Breakdown
