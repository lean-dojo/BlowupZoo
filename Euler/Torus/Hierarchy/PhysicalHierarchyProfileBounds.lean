/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PhysicalHierarchyProfileBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.ParentCoframeEstimates
public import Euler.Torus.Flow.WaveDivergence
public import Euler.Torus.Fourier.HolderTail
public import Euler.Torus.Hierarchy.LinearRelayBounds
public import Euler.Torus.Hierarchy.PhaseJetBounds

/-!
# From profile norms to Eulerian norms: Lemma 5.7 and the residual bound of Lemma 5.8

Bounds for a profile in scaled label and phase derivatives become bounds for its field in the
position. By `TorusEuler.transportedHierarchyProfile_frequency_jetBound`, if `ℓ⁻¹ ≤ D^a`,
`h = λ^(-1/2)` and `‖k‖ ≤ D λ`, a bound `γ C D^p λ^α` for the scaled profile through order `n` gives
a constant times `γ D^((max a 1 + 1) n + p) λ^(3n/2 + α)` for the field. The constant is
`(3·2ⁿ·2L)ⁿ C`, where `ℓʲ ‖DʲB‖ ≤ L D` for the derivative `B` of the inverse label map.
`Euler.Torus.Hierarchy.GraphNorms` and `Euler.Torus.Hierarchy.PhysicalVelocityBounds` use it.

## Motivation

A corrector of the expansion is a profile `f(t, a, s)` of the time, the label and the phase, and
its bounds are stated in weighted label and phase derivatives. How large are the spatial
derivatives of the field `x ↦ f(t, a, k · a)`, `a = X(t, ·)⁻¹(x)`, that it defines on the torus?
This module carries the Eulerian evaluation and the quantitative bounds of Lemma 5.7 of the paper
(equations (5.44) and (5.45), Section 5.6) and the Hölder bound for the residual in (5.48) of
Lemma 5.8. The step over a parent needs them to pass from the profile bounds of Theorem 5.6 to
bounds for the new velocity, its pressure and its residual, which Theorem 7.1 iterates. The
fields of Theorem 7.1 are the approximate solutions whose limit is the solution of Theorem 1.1.

## The idea

Rescale the label by the envelope radius `ℓ` and the phase by the profile width `h`. The Eulerian
reading is the rescaled profile composed with the graph `x ↦ (ℓ⁻¹ A t x, h⁻¹ k · A t x)` of the
inverse label map `A t`. Each spatial derivative is one derivative of the rescaled profile times
the slope of the graph, which is at most `ℓ⁻¹ + h⁻¹ ‖k‖` times the derivative `B` of `A t`. With
`ℓ⁻¹ ≤ D^a`, `h = λ^(-1/2)` and `‖k‖ ≤ D λ` the slope is at most a fixed power of the parent
bound `D` times `λ^(3/2)`, so `n` derivatives cost the `n`-th power of that number. A field
without phase has slope `ℓ⁻¹` only and pays no power of `λ`. A weight `γ(t)` in time passes
through, since every derivative is taken at a fixed time. Bounds for the derivatives through order
`m + 1` give the `C^{m,1/2}` norm, because a difference quotient with exponent `1/2` is at most
the geometric mean of the bounds of two consecutive orders. On the torus the oscillatory part is
read on the centered label cell and extended periodically. It vanishes near the faces of the cell,
so a bound proved inside the cell holds on its closure by continuity and everywhere by
periodicity.

## Main results

* **lemma** `TorusEuler.transportedHierarchyProfile_frequency_jetBound`: let `A t` be a smooth map
  of `ℝ³` with derivative `B (A t x)` at `x`, where `B` is smooth and `ℓ^j ‖D^j B‖ ≤ L D` for
  `j ≤ n`, and let `ℓ⁻¹ ≤ D^a`, `h = λ^(-1/2)`, `‖k‖ ≤ D λ` and `D, λ, L ≥ 1`. If `f t` is smooth
  in label and phase and the derivatives through order `n` of its rescaled profile are at most
  `γ C D^p λ^α`, then those of `x ↦ f t (A t x) (k · A t x)` are at most
  `(3 · 2ⁿ · 2L)ⁿ C D^((max a 1 + 1) n + p) γ λ^(3n/2 + α)`. This is (5.44) at one time.
* **lemma** `TorusEuler.transportedHierarchyMean_frequency_jetBound`: the same for a smooth field
  `mean` without phase: the derivatives through order `n` of `mean ∘ A t` are at most
  `(3 · 2ⁿ · L)ⁿ C D^((a + 1) n + p) λ^α`, with no factor `λ^(3n/2)`.
* **lemma** `TorusEuler.spatialHolderHalfNorm_le_of_uniformJets`: a smooth field on `ℝ³` whose
  derivatives through order `m + 1` are bounded by `B` is of class `C^{m,1/2}` with norm at most
  `3 (m + 1) B`. This is the step from (5.44) to (5.45).
* **definition** `TorusEuler.periodicHierarchyProfile`: the reading on the torus of a profile `f`
  with phase-independent part `mean`: `mean t ∘ A t` plus the periodic extension from the
  centered cell of the reading of `f - mean`.
* **lemma** `TorusEuler.periodicHierarchyProfile_jetBound`: if `A t` is smooth, has a continuous
  two-sided inverse and commutes with the integer translations, `f t` and `mean t` are smooth,
  `mean t` is periodic, and `f t = mean t` at the labels within `δ` of the faces of the cell
  (`0 < δ ≤ 1/2`), then this reading is smooth and periodic, and a bound for the derivatives
  through order `m` of the plain reading `transportedProfile A k f t` holds for it unchanged.
* **lemma** `TorusEuler.physicalHierarchy_residual_holder_rate`: if a field is
  `depthTail + χ' • primary` with both parts smooth, the derivatives through order two of
  `depthTail` are at most `Ctail λ^(7/4) λ^(-2P/3)` and those of `primary` at most
  `Cprimary λ^(7/4) γ`, and `λ ≥ 1`, `6 Ctail ≤ Cstep`, `6 Cprimary ≤ Cstep`, `|χ'| γ ≤ S`, then
  its `C^{1,1/2}` norm is at most `Cstep λ² (λ^(-2P/3) + S)`. This is the last bound of (5.48) at
  one time.
* **lemma** `TorusEuler.scaledPhaseProfile_jetBound_of_actual_weightedWordNorm`: the weighted norm
  `‖f‖_{[n],γ}` of (D.1), written as `hierarchyFiniteWordNorm` of `γ⁻¹ f`, bounds the derivatives
  through order `n` of the rescaled profile at each time `t` with `γ t > 0` by `γ t · 4ⁿ` times
  the norm, provided that the suprema in the norm are finite.
* **lemma** `TorusEuler.scaledCoframe_jet_bound`: if `ℓ D⁷ ≤ 1`, `D ≥ 1` and the `j`-th derivative
  of `B` is at most `L D^(7j+1)` for `j ≤ n`, then `ℓ^j` times it is at most `L D`.

## Relations

The chain rule along the graph is `TorusEuler.norm_iteratedFDeriv_transportedProfile_le`, and the
passage from coordinate derivatives to Fréchet derivatives is
`TorusEuler.scaledPhaseProfile_jetBound_of_coordinateBounds`, both in
`Euler.Torus.Hierarchy.PhaseJetBounds`, as is `TorusEuler.norm_iteratedFDeriv_sub_le_sqrt` for
the Hölder quotient. The periodic extension is `TorusEuler.localizedTransportedProfile` of
`Euler.Torus.Flow.WaveDivergence`. The finite norm and its word bound come from
`Euler.Torus.Hierarchy.ProductEstimates` and `Euler.Torus.Hierarchy.LinearRelayBounds`. The input
`‖D^j B‖ ≤ C_j D^(7j+1)` of `scaledCoframe_jet_bound` is the bound for the inverse Jacobian in
`TorusEuler.exists_parent_coefficientJetBounds` (`Euler.Torus.Flow.ParentCoframeEstimates`), the
Lean form of Proposition 5.1.

Inside the module, `transportedHierarchyProfile_frequency_jetBound` is
`transportedHierarchyProfile_jetBound` with the slope bound `physicalHierarchy_graph_cost`;
`transportedHierarchyMean_jetBound` is its corollary for `k = 0`, `h = 1`, `γ = 1`; and
`scaledPhaseProfile_jetBound_of_actual_weightedWordNorm` is a corollary of
`scaledPhaseProfile_jetBound_of_weightedFiniteNorm`.

These lemmas are used by the graph bounds of the expansion in `Euler.Torus.Hierarchy.GraphNorms`
and `Euler.Torus.Hierarchy.GraphReadoutBounds`, by the velocity, residual and pressure bounds of
the step in `Euler.Torus.Hierarchy.PhysicalVelocityBounds`,
`Euler.Torus.Hierarchy.PhysicalPressureBounds` and `Euler.Torus.Hierarchy.HigherPressure`, and by
`Euler.Torus.Hierarchy.StageCoefficientCaps` and `Euler.Torus.Induction.StagePressureBounds`.
`Euler.Torus.Paper.GraphReadout` states Lemma 5.7 in the form of the paper from them, with
`sum_spatialDerivativeWord_sup_le_of_jetBound` for the sum over multi-indices in (5.44). It is
the only user of `periodicHierarchyProfile`: the profiles of the main proof are invariant under
`(a, s) ↦ (a + n, s + k · n)` and need no extension. The modules
`Euler.Torus.Terminal.TimeGraphBounds` and `Euler.Torus.Terminal.PhysicalTimeReadout` use the
Hölder lemma for the auxiliary theorem.

## What stays open

Every statement is at one fixed time and takes its inputs as hypotheses: the inverse label map,
its derivative `B` and the bounds for `B` (Proposition 5.1), the bounds for the profile
(Theorem 5.6), the collar on which the oscillation vanishes, and the two parts of the residual.
The modules named above supply them, and take the supremum over the time slab. The constants are
explicit and not sharp; the residual bound replaces `λ^(7/4)` by `λ²`, as (5.48) does.
-/

@[expose] public section

open ContinuousLinearMap Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace TorusEuler

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform Eulerian jets through order `m+1` give the full spatial
half-Hölder norm through order `m`: if `g` is smooth on `ℝ³` and every Fréchet derivative of `g`
of order at most `m + 1` has norm at most `B ≥ 0` at every point, then `g` is of class
`C^{m,1/2}` (`SpatialHolderHalf m g`) and `spatialHolderHalfNorm m g ≤ 3 * (m + 1) * B`.
This is the step from (5.44) to (5.45) in the proof of Lemma 5.7 of the paper, and the bounds for
the velocity, the pressure and the residual of a stage all pass through it. The proof bounds each
difference quotient with exponent `1/2` by `2 * B`, the geometric mean of the bounds of two
consecutive orders (`norm_iteratedFDeriv_sub_le_sqrt`), and adds the `m + 1` orders. -/
theorem spatialHolderHalfNorm_le_of_uniformJets {g : Vec3 → E} {m : ℕ} {B : ℝ}
    (hg : ContDiff ℝ ∞ g) (hB : 0 ≤ B)
    (hjet : ∀ j ≤ m + 1, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    SpatialHolderHalf m g ∧ spatialHolderHalfNorm m g ≤ (3 * (m + 1) : ℝ) * B := by
  have hroot : Real.sqrt (2 * B * B) ≤ 2 * B :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith [sq_nonneg B])
  have hq (j : ℕ) (hj : j ≤ m) (p : Vec3 × Vec3) :
      spatialHolderHalfQuotient (iteratedFDeriv ℝ j g) p ≤ 2 * B := by
    by_cases hp : p.2 = 0
    · simp only [spatialHolderHalfQuotient, hp, add_zero, sub_self, norm_zero, zero_div]
      positivity
    · have h := norm_iteratedFDeriv_sub_le_sqrt hg hB hB
        (hjet j (by omega)) (hjet (j + 1) (Nat.succ_le_succ hj)) (p.1 + p.2) p.1
      rw [add_sub_cancel_left] at h
      exact (div_le_iff₀ (Real.sqrt_pos_of_pos (norm_pos_iff.mpr hp))).2
        (h.trans (mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)))
  refine ⟨⟨hg.of_le (by simp), fun j hj => ⟨
    ⟨B, forall_mem_range.mpr (hjet j (by omega))⟩, ⟨2 * B, forall_mem_range.mpr (hq j hj)⟩⟩⟩, ?_⟩
  unfold spatialHolderHalfNorm
  calc
    _ ≤ ∑ _ ∈ Finset.range (m + 1), (B + 2 * B) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact add_le_add (ciSup_le (hjet j (by omega))) (ciSup_le (hq j hj'))
    _ = _ := by simp; ring

/-- The inverse coframe bound from Proposition 5.1 loses only one fixed
power of the parent parameter after label derivatives are weighted: if `ell * D ^ 7 ≤ 1`,
`D ≥ 1`, and the `j`-th derivative of `B` is at most `L * D ^ (7 * j + 1)` for every `j ≤ n`,
then `ell ^ j` times that derivative is at most `L * D`. Here `B` stands for the derivative of
the inverse label map, which has a bound of this form by `exists_parent_coefficientJetBounds`.
The conclusion is the coefficient hypothesis of the graph bounds of this module, and the stage
estimates use it for each parent. The proof writes `ell ^ j * D ^ (7 * j)` as
`(ell * D ^ 7) ^ j ≤ 1`, as in Lemma D.2(c) of the paper. -/
theorem scaledCoframe_jet_bound {B : Vec3 → Vec3 →L[ℝ] Vec3} {ell D L : ℝ} {n : ℕ}
    (hell : 0 ≤ ell) (hD : 1 ≤ D) (hL : 0 ≤ L) (hscale : ell * D ^ (7 : ℕ) ≤ 1)
    (hB : ∀ j ≤ n, ∀ a, ‖iteratedFDeriv ℝ j B a‖ ≤ L * D ^ (7 * j + 1)) :
    ∀ j ≤ n, ∀ a, ell ^ j * ‖iteratedFDeriv ℝ j B a‖ ≤ L * D := by
  intro j hj a
  have hpos : 0 ≤ D := zero_le_one.trans hD
  calc
    _ ≤ ell ^ j * (L * D ^ (7 * j + 1)) :=
      mul_le_mul_of_nonneg_left (hB j hj a) (pow_nonneg hell _)
    _ = (ell * D ^ (7 : ℕ)) ^ j * (L * D) := by
      rw [pow_add, pow_one, mul_pow, ← pow_mul]
      ring
    _ ≤ _ := mul_le_of_le_one_left (mul_nonneg hL hpos)
      (pow_le_one₀ (by positivity) hscale)

/-- The transported derivative has a label cost and a phase cost. The
frozen carrier and width bounds put both at one fixed parent power times
`λ^(3/2)`. -/
theorem physicalHierarchy_graph_cost {ell h D freq : ℝ} {a : ℕ} {k : Vec3}
    (hD : 1 ≤ D) (hf : 1 ≤ freq)
    (hLabel : ell⁻¹ ≤ D ^ a) (hWidth : h = freq ^ (-1 / 2 : ℝ))
    (hCarrier : ‖k‖ ≤ D * freq) :
    ell⁻¹ + h⁻¹ * ‖k‖ ≤ 2 * D ^ max a 1 * freq ^ (3 / 2 : ℝ) := by
  have hf₀ := zero_lt_one.trans_le hf
  have hwidth : h⁻¹ = freq ^ (1 / 2 : ℝ) := by
    rw [hWidth, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hf₀.le, inv_inv]
  have hDpow : D ≤ D ^ max a 1 := by
    conv_lhs => rw [← pow_one D]
    exact pow_le_pow_right₀ hD (le_max_right _ _)
  have hfreq : 1 ≤ freq ^ (3 / 2 : ℝ) := Real.one_le_rpow hf (by norm_num)
  have hLabel' : ell⁻¹ ≤ D ^ max a 1 * freq ^ (3 / 2 : ℝ) :=
    (hLabel.trans (pow_le_pow_right₀ hD (le_max_left _ _))).trans
      (le_mul_of_one_le_right (by positivity) hfreq)
  have hPhase : h⁻¹ * ‖k‖ ≤ D ^ max a 1 * freq ^ (3 / 2 : ℝ) := calc
    _ ≤ freq ^ (1 / 2 : ℝ) * (D ^ max a 1 * freq) := by
      rw [hwidth]
      gcongr
      exact hCarrier.trans (mul_le_mul_of_nonneg_right hDpow hf₀.le)
    _ = _ := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hf₀, Real.rpow_one]
      ring
  linarith only [hLabel', hPhase]

/-- A common jet bound for the actual phase graph. The constants in front
of the graph cost depend only on the derivative order. -/
theorem transportedHierarchyProfile_jetBound {A : Velocity} {k : Vec3}
    {t ell h C gamma M Q : ℝ} {B : Vec3 → Vec3 →L[ℝ] Vec3}
    {f : ℝ → Vec3 → ℝ → E} {n : ℕ}
    (hell : 0 < ell) (hh : 0 < h) (hC : 0 ≤ C) (hgamma : 0 ≤ gamma) (hM : 0 ≤ M)
    (hQ : 1 ≤ Q) (hcost : (ell⁻¹ + h⁻¹ * ‖k‖) * C ≤ Q)
    (hA : ContDiff ℝ ∞ (A t))
    (hB : ∀ x, B (A t x) = fderiv ℝ (A t) x) (hBreg : ContDiff ℝ ∞ B)
    (hf : ContDiff ℝ ∞ (Function.uncurry (f t)))
    (hcoeff : ∀ j ≤ n, ∀ a, ell ^ j * ‖iteratedFDeriv ℝ j B a‖ ≤ C)
    (hprofile : PhaseJetBound n (gamma * M) (scaledPhaseProfile ell h (f t))) :
    PhaseJetBound n (((3 : ℝ) * (2 : ℝ) ^ n) ^ n * Q ^ n * (gamma * M))
      (transportedProfile A k f t) := by
  intro j hj x
  have hraw := norm_iteratedFDeriv_transportedProfile_le (k := k)
    hell hh hC hgamma hM hA hB hBreg hf j
    (fun i hi => hcoeff i (hi.trans hj)) (hprofile.mono_order hj) x
  have hbase : (2 : ℝ) ^ j * ((ell⁻¹ + h⁻¹ * ‖k‖) * C) ≤ (2 : ℝ) ^ n * Q :=
    mul_le_mul (pow_le_pow_right₀ (by norm_num) hj) hcost (by positivity) (by positivity)
  have hbase' : 1 ≤ (2 : ℝ) ^ n * Q :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hQ
  have hpower : ((2 : ℝ) ^ j * ((ell⁻¹ + h⁻¹ * ‖k‖) * C)) ^ j ≤ ((2 : ℝ) ^ n * Q) ^ n :=
    (pow_le_pow_left₀ (by positivity) hbase _).trans (pow_le_pow_right₀ hbase' hj)
  calc
    _ ≤ (3 : ℝ) ^ j * (((2 : ℝ) ^ j * ((ell⁻¹ + h⁻¹ * ‖k‖) * C)) ^ j * (gamma * M)) := hraw
    _ ≤ (3 : ℝ) ^ n * (((2 : ℝ) ^ n * Q) ^ n * (gamma * M)) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hj)
        (mul_le_mul_of_nonneg_right hpower (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow, mul_pow]; ring

/-- The Eulerian evaluation on the torus. The mean is periodic in the
labels and the oscillation is extended from the centered cell. For a profile `f`, a field `mean`
without phase and the inverse label map `A`, the value at `x` is `mean t (A t x)` plus the value
of `f - mean` at the representative `a` of the label `A t x` in the centered cell and at the
phase `k · a` (`localizedTransportedProfile`). This is the Eulerian reading of Lemma 5.7 of the
paper, for a wave vector `k` that need not be an integer vector. -/
def periodicHierarchyProfile (A : Velocity) (k : Vec3)
    (f : ℝ → Vec3 → ℝ → E) (mean : ℝ → Vec3 → E) (t : ℝ) : Vec3 → E :=
  mean t ∘ A t + localizedTransportedProfile A k (fun s a q => f s a q - mean s a) t

/-- The Eulerian jet bound passes to the actual smooth periodic extension
without any loss in the constant, including at cell faces. Assume that `A t` is smooth, has the
continuous two-sided inverse `X` and commutes with the integer translations, that `f t` and
`mean t` are smooth and `mean t` is periodic, and that `f t a q = mean t a` at every label `a`
with `|a i| > 1/2 - delta` for some `i`, where `0 < delta ≤ 1/2`. Then
`periodicHierarchyProfile A k f mean t` is smooth and periodic, and if all derivatives through
order `m` of `transportedProfile A k f t` are at most `M`, so are its own. This is the periodic
gluing in the proof of Lemma 5.7 of the paper, and `Euler.Torus.Paper.GraphReadout` uses it to
state that lemma in the paper's form. The two readings agree near every point whose label is
inside the cell. The set where the bound holds is closed and contains the image under `X` of the
open cell, hence of the closed cell, and every point is a lattice translate of such a point. -/
theorem periodicHierarchyProfile_jetBound {A : Velocity} {X : Vec3 → Vec3} {k : Vec3}
    {t delta M : ℝ} {f : ℝ → Vec3 → ℝ → E} {mean : ℝ → Vec3 → E} {m : ℕ}
    (hA : ContDiff ℝ ∞ (A t)) (hX : Continuous X)
    (hLeft : Function.LeftInverse X (A t)) (hRight : Function.LeftInverse (A t) X)
    (hAper : ∀ n : Fin 3 → ℤ, ∀ x, A t (x + latticeVector n) = A t x + latticeVector n)
    (hf : ContDiff ℝ ∞ (Function.uncurry (f t))) (hmean : ContDiff ℝ ∞ (mean t))
    (hmeanPer : SpatiallyPeriodic (mean t))
    (hdelta : 0 < delta) (hdelta' : delta ≤ 1 / 2)
    (hcollar : ∀ a, (∃ i : Fin 3, 1 / 2 - delta < |a i|) → ∀ q, f t a q = mean t a)
    (hjet : PhaseJetBound m M (transportedProfile A k f t)) :
    ContDiff ℝ ∞ (periodicHierarchyProfile A k f mean t) ∧
      SpatiallyPeriodic (periodicHierarchyProfile A k f mean t) ∧
      PhaseJetBound m M (periodicHierarchyProfile A k f mean t) := by
  let osc := fun s a q => f s a q - mean s a
  let g := periodicHierarchyProfile A k f mean t
  -- the oscillatory part vanishes in the collar of the cell faces
  have hzero (a : Vec3) (ha : ∃ i : Fin 3, 1 / 2 - delta < |a i|) :
      osc t a ⟪k, a⟫_ℝ = 0 := sub_eq_zero.mpr (hcollar a ha _)
  have hosc : ContDiff ℝ ∞ (fun a => osc t a ⟪k, a⟫_ℝ) := by
    exact (hf.sub (hmean.comp contDiff_fst)).comp (contDiff_id.prodMk (innerSL ℝ k).contDiff)
  -- smoothness and periodicity of the periodic reading
  have hg : ContDiff ℝ ∞ g := (hmean.comp hA).add
    (contDiff_localizedTransportedProfile hA hdelta hdelta' hosc hzero)
  have hperMean : SpatiallyPeriodic (mean t ∘ A t) := by
    intro n x
    simp only [Function.comp_apply, hAper n x, hmeanPer n (A t x)]
  have hperOsc := spatiallyPeriodic_localizedTransportedProfile hAper k osc
  have hper : SpatiallyPeriodic g := by
    intro n x
    exact congrArg₂ (· + ·) (hperMean n x) (hperOsc n x)
  -- near a point whose label is inside the cell, the periodic and the plain reading agree
  have hLocal (x : Vec3) (hx : A t x ∈ interior centeredCell) :
      g =ᶠ[𝓝 x] transportedProfile A k f t := by
    have heq := localizedTransportedProfile_eventuallyEq hA.continuous.continuousAt hx hdelta hzero
    filter_upwards [heq] with y hy
    change mean t (A t y) + localizedTransportedProfile A k osc t y = _
    rw [hy]
    change mean t (A t y) + (f t (A t y) ⟪k, A t y⟫_ℝ - mean t (A t y)) =
      f t (A t y) ⟪k, A t y⟫_ℝ
    abel
  refine ⟨hg, hper, fun j hj x => ?_⟩
  -- the set `S` where the bound of order `j` holds is closed and contains the points whose
  -- label is inside the cell
  let S : Set Vec3 := {z | ‖iteratedFDeriv ℝ j g z‖ ≤ M}
  have hS : IsClosed S :=
    isClosed_le (hg.continuous_iteratedFDeriv (m := j) (by simp)).norm continuous_const
  have hImage : X '' interior centeredCell ⊆ S := by
    rintro _ ⟨a, ha, rfl⟩
    have h := ((hLocal (X a) (by rwa [hRight])).iteratedFDeriv ℝ j).eq_of_nhds
    change ‖iteratedFDeriv ℝ j g (X a)‖ ≤ M
    rw [h]
    exact hjet j hj _
  -- a lattice translate of `x` has its label in the closed cell, so it lies in `S` by closure
  obtain ⟨n, hn⟩ := exists_sub_latticeVector_mem_centeredCell (A t x)
  have hArep : A t (x - latticeVector n) = A t x - latticeVector n := by
    have heq := hAper n (x - latticeVector n)
    rw [sub_add_cancel] at heq
    rw [heq, add_sub_cancel_right]
  have hrep : x - latticeVector n ∈ S := by
    have hnear : A t (x - latticeVector n) ∈ closure (interior centeredCell) := by
      rwa [closure_interior_centeredCell, hArep]
    have himg : X (A t (x - latticeVector n)) ∈ closure (X '' interior centeredCell) :=
      image_closure_subset_closure_image hX (mem_image_of_mem X hnear)
    rw [hLeft] at himg
    exact closure_minimal hImage hS himg
  -- the derivatives of a periodic field are periodic, which carries the bound back to `x`
  have hperiodicDeriv : iteratedFDeriv ℝ j g x = iteratedFDeriv ℝ j g (x - latticeVector n) := by
    have hcomp : (fun y => g (y + latticeVector n)) = g := funext (hper n)
    have h := congrArg (fun F : Vec3 → E => iteratedFDeriv ℝ j F (x - latticeVector n)) hcomp
    rw [iteratedFDeriv_comp_add_right, sub_add_cancel] at h
    exact h
  change ‖iteratedFDeriv ℝ j g x‖ ≤ M
  rw [hperiodicDeriv]
  exact hrep

/-- The improved estimate for a phase-independent component follows
from the same chain rule with zero carrier. -/
theorem transportedHierarchyMean_jetBound {A : Velocity}
    {t ell C M Q : ℝ} {B : Vec3 → Vec3 →L[ℝ] Vec3}
    {mean : Vec3 → E} {n : ℕ}
    (hell : 0 < ell) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hQ : 1 ≤ Q) (hcost : ell⁻¹ * C ≤ Q)
    (hA : ContDiff ℝ ∞ (A t))
    (hB : ∀ x, B (A t x) = fderiv ℝ (A t) x) (hBreg : ContDiff ℝ ∞ B)
    (hmean : ContDiff ℝ ∞ mean)
    (hcoeff : ∀ j ≤ n, ∀ a, ell ^ j * ‖iteratedFDeriv ℝ j B a‖ ≤ C)
    (hprofile : PhaseJetBound n M (scaledPhaseProfile ell 1 (fun a _ => mean a))) :
    PhaseJetBound n (((3 : ℝ) * (2 : ℝ) ^ n) ^ n * Q ^ n * M) (mean ∘ A t) := by
  have h := transportedHierarchyProfile_jetBound
    (t := t) (k := 0) (h := 1) (gamma := 1) (f := fun _ a _ => mean a)
    hell zero_lt_one hC zero_le_one hM hQ
    (by simpa only [norm_zero, mul_zero, add_zero] using hcost) hA hB hBreg
    (hmean.comp contDiff_fst) hcoeff (by simpa only [one_mul] using hprofile)
  have heq : transportedProfile A 0 (fun _ a _ => mean a) t = mean ∘ A t := by
    funext x
    simp [transportedProfile]
  rw [heq, one_mul] at h
  exact h

/-- Adding the unweighted depth remainder and differentiated switch
remainder gives the residual bound in (5.48). The common two-jet bounds
carry `λ^(7/4)`, which is bounded by `λ²`. Precisely, let `RV = depthTail + chiPrime • primary`
with both fields smooth on `ℝ³`, let the derivatives through order two of `depthTail` be at most
`Ctail * freq ^ (7/4) * freq ^ (-2 * P / 3)` and those of `primary` at most
`Cprimary * freq ^ (7/4) * gamma`, and let `freq ≥ 1`, `6 * Ctail ≤ Cstep`, `6 * Cprimary ≤ Cstep`
and `|chiPrime| * gamma ≤ S`. Then `RV` is of class `C^{1,1/2}` with norm at most
`Cstep * freq ^ 2 * (freq ^ (-2 * P / 3) + S)`. At a fixed time this is the bound for the residual
of the approximate solution in Lemma 5.8 of the paper, with `depthTail` the reading of the
remainder of the expansion, `primary` that of the leading wave with its divergence correction and
`chiPrime` the derivative of the switch. `Euler.Torus.Hierarchy.PhysicalVelocityBounds` applies
it at each time of the slab. The proof adds the two bounds and applies
`spatialHolderHalfNorm_le_of_uniformJets` with `m = 1`, which gives the factor `6`. -/
theorem physicalHierarchy_residual_holder_rate
    {depthTail primary RV : Vec3 → E} {freq Ctail Cprimary Cstep chiPrime gamma S : ℝ}
    {P : ℕ}
    (hf : 1 ≤ freq) (hCt : 0 ≤ Ctail) (hCp : 0 ≤ Cprimary) (hgamma : 0 ≤ gamma)
    (hCtail : 6 * Ctail ≤ Cstep) (hCprimary : 6 * Cprimary ≤ Cstep)
    (hSwitch : |chiPrime| * gamma ≤ S)
    (hRV : RV = depthTail + chiPrime • primary)
    (hTailReg : ContDiff ℝ ∞ depthTail) (hPrimaryReg : ContDiff ℝ ∞ primary)
    (hTail : PhaseJetBound 2 (Ctail * (freq ^ (7 / 4 : ℝ) * freq ^ (-2 * (P : ℝ) / 3))) depthTail)
    (hPrimary : PhaseJetBound 2 (Cprimary * freq ^ (7 / 4 : ℝ) * gamma) primary) :
    SpatialHolderHalf 1 RV ∧ spatialHolderHalfNorm 1 RV ≤
      Cstep * freq ^ (2 : ℝ) * (freq ^ (-2 * (P : ℝ) / 3) + S) := by
  let A := Ctail * (freq ^ (7 / 4 : ℝ) * freq ^ (-2 * (P : ℝ) / 3))
  let B := Cprimary * freq ^ (7 / 4 : ℝ) * gamma
  have hjets (j : ℕ) (hj : j ≤ 1 + 1) (x : Vec3) :
      ‖iteratedFDeriv ℝ j RV x‖ ≤ A + |chiPrime| * B := by
    have hD := iteratedFDeriv_add
      (hTailReg.of_le (show (j : WithTop ℕ∞) ≤ ∞ by simp))
      ((hPrimaryReg.const_smul chiPrime).of_le (show (j : WithTop ℕ∞) ≤ ∞ by simp))
    change iteratedFDeriv ℝ j (depthTail + chiPrime • primary) =
      iteratedFDeriv ℝ j depthTail + iteratedFDeriv ℝ j (chiPrime • primary) at hD
    rw [hRV, hD, Pi.add_apply]
    change ‖iteratedFDeriv ℝ j depthTail x + iteratedFDeriv ℝ j (fun y => chiPrime • primary y) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hPrimaryReg.contDiffAt.of_le (by simp))]
    exact (norm_add_le _ _).trans (add_le_add (hTail j hj x)
      (by rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hPrimary j hj x) (abs_nonneg _)))
  have hreg : ContDiff ℝ ∞ RV := hRV.symm ▸ hTailReg.add (hPrimaryReg.const_smul _)
  obtain ⟨hR, hNorm⟩ := spatialHolderHalfNorm_le_of_uniformJets hreg
    (show 0 ≤ A + |chiPrime| * B by dsimp [A, B]; positivity) hjets
  refine ⟨hR, hNorm.trans ?_⟩
  have hPower : freq ^ (7 / 4 : ℝ) ≤ freq ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hf (by norm_num)
  have hC : 0 ≤ Cstep := (by positivity : 0 ≤ 6 * Ctail).trans hCtail
  have hnon : 0 ≤ S := (by positivity : 0 ≤ |chiPrime| * gamma).trans hSwitch
  calc
    _ = (6 * Ctail) * freq ^ (7 / 4 : ℝ) * freq ^ (-2 * (P : ℝ) / 3) +
        (6 * Cprimary) * freq ^ (7 / 4 : ℝ) * (|chiPrime| * gamma) := by
      dsimp [A, B]
      ring
    _ ≤ Cstep * freq ^ (2 : ℝ) * freq ^ (-2 * (P : ℝ) / 3) +
        Cstep * freq ^ (2 : ℝ) * S := by gcongr
    _ = _ := by ring

/-- The actual finite weighted mixed-derivative norm can be used as input
to the Eulerian Fréchet jet estimates. Smoothness permits sorting every
coordinate word without changing its value. -/
theorem scaledPhaseProfile_jetBound_of_hierarchyRelayWordBound
    {T : Type*} {f : T → Vec3 → ℝ → E} {ell h M : ℝ} {n : ℕ}
    (hW : HierarchyRelayWordBound ell h n M (fun t => Function.uncurry (f t)))
    (t : T) (hf : ContDiff ℝ ∞ (Function.uncurry (f t))) :
    PhaseJetBound n ((4 : ℝ) ^ n * M) (scaledPhaseProfile ell h (f t)) := by
  apply scaledPhaseProfile_jetBound_of_coordinateBounds hf hW.1 ell h
  intro j hj p i
  let index : Fin 3 ⊕ Unit → Fin 4 := Sum.elim Fin.castSucc (fun _ => Fin.last 3)
  let d (a : Fin 4) := hierarchyMixedDirection ell h a 0
  have hdir (a : Fin 3 ⊕ Unit) : phaseCoordinateWeight ell h a • phaseCoordinateDirection a =
      d (index a) := by
    cases a with
    | inl k => simp [index, d, hierarchyMixedDirection, phaseCoordinateWeight]
    | inr u =>
      cases u
      simp only [index, d, hierarchyMixedDirection, phaseCoordinateWeight, Sum.elim_inr,
        Fin.lastCases_last]
  have hweight :
      (∏ r, phaseCoordinateWeight ell h (i r)) •
        iteratedFDeriv ℝ j (Function.uncurry (f t)) p (fun r => phaseCoordinateDirection (i r)) =
      iteratedFDeriv ℝ j (Function.uncurry (f t)) p (fun r => d (index (i r))) := by
    have hmap := (iteratedFDeriv ℝ j (Function.uncurry (f t)) p).toMultilinearMap.map_smul_univ
      (fun r => phaseCoordinateWeight ell h (i r)) (fun r => phaseCoordinateDirection (i r))
    simp_rw [← hdir]
    exact hmap.symm
  rw [hweight]
  let w := List.ofFn (fun r => index (i r))
  have hsort : w.mergeSort.Perm w := List.mergeSort_perm _ _
  have hw : w.mergeSort ∈ hierarchyAdmissibleWords (Fin 4) n := by
    refine mem_hierarchyAdmissibleWords.mpr ⟨?_, List.pairwise_mergeSort' _ _⟩
    rw [hsort.length_eq]
    simpa only [w, List.length_ofFn] using hj
  have h := hW.2 _ hw t p
  change ‖phaseOperatorWord (fun i _ => d i) w.mergeSort (Function.uncurry (f t)) p‖ ≤ M at h
  rw [phaseOperatorWord_constantDirections_perm d hf hsort] at h
  rw [phaseOperatorWord_constant_eq_iteratedFDeriv d hf] at h
  have hc {l : ℕ} (hl : l = j) :
      iteratedFDeriv ℝ l (Function.uncurry (f t)) p (fun r => d (index (i (Fin.cast hl r)))) =
        iteratedFDeriv ℝ j (Function.uncurry (f t)) p (fun r => d (index (i r))) := by
    subst l
    rfl
  simp only [w, List.get_ofFn] at h
  rw [hc List.length_ofFn] at h
  exact h

/-- Reading the finite norm on the normalized profile restores exactly
the time weight on every Eulerian jet. -/
theorem scaledPhaseProfile_jetBound_of_weightedFiniteNorm
    {T : Type*} {f : T → Vec3 → ℝ → E} {gamma : T → ℝ} {ell h M : ℝ} {n : ℕ}
    (hW : HierarchyRelayWordBound ell h n M
      (fun t => (gamma t)⁻¹ • Function.uncurry (f t)))
    (t : T) (hgamma : 0 < gamma t) (hf : ContDiff ℝ ∞ (Function.uncurry (f t))) :
    PhaseJetBound n (gamma t * ((4 : ℝ) ^ n * M)) (scaledPhaseProfile ell h (f t)) := by
  let normalized : T → Vec3 → ℝ → E := fun t a q => (gamma t)⁻¹ • f t a q
  have hNormReg : ContDiff ℝ ∞ (Function.uncurry (normalized t)) := hf.const_smul _
  have hNormJet := scaledPhaseProfile_jetBound_of_hierarchyRelayWordBound (f := normalized) hW t hNormReg
  intro j hj x
  have hy := hNormJet j hj x
  have hscale : scaledPhaseProfile ell h (normalized t) =
      fun p => (gamma t)⁻¹ • scaledPhaseProfile ell h (f t) p := rfl
  have hfscale : ContDiff ℝ ∞ (scaledPhaseProfile ell h (f t)) :=
    hf.comp (labelPhaseScale ell h).contDiff
  rw [hscale, iteratedFDeriv_const_smul_apply' (hfscale.contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgamma.le)] at hy
  rwa [← div_eq_inv_mul, div_le_iff₀ hgamma, mul_comm] at hy

/-- The graph bound with explicit dependence on the fixed parent power
and on the carrier frequency. The exponent `alpha` is the frequency
power of the supplied weighted hierarchy profile. Let `A t` be smooth with derivative
`B (A t x)` at `x`, where `B` is smooth and `ell ^ j` times its `j`-th derivative is at most
`L * D` for `j ≤ n`, and let `ell⁻¹ ≤ D ^ a`, `h = freq ^ (-1/2)`, `‖k‖ ≤ D * freq` and
`D, freq, L ≥ 1`. If `f t` is smooth in label and phase and the derivatives through order `n` of
its rescaled profile are at most `gamma * (C * D ^ p * freq ^ alpha)`, then the derivatives
through order `n` of `transportedProfile A k f t` are at most
`K * gamma * freq ^ (3 * n / 2 + alpha)` with
`K = (3 * 2 ^ n * (2 * L)) ^ n * C * D ^ ((max a 1 + 1) * n + p)`.
This is (5.44) of Lemma 5.7 of the paper at one time: each Eulerian derivative costs a fixed
power of `D` times `freq ^ (3/2)`. The graph bounds of the expansion and the residual bound of
the step use it. The proof puts the slope bound `physicalHierarchy_graph_cost` into
`transportedHierarchyProfile_jetBound`. -/
theorem transportedHierarchyProfile_frequency_jetBound {A : Velocity} {k : Vec3}
    {t ell h D freq L C gamma alpha : ℝ} {B : Vec3 → Vec3 →L[ℝ] Vec3}
    {f : ℝ → Vec3 → ℝ → E} {a p n : ℕ}
    (hell : 0 < ell) (hh : 0 < h) (hD : 1 ≤ D) (hfreq : 1 ≤ freq)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hgamma : 0 ≤ gamma)
    (hLabel : ell⁻¹ ≤ D ^ a) (hWidth : h = freq ^ (-1 / 2 : ℝ))
    (hCarrier : ‖k‖ ≤ D * freq)
    (hA : ContDiff ℝ ∞ (A t))
    (hB : ∀ x, B (A t x) = fderiv ℝ (A t) x) (hBreg : ContDiff ℝ ∞ B)
    (hf : ContDiff ℝ ∞ (Function.uncurry (f t)))
    (hcoeff : ∀ j ≤ n, ∀ x, ell ^ j * ‖iteratedFDeriv ℝ j B x‖ ≤ L * D)
    (hprofile : PhaseJetBound n (gamma * (C * D ^ p * freq ^ alpha))
      (scaledPhaseProfile ell h (f t))) :
    PhaseJetBound n
      (((3 : ℝ) * (2 : ℝ) ^ n * (2 * L)) ^ n * C *
        D ^ ((max a 1 + 1) * n + p) * (gamma * freq ^ ((3 : ℝ) * n / 2 + alpha)))
      (transportedProfile A k f t) := by
  let cap := 2 * L * D ^ (max a 1 + 1) * freq ^ (3 / 2 : ℝ)
  have hCap : 1 ≤ cap := by
    have hbase : 1 ≤ 2 * L := by linarith
    dsimp only [cap]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hbase (one_le_pow₀ hD))
      (Real.one_le_rpow hfreq (by norm_num))
  have hcost : (ell⁻¹ + h⁻¹ * ‖k‖) * (L * D) ≤ cap := calc
    _ ≤ (2 * D ^ max a 1 * freq ^ (3 / 2 : ℝ)) * (L * D) :=
      mul_le_mul_of_nonneg_right (physicalHierarchy_graph_cost hD hfreq hLabel hWidth hCarrier)
        (by positivity)
    _ = _ := by dsimp only [cap]; rw [pow_succ]; ring
  have hJ := transportedHierarchyProfile_jetBound (k := k) hell hh
    (show 0 ≤ L * D by positivity) hgamma
    (show 0 ≤ C * D ^ p * freq ^ alpha by positivity)
    hCap hcost hA hB hBreg hf hcoeff hprofile
  intro j hj x
  have hf₀ := zero_lt_one.trans_le hfreq
  have hp : (freq ^ (3 / 2 : ℝ)) ^ n = freq ^ ((3 : ℝ) * n / 2) := by
    rw [← Real.rpow_natCast (freq ^ (3 / 2 : ℝ)) n, ← Real.rpow_mul hf₀.le]
    congr 1
    ring
  refine (hJ j hj x).trans_eq ?_
  dsimp only [cap]
  rw [mul_pow ((3 : ℝ) * (2 : ℝ) ^ n) (2 * L) n,
    mul_pow (2 * L * D ^ (max a 1 + 1)), mul_pow (2 * L), ← pow_mul, hp,
    pow_add, Real.rpow_add hf₀]
  ring

/-- A phase-independent field loses only the fixed parent power at
every physical derivative and retains its exact frequency exponent. With `A t`, `B`, `ell`, `D`
and `L` as in `transportedHierarchyProfile_frequency_jetBound` and `freq > 0`: if `mean` is
smooth and the derivatives through order `n` of its rescaled profile are at most
`C * D ^ p * freq ^ alpha`, then those of `mean ∘ A t` are at most
`(3 * 2 ^ n * L) ^ n * C * D ^ ((a + 1) * n + p) * freq ^ alpha`. This is the last assertion of
Lemma 5.7 of the paper, which the bounds for the mean corrections use
(`Euler.Torus.Hierarchy.GraphReadoutBounds`). It is `transportedHierarchyMean_jetBound` with the
slope bound `ell⁻¹ * (L * D) ≤ L * D ^ (a + 1)`. -/
theorem transportedHierarchyMean_frequency_jetBound {A : Velocity}
    {t ell D freq L C alpha : ℝ} {B : Vec3 → Vec3 →L[ℝ] Vec3}
    {mean : Vec3 → E} {a p n : ℕ}
    (hell : 0 < ell) (hD : 1 ≤ D) (hfreq : 0 < freq)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hLabel : ell⁻¹ ≤ D ^ a)
    (hA : ContDiff ℝ ∞ (A t))
    (hB : ∀ x, B (A t x) = fderiv ℝ (A t) x) (hBreg : ContDiff ℝ ∞ B)
    (hmean : ContDiff ℝ ∞ mean)
    (hcoeff : ∀ j ≤ n, ∀ x, ell ^ j * ‖iteratedFDeriv ℝ j B x‖ ≤ L * D)
    (hprofile : PhaseJetBound n (C * D ^ p * freq ^ alpha)
      (scaledPhaseProfile ell 1 (fun a _ => mean a))) :
    PhaseJetBound n
      (((3 : ℝ) * (2 : ℝ) ^ n * L) ^ n * C * D ^ ((a + 1) * n + p) * freq ^ alpha)
      (mean ∘ A t) := by
  let cap := L * D ^ (a + 1)
  have hCap : 1 ≤ cap := one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hD)
  have hcost : ell⁻¹ * (L * D) ≤ cap := calc
    _ ≤ D ^ a * (L * D) := mul_le_mul_of_nonneg_right hLabel (by positivity)
    _ = _ := by dsimp only [cap]; rw [pow_succ]; ring
  have hJ := transportedHierarchyMean_jetBound hell
    (show 0 ≤ L * D by positivity) (show 0 ≤ C * D ^ p * freq ^ alpha by positivity)
    hCap hcost hA hB hBreg hmean hcoeff hprofile
  intro j hj x
  refine (hJ j hj x).trans_eq ?_
  dsimp only [cap]
  rw [mul_pow L, ← pow_mul, mul_pow, pow_add]
  ring

/-- The ordered coordinate words dominate the multi-index sum in (5.44).
Each word is bounded by the Fréchet jet at the same order. -/
theorem sum_spatialDerivativeWord_sup_le_of_jetBound
    {g : Vec3 → E} {m : ℕ} {M : ℝ} (hg : ContDiff ℝ ∞ g)
    (hjet : PhaseJetBound m M g) :
    (∑ i : Fin m → Fin 3, spatialSupNorm (spatialDerivativeWord (List.ofFn i) g)) ≤
      (3 : ℝ) ^ m * M := by
  have hword (i : Fin m → Fin 3) (x : Vec3) :
      spatialDerivativeWord (List.ofFn i) g x =
        iteratedFDeriv ℝ m g x (fun j => coordinateDirection (i j)) := by
    rw [spatialDerivativeWord_eq_iteratedFDeriv hg]
    simp only [List.get_ofFn]
    have hcast {l : ℕ} (hl : l = m) :
        iteratedFDeriv ℝ l g x (fun j => coordinateDirection (i (Fin.cast hl j))) =
          iteratedFDeriv ℝ m g x (fun j => coordinateDirection (i j)) := by
      subst l
      rfl
    exact hcast List.length_ofFn
  have hpoint (i : Fin m → Fin 3) (x : Vec3) :
      ‖spatialDerivativeWord (List.ofFn i) g x‖ ≤ M := by
    rw [hword]
    have hEval := (iteratedFDeriv ℝ m g x).le_opNorm (fun j => coordinateDirection (i j))
    simpa [coordinateDirection] using
      hEval.trans (mul_le_mul_of_nonneg_right (hjet m le_rfl x)
        (Finset.prod_nonneg fun j _ => norm_nonneg _))
  calc
    _ ≤ ∑ _i : Fin m → Fin 3, M := Finset.sum_le_sum fun i _ => ciSup_le (hpoint i)
    _ = _ := by simp

/-- The normalized finite directional norm itself supplies the graph
input. Its boundedness is explicit, since a real supremum requires it. Suppose that, for every
sorted word of at most `n` weighted label and phase derivatives, the values of the word on the
normalized profiles `(gamma t)⁻¹ • f t` are bounded above. Then at each `t` with `gamma t > 0` and
`f t` smooth, the rescaled profile has all derivatives through order `n` at most
`gamma t * (4 ^ n * N)`, where `N` is `hierarchyFiniteWordNorm` of the normalized profiles, the
Lean form of the norm `‖f‖_{[n],γ}` of (D.1) of the paper. This is how the norms of Theorem 5.6
enter the graph bounds (`Euler.Torus.Hierarchy.GraphNorms`, `Euler.Torus.Hierarchy.HigherPressure`,
`Euler.Torus.Hierarchy.PhysicalPressureBounds`). It is
`scaledPhaseProfile_jetBound_of_weightedFiniteNorm` applied to the word bound that the norm gives
(`hierarchyRelayWordBound_of_finiteNorm`). -/
theorem scaledPhaseProfile_jetBound_of_actual_weightedWordNorm
    {T : Type*} {f : T → Vec3 → ℝ → E} {gamma : T → ℝ} {ell h : ℝ} {n : ℕ}
    (hbdd : ∀ w ∈ hierarchyAdmissibleWords (Fin 4) n,
      BddAbove (hierarchyJetValues False (hierarchyMixedDirection ell h) w
        (fun t => (gamma t)⁻¹ • Function.uncurry (f t))))
    (t : T) (hgamma : 0 < gamma t) (hf : ContDiff ℝ ∞ (Function.uncurry (f t))) :
    PhaseJetBound n (gamma t * ((4 : ℝ) ^ n *
      hierarchyFiniteWordNorm False (hierarchyMixedDirection ell h) n
        (fun t => (gamma t)⁻¹ • Function.uncurry (f t))))
      (scaledPhaseProfile ell h (f t)) :=
  scaledPhaseProfile_jetBound_of_weightedFiniteNorm
    (hierarchyRelayWordBound_of_finiteNorm hbdd) t hgamma hf

end

end TorusEuler
