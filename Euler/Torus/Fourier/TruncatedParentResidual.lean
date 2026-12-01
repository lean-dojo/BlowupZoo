/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TruncatedParentResidual.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Fourier.CutoffResidual
public import Euler.Torus.Fourier.TruncatedParentAdmissibility
public import Euler.Torus.Schedule.FrequencyLattice
public import Euler.Torus.Schedule.InductionBudget
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Hölder bounds for the projected residual (5.58) of the truncated velocity

Each tensor in `div(v ⊗ S_Λ V + V ⊗ v + (Id - S_Λ)(V ⊗ V))`, where `v = S_Λ V - V`, contains a tail
of the cutoff. `TorusEuler.truncatedEulerProjectedResidual_holder_bound`: if `proj` is bounded on
periodic `C^{1,1/2}` fields, `proj` of `S_Λ R_V` plus this divergence has `C^{1,1/2}` norm at most
`Cr ‖R_V‖_{C^{1,1/2}} + Ct Λ^{2-P} (1 + ‖V‖_{C^{P,1/2}})²`. Here `P ≥ 2`, `Λ ≥ 1`, `ψ` is smooth,
supported in `|ξ| ≤ 2`, one on the unit ball, and neither constant depends on `Λ` or `V`.
`Euler.Torus.Induction.TruncatedChildStage` applies it.

## Motivation

How large is the residual of the truncated velocity `u = S_Λ V`? Proposition 5.11 of the paper
writes it as `R_u = ℙ[S_Λ R_V + div(v_Λ ⊗ u + V ⊗ v_Λ + (Id - S_Λ)(V ⊗ V))]`, equation (5.58), and
bounds it in `C^{1,1/2}` by `C ‖R_V‖_{C^{1,1/2}} + C_{2,P} ε_Λ` with
`ε_Λ = Λ^{2-P} (1 + ‖V‖_{C^{P,1/2}})²`, equations (5.55) and (5.56). This module proves the spatial
norm estimates for the right side of (5.58) and the first bound of (5.56), for `v_Λ = u - V`, at a
fixed time. It also proves two inequalities of Section 7 that turn these bounds into the rate that
the next step of the induction needs: the truncation error (7.12), and the residual bound in item 5
of the proof of Theorem 7.1.

## The idea

Each of the three tensors in (5.58) has a factor that is a tail of the cutoff: `v_Λ = S_Λ V - V` or
`(Id - S_Λ)(V ⊗ V)`. The tail estimate (B.2) at the order `P` bounds these factors in `C^{2,1/2}` by
`Λ^{2-P}` times the norm of `V` or of `V ⊗ V` in `C^{P,1/2}`. The product inequality (5.59),
`‖fg‖_{C^{m,1/2}} ≤ C_m ‖f‖_{C^{m,1/2}} ‖g‖_{C^{m,1/2}}`, follows from Leibniz' rule for the
derivatives and from the splitting of an increment of a product into two terms. It gives the square
of the norm of `V`. A divergence costs one derivative, so the tensors are needed in `C^{2,1/2}` for
a bound in `C^{1,1/2}`. The cutoff is bounded on `C^{1,1/2}`, which handles `S_Λ R_V`. The Leray
projection enters only through its bound on periodic fields of class `C^{1,1/2}`, which is a
hypothesis here. The constant in front of `‖R_V‖` does not depend on `P`.

## Main results

* **lemma** `TorusEuler.spatialHolderHalf_bilinear`: the product inequality (5.59). For a continuous
  bilinear map `B` and fields `f`, `g` of class `C^{m,1/2}` on `ℝ³`, the field `x ↦ B(f(x), g(x))`
  is of class `C^{m,1/2}` with norm at most `3 (m + 1) ‖B‖ 2ᵐ ‖f‖ ‖g‖`.
* **lemma** `TorusEuler.spatialHolderHalf_contraction_fderiv`: for `f` of class `C^{m+1,1/2}` and a
  continuous linear map `L` on its derivative, such as a tensor divergence, `L ∘ Df` is of class
  `C^{m,1/2}` with norm at most `‖L‖ ‖f‖_{C^{m+1,1/2}}`.
* **lemma** `TorusEuler.spatialHolderHalfNorm_realTensorCutoffTail`: the tail estimate (B.2) for the
  cutoff of a continuous field with values in a real normed space that is embedded in a complex
  Banach space with a left inverse.
* **lemma** `TorusEuler.momentumTensorDivergence_self_eq_advection`: for every differentiable vector
  field `v` on `ℝ³` with `div v = 0`, `div(v ⊗ v) = (v·∇)v`.
* **definition** `TorusEuler.truncatedEulerProjectedResidual`: the right side of (5.58) at a fixed
  time, for continuous fields `V` and `R_V` on the torus and an operator `proj` in the place of `ℙ`.
* **lemma** `TorusEuler.truncatedEulerProjectedResidual_holder_bound`: let `proj` map periodic
  fields of class `C^{1,1/2}` to such fields with norm at most `Cproj` times the norm, let `ψ` be
  smooth with `ψ = 1` on the unit ball and `ψ = 0` outside the ball of radius two, and `P ≥ 2`. Then
  there is `Ct` such that for every `Λ ≥ 1` and all continuous `V`, `R_V` on the torus with lifts in
  `C^{P,1/2}` and `C^{1,1/2}`: `‖S_Λ V - V‖_{C^{2,1/2}} ≤ Ct ε_Λ`, and the right side of (5.58) has
  norm at most `Cr ‖R_V‖_{C^{1,1/2}} + Ct ε_Λ` in `C^{1,1/2}`, with `Cr` independent of `P`.
* **lemma** `TorusEuler.frequencySchedule_truncation_error_budget`: the inequality (7.12). For
  `μ ≥ 2`, `b ≥ 1`, `λ = μ ^ frequencyExponent b q`, `P = 6 * frequencyExponent b qNext` and
  `1 + size ≤ 3 λ^{2(P+1)}`: `μ (λ⁵)^{2-P} (1 + size)² ≤ (λ ^ frequencyExponent b qNext)⁻⁵`.
* **lemma** `TorusEuler.truncatedParent_residual_rate`: for `C ≥ 0` and `next ≥ max 2 ((2C)²)`,
  `C next^{-7/2} + next⁻⁵ ≤ next⁻³`.

## Relations

The module uses the tail estimates `spatialHolderHalfNorm_cutoffTail`
(`Euler.Torus.Fourier.HolderTail`) and `spatialHolderHalfNorm_realVectorCutoffTail`
(`Euler.Torus.Fourier.PhysicalCutoffEstimates`), Mathlib's Leibniz bound for bilinear maps, and
`frequencySchedule_tail_absorption` of `Euler.Torus.Schedule.FrequencyLattice`.
`Euler.Torus.Induction.TruncatedChildStage` applies `truncatedEulerProjectedResidual_holder_bound`
at each time of a slab, with the Leray projection bounded by `periodicLerayHolderLift_holder_one` of
`Euler.Torus.Fourier.PeriodicLerayHolderLift`.
`Euler.Torus.Fourier.TruncatedParentProjectedMomentum` and
`Euler.Torus.Fourier.TruncationFourierCommutation` identify `truncatedEulerProjectedResidual` with
the projected momentum of the truncated velocity. The two inequalities of Section 7 are used in
`Euler.Torus.Induction.CutoffBudget` and `Euler.Torus.Induction.ChildEstimates`. The Hölder calculus
(`spatialHolderHalf_mono`, `spatialHolderHalf_add`, `spatialHolderHalf_neg`,
`spatialHolderHalf_bilinear`, `spatialHolderHalf_comp_clm`, `spatialHolderHalf_contraction_fderiv`)
is used again in `Euler.Torus.Induction.TruncatedChildStage`,
`Euler.Torus.Limit.PeriodicEulerMomentumJets`, `Euler.Torus.Terminal.TimeCutoffSpatial` and
`Euler.Torus.Paper.AppendixAFreezingHolder`.

## What stays open

The bound of the Leray projection on periodic fields of class `C^{1,1/2}` is a hypothesis of the
main estimate; `Euler.Torus.Fourier.PeriodicLerayHolderLift` proves it. That the right side of
(5.58) is the residual of the truncated velocity is proved in
`Euler.Torus.Fourier.TruncatedParentProjectedMomentum` and
`Euler.Torus.Fourier.TruncatedParentPoissonPressure`. The estimates are at a fixed time. Their
constants do not depend on the time or on `V`, so they hold uniformly on a time slab. The bound for
`D²(p - Π)` in (5.56) is in `Euler.Torus.Fourier.PressureHessianMultiplier`. The constant `Ct`
depends on `P`, on the symbol and on the bound of the projection, and it is not computed.
-/

@[expose] public section

open Set UnitAddTorus
open scoped ContDiff SchwartzMap

namespace TorusEuler

noncomputable section

section HolderCalculus

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem spatialLevel_nonneg {f : Vec3 → E} {m j : ℕ}
    (hf : SpatialHolderHalf m f) (hj : j ≤ m) :
    0 ≤ spatialSupNorm (iteratedFDeriv ℝ j f) +
      spatialHolderHalfSeminorm (iteratedFDeriv ℝ j f) := by
  apply add_nonneg
  · exact (norm_nonneg _).trans (norm_le_spatialSupNorm (hf.2 j hj).1 0)
  · have h := le_ciSup (hf.2 j hj).2 ((0 : Vec3), (0 : Vec3))
    rw [show spatialHolderHalfQuotient (iteratedFDeriv ℝ j f) (0, 0) = 0 by
      simp [spatialHolderHalfQuotient]] at h
    exact h

/-- The spatial (C^{m,1/2}) norm of a field of that class is nonnegative. -/
theorem spatialHolderHalfNorm_nonneg' {f : Vec3 → E} {m : ℕ}
    (hf : SpatialHolderHalf m f) : 0 ≤ spatialHolderHalfNorm m f :=
  Finset.sum_nonneg fun j hj => spatialLevel_nonneg hf (by simpa using hj)

private theorem spatialLevel_le_norm {f : Vec3 → E} {m j : ℕ}
    (hf : SpatialHolderHalf m f) (hj : j ≤ m) :
    spatialSupNorm (iteratedFDeriv ℝ j f) + spatialHolderHalfSeminorm (iteratedFDeriv ℝ j f) ≤
      spatialHolderHalfNorm m f := by
  unfold spatialHolderHalfNorm
  exact Finset.single_le_sum (s := Finset.range (m + 1))
    (fun k hk => spatialLevel_nonneg hf (by simpa using hk))
    (by simpa using hj)

private theorem spatialJet_le {f : Vec3 → E} {m j : ℕ}
    (hf : SpatialHolderHalf m f) (hj : j ≤ m) (x : Vec3) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ spatialHolderHalfNorm m f := by
  refine (norm_le_spatialSupNorm (hf.2 j hj).1 x).trans ?_
  refine (le_add_of_nonneg_right ?_).trans (spatialLevel_le_norm hf hj)
  have h := le_ciSup (hf.2 j hj).2 ((0 : Vec3), (0 : Vec3))
  rw [show spatialHolderHalfQuotient (iteratedFDeriv ℝ j f) (0, 0) = 0 by
    simp [spatialHolderHalfQuotient]] at h
  exact h

private theorem spatialJet_inc_le {f : Vec3 → E} {m j : ℕ}
    (hf : SpatialHolderHalf m f) (hj : j ≤ m) (x v : Vec3) :
    ‖iteratedFDeriv ℝ j f (x + v) - iteratedFDeriv ℝ j f x‖ ≤
      spatialHolderHalfNorm m f * Real.sqrt ‖v‖ := by
  refine (norm_increment_le_spatialHolderHalfSeminorm (hf.2 j hj).2 x v).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (le_add_of_nonneg_left ((norm_nonneg _).trans
    (norm_le_spatialSupNorm (hf.2 j hj).1 x))).trans (spatialLevel_le_norm hf hj)

private theorem spatialHolderHalf_of_level_bounds {g : Vec3 → E} {m : ℕ} {A B : ℝ}
    (hg : ContDiff ℝ m g) (hB : 0 ≤ B)
    (hA : ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ A)
    (hD : ∀ j ≤ m, ∀ x v, ‖iteratedFDeriv ℝ j g (x + v) - iteratedFDeriv ℝ j g x‖ ≤
      B * Real.sqrt ‖v‖) :
    SpatialHolderHalf m g ∧ spatialHolderHalfNorm m g ≤ (m + 1 : ℝ) * (A + B) := by
  have hQ (j : ℕ) (hj : j ≤ m) (p : Vec3 × Vec3) :
      spatialHolderHalfQuotient (iteratedFDeriv ℝ j g) p ≤ B := by
    rcases p with ⟨x, v⟩
    by_cases hv : v = 0
    · simpa [spatialHolderHalfQuotient, hv] using hB
    · exact (div_le_iff₀ (Real.sqrt_pos_of_pos (norm_pos_iff.mpr hv))).2 (hD j hj x v)
  refine ⟨⟨hg, fun j hj => ⟨⟨A, forall_mem_range.mpr (hA j hj)⟩,
    ⟨B, forall_mem_range.mpr (hQ j hj)⟩⟩⟩, ?_⟩
  unfold spatialHolderHalfNorm
  calc
    _ ≤ ∑ _ ∈ Finset.range (m + 1), (A + B) :=
      Finset.sum_le_sum fun j hj => add_le_add (ciSup_le (hA j (by simpa using hj)))
        (ciSup_le (hQ j (by simpa using hj)))
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- A field of class `C^{m,1/2}` is of class `C^{n,1/2}` for every `n ≤ m`, and its norm of order `n`
is at most its norm of order `m`: the first is a part of the sum of nonnegative terms that defines
the second. -/
theorem spatialHolderHalf_mono {f : Vec3 → E} {m n : ℕ}
    (h : n ≤ m) (hf : SpatialHolderHalf m f) : SpatialHolderHalf n f ∧
      spatialHolderHalfNorm n f ≤ spatialHolderHalfNorm m f := by
  refine ⟨⟨hf.1.of_le (by exact_mod_cast h), fun j hj => hf.2 j (hj.trans h)⟩, ?_⟩
  unfold spatialHolderHalfNorm
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right h 1))
  exact fun j hj _ => spatialLevel_nonneg hf (by simpa using hj)

/-- A spatial half-Hölder sum estimate for an arbitrary normed target. -/
theorem spatialHolderHalf_add {f g : Vec3 → E} {m : ℕ}
    (hf : SpatialHolderHalf m f) (hg : SpatialHolderHalf m g) :
    SpatialHolderHalf m (f + g) ∧
      spatialHolderHalfNorm m (f + g) ≤ (2 * (m + 1) : ℝ) *
        (spatialHolderHalfNorm m f + spatialHolderHalfNorm m g) := by
  have heq (j : ℕ) (hj : j ≤ m) : iteratedFDeriv ℝ j (f + g) =
      iteratedFDeriv ℝ j f + iteratedFDeriv ℝ j g :=
    iteratedFDeriv_add (hf.1.of_le (by exact_mod_cast hj)) (hg.1.of_le (by exact_mod_cast hj))
  have h := spatialHolderHalf_of_level_bounds
    (show ContDiff ℝ m (f + g) from hf.1.add hg.1)
    (add_nonneg (spatialHolderHalfNorm_nonneg' hf) (spatialHolderHalfNorm_nonneg' hg))
    (fun j hj x => by
      rw [heq j hj, Pi.add_apply]
      exact (norm_add_le _ _).trans (add_le_add (spatialJet_le hf hj x) (spatialJet_le hg hj x)))
    (fun j hj x v => by
      rw [heq j hj, Pi.add_apply, Pi.add_apply]
      rw [show (iteratedFDeriv ℝ j f (x + v) + iteratedFDeriv ℝ j g (x + v)) -
          (iteratedFDeriv ℝ j f x + iteratedFDeriv ℝ j g x) =
          (iteratedFDeriv ℝ j f (x + v) - iteratedFDeriv ℝ j f x) +
          (iteratedFDeriv ℝ j g (x + v) - iteratedFDeriv ℝ j g x) by abel]
      exact (norm_add_le _ _).trans ((add_le_add (spatialJet_inc_le hf hj x v)
        (spatialJet_inc_le hg hj x v)).trans_eq (add_mul _ _ _).symm))
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

/-- The negative of a field of class `C^{m,1/2}` is of that class and has the same norm. -/
theorem spatialHolderHalf_neg {f : Vec3 → E} {m : ℕ}
    (hf : SpatialHolderHalf m f) : SpatialHolderHalf m (-f) ∧
      spatialHolderHalfNorm m (-f) = spatialHolderHalfNorm m f := by
  have hsup (j : ℕ) : (fun x => ‖iteratedFDeriv ℝ j (-f) x‖) =
      fun x => ‖iteratedFDeriv ℝ j f x‖ := by
    rw [iteratedFDeriv_neg]
    simp only [Pi.neg_apply, norm_neg]
  have hq (j : ℕ) : spatialHolderHalfQuotient (iteratedFDeriv ℝ j (-f)) =
      spatialHolderHalfQuotient (iteratedFDeriv ℝ j f) := by
    rw [iteratedFDeriv_neg]
    funext p
    simp only [spatialHolderHalfQuotient, Pi.neg_apply, neg_sub_neg]
    rw [norm_sub_rev]
  refine ⟨⟨hf.1.neg, fun j hj => ?_⟩, ?_⟩
  · rw [hsup j, hq j]
    exact hf.2 j hj
  · unfold spatialHolderHalfNorm
    apply Finset.sum_congr rfl
    intro j _
    simp only [spatialSupNorm, spatialHolderHalfSeminorm, hsup j, hq j]

private theorem contDiff_bilinear (B : E →L[ℝ] F →L[ℝ] G) {m : ℕ} {f : Vec3 → E}
    {g : Vec3 → F} (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (fun x => B (f x) (g x)) := (B.contDiff.comp hf).clm_apply hg

private theorem norm_iteratedFDeriv_bilinear_const_le (B : E →L[ℝ] F →L[ℝ] G)
    {f : Vec3 → E} {g : Vec3 → F} {m j : ℕ} (hj : j ≤ m)
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) (x : Vec3) {A D : ℝ} (hA : 0 ≤ A)
    (hf' : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f x‖ ≤ A)
    (hg' : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g x‖ ≤ D) :
    ‖iteratedFDeriv ℝ j (fun y => B (f y) (g y)) x‖ ≤ ‖B‖ * (2 : ℝ)^m * A * D := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (hg' 0 (Nat.zero_le _))
  have hchoose : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ)^j := by
    exact_mod_cast Nat.sum_range_choose j
  calc
    _ ≤ ‖B‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (j - i) g x‖ :=
      B.norm_iteratedFDeriv_le_of_bilinear hf hg x (by exact_mod_cast hj)
    _ ≤ ‖B‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * A * D := by
      gcongr with i hi
      · exact hf' i (Finset.mem_range_succ_iff.mp hi)
      · exact hg' (j - i) (Nat.sub_le _ _)
    _ = ‖B‖ * (2 : ℝ)^j * A * D := by rw [← Finset.sum_mul, ← Finset.sum_mul, hchoose]; ring
    _ ≤ _ := by gcongr; norm_num

/-- Leibniz and the product increment formula give (5.59) for any continuous bilinear map: for a
continuous bilinear map `B` and fields `f`, `g` of class `C^{m,1/2}` on `ℝ³`, the field
`x ↦ B (f x) (g x)` is of class `C^{m,1/2}` and its norm is at most `3 (m + 1) ‖B‖ 2ᵐ ‖f‖ ‖g‖`. This
is the product inequality (5.59) of the paper with an explicit constant. It bounds the quadratic
tensors of (5.58), and the folders `Limit` and `Terminal` use it for products of velocities. The
proof bounds each derivative by Leibniz' rule, and each increment by splitting it into an increment
of `f` paired with `g` and `f` paired with an increment of `g`. -/
theorem spatialHolderHalf_bilinear (B : E →L[ℝ] F →L[ℝ] G)
    {f : Vec3 → E} {g : Vec3 → F} {m : ℕ}
    (hf : SpatialHolderHalf m f) (hg : SpatialHolderHalf m g) :
    SpatialHolderHalf m (fun x => B (f x) (g x)) ∧
      spatialHolderHalfNorm m (fun x => B (f x) (g x)) ≤
        (3 * (m + 1) * ‖B‖ * (2 : ℝ)^m) * spatialHolderHalfNorm m f * spatialHolderHalfNorm m g := by
  let A := spatialHolderHalfNorm m f
  let D := spatialHolderHalfNorm m g
  let K := ‖B‖ * (2 : ℝ)^m * A * D
  have hA : 0 ≤ A := spatialHolderHalfNorm_nonneg' hf
  have hD : 0 ≤ D := spatialHolderHalfNorm_nonneg' hg
  have hK : 0 ≤ K := by positivity
  -- supremum bounds: by Leibniz' rule every derivative of the product up to the order `m` is at
  -- most `K`
  have hprod := contDiff_bilinear B hf.1 hg.1
  have hsup (j : ℕ) (hj : j ≤ m) (x : Vec3) :
      ‖iteratedFDeriv ℝ j (fun y => B (f y) (g y)) x‖ ≤ K :=
    norm_iteratedFDeriv_bilinear_const_le B hj hf.1 hg.1 x hA
      (fun i hi => spatialJet_le hf (hi.trans hj) x) (fun i hi => spatialJet_le hg (hi.trans hj) x)
  have hinc (j : ℕ) (hj : j ≤ m) (x v : Vec3) :
      ‖iteratedFDeriv ℝ j (fun y => B (f y) (g y)) (x + v) -
        iteratedFDeriv ℝ j (fun y => B (f y) (g y)) x‖ ≤ (2 * K) * Real.sqrt ‖v‖ := by
    let fs := fun y => f (y + v)
    let gs := fun y => g (y + v)
    have hfs : ContDiff ℝ m fs := hf.1.comp (by fun_prop)
    have hgs : ContDiff ℝ m gs := hg.1.comp (by fun_prop)
    have hfsf : ContDiff ℝ m (fs - f) := hfs.sub hf.1
    have hgsg : ContDiff ℝ m (gs - g) := hgs.sub hg.1
    have h₁ := contDiff_bilinear B hfsf hgs
    have h₂ := contDiff_bilinear B hf.1 hgsg
    -- increments: the increment of the product is an increment of `f` paired with `g`, plus `f`
    -- paired with an increment of `g`
    have hsplit : ((fun y => B (fs y) (gs y)) - (fun y => B (f y) (g y))) =
        (fun y => B ((fs - f) y) (gs y)) + (fun y => B (f y) ((gs - g) y)) := by
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, map_sub, sub_apply]
      abel
    have heq := congrFun (congrArg (iteratedFDeriv ℝ j) hsplit) x
    rw [iteratedFDeriv_sub ((contDiff_bilinear B hfs hgs).of_le (by exact_mod_cast hj))
      (hprod.of_le (by exact_mod_cast hj)), iteratedFDeriv_add
      (h₁.of_le (by exact_mod_cast hj)) (h₂.of_le (by exact_mod_cast hj)), Pi.sub_apply,
      Pi.add_apply] at heq
    change iteratedFDeriv ℝ j (fun y => (fun z => B (f z) (g z)) (y + v)) x - _ = _ at heq
    rw [iteratedFDeriv_comp_add_right (f := fun z => B (f z) (g z))] at heq
    rw [heq]
    apply (norm_add_le _ _).trans
    have hmul₁ := norm_iteratedFDeriv_bilinear_const_le B hj hfsf hgs x
      (mul_nonneg hA (Real.sqrt_nonneg _)) (D := D) (fun i hi => by
        have hi' := hi.trans hj
        have hN : (i : ℕ∞ω) ≤ m := by exact_mod_cast hi'
        rw [iteratedFDeriv_sub (hfs.of_le hN) (hf.1.of_le hN), Pi.sub_apply]
        change ‖iteratedFDeriv ℝ i (fun y => f (y + v)) x - _‖ ≤ _
        rw [iteratedFDeriv_comp_add_right (f := f)]
        exact spatialJet_inc_le hf hi' x v)
      (fun i hi => by
        change ‖iteratedFDeriv ℝ i (fun y => g (y + v)) x‖ ≤ _
        rw [iteratedFDeriv_comp_add_right (f := g)]
        exact spatialJet_le hg (hi.trans hj) (x + v))
    have hmul₂ := norm_iteratedFDeriv_bilinear_const_le B hj hf.1 hgsg x hA
      (fun i hi => spatialJet_le hf (hi.trans hj) x) (D := D * Real.sqrt ‖v‖) (fun i hi => by
        have hi' := hi.trans hj
        have hN : (i : ℕ∞ω) ≤ m := by exact_mod_cast hi'
        rw [iteratedFDeriv_sub (hgs.of_le hN) (hg.1.of_le hN), Pi.sub_apply]
        change ‖iteratedFDeriv ℝ i (fun y => g (y + v)) x - _‖ ≤ _
        rw [iteratedFDeriv_comp_add_right (f := g)]
        exact spatialJet_inc_le hg hi' x v)
    exact (add_le_add hmul₁ hmul₂).trans_eq (by dsimp [K]; ring)
  have h := spatialHolderHalf_of_level_bounds hprod (mul_nonneg (by norm_num) hK) hsup hinc
  exact ⟨h.1, h.2.trans_eq (by dsimp [K, A, D]; ring)⟩

/-- Continuous linear maps preserve finite spatial half-Hölder regularity. -/
theorem spatialHolderHalf_comp_clm (L : E →L[ℝ] F) {f : Vec3 → E} {m : ℕ}
    (hf : SpatialHolderHalf m f) : SpatialHolderHalf m (L ∘ f) ∧
      spatialHolderHalfNorm m (L ∘ f) ≤ ‖L‖ * spatialHolderHalfNorm m f := by
  have heq (j : ℕ) (hj : j ≤ m) (x : Vec3) : iteratedFDeriv ℝ j (L ∘ f) x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j f x) :=
    L.iteratedFDeriv_comp_left hf.1.contDiffAt (by exact_mod_cast hj)
  have hsup (j : ℕ) (hj : j ≤ m) (x : Vec3) : ‖iteratedFDeriv ℝ j (L ∘ f) x‖ ≤
      ‖L‖ * spatialSupNorm (iteratedFDeriv ℝ j f) := by
    rw [heq j hj]
    exact (L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_mul_of_nonneg_left (norm_le_spatialSupNorm (hf.2 j hj).1 x) (norm_nonneg _))
  have hquot (j : ℕ) (hj : j ≤ m) (p : Vec3 × Vec3) :
      spatialHolderHalfQuotient (iteratedFDeriv ℝ j (L ∘ f)) p ≤
        ‖L‖ * spatialHolderHalfSeminorm (iteratedFDeriv ℝ j f) := by
    unfold spatialHolderHalfQuotient
    rw [heq j hj, heq j hj]
    let L' := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j => Vec3) E F L
    change ‖L' (iteratedFDeriv ℝ j f (p.1 + p.2)) - L' (iteratedFDeriv ℝ j f p.1)‖ /
      Real.sqrt ‖p.2‖ ≤ _
    rw [← map_sub]
    calc
      _ ≤ (‖L‖ * ‖iteratedFDeriv ℝ j f (p.1 + p.2) - iteratedFDeriv ℝ j f p.1‖) /
          Real.sqrt ‖p.2‖ :=
        div_le_div_of_nonneg_right (L.norm_compContinuousMultilinearMap_le _) (Real.sqrt_nonneg _)
      _ = ‖L‖ * spatialHolderHalfQuotient (iteratedFDeriv ℝ j f) p := by
        rw [mul_div_assoc]
        rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_ciSup (hf.2 j hj).2 p) (norm_nonneg _)
  refine ⟨⟨L.contDiff.comp hf.1, fun j hj =>
    ⟨⟨_, forall_mem_range.mpr (hsup j hj)⟩, ⟨_, forall_mem_range.mpr (hquot j hj)⟩⟩⟩, ?_⟩
  unfold spatialHolderHalfNorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := Finset.mem_range_succ_iff.mp hj
  rw [mul_add]
  exact add_le_add (ciSup_le (hsup j hj')) (ciSup_le (hquot j hj'))

private theorem spatialHolderHalf_fderiv {f : Vec3 → E} {m : ℕ}
    (hf : SpatialHolderHalf (m + 1) f) :
    SpatialHolderHalf m (fderiv ℝ f) ∧
      spatialHolderHalfNorm m (fderiv ℝ f) ≤ spatialHolderHalfNorm (m + 1) f := by
  have heq (j : ℕ) (x : Vec3) : iteratedFDeriv ℝ (j + 1) f x =
      (continuousMultilinearCurryRightEquiv' ℝ j Vec3 E).symm
        (iteratedFDeriv ℝ j (fderiv ℝ f) x) := iteratedFDeriv_succ_eq_comp_right
  have hsup (j : ℕ) : (fun x => ‖iteratedFDeriv ℝ j (fderiv ℝ f) x‖) =
      fun x => ‖iteratedFDeriv ℝ (j + 1) f x‖ :=
    funext fun x => by rw [heq, LinearIsometryEquiv.norm_map]
  have hquo (j : ℕ) : spatialHolderHalfQuotient (iteratedFDeriv ℝ j (fderiv ℝ f)) =
      spatialHolderHalfQuotient (iteratedFDeriv ℝ (j + 1) f) := by
    funext p
    unfold spatialHolderHalfQuotient
    rw [heq j p.1, heq j (p.1 + p.2)]
    let c := (continuousMultilinearCurryRightEquiv' ℝ j Vec3 E).symm
    rw [← c.map_sub, c.norm_map]
  refine ⟨⟨hf.1.fderiv_right (by simp), fun j hj => ?_⟩, ?_⟩
  · rw [hsup, hquo]
    exact hf.2 _ (Nat.succ_le_succ hj)
  · unfold spatialHolderHalfNorm
    have hsum : (∑ j ∈ Finset.range (m + 1), (spatialSupNorm (iteratedFDeriv ℝ j (fderiv ℝ f)) +
        spatialHolderHalfSeminorm (iteratedFDeriv ℝ j (fderiv ℝ f)))) =
        ∑ j ∈ Finset.range (m + 1), (spatialSupNorm (iteratedFDeriv ℝ (j + 1) f) +
          spatialHolderHalfSeminorm (iteratedFDeriv ℝ (j + 1) f)) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [spatialSupNorm, spatialHolderHalfSeminorm, hsup j, hquo j]
    rw [hsum]
    conv_rhs => rw [Finset.sum_range_succ']
    exact le_add_of_nonneg_right (spatialLevel_nonneg hf (Nat.zero_le _))

/-- Contracting a first spatial derivative, as for a tensor divergence, loses one Hölder order: for
a field `f` of class `C^{m+1,1/2}` and a continuous linear map `L` on its derivative, `L ∘ Df` is of
class `C^{m,1/2}` with norm at most `‖L‖ ‖f‖_{C^{m+1,1/2}}`. With `L` the tensor divergence, this is
why the tensors of (5.58) are needed in `C^{2,1/2}` for a bound of the residual in `C^{1,1/2}`. -/
theorem spatialHolderHalf_contraction_fderiv (L : (Vec3 →L[ℝ] E) →L[ℝ] F)
    {f : Vec3 → E} {m : ℕ} (hf : SpatialHolderHalf (m + 1) f) :
    SpatialHolderHalf m (L ∘ fderiv ℝ f) ∧
      spatialHolderHalfNorm m (L ∘ fderiv ℝ f) ≤ ‖L‖ * spatialHolderHalfNorm (m + 1) f := by
  have hD := spatialHolderHalf_fderiv hf
  have hL := spatialHolderHalf_comp_clm L hD.1
  exact ⟨hL.1, hL.2.trans (mul_le_mul_of_nonneg_left hD.2 (norm_nonneg _))⟩

/-- Order-one half-Hölder regularity controls the order-zero norm of the spatial derivative. -/
theorem spatialHolderHalf_fderiv_zero {f : Vec3 → Vec3} (hf : SpatialHolderHalf 1 f) :
    SpatialHolderHalf 0 (fderiv ℝ f) ∧
      spatialHolderHalfNorm 0 (fderiv ℝ f) ≤ spatialHolderHalfNorm 1 f :=
  spatialHolderHalf_fderiv (m := 0) hf

end HolderCalculus


section QuantitativeResidual

variable {Q Qc : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Qc] [NormedSpace ℂ Qc] [CompleteSpace Qc]

/-- The uniform constant for the losses of regularity of the frequency cutoff is nonnegative. -/
theorem cutoffHolderTailUniformConstant_nonneg' (K : 𝓢(Vec3, ℂ)) (m : ℕ) :
    0 ≤ cutoffHolderTailUniformConstant K m := by
  unfold cutoffHolderTailUniformConstant cutoffKernelAbsoluteMoment
  positivity

/-- The real Fourier cutoff on a tensor field represented in a complex normed space. -/
def realTensorFourierCutoff (J : Q →L[ℝ] Qc) (R : Qc →L[ℝ] Q) (ψ : Vec3 → ℝ) (Λ : ℝ)
    (g : C(UnitAddTorus (Fin 3), Q)) (z : UnitAddTorus (Fin 3)) : Q :=
  R (smoothFourierCutoff ψ Λ
    (⟨fun a => J (g a), J.continuous.comp g.continuous⟩ : C(UnitAddTorus (Fin 3), Qc)) z)

/-- The tensor cutoff tail follows from the complex cutoff tail by contraction. Let `J` map a real
normed space `Q` into a complex Banach space and let `R` be a left inverse of `J`. For a smooth
symbol with `ψ = 1` on the unit ball and `ψ = 0` outside the ball of radius two, `Λ > 0`, `s ≤ M`
and a continuous field `g` on the torus with values in `Q` whose lift `f` is of class `C^{M,1/2}`,
the difference between `f` and its cutoff `realTensorFourierCutoff` is of class `C^{s,1/2}` with
norm at most `‖R‖ ‖J‖ C_M Λ^{s-M} ‖f‖_{C^{M,1/2}}`. It is applied to the tensor `V ⊗ V` of (5.58).
The proof applies `spatialHolderHalfNorm_cutoffTail` to `J ∘ g` and composes with `R`. -/
theorem spatialHolderHalfNorm_realTensorCutoffTail (J : Q →L[ℝ] Qc) (R : Qc →L[ℝ] Q)
    (hRJ : ∀ q, R (J q) = q)
    {ψ : Vec3 → ℝ} (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ)
    (hunit : ∀ ξ, ‖ξ‖ ≤ 1 → ψ ξ = 1) {Λ : ℝ} (hΛ : 0 < Λ)
    (g : C(UnitAddTorus (Fin 3), Q)) {M s : ℕ} (hsM : s ≤ M)
    (hg : SpatialHolderHalf M (fun x => g (toUnitTorus x))) :
    let f : Vec3 → Q := fun x => g (toUnitTorus x)
    let r : Vec3 → Q := f - fun x => realTensorFourierCutoff J R ψ Λ g (toUnitTorus x)
    SpatialHolderHalf s r ∧ spatialHolderHalfNorm s r ≤
      (‖R‖ * ‖J‖ * cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs) M) *
        Λ ^ ((s : ℤ) - M) * spatialHolderHalfNorm M f := by
  let f := fun x => g (toUnitTorus x)
  let gc : C(UnitAddTorus (Fin 3), Qc) := ⟨fun a => J (g a), J.continuous.comp g.continuous⟩
  let rc := (fun x => gc (toUnitTorus x)) -
    fun x => smoothFourierCutoff ψ Λ gc (toUnitTorus x)
  have hJ := spatialHolderHalf_comp_clm J hg
  change SpatialHolderHalf M (fun x => gc (toUnitTorus x)) ∧
    spatialHolderHalfNorm M (fun x => gc (toUnitTorus x)) ≤ ‖J‖ * spatialHolderHalfNorm M f at hJ
  have ht := spatialHolderHalfNorm_cutoffTail hψ hs hunit hΛ gc hsM hJ.1
  change SpatialHolderHalf s rc ∧ spatialHolderHalfNorm s rc ≤ _ at ht
  have hR := spatialHolderHalf_comp_clm R ht.1
  have heq : R ∘ rc = f - fun x => realTensorFourierCutoff J R ψ Λ g (toUnitTorus x) := by
    funext x
    change R (J (f x) - smoothFourierCutoff ψ Λ gc (toUnitTorus x)) = _
    rw [map_sub, hRJ]
    rfl
  rw [heq] at hR
  refine ⟨hR.1, hR.2.trans ?_⟩
  have hC := cutoffHolderTailUniformConstant_nonneg' (cutoffSchwartzKernel hψ hs) M
  have hp : 0 ≤ Λ ^ ((s : ℤ) - M) := zpow_nonneg hΛ.le _
  let C := cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs) M
  calc
    _ ≤ ‖R‖ * (C * Λ ^ ((s : ℤ) - M) * spatialHolderHalfNorm M (fun x => gc (toUnitTorus x))) :=
      mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
    _ ≤ ‖R‖ * (C * Λ ^ ((s : ℤ) - M) * (‖J‖ * spatialHolderHalfNorm M f)) := by
      gcongr
      exact hJ.2
    _ = _ := by ring

private theorem spatialHolderHalf_realVectorCutoff {ψ : Vec3 → ℝ}
    (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ)
    (hunit : ∀ ξ, ‖ξ‖ ≤ 1 → ψ ξ = 1) {Λ : ℝ} (hΛ : 0 < Λ)
    (g : C(UnitAddTorus (Fin 3), Vec3)) {m : ℕ}
    (hg : SpatialHolderHalf m (fun x => g (toUnitTorus x))) :
    let u := fun x => realVectorFourierCutoff ψ Λ g (toUnitTorus x)
    SpatialHolderHalf m u ∧ spatialHolderHalfNorm m u ≤
      (2 * (m + 1) * (1 + cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs) m)) *
        spatialHolderHalfNorm m (fun x => g (toUnitTorus x)) := by
  let f := fun x => g (toUnitTorus x)
  let u := fun x => realVectorFourierCutoff ψ Λ g (toUnitTorus x)
  have ht := spatialHolderHalfNorm_realVectorCutoffTail hψ hs hunit hΛ g (le_refl m) hg
  change SpatialHolderHalf m (f - u) ∧ spatialHolderHalfNorm m (f - u) ≤ _ at ht
  have hneg := spatialHolderHalf_neg ht.1
  have h := spatialHolderHalf_add hg hneg.1
  rw [show f + -(f - u) = u by abel, hneg.2] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have htail : spatialHolderHalfNorm m (f - u) ≤
      cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs) m * spatialHolderHalfNorm m f := by
    simpa only [sub_self, zpow_zero, mul_one] using ht.2
  calc
    _ ≤ (2 * (m + 1) : ℝ) * (spatialHolderHalfNorm m f +
        cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs) m * spatialHolderHalfNorm m f) := by
      gcongr
    _ = _ := by ring


/-- The right-hand side of (5.58), formed using the real velocity and tensor cutoffs. -/
def truncatedParentProjectedResidual
    (J : Q →L[ℝ] Qc) (R : Qc →L[ℝ] Q)
    (B : Vec3 →L[ℝ] Vec3 →L[ℝ] Q) (D : (Vec3 →L[ℝ] Q) →L[ℝ] Vec3)
    (proj : (Vec3 → Vec3) → (Vec3 → Vec3)) (ψ : Vec3 → ℝ) (Λ : ℝ)
    (gV gRV : C(UnitAddTorus (Fin 3), Vec3)) : Vec3 → Vec3 :=
  let V := fun x => gV (toUnitTorus x)
  let u := fun x => realVectorFourierCutoff ψ Λ gV (toUnitTorus x)
  let v := u - V
  let gVV : C(UnitAddTorus (Fin 3), Q) :=
    ⟨fun z => B (gV z) (gV z), (B.continuous.comp gV.continuous).clm_apply gV.continuous⟩
  let tensorTail := (fun x => gVV (toUnitTorus x)) -
    fun x => realTensorFourierCutoff J R ψ Λ gVV (toUnitTorus x)
  proj ((fun x => realVectorFourierCutoff ψ Λ gRV (toUnitTorus x)) +
    D ∘ fderiv ℝ ((fun x => B (v x) (u x)) + (fun x => B (V x) (v x)) + tensorTail))

/-- The estimate for (5.58) is uniform in the cutoff and in the velocity slices.
The periodic Leray estimate is an input. The other bounds are supplied by the
Fourier tail, the bilinear Hölder estimate, and contraction of the tensor derivative. -/
theorem truncatedParentProjectedResidual_holder_bound
    (J : Q →L[ℝ] Qc) (R : Qc →L[ℝ] Q) (hRJ : ∀ q, R (J q) = q)
    (B : Vec3 →L[ℝ] Vec3 →L[ℝ] Q) (D : (Vec3 →L[ℝ] Q) →L[ℝ] Vec3)
    (proj : (Vec3 → Vec3) → (Vec3 → Vec3)) {Cproj : ℝ} (hCproj : 0 ≤ Cproj)
    (hproj : ∀ f : Vec3 → Vec3, SpatiallyPeriodic f → SpatialHolderHalf 1 f →
      SpatialHolderHalf 1 (proj f) ∧ spatialHolderHalfNorm 1 (proj f) ≤ Cproj * spatialHolderHalfNorm 1 f)
    {ψ : Vec3 → ℝ} (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ)
    (hunit : ∀ ξ, ‖ξ‖ ≤ 1 → ψ ξ = 1) (P : ℕ) (hP : 2 ≤ P) :
    let Cr := 4 * Cproj * (2 * (((1 : ℕ) : ℝ) + 1) *
      (1 + cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs) 1))
    ∃ Ct : ℝ, 0 ≤ Ct ∧
      ∀ (Λ : ℝ), 1 ≤ Λ → ∀ gV gRV : C(UnitAddTorus (Fin 3), Vec3),
      SpatialHolderHalf P (fun x => gV (toUnitTorus x)) →
      SpatialHolderHalf 1 (fun x => gRV (toUnitTorus x)) →
      let V := fun x => gV (toUnitTorus x)
      let v := (fun x => realVectorFourierCutoff ψ Λ gV (toUnitTorus x)) - V
      let res := truncatedParentProjectedResidual J R B D proj ψ Λ gV gRV
      let ε := Λ ^ ((2 : ℤ) - P) * (1 + spatialHolderHalfNorm P V)^2
      SpatialHolderHalf 2 v ∧ spatialHolderHalfNorm 2 v ≤ Ct * ε ∧
      SpatialHolderHalf 1 res ∧
        spatialHolderHalfNorm 1 res ≤ Cr * spatialHolderHalfNorm 1 (fun x => gRV (toUnitTorus x)) + Ct * ε := by
  -- the constants: `C m` of the cutoff tail, `Bc m` of the product inequality, `Sc m` of the cutoff
  -- on `C^{m,1/2}`
  let C (m : ℕ) := cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs) m
  let Bc (m : ℕ) := 3 * (m + 1) * ‖B‖ * (2 : ℝ)^m
  let Sc (m : ℕ) := 2 * (m + 1) * (1 + C m)
  let Ct₀ := 36 * (Bc 2 * C P * Sc 2 + Bc 2 * C P + (‖R‖ * ‖J‖ * C P) * Bc P)
  let Cr := 4 * Cproj * Sc 1
  let Ct := C P + 4 * Cproj * ‖D‖ * Ct₀
  have hC (m : ℕ) : 0 ≤ C m := cutoffHolderTailUniformConstant_nonneg' _ _
  have hBc (m : ℕ) : 0 ≤ Bc m := by dsimp [Bc]; positivity
  have hSc (m : ℕ) : 0 ≤ Sc m := mul_nonneg (by positivity) (by linarith [hC m])
  have h1 := mul_nonneg (mul_nonneg (hBc 2) (hC P)) (hSc 2)
  have h2 := mul_nonneg (hBc 2) (hC P)
  have hQR : 0 ≤ ‖R‖ * ‖J‖ * C P := mul_nonneg (by positivity) (hC P)
  have hCt₀ : 0 ≤ Ct₀ := mul_nonneg (by norm_num)
    (add_nonneg (add_nonneg h1 h2) (mul_nonneg hQR (hBc P)))
  have hrem : 0 ≤ 4 * Cproj * ‖D‖ * Ct₀ := by positivity
  have hCt : 0 ≤ Ct := add_nonneg (hC P) hrem
  refine ⟨Ct, hCt, ?_⟩
  intro Λ hΛ gV gRV hV hRV
  let V := fun x => gV (toUnitTorus x)
  let u := fun x => realVectorFourierCutoff ψ Λ gV (toUnitTorus x)
  let v := u - V
  let RV := fun x => gRV (toUnitTorus x)
  let cutRV := fun x => realVectorFourierCutoff ψ Λ gRV (toUnitTorus x)
  let gVV : C(UnitAddTorus (Fin 3), Q) :=
    ⟨fun z => B (gV z) (gV z), (B.continuous.comp gV.continuous).clm_apply gV.continuous⟩
  let VV := fun x => gVV (toUnitTorus x)
  let tailVV := VV - fun x => realTensorFourierCutoff J R ψ Λ gVV (toUnitTorus x)
  let vu := fun x => B (v x) (u x)
  let Vv := fun x => B (V x) (v x)
  let E := vu + Vv + tailVV
  let W := cutRV + D ∘ fderiv ℝ E
  let τ := Λ ^ ((2 : ℤ) - P)
  let M := spatialHolderHalfNorm P V
  let ε := τ * (1 + M)^2
  have hτ : 0 ≤ τ := zpow_nonneg (by linarith) _
  have hM : 0 ≤ M := spatialHolderHalfNorm_nonneg' hV
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hΛ' : 0 < Λ := by linarith
  have hV₂ := spatialHolderHalf_mono hP hV
  -- the tail `v = u - V` in `C^{2,1/2}`, by (B.2) at the order `P`
  have htail := spatialHolderHalfNorm_realVectorCutoffTail hψ hs hunit hΛ' gV hP hV
  change SpatialHolderHalf 2 (V - u) ∧ spatialHolderHalfNorm 2 (V - u) ≤ C P * τ * M at htail
  have hv := spatialHolderHalf_neg htail.1
  rw [neg_sub] at hv
  change SpatialHolderHalf 2 v ∧ _ at hv
  have hvN : spatialHolderHalfNorm 2 v ≤ C P * τ * M := hv.2.le.trans htail.2
  -- the cutoff is bounded on `C^{2,1/2}` and on `C^{1,1/2}`
  have hu := spatialHolderHalf_realVectorCutoff hψ hs hunit hΛ' gV hV₂.1
  change SpatialHolderHalf 2 u ∧ spatialHolderHalfNorm 2 u ≤ Sc 2 * spatialHolderHalfNorm 2 V at hu
  have huN := hu.2.trans (mul_le_mul_of_nonneg_left hV₂.2 (hSc 2))
  have hcut := spatialHolderHalf_realVectorCutoff hψ hs hunit hΛ' gRV hRV
  change SpatialHolderHalf 1 cutRV ∧ spatialHolderHalfNorm 1 cutRV ≤ Sc 1 * spatialHolderHalfNorm 1 RV at hcut
  -- the tensor `V ⊗ V` in `C^{P,1/2}` and its cutoff tail in `C^{2,1/2}`
  have hVV := spatialHolderHalf_bilinear B hV hV
  change SpatialHolderHalf P VV ∧ spatialHolderHalfNorm P VV ≤ Bc P * M * M at hVV
  have htailVV := spatialHolderHalfNorm_realTensorCutoffTail J R hRJ hψ hs hunit hΛ' gVV hP hVV.1
  change SpatialHolderHalf 2 tailVV ∧ spatialHolderHalfNorm 2 tailVV ≤
    (‖R‖ * ‖J‖ * C P) * τ * spatialHolderHalfNorm P VV at htailVV
  -- the two tensors with a factor `v`, by the product inequality
  have h₁ := spatialHolderHalf_bilinear B hv.1 hu.1
  change SpatialHolderHalf 2 vu ∧ spatialHolderHalfNorm 2 vu ≤
    Bc 2 * spatialHolderHalfNorm 2 v * spatialHolderHalfNorm 2 u at h₁
  have h₂ := spatialHolderHalf_bilinear B hV₂.1 hv.1
  change SpatialHolderHalf 2 Vv ∧ spatialHolderHalfNorm 2 Vv ≤
    Bc 2 * spatialHolderHalfNorm 2 V * spatialHolderHalfNorm 2 v at h₂
  have h₁N : spatialHolderHalfNorm 2 vu ≤ Bc 2 * (C P * τ * M) * (Sc 2 * M) :=
    h₁.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hvN (hBc 2)) huN
      (spatialHolderHalfNorm_nonneg' hu.1) (mul_nonneg (hBc 2) (mul_nonneg (mul_nonneg (hC P) hτ) hM)))
  have h₂N : spatialHolderHalfNorm 2 Vv ≤ Bc 2 * M * (C P * τ * M) :=
    h₂.2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hV₂.2 (hBc 2)) hvN
      (spatialHolderHalfNorm_nonneg' hv.1) (by positivity))
  have h₃N : spatialHolderHalfNorm 2 tailVV ≤ (‖R‖ * ‖J‖ * C P) * τ * (Bc P * M * M) :=
    htailVV.2.trans (mul_le_mul_of_nonneg_left hVV.2 (mul_nonneg hQR hτ))
  -- the sum `E` of the three tensors is at most `Ct₀ * (τ * M ^ 2)` in `C^{2,1/2}`
  have hsum := spatialHolderHalf_add h₁.1 h₂.1
  have hE := spatialHolderHalf_add hsum.1 htailVV.1
  have hE₀ : SpatialHolderHalf 2 E := hE.1
  have hEN : spatialHolderHalfNorm 2 E ≤ Ct₀ * (τ * M^2) := by
    have h₃ := spatialHolderHalfNorm_nonneg' htailVV.1
    change spatialHolderHalfNorm 2 E ≤ _
    have htmp := hE.2
    norm_num at hsum htmp
    dsimp only [Ct₀]
    nlinarith only [htmp, hsum.2, h₁N, h₂N, h₃N, h₃]
  -- the divergence loses one order; then add the cutoff of `R_V`
  have hdiv := spatialHolderHalf_contraction_fderiv D hE₀
  have hsumW := spatialHolderHalf_add hcut.1 hdiv.1
  have hW : SpatialHolderHalf 1 W := hsumW.1
  have hdivN : spatialHolderHalfNorm 1 (D ∘ fderiv ℝ E) ≤ ‖D‖ * (Ct₀ * (τ * M^2)) :=
    hdiv.2.trans (mul_le_mul_of_nonneg_left hEN (norm_nonneg D))
  have hsumWN : spatialHolderHalfNorm 1 W ≤
      4 * (spatialHolderHalfNorm 1 cutRV + spatialHolderHalfNorm 1 (D ∘ fderiv ℝ E)) := by
    norm_num at hsumW
    exact hsumW.2
  have hWN : spatialHolderHalfNorm 1 W ≤
      4 * (Sc 1 * spatialHolderHalfNorm 1 RV + ‖D‖ * (Ct₀ * (τ * M^2))) :=
    hsumWN.trans (mul_le_mul_of_nonneg_left (add_le_add hcut.2 hdivN) (by norm_num))
  have hWper : SpatiallyPeriodic W := by
    intro n x
    have hx (y : Vec3) : toUnitTorus (y + latticeVector n) = toUnitTorus y :=
      (toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩
    have he (y : Vec3) : E (y + latticeVector n) = E y := by
      simp only [E, vu, Vv, v, V, u, tailVV, VV, Pi.add_apply, Pi.sub_apply, hx]
    have hd : fderiv ℝ E (x + latticeVector n) = fderiv ℝ E x := by
      rw [← fderiv_comp_add_right]
      exact congrArg (fun f : Vec3 → Q => fderiv ℝ f x) (funext he)
    simp only [W, cutRV, Pi.add_apply, Function.comp_apply, hx, hd]
  -- apply the bound of the projection to the periodic field `W`
  have hL := hproj W hWper hW
  have hMε : τ * M^2 ≤ ε := mul_le_mul_of_nonneg_left (by nlinarith only [hM]) hτ
  have hMleε : τ * M ≤ ε := mul_le_mul_of_nonneg_left (by nlinarith only [hM, sq_nonneg M]) hτ
  refine ⟨hv.1, hvN.trans ?_, hL.1, hL.2.trans ?_⟩
  · calc
      _ = C P * (τ * M) := by ring
      _ ≤ C P * ε := mul_le_mul_of_nonneg_left hMleε (hC P)
      _ ≤ Ct * ε := by
        apply mul_le_mul_of_nonneg_right _ hε
        exact le_add_of_nonneg_right hrem
  · calc
      _ ≤ Cproj * (4 * (Sc 1 * spatialHolderHalfNorm 1 RV + ‖D‖ * (Ct₀ * (τ * M^2)))) :=
        mul_le_mul_of_nonneg_left hWN hCproj
      _ = Cr * spatialHolderHalfNorm 1 RV + (4 * Cproj * ‖D‖ * Ct₀) * (τ * M^2) := by
        dsimp only [Cr]; ring
      _ ≤ Cr * spatialHolderHalfNorm 1 RV + Ct * ε := by
        refine add_le_add le_rfl ?_
        calc
          _ ≤ (4 * Cproj * ‖D‖ * Ct₀) * ε := mul_le_mul_of_nonneg_left hMε hrem
          _ ≤ Ct * ε := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hC P)) hε


/-- The columns of a real momentum tensor in the Euclidean coordinates of the lift. -/
abbrev MomentumTensor := Fin 3 → Vec3

/-- The columns of a complex momentum tensor: three vectors of `ℂ³`. The cutoff of a real momentum
tensor passes through this space. -/
abbrev ComplexMomentumTensor := Fin 3 → ComplexEuclideanVec3

/-- The rank-one momentum tensor with column `i` equal to `v i • u`. -/
def momentumTensor : Vec3 →L[ℝ] Vec3 →L[ℝ] MomentumTensor :=
  (LinearMap.mk₂ ℝ (fun (u v : Vec3) (i : Fin 3) => v i • u)
    (fun _ _ _ => by ext i; simp [smul_add])
    (fun c u v => by
      funext i
      change v i • (c • u) = c • (v i • u)
      exact smul_comm (v i) c u)
    (fun _ _ _ => by ext i; simp [add_smul])
    (fun _ _ _ => by ext i; simp [mul_smul])).mkContinuous₂ 1 (fun u v => by
    change ‖fun i : Fin 3 => v i • u‖ ≤ 1 * ‖u‖ * ‖v‖
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    rw [norm_smul, one_mul, mul_comm ‖u‖ ‖v‖]
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (norm_nonneg u))

/-- Tensor divergence adds the derivative of the `i`th column in coordinate `i`. -/
def momentumTensorDivergence : (Vec3 →L[ℝ] MomentumTensor) →L[ℝ] Vec3 :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.apply ℝ MomentumTensor (EuclideanSpace.single i 1))

/-- Column `i` of the momentum tensor of `u` and `v` is `v i • u`. -/
@[simp]
theorem momentumTensor_apply (u v : Vec3) (i : Fin 3) : momentumTensor u v i = v i • u := rfl

/-- The tensor divergence of a derivative `d` is the sum over `i` of the `i`-th column of the
derivative in the coordinate direction `i`. -/
@[simp]
theorem momentumTensorDivergence_apply (d : Vec3 →L[ℝ] MomentumTensor) :
    momentumTensorDivergence d = ∑ i : Fin 3, d (EuclideanSpace.single i 1) i := by
  simp [momentumTensorDivergence]


/-- For a divergence-free velocity, tensor divergence is the Euler advection term: for a
differentiable vector field `v` on `ℝ³` with `div v = 0`, `div (v ⊗ v) = (v·∇)v` at every point. It
rewrites the momentum equation in the divergence form that (5.58) uses, and the folders `Limit`,
`Terminal` and `Amplification` use it as well. The proof differentiates each column `vᵢ v` by the
product rule; the terms with `∂ᵢvᵢ` add up to `(div v) v = 0`. -/
theorem momentumTensorDivergence_self_eq_advection {v : Vec3 → Vec3}
    (hv : Differentiable ℝ v) (hdiv : ∀ x, divergence v x = 0) :
    momentumTensorDivergence ∘ fderiv ℝ (fun x => momentumTensor (v x) (v x)) =
      fun x => fderiv ℝ v x (v x) := by
  funext x
  let E := fun y => momentumTensor (v y) (v y)
  have hE : DifferentiableAt ℝ E x := ((momentumTensor.differentiableAt.comp x (hv x)).clm_apply (hv x))
  have hcol (i : Fin 3) :
      fderiv ℝ E x (EuclideanSpace.single i 1) i =
        (v x) i • fderiv ℝ v x (EuclideanSpace.single i 1) +
          (fderiv ℝ v x (EuclideanSpace.single i 1)) i • v x := by
    let π : MomentumTensor →L[ℝ] Vec3 := ContinuousLinearMap.proj i
    let p : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj i
    have hπ := π.hasFDerivAt.comp x hE.hasFDerivAt
    have hp := p.hasFDerivAt.comp x (hv x).hasFDerivAt
    have hd := hp.smul (hv x).hasFDerivAt
    have h := congrArg (fun L : Vec3 →L[ℝ] Vec3 => L (EuclideanSpace.single i 1))
      (hπ.fderiv.symm.trans hd.fderiv)
    exact h
  have hbasis : (∑ i : Fin 3, (v x) i • EuclideanSpace.single i (1 : ℝ)) = v x := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (v x)
  change momentumTensorDivergence (fderiv ℝ E x) = _
  simp only [momentumTensorDivergence_apply, hcol, Finset.sum_add_distrib, ← Finset.sum_smul]
  rw [← divergence, hdiv x, zero_smul, add_zero]
  conv_rhs => rw [← hbasis]
  simp only [map_smul, map_sum]

/-- The complexification of a real momentum tensor, column by column. -/
def momentumTensorComplexify : MomentumTensor →L[ℝ] ComplexMomentumTensor :=
  ContinuousLinearMap.piMap fun _ => periodicComplexifyVector

/-- The real part of a complex momentum tensor, column by column. -/
def momentumTensorRealPart : ComplexMomentumTensor →L[ℝ] MomentumTensor :=
  ContinuousLinearMap.piMap fun _ => periodicRealPartVector

private theorem momentumTensorRealPart_complexify (q : MomentumTensor) :
    momentumTensorRealPart (momentumTensorComplexify q) = q :=
  funext fun i => periodicRealPartVector_complexifyVector (q i)

/-- The projected cutoff residual in (5.58) with the Euclidean momentum tensor and its divergence.
For continuous fields `gV` and `gRV` on the torus (the velocity `V` and its residual `R_V` at one
time), an operator `proj` in the place of the Leray projection, a symbol `ψ` and `Λ`, it is
`proj (S_Λ R_V + div (v ⊗ u + V ⊗ v + (Id - S_Λ)(V ⊗ V)))` with `u = S_Λ V` and `v = u - V`.
`Euler.Torus.Fourier.TruncatedParentProjectedMomentum` proves that, with the Leray projection, this
is the projected momentum of the truncated velocity. -/
def truncatedEulerProjectedResidual (proj : (Vec3 → Vec3) → (Vec3 → Vec3))
    (ψ : Vec3 → ℝ) (Λ : ℝ) (gV gRV : C(UnitAddTorus (Fin 3), Vec3)) : Vec3 → Vec3 :=
  truncatedParentProjectedResidual momentumTensorComplexify momentumTensorRealPart momentumTensor
    momentumTensorDivergence proj ψ Λ gV gRV

/-- The velocity tail and (5.58) in physical Hölder norms. The constants work uniformly on time
slices, and the coefficient of the input residual is independent of `P`. Let `proj` map every
periodic field of class `C^{1,1/2}` to a field of that class with norm at most `Cproj` times its
norm, let `ψ` be smooth with `ψ = 1` on the unit ball and `ψ = 0` outside the ball of radius two,
and let `P ≥ 2`. Then there is `Ct ≥ 0` such that for every `Λ ≥ 1` and all continuous fields `gV`,
`gRV` on the torus whose lifts `V` and `R_V` are of class `C^{P,1/2}` and `C^{1,1/2}`: the
difference `v = S_Λ V - V` is of class `C^{2,1/2}` with norm at most `Ct ε`, and the right side of
(5.58) is of class `C^{1,1/2}` with norm at most `Cr ‖R_V‖_{C^{1,1/2}} + Ct ε`. Here
`ε = Λ^{2-P} (1 + ‖V‖_{C^{P,1/2}})²` and `Cr = 16 Cproj (1 + C₁)`, with `C₁` the tail constant of
order one.

These are the first bound of (5.56) of the paper and the bound for the residual in its second bound.
`Euler.Torus.Induction.TruncatedChildStage` applies it at each time of a slab with the Leray
projection. It is `truncatedParentProjectedResidual_holder_bound` for the Euclidean momentum
tensor. -/
theorem truncatedEulerProjectedResidual_holder_bound
    (proj : (Vec3 → Vec3) → (Vec3 → Vec3)) {Cproj : ℝ} (hCproj : 0 ≤ Cproj)
    (hproj : ∀ f : Vec3 → Vec3, SpatiallyPeriodic f → SpatialHolderHalf 1 f →
      SpatialHolderHalf 1 (proj f) ∧ spatialHolderHalfNorm 1 (proj f) ≤ Cproj * spatialHolderHalfNorm 1 f)
    {ψ : Vec3 → ℝ} (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ)
    (hunit : ∀ ξ, ‖ξ‖ ≤ 1 → ψ ξ = 1) (P : ℕ) (hP : 2 ≤ P) :
    let Cr := 4 * Cproj * (2 * (((1 : ℕ) : ℝ) + 1) *
      (1 + cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs) 1))
    ∃ Ct : ℝ, 0 ≤ Ct ∧
      ∀ (Λ : ℝ), 1 ≤ Λ → ∀ gV gRV : C(UnitAddTorus (Fin 3), Vec3),
      SpatialHolderHalf P (fun x => gV (toUnitTorus x)) →
      SpatialHolderHalf 1 (fun x => gRV (toUnitTorus x)) →
      let V := fun x => gV (toUnitTorus x)
      let v := (fun x => realVectorFourierCutoff ψ Λ gV (toUnitTorus x)) - V
      let res := truncatedEulerProjectedResidual proj ψ Λ gV gRV
      let ε := Λ ^ ((2 : ℤ) - P) * (1 + spatialHolderHalfNorm P V)^2
      SpatialHolderHalf 2 v ∧ spatialHolderHalfNorm 2 v ≤ Ct * ε ∧
      SpatialHolderHalf 1 res ∧
        spatialHolderHalfNorm 1 res ≤ Cr * spatialHolderHalfNorm 1 (fun x => gRV (toUnitTorus x)) + Ct * ε :=
  truncatedParentProjectedResidual_holder_bound momentumTensorComplexify momentumTensorRealPart
    momentumTensorRealPart_complexify momentumTensor momentumTensorDivergence proj hCproj hproj
    hψ hs hunit P hP


end QuantitativeResidual


/-- The truncation error in Proposition 5.11 satisfies (7.12) under the full-depth bound for the
approximate velocity in item 4 of §7. Let `μ ≥ 2`, `b ≥ 1`, `λ = μ ^ frequencyExponent b q`, the
depth `P = 6 * frequencyExponent b qNext` and the cutoff `Λ = λ⁵`, and let `size ≥ 0`, the norm of
`V` in `C^{P,1/2}`, satisfy `1 + size ≤ 3 λ^{2(P+1)}`. Then
`μ Λ^{2-P} (1 + size)² ≤ (λ ^ frequencyExponent b qNext)⁻⁵`: the truncation error `μ ε_Λ` is at most
the power `-5` of the next frequency. `Euler.Torus.Induction.CutoffBudget` and
`Euler.Torus.Induction.TruncatedChildStage` use it. The proof inserts the bound for `size` and
applies `frequencySchedule_tail_absorption`. -/
theorem frequencySchedule_truncation_error_budget {μ size : ℝ} {b q qNext : ℕ}
    (hμ : 2 ≤ μ) (hb : 1 ≤ b) (hsize : 0 ≤ size)
    (hV : 1 + size ≤ 3 * (μ ^ frequencyExponent b q) ^
      (2 * (6 * frequencyExponent b qNext + 1))) :
    let freq := μ ^ frequencyExponent b q
    let P := 6 * frequencyExponent b qNext
    μ * ((freq ^ (5 : ℕ)) ^ ((2 : ℤ) - P) * (1 + size) ^ (2 : ℕ)) ≤
      (freq ^ frequencyExponent b qNext) ^ (-5 : ℝ) := by
  dsimp only
  let freq := μ ^ frequencyExponent b q
  let P := 6 * frequencyExponent b qNext
  have hfreq : 0 < freq := pow_pos (by linarith) _
  change 1 + size ≤ 3 * freq ^ (2 * (P + 1)) at hV
  change μ * ((freq ^ (5 : ℕ)) ^ ((2 : ℤ) - P) * (1 + size) ^ (2 : ℕ)) ≤ _
  have hcutoff : (freq ^ (5 : ℕ)) ^ ((2 : ℤ) - P) = freq ^ (5 * (2 - (P : ℝ))) := by
    rw [← Real.rpow_intCast, ← Real.rpow_natCast freq, ← Real.rpow_mul hfreq.le]
    push_cast
    norm_num
  have hhigh : (freq ^ (2 * (P + 1))) ^ (2 : ℕ) = freq ^ (4 * ((P : ℝ) + 1)) := by
    rw [← Real.rpow_natCast (freq ^ _), ← Real.rpow_natCast freq, ← Real.rpow_mul hfreq.le]
    push_cast
    congr 1
    ring
  calc
    _ ≤ μ * ((freq ^ (5 : ℕ)) ^ ((2 : ℤ) - P) * (3 * freq ^ (2 * (P + 1))) ^ (2 : ℕ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hV 2) (by positivity))
        (by linarith)
    _ = 9 * μ * freq ^ (5 * (2 - (P : ℝ)) + 4 * ((P : ℝ) + 1)) := by
      rw [hcutoff, mul_pow, hhigh, Real.rpow_add hfreq]
      ring
    _ ≤ _ := frequencySchedule_tail_absorption (q := q) (qNext := qNext) hμ hb

/-- A common lower bound on the next frequency absorbs the two terms of the projected residual
estimate into the third inverse power in §7, item 5: for `C ≥ 0` and `next ≥ max 2 ((2C)²)`,
`C next^{-7/2} + next⁻⁵ ≤ next⁻³`. With `next` the next frequency this turns the bound
`C ‖R_V‖ + C ε_Λ` for the new residual into the bound `λ_{j+1}⁻³` of (T2) of Theorem 7.1 of the
paper. `Euler.Torus.Induction.ChildEstimates` uses it. Each of the two terms is at most half of
`next⁻³`. -/
theorem truncatedParent_residual_rate {next C : ℝ} (hC : 0 ≤ C)
    (hnext : max 2 ((2 * C) ^ (2 : ℕ)) ≤ next) :
    C * next ^ (-7 / 2 : ℝ) + next ^ (-5 : ℝ) ≤ next ^ (-3 : ℝ) := by
  have h₂ : 2 ≤ next := (le_max_left _ _).trans hnext
  have hp : 0 < next := by linarith
  have hroot : 2 * C ≤ next ^ (1 / 2 : ℝ) := by
    have h := Real.rpow_le_rpow (show 0 ≤ (2 * C) ^ (2 : ℕ) by positivity)
      ((le_max_right _ _).trans hnext) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (show 0 ≤ 2 * C by positivity)] at h
    norm_num at h
    exact h
  have hquadratic : 2 ≤ next ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h₂.trans (le_self_pow₀ (by linarith) (by decide))
  have hR : (2 * C) * next ^ (-7 / 2 : ℝ) ≤ next ^ (-3 : ℝ) := by
    calc
      _ ≤ next ^ (1 / 2 : ℝ) * next ^ (-7 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hroot (by positivity)
      _ = _ := by rw [← Real.rpow_add hp]; norm_num
  have hE : 2 * next ^ (-5 : ℝ) ≤ next ^ (-3 : ℝ) := by
    calc
      _ ≤ next ^ (2 : ℝ) * next ^ (-5 : ℝ) :=
        mul_le_mul_of_nonneg_right hquadratic (by positivity)
      _ = _ := by rw [← Real.rpow_add hp]; norm_num
  linarith only [hR, hE]


end

end TorusEuler
