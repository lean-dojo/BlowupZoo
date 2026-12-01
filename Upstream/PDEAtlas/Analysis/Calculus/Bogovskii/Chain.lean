/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Lit.CalderonZygmund.Bogovskii.Operator
public import PDE.Analysis.MeasureTheory.Lp.Composition.Dilation
public import PDE.FDeriv.Calculus
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import PDE.Analysis.Convex.Join
public import PDE.Analysis.MeasureTheory.ChainSplitting

/-!
# Bogovskii's operator on a chain of star-shaped pieces

## Motivation

Given a smooth function `g` of mean zero with compact support in a bounded set `Ω ⊆ ℝⁿ`, is there
a smooth field `B g` with compact support in `Ω`, `div (B g) = g` and `‖B g‖_q ≲ ‖g‖_q`?

## The idea

Bogovskii's formula `bogOp η g` answers this on a set that is star-shaped about every point of the
support of a bump `η` of mass one: the field is carried by the segments from the support of `g` to
the support of `η`, so it stays inside. A shell is not star-shaped. So cover `Ω` by a chain of
star-shaped pieces `D₀, …, D_{N-1}`, each overlapping the next, cut `g` into parts of mean zero
with `MeasureTheory.chainPart`, one on each piece, and add up the fields of the parts.

## Main results

All statements are for every dimension `n`, every bounded `Ω` with a chain `d : BogovskiiChain Ω`,
every exponent `1 ≤ q ≤ ∞`, and every smooth `g` with `tsupport g ⊆ Ω`.

* `tsupport_bogOp_subset`: the support of `bogOp η g` lies in every set that is star-shaped about
  each point of the support of `η` and contains the support of `g`.
* `divergence_bogOp`: `∇· (bogOp η g) = (∫ η) g - (∫ g) η`, in the divergence of PDEAtlas.
* `BogovskiiChain.contDiff_op`, `BogovskiiChain.tsupport_op_subset`,
  `BogovskiiChain.divergence_op` (for `∫ g = 0`), `BogovskiiChain.exists_eLpNorm_op_le`: the field
  `d.op g` is smooth, has compact support in `Ω`, divergence `g`, and `L^q` norm at most
  `C ‖g‖_q`.
* `BogovskiiChain.scaled`: the operator of the dilated set `R • Ω`, with constant `C R`
  (`BogovskiiChain.exists_eLpNorm_scaled_le`).

## Relations

The operator, its divergence, smoothness and `L^q` bound are `bogOp`, `divE_bogOp`,
`contDiff_bogOp` and `eLpNorm_bogOp_le` of `BoussinesqBlowup.Lit.CalderonZygmund`, which this
module imports and does not change. The planar annulus `BoussinesqBlowup.Lit.bogovskii_annulus_R2`
is the same construction written for the plane with `H^m` bounds; its support lemma
`bogPiece_tsupport` is `tsupport_bogOp_subset` for `n = 2`. The shell in `ℝⁿ` is an instance of
`BogovskiiChain` (`Upstream.PDEAtlas.Analysis.Calculus.Bogovskii.Shell`). This module moves to
PDEAtlas together with the operator it is built on.

## What stays open

The gradient bound `‖∇ (d.op g)‖_p ≲ ‖g‖_p` for `1 < p < ∞` follows in the same way from
`eLpNorm_fderiv_bogOp_le` and is not written. Linearity of `d.op` in `g` is not stated.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup.Lit.CalderonZygmund

variable {n : ℕ}

/-! ## Bogovskii's formula on a star-shaped set -/

/-- The support of Bogovskii's field. If `D` is star-shaped about every point of the support of
`η` and contains the support of `g`, then `bogOp η g` has compact support inside `D`: the field at
`x` uses only values of `g` and `η` at the two ends of a segment through `x`. -/
theorem tsupport_bogOp_subset {η g : En n → ℝ} (hηc : HasCompactSupport η)
    (hgc : HasCompactSupport g) {D : Set (En n)} (hD : ∀ w ∈ tsupport η, StarConvex ℝ w D)
    (hgD : tsupport g ⊆ D) : HasCompactSupport (bogOp η g) ∧ tsupport (bogOp η g) ⊆ D := by
  have hsupp : Function.support (bogOp η g) ⊆ convexJoin ℝ (tsupport g) (tsupport η) := by
    intro x hx
    obtain ⟨z, t, ht, hg0, hη0⟩ := exists_of_bogOp_ne_zero hx
    refine mem_convexJoin.2 ⟨x - z, subset_tsupport g hg0, x + t • z, subset_tsupport η hη0, ?_⟩
    have h1 : 1 + t ≠ 0 := by positivity
    refine ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity, ?_, ?_⟩
    · rw [← add_div, add_comm t 1, div_self h1]
    · have e : (t / (1 + t)) • (x - z) + (1 / (1 + t)) • (x + t • z) =
          (t / (1 + t) + 1 / (1 + t)) • x := by module
      rw [e, ← add_div, add_comm t 1, div_self h1, one_smul]
  have hJ : IsCompact (convexJoin ℝ (tsupport g) (tsupport η)) :=
    hgc.isCompact.convexJoin hηc.isCompact
  exact ⟨HasCompactSupport.of_support_subset_isCompact hJ hsupp,
    (closure_minimal hsupp hJ.isClosed).trans (convexJoin_subset_of_starConvex hD hgD)⟩

/-- At a point of differentiability, the coordinate divergence `∇·` of PDEAtlas is the divergence
`divE` used for Bogovskii's operator. -/
theorem divergence_eq_divE {F : En n → En n} {x : En n} (hF : DifferentiableAt ℝ F x) :
    PDE.divergence F x = divE F x := by
  unfold PDE.divergence PDE.partialDeriv divE
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : HasFDerivAt (fun y ↦ (F y) i)
      ((EuclideanSpace.proj i : En n →L[ℝ] ℝ).comp (fderiv ℝ F x)) x :=
    (EuclideanSpace.proj i : En n →L[ℝ] ℝ).hasFDerivAt.comp x hF.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The divergence of Bogovskii's field, `∇· (bogOp η g) = (∫ η) g - (∫ g) η`: for `η` of mass one
and `g` of mean zero it is `g`. This is `divE_bogOp` in the divergence of PDEAtlas. -/
theorem divergence_bogOp {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (x : En n) :
    PDE.divergence (bogOp η g) x = (∫ y, η y) * g x - (∫ y, g y) * η x := by
  rw [divergence_eq_divE ((contDiff_bogOp hη hηc hg hgc).differentiable (by simp) x),
    divE_bogOp hη hηc hg hgc]

/-- The coordinate divergence of a finite sum of fields that are differentiable at the point. -/
theorem divergence_finsetSum {ι : Type*} (s : Finset ι) (F : ι → En n → En n) {x : En n}
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    PDE.divergence (fun y ↦ ∑ k ∈ s, F k y) x = ∑ k ∈ s, PDE.divergence (F k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PDE.divergence, PDE.partialDeriv]
  | insert a s ha ih =>
    have hs : ∀ k ∈ s, DifferentiableAt ℝ (F k) x := fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert ha]
    rw [PDE.divergence_add_of_differentiableAt (hF a (Finset.mem_insert_self a s))
      (DifferentiableAt.fun_sum hs), ih hs]

/-! ## Chains of star-shaped pieces -/

/-- A chain of star-shaped pieces that covers a bounded set `Ω ⊆ ℝⁿ`: pieces `D k ⊆ Ω` for
`k < N`, each star-shaped about the support of a bump `φ k` of mass one, bumps `θ k` of mass one on
the overlaps `D k ∩ D (k + 1)`, and a partition of unity `χ` on `Ω` whose `k`-th function lives on
`D k`. Indices `k ≥ N` carry no condition beyond smoothness. -/
structure BogovskiiChain (Ω : Set (En n)) where
  /-- The number of pieces. -/
  N : ℕ
  /-- The pieces. -/
  D : ℕ → Set (En n)
  /-- The weight of Bogovskii's formula on each piece. -/
  φ : ℕ → En n → ℝ
  /-- The bump on the overlap of the pieces `k` and `k + 1`. -/
  θ : ℕ → En n → ℝ
  /-- The partition of unity. -/
  χ : ℕ → En n → ℝ
  /-- The radius of a ball that contains `Ω`. -/
  radius : ℝ
  subset_closedBall : Ω ⊆ closedBall 0 radius
  D_subset : ∀ k < N, D k ⊆ Ω
  D_star : ∀ k < N, ∀ w ∈ tsupport (φ k), StarConvex ℝ w (D k)
  φ_smooth : ∀ k, ContDiff ℝ ∞ (φ k)
  φ_compact : ∀ k, HasCompactSupport (φ k)
  φ_integral : ∀ k < N, ∫ x, φ k x = 1
  θ_smooth : ∀ k, ContDiff ℝ ∞ (θ k)
  θ_compact : ∀ k, HasCompactSupport (θ k)
  θ_integral : ∀ k, ∫ x, θ k x = 1
  θ_subset : ∀ k < N, tsupport (θ k) ⊆ D k
  θ_subset_succ : ∀ k < N, tsupport (θ (k - 1)) ⊆ D k
  χ_smooth : ∀ k, ContDiff ℝ ∞ (χ k)
  χ_abs_le : ∀ k x, |χ k x| ≤ 1
  χ_subset : ∀ k < N, tsupport (χ k) ∩ Ω ⊆ D k
  χ_sum : ∀ x ∈ Ω, ∑ k ∈ Finset.range N, χ k x = 1

namespace BogovskiiChain

variable {Ω : Set (En n)} (d : BogovskiiChain Ω)

/-- The part of `g` on the piece `k`, of mean zero when `g` is. -/
abbrev part (g : En n → ℝ) (k : ℕ) : En n → ℝ :=
  chainPart volume d.χ d.θ g k

/-- Bogovskii's operator of the chain: the sum of Bogovskii's formula on each piece, applied to
the part of `g` there. -/
def op (g : En n → ℝ) (x : En n) : En n :=
  ∑ k ∈ Finset.range d.N, bogOp (d.φ k) (d.part g k) x

variable {g : En n → ℝ}

include d in
/-- A function that lives in `Ω` has compact support, because `Ω` is bounded. -/
theorem hasCompactSupport_of_tsupport_subset (hgΩ : tsupport g ⊆ Ω) : HasCompactSupport g :=
  (isCompact_closedBall (0 : En n) d.radius).of_isClosed_subset (isClosed_tsupport g)
    (hgΩ.trans d.subset_closedBall)

/-- Each part is smooth with compact support. -/
theorem smoothCpt_part (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (k : ℕ) :
    SmoothCpt (d.part g k) :=
  ⟨(((d.χ_smooth k).mul hg).sub (contDiff_const.mul (d.θ_smooth k))).add
      (contDiff_const.mul (d.θ_smooth (k - 1))),
    (hgc.mul_left.sub (d.θ_compact k).mul_left).add (d.θ_compact (k - 1)).mul_left⟩

/-- Each part lives on its piece. -/
theorem tsupport_part_subset (hgΩ : tsupport g ⊆ Ω) {k : ℕ} (hk : k < d.N) :
    tsupport (d.part g k) ⊆ d.D k := by
  have h1 : tsupport (fun x ↦ d.χ k x * g x) ⊆ d.D k := fun x hx ↦
    d.χ_subset k hk ⟨tsupport_mul_subset_left hx, hgΩ (tsupport_mul_subset_right hx)⟩
  have h2 : tsupport (fun x ↦ chainMass volume d.χ g (k + 1) * d.θ k x) ⊆ d.D k :=
    tsupport_mul_subset_right.trans (d.θ_subset k hk)
  have h3 : tsupport (fun x ↦ chainMass volume d.χ g k * d.θ (k - 1) x) ⊆ d.D k :=
    tsupport_mul_subset_right.trans (d.θ_subset_succ k hk)
  exact (tsupport_add _ _).trans
    (union_subset ((tsupport_sub _ _).trans (union_subset h1 h2)) h3)

/-- A member of the partition times a continuous function with compact support is integrable. -/
theorem integrable_χ_mul (hg : Continuous g) (hgc : HasCompactSupport g) (k : ℕ) :
    Integrable (fun x ↦ d.χ k x * g x) :=
  ((d.χ_smooth k).continuous.mul hg).integrable_of_hasCompactSupport hgc.mul_left

/-- Each part has mean zero. -/
theorem integral_part (hg : Continuous g) (hgc : HasCompactSupport g) (k : ℕ) :
    ∫ x, d.part g k x = 0 :=
  integral_chainPart (d.integrable_χ_mul hg hgc k)
    ((d.θ_smooth k).continuous.integrable_of_hasCompactSupport (d.θ_compact k))
    ((d.θ_smooth (k - 1)).continuous.integrable_of_hasCompactSupport (d.θ_compact (k - 1)))
    (d.θ_integral k) (d.θ_integral (k - 1))

/-- The parts add up to `g` when `g` has mean zero and lives in `Ω`. -/
theorem sum_part (hg : Continuous g) (hgΩ : tsupport g ⊆ Ω) (hg0 : ∫ x, g x = 0) (x : En n) :
    ∑ k ∈ Finset.range d.N, d.part g k x = g x := by
  refine sum_chainPart
    (fun j _ ↦ d.integrable_χ_mul hg (d.hasCompactSupport_of_tsupport_subset hgΩ) j)
    (fun y ↦ ?_) hg0 x
  by_cases hy : y ∈ tsupport g
  · rw [d.χ_sum y (hgΩ hy), one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

/-- The field `d.op g` is smooth. -/
theorem contDiff_op (hg : ContDiff ℝ ∞ g) (hgΩ : tsupport g ⊆ Ω) : ContDiff ℝ ∞ (d.op g) := by
  have hgc := d.hasCompactSupport_of_tsupport_subset hgΩ
  exact ContDiff.sum fun k _ ↦ contDiff_bogOp (d.φ_smooth k) (d.φ_compact k)
    (d.smoothCpt_part hg hgc k).1 (d.smoothCpt_part hg hgc k).2

/-- The field `d.op g` has compact support inside `Ω`. -/
theorem tsupport_op_subset (hg : ContDiff ℝ ∞ g) (hgΩ : tsupport g ⊆ Ω) :
    HasCompactSupport (d.op g) ∧ tsupport (d.op g) ⊆ Ω := by
  have hgc := d.hasCompactSupport_of_tsupport_subset hgΩ
  have hk (k : ℕ) (hk : k ∈ Finset.range d.N) :=
    tsupport_bogOp_subset (d.φ_compact k) (d.smoothCpt_part hg hgc k).2
      (d.D_star k (Finset.mem_range.1 hk)) (d.tsupport_part_subset hgΩ (Finset.mem_range.1 hk))
  have hK : IsCompact (⋃ k ∈ Finset.range d.N, tsupport (bogOp (d.φ k) (d.part g k))) :=
    (Finset.range d.N).isCompact_biUnion fun k hk' ↦ (hk k hk').1.isCompact
  have hsupp : Function.support (d.op g) ⊆
      ⋃ k ∈ Finset.range d.N, tsupport (bogOp (d.φ k) (d.part g k)) := fun x hx ↦ by
    obtain ⟨k, hk', hk0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact mem_iUnion₂.2 ⟨k, hk', subset_tsupport _ hk0⟩
  refine ⟨HasCompactSupport.of_support_subset_isCompact hK hsupp,
    (closure_minimal hsupp hK.isClosed).trans (iUnion₂_subset fun k hk' ↦ ?_)⟩
  exact (hk k hk').2.trans (d.D_subset k (Finset.mem_range.1 hk'))

/-- The divergence of `d.op g` is `g`, for `g` of mean zero. -/
theorem divergence_op (hg : ContDiff ℝ ∞ g) (hgΩ : tsupport g ⊆ Ω) (hg0 : ∫ x, g x = 0)
    (x : En n) : PDE.divergence (d.op g) x = g x := by
  have hgc := d.hasCompactSupport_of_tsupport_subset hgΩ
  have hsm (k : ℕ) := contDiff_bogOp (d.φ_smooth k) (d.φ_compact k)
    (d.smoothCpt_part hg hgc k).1 (d.smoothCpt_part hg hgc k).2
  change PDE.divergence (fun y ↦ ∑ k ∈ Finset.range d.N, bogOp (d.φ k) (d.part g k) y) x = g x
  rw [divergence_finsetSum _ _ fun k _ ↦ (hsm k).differentiable (by simp) x,
    ← d.sum_part hg.continuous hgΩ hg0 x]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [divergence_bogOp (d.φ_smooth k) (d.φ_compact k) (d.smoothCpt_part hg hgc k).1
    (d.smoothCpt_part hg hgc k).2, d.φ_integral k (Finset.mem_range.1 hk),
    d.integral_part hg.continuous hgc k]
  ring

/-- The `L¹` norm of a function that lives in `Ω` is at most a constant times its `L^q` norm. -/
theorem eLpNorm_one_le (hg : Continuous g) (hgΩ : tsupport g ⊆ Ω) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm g 1 volume ≤ eLpNorm g q volume *
      volume (closedBall (0 : En n) d.radius) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) := by
  have hsupp : Function.support g ⊆ closedBall (0 : En n) d.radius :=
    (subset_tsupport g).trans (hgΩ.trans d.subset_closedBall)
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (closedBall (0 : En n)
    d.radius)) hq hg.aestronglyMeasurable
  rwa [eLpNorm_restrict_eq_of_support_subset hg.aestronglyMeasurable hsupp,
    eLpNorm_restrict_eq_of_support_subset hg.aestronglyMeasurable hsupp,
    Measure.restrict_apply_univ] at h

/-- The `L^q` norm of a part is at most a constant times the `L^q` norm of `g`. -/
theorem exists_eLpNorm_part_le (q : ℝ≥0∞) (hq : 1 ≤ q) (k : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : En n → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ Ω →
      eLpNorm (d.part g k) q volume ≤ C * eLpNorm g q volume := by
  set V : ℝ≥0∞ :=
    volume (closedBall (0 : En n) d.radius) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) with hV
  have hVtop : V ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg ?_ measure_closedBall_lt_top.ne
    have : 1 / q.toReal ≤ 1 := by
      rcases eq_or_ne q ⊤ with rfl | hqtop
      · simp
      · rw [div_le_one (ENNReal.toReal_pos (one_pos.trans_le hq).ne' hqtop)]
        exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hqtop |>.2 hq).trans_eq' (by simp)
    simpa using this
  have hθ (j : ℕ) : eLpNorm (d.θ j) q volume ≠ ⊤ :=
    ((d.θ_smooth j).continuous.memLp_of_hasCompactSupport (d.θ_compact j)).eLpNorm_ne_top
  refine ⟨1 + (k + 1 : ℕ) * V * eLpNorm (d.θ k) q volume +
      (k : ℕ) * V * eLpNorm (d.θ (k - 1)) q volume, ?_, fun g hg hgΩ ↦ ?_⟩
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hVtop) (hθ k)⟩,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hVtop) (hθ (k - 1))⟩
  have hgc := d.hasCompactSupport_of_tsupport_subset hgΩ
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
  -- the collected masses are bounded by the `L^q` norm of `g`
  have hmass (j : ℕ) : ‖chainMass volume d.χ g j‖ₑ ≤ (j : ℕ) * V * eLpNorm g q volume := by
    have h1 : ‖chainMass volume d.χ g j‖ₑ ≤ ENNReal.ofReal (j * ∫ x, |g x|) := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (abs_chainMass_le d.χ_abs_le hgi j)
    have h2 : ENNReal.ofReal (∫ x, |g x|) = eLpNorm g 1 volume := by
      rw [eLpNorm_one_eq_lintegral_eNorm hgi.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hgi]
      simp only [Real.norm_eq_abs]
    calc ‖chainMass volume d.χ g j‖ₑ ≤ ENNReal.ofReal (j * ∫ x, |g x|) := h1
      _ = (j : ℕ) * eLpNorm g 1 volume := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg j), h2, ENNReal.ofReal_natCast]
      _ ≤ (j : ℕ) * (eLpNorm g q volume * V) :=
        mul_le_mul' le_rfl (d.eLpNorm_one_le hg.continuous hgΩ hq)
      _ = (j : ℕ) * V * eLpNorm g q volume := by ring
  -- the three terms of the part
  have hmeas1 : AEStronglyMeasurable (fun x ↦ d.χ k x * g x) volume :=
    ((d.χ_smooth k).continuous.mul hg.continuous).aestronglyMeasurable
  have ha : eLpNorm (fun x ↦ d.χ k x * g x) q volume ≤ eLpNorm g q volume :=
    eLpNorm_mono hmeas1 fun x ↦ by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (d.χ_abs_le k x)
  have hb (m : ℝ) (j : ℕ) : eLpNorm (fun x ↦ m * d.θ j x) q volume =
      ‖m‖ₑ * eLpNorm (d.θ j) q volume := eLpNorm_const_smul m (d.θ j) q volume
  have hsplit : d.part g k = ((fun x ↦ d.χ k x * g x) -
      fun x ↦ chainMass volume d.χ g (k + 1) * d.θ k x) +
      fun x ↦ chainMass volume d.χ g k * d.θ (k - 1) x := rfl
  calc eLpNorm (d.part g k) q volume
      ≤ eLpNorm (fun x ↦ d.χ k x * g x) q volume +
          eLpNorm (fun x ↦ chainMass volume d.χ g (k + 1) * d.θ k x) q volume +
          eLpNorm (fun x ↦ chainMass volume d.χ g k * d.θ (k - 1) x) q volume := by
        rw [hsplit]
        exact (eLpNorm_add_le hq).trans (add_le_add (eLpNorm_sub_le hq) le_rfl)
    _ ≤ eLpNorm g q volume + (k + 1 : ℕ) * V * eLpNorm g q volume * eLpNorm (d.θ k) q volume +
          (k : ℕ) * V * eLpNorm g q volume * eLpNorm (d.θ (k - 1)) q volume := by
        rw [hb, hb]
        exact add_le_add (add_le_add ha (mul_le_mul' (hmass (k + 1)) le_rfl))
          (mul_le_mul' (hmass k) le_rfl)
    _ = _ := by ring

/-- **The `L^q` bound of the chain operator.** For every `1 ≤ q ≤ ∞` there is a constant `C` with
`‖d.op g‖_q ≤ C ‖g‖_q` for all smooth `g` that live in `Ω`. Mean zero is not used. -/
theorem exists_eLpNorm_op_le (q : ℝ≥0∞) (hq : 1 ≤ q) :
    ∃ C : ℝ≥0, ∀ g : En n → ℝ, ContDiff ℝ ∞ g → tsupport g ⊆ Ω →
      eLpNorm (d.op g) q volume ≤ C * eLpNorm g q volume := by
  choose A hA0 hA using fun k ↦ eLpNorm_bogOp_le (d.φ_smooth k) (d.φ_compact k) d.radius q hq
  choose P hPtop hP using fun k ↦ d.exists_eLpNorm_part_le q hq k
  have hCtop : ∑ k ∈ Finset.range d.N, ENNReal.ofReal (A k) * P k ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun k _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hPtop k)
  refine ⟨(∑ k ∈ Finset.range d.N, ENNReal.ofReal (A k) * P k).toNNReal, fun g hg hgΩ ↦ ?_⟩
  have hgc := d.hasCompactSupport_of_tsupport_subset hgΩ
  rw [ENNReal.coe_toNNReal hCtop, Finset.sum_mul]
  have hop : d.op g = ∑ k ∈ Finset.range d.N, bogOp (d.φ k) (d.part g k) := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [hop]
  refine (eLpNorm_sum_le hq).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hpartΩ : tsupport (d.part g k) ⊆ closedBall 0 d.radius :=
    ((d.tsupport_part_subset hgΩ (Finset.mem_range.1 hk)).trans
      (d.D_subset k (Finset.mem_range.1 hk))).trans d.subset_closedBall
  calc eLpNorm (bogOp (d.φ k) (d.part g k)) q volume
      ≤ ENNReal.ofReal (A k) * eLpNorm (d.part g k) q volume :=
        hA k (d.part g k) (d.smoothCpt_part hg hgc k) hpartΩ
    _ ≤ ENNReal.ofReal (A k) * (P k * eLpNorm g q volume) :=
        mul_le_mul' le_rfl (hP k g hg hgΩ)
    _ = ENNReal.ofReal (A k) * P k * eLpNorm g q volume := (mul_assoc _ _ _).symm

/-! ## Dilations -/

/-- The chain operator carried to the dilated set `R • Ω`:
`(d.scaled R g)(x) = R (d.op (g (R ·)))(x / R)`. -/
def scaled (R : ℝ) (g : En n → ℝ) (x : En n) : En n :=
  R • d.op (fun y ↦ g (R • y)) (R⁻¹ • x)

variable {R : ℝ}

/-- The support of a dilated function, in terms of the support of the function. -/
theorem tsupport_comp_smul_subset (hR : 0 < R)
    (hgΩ : tsupport g ⊆ (fun x : En n ↦ R⁻¹ • x) ⁻¹' Ω) :
    tsupport (fun y ↦ g (R • y)) ⊆ Ω := fun y hy ↦ by
  have h1 : R • y ∈ tsupport g := tsupport_comp_subset_preimage g (f := fun y : En n ↦ R • y)
    (continuous_const_smul R) hy
  have h2 : R⁻¹ • R • y ∈ Ω := hgΩ h1
  rwa [smul_smul, inv_mul_cancel₀ hR.ne', one_smul] at h2

/-- The dilated field is smooth. -/
theorem contDiff_scaled (hR : 0 < R) (hg : ContDiff ℝ ∞ g)
    (hgΩ : tsupport g ⊆ (fun x : En n ↦ R⁻¹ • x) ⁻¹' Ω) : ContDiff ℝ ∞ (d.scaled R g) := by
  have hg' : ContDiff ℝ ∞ (fun y ↦ g (R • y)) := hg.comp (contDiff_const_smul R)
  have h : ContDiff ℝ ∞ (fun x : En n ↦ d.op (fun y ↦ g (R • y)) (R⁻¹ • x)) :=
    (d.contDiff_op hg' (tsupport_comp_smul_subset hR hgΩ)).comp (contDiff_const_smul R⁻¹)
  exact h.const_smul R

/-- The dilated field has compact support inside the dilated set. -/
theorem tsupport_scaled_subset (hR : 0 < R) (hg : ContDiff ℝ ∞ g)
    (hgΩ : tsupport g ⊆ (fun x : En n ↦ R⁻¹ • x) ⁻¹' Ω) :
    HasCompactSupport (d.scaled R g) ∧
      tsupport (d.scaled R g) ⊆ (fun x : En n ↦ R⁻¹ • x) ⁻¹' Ω := by
  have hg' : ContDiff ℝ ∞ (fun y ↦ g (R • y)) := hg.comp (contDiff_const_smul R)
  obtain ⟨hc, hsub⟩ := d.tsupport_op_subset hg' (tsupport_comp_smul_subset hR hgΩ)
  have hc' : HasCompactSupport (fun x : En n ↦ d.op (fun y ↦ g (R • y)) (R⁻¹ • x)) :=
    hc.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne'))
  have hsm : tsupport (d.scaled R g) ⊆
      tsupport (fun x : En n ↦ d.op (fun y ↦ g (R • y)) (R⁻¹ • x)) :=
    tsupport_smul_subset_right (fun _ : En n ↦ R) _
  refine ⟨hc'.of_isClosed_subset (isClosed_tsupport _) hsm, fun x hx ↦ hsub ?_⟩
  exact tsupport_comp_subset_preimage _ (f := fun x : En n ↦ R⁻¹ • x)
    (continuous_const_smul R⁻¹) (hsm hx)

/-- The divergence of the dilated field is `g`, for `g` of mean zero. -/
theorem divergence_scaled (hR : 0 < R) (hg : ContDiff ℝ ∞ g)
    (hgΩ : tsupport g ⊆ (fun x : En n ↦ R⁻¹ • x) ⁻¹' Ω) (hg0 : ∫ x, g x = 0) (x : En n) :
    PDE.divergence (d.scaled R g) x = g x := by
  have hgΩ' := tsupport_comp_smul_subset hR hgΩ
  have hg' : ContDiff ℝ ∞ (fun y ↦ g (R • y)) := hg.comp (contDiff_const_smul R)
  have hg0' : ∫ y, g (R • y) = 0 := by
    rw [Measure.integral_comp_smul volume g R, hg0, smul_zero]
  have hop := d.contDiff_op hg' hgΩ'
  have hF : DifferentiableAt ℝ (fun x : En n ↦ d.op (fun y ↦ g (R • y)) (R⁻¹ • x)) x :=
    ((hop.comp (contDiff_const_smul R⁻¹)).differentiable (by simp)) x
  change PDE.divergence (fun x ↦ R • d.op (fun y ↦ g (R • y)) (R⁻¹ • x)) x = g x
  rw [PDE.divergence_const_smul, divergence_eq_divE hF]
  have hfd : fderiv ℝ (fun x : En n ↦ d.op (fun y ↦ g (R • y)) (R⁻¹ • x)) x =
      R⁻¹ • fderiv ℝ (d.op (fun y ↦ g (R • y))) (R⁻¹ • x) := by
    have h := (hop.differentiable (by simp) (R⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul R⁻¹)
    refine h.fderiv.trans ?_
    ext v
    simp
  have hdiv := d.divergence_op hg' hgΩ' hg0' (R⁻¹ • x)
  rw [divergence_eq_divE (hop.differentiable (by simp) (R⁻¹ • x))] at hdiv
  simp only [divE, hfd, FunLike.coe_smul, Pi.smul_apply, PiLp.smul_apply,
    smul_eq_mul, ← Finset.mul_sum] at hdiv ⊢
  rw [hdiv, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, ← mul_assoc, mul_inv_cancel₀ hR.ne',
    one_mul]

/-- **The `L^q` bound of the dilated operator**, with the factor `R` of the scaling: for every
`1 ≤ q ≤ ∞` there is `C`, independent of `R`, with `‖d.scaled R g‖_q ≤ C R ‖g‖_q` for all
`R > 0` and all smooth `g` that live in the dilated set. -/
theorem exists_eLpNorm_scaled_le (q : ℝ≥0∞) (hq : 1 ≤ q) :
    ∃ C : ℝ≥0, ∀ R : ℝ, 0 < R → ∀ g : En n → ℝ, ContDiff ℝ ∞ g →
      tsupport g ⊆ (fun x : En n ↦ R⁻¹ • x) ⁻¹' Ω →
        eLpNorm (d.scaled R g) q volume ≤ C * ENNReal.ofReal R * eLpNorm g q volume := by
  obtain ⟨C, hC⟩ := d.exists_eLpNorm_op_le q hq
  refine ⟨C, fun R hR g hg hgΩ ↦ ?_⟩
  have hg' : ContDiff ℝ ∞ (fun y ↦ g (R • y)) := hg.comp (contDiff_const_smul R)
  have hop := d.contDiff_op hg' (tsupport_comp_smul_subset hR hgΩ)
  have h1 : eLpNorm (d.scaled R g) q volume = ‖R‖ₑ * (dilationFactor (En n) R⁻¹ q *
      eLpNorm (d.op (fun y ↦ g (R • y))) q volume) := by
    rw [← eLpNorm_comp_smul hop.continuous.aestronglyMeasurable (inv_ne_zero hR.ne') q]
    exact eLpNorm_const_smul R _ q volume
  have h2 : eLpNorm (fun y ↦ g (R • y)) q volume = dilationFactor (En n) R q *
      eLpNorm g q volume :=
    eLpNorm_comp_smul hg.continuous.aestronglyMeasurable hR.ne' q
  have h3 : dilationFactor (En n) R⁻¹ q * dilationFactor (En n) R q = 1 := by
    simp only [dilationFactor, inv_pow, inv_inv]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.ofReal_mul (abs_nonneg _),
      ← abs_mul, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), abs_one, ENNReal.ofReal_one,
      ENNReal.one_rpow]
  calc eLpNorm (d.scaled R g) q volume
      ≤ ‖R‖ₑ * (dilationFactor (En n) R⁻¹ q * (C * (dilationFactor (En n) R q *
          eLpNorm g q volume))) := by
        rw [h1, ← h2]
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (hC _ hg' (tsupport_comp_smul_subset hR hgΩ)))
    _ = C * ‖R‖ₑ * (dilationFactor (En n) R⁻¹ q * dilationFactor (En n) R q) *
          eLpNorm g q volume := by ring
    _ = C * ENNReal.ofReal R * eLpNorm g q volume := by
        rw [h3, mul_one, Real.eNorm_eq_ofReal hR.le]

end BogovskiiChain

end BoussinesqBlowup.Lit.CalderonZygmund
