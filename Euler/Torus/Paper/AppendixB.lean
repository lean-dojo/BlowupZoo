/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperAppendixB.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Fourier.PeriodicLerayHolderLift
public import Euler.Torus.Fourier.PhysicalCutoffEstimates
public import Euler.Torus.Fourier.TruncatedParentAdmissibility
public import Euler.Torus.Fourier.TruncationFourierCommutation

/-!
# Lemma B.1: the frequency cutoff `S_Λ`, the Bernstein inequality and the tail estimate

## Motivation

Lemma B.1 of the paper (Appendix B) lists what the proof needs of the smooth frequency cutoff
`S_Λ`, which multiplies the Fourier mode `e^{2πi ξ·x}` by `ψ(ξ/Λ)`: it commutes with
derivatives, preserves parity and divergence-freeness, has frequencies at most `2Λ`, and is
bounded on `L^∞` and on `C^{0,1/2}` in terms of `ψ` alone; fields with frequencies at most `4Λ`
satisfy the Bernstein inequality (B.1); and `Id - S_Λ` gains `Λ^(s - M)` from `C^{M,1/2}` to
`C^{s,1/2}`, which is (B.2). Proposition 5.11 takes `S_Λ V` as the next parent, (B.1) bounds
all derivatives of a parent and of its residual in Proposition 5.1 and in Theorem 7.1, and
(B.2) controls the error of the truncation. Does the library prove these clauses? This module
states them for continuous fields on the torus with values in a complex Banach space, and
states the clauses about parity, divergence and support for real velocities as well. Neither
main theorem uses this module.

## The idea

Let `K` be the inverse Fourier transform of `ψ`, a Schwartz function, and
`K_Λ(y) = Λ³ K(Λy)`. Then `S_Λ f` is the convolution of the periodic extension of `f` with
`K_Λ`, and `K_Λ` has the same `L¹` norm as `K`. Convolution with an integrable kernel commutes
with derivatives and is bounded on suprema and on increments by the `L¹` norm of the kernel;
this gives the first clauses. A field with frequencies at most `4Λ` equals its own cutoff at
`4Λ`, so its derivatives can be put on the kernel, and each derivative of `K_{4Λ}` costs a
factor `4Λ` in `L¹`; this is (B.1). For (B.2), the kernel has integral one and all its moments
of positive order vanish, because `ψ` is constant near zero. So in `f - S_Λ f` only the
Taylor remainder of `f(x - y)` of order `M - s` at `y = 0` survives, and its integral against
`|K_Λ(y)|` carries the factor `Λ^(s - M)`.

## Main results

Here `ψ` is smooth and vanishes outside the ball of radius two, `K` is its kernel, and `f` is
the periodic function on `ℝ³` of a continuous field on the torus.

* **lemma** `TorusEuler.paperLemmaB1_cutoff_sup`: `sup|S_Λ f| ≤ (∫|K|) sup|f|` for `Λ > 0`.
* **lemma** `TorusEuler.paperLemmaB1_cutoff_holder`: for `f` of class `C^{0,1/2}` and `Λ > 0`,
  `S_Λ f` is of that class and `‖S_Λ f‖ ≤ (∫|K|) ‖f‖` in the `C^{0,1/2}` norm.
* **lemma** `TorusEuler.paperLemmaB1_cutoff_derivative` and
  `TorusEuler.paperLemmaB1_cutoff_commutes_contDiff`: the derivative of order `m` of `S_Λ f` is
  the convolution of `K_Λ` with the derivative of order `m` of `f`, for `f` of class `C^{m,1/2}`
  and for `f` of class `C^m`.
* **lemma** `TorusEuler.paperLemmaB1_cutoff_support_parity`: for an even `ψ`, the Fourier
  coefficients of `S_Λ f` vanish outside `|k| ≤ 2Λ`, and if `f(-x) = c f(x)` for a real `c`
  then `S_Λ f` has the same property.
* **lemma** `TorusEuler.paperLemmaB1_bernstein`: (B.1). If moreover `ψ = 1` on the unit ball,
  then for every `m` there is `C` such that, for all `Λ ≥ 1` and all `f` with Fourier
  coefficients zero for `|k| > 4Λ`, the sum over all lists `β` of `m` coordinate directions of
  `sup|∂_β f|` is at most `C Λ^m sup|f|`.
* **lemma** `TorusEuler.paperLemmaB1_cutoff_tail`: (B.2). Under the same hypothesis on `ψ`, for
  every `M` there is `C` such that, for all `Λ ≥ 1`, all `s ≤ M` and all `f` of class
  `C^{M,1/2}`, `‖f - S_Λ f‖ ≤ C Λ^(s - M) ‖f‖`, with the `C^{s,1/2}` norm on the left and the
  `C^{M,1/2}` norm on the right.
* **lemma** `TorusEuler.paperLemmaB1_realCutoff_parity` and
  `TorusEuler.paperLemmaB1_realCutoff_sup`: the parity clause and the supremum bound for the
  cutoff of a real velocity.
* **lemma** `TorusEuler.paperLemmaB1_realCutoff_admissible`: for an even `ψ` and a smooth real
  velocity `f`, the cutoff of `f` is odd if `f` is odd, divergence free if `f` is, and its
  Fourier coefficients vanish outside `|k| ≤ 2Λ`.

## Relations

The cutoff is `TorusEuler.smoothFourierCutoff` (`Euler.Torus.Fourier.TorusFourier`) and, for
real velocities, `TorusEuler.realVectorFourierCutoff`
(`Euler.Torus.Fourier.PhysicalCutoffEstimates`). The representation as a convolution is
`TorusEuler.liftConvolution_cutoffSchwartzKernel`, and (B.1) is
`TorusEuler.bernstein_lift_coordinate_sum_of_band` (`Euler.Torus.Fourier.CutoffBounds`). The
tail is `TorusEuler.spatialHolderHalfNorm_cutoffTail` (`Euler.Torus.Fourier.HolderTail`). The
bounds for convolutions are `TorusEuler.norm_liftConvolution_le` and
`TorusEuler.norm_liftConvolution_increment_le` (`Euler.Torus.Fourier.Convolution`). The clauses
on oddness, divergence and support of the real cutoff are
`TorusEuler.odd_lift_realVectorFourierCutoff`,
`TorusEuler.divergence_free_lift_realVectorFourierCutoff` and
`TorusEuler.mFourierCoeff_realVectorFourierCutoff_of_even`
(`Euler.Torus.Fourier.TruncatedParentAdmissibility`). `Euler.Torus.Paper.AppendixBLInfinity`
adds the bound for essential suprema, and `Euler.Torus.Paper.AppendixBBernsteinReal` the
Bernstein inequality for real fields with multi-indices.

## What stays open

`ψ` is not asked to be radial or to take values in `[0, 1]`, as it is in the paper; evenness is
asked only where parity is used. In (B.1) the sum is over ordered lists of coordinate
directions and not over multi-indices; it contains every multi-index. The constants are
integrals of the kernel and of its derivatives and moments and are not evaluated. The fields
are continuous; bounded measurable fields are treated in
`Euler.Torus.Paper.AppendixBLInfinity`.
-/

@[expose] public section

open MeasureTheory Set UnitAddTorus
open scoped ContDiff SchwartzMap

namespace TorusEuler

noncomputable section

local notation "Labels" => UnitAddTorus (Fin 3)

section ComplexCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {ψ : Vec3 → ℝ} (hsupp : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hsmooth : ContDiff ℝ ∞ ψ)
variable {Λ : ℝ} (hΛ : 0 < Λ)

local notation "K" => cutoffSchwartzKernel hsupp hsmooth

include hΛ in
/-- The cutoff is bounded on the sup norm by the scale-independent kernel mass: for `Λ > 0` and
a continuous field `g` on the torus with values in a complex Banach space,
`sup|S_Λ g| ≤ (∫|K|) sup|g|`, where `K` is the kernel of `ψ`. This is the `L^∞` bound of
Lemma B.1 for continuous fields; the constant depends only on `ψ`. The proof writes `S_Λ g` as
the convolution with `K_Λ`, whose `L¹` norm is that of `K`. -/
theorem paperLemmaB1_cutoff_sup (g : C(Labels, E)) :
    spatialSupNorm (fun x => smoothFourierCutoff ψ Λ g (toUnitTorus x)) ≤
      (∫ y, ‖(K : Vec3 → ℂ) y‖) * ‖g‖ := by
  apply ciSup_le
  intro x
  change ‖smoothFourierCutoff ψ Λ g (toUnitTorus x)‖ ≤ _
  rw [← liftConvolution_cutoffSchwartzKernel hsupp hsmooth hΛ g,
    ← integral_norm_scaledLiftKernel hΛ]
  exact norm_liftConvolution_le (integrable_scaledLiftKernel hΛ (K).integrable)
    (fun y => g.norm_coe_le_norm (toUnitTorus y)) x

include hΛ in
/-- The same kernel mass controls the full spatial half-Hölder norm: for `Λ > 0`, if the
periodic function `f` of a continuous field `g` is of class `C^{0,1/2}`, then so is `S_Λ f`, and
`‖S_Λ f‖ ≤ (∫|K|) ‖f‖` in the `C^{0,1/2}` norm. This is the bound of `S_Λ` on `C^{0,1/2}` of
Lemma B.1, which Proposition 5.11 uses for the residual of the truncated velocity. The proof
bounds the values and the increments of the convolution with `K_Λ` separately. -/
theorem paperLemmaB1_cutoff_holder (g : C(Labels, E))
    (hg : SpatialHolderHalf 0 (fun x => g (toUnitTorus x))) :
    let f := fun x => g (toUnitTorus x)
    let Sf := fun x => smoothFourierCutoff ψ Λ g (toUnitTorus x)
    SpatialHolderHalf 0 Sf ∧
      spatialHolderHalfNorm 0 Sf ≤ (∫ y, ‖(K : Vec3 → ℂ) y‖) * spatialHolderHalfNorm 0 f := by
  let f := fun x => g (toUnitTorus x)
  let S := fun x => smoothFourierCutoff ψ Λ g (toUnitTorus x)
  let C := ∫ y, ‖(K : Vec3 → ℂ) y‖
  obtain ⟨hf, hBound, hHolder⟩ := (spatialHolderHalf_zero_iff f).1 hg
  have hL : Integrable (scaledLiftKernel Λ K) := integrable_scaledLiftKernel hΛ (K).integrable
  have hrep (x : Vec3) : S x = liftConvolution (scaledLiftKernel Λ K) f x :=
    (liftConvolution_cutoffSchwartzKernel hsupp hsmooth hΛ g x).symm
  have hSup (x : Vec3) : ‖S x‖ ≤ C * spatialSupNorm f := by
    rw [hrep, show C = ∫ y, ‖(K : Vec3 → ℂ) y‖ from rfl, ← integral_norm_scaledLiftKernel hΛ]
    exact norm_liftConvolution_le hL (norm_le_spatialSupNorm hBound) x
  have hInc (x v : Vec3) : ‖S (x + v) - S x‖ ≤ C * spatialHolderHalfSeminorm f * Real.sqrt ‖v‖ := by
    rw [hrep, hrep, show C = ∫ y, ‖(K : Vec3 → ℂ) y‖ from rfl,
      ← integral_norm_scaledLiftKernel hΛ, mul_assoc]
    exact norm_liftConvolution_increment_le hL hf (norm_le_spatialSupNorm hBound)
      x v (fun z => norm_increment_le_spatialHolderHalfSeminorm hHolder z v)
  have hQ (p : Vec3 × Vec3) : spatialHolderHalfQuotient S p ≤ C * spatialHolderHalfSeminorm f := by
    rcases p with ⟨x, v⟩
    by_cases hv : v = 0
    · subst v
      have h : 0 ≤ spatialHolderHalfSeminorm f := by
        have h0 := le_ciSup hHolder ((0 : Vec3), (0 : Vec3))
        change spatialHolderHalfQuotient f ((0 : Vec3), (0 : Vec3)) ≤ spatialHolderHalfSeminorm f at h0
        rw [show spatialHolderHalfQuotient f ((0 : Vec3), (0 : Vec3)) = 0 by
          simp [spatialHolderHalfQuotient]] at h0
        exact h0
      simpa [spatialHolderHalfQuotient] using mul_nonneg (integral_nonneg fun _ => norm_nonneg _) h
    · exact (div_le_iff₀ (Real.sqrt_pos_of_pos (norm_pos_iff.mpr hv))).2 (hInc x v)
  refine ⟨(spatialHolderHalf_zero_iff S).2
    ⟨(contDiff_lift_smoothFourierCutoff ψ Λ g).continuous,
      ⟨C * spatialSupNorm f, ?_⟩, ⟨C * spatialHolderHalfSeminorm f, ?_⟩⟩, ?_⟩
  · rintro y ⟨x, hx⟩
    simpa only [hx] using hSup x
  · rintro y ⟨p, hp⟩
    rw [← hp]
    exact hQ p
  · change spatialHolderHalfNorm 0 S ≤ C * spatialHolderHalfNorm 0 f
    rw [spatialHolderHalfNorm_zero_eq, spatialHolderHalfNorm_zero_eq, mul_add]
    exact add_le_add (ciSup_le hSup) (ciSup_le hQ)

include hsupp hsmooth hΛ in
/-- The spatial derivatives commute with the actual convolution cutoff: if the periodic
function `f` of a continuous field `g` is of class `C^{m,1/2}`, then the derivative of order `m`
of `S_Λ f` is the convolution of `K_Λ` with the derivative of order `m` of `f`. This is the
clause of Lemma B.1 that `S_Λ` commutes with derivatives, in the form used for the estimates
of higher order. The proof differentiates the convolution under the integral, with the
bounded derivatives of `f` as majorants. -/
theorem paperLemmaB1_cutoff_derivative (g : C(Labels, E)) {m : ℕ}
    (hg : SpatialHolderHalf m (fun x => g (toUnitTorus x))) :
    iteratedFDeriv ℝ m (fun x => smoothFourierCutoff ψ Λ g (toUnitTorus x)) =
      liftConvolution (scaledLiftKernel Λ K) (iteratedFDeriv ℝ m (fun x => g (toUnitTorus x))) := by
  have hrep : (fun x => smoothFourierCutoff ψ Λ g (toUnitTorus x)) =
      liftConvolution (scaledLiftKernel Λ K) (fun x => g (toUnitTorus x)) :=
    funext fun x => (liftConvolution_cutoffSchwartzKernel hsupp hsmooth hΛ g x).symm
  rw [hrep]
  exact iteratedFDeriv_liftConvolution_eq_liftConvolution_iteratedFDeriv
    (integrable_scaledLiftKernel hΛ (K).integrable) hg.1
    (fun i => spatialSupNorm (iteratedFDeriv ℝ i (fun x => g (toUnitTorus x))))
    (fun i hi x => norm_le_spatialSupNorm (hg.2 i hi).1 x)

include hsupp hsmooth hΛ in
/-- The spatial cutoff commutes with all continuous derivatives, at
every finite order and with no Hölder assumption on the last derivative: the conclusion of
`paperLemmaB1_cutoff_derivative` holds when `f` is only of class `C^m`. The derivatives of a
periodic `C^m` function are bounded because they are continuous and periodic, and this
replaces the Hölder hypothesis. -/
theorem paperLemmaB1_cutoff_commutes_contDiff (g : C(Labels, E)) {m : ℕ}
    (hg : ContDiff ℝ m (fun x => g (toUnitTorus x))) :
    iteratedFDeriv ℝ m (fun x => smoothFourierCutoff ψ Λ g (toUnitTorus x)) =
      liftConvolution (scaledLiftKernel Λ K) (iteratedFDeriv ℝ m (fun x => g (toUnitTorus x))) := by
  let f := fun x => g (toUnitTorus x)
  have hRep : (fun x => smoothFourierCutoff ψ Λ g (toUnitTorus x)) =
      liftConvolution (scaledLiftKernel Λ K) f :=
    funext fun x => (liftConvolution_cutoffSchwartzKernel hsupp hsmooth hΛ g x).symm
  have hPer : SpatiallyPeriodic f := by
    intro n x
    exact congrArg g ((toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩)
  have hBounds (j : ℕ) (hj : j ≤ m) :
      BddAbove (range fun x => ‖iteratedFDeriv ℝ j f x‖) := by
    obtain ⟨M, hM⟩ := isCompact_centeredCell.exists_bound_of_continuousOn
      (hg.continuous_iteratedFDeriv (by exact_mod_cast hj)).continuousOn
    refine ⟨M, ?_⟩
    rintro _ ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := exists_sub_latticeVector_mem_centeredCell x
    have hEq : iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j f (x - latticeVector n) := by
      calc
        _ = iteratedFDeriv ℝ j f (x - latticeVector n + latticeVector n) := by rw [sub_add_cancel]
        _ = iteratedFDeriv ℝ j (fun y => f (y + latticeVector n)) (x - latticeVector n) :=
          (iteratedFDeriv_comp_add_right j (latticeVector n) (x - latticeVector n)).symm
        _ = _ := by rw [funext (hPer n)]
    exact (congrArg norm hEq).le.trans (hM _ hn)
  rw [hRep]
  exact iteratedFDeriv_liftConvolution_eq_liftConvolution_iteratedFDeriv
    (integrable_scaledLiftKernel hΛ (K).integrable) hg
    (fun j => spatialSupNorm (iteratedFDeriv ℝ j f))
    (fun j hj x => norm_le_spatialSupNorm (hBounds j hj) x)

/-- The cutoff support and both signs of spatial parity in the complex realization. Let `ψ` be
even and let `g` be a continuous field on the torus. Then the Fourier coefficients of `S_Λ g`
vanish at the integer frequencies `k` with `|k| > 2Λ`. And if `g(-x) = c g(x)` for a real number
`c` and all `x`, then `S_Λ g(-z) = c S_Λ g(z)`; with `c = 1` and `c = -1` this is the
preservation of even and odd fields. These are two clauses of Lemma B.1. The cutoff is a
finite sum of modes, so both are read off from its coefficients. -/
theorem paperLemmaB1_cutoff_support_parity (g : C(Labels, E))
    (heven : Function.Even ψ) :
    (∀ k ∉ frequencyBand (2 * Λ), mFourierCoeff (smoothFourierCutoff ψ Λ g) k = 0) ∧
      ∀ c : ℝ, (∀ x, g (-x) = c • g x) →
        ∀ z, smoothFourierCutoff ψ Λ g (-z) = c • smoothFourierCutoff ψ Λ g z := by
  exact ⟨fun k hk => mFourierCoeff_smoothFourierCutoff_eq_zero ψ Λ g
      (lt_of_not_ge fun h => hk (mem_frequencyBand _ _ |>.2 h)),
    fun c hc => smoothFourierCutoff_neg_arg heven Λ c hc⟩

include hsupp hsmooth in
/-- Bernstein's bound for the coordinate sums, with one fixed constant at each order. Let `ψ`
be smooth, zero outside the ball of radius two and one on the unit ball. For every `m` there
is a constant `C ≥ 0` such that, for every `Λ ≥ 1` and every continuous field `g` on the torus
with values in a complex Banach space whose Fourier coefficients vanish for `|k| > 4Λ`, the
sum over all lists `β` of `m` coordinate directions of `sup|∂_β g|` is at most
`C Λ^m sup|g|`. This is (B.1) of Lemma B.1; the sum over lists contains every multi-index of
order `m`. The paper uses it for all derivatives of a parent and of its residual. The
statement is `bernstein_lift_coordinate_sum_of_band`, with the constant
`4^m Σ_β ∫|∂_β K|`. -/
theorem paperLemmaB1_bernstein (hunit : ∀ ξ, ‖ξ‖ ≤ 1 → ψ ξ = 1)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ g : C(Labels, E),
      (∀ k, 4 * Λ < ‖latticeVector k‖ → mFourierCoeff g k = 0) →
      (∑ β : Fin m → Fin 3, ⨆ x : Vec3,
        ‖iteratedFDeriv ℝ m (fun z => g (toUnitTorus z)) x
          (fun i => EuclideanSpace.single (β i) 1)‖) ≤
        C * Λ ^ m * ‖g‖ := by
  refine ⟨(4 : ℝ) ^ m * ∑ β : Fin m → Fin 3, ∫ y,
    ‖iteratedFDeriv ℝ m (K : Vec3 → ℂ) y (fun i => EuclideanSpace.single (β i) 1)‖, ?_, ?_⟩
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
  · intro Λ hΛ g hband
    exact bernstein_lift_coordinate_sum_of_band hsupp hsmooth hunit (zero_lt_one.trans_le hΛ) g hband m

include hsupp hsmooth in
/-- The full range of cutoff tail orders in Lemma B.1, including equal
regularity orders and the top half-Hölder seminorm. Let `ψ` be smooth, zero outside the ball of
radius two and one on the unit ball. For every `M` there is a constant `C ≥ 0` such that, for
every `Λ ≥ 1`, every `s ≤ M` and every continuous field `g` on the torus whose periodic
function `f` is of class `C^{M,1/2}`, the difference `f - S_Λ f` is of class `C^{s,1/2}` and
`‖f - S_Λ f‖ ≤ C Λ^(s - M) ‖f‖`, with the `C^{s,1/2}` norm on the left and the `C^{M,1/2}` norm on
the right. This is (B.2) of Lemma B.1, which bounds the difference between the approximate
solution of a step and its truncation. The statement is `spatialHolderHalfNorm_cutoffTail`,
with the constant `cutoffHolderTailUniformConstant`. -/
theorem paperLemmaB1_cutoff_tail (hunit : ∀ ξ, ‖ξ‖ ≤ 1 → ψ ξ = 1) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ (g : C(Labels, E)) {s : ℕ}, s ≤ M →
      SpatialHolderHalf M (fun x => g (toUnitTorus x)) →
      let f : Vec3 → E := fun x => g (toUnitTorus x)
      let R : Vec3 → E := fun x => f x - smoothFourierCutoff ψ Λ g (toUnitTorus x)
      SpatialHolderHalf s R ∧ spatialHolderHalfNorm s R ≤ C * Λ ^ ((s : ℤ) - M) * spatialHolderHalfNorm M f := by
  refine ⟨cutoffHolderTailUniformConstant K M, ?_, ?_⟩
  · unfold cutoffHolderTailUniformConstant cutoffKernelAbsoluteMoment
    positivity
  · intro Λ hΛ g s hs hg
    exact spatialHolderHalfNorm_cutoffTail hsupp hsmooth hunit (zero_lt_one.trans_le hΛ) g hs hg

end ComplexCutoff

/-- The actual real cutoff preserves either sign of spatial parity: for an even `ψ` and a
continuous real velocity `g` on the torus with `g(-z) = c g(z)` for all `z`, the cutoff of `g`
satisfies the same identity. With `c = -1` this is the clause of Lemma B.1 that `S_Λ` preserves
odd fields. The real cutoff is the real part of the complex cutoff, so the statement follows
from `smoothFourierCutoff_neg_arg`. -/
theorem paperLemmaB1_realCutoff_parity {ψ : Vec3 → ℝ} (heven : Function.Even ψ)
    (Λ c : ℝ) (g : C(Labels, Vec3)) (hg : ∀ z, g (-z) = c • g z) :
    ∀ z, realVectorFourierCutoff ψ Λ g (-z) = c • realVectorFourierCutoff ψ Λ g z := by
  have hc (z : Labels) : endpointComplexifyContinuous g (-z) = c • endpointComplexifyContinuous g z := by
    change periodicComplexifyVector (g (-z)) = c • periodicComplexifyVector (g z)
    rw [hg, map_smul]
  intro z
  change periodicRealPartVector (smoothFourierCutoff ψ Λ (endpointComplexifyContinuous g) (-z)) =
    c • periodicRealPartVector (smoothFourierCutoff ψ Λ (endpointComplexifyContinuous g) z)
  rw [smoothFourierCutoff_neg_arg heven Λ c hc, map_smul]

/-- The cutoff on real velocities has the same supremum bound as its
complex realization: for `Λ > 0` and a continuous real velocity `g` on the torus,
`sup|S_Λ g| ≤ (∫|K|) sup|g|`, with `K` the kernel of `ψ`. It is the case of order zero of
`norm_iteratedFDeriv_realVectorFourierCutoff_le`. -/
theorem paperLemmaB1_realCutoff_sup {ψ : Vec3 → ℝ}
    (hsupp : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hsmooth : ContDiff ℝ ∞ ψ) {Λ : ℝ} (hΛ : 0 < Λ)
    (g : C(Labels, Vec3)) :
    spatialSupNorm (fun x => realVectorFourierCutoff ψ Λ g (toUnitTorus x)) ≤
      (∫ y, ‖(cutoffSchwartzKernel hsupp hsmooth : Vec3 → ℂ) y‖) * ‖g‖ := by
  apply ciSup_le
  intro x
  have h := norm_iteratedFDeriv_realVectorFourierCutoff_le hsupp hsmooth hΛ g
    (fun y => g.norm_coe_le_norm (toUnitTorus y)) (fun i : Fin 0 => Fin.elim0 i) x
  simpa only [iteratedFDeriv_zero_apply, pow_zero, one_mul] using h

/-- The physical real cutoff preserves oddness and divergence-freeness
and is supported on the exact band of radius `2Λ`. Let `ψ` be even and let `g` be a continuous
real velocity on the torus whose periodic function is smooth. Then the periodic function `u`
of the cutoff of `g` is odd if that of `g` is odd, it is divergence free if that of `g` is, and
the Fourier coefficients of the cutoff vanish at the frequencies `k` with `|k| > 2Λ`. These are
the properties that make `S_Λ V` a parent in the sense of Subsection 5.1 of the paper; they
are part of the first sentence of Lemma B.1 and of Proposition 5.11. The three clauses are
`odd_lift_realVectorFourierCutoff`, `divergence_free_lift_realVectorFourierCutoff` and
`mFourierCoeff_realVectorFourierCutoff_of_even`. -/
theorem paperLemmaB1_realCutoff_admissible {ψ : Vec3 → ℝ} (heven : Function.Even ψ)
    (Λ : ℝ) (g : C(Labels, Vec3)) (hg : ContDiff ℝ ∞ (fun x => g (toUnitTorus x))) :
    let u := fun x => realVectorFourierCutoff ψ Λ g (toUnitTorus x)
    (Function.Odd (fun x => g (toUnitTorus x)) → Function.Odd u) ∧
      ((∀ x, divergence (fun y => g (toUnitTorus y)) x = 0) → ∀ x, divergence u x = 0) ∧
      ∀ k ∉ frequencyBand (2 * Λ),
        mFourierCoeff (fun z => periodicComplexifyVector (realVectorFourierCutoff ψ Λ g z)) k = 0 := by
  exact ⟨odd_lift_realVectorFourierCutoff heven Λ g,
    divergence_free_lift_realVectorFourierCutoff heven Λ g hg, fun k hk => by
      rw [mFourierCoeff_realVectorFourierCutoff_of_even heven, ite_eq_right hk]⟩

end

end TorusEuler
