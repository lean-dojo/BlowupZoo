/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/FourierHolderTail.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Fourier.CutoffBounds

/-!
# The tail of the frequency cutoff in the norms `C^{s,1/2}`

The norm `C^{m,1/2}` on `ℝ³` adds, for `j ≤ m`, the supremum and the half-Hölder seminorm of `Dʲf`.
`TorusEuler.spatialHolderHalfNorm_cutoffTail` bounds the cutoff tail in it: for `s ≤ M` and the lift
`f` of class `C^{M,1/2}` of a continuous field on the torus,
`‖f - S_Λ f‖_{C^{s,1/2}} ≤ C_M Λ^{s-M} ‖f‖_{C^{M,1/2}}`. Here `Λ > 0`, the values are in a complex
Banach space, and `ψ` is smooth, supported in `|ξ| ≤ 2` and one on the unit ball. About fifty
modules use `TorusEuler.spatialHolderHalfNorm`, and `Euler.Torus.Fourier.TruncatedParentResidual`
applies the tail bound.

## Motivation

How small is `f - S_Λ f` when `f` has more derivatives than the norm in which the difference is
measured? This is the tail estimate (B.2) of Lemma B.1 of the paper,
`‖(Id - S_Λ) f‖_{C^{s,1/2}} ≤ C_M Λ^{s-M} ‖f‖_{C^{M,1/2}}` for integers `0 ≤ s ≤ M`. This module
defines the norms `C^{m,1/2}` of the library on the Euclidean lift of the unit torus and proves
(B.2) there. Proposition 5.11 of the paper uses (B.2) at the order of the depth `P` of the
expansion: it bounds the difference `v_Λ = S_Λ V - V` and the new residual by a multiple of
`Λ^{2-P}`.

## The idea

A field is of class `C^{m,1/2}` when it has `m` continuous derivatives and each derivative up to the
order `m` is bounded and has bounded Hölder quotients of exponent one half. The norm is the sum over
the orders of the supremum and of the Hölder seminorm. The cutoff commutes with derivatives. So a
derivative of order `j ≤ s` of the tail `f - S_Λ f` is the tail of `Dʲf`, and `Dʲf` has `k = M - s`
further derivatives in `C^{0,1/2}`. If `k = 0`, the tail is at most `1 + ‖K‖_{L¹}` times the norm,
because the convolution with the kernel is bounded on bounded fields and on their increments. If
`k ≥ 1`, the moments of positive order of the kernel vanish, and the Taylor tail gives the factor
`Λ^{-k}` with the absolute moment of order `k` of the kernel as the constant. Summing over `j ≤ s`
gives (B.2) with an explicit constant.

## Main results

* **definition** `TorusEuler.SpatialHolderHalf`: the class `C^{m,1/2}` of fields on `ℝ³` with values
  in a real normed space: `m` times continuously differentiable, each derivative of order `j ≤ m`
  bounded and with bounded Hölder quotients of exponent one half.
* **definition** `TorusEuler.spatialHolderHalfNorm`: the norm of `C^{m,1/2}`, the sum over `j ≤ m`
  of `TorusEuler.spatialSupNorm` and `TorusEuler.spatialHolderHalfSeminorm` of the `j`-th
  derivative, with operator norms.
* **lemma** `TorusEuler.norm_increment_le_spatialHolderHalfSeminorm`: for every field with bounded
  Hölder quotients, `|f(x + v) - f(x)| ≤ [f]_{1/2} |v|^{1/2}` for all `x` and `v`.
* **definition** `TorusEuler.cutoffHolderTailUniformConstant`: the constant
  `C_M = (M + 1)(1 + Σ_{k ≤ M} ∫ |y|ᵏ |K(y)| dy)` of the tail estimate.
* **lemma** `TorusEuler.spatialHolderHalfNorm_cutoffTail`: the estimate (B.2). For a smooth symbol
  with `ψ = 1` on the unit ball and `ψ = 0` outside the ball of radius two, `Λ > 0`, integers
  `s ≤ M`, and a continuous field `g` on the torus with values in a complex Banach space whose lift
  `f` is of class `C^{M,1/2}`: the lift of `g - S_Λ g` is of class `C^{s,1/2}`, with norm at most
  `C_M Λ^{s-M} ‖f‖_{C^{M,1/2}}`.

## Relations

The module uses the Taylor tails `norm_sub_liftConvolution_scaledCutoffSchwartzKernel_le` and
`norm_sub_liftConvolution_scaledCutoffSchwartzKernel_increment_le` of
`Euler.Torus.Fourier.KernelMoments`, the bounds `norm_liftConvolution_le` and
`norm_liftConvolution_increment_le` of `Euler.Torus.Fourier.Convolution`, and
`liftConvolution_cutoffSchwartzKernel` and
`iteratedFDeriv_liftConvolution_eq_liftConvolution_iteratedFDeriv` of
`Euler.Torus.Fourier.CutoffBounds`. The class `SpatialHolderHalf` and the norm
`spatialHolderHalfNorm` are the Hölder norms of the whole library: the folders `Hierarchy`,
`Induction`, `Limit`, `Endpoint` and `Terminal` state their estimates in them.
`Euler.Torus.Fourier.PhysicalCutoffEstimates` transfers the tail estimate to real vector fields
(`TorusEuler.spatialHolderHalfNorm_realVectorCutoffTail`),
`Euler.Torus.Fourier.TruncatedParentResidual` applies it to the truncated parent, and
`Euler.Torus.Paper.AppendixB` states it as `TorusEuler.paperLemmaB1_cutoff_tail`.

## What stays open

The estimate is for fields with values in a complex Banach space and for every `Λ > 0`; the paper
assumes `Λ ≥ 1`. The constant is explicit in the absolute moments of the kernel of `ψ`, which are
finite and are not computed. The norm uses the operator norms of the full derivatives and increments
by arbitrary vectors of `ℝ³`. Its comparison with the norm by coordinate derivatives that Appendix A
of the paper uses is `TorusEuler.hasSpatialHolderWords_iff_spatialHolderHalf` in
`Euler.Torus.Paper.AppendixAFreezingHolder`.
-/

@[expose] public section

open MeasureTheory Set UnitAddTorus
open scoped ContDiff SchwartzMap

namespace TorusEuler

noncomputable section

section HolderNorm

variable {E : Type*} [NormedAddCommGroup E]

/-- The uniform norm of a bounded field on the Euclidean lift. -/
def spatialSupNorm (f : Vec3 → E) : ℝ :=
  ⨆ x : Vec3, ‖f x‖

/-- The quotient defining the spatial (1/2)-Hölder seminorm, using an increment. -/
def spatialHolderHalfQuotient (f : Vec3 → E) (p : Vec3 × Vec3) : ℝ :=
  ‖f (p.1 + p.2) - f p.1‖ / Real.sqrt ‖p.2‖

/-- The (1/2)-Hölder seminorm on the lift. Equal-point increments have quotient zero. -/
def spatialHolderHalfSeminorm (f : Vec3 → E) : ℝ :=
  ⨆ p : Vec3 × Vec3, spatialHolderHalfQuotient f p

/-- A field whose norm is bounded above is bounded at every point by its uniform norm. -/
theorem norm_le_spatialSupNorm {f : Vec3 → E} (h : BddAbove (range (fun x => ‖f x‖))) (x : Vec3) :
    ‖f x‖ ≤ spatialSupNorm f :=
  le_ciSup h x

/-- The Hölder seminorm controls increments: if the Hölder quotients of exponent one half of `f` are
bounded above, then `|f(x + v) - f(x)| ≤ [f]_{1/2} |v|^{1/2}` for all points `x` and all vectors
`v`. Every estimate of a Hölder seminorm in the library goes through this inequality, for example
the bound of the cutoff on increments. For `v = 0` both sides vanish; otherwise it is the definition
of the supremum. -/
theorem norm_increment_le_spatialHolderHalfSeminorm {f : Vec3 → E}
    (h : BddAbove (range (spatialHolderHalfQuotient f))) (x v : Vec3) :
    ‖f (x + v) - f x‖ ≤ spatialHolderHalfSeminorm f * Real.sqrt ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (div_le_iff₀ (Real.sqrt_pos_of_pos (norm_pos_iff.mpr hv))).mp (le_ciSup h (x, v))

private theorem spatialSupNorm_nonneg {f : Vec3 → E}
    (h : BddAbove (range (fun x => ‖f x‖))) : 0 ≤ spatialSupNorm f :=
  (norm_nonneg (f 0)).trans (norm_le_spatialSupNorm h 0)

private theorem spatialHolderHalfSeminorm_nonneg {f : Vec3 → E}
    (h : BddAbove (range (spatialHolderHalfQuotient f))) : 0 ≤ spatialHolderHalfSeminorm f := by
  have heq : spatialHolderHalfQuotient f (0, 0) = 0 := by simp [spatialHolderHalfQuotient]
  have hle := le_ciSup h ((0 : Vec3), (0 : Vec3))
  rw [heq] at hle
  exact hle

private theorem bddAbove_quotient_and_seminorm_le {f : Vec3 → E} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ x v, ‖f (x + v) - f x‖ ≤ D * Real.sqrt ‖v‖) :
    BddAbove (range (spatialHolderHalfQuotient f)) ∧ spatialHolderHalfSeminorm f ≤ D := by
  have hquot (p : Vec3 × Vec3) : spatialHolderHalfQuotient f p ≤ D := by
    rcases p with ⟨x, v⟩
    by_cases hv : v = 0
    · simpa [spatialHolderHalfQuotient, hv] using hD
    · exact (div_le_iff₀ (Real.sqrt_pos_of_pos (norm_pos_iff.mpr hv))).mpr (h x v)
  exact ⟨⟨D, forall_mem_range.mpr hquot⟩, ciSup_le hquot⟩

variable [NormedSpace ℝ E]

/-- Spatial (C^{m,1/2}) on the lift, with finite uniform and increment bounds for the iterated
derivatives through order (m): the field is `m` times continuously differentiable on `ℝ³`, and for
each `j ≤ m` the norm of the `j`-th derivative is bounded above and so are its Hölder quotients of
exponent one half. This is the class in which the paper measures velocities, pressures and residuals
(`C^{m,1/2}` in space), and the estimates of the library are stated for it. -/
def SpatialHolderHalf (m : ℕ) (f : Vec3 → E) : Prop :=
  ContDiff ℝ m f ∧ ∀ j ≤ m,
    BddAbove (range (fun x => ‖iteratedFDeriv ℝ j f x‖)) ∧
    BddAbove (range (spatialHolderHalfQuotient (iteratedFDeriv ℝ j f)))

/-- The spatial (C^{m,1/2}) norm using the operator norms of the iterated Fréchet derivatives: the
sum over `j ≤ m` of the supremum of the `j`-th derivative and of its Hölder seminorm of exponent one
half. The library states the cutoff tail (B.2) and the bounds of Proposition 5.11 of the paper in
this norm. -/
def spatialHolderHalfNorm (m : ℕ) (f : Vec3 → E) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (spatialSupNorm (iteratedFDeriv ℝ j f) +
    spatialHolderHalfSeminorm (iteratedFDeriv ℝ j f))

private theorem spatialHolderHalfNorm_ge_order {m : ℕ} {f : Vec3 → E}
    (hf : SpatialHolderHalf m f) {j : ℕ} (hj : j ≤ m) :
    spatialSupNorm (iteratedFDeriv ℝ j f) + spatialHolderHalfSeminorm (iteratedFDeriv ℝ j f) ≤
      spatialHolderHalfNorm m f := by
  unfold spatialHolderHalfNorm
  apply Finset.single_le_sum (f := fun j => spatialSupNorm (iteratedFDeriv ℝ j f) +
    spatialHolderHalfSeminorm (iteratedFDeriv ℝ j f)) _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  intro k hk
  obtain ⟨h0, h1⟩ := hf.2 k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  exact add_nonneg (spatialSupNorm_nonneg h0) (spatialHolderHalfSeminorm_nonneg h1)

end HolderNorm

section IteratedDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_iteratedFDeriv_iteratedFDeriv (f : Vec3 → E) (n j : ℕ) (x : Vec3) :
    ‖iteratedFDeriv ℝ n (iteratedFDeriv ℝ j f) x‖ = ‖iteratedFDeriv ℝ (j + n) f x‖ := by
  induction j generalizing n with
  | zero =>
      rw [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, zero_add]
  | succ j ih =>
      rw [iteratedFDeriv_succ_eq_comp_left]
      let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Vec3) E).symm
      have h := LinearIsometryEquiv.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := Vec3)
        (F := Vec3 →L[ℝ] (Vec3 [×j]→L[ℝ] E)) (G := Vec3 [×(j + 1)]→L[ℝ] E)
        e (fderiv ℝ (iteratedFDeriv ℝ j f)) x n
      rw [norm_iteratedFDeriv_fderiv, ih, show j + (n + 1) = j + 1 + n by omega] at h
      exact h

private theorem norm_sub_iteratedFDeriv_iteratedFDeriv {f : Vec3 → E} (n j : ℕ)
    (hf : ContDiff ℝ (j + n : ℕ) f) (x y : Vec3) :
    ‖iteratedFDeriv ℝ n (iteratedFDeriv ℝ j f) x - iteratedFDeriv ℝ n (iteratedFDeriv ℝ j f) y‖ =
      ‖iteratedFDeriv ℝ (j + n) f x - iteratedFDeriv ℝ (j + n) f y‖ := by
  let t := x - y
  have hadd : y + t = x := by dsimp [t]; abel
  have hshift : ContDiff ℝ (j + n : ℕ) (fun z => f (z + t)) := hf.comp (by fun_prop)
  have hj : (j : ℕ∞ω) ≤ (j + n : ℕ) := by exact_mod_cast Nat.le_add_right j n
  have hD : ContDiff ℝ n (iteratedFDeriv ℝ j f) := hf.iteratedFDeriv_right (by norm_cast; omega)
  have hDshift : ContDiff ℝ n (fun z => iteratedFDeriv ℝ j f (z + t)) :=
    hD.comp (by fun_prop)
  have h := norm_iteratedFDeriv_iteratedFDeriv ((fun z => f (z + t)) - f) n j y
  have hinner := iteratedFDeriv_sub (i := j) (hshift.of_le hj) (hf.of_le hj)
  have houter := iteratedFDeriv_sub (i := n) hDshift hD
  have htotal := iteratedFDeriv_sub (i := j + n) hshift hf
  rw [hinner, iteratedFDeriv_comp_add_right', houter, htotal] at h
  simpa only [Pi.sub_apply, iteratedFDeriv_comp_add_right, hadd] using h

end IteratedDerivatives

section CutoffTail

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Absolute moments of the undilated frequency cutoff kernel. -/
def cutoffKernelAbsoluteMoment (K : 𝓢(Vec3, ℂ)) (k : ℕ) : ℝ :=
  ∫ y, ‖y‖ ^ k * ‖K y‖

private theorem cutoffKernelAbsoluteMoment_nonneg (K : 𝓢(Vec3, ℂ)) (k : ℕ) :
    0 ≤ cutoffKernelAbsoluteMoment K k :=
  integral_nonneg fun y => mul_nonneg (pow_nonneg (norm_nonneg y) k) (norm_nonneg _)

/-- At positive order the tail constant is an absolute moment. At order zero it
is one plus the (L^1) operator bound. -/
def cutoffHolderTailConstant (K : 𝓢(Vec3, ℂ)) (k : ℕ) : ℝ :=
  (if k = 0 then 1 else 0) + cutoffKernelAbsoluteMoment K k

private theorem cutoffHolderTailConstant_nonneg (K : 𝓢(Vec3, ℂ)) (k : ℕ) :
    0 ≤ cutoffHolderTailConstant K k := by
  refine add_nonneg ?_ (cutoffKernelAbsoluteMoment_nonneg K k)
  split <;> norm_num

private theorem cutoffHolderTailConstant_le (K : 𝓢(Vec3, ℂ)) {M k : ℕ} (hk : k ≤ M) :
    cutoffHolderTailConstant K k ≤ 1 + ∑ i ∈ Finset.range (M + 1), cutoffKernelAbsoluteMoment K i := by
  apply add_le_add
  · split <;> norm_num
  · exact Finset.single_le_sum (fun i _ => cutoffKernelAbsoluteMoment_nonneg K i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- The supremum plus the half-Hölder seminorm of `g - K_Λ * g` is at most `C Λ⁻ᵏ` times the same
sum for `Dᵏg`. Here `K` is the kernel of a smooth symbol `ψ` supported in `|ξ| ≤ 2` with `ψ = 1` on
`|ξ| ≤ 1`, `Λ > 0`, `g` is a bounded field of class `Cᵏ` on `ℝ³` whose `k`-th derivative is bounded
with bounded Hölder quotients, and `C` is `cutoffHolderTailConstant K k`. The proof separates
`k = 0`, where `norm_liftConvolution_le` and `norm_liftConvolution_increment_le` bound the
convolution, from `k ≥ 1`, where the Taylor tails
`norm_sub_liftConvolution_scaledCutoffSchwartzKernel_le` and
`norm_sub_liftConvolution_scaledCutoffSchwartzKernel_increment_le` apply. -/
private theorem spatialHolderHalf_bounds_liftTail
    {ψ : Vec3 → ℝ} (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ)
    (hunit : ∀ ξ, ‖ξ‖ ≤ 1 → ψ ξ = 1) {Λ : ℝ} (hΛ : 0 < Λ)
    {k : ℕ} {g : Vec3 → E} (hg : ContDiff ℝ k g)
    (h0 : BddAbove (range (fun x => ‖g x‖)))
    (ht0 : BddAbove (range (fun x => ‖iteratedFDeriv ℝ k g x‖)))
    (ht1 : BddAbove (range (spatialHolderHalfQuotient (iteratedFDeriv ℝ k g)))) :
    let K := cutoffSchwartzKernel hψ hs
    let R := g - liftConvolution (scaledLiftKernel Λ K) g
    BddAbove (range (fun x => ‖R x‖)) ∧
    BddAbove (range (spatialHolderHalfQuotient R)) ∧
    spatialSupNorm R + spatialHolderHalfSeminorm R ≤
      (Λ⁻¹) ^ k * cutoffHolderTailConstant K k *
      (spatialSupNorm (iteratedFDeriv ℝ k g) + spatialHolderHalfSeminorm (iteratedFDeriv ℝ k g)) := by
  let K := cutoffSchwartzKernel hψ hs
  let KR := scaledLiftKernel Λ K
  let R := g - liftConvolution KR g
  let A := (Λ⁻¹) ^ k * cutoffHolderTailConstant K k
  let B := spatialSupNorm (iteratedFDeriv ℝ k g)
  let H := spatialHolderHalfSeminorm (iteratedFDeriv ℝ k g)
  have hA : 0 ≤ A :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hΛ.le) k) (cutoffHolderTailConstant_nonneg K k)
  have hHb : 0 ≤ H := spatialHolderHalfSeminorm_nonneg ht1
  have hpoint : (∀ x, ‖R x‖ ≤ A * B) ∧
      (∀ x v, ‖R (x + v) - R x‖ ≤ A * H * Real.sqrt ‖v‖) := by
    cases k with
    | zero =>
      have hKR : Integrable KR := integrable_scaledLiftKernel hΛ K.integrable
      -- no loss of derivatives: the convolution is bounded on bounded fields and on increments by
      -- the `L¹` norm of the kernel
      have hL1 : A = 1 + ∫ y, ‖KR y‖ := by
        rw [integral_norm_scaledLiftKernel hΛ]
        simp [A, cutoffHolderTailConstant, cutoffKernelAbsoluteMoment]
      have hbound (x : Vec3) : ‖g x‖ ≤ B := by
        simpa only [norm_iteratedFDeriv_zero] using norm_le_spatialSupNorm ht0 x
      have hinc (x v : Vec3) : ‖g (x + v) - g x‖ ≤ H * Real.sqrt ‖v‖ := by
        have h := norm_increment_le_spatialHolderHalfSeminorm ht1 x v
        change ‖iteratedFDeriv ℝ 0 g (x + v) - iteratedFDeriv ℝ 0 g x‖ ≤ H * Real.sqrt ‖v‖ at h
        rw [iteratedFDeriv_zero_eq_comp] at h
        simpa only [Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] using h
      refine ⟨fun x => ?_, fun x v => ?_⟩
      · calc
          ‖R x‖ ≤ ‖g x‖ + ‖liftConvolution KR g x‖ := norm_sub_le _ _
          _ ≤ B + (∫ y, ‖KR y‖) * B :=
            add_le_add (hbound x) (norm_liftConvolution_le hKR hbound x)
          _ = A * B := by rw [hL1]; ring
      · have heq : R (x + v) - R x = (g (x + v) - g x) -
            (liftConvolution KR g (x + v) - liftConvolution KR g x) := by
          dsimp only [R, Pi.sub_apply]
          abel
        rw [heq]
        calc
          _ ≤ ‖g (x + v) - g x‖ + ‖liftConvolution KR g (x + v) - liftConvolution KR g x‖ :=
            norm_sub_le _ _
          _ ≤ H * Real.sqrt ‖v‖ + (∫ y, ‖KR y‖) * (H * Real.sqrt ‖v‖) :=
            add_le_add (hinc x v)
              (norm_liftConvolution_increment_le hKR hg.continuous hbound x v (fun z => hinc z v))
          _ = A * H * Real.sqrt ‖v‖ := by rw [hL1]; ring
    -- loss of `n + 1` derivatives: the Taylor tail with vanishing moments gains `Λ⁻¹ ^ (n + 1)`
    | succ n =>
      refine ⟨fun x => ?_, fun x v => ?_⟩
      · have h := norm_sub_liftConvolution_scaledCutoffSchwartzKernel_le hψ hs hunit hΛ hg
          (norm_le_spatialSupNorm h0) (norm_le_spatialSupNorm ht0) x
        simpa [A, B, R, KR, K, cutoffHolderTailConstant, cutoffKernelAbsoluteMoment] using h
      · have h := norm_sub_liftConvolution_scaledCutoffSchwartzKernel_increment_le
          hψ hs hunit hΛ hg (norm_le_spatialSupNorm h0) v
          (fun z => norm_increment_le_spatialHolderHalfSeminorm ht1 z v) x
        simpa [A, H, R, KR, K, cutoffHolderTailConstant, cutoffKernelAbsoluteMoment, mul_assoc] using h
  obtain ⟨hseminormBound, hseminorm⟩ := bddAbove_quotient_and_seminorm_le (mul_nonneg hA hHb)
    hpoint.2
  have hsup : spatialSupNorm R ≤ A * B := ciSup_le hpoint.1
  refine ⟨⟨A * B, forall_mem_range.mpr hpoint.1⟩, hseminormBound, ?_⟩
  rw [mul_add]
  exact add_le_add hsup hseminorm

/-- A uniform constant for all losses of regularity in Appendix B at input order `M`:
`(M + 1)(1 + Σ_{k ≤ M} ∫ |y|ᵏ |K(y)| dy)`, where `K` is the kernel of the symbol. It is the constant
`C_M` of the tail estimate (B.2) in `spatialHolderHalfNorm_cutoffTail`. It depends only on `M` and
on the symbol, as the paper states. -/
def cutoffHolderTailUniformConstant (K : 𝓢(Vec3, ℂ)) (M : ℕ) : ℝ :=
  (M + 1 : ℝ) * (1 + ∑ k ∈ Finset.range (M + 1), cutoffKernelAbsoluteMoment K k)

/-- The tail `f - S_Λ f` is of class `C^{s,1/2}` with norm at most `C Λ⁻ᵏ ‖f‖_{C^{s+k,1/2}}`. Here
`f` of class `C^{s+k,1/2}` is the lift of a continuous field on the torus, `Λ > 0`, `ψ` is smooth,
supported in `|ξ| ≤ 2`, with `ψ = 1` on `|ξ| ≤ 1`, `C` is
`cutoffHolderTailUniformConstant K (s + k)` for the kernel `K` of `ψ`, and
`spatialHolderHalfNorm_cutoffTail` is the case `k = M - s`. The proof writes the cutoff as a
convolution by `liftConvolution_cutoffSchwartzKernel`, moves each derivative of order `j ≤ s` inside
it, applies `spatialHolderHalf_bounds_liftTail` to `Dʲf`, and sums over `j`. -/
private theorem spatialHolderHalfNorm_cutoffTail_add
    {ψ : Vec3 → ℝ} (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ)
    (hunit : ∀ ξ, ‖ξ‖ ≤ 1 → ψ ξ = 1) {Λ : ℝ} (hΛ : 0 < Λ)
    (g : C(UnitAddTorus (Fin 3), E)) (s k : ℕ)
    (hf : SpatialHolderHalf (s + k) (fun x => g (toUnitTorus x))) :
    let f : Vec3 → E := fun x => g (toUnitTorus x)
    let R : Vec3 → E := f - fun x => smoothFourierCutoff ψ Λ g (toUnitTorus x)
    SpatialHolderHalf s R ∧
      spatialHolderHalfNorm s R ≤ cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs)
        (s + k) * (Λ⁻¹) ^ k * spatialHolderHalfNorm (s + k) f := by
  let f : Vec3 → E := fun x => g (toUnitTorus x)
  let Sf : Vec3 → E := fun x => smoothFourierCutoff ψ Λ g (toUnitTorus x)
  let R := f - Sf
  let K := cutoffSchwartzKernel hψ hs
  let KR := scaledLiftKernel Λ K
  let N := spatialHolderHalfNorm (s + k) f
  let A := (Λ⁻¹) ^ k * cutoffHolderTailConstant K k
  have hΛinv : 0 ≤ (Λ⁻¹) ^ k := pow_nonneg (inv_nonneg.mpr hΛ.le) k
  have hA : 0 ≤ A := mul_nonneg hΛinv (cutoffHolderTailConstant_nonneg K k)
  have hN : 0 ≤ N := by
    obtain ⟨h0, h1⟩ := hf.2 0 (Nat.zero_le _)
    exact (add_nonneg (spatialSupNorm_nonneg h0) (spatialHolderHalfSeminorm_nonneg h1)).trans
      (spatialHolderHalfNorm_ge_order hf (Nat.zero_le _))
  have hSf : ContDiff ℝ ∞ Sf := contDiff_lift_smoothFourierCutoff ψ Λ g
  have hKR : Integrable KR := integrable_scaledLiftKernel hΛ K.integrable
  -- the cutoff of `g` is the convolution of its lift with the dilated kernel
  have hconv : liftConvolution KR f = Sf := funext (liftConvolution_cutoffSchwartzKernel hψ hs hΛ g)
  -- a derivative of order `j ≤ s` of the tail is the tail of `Dʲf`, and `Dʲf` has `k` further
  -- derivatives with Hölder bounds
  have hlevels (j : ℕ) (hj : j ≤ s) :
      BddAbove (range (fun x => ‖iteratedFDeriv ℝ j R x‖)) ∧
      BddAbove (range (spatialHolderHalfQuotient (iteratedFDeriv ℝ j R))) ∧
      spatialSupNorm (iteratedFDeriv ℝ j R) + spatialHolderHalfSeminorm (iteratedFDeriv ℝ j R)
        ≤ A * N := by
    let df := iteratedFDeriv ℝ j f
    have hjM : j ≤ s + k := by omega
    have hjk : j + k ≤ s + k := by omega
    have hdf : ContDiff ℝ k df := hf.1.iteratedFDeriv_right (by
      norm_cast
      omega)
    have hdf0 := (hf.2 j hjM).1
    have hsup : (fun x => ‖iteratedFDeriv ℝ k df x‖) =
        (fun x => ‖iteratedFDeriv ℝ (j + k) f x‖) :=
      funext (norm_iteratedFDeriv_iteratedFDeriv f k j)
    have hquot : spatialHolderHalfQuotient (iteratedFDeriv ℝ k df) =
        spatialHolderHalfQuotient (iteratedFDeriv ℝ (j + k) f) := by
      funext p
      unfold spatialHolderHalfQuotient
      rw [norm_sub_iteratedFDeriv_iteratedFDeriv k j (hf.1.of_le (by exact_mod_cast hjk))]
    have hnorm : spatialSupNorm (iteratedFDeriv ℝ k df) +
        spatialHolderHalfSeminorm (iteratedFDeriv ℝ k df) ≤ N := by
      unfold spatialSupNorm spatialHolderHalfSeminorm
      rw [hsup, hquot]
      exact spatialHolderHalfNorm_ge_order hf hjk
    have htail := spatialHolderHalf_bounds_liftTail hψ hs hunit hΛ hdf hdf0
      (hsup.symm ▸ (hf.2 _ hjk).1) (hquot.symm ▸ (hf.2 _ hjk).2)
    have hderiv : iteratedFDeriv ℝ j R = df - liftConvolution KR df := by
      change iteratedFDeriv ℝ j (f - Sf) = _
      rw [iteratedFDeriv_sub (hf.1.of_le (by exact_mod_cast hjM)) (hSf.of_le (by simp)), ← hconv]
      rw [iteratedFDeriv_liftConvolution_eq_liftConvolution_iteratedFDeriv hKR
        (hf.1.of_le (by exact_mod_cast hjM)) (fun n => spatialSupNorm (iteratedFDeriv ℝ n f))
        (fun n hn => norm_le_spatialSupNorm (hf.2 n (hn.trans hjM)).1)]
    rw [hderiv]
    exact ⟨htail.1, htail.2.1, htail.2.2.trans (mul_le_mul_of_nonneg_left hnorm hA)⟩
  refine ⟨⟨(hf.1.of_le ?_).sub (hSf.of_le (by simp)), fun j hj => ⟨(hlevels j hj).1,
    (hlevels j hj).2.1⟩⟩, ?_⟩
  · exact_mod_cast Nat.le_add_right s k
  change spatialHolderHalfNorm s R ≤ cutoffHolderTailUniformConstant K (s + k) * (Λ⁻¹) ^ k * N
  -- sum the `s + 1` orders, then bound the constants by the uniform constant
  have hsum : spatialHolderHalfNorm s R ≤ (s + 1 : ℝ) * (A * N) := by
    unfold spatialHolderHalfNorm
    calc
      _ ≤ ∑ _ ∈ Finset.range (s + 1), A * N :=
        Finset.sum_le_sum fun j hj => (hlevels j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).2.2
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hC := cutoffHolderTailConstant_le K (M := s + k) (Nat.le_add_left k s)
  have hspan : (s + 1 : ℝ) ≤ (s + k : ℕ) + 1 := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsum_nonneg : 0 ≤ 1 + ∑ i ∈ Finset.range (s + k + 1), cutoffKernelAbsoluteMoment K i :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => cutoffKernelAbsoluteMoment_nonneg K i)
  refine hsum.trans ?_
  unfold cutoffHolderTailUniformConstant
  dsimp only [A]
  calc
    _ = ((s + 1 : ℝ) * cutoffHolderTailConstant K k) * (Λ⁻¹) ^ k * N := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul hspan hC (cutoffHolderTailConstant_nonneg K k) (by positivity)) hΛinv) hN

/-- Appendix B.1's tail estimate for (0 \le s \le M), in spatial (C^{s,1/2}) norms on periodic
lifts. The constant depends only on the input order and the fixed cutoff symbol. Let `ψ` be smooth
with `ψ = 1` on the unit ball and `ψ = 0` outside the ball of radius two, let `Λ > 0` and `s ≤ M`,
and let `g` be a continuous field on the torus with values in a complex Banach space whose lift `f`
is of class `C^{M,1/2}`. Then the lift of `g - S_Λ g` is of class `C^{s,1/2}` and its norm is at
most `cutoffHolderTailUniformConstant K M * Λ^{s-M} * ‖f‖_{C^{M,1/2}}`. This is (B.2) of the paper.
Proposition 5.11 uses it for the difference between the approximate solution and its truncation. The
proof applies, to each derivative of order at most `s`, the bound without loss when `M = s` and the
Taylor tail with vanishing moments when `M > s`. -/
theorem spatialHolderHalfNorm_cutoffTail
    {ψ : Vec3 → ℝ} (hψ : ∀ ξ, 2 < ‖ξ‖ → ψ ξ = 0) (hs : ContDiff ℝ ∞ ψ)
    (hunit : ∀ ξ, ‖ξ‖ ≤ 1 → ψ ξ = 1) {Λ : ℝ} (hΛ : 0 < Λ)
    (g : C(UnitAddTorus (Fin 3), E)) {M s : ℕ} (hsM : s ≤ M)
    (hf : SpatialHolderHalf M (fun x => g (toUnitTorus x))) :
    let f : Vec3 → E := fun x => g (toUnitTorus x)
    let R : Vec3 → E := f - fun x => smoothFourierCutoff ψ Λ g (toUnitTorus x)
    SpatialHolderHalf s R ∧
      spatialHolderHalfNorm s R ≤ cutoffHolderTailUniformConstant (cutoffSchwartzKernel hψ hs) M *
        Λ ^ ((s : ℤ) - M) * spatialHolderHalfNorm M f := by
  let k := M - s
  have hM : s + k = M := by omega
  have hpow : ((s : ℤ) - M) = -(k : ℤ) := by omega
  have h := spatialHolderHalfNorm_cutoffTail_add hψ hs hunit hΛ g s k (hM.symm ▸ hf)
  rw [hpow, zpow_neg, zpow_natCast, ← inv_pow]
  simpa only [hM] using h

end CutoffTail

end

end TorusEuler
