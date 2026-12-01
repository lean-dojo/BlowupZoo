/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalCoefficientTimeProduct.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.CoefficientTimeBase
public import Euler.Torus.Terminal.TimeGraphCalculus
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Products and material derivatives of fields with bounded time derivatives

Products keep bounds of the form `TerminalMixedJetBound`, by the Leibniz rule in time and then in
space, and the amplitudes multiply. `TorusEuler.TerminalMixedJetBound.bilinear`: if `f` and `g` are
smooth on the slab and satisfy the bound with the same `D` and `p` and amplitudes `A`, `A'`, then
`B(f, g)` satisfies it with `A * A'`, for every bounded bilinear `B`.
`TorusEuler.TerminalMixedJetBound.materialStep` costs one time order: `∂ₜ f + (U·∇) f` has the
amplitude `A * (1 + D ^ p * A₀)`, with `A₀` that of `U`, and
`Euler.Torus.Terminal.MaterialCoefficientBounds` iterates it.

## Motivation

The time derivatives of `M = (∇U) ∘ X` are material derivatives `(∂ₜ + U·∇)ˡ ∇U` of the gradient
of the parent, read along the flow, and such a material derivative is a finite sum of products
of time and space derivatives of `U` (Section 2 of the auxiliary note, the paragraph on the time
derivatives of the coefficients). Do products and the material derivative preserve bounds of
the form `TerminalMixedJetBound`, and what happens to the amplitude? This module proves that
they do, with an amplitude that does not depend on the number of space derivatives. It is
needed to bound the time derivatives of the coefficients of a step in the proof of the
auxiliary theorem on terminal smoothness.

## The idea

For a product `B(f, g)` the Leibniz rule is applied twice. In time, the derivative of order `i`
is a sum over `j ≤ i` with binomial coefficients, whose sum is `2ⁱ ≤ 2^q`. In space, the
derivative of order `n` is a sum over `k ≤ n`, and since both factors have the same scale `D`
and the same slope `p`, the costs `D ^ (p * k)` and `D ^ (p * (n - k))` multiply to
`D ^ (p * n)`. So the product has the same slope, the product of the two amplitudes, and a
constant that is a binomial convolution of the two sequences of constants. The material
derivative `∂ₜ f + (U·∇) f` is the sum of a time derivative, which uses one time order, and of
the product of `U` with the space derivative of `f`, whose amplitude is `A * D ^ p`. Its
amplitude is therefore `A * (1 + D ^ p * A₀)`, where `A₀` is the amplitude of `U`.

## Main results

* **definition** `TorusEuler.terminalMixedProductCost`: the constant
  `2^q * ‖B‖ * Σ_{j ≤ n} (n choose j) * C j * C' (n - j)` of a product.
* **lemma** `TorusEuler.TerminalMixedJetBound.bilinear`: if `f` and `g` are smooth on the slab
  `[a, b] × ℝ³`, `a < b`, and satisfy the bounds of time order `q` with the same `D ≥ 0` and
  slope `p`, the amplitudes `A, A' ≥ 0` and nonnegative constants `C, C'`, then `B(f, g)`
  satisfies the bound of time order `q` with the amplitude `A * A'` and the constants
  `terminalMixedProductCost q B C C'`, for every bounded bilinear map `B`.
* **lemma** `TorusEuler.TerminalMixedJetBound.materialStep`: if `f` satisfies the bound of time
  order `q + 1` with the amplitude `A` and a smooth field `U` satisfies the bound of time order
  `q` with the amplitude `A₀`, then the material derivative `∂ₜ f + (U·∇) f` satisfies the bound
  of time order `q` with the amplitude `A * (1 + D ^ p * A₀)`.

## Relations

The Leibniz rule in time is `TorusEuler.iteratedDerivWithin_bilinear`
(`Euler.Torus.Terminal.TimeGraphCalculus`), and the material derivative is
`TorusEuler.terminalMaterialStep` (`Euler.Torus.Terminal.MaterialDerivative`). The proof of
`materialStep` combines `TerminalMixedJetBound.timeDerivative`,
`TerminalMixedJetBound.spaceDerivative`, `TerminalMixedJetBound.add` and `bilinear`. The product
rule is used for the linear equations in time (`Euler.Torus.Terminal.CoefficientTimeEvolution`),
the coefficients of the mean equation (`Euler.Torus.Terminal.MeanFlowCoefficientBounds`), the
reciprocal of the squared wave vector (`Euler.Torus.Terminal.ReciprocalTimeBounds`), and the
coefficients of the transverse equation and of the relay
(`Euler.Torus.Terminal.TransverseCoefficientBounds`,
`Euler.Torus.Terminal.WaveRelayTimeCoefficients`, `Euler.Torus.Terminal.WaveRelayTimeGeometry`).
The material step is iterated in `Euler.Torus.Terminal.MaterialCoefficientBounds`.

## What stays open

The bounds for the factors are hypotheses. The two factors must have the same scale `D` and the
same slope `p`. The constants are explicit but grow with the order, and no attempt is made to
make them small.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The cost of distributing time and spatial orders over a bilinear product: the constant at
the spatial order `n` in the bound of time order `q` for `B (f, g)`, when `C` and `C'` are the
constants of `f` and `g`. The factor `2 ^ q` is the sum of the binomial coefficients of the
Leibniz rule in time, and the sum over `j` is the Leibniz rule in space. -/
def terminalMixedProductCost (q : ℕ) (B : E →L[ℝ] F →L[ℝ] G)
    (C C' : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 ^ q * ‖B‖ * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * C j * C' (n - j)

/-- The constant `terminalMixedProductCost q B C C' n` is nonnegative when the constants `C`
and `C'` are. -/
theorem terminalMixedProductCost_nonneg (q : ℕ) (B : E →L[ℝ] F →L[ℝ] G)
    {C C' : ℕ → ℝ} (hC : ∀ n, 0 ≤ C n) (hC' : ∀ n, 0 ≤ C' n) (n : ℕ) :
    0 ≤ terminalMixedProductCost q B C C' n :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC j)) (hC' (n - j)))

namespace TerminalMixedJetBound

variable {a b D A A' : ℝ} {p q : ℕ} {C C' : ℕ → ℝ} {f : ℝ → Vec3 → E} {g : ℝ → Vec3 → F}

local notation "I" => Icc a b
local notation "J" => Set.prod (Icc a b) (univ : Set Vec3)

set_option maxHeartbeats 500000 in
/-- Bilinear multiplication distributes fixed time and spatial orders over the
two factors, and the two order-independent amplitudes multiply. Let `B` be a bounded bilinear
map and let `f` and `g` be smooth on the slab `[a, b] × ℝ³`, `a < b`. If `f` satisfies
`TerminalMixedJetBound a b q p D A C` and `g` satisfies it with `A'` and `C'`, where
`D, A, A' ≥ 0` and the constants are nonnegative, then `(t, x) ↦ B (f t x) (g t x)` satisfies it
with the amplitude `A * A'` and the constants `terminalMixedProductCost q B C C'`. The slope `p`
is unchanged. This is the product rule behind every bound for a coefficient that is built from
others. The proof applies the Leibniz rule in time, then the Leibniz rule for the space
derivatives of each term, and sums the binomial coefficients. -/
theorem bilinear (B : E →L[ℝ] F →L[ℝ] G) (hab : a < b)
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hC : ∀ n, 0 ≤ C n) (hC' : ∀ n, 0 ≤ C' n)
    (hf : TerminalMixedJetBound a b q p D A C f)
    (hg : TerminalMixedJetBound a b q p D A' C' g)
    (hfreg : ContDiffOn ℝ ∞ (Function.uncurry f) J)
    (hgreg : ContDiffOn ℝ ∞ (Function.uncurry g) J) :
    TerminalMixedJetBound a b q p D (A * A') (terminalMixedProductCost q B C C')
      (fun t x => B (f t x) (g t x)) := by
  intro i hi n t ht x
  let term (j : ℕ) (y : Vec3) := B (slabTimeJet a b j f t y) (slabTimeJet a b (i - j) g t y)
  let L := ‖B‖ * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * C k * C' (n - k)
  let M := A * A' * D ^ (p * n)
  have hL : 0 ≤ L := by
    exact mul_nonneg (norm_nonneg B) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC k)) (hC' _))
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hA hA') (pow_nonneg hD _)
  -- the Leibniz rule in time: a binomial sum of products of time derivatives of `f` and `g`
  have hsum : slabTimeJet a b i (fun r y => B (f r y) (g r y)) t =
      fun y => ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) • term j y := by
    funext y
    simp only [term, Nat.cast_smul_eq_nsmul]
    exact iteratedDerivWithin_bilinear B (uniqueDiffOn_Icc hab) ht
      (contDiffOn_timeSlice hfreg y) (contDiffOn_timeSlice hgreg y) i
  have hreg (j : ℕ) : ContDiff ℝ ∞ (term j) :=
    (B.contDiff.comp (slabTimeJet_slice_smooth hab hfreg j ht)).clm_apply
      (slabTimeJet_slice_smooth hab hgreg (i-j) ht)
  -- each term: the Leibniz rule in space, where the powers of `D` multiply to `D ^ (p * n)`
  have hnorm (j : ℕ) (hj : j ∈ Finset.range (i + 1)) :
      ‖iteratedFDeriv ℝ n (term j) x‖ ≤ L * M := by
    have hji : j ≤ i := by simpa using hj
    refine (B.norm_iteratedFDeriv_le_of_bilinear (slabTimeJet_slice_smooth hab hfreg j ht)
      (slabTimeJet_slice_smooth hab hgreg (i-j) ht) x (n := n) (by simp)).trans ?_
    dsimp only [L]
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (norm_nonneg B)
    have hkn : k ≤ n := by simpa using hk
    have hs : p * k + p * (n - k) = p * n := by rw [← Nat.mul_add, Nat.add_sub_of_le hkn]
    calc
      _ ≤ (n.choose k : ℝ) * (C k * A * D ^ (p * k)) * (C' (n-k) * A' * D ^ (p * (n-k))) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (hf j (hji.trans hi) k t ht x) (Nat.cast_nonneg _))
          (hg (i-j) ((Nat.sub_le _ _).trans hi) (n-k) t ht x) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (hC k) hA) (pow_nonneg hD _)))
      _ = _ := by dsimp only [M]; rw [← hs, pow_add]; ring
  -- sum the terms: the binomial coefficients in time add up to `2 ^ i ≤ 2 ^ q`
  rw [hsum, iteratedFDeriv_fun_sum_apply fun j _ =>
    ((hreg j).const_smul _).contDiffAt.of_le (by simp)]
  calc
    _ ≤ ∑ j ∈ Finset.range (i + 1),
        ‖iteratedFDeriv ℝ n (fun y => (i.choose j : ℝ) • term j y) x‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (L * M) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [iteratedFDeriv_const_smul_apply' ((hreg j).contDiffAt.of_le (by simp)),
        norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hnorm j hj) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ i * (L * M) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose i
    _ ≤ (2 : ℝ) ^ q * (L * M) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (mul_nonneg hL hM)
    _ = _ := by dsimp only [terminalMixedProductCost, L, M]; ring

/-- One material derivative spends one time order, and advances the
order-independent amplitude by a factor bounded by a parent polynomial. Let `f` and the velocity
`U` be smooth on the slab `[a, b] × ℝ³`, `a < b`. If `f` satisfies `TerminalMixedJetBound` at the
time order `q + 1` with the amplitude `A` and the constants `C`, and `U` satisfies it at the
time order `q` with the amplitude `A₀` and the constants `C₀`, for the same `D ≥ 0` and slope
`p`, then `terminalMaterialStep a b U f`, which is `∂ₜ f + (U·∇) f`, satisfies it at the time
order `q` with the amplitude `A * (1 + D ^ p * A₀)`. The new constants are those of `f` plus
those of the product of `∇f` with `U`. Iterating this step bounds the repeated material
derivatives of the gradient and of the residual of the parent
(`TorusEuler.exists_terminalMaterialIterateCost`). The proof adds the bound for `∂ₜ f` and the
product bound for `(U·∇) f`. -/
theorem materialStep {A₀ : ℝ} {C₀ : ℕ → ℝ} {U : Velocity}
    (hab : a < b) (hD : 0 ≤ D) (hA : 0 ≤ A) (hA₀ : 0 ≤ A₀)
    (hC : ∀ n, 0 ≤ C n) (hC₀ : ∀ n, 0 ≤ C₀ n)
    (hf : TerminalMixedJetBound a b (q + 1) p D A C f)
    (hU : TerminalMixedJetBound a b q p D A₀ C₀ U)
    (hfreg : ContDiffOn ℝ ∞ (Function.uncurry f) J)
    (hUreg : ContDiffOn ℝ ∞ (Function.uncurry U) J) :
    TerminalMixedJetBound a b q p D (A * (1 + D ^ p * A₀))
      (fun n => C n + terminalMixedProductCost q ((ContinuousLinearMap.apply ℝ E : Vec3 →L[ℝ] (Vec3 →L[ℝ] E) →L[ℝ] E).flip)
        (fun k => C (k+1)) C₀ n)
      (terminalMaterialStep a b U f) := by
  let B : (Vec3 →L[ℝ] E) →L[ℝ] Vec3 →L[ℝ] E := (ContinuousLinearMap.apply ℝ E).flip
  let Anew := A * (1 + D ^ p * A₀)
  have hDpow : 0 ≤ D ^ p := pow_nonneg hD _
  have hg := (hf.spaceDerivative hab hfreg).mono_order (Nat.le_succ q)
  have hAdv := bilinear B hab hD (mul_nonneg hA hDpow) hA₀ (fun n => hC (n+1)) hC₀
    hg hU (terminal_contDiffOn_spaceDerivative hab hfreg) hUreg
  have hA₁ : A ≤ Anew := by
    dsimp only [Anew]
    nlinarith only [mul_nonneg (mul_nonneg hA hDpow) hA₀]
  have hA₂ : A * D ^ p * A₀ ≤ Anew := by
    dsimp only [Anew]
    linarith only [hA, show A * (1 + D ^ p * A₀) = A + A * D ^ p * A₀ by ring]
  exact ((hf.timeDerivative).mono_amplitude hD hC hA₁).add
    (hAdv.mono_amplitude hD (terminalMixedProductCost_nonneg q B (fun n => hC (n+1)) hC₀) hA₂)
    hab (contDiffOn_sliceTimeDerivWithin_Icc hab hfreg)
    ((terminal_contDiffOn_spaceDerivative hab hfreg).clm_apply hUreg)

end TerminalMixedJetBound

end

end TorusEuler
