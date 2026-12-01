/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalMeanFlowCoefficientBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.Kinetic
public import Euler.Torus.Terminal.CoefficientTimeProduct

/-!
# Time derivatives of the coefficients of the mean equation

The coefficients of the mean equation are products of two matrix fields `F` and `M`: `K = Fᵀ F`,
`Ω = Fᵀ (Mᵀ - M) F` and `𝒟 = 2 Fᵀ M F`. `TorusEuler.exists_terminalMeanCoefficientCost`: if `F` and
`M` are smooth on a slab and satisfy `TerminalMixedJetBound a b q p D A C`, then `Fᵀ F` satisfies
the bound with the amplitude `A²`, and the other two with `A³`. The lemma is algebraic: `F` and `M`
need not come from a flow. `Euler.Torus.Terminal.ScheduledMeanBounds` uses it.

## Motivation

The mean correction of a step is found from the equation `K ∂ₜv + ∇ₐq = g - 𝒟 v` of (4.11) of
the paper, whose coefficients are the matrix fields `K = (DₐX)ᵀ DₐX` and `𝒟 = 2 (DₐX)ᵀ ∂ₜDₐX`
of the labels. In the integrated form (4.9) the coefficient `Ω = (DₐX)ᵀ (Mᵀ - M) DₐX` of (4.1)
appears as well. Section 2 of the auxiliary note differentiates the mean equation in time and
needs bounds for the time derivatives of these coefficients, with all label derivatives, by
powers of the frequency of the parent whose exponents depend on the time order only. Do such
bounds follow from the bounds for `DₐX` and `M`? This module proves it. The result enters the
gain of one time order for the mean, the inequality (2.3) of the note, in the proof of the
auxiliary theorem on terminal smoothness.

## The idea

With `F = DₐX` and `M = (∇U) ∘ X`, and `∂ₜF = M F`, the three coefficients are products:
`K = Fᵀ F`, `Ω = Fᵀ (Mᵀ - M) F` and `𝒟 = 2 Fᵀ M F`. The transpose, the map `M ↦ Mᵀ - M` and the
multiplication by `2` are bounded linear maps, and the composition of matrices is bilinear. So
the linear rule and the product rule for the predicate `TerminalMixedJetBound` apply. If `F` and
`M` satisfy the bound with the amplitude `A`, the product of two factors has the amplitude
`A²` and the product of three has `A³`, with the same scale and slope and with constants that
depend on the orders only.

## Main results

* **lemma** `TorusEuler.exists_terminalMeanCoefficientCost`: for every sequence of constants `C`
  and every `q` there are sequences of constants for `K`, `Ω` and `𝒟` such that, for all matrix
  fields `F` and `M` that are smooth on a slab `[a, b] × ℝ³`, `a < b`, and satisfy
  `TerminalMixedJetBound a b q p D A C` with `D, A ≥ 0`: the field `Fᵀ F` satisfies the bound of
  time order `q` with the amplitude `A²`, and the fields `Fᵀ (Mᵀ - M) F` and `2 Fᵀ M F` satisfy
  it with the amplitude `A³`.
* **definition** `TorusEuler.terminalRealAdjoint`: the transpose of a `3 × 3` matrix as a
  bounded linear map on matrices.

## Relations

The coefficients are `TorusEuler.kineticForm` and `TorusEuler.vorticityForm`
(`Euler.Torus.Endpoint.Kinetic`). The rules are `TerminalMixedJetBound.apply_clm`
(`Euler.Torus.Terminal.CoefficientTimeBase`) and `TerminalMixedJetBound.bilinear`
(`Euler.Torus.Terminal.CoefficientTimeProduct`). The bounds for `F` and `M` that the lemma
needs are those of `TorusEuler.exists_terminalFlowLinearJetBounds`. The lemma and the
definition are used in `Euler.Torus.Terminal.ScheduledMeanBounds`, where the coefficients of
the mean equation of each step are bounded.

## What stays open

The bounds for `F` and `M` are hypotheses. The lemma is algebraic: it does not use that `F` is
the gradient of a flow or that `M` is the gradient of a velocity. The constants are not
computed.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

local notation "MatrixField" => (ℝ → Vec3 → Vec3 →L[ℝ] Vec3)

/-- The adjoint of a real deformation is a bounded linear change on its matrix jets: the map
that sends a linear map of `ℝ³` to its transpose, as a bounded linear map on the space of such
maps. Composing a matrix field with it changes the constants of a bound by its norm only, so
the transpose of the gradient of the flow has the bounds of the gradient. -/
def terminalRealAdjoint : (Vec3 →L[ℝ] Vec3) →L[ℝ] (Vec3 →L[ℝ] Vec3) :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Vec3) (F := Vec3)).toContinuousLinearEquiv.toContinuousLinearMap

set_option maxHeartbeats 650000 in
/-- The three algebraic coefficients in the differentiated mean equation
inherit fixed spatial slope and order-independent polynomial amplitudes. Precisely: for every
nonnegative sequence `C` and every `q` there are nonnegative sequences `CK`, `CΩ`, `CD` such
that the following holds for all matrix fields `F` and `M` that are smooth on a slab
`[a, b] × ℝ³`, `a < b`, and all `D, A ≥ 0`. If `F` and `M` satisfy
`TerminalMixedJetBound a b q p D A C`, then `kineticForm F`, which is `Fᵀ F`, satisfies
`TerminalMixedJetBound a b q p D (A * A) CK`, and `vorticityForm F M`, which is
`Fᵀ (Mᵀ - M) F`, and `2 Fᵀ M F` satisfy it with the amplitude `A * (A * A)` and the constants
`CΩ` and `CD`. With `F` the gradient of the flow of the parent and `M` the gradient of its
velocity along the flow, these are the coefficients `K`, `Ω` and `𝒟` of the mean equation, and
the bound is what the differentiated mean equation needs. The proof writes each coefficient as
a product of two or three factors, each a bounded linear image of `F` or `M`, and applies the
product rule `TerminalMixedJetBound.bilinear`. -/
theorem exists_terminalMeanCoefficientCost (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n) (q : ℕ) :
    ∃ CK CΩ CD : ℕ → ℝ,
      (∀ n, 0 ≤ CK n) ∧ (∀ n, 0 ≤ CΩ n) ∧ (∀ n, 0 ≤ CD n) ∧
      ∀ {a b D A : ℝ} {p : ℕ} {F M : MatrixField}, a < b → 0 ≤ D → 0 ≤ A →
        ContDiffOn ℝ ∞ (Function.uncurry F) (Icc a b ×ˢ (univ : Set Vec3)) →
        ContDiffOn ℝ ∞ (Function.uncurry M) (Icc a b ×ˢ (univ : Set Vec3)) →
        TerminalMixedJetBound a b q p D A C F → TerminalMixedJetBound a b q p D A C M →
        TerminalMixedJetBound a b q p D (A * A) CK (fun t x => kineticForm (F t x)) ∧
        TerminalMixedJetBound a b q p D (A * (A * A)) CΩ (fun t x => vorticityForm (F t x) (M t x)) ∧
        TerminalMixedJetBound a b q p D (A * (A * A)) CD
          (fun t x => (2 : ℝ) • (F t x).adjoint.comp ((M t x).comp (F t x))) := by
  let Adj := terminalRealAdjoint
  let Skew := Adj - ContinuousLinearMap.id ℝ (Vec3 →L[ℝ] Vec3)
  let Scale := (2 : ℝ) • ContinuousLinearMap.id ℝ (Vec3 →L[ℝ] Vec3)
  let B := ContinuousLinearMap.compL ℝ Vec3 Vec3 Vec3
  let CA (n : ℕ) := ‖Adj‖ * C n
  let CS (n : ℕ) := ‖Skew‖ * C n
  let CK := terminalMixedProductCost q B CA C
  let CSm := terminalMixedProductCost q B CS C
  let CΩ := terminalMixedProductCost q B CA CSm
  let CMF := terminalMixedProductCost q B C C
  let CD₀ := terminalMixedProductCost q B CA CMF
  let CD (n : ℕ) := ‖Scale‖ * CD₀ n
  have hCA (n : ℕ) : 0 ≤ CA n := mul_nonneg (norm_nonneg Adj) (hC n)
  have hCS (n : ℕ) : 0 ≤ CS n := mul_nonneg (norm_nonneg Skew) (hC n)
  have hCK := terminalMixedProductCost_nonneg q B hCA hC
  have hCSm := terminalMixedProductCost_nonneg q B hCS hC
  have hCΩ := terminalMixedProductCost_nonneg q B hCA hCSm
  have hCMF := terminalMixedProductCost_nonneg q B hC hC
  have hCD₀ := terminalMixedProductCost_nonneg q B hCA hCMF
  refine ⟨CK, CΩ, CD, hCK, hCΩ, fun n => mul_nonneg (norm_nonneg Scale) (hCD₀ n), ?_⟩
  intro a b D A p F M hab hD hA hF hM hdF hdM
  have hA₂ : 0 ≤ A*A := mul_nonneg hA hA
  -- the linear images: the transpose of `F`, and `Mᵀ - M`
  have hAdj := hdF.apply_clm hab hF Adj
  have hSkew := hdM.apply_clm hab hM Skew
  have hAdjreg : ContDiffOn ℝ ∞ (Function.uncurry (fun t x => Adj (F t x)))
      (Icc a b ×ˢ (univ : Set Vec3)) := Adj.contDiff.comp_contDiffOn hF
  have hSkewreg : ContDiffOn ℝ ∞ (Function.uncurry (fun t x => Skew (M t x)))
      (Icc a b ×ˢ (univ : Set Vec3)) := Skew.contDiff.comp_contDiffOn hM
  -- the products: `Fᵀ F`, then `(Mᵀ - M) F` and `Fᵀ (Mᵀ - M) F`, then `M F` and `Fᵀ M F`
  have hK := TerminalMixedJetBound.bilinear B hab hD hA hA hCA hC hAdj hdF hAdjreg hF
  have hSm := TerminalMixedJetBound.bilinear B hab hD hA hA hCS hC hSkew hdF hSkewreg hF
  have hSmreg : ContDiffOn ℝ ∞ (Function.uncurry (fun t x => B (Skew (M t x)) (F t x)))
      (Icc a b ×ˢ (univ : Set Vec3)) := hSkewreg.clm_comp hF
  have hOmega := TerminalMixedJetBound.bilinear B hab hD hA hA₂ hCA hCSm hAdj hSm hAdjreg hSmreg
  have hMF := TerminalMixedJetBound.bilinear B hab hD hA hA hC hC hdM hdF hM hF
  have hMFreg : ContDiffOn ℝ ∞ (Function.uncurry (fun t x => B (M t x) (F t x)))
      (Icc a b ×ˢ (univ : Set Vec3)) := hM.clm_comp hF
  have hD₀ := TerminalMixedJetBound.bilinear B hab hD hA hA₂ hCA hCMF hAdj hMF hAdjreg hMFreg
  have hD₀reg : ContDiffOn ℝ ∞ (Function.uncurry (fun t x => B (Adj (F t x)) (B (M t x) (F t x))))
      (Icc a b ×ˢ (univ : Set Vec3)) := hAdjreg.clm_comp hMFreg
  have hDfinal := hD₀.apply_clm hab hD₀reg Scale
  exact ⟨hK, hOmega, hDfinal⟩

end

end TorusEuler
