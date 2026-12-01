/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.Nodes
public import NavierStokes.Unforced.Cert.ProductPairing
public import NavierStokes.Unforced.Cert.TestPairing
public import NavierStokes.Unforced.Cert.PeriodIntegral
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.MeasureTheory.Product

/-!
# The difference of two nonlinear terms

The contraction estimate compares the nonlinear terms of two candidates `u` and `u'`, and needs
their difference as two products with the factor `u - u'`. `Breakdown.Cert.productSubHolds_of`
derives from two node propositions that `productH u u - productH u' u' = productH (u - u') u +
productH u' (u - u')` for `u`, `u'` in `XX` with `supGrad u < ∞` and `supGrad u' < ∞`. The same
identity holds for `productField` at almost every `(σ, y)`. `Breakdown.certificate_orbit_proved`
passes it to the assembly, as a hypothesis of `HeldContractsHolds`.

## Motivation

The contraction estimate of the fixed point compares the nonlinear terms of two candidates.
It needs `(u·∇)u - (u'·∇)u'` written as two products that have the difference `u - u'` as a
factor. This module proves that identity for `productH` and for `productField`. It serves
the step "the fixed point at a fixed parameter" of a certificate (question `unforced`), in
the chains certificate and cell.

## The idea

At one time the identity is algebra: `(a·∇)a - (b·∇)b = ((a - b)·∇)a + (b·∇)(a - b)` almost
everywhere, for two slices `a` and `b`, because the velocity and the partial derivatives of
a slice are linear in the slice. It passes to the fields `productField` at almost every
time, and then to almost every point of `ℝ × ℝ³`, because all four fields are measurable.
The term `productH` is `physToHH` of `productField`, and `physToHH` is additive on fields of
period one that are square integrable over a period.

## Main results

* **all** `Breakdown.Cert.productSubHolds_of`: from `ReadingExistsHolds` and
  `ProductBoundHolds`, the proposition `ProductSubHolds`. For `u`, `u'` in `XX` with
  `supGrad u < ∞` and `supGrad u' < ∞`,
  `productH u u - productH u' u' = productH (u - u') u + productH u' (u - u')`, and the same
  identity holds for `productField` at almost every `(σ, y)`.
* **all** `Breakdown.Cert.Internal.ProductSub.productSlice_sub`: the identity for the products
  of two elements `a`, `b` of `X`, almost everywhere on `ℝ³`.
* **all** `Breakdown.Cert.Internal.ProductSub.physToHH_sub_eq`: if four measurable fields of
  period one, square integrable over a period, satisfy `A - B = C + D` almost everywhere at
  almost every time, then `physToHH A - physToHH B = physToHH C + physToHH D`.

Six further lemmas are steps of these proofs.

## Relations

The module uses `productH_eq_physToHH` and `ae_productField_eq` of
`NavierStokes.Unforced.Cert.ProductPairing`. The hypotheses are proved by
`Breakdown.Cert.readingExistsHolds_proof` and `Breakdown.Cert.productBoundHolds_of`.
`NavierStokes.Unforced.Cert.Main` and `NavierStokes.Unforced.Cert.ExtendedMain` pass the
result to `Breakdown.Cert.heldContractsHolds_of` and
`Breakdown.Cert.extendedHeldContractsHolds_of`.

The module uses the shared lemma `Breakdown.Cert.supGrad_sub_lt_top` of
`NavierStokes.Unforced.Cert.TestPairing`.

The module uses the shared lemmas `PDE.Analysis.ae_eq_of_ae_slices` of
`PDE.Analysis.MeasureTheory.Product`.

## What stays open

The two propositions are hypotheses here; other modules prove them. The identity is stated
for `u`, `u'` whose gradients are bounded uniformly in time, as in the set of the fixed point.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.ProductSub

/-- For `a`, `b` in `Freq.X`, `productSlice a a - productSlice b b = productSlice (a - b) a +
productSlice b (a - b)` almost everywhere on `ℝ³`. Here `productSlice h h'` is the product `(u·∇)u'`
of the velocity `u` of `h` with the partial derivatives of `h'`. -/
theorem productSlice_sub (a b : Freq.X) :
    (fun y => productSlice a a y - productSlice b b y) =ᵐ[volume]
      fun y => productSlice (a - b) a y + productSlice b (a - b) y := by
  have hv : (velocity (a - b) : Space → Space) =ᵐ[volume]
      (velocity a : Space → Space) - (velocity b : Space → Space) := by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hp : ∀ j : Fin 3, (partialX j (a - b) : Space → Space) =ᵐ[volume]
      (partialX j a : Space → Space) - (partialX j b : Space → Space) := fun j => by
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  filter_upwards [hv, ae_all_iff.2 hp] with y h1 h2
  simp only [productSlice, h1, fun j => h2 j, Pi.sub_apply, PiLp.sub_apply, sub_smul, smul_sub,
    Finset.sum_sub_distrib]
  abel

theorem productSlice_sub_of_eq {a b c : Freq.X} (hc : c = a - b) :
    (fun y => productSlice a a y - productSlice b b y) =ᵐ[volume]
      fun y => productSlice c a y + productSlice b c y := by
  subst hc
  exact productSlice_sub a b

theorem ae_gradPart_sub (u u' : XX) :
    ∀ᵐ σ : ℝ, gradPart (((u - u' : XX) : UnitAddCircle → XBar) (σ : UnitAddCircle)) =
      gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle)) -
        gradPart ((u' : UnitAddCircle → XBar) (σ : UnitAddCircle)) := by
  have hs : ∀ᵐ σ : ℝ, ((u - u' : XX) : UnitAddCircle → XBar) (σ : UnitAddCircle) =
      (u : UnitAddCircle → XBar) σ - (u' : UnitAddCircle → XBar) σ :=
    (ae_coe_iff (fun t => ((u - u' : XX) : UnitAddCircle → XBar) t =
      (u : UnitAddCircle → XBar) t - (u' : UnitAddCircle → XBar) t)).1 (Lp.coeFn_sub u u')
  filter_upwards [hs] with σ c
  exact (congrArg gradPart c).trans (map_sub gradPart _ _)

theorem ae_slices (h1 : ReadingExistsHolds) (u u' : XX) :
    ∀ᵐ σ : ℝ, (fun y => productField u u σ y - productField u' u' σ y) =ᵐ[volume]
      fun y => productField (u - u') u σ y + productField u' (u - u') σ y := by
  filter_upwards [Internal.ProductPairing.ae_productField_eq h1 u u,
    Internal.ProductPairing.ae_productField_eq h1 u' u',
    Internal.ProductPairing.ae_productField_eq h1 (u - u') u,
    Internal.ProductPairing.ae_productField_eq h1 u' (u - u'), ae_gradPart_sub u u'] with σ hA hB hC hD hs
  filter_upwards [hA, hB, hC, hD, productSlice_sub_of_eq hs] with y e1 e2 e3 e4 e5
  exact (congrArg₂ (· - ·) e1 e2).trans (e5.trans (congrArg₂ (· + ·) e3 e4).symm)

theorem toLpOrZero_sub_eq {f g k l : Space → Space} (hf : MemLp f 2) (hg : MemLp g 2)
    (hk : MemLp k 2) (hl : MemLp l 2)
    (h : (fun y => f y - g y) =ᵐ[volume] fun y => k y + l y) :
    toLpOrZero 2 f - toLpOrZero 2 g = toLpOrZero 2 k + toLpOrZero 2 l := by
  simp only [toLpOrZero, dite_eq_left hf, dite_eq_left hg, dite_eq_left hk, dite_eq_left hl]
  rw [← MemLp.toLp_sub hf hg, ← MemLp.toLp_add hk hl]
  exact MemLp.toLp_congr _ _ h

/-- If four periodic fields satisfy `A - B = C + D` almost everywhere at almost every time, then
`physToHH A - physToHH B = physToHH C + physToHH D`. The fields are measurable, of period one and
square integrable over a period (`IsPeriodicField`). -/
theorem physToHH_sub_eq {A B C D : ℝ → Space → Space} (hA : IsPeriodicField A)
    (hB : IsPeriodicField B) (hC : IsPeriodicField C) (hD : IsPeriodicField D)
    (h : ∀ᵐ σ : ℝ, (fun y => A σ y - B σ y) =ᵐ[volume] fun y => C σ y + D σ y) :
    physToHH A - physToHH B = physToHH C + physToHH D := by
  have xA := Internal.TestPairing.exists_curve A hA
  have xB := Internal.TestPairing.exists_curve B hB
  have xC := Internal.TestPairing.exists_curve C hC
  have xD := Internal.TestPairing.exists_curve D hD
  refine xA.elim fun cA pA => xB.elim fun cB pB => xC.elim fun cC pC => xD.elim fun cD pD => ?_
  have hc : ∀ᵐ t : UnitAddCircle, cA t - cB t = cC t + cD t := by
    refine (ae_coe_iff (fun t => cA t - cB t = cC t + cD t)).2 ?_
    filter_upwards [pA.2, pB.2, pC.2, pD.2, h] with σ qA qB qC qD hσ
    exact (congrArg₂ (· - ·) qA.2 qB.2).symm.trans
      ((toLpOrZero_sub_eq qA.1 qB.1 qC.1 qD.1 hσ).trans (congrArg₂ (· + ·) qC.2 qD.2))
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (physToHH A) (physToHH B), Lp.coeFn_add (physToHH C) (physToHH D),
    pA.1, pB.1, pC.1, pD.1, hc] with t e1 e2 e3 e4 e5 e6 e7
  exact e1.trans ((congrArg₂ (· - ·) e3 e4).trans (((map_sub solProj _ _).symm.trans
    (congrArg solProj e7)).trans ((map_add solProj _ _).trans
      ((congrArg₂ (· + ·) e5 e6).symm.trans e2.symm))))

end Internal.ProductSub

open Internal.ProductSub

/-- `ReadingExistsHolds` and `ProductBoundHolds` imply `ProductSubHolds`. That proposition says: for
`u`, `u'` in `XX` with `supGrad u < ∞` and `supGrad u' < ∞`, `productH u u - productH u' u' =
productH (u - u') u + productH u' (u - u')`, and the same identity holds for `productField` at
almost every `(σ, y)`. -/
theorem productSubHolds_of (h1 : ReadingExistsHolds) (h2 : ProductBoundHolds) : ProductSubHolds := by
  intro u u' hu hu'
  have hd := supGrad_sub_lt_top hu hu'
  have hA := (h2 _ _ quad_weight u u hu).1
  have hB := (h2 _ _ quad_weight u' u' hu').1
  have hC := (h2 _ _ quad_weight (u - u') u hu).1
  have hD := (h2 _ _ quad_weight u' (u - u') hd).1
  have hs := ae_slices h1 u u'
  refine ⟨?_, ?_⟩
  · exact (congrArg₂ (· - ·) (Internal.ProductPairing.productH_eq_physToHH h1 hA.2.1)
      (Internal.ProductPairing.productH_eq_physToHH h1 hB.2.1)).trans
      ((physToHH_sub_eq hA hB hC hD hs).trans
        (congrArg₂ (· + ·) (Internal.ProductPairing.productH_eq_physToHH h1 hC.2.1)
          (Internal.ProductPairing.productH_eq_physToHH h1 hD.2.1)).symm)
  · exact ae_eq_of_ae_slices (μ := volume) (ν := volume)
      (f := fun z : ℝ × Space => productField u u z.1 z.2 - productField u' u' z.1 z.2)
      (g := fun z : ℝ × Space => productField (u - u') u z.1 z.2 + productField u' (u - u') z.1 z.2)
      (hA.1.sub hB.1) (hC.1.add hD.1) hs

end Breakdown.Cert
