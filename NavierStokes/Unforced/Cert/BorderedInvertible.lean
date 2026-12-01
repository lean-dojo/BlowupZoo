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
public import NavierStokes.Unforced.Cert.HalfOrderGraphMem
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.LinearAlgebra.LinearMap

/-!
# The linear problem with extra forces and held pins is invertible on symmetric right sides

With `k` extra forces and `k` pin conditions, the equation linearized at the approximate profile can
be solved for every right side with the symmetries of the certificate.
`Breakdown.Cert.borderedInvertibleHolds_of` derives from six node propositions that, for data `d`
with `IsCertificate d`, the operator `bordered d p` has a bounded right inverse on such right sides
and is injective there. Here `p` is in the box of `d`, and on the symmetric subspace the operator is
an injective compact perturbation of the identity. `Breakdown.certificate_orbit_proved` in
`NavierStokes.Unforced.Cert.Main` uses the theorem.

## Motivation

Does the equation linearized at the approximate profile, with `k` extra forces and `k` pin
conditions, have a solution for every right side that is invariant under the symmetries of the
certificate (symmetric, for short)? This module proves that the bordered operator has a
bounded right inverse on the symmetric subspace `invariantHH` and is injective there; it is
the step "the linear problem is invertible" of the certificate chain, and the cell chain
reuses its lemmas for the extended certificate (question `unforced`).

## The idea

The bordered operator is `Bd (f, κ) = (f + c f + a κ, q f)` with `c = convection ∘ freeInv`,
`a κ = Σ κᵢ actuatorᵢ` and `q = pinMap ∘ freeInv`. With a bounded projection `Pr` onto the
symmetric subspace, `Bd` agrees there with `1 + K`, where
`K (f, κ) = (c (Pr f) + a κ, q (Pr f) - κ)` is compact: `c` is compact by hypothesis and the
rest factors through `ℝᵏ × ℝᵏ`. The coercive estimate for the bordered operator, applied with
the right side zero, shows that `Bd x = 0` forces the size of `(freeInv x.1, x.2)` to vanish,
hence `x = 0`; here an element of `XBar` with vanishing second derivative part is zero. So
`1 + K` is injective, and an injective compact perturbation of the identity is invertible. Its
inverse is a right inverse of `Bd` on symmetric right sides.

## Main results

* **all** `Breakdown.Cert.borderedInvertibleHolds_of`: the propositions `ConvectionCompactHolds`,
  `CoerciveBorderedHolds`, `InvarianceHolds`, `FreeEquivariantHolds`, `DataHolds` and
  `FreeInvHolds` imply `BorderedInvertibleHolds`. That is: for every certificate `d` and every
  `p` in the box there is a bounded `T` with `(T y).1` symmetric and `bordered d p (T y) = y`
  for all `y` with `y.1` symmetric, and `bordered d p` is injective on the pairs with symmetric
  first component. The proof does not use the last two hypotheses.
* **all** `Breakdown.Cert.Internal.BorderedInvertible.eq_zero_of_bordered_eq_zero`: under
  `CoerciveBorderedHolds`, for a certificate `d` and `p` in the box, `bordered d p x = 0` with
  `x.1` symmetric implies `x = 0`.
* **general lemma** `Breakdown.Cert.exists_projection_invariantHH`: there is a bounded linear map of
  `HH` into the symmetric subspace `invariantHH Γ` that fixes this subspace; the subspace is
  closed (`Breakdown.Cert.isClosed_invariant`).
* **general lemma** `Breakdown.Cert.Internal.BorderedInvertible.eq_zero_of_secondCLM_eq_zero`: an
  element of `XX` whose second derivative part vanishes is zero.

There are three further lemmas.

## Relations

The node propositions are defined in `NavierStokes.Unforced.Cert.Nodes`. The module uses
`PDE.Analysis.isUnit_one_add_of_compact_of_injective` of
`PDE.Analysis.LinearAlgebra.LinearMap` and `Breakdown.Cert.halfSsp_of_xbar` of
`NavierStokes.Unforced.Cert.HalfOrderGraphMem`. `Breakdown.certificate_orbit_proved` of
`NavierStokes.Unforced.Cert.Main` passes `borderedInvertibleHolds_of` to
`Breakdown.Cert.certificate_orbit_of_nodes`. The module
`NavierStokes.Unforced.Cert.ExtendedBorderedInvertible` uses the projection, the abstract
statement and the lemma on the second derivative part.

The module uses the shared lemmas `PDE.Analysis.exists_inverse_of_compact_bordered` of
`PDE.Analysis.LinearAlgebra.LinearMap`.

## What stays open

The coercive estimate for the bordered operator and the compactness of `convection ∘ freeInv`
are hypotheses here; other modules of the chain prove them, the first from the clause
`coercive` of a certificate. The statement is about data with `IsCertificate d`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

open Freq

theorem completeSpace_invariantHH (Γ : Set Symmetry) : CompleteSpace (invariantHH Γ) :=
  (isClosed_invariant Γ).completeSpace_coe

/-- There is a bounded linear map of `HH` into the symmetric subspace `invariantHH Γ` that fixes
every element of this subspace. -/
theorem exists_projection_invariantHH (Γ : Set Symmetry) :
    ∃ Pr : HH →L[ℝ] HH, (∀ x, Pr x ∈ invariantHH Γ) ∧ ∀ x ∈ invariantHH Γ, Pr x = x := by
  have := completeSpace_invariantHH Γ
  exact ⟨_, Submodule.starProjection_apply_mem _, fun x hx =>
    Submodule.starProjection_eq_self_iff.2 hx⟩

namespace Internal.BorderedInvertible

theorem eq_zero_of_secondPart_eq_zero (q : XBar) (hq : secondPart q = 0) : q = 0 := by
  have hl := halfSsp_of_xbar q
  have hnull : ∀ᵐ ξ : Space ∂volume, ξ ≠ 0 := by
    rw [ae_iff]
    simp
  have hg : gradPart q = 0 := by
    apply Subtype.ext
    apply Lp.ext
    rw [hq] at hl
    filter_upwards [hl, hnull, Lp.coeFn_zero (E := Coef) (p := 2) (μ := (volume : Measure Space))]
      with ξ h1 h2 h3
    have h1' : (2 * Real.pi * ‖ξ‖) • ((gradPart q : Freq.X) : L2C) ξ = 0 := by
      rw [← h1]
      simp
    have hne : (2 * Real.pi * ‖ξ‖) ≠ 0 := by
      have := norm_pos_iff.2 h2
      positivity
    have := (smul_eq_zero.1 h1').resolve_left hne
    simpa [h3] using this
  have hn := norm_xbar_sq q
  rw [hg, hq, norm_zero] at hn
  have h2 : ‖q‖ ^ 2 = 0 := by rw [hn]; norm_num
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

/-- An element `u` of `XX` whose second derivative part `secondCLM u` vanishes is zero. -/
theorem eq_zero_of_secondCLM_eq_zero (u : XX) (h : secondCLM u = 0) : u = 0 := by
  have h1 : (secondCLM u : UnitAddCircle → HBar) =ᵐ[volume] fun t => secondPart ((u : UnitAddCircle → XBar) t) :=
    ContinuousLinearMap.coeFn_compLpL _ _
  have e : ((secondCLM u : HH) : UnitAddCircle → HBar) = ((0 : HH) : UnitAddCircle → HBar) :=
    congrArg (fun v : HH => (v : UnitAddCircle → HBar)) h
  refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
  have h0 := Lp.coeFn_zero HBar 2 (volume : Measure UnitAddCircle)
  have h0' := Lp.coeFn_zero XBar 2 (volume : Measure UnitAddCircle)
  filter_upwards [h1, h0, h0'] with t ht hz hz'
  exact eq_zero_of_secondPart_eq_zero _ (ht.symm.trans ((congrFun e t).trans hz))

theorem eq_zero_of_bordered_eq_zero (h2 : CoerciveBorderedHolds) {k : ℕ} (d : CertificateData k)
    (hd : IsCertificate d) (p : Fin k → ℝ) (hp : p ∈ d.box) (x : HH × (Fin k → ℝ))
    (hx : x.1 ∈ invariantHH d.symmetries) (h : bordered d p x = 0) : x = 0 := by
  have hb1 : x.1 + convection d p (freeInv (d.period p) x.1) + actuatorH d x.2 = 0 :=
    congrArg Prod.fst h
  have hb2 : pinMap d (freeInv (d.period p) x.1) = 0 := congrArg Prod.snd h
  have hfst : (bordered d p (x.1, x.2)).1 = 0 := congrArg Prod.fst h
  have hc := h2 d hd p hp x.1 hx x.2 (fun _ _ => 0)
    ⟨aestronglyMeasurable_const, fun _ _ => rfl, by simp [periodLIntegral]⟩
    (fun φ _ => (by simp : ∫ z : ℝ × Space, inner ℝ ((fun _ _ => (0 : Space)) z.1 z.2 : Space) (φ z.1 z.2) = 0).trans
      ((congrArg (fun v : HH => inner ℝ v (testInHH φ)) hfst).trans (inner_zero_left _)).symm)
  have hv : vecNorm (pinMap d (freeInv (d.period p) x.1)) = 0 := by
    simp only [hb2, vecNorm, Pi.zero_apply]
    simp
  have h0 : sizeZ d.weightFn (freeInv (d.period p) x.1) x.2 ≤ 0 := by
    refine hc.trans (le_of_eq ?_)
    rw [hv]
    simp [periodNorm, periodBallNorm, periodLIntegral, periodBallLIntegral]
  have hE : 0 ≤ ∫ t, sliceWeightedGrad d.weightFn
      (gradPart (((freeInv (d.period p) x.1 : XX) : UnitAddCircle → XBar) t)) := by
    refine integral_nonneg fun t => ?_
    unfold sliceWeightedGrad
    exact integral_nonneg fun y => mul_nonneg (le_trans hd.weight_pos.le (hd.weightFn_lower y))
      (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hsum : 0 ≤ ∑ i, x.2 i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hx0 : energyW d.weightFn (freeInv (d.period p) x.1) + ∑ i, x.2 i ^ 2 ≤ 0 :=
    Real.sqrt_eq_zero'.1 (le_antisymm h0 (Real.sqrt_nonneg _))
  unfold energyW at hx0
  have hsq := sq_nonneg ‖secondCLM (freeInv (d.period p) x.1)‖
  have hs : ‖secondCLM (freeInv (d.period p) x.1)‖ ^ 2 = 0 := le_antisymm (by linarith) hsq
  have hκs : ∑ i, x.2 i ^ 2 = 0 := le_antisymm (by linarith) hsum
  have hκ : x.2 = 0 := funext fun i => by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x.2 i))).1 hκs i
      (Finset.mem_univ _)
    simpa using this
  have hu : freeInv (d.period p) x.1 = 0 :=
    eq_zero_of_secondCLM_eq_zero _ (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hs))
  have hc0 : convection d p (freeInv (d.period p) x.1) = 0 :=
    (congrArg (convection d p) hu).trans (map_zero (convection d p))
  have ha0 : actuatorH d x.2 = 0 := (congrArg (actuatorH d) hκ).trans (map_zero (actuatorH d))
  have hb3 : x.1 + convection d p (freeInv (d.period p) x.1) + actuatorH d x.2 = x.1 :=
    (congrArg₂ (fun a b => x.1 + a + b) hc0 ha0).trans ((add_zero _).trans (add_zero _))
  exact Prod.ext (hb3.symm.trans hb1) hκ

theorem exists_borderedInvSpec (h1 : ConvectionCompactHolds)
    (h3 : InvarianceHolds) (h4 : FreeEquivariantHolds) {k : ℕ} (d : CertificateData k)
    (hd : IsCertificate d) (p : Fin k → ℝ) (hp : p ∈ d.box)
    (hinj : ∀ x : HH × (Fin k → ℝ), x.1 ∈ invariantHH d.symmetries → bordered d p x = 0 → x = 0)
    (Pr : HH →L[ℝ] HH) (hP1 : ∀ x, Pr x ∈ invariantHH d.symmetries)
    (hP2 : ∀ x ∈ invariantHH d.symmetries, Pr x = x) :
    ∃ T, BorderedInvSpec d p T :=
  exists_inverse_of_compact_bordered (invariantHH d.symmetries) (bordered d p)
    ((ContinuousLinearMap.inl ℝ HH (Fin k → ℝ)).comp
        (((convection d p).comp (freeInv (d.period p))).comp
          (Pr.comp (ContinuousLinearMap.fst ℝ HH (Fin k → ℝ)))))
    (((actuatorH d).comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin k → ℝ))).prod
        (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin k → ℝ)))
    ((ContinuousLinearMap.snd ℝ HH (Fin k → ℝ)).prod
        ((pinMap d).comp ((freeInv (d.period p)).comp
          (Pr.comp (ContinuousLinearMap.fst ℝ HH (Fin k → ℝ))))
          - ContinuousLinearMap.snd ℝ HH (Fin k → ℝ)))
    (((h1 d hd p hp).comp_clm (Pr.comp (ContinuousLinearMap.fst ℝ HH (Fin k → ℝ)))).clm_comp
      (ContinuousLinearMap.inl ℝ HH (Fin k → ℝ)))
    (fun g => convection d p (freeInv (d.period p) g)) (actuatorH d)
    (fun g => pinMap d (freeInv (d.period p) g)) Pr
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun g hg => ((h3 d hd p hp).1 _ (h4 d.symmetries (d.period p) (hd.period_pos p hp) g hg)).1)
    (h3 d hd p hp).2.1 hP1 hP2 hinj

end Internal.BorderedInvertible

open Internal.BorderedInvertible

theorem borderedInvertibleHolds_of (h1 : ConvectionCompactHolds) (h2 : CoerciveBorderedHolds)
    (h3 : InvarianceHolds) (h4 : FreeEquivariantHolds) (_h5 : DataHolds) (_h6 : FreeInvHolds) :
    BorderedInvertibleHolds := by
  intro k d hd p hp
  have hinj : ∀ x : HH × (Fin k → ℝ), x.1 ∈ invariantHH d.symmetries → bordered d p x = 0 →
      x = 0 := eq_zero_of_bordered_eq_zero h2 d hd p hp
  have hP := exists_projection_invariantHH d.symmetries
  exact ⟨exists_borderedInvSpec h1 h3 h4 d hd p hp hinj hP.choose hP.choose_spec.1 hP.choose_spec.2,
    fun x y hx hy hxy =>
    sub_eq_zero.1 (hinj (x - y) (Submodule.sub_mem _ hx hy)
      ((map_sub _ x y).trans (sub_eq_zero.2 hxy)))⟩

end Breakdown.Cert
