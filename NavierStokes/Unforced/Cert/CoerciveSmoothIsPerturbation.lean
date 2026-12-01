/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveNodes
public import NavierStokes.Unforced.Cert.StatementLemmas
import PDE.Analysis.Calculus.ContDiff

/-!
# A smooth perturbation is a perturbation in the sense of a certificate

The coercive estimate is stated for perturbations with weak derivatives, and its proof first treats
smooth fields. `Breakdown.Coercive.smoothPerturbationIsPerturbationHolds_proof` shows that every
smooth perturbation `v` is a perturbation, with `gradField v`, `secondDerivField v` and
`transportPart P v` in the place of the weak fields and with the empty set of symmetries. This is
the proposition `SmoothPerturbationIsPerturbationHolds`, which
`NavierStokes.Unforced.Cert.CoerciveMain` and `NavierStokes.Unforced.Cert.ExtendedCoerciveMain` pass
to the coercive theorems.

## Motivation

The coercive estimate of a certificate is stated for perturbations with weak derivatives
(`Breakdown.IsPerturbation`). The proof first treats smooth fields
(`Breakdown.Coercive.IsSmoothPerturbation`). Is every such field a perturbation, with its
classical derivatives in the place of the weak ones? This module proves it. It serves the
coercive theorems, which reduce the coercive estimate of a certificate to inequalities for
weights (chains coercive and cell; question `unforced`).

## The idea

Let `v(σ, y)` be smooth in time and space jointly, of period one in time and divergence free,
with the integrability of a smooth perturbation. Take `G = ∇v`, `H = ∇²v` and
`g = (1/P) ∂σv + ½ v + ½ (y·∇)v` (`transportPart`). A smooth map is its own weak gradient, by
integration by parts against a test function. The transport identity of a perturbation,
`∫ v · (-(1/P) ∂σφ - φ - ½ (y·∇)φ) = ∫ g · φ` for smooth `φ` of compact support in `ℝ × ℝ³`,
follows from integration by parts in `σ` and in each coordinate of `y`. The bounds
`Σᵢ |A eᵢ|² ≤ 3 ‖A‖²` and `|trace H|² ≤ 9 ‖H‖²` turn the square integrability of the
derivatives of `v` into the finiteness that a perturbation asks of `G`, of the Laplacian and
of `g`. The set of symmetries is empty, so no invariance has to be checked.

## Main results

* **all** `Breakdown.Coercive.smoothPerturbationIsPerturbationHolds_proof`: the proposition
  `SmoothPerturbationIsPerturbationHolds`. For every `P` and every `v` with
  `IsSmoothPerturbation P v`, the fields `v`, `gradField v`, `secondDerivField v` and
  `transportPart P v` form a perturbation of period `P` with the empty set of symmetries.
* **general lemma** `Breakdown.Coercive.Internal.SmoothIsPerturbation.transport_identity`: the
  transport identity above, for `v` smooth on `ℝ × ℝ³` and `φ` smooth with compact support.
* **general lemma** `Breakdown.Coercive.Internal.SmoothIsPerturbation.ibp_zero`: integration by
  parts in one direction `w` of `ℝ × ℝ³`: `∫ (f · ∂_wΦ + ∂_wf · Φ) = 0` for a differentiable `f`
  with `f` and `∂_wf` continuous and a `C¹` map `Φ` of compact support.
* **general lemma** `Breakdown.Coercive.Internal.SmoothIsPerturbation.fderiv_slice`,
  `Breakdown.Coercive.Internal.SmoothIsPerturbation.deriv_line`: for `u` of class `C¹` in
  `(s, y)`, the space derivative and the time derivative of `u` are the partial derivatives of
  the joint map.
* **general lemma** `Breakdown.Coercive.Internal.SmoothIsPerturbation.grad_contDiff`,
  `Breakdown.Coercive.Internal.SmoothIsPerturbation.time_contDiff`: for `u` smooth in `(s, y)`,
  the maps `(s, y) ↦ ∇u(s, y)` and `(s, y) ↦ ∂ₛu(s, y)` are smooth.
* **definition** `Breakdown.Coercive.Internal.SmoothIsPerturbation.joint`: the map
  `(s, y) ↦ u s y` on `ℝ × ℝ³`.

and 13 further lemmas and one further definition (a coordinate functional).

## Relations

The proposition `Breakdown.Coercive.SmoothPerturbationIsPerturbationHolds` is defined in
`NavierStokes.Unforced.Cert.CoerciveNodes`, the class of smooth perturbations in
`NavierStokes.Unforced.Cert.ExtendedCoerciveDefs` and `Breakdown.IsPerturbation` in
`NavierStokes.Unforced.Cert.Statement`. `NavierStokes.Unforced.Cert.CoerciveMain` and
`NavierStokes.Unforced.Cert.ExtendedCoerciveMain` pass the theorem to the assemblies of the
coercive theorems. `NavierStokes.Unforced.Cert.CoerciveFrequencySeminormBoundSub` uses the
lemmas on the joint map.

The module uses the shared lemmas `Breakdown.isWeakGradient_of` of
`NavierStokes.Unforced.Space.Calculus`, and `Breakdown.matNorm_le` and
`Breakdown.Coercive.trace_sq_le` of `NavierStokes.Unforced.Cert.StatementLemmas`.

## What stays open

Nothing: the theorem holds for every smooth perturbation. Its conclusion has the empty set of
symmetries; invariance under the symmetries of a certificate is not claimed.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace Coercive

namespace Internal.SmoothIsPerturbation

/-- The map `(s, y) ↦ u s y` on `ℝ × ℝ³`. -/
def joint (u : ℝ → Space → Space) : ℝ × Space → Space := fun z => u z.1 z.2

theorem slice_contDiff {u : ℝ → Space → Space} {n : WithTop ℕ∞} (hu : ContDiff ℝ n (joint u))
    (s : ℝ) : ContDiff ℝ n (u s) :=
  hu.comp (contDiff_const.prodMk contDiff_id)

theorem fderiv_slice {u : ℝ → Space → Space} (hu : ContDiff ℝ 1 (joint u)) (s : ℝ) (y w : Space) :
    fderiv ℝ (u s) y w = fderiv ℝ (joint u) (s, y) (0, w) := by
  have h1 : HasFDerivAt (joint u) (fderiv ℝ (joint u) (s, y)) (s, y) :=
    ((hu.differentiable one_ne_zero) _).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Space => ((s, x) : ℝ × Space))
      ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)) y :=
    (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
  have h3 := h1.comp y h2
  have h4 : u s = joint u ∘ (fun x : Space => ((s, x) : ℝ × Space)) := rfl
  rw [h4, h3.fderiv]
  rfl

theorem deriv_line {u : ℝ → Space → Space} (hu : ContDiff ℝ 1 (joint u)) (s : ℝ) (y : Space) :
    deriv (fun t => u t y) s = fderiv ℝ (joint u) (s, y) (1, 0) := by
  have h1 : HasFDerivAt (joint u) (fderiv ℝ (joint u) (s, y)) (s, y) :=
    ((hu.differentiable one_ne_zero) _).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => ((t, y) : ℝ × Space)) ((1 : ℝ), (0 : Space)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
  exact (h1.comp_hasDerivAt s h2).deriv

theorem grad_contDiff {u : ℝ → Space → Space} (hu : ContDiff ℝ ∞ (joint u)) :
    ContDiff ℝ ∞ (fun z : ℝ × Space => fderiv ℝ (u z.1) z.2) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun (z : ℝ × Space) (y : Space) => u z.1 y)) :=
    hu.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact h.fderiv contDiff_snd infty_add_one_le_infty

theorem secondDeriv_contDiff {u : ℝ → Space → Space} (hu : ContDiff ℝ ∞ (joint u)) :
    ContDiff ℝ ∞ (fun z : ℝ × Space => fderiv ℝ (fun x => fderiv ℝ (u z.1) x) z.2) := by
  have h : ContDiff ℝ ∞ (Function.uncurry
      (fun (z : ℝ × Space) (y : Space) => fderiv ℝ (u z.1) y)) :=
    (grad_contDiff hu).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact h.fderiv contDiff_snd infty_add_one_le_infty

theorem time_contDiff {u : ℝ → Space → Space} (hu : ContDiff ℝ ∞ (joint u)) :
    ContDiff ℝ ∞ (fun z : ℝ × Space => deriv (fun s => u s z.2) z.1) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun (z : ℝ × Space) (s : ℝ) => u s z.2)) :=
    hu.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  have h2 := h.fderiv contDiff_fst infty_add_one_le_infty
  exact h2.clm_apply contDiff_const


theorem inner_integrable {f g : ℝ × Space → Space} (hf : Continuous f) (hg : Continuous g)
    (hgc : HasCompactSupport g) : Integrable (fun z => inner ℝ (f z) (g z)) := by
  refine Continuous.integrable_of_hasCompactSupport (hf.inner hg) ?_
  refine hgc.mono ?_
  intro z hz
  simp only [Function.mem_support] at hz ⊢
  intro h0
  apply hz
  rw [h0, inner_zero_right]

/-- Integration by parts in one direction `w` of `ℝ × ℝ³`: `∫ (f · ∂_wΦ + ∂_wf · Φ) = 0`, and the
integrand is integrable. Here `f` is differentiable with `f` and `∂_wf` continuous, and `Φ` is a
`C¹` map of compact support. -/
theorem ibp_zero {f : ℝ × Space → Space} {f' : ℝ × Space → (ℝ × Space →L[ℝ] Space)}
    {Φ : ℝ × Space → Space} {w : ℝ × Space}
    (hf : ∀ z, HasFDerivAt f (f' z) z) (hfc : Continuous f) (hf'c : Continuous (fun z => f' z w))
    (hΦ : ContDiff ℝ 1 Φ) (hΦc : HasCompactSupport Φ) :
    Integrable (fun z => inner ℝ (f z) (fderiv ℝ Φ z w) + inner ℝ (f' z w) (Φ z)) ∧
      ∫ z, (inner ℝ (f z) (fderiv ℝ Φ z w) + inner ℝ (f' z w) (Φ z)) = 0 := by
  have hΦd : Continuous (fun z => fderiv ℝ Φ z w) :=
    (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : Integrable (fun z => inner ℝ (f' z w) (Φ z)) := inner_integrable hf'c hΦ.continuous hΦc
  have i2 : Integrable (fun z => inner ℝ (f z) (fderiv ℝ Φ z w)) :=
    inner_integrable hfc hΦd (hΦc.fderiv_apply (𝕜 := ℝ) w)
  have i3 : Integrable (fun z => inner ℝ (f z) (Φ z)) := inner_integrable hfc hΦ.continuous hΦc
  have : (volume : Measure (ℝ × Space)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h : ∫ z, inner ℝ (f z) (fderiv ℝ Φ z w) = -∫ z, inner ℝ (f' z w) (Φ z) :=
    integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable (μ := volume)
      (B := innerSL ℝ) (v := w) (f := f) (f' := f') (g := Φ) (g' := fderiv ℝ Φ) i1 i2 i3
      (fun z _ => hf z) (fun z _ => ((hΦ.differentiable one_ne_zero) z).hasFDerivAt)
  refine ⟨i2.add i1, ?_⟩
  rw [integral_add i2 i1, h]
  ring

theorem zero_prod_eq_sum (y : Space) :
    (((0 : ℝ), y) : ℝ × Space) = ∑ k : Fin 3, y k • (((0 : ℝ), unitVector k) : ℝ × Space) := by
  rw [Fin.sum_univ_three]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [Prod.snd_add, Prod.smul_snd]
    ext j
    fin_cases j <;> simp [unitVector]

theorem fderiv_slice_self {u : ℝ → Space → Space} (hu : ContDiff ℝ 1 (joint u)) (z : ℝ × Space) :
    fderiv ℝ (u z.1) z.2 z.2 = ∑ k : Fin 3, z.2 k • fderiv ℝ (joint u) z ((0 : ℝ), unitVector k) := by
  rw [fderiv_slice hu z.1 z.2 z.2, zero_prod_eq_sum, map_sum]
  simp only [map_smul, Prod.mk.eta]

def coord (k : Fin 3) : ℝ × Space →L[ℝ] ℝ :=
  (EuclideanSpace.proj k).comp (ContinuousLinearMap.snd ℝ ℝ Space)

theorem coord_apply (k : Fin 3) (z : ℝ × Space) : coord k z = z.2 k := by
  simp [coord]

/-- For `v` smooth on `ℝ × ℝ³` and `φ` smooth with compact support, `∫ v · (-(1/P) ∂_s φ - φ - ½
(y·∇)φ) = ∫ transportPart P v · φ` over `ℝ × ℝ³`. Here
`transportPart P v = (1/P) ∂_s v + ½ v + ½ (y·∇)v`. -/
theorem transport_identity {P : ℝ} {v φ : ℝ → Space → Space}
    (hv : ContDiff ℝ ∞ (joint v)) (hφ : ContDiff ℝ ∞ (joint φ))
    (hφc : HasCompactSupport (joint φ)) :
    ∫ z : ℝ × Space, inner ℝ (v z.1 z.2) (-(1 / P) • deriv (fun s => φ s z.2) z.1 - φ z.1 z.2
      - (1 / 2 : ℝ) • fderiv ℝ (φ z.1) z.2 z.2) =
      ∫ z : ℝ × Space, inner ℝ (transportPart P v z.1 z.2) (φ z.1 z.2) := by
  have hv1 : ContDiff ℝ 1 (joint v) := hv.of_le (by simp)
  have hφ1 : ContDiff ℝ 1 (joint φ) := hφ.of_le (by simp)
  have hVc : Continuous (joint v) := hv.continuous
  have hDV : Continuous (fderiv ℝ (joint v)) := hv.continuous_fderiv (by simp)
  have hVd : ∀ z, HasFDerivAt (joint v) (fderiv ℝ (joint v) z) z :=
    fun z => ((hv1.differentiable one_ne_zero) z).hasFDerivAt
  have hR : Integrable (fun z : ℝ × Space => inner ℝ (transportPart P v z.1 z.2) (φ z.1 z.2)) := by
    refine inner_integrable ?_ hφ.continuous hφc
    have h1 := (time_contDiff hv).continuous
    have h2 := ((grad_contDiff hv).continuous).clm_apply continuous_snd
    unfold transportPart
    exact ((h1.const_smul (1 / P)).add (hv.continuous.const_smul (1 / 2 : ℝ))).add
      (h2.const_smul (1 / 2 : ℝ))
  have X0 := ibp_zero (w := ((1 : ℝ), (0 : Space))) hVd hVc (hDV.clm_apply continuous_const) hφ1 hφc
  have Xk : ∀ k : Fin 3, _ := fun k => ibp_zero (w := ((0 : ℝ), unitVector k))
    (f := fun z => coord k z • joint v z)
    (f' := fun z => coord k z • fderiv ℝ (joint v) z + (coord k).smulRight (joint v z))
    (fun z => (coord k).hasFDerivAt.smul (hVd z)) ((coord k).continuous.smul hVc)
    (by
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply]
      exact ((coord k).continuous.smul (hDV.clm_apply continuous_const)).add
        (hVc.const_smul (coord k ((0 : ℝ), unitVector k))))
    hφ1 hφc
  have hI : Integrable (fun z : ℝ × Space =>
      -(1 / P) * (inner ℝ (joint v z) (fderiv ℝ (joint φ) z ((1 : ℝ), (0 : Space)))
        + inner ℝ (fderiv ℝ (joint v) z ((1 : ℝ), (0 : Space))) (joint φ z))
      - (1 / 2 : ℝ) * ∑ k : Fin 3,
        (inner ℝ (coord k z • joint v z) (fderiv ℝ (joint φ) z ((0 : ℝ), unitVector k))
          + inner ℝ ((coord k z • fderiv ℝ (joint v) z + (coord k).smulRight (joint v z))
            ((0 : ℝ), unitVector k)) (joint φ z))) :=
    (X0.1.const_mul _).sub ((integrable_finsetSum _ fun k _ => (Xk k).1).const_mul _)
  have hI0 : ∫ z : ℝ × Space,
      (-(1 / P) * (inner ℝ (joint v z) (fderiv ℝ (joint φ) z ((1 : ℝ), (0 : Space)))
        + inner ℝ (fderiv ℝ (joint v) z ((1 : ℝ), (0 : Space))) (joint φ z))
      - (1 / 2 : ℝ) * ∑ k : Fin 3,
        (inner ℝ (coord k z • joint v z) (fderiv ℝ (joint φ) z ((0 : ℝ), unitVector k))
          + inner ℝ ((coord k z • fderiv ℝ (joint v) z + (coord k).smulRight (joint v z))
            ((0 : ℝ), unitVector k)) (joint φ z))) = 0 := by
    rw [integral_sub (X0.1.const_mul _) ((integrable_finsetSum _ fun k _ => (Xk k).1).const_mul _),
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun k _ => (Xk k).1, X0.2,
      Finset.sum_eq_zero fun k _ => (Xk k).2]
    simp
  have hpt : ∀ z : ℝ × Space,
      inner ℝ (v z.1 z.2) (-(1 / P) • deriv (fun s => φ s z.2) z.1 - φ z.1 z.2
        - (1 / 2 : ℝ) • fderiv ℝ (φ z.1) z.2 z.2) =
      inner ℝ (transportPart P v z.1 z.2) (φ z.1 z.2) +
      (-(1 / P) * (inner ℝ (joint v z) (fderiv ℝ (joint φ) z ((1 : ℝ), (0 : Space)))
        + inner ℝ (fderiv ℝ (joint v) z ((1 : ℝ), (0 : Space))) (joint φ z))
      - (1 / 2 : ℝ) * ∑ k : Fin 3,
        (inner ℝ (coord k z • joint v z) (fderiv ℝ (joint φ) z ((0 : ℝ), unitVector k))
          + inner ℝ ((coord k z • fderiv ℝ (joint v) z + (coord k).smulRight (joint v z))
            ((0 : ℝ), unitVector k)) (joint φ z))) := by
    intro z
    have e1 := deriv_line hφ1 z.1 z.2
    have e2 := fderiv_slice_self hφ1 z
    have e3 := deriv_line hv1 z.1 z.2
    have e4 := fderiv_slice_self hv1 z
    simp only [Prod.mk.eta] at e1 e3
    unfold transportPart
    rw [e1, e2, e3, e4]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, coord_apply, Fin.sum_univ_three]
    change inner ℝ (joint v z) _ = inner ℝ _ (joint φ z) + _
    simp only [inner_add_left, inner_add_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    have u0 : ∀ k : Fin 3, (unitVector k) k = 1 := fun k => by simp [unitVector]
    simp only [joint, u0]
    ring
  rw [show (fun z : ℝ × Space => inner ℝ (v z.1 z.2) (-(1 / P) • deriv (fun s => φ s z.2) z.1
      - φ z.1 z.2 - (1 / 2 : ℝ) • fderiv ℝ (φ z.1) z.2 z.2)) = _ from funext hpt,
    integral_add hR hI, hI0, add_zero]

theorem transport_continuous {P : ℝ} {v : ℝ → Space → Space} (hv : ContDiff ℝ ∞ (joint v)) :
    Continuous (fun z : ℝ × Space => transportPart P v z.1 z.2) := by
  have h1 := (time_contDiff hv).continuous
  have h2 := ((grad_contDiff hv).continuous).clm_apply continuous_snd
  unfold transportPart
  exact ((h1.const_smul (1 / P)).add (hv.continuous.const_smul (1 / 2 : ℝ))).add
    (h2.const_smul (1 / 2 : ℝ))

theorem deriv_periodic {v : ℝ → Space → Space} (hv : IsTimePeriodic v) (σ : ℝ) (y : Space) :
    deriv (fun s => v s y) (σ + 1) = deriv (fun s => v s y) σ := by
  rw [← deriv_comp_add_const]
  congr 1
  funext s
  exact hv s y

theorem secondDeriv_weak {v : ℝ → Space → Space} (hs : ∀ σ, ContDiff ℝ ∞ (v σ)) (σ : ℝ) (j : Fin 3) :
    IsWeakGradient (fun y => gradField v σ y (unitVector j))
      (fun y => (secondDerivField v σ y).flip (unitVector j)) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ (v σ)) := (hs σ).fderiv_right infty_add_one_le_infty
  have hgj : ContDiff ℝ ∞ (fun y => fderiv ℝ (v σ) y (unitVector j)) := hd.clm_apply contDiff_const
  have h := isWeakGradient_of hgj
  have heq : fderiv ℝ (fun y => fderiv ℝ (v σ) y (unitVector j)) =
      fun y => (secondDerivField v σ y).flip (unitVector j) := by
    funext y
    rw [fderiv_clm_apply ((hd.differentiable (by simp)) y) (differentiableAt_const _)]
    simp [secondDerivField]
  rw [heq] at h
  exact h

end Internal.SmoothIsPerturbation

open Internal.SmoothIsPerturbation in
/-- A smooth perturbation is a perturbation with its classical derivatives
(`SmoothPerturbationIsPerturbationHolds`). That is, for every `P` and every `v` with
`IsSmoothPerturbation P v`, the fields `v`, `gradField v`, `secondDerivField v` and
`transportPart P v` satisfy `IsPerturbation` with period `P` and the empty set of symmetries. The
proof gives the fields of `IsPerturbation` one by one: the weak derivatives are `isWeakGradient_of`
and `secondDeriv_weak`, the transport identity is `transport_identity`, and the three finiteness
conditions over one period follow from those of the class with `matNorm_le` and `trace_sq_le`. -/
theorem smoothPerturbationIsPerturbationHolds_proof : SmoothPerturbationIsPerturbationHolds := by
  intro P v hv
  have hs : ContDiff ℝ ∞ (joint v) := hv.smooth
  have hslice : ∀ σ, ContDiff ℝ ∞ (v σ) := fun σ => slice_contDiff hs σ
  have hper : ∀ σ, v (σ + 1) = v σ := fun σ => funext fun y => hv.periodic σ y
  have hgrad : periodLIntegral (fun σ y => matSq (gradField v σ y)) < ⊤ := by
    refine lt_top_of_le (c := 3) (by norm_num) (fun σ y => ?_) (hv.derivatives_finite 1 le_rfl)
    rw [norm_iteratedFDeriv_one]
    exact matNorm_le _
  have hssp : periodLIntegral (fun σ y => ‖secondDerivTrace (secondDerivField v σ y)‖ ^ 2) < ⊤ := by
    refine lt_top_of_le (c := 9) (by norm_num) (fun σ y => ?_)
      (hv.derivatives_finite 2 (by norm_num))
    rw [norm_secondDeriv_eq]
    exact trace_sq_le _
  have hder : periodLIntegral (fun σ y => ‖transportPart P v σ y‖ ^ 2) < ⊤ := by
    refine lt_top_of_le (c := 1) (by norm_num) (fun σ y => ?_) (hv.transport_finite 0)
    rw [norm_iteratedFDeriv_zero, one_mul]
  exact
    { measurable_velocity := hs.continuous.aestronglyMeasurable
      measurable_gradient := (grad_contDiff hs).continuous.aestronglyMeasurable
      measurable_secondDeriv := (secondDeriv_contDiff hs).continuous.aestronglyMeasurable
      measurable_derivative := (transport_continuous hs).aestronglyMeasurable
      periodic_velocity := hv.periodic
      periodic_gradient := fun σ y => by simp only [gradField, hper σ]
      periodic_secondDeriv := fun σ y => by simp only [secondDerivField, hper σ]
      periodic_derivative := fun σ y => by
        unfold transportPart
        rw [deriv_periodic hv.periodic σ y, hper σ]
      weak_gradient := ae_of_all _ fun σ => isWeakGradient_of (hslice σ)
      weak_secondDeriv := ae_of_all _ fun σ j => secondDeriv_weak hslice σ j
      divergence_free := ae_of_all _ fun σ => ae_of_all _ fun y => hv.divergence_free σ y
      sixth_power := ae_of_all _ hv.sixth_power
      gradient_finite := hgrad
      sumSecondPartials_finite := hssp
      derivative_finite := hder
      transport := fun φ hφ => transport_identity hs hφ.1 hφ.2
      invariant := fun γ hγ => by simp at hγ }

end Coercive

end Breakdown
