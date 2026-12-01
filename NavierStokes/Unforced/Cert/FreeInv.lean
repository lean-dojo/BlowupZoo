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
public import NavierStokes.Unforced.Cert.PeriodIntegral
public import NavierStokes.Unforced.Cert.DenseEnergyCurveBand
import PDE.Analysis.MeasureTheory.LpNorm
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.LinearAlgebra.InnerProduct
public import PDE.Analysis.LinearAlgebra.LinearMap
public import PDE.Analysis.MeasureTheory.Integral
public import PDE.Analysis.Scalar.Discrete

/-!
# The solution operator of the free linear problem and its energy estimate

The fixed point argument writes the perturbation as `u = freeInv P f`, the solution, periodic in
time, of the free problem `(1/P) ∂σu + u/2 + (y·∇)u/2 - Δu = f`. The main result is
`Breakdown.Cert.freeInvHolds_of`: if three propositions of the folder hold, then for every `P > 0`
this operator exists as a bounded map and `‖secondCLM (freeInv P f)‖² + (1/4) ‖gradCLM (freeInv P
f)‖² ≤ ‖f‖²`. `NavierStokes.Unforced.Cert.Main` and `NavierStokes.Unforced.Cert.ExtendedMain` use
it.

## Motivation

The fixed point argument writes the perturbation as `u = freeInv P f`, the solution of the free
problem `(1/P) ∂σu + u/2 + (y·∇)u/2 - Δu = f` that is periodic in time. Does this operator
exist as a bounded map from right sides to fields with two derivatives, and with which bound?
This module answers both. It serves the free problem in the fixed point argument that leads
from a certificate, in either form, to a weak profile (question `unforced`); the chains
certificate and cell reach it.

## The idea

The gradient part of the solution is given by a formula, `gradInv P f`, the integral of the
propagator against the shifted right side; what is missing is the second derivative. For right
sides in a dense subspace there is a field `k` that is the half-order multiplier `2π|ξ|` of
`gradInv P f` at almost every time, with an energy identity between two times. Over a full
period the boundary terms cancel and the identity reads `⟨f, k⟩ = ‖k‖² + ‖v‖²/4` with
`v = gradInv P f`. Hence `‖k‖² + ‖v‖²/4 ≤ ‖f‖ ‖k‖`, so `‖k‖ ≤ ‖f‖` and `‖v‖ ≤ 2‖f‖`. The pair
`(v, k)` is an element `u` of `XX`, and `u` is determined by `v` because the graph of the
multiplier is closed. So `f ↦ u` is linear and bounded on the dense subspace and extends to all
right sides, and the estimate `‖Δu‖² + ‖∇u‖²/4 ≤ ‖f‖²` passes to the closure.

## Main results

* **all** `Breakdown.Cert.freeInvHolds_of`: the proposition `FreeInvHolds`. For every `P > 0`
  there is a bounded operator `T : HH → XX` with `gradCLM (T f) = gradInv P f` for all `f`,
  and `‖secondCLM (freeInv P f)‖² + (1/4) ‖gradCLM (freeInv P f)‖² ≤ ‖f‖²` for all `f`.
  Hypotheses: `PropagatorBoundHolds`, `GradInvHolds`, `GraphClosedHolds`.
* **general lemma** `Breakdown.Cert.Internal.FreeInv.period_identity`: if the identity holds on
  `[0, 1]` for a curve with `c(1) = c(0)` that equals `v` almost everywhere, then
  `⟨f, k⟩ = ‖k‖² + ‖v‖²/4` in `L²` of the circle.
* **general lemma** `Breakdown.Cert.Internal.FreeInv.exists_xx_of_halfSsp`: two elements `v`, `k` of
  `HH` with `k(t)` the half-order multiplier of `v(t)` at almost every time are the gradient
  part and the second part of an element of `XX`.
* **general lemma** `Breakdown.Cert.Internal.FreeInv.gradCLM_injective`, `Breakdown.Cert.norm_XX_le`
  (in `NavierStokes.Unforced.Cert.Basic`): `gradCLM` is injective on `XX` (hypothesis
  `GraphClosedHolds`), and `‖u‖ ≤ ‖gradCLM u‖ + ‖secondCLM u‖`.
* **all** `Breakdown.Cert.Internal.FreeInv.freeInv_of_bound`: if some operator satisfies the
  specification and the estimate, then `freeInv P`, which is defined by a choice, does.

The other 16 public declarations are steps of these proofs.

## Relations

The dense subspace and its energy identity are
`Breakdown.Cert.exists_dense_energyCurve_band` of
`NavierStokes.Unforced.Cert.DenseEnergyCurveBand`. `Breakdown.Cert.freeInv` and
`Breakdown.Cert.gradInv` are defined in `NavierStokes.Unforced.Cert.Basic`; the hypotheses are
proved in `NavierStokes.Unforced.Cert.GradInvSpec` and
`NavierStokes.Unforced.Cert.HalfOrderGraphMem`. The theorem is used by
`NavierStokes.Unforced.Cert.FreeEnergyLocal` and, through the assemblies of
`Breakdown.certificate_orbit_proved` and `Breakdown.extended_certificate_orbit_proved`, by most
other nodes of the fixed point argument.

The module uses the shared lemmas `PDE.Analysis.exists_solution_map_of_dense_le_inner` of
`PDE.Analysis.LinearAlgebra.LinearMap`.

## What stays open

Nothing beyond the three hypotheses, which other modules prove without any assumption on a
certificate. `Breakdown.Cert.freeInv` is defined as a chosen operator with the default `0`; the
name is justified only after this theorem.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Filter Topology

noncomputable section

namespace Breakdown.Cert

open Freq


namespace Internal.FreeInv

theorem gradPart_injective (h2 : GraphClosedHolds) : Function.Injective gradPart := by
  intro q q' hqq
  have h' : IsHalfSspOf (gradPart q) (secondPart q') := by
    rw [hqq]
    exact h2 q'
  have hk : secondPart q = secondPart q' := Freq.halfSsp_unique (gradPart q) _ _ (h2 q) h'
  exact Subtype.ext ((WithLp.ext_iff 2).2 (Prod.ext hqq hk))

theorem gradCLM_injective (h2 : GraphClosedHolds) : Function.Injective gradCLM := by
  intro u u' huu
  apply Lp.ext
  filter_upwards [gradCLM_ae u, gradCLM_ae u'] with t ht ht'
  apply gradPart_injective h2
  have he := congrArg (fun w : HH => (w : UnitAddCircle → HBar) t) huu
  exact ht.symm.trans (he.trans ht')



theorem exists_freeInvSpec_bound (h2 : GraphClosedHolds) {P : ℝ} (D : Submodule ℝ HH)
    (hD : Dense (D : Set HH)) (hDu : ∀ f ∈ D, ∃ u : XX, gradCLM u = gradInv P f ∧
      ‖secondCLM u‖ ^ 2 + (1 / 4 : ℝ) * ‖gradCLM u‖ ^ 2 ≤ inner ℝ f (secondCLM u)) :
    ∃ T : HH →L[ℝ] XX, FreeInvSpec P T ∧ ∀ f : HH,
      ‖secondCLM (T f)‖ ^ 2 + (1 / 4 : ℝ) * ‖gradCLM (T f)‖ ^ 2 ≤ ‖f‖ ^ 2 :=
  exists_solution_map_of_dense_le_inner gradCLM secondCLM (gradInv P) (gradCLM_injective h2) norm_XX_le D hD hDu


theorem exists_pair_lift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ (WithLp 2 (E × E))) [K.HasOrthogonalProjection]
    (v k : UnitAddCircle → E) (hv : MemLp v 2 volume) (hk : MemLp k 2 volume)
    (hvk : ∀ᵐ t ∂(volume : Measure UnitAddCircle), WithLp.toLp 2 (v t, k t) ∈ K) :
    ∃ w : UnitAddCircle → K, MemLp w 2 volume ∧
      ∀ᵐ t ∂(volume : Measure UnitAddCircle), ((w t : K) : WithLp 2 (E × E)) = WithLp.toLp 2 (v t, k t) := by
  refine ⟨fun t => K.orthogonalProjectionOnto (WithLp.toLp 2 (v t, k t)), ?_, ?_⟩
  · have hmeas : AEStronglyMeasurable (fun t => K.orthogonalProjectionOnto (WithLp.toLp 2 (v t, k t))) volume :=
      (K.orthogonalProjectionOnto.continuous.comp
        (WithLp.prod_continuous_toLp 2 E E)).comp_aestronglyMeasurable
        (hv.aestronglyMeasurable.prodMk hk.aestronglyMeasurable)
    refine (hv.norm.add hk.norm).of_le hmeas (Filter.Eventually.of_forall fun t => ?_)
    rw [Pi.add_apply, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    refine (Submodule.norm_coe _).symm.le.trans ?_
    refine (K.norm_orthogonalProjectionOnto_apply_le _).trans ?_
    exact norm_toLp_two_prod_le_add _ _
  · filter_upwards [hvk] with t ht
    exact congrArg Subtype.val (K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, ht⟩)

/-- If a curve `c` with `c(1) = c(0)` equals `v` almost everywhere and satisfies the energy identity
on `[0, 1]`, then `⟨f, k⟩ = ‖k‖² + ‖v‖²/4`. The identity is `r (‖c(1)‖² - ‖c(0)‖²) = ∫₀¹ (⟨f(σ),
k(σ)⟩ - ‖k(σ)‖² - ‖c(σ)‖²/4) dσ` for a real `r`. Here `f`, `k`, `v` are in `L²` of the circle with
values in an inner product space, and the conclusion is in this `L²`. -/
theorem period_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f k v : Lp (α := UnitAddCircle) E 2) (c : ℝ → E) (r : ℝ) (hc1 : c 1 = c 0)
    (hcv : ∀ᵐ σ : ℝ, c σ = (v : UnitAddCircle → E) (σ : UnitAddCircle))
    (hid : r * (‖c 1‖ ^ 2 - ‖c 0‖ ^ 2) =
      ∫ σ in (0 : ℝ)..1, (inner ℝ ((f : UnitAddCircle → E) (σ : UnitAddCircle))
          ((k : UnitAddCircle → E) (σ : UnitAddCircle))
        - ‖(k : UnitAddCircle → E) (σ : UnitAddCircle)‖ ^ 2 - (1 / 4 : ℝ) * ‖c σ‖ ^ 2)) :
    inner ℝ f k = ‖k‖ ^ 2 + (1 / 4 : ℝ) * ‖v‖ ^ 2 := by
  have h0 : ∫ σ in (0 : ℝ)..1, (inner ℝ ((f : UnitAddCircle → E) (σ : UnitAddCircle))
          ((k : UnitAddCircle → E) (σ : UnitAddCircle))
        - ‖(k : UnitAddCircle → E) (σ : UnitAddCircle)‖ ^ 2 - (1 / 4 : ℝ) * ‖c σ‖ ^ 2) = 0 := by
    rw [← hid, hc1, sub_self, mul_zero]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at h0
  have hcongr : ∫ σ in Set.Icc (0 : ℝ) 1, (inner ℝ ((f : UnitAddCircle → E) (σ : UnitAddCircle))
          ((k : UnitAddCircle → E) (σ : UnitAddCircle))
        - ‖(k : UnitAddCircle → E) (σ : UnitAddCircle)‖ ^ 2 - (1 / 4 : ℝ) * ‖c σ‖ ^ 2) =
      ∫ σ in Set.Icc (0 : ℝ) 1, (fun t : UnitAddCircle => inner ℝ ((f : UnitAddCircle → E) t)
          ((k : UnitAddCircle → E) t) - ‖(k : UnitAddCircle → E) t‖ ^ 2
          - (1 / 4 : ℝ) * ‖(v : UnitAddCircle → E) t‖ ^ 2) (σ : UnitAddCircle) := by
    refine integral_congr_ae (ae_restrict_of_ae (hcv.mono fun σ h => ?_))
    simp only
    rw [h]
  have hH : ∫ t : UnitAddCircle, (inner ℝ ((f : UnitAddCircle → E) t) ((k : UnitAddCircle → E) t)
      - ‖(k : UnitAddCircle → E) t‖ ^ 2 - (1 / 4 : ℝ) * ‖(v : UnitAddCircle → E) t‖ ^ 2) = 0 :=
    (integral_Icc_coe_addCircle _).symm.trans (hcongr.symm.trans h0)
  have hi1 : Integrable (fun t => inner ℝ ((f : UnitAddCircle → E) t) ((k : UnitAddCircle → E) t))
      volume := L2.integrable_inner f k
  have hi2 : Integrable (fun t => ‖(k : UnitAddCircle → E) t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable k)).1 (Lp.memLp k)
  have hi3 : Integrable (fun t => ‖(v : UnitAddCircle → E) t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  have hi12 : Integrable (fun t => inner ℝ ((f : UnitAddCircle → E) t) ((k : UnitAddCircle → E) t)
      - ‖(k : UnitAddCircle → E) t‖ ^ 2) volume := hi1.sub hi2
  have hi3' : Integrable (fun t => (1 / 4 : ℝ) * ‖(v : UnitAddCircle → E) t‖ ^ 2) volume :=
    hi3.const_mul _
  rw [integral_sub hi12 hi3', integral_sub hi1 hi2, integral_const_mul] at hH
  rw [L2.inner_def, MeasureTheory.Lp.norm_sq_eq_integral_norm_sq k, MeasureTheory.Lp.norm_sq_eq_integral_norm_sq v]
  linarith

/-- Two elements `v`, `k` of `HH` with `IsHalfSspOf (v t) (k t)` at almost every time `t` are the
gradient part and the second part of an element of `XX`. Here `IsHalfSspOf g h` says that `h` is
`2π |ξ|` times `g` on the Fourier side. -/
theorem exists_xx_of_halfSsp (v k : HH)
    (hvk : ∀ᵐ t ∂(volume : Measure UnitAddCircle),
      IsHalfSspOf ((v : UnitAddCircle → HBar) t) ((k : UnitAddCircle → HBar) t)) :
    ∃ u : XX, gradCLM u = v ∧ secondCLM u = k :=
  (exists_pair_lift halfOrderGraph (v : UnitAddCircle → HBar)
    (k : UnitAddCircle → HBar) (Lp.memLp v) (Lp.memLp k) (hvk.mono fun t ht =>
      Submodule.le_topologicalClosure _ (Submodule.subset_span ht))).elim fun w hw =>
  ⟨hw.1.toLp w, Lp.ext (by
    filter_upwards [gradCLM_ae (hw.1.toLp w), hw.1.coeFn_toLp, hw.2] with t h1 h2 h3
    exact h1.trans ((congrArg gradPart h2).trans (congrArg WithLp.fst h3))),
   Lp.ext (by
    filter_upwards [secondCLM_ae (hw.1.toLp w), hw.1.coeFn_toLp, hw.2] with t h1 h2 h3
    exact h1.trans ((congrArg secondPart h2).trans (congrArg WithLp.snd h3)))⟩

theorem second_of_curve {P : ℝ} (f : HH)
    (hxx : ∀ k : HH, (∀ᵐ t ∂(volume : Measure UnitAddCircle),
      IsHalfSspOf ((gradInv P f : UnitAddCircle → HBar) t) ((k : UnitAddCircle → HBar) t)) →
      ∃ u : XX, gradCLM u = gradInv P f ∧ secondCLM u = k)
    (hc : ∃ (k : HH) (c : ℝ → Freq.X),
      Continuous c ∧ (∀ σ, c (σ + 1) = c σ) ∧
      (∀ᵐ σ : ℝ, c σ = (gradInv P f : UnitAddCircle → HBar) (σ : UnitAddCircle)) ∧
      (∀ᵐ t : UnitAddCircle, IsHalfSspOf ((gradInv P f : UnitAddCircle → HBar) t)
        ((k : UnitAddCircle → HBar) t)) ∧
      ∀ a b : ℝ, a ≤ b → (1 / (2 * P)) * (‖c b‖ ^ 2 - ‖c a‖ ^ 2) =
        ∫ σ in a..b, (inner ℝ ((f : UnitAddCircle → HBar) (σ : UnitAddCircle))
            ((k : UnitAddCircle → HBar) (σ : UnitAddCircle))
          - ‖(k : UnitAddCircle → HBar) (σ : UnitAddCircle)‖ ^ 2 - (1 / 4 : ℝ) * ‖c σ‖ ^ 2)) :
    ∃ u : XX, gradCLM u = gradInv P f ∧
      ‖secondCLM u‖ ^ 2 + (1 / 4 : ℝ) * ‖gradCLM u‖ ^ 2 ≤ inner ℝ f (secondCLM u) :=
  hc.elim fun k hk => hk.elim fun c hc' => (hxx k hc'.2.2.2.1).elim fun u hu =>
    ⟨u, hu.1, norm_sq_add_le_inner_of_eq f (secondCLM u) (gradCLM u) k (gradInv P f) hu.2 hu.1
      (period_identity f k (gradInv P f) c (1 / (2 * P))
        ((congrArg c (zero_add (1 : ℝ)).symm).trans (hc'.2.1 0)) hc'.2.2.1
        (hc'.2.2.2.2 0 1 zero_le_one))⟩

theorem exists_dense_second (h0 : PropagatorBoundHolds) (h1 : GradInvHolds)
    (h2 : GraphClosedHolds) {P : ℝ} (hP : 0 < P) :
    ∃ D : Submodule ℝ HH, Dense (D : Set HH) ∧ ∀ f ∈ D, ∃ u : XX, gradCLM u = gradInv P f ∧
      ‖secondCLM u‖ ^ 2 + (1 / 4 : ℝ) * ‖gradCLM u‖ ^ 2 ≤ inner ℝ f (secondCLM u) :=
  (Breakdown.Cert.exists_dense_energyCurve_band h0 h1 h2 hP).elim fun D hD =>
    ⟨D, hD.1, fun f hf => second_of_curve f (exists_xx_of_halfSsp (gradInv P f)) (hD.2 f hf)⟩

/-- The free problem has a bounded solution operator `T : HH → XX` that satisfies the energy
estimate. If `PropagatorBoundHolds`, `GradInvHolds` and `GraphClosedHolds` hold and `P > 0`, there
is `T` with `gradCLM (T f) = gradInv P f` and `‖secondCLM (T f)‖² + (1/4) ‖gradCLM (T f)‖² ≤ ‖f‖²`
for all `f`. The proof takes the dense subspace of `exists_dense_second`, on which the left side is
at most `⟨f, secondCLM u⟩`, and extends the solution map to all of `HH` by
`exists_freeInvSpec_bound`. -/
theorem exists_freeInv_bound (h0 : PropagatorBoundHolds) (h1 : GradInvHolds)
    (h2 : GraphClosedHolds) {P : ℝ} (hP : 0 < P) :
    ∃ T : HH →L[ℝ] XX, FreeInvSpec P T ∧ ∀ f : HH,
      ‖secondCLM (T f)‖ ^ 2 + (1 / 4 : ℝ) * ‖gradCLM (T f)‖ ^ 2 ≤ ‖f‖ ^ 2 :=
  (exists_dense_second h0 h1 h2 hP).elim fun D hD => exists_freeInvSpec_bound h2 D hD.1 hD.2

/-- If `GraphClosedHolds` holds and some operator has `FreeInvSpec P` and the energy estimate, then
`freeInv P`, which is defined by a choice, has the estimate. The estimate for `T` is
`‖secondCLM (T f)‖² + (1/4) ‖gradCLM (T f)‖² ≤ ‖f‖²` for all `f` in `HH`. The conclusion also
restates that an operator with `FreeInvSpec P` exists. -/
theorem freeInv_of_bound (h2 : GraphClosedHolds) (P : ℝ)
    (hT : ∃ T : HH →L[ℝ] XX, FreeInvSpec P T ∧ ∀ f : HH,
      ‖secondCLM (T f)‖ ^ 2 + (1 / 4 : ℝ) * ‖gradCLM (T f)‖ ^ 2 ≤ ‖f‖ ^ 2) :
    (∃ T, FreeInvSpec P T) ∧ ∀ f : HH,
      ‖secondCLM (freeInv P f)‖ ^ 2 + (1 / 4 : ℝ) * ‖gradCLM (freeInv P f)‖ ^ 2 ≤ ‖f‖ ^ 2 :=
  hT.elim fun T hT' => ⟨⟨T, hT'.1⟩, norm_sq_add_le_of_injective gradCLM secondCLM (gradInv P)
    (gradCLM_injective h2) (freeInv P) T (dite_choose_spec_of_exists ⟨T, hT'.1⟩) hT'.1 hT'.2⟩

end Internal.FreeInv

open Internal.FreeInv

/-- The solution operator `freeInv P` of the free problem exists and satisfies the energy estimate.
If `PropagatorBoundHolds`, `GradInvHolds` and `GraphClosedHolds` hold, then `FreeInvHolds`: for
every `P > 0` some bounded `T : HH → XX` has `gradCLM (T f) = gradInv P f` for all `f`, and
`‖secondCLM (freeInv P f)‖² + (1/4) ‖gradCLM (freeInv P f)‖² ≤ ‖f‖²`. The proof is
`freeInv_of_bound` applied to `exists_freeInv_bound`: the chosen operator `freeInv P` inherits the
estimate because `gradCLM` is injective. -/
theorem freeInvHolds_of (h0 : PropagatorBoundHolds) (h1 : GradInvHolds) (h2 : GraphClosedHolds) :
    FreeInvHolds := fun P hP => freeInv_of_bound h2 P (exists_freeInv_bound h0 h1 h2 hP)

end Breakdown.Cert
