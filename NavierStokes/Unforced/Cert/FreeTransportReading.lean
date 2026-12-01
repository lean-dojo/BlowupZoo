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
public import NavierStokes.Unforced.Cert.JointRepresentative
public import NavierStokes.Unforced.Cert.PeriodIntegral
public import NavierStokes.Unforced.Cert.SliceFields
public import NavierStokes.Unforced.Weak.VelocityWeakGradient
public import NavierStokes.Unforced.FreqTr.Realization
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic
public import PDE.Analysis.Lp.Functions
public import PDE.Analysis.MeasureTheory.Lintegral

/-!
# The transport part of the free equation and integration by parts for readings

The certificate needs the transport field `g = (1/P) ∂σv + v/2 + (y·∇)v/2` as a function on
`ℝ × ℝ³`, but the abstract setting has it only as a curve of `L²` fields.
`Breakdown.Cert.Internal.FreePerturbation.exists_transportPart` shows that every pair `(f, u)` has a
transport part: a measurable field of period one whose slices represent `transportCurve f u`. For a
reading `(v, G, H)`, `Breakdown.Cert.Internal.FreePerturbation.integral_matInner_eq` is the
integration by parts `∫ G : ∇φ = -∫ ⟨tr H, φ⟩`. `NavierStokes.Unforced.Cert.FreePerturbation` uses
the first, and `NavierStokes.Unforced.Cert.FreeTransport` and
`NavierStokes.Unforced.Cert.FreeTransportMild` the second.

## Motivation

For the solution `u` of the free problem with right side `f`, the certificate needs the field
`g = (1/P) ∂σv + v/2 + (y·∇)v/2` as a function on `ℝ × ℝ³`. In the abstract setting it is
only available as `f + Δv`, a curve of `L²` fields. This module defines it, picks a jointly
measurable representative and proves the integration by parts that relates the gradient and
the second derivative of a reading. It serves the free problem in the fixed point argument
from a certificate, in either form (question `unforced`); the chains certificate, coercive and
cell reach it.

## The idea

A reading `(v, G, H)` of `u` in `XX` gives the velocity, its weak gradient and its weak second
derivative as functions of `(σ, y)`, with `tr H = Δv` equal to minus the second part of `u`.
The curve `transportCurve f u` is `f` minus the second part of `u`, read as `L²` fields; a
transport part `g` is a measurable periodic field whose slices represent it, and one exists
because a square integrable curve of `L²` fields has a jointly measurable representative. Then
`g - tr H` has the slices of `f`. On each time slice the weak second derivative gives
`∫ G : ∇ψ = -∫ ⟨tr H, ψ⟩` for smooth compactly supported `ψ`, and integrating in time gives
the same identity on `ℝ × ℝ³`.

## Main results

* **definition** `Breakdown.Cert.Internal.FreePerturbation.transportCurve`: the element
  `toPhysH f - toPhysH (secondPart u)` of `L²` of the circle with values in `L²(ℝ³)`.
* **definition** `Breakdown.Cert.Internal.FreePerturbation.IsTransportPart`: `g` is measurable
  on `ℝ × ℝ³`, of period one, and `g(σ)` represents `transportCurve f u` at almost every `σ`.
* **definition** `Breakdown.Cert.Internal.FreePerturbation.fullField`: the field `g - tr H`.
* **general lemma** `Breakdown.Cert.Internal.FreePerturbation.exists_transportPart`: every pair
  `(f, u)` has a transport part.
* **general lemma** `Breakdown.Cert.Internal.FreePerturbation.fullField_slices`,
  `Breakdown.Cert.Internal.FreePerturbation.isPeriodicField_fullField`: for a reading of `u`
  and a transport part `g`, the field `g - tr H` equals `toPhysH (f(σ))` at almost every `σ`,
  and it is measurable, periodic and square integrable over a period.
* **general lemma** `Breakdown.Cert.Internal.FreePerturbation.slice_byParts`: if `H` is a weak
  derivative of the columns of `G` on `ℝ³` and `ψ` is smooth with compact support, then
  `∫ G : ∇ψ = -∫ ⟨tr H, ψ⟩`.
* **general lemma** `Breakdown.Cert.Internal.FreePerturbation.integral_matInner_eq`: for a reading
  and a smooth compactly supported `φ` on `ℝ × ℝ³`, `G : ∇φ` is integrable and
  `∫ G : ∇φ = -∫ ⟨tr H, φ⟩`.
* **general lemma** `Breakdown.Cert.Internal.FreePerturbation.column_ae_eq_partialX`: if `g` is a
  weak gradient of `f` and `f` is the velocity of `x` in `Freq.X` almost everywhere, then the column
  `i` of `g` is `partialX i x` almost everywhere.
* **general lemma** `Breakdown.Cert.Internal.FreePerturbation.sumSecondPartials_finite_of_reading`,
  `Breakdown.Cert.Internal.FreePerturbation.derivative_finite_of_transportPart`: `tr H` and a
  transport part are square integrable over a period.

The other 23 public declarations are slices and partial derivatives of test fields, sums of
norms of slices and coordinate identities.

## Relations

The representative comes from `NavierStokes.Unforced.Cert.JointRepresentative`, the fields of
a slice from `NavierStokes.Unforced.Cert.SliceFields`, and the weak gradient of the velocity
from `NavierStokes.Unforced.Weak.VelocityWeakGradient`. The module is used by
`NavierStokes.Unforced.Cert.FreeTransportMild`, `NavierStokes.Unforced.Cert.FreeTransport`,
`NavierStokes.Unforced.Cert.FreePerturbation` and the modules on the modulus of continuity in
time; `NavierStokes.Unforced.Cert.CoerciveDensityPassageCutoff` uses `slice_byParts`.

## What stays open

Nothing: the lemmas are proved as stated, for every reading. That a reading exists is
`Breakdown.Cert.ReadingExistsHolds`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.FreePerturbation

/-- The element `toPhysH f - toPhysH (secondPart u)` of `L²` of the circle with values in `L²(ℝ³)`.
-/
def transportCurve (f : HH) (u : XX) : Lp (α := UnitAddCircle) L2R 2 :=
  ContinuousLinearMap.compLpL 2 volume toPhysH f -
    ContinuousLinearMap.compLpL 2 volume (toPhysH.comp secondPart) u

/-- The property of `g` to be a transport part of `(f, u)`. It says that `g` is measurable on
`ℝ × ℝ³`, of period one, and that `g(σ)` represents `transportCurve f u` at almost every `σ`. -/
def IsTransportPart (f : HH) (u : XX) (g : ℝ → Space → Space) : Prop :=
  AEStronglyMeasurable (fun z : ℝ × Space => g z.1 z.2) volume ∧ IsTimePeriodic g ∧
    ∀ᵐ σ : ℝ, ((transportCurve f u (σ : UnitAddCircle) : L2R) : Space → Space) =ᵐ[volume] g σ

/-- Every pair `(f, u)` has a transport part: a field `g` with `IsTransportPart f u g`. Such a `g`
is measurable on `ℝ × ℝ³`, of period one, and `g(σ)` represents `transportCurve f u` at almost every
`σ`. -/
theorem exists_transportPart (f : HH) (u : XX) : ∃ g, IsTransportPart f u g :=
  exists_joint_representative (transportCurve f u)

/-- If `g` is a weak gradient of `f` and `f` is the velocity of `x` in `Freq.X` almost everywhere,
then the column `i` of `g` is `partialX i x` almost everywhere. -/
theorem column_ae_eq_partialX (x : X) {f : Space → Space} {g : Space → (Space →L[ℝ] Space)}
    (hg : IsWeakGradient f g) (hf : f =ᵐ[volume] (velocity x : Space → Space)) (i : Fin 3) :
    (fun y => g y (unitVector i)) =ᵐ[volume] (partialX i x : Space → Space) := by
  refine ae_eq_of_integral_contDiff_smul_eq (locallyIntegrable_column hg.2.1 i)
    ((Lp.memLp (partialX i x)).locallyIntegrable (by norm_num)) fun φ hφ hφc => ?_
  rw [hg.2.2 φ ⟨hφ, hφc⟩ i, WeakProfile.velocityWeakGradient_holds x φ ⟨hφ, hφc⟩ i]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf] with y hy
  rw [hy]

theorem lintegral_sum_slices {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F]
    (c : ι → Lp (α := Space) F 2) :
    ∫⁻ y, ENNReal.ofReal (∑ i, ‖(c i : Space → F) y‖ ^ 2) = ∑ i, ‖c i‖ₑ ^ 2 := by
  simp only [ofReal_sum_norm_sq]
  rw [lintegral_finsetSum' _ fun i _ => (Lp.aestronglyMeasurable (c i)).eNorm.pow_const 2]
  exact Finset.sum_congr rfl fun i _ => lintegral_enorm_sq_Lp (c i)

theorem lintegral_sum_curve {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    (c : ι → Lp (α := UnitAddCircle) E 2) :
    ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∑ i, ‖c i (σ : UnitAddCircle)‖ₑ ^ 2 < ⊤ := by
  have hm : ∀ i, AEMeasurable (fun t : UnitAddCircle => ‖c i t‖ₑ ^ 2) volume := fun i =>
    (Lp.aestronglyMeasurable (c i)).eNorm.pow_const 2
  have hs : AEMeasurable (fun t : UnitAddCircle => ∑ i, ‖c i t‖ₑ ^ 2) volume :=
    Finset.aemeasurable_fun_sum _ fun i _ => hm i
  have h1 := lintegral_Icc_coe_addCircle (fun t : UnitAddCircle => ∑ i, ‖c i t‖ₑ ^ 2)
  have h2 := lintegral_finsetSum' (μ := (volume : Measure UnitAddCircle)) Finset.univ fun i _ => hm i
  refine lt_of_eq_of_lt (h1.trans h2) (ENNReal.sum_lt_top.2 fun i _ => ?_)
  rw [lintegral_enorm_sq_Lp]
  exact ENNReal.pow_lt_top eNorm_lt_top

theorem periodLIntegral_lt_top_of_slices {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F]
    (c : ι → Lp (α := UnitAddCircle) (Lp (α := Space) F 2) 2) (q : ℝ → Space → ℝ)
    (h : ∀ᵐ σ : ℝ, ∀ᵐ y, q σ y = ∑ i, ‖((c i (σ : UnitAddCircle) : Lp (α := Space) F 2) : Space → F) y‖ ^ 2) :
    periodLIntegral q < ⊤ := by
  have hin : ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∫⁻ y, ENNReal.ofReal (q σ y) = ∑ i, ‖c i (σ : UnitAddCircle)‖ₑ ^ 2 := by
    refine ae_restrict_of_ae ?_
    filter_upwards [h] with σ hσ
    rw [← lintegral_sum_slices]
    exact lintegral_congr_ae (hσ.mono fun y hy => congrArg ENNReal.ofReal hy)
  unfold periodLIntegral
  rw [lintegral_congr_ae hin]
  exact lintegral_sum_curve c

theorem sumSecondPartials_finite_of_reading {u : XX} {v : VelField} {G : GradField} {H : SecondField}
    (hr : IsReadingOf u v G H) : periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2) < ⊤ := by
  refine periodLIntegral_lt_top_of_slices
    (fun _ : Unit => ContinuousLinearMap.compLpL 2 volume (toPhysH.comp secondPart) u) _ ?_
  have hc : ∀ᵐ σ : ℝ,
      (ContinuousLinearMap.compLpL 2 volume (toPhysH.comp secondPart) u (σ : UnitAddCircle) : L2R) =
        toPhysH (secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) :=
    (ae_coe_iff _).1 (ContinuousLinearMap.coeFn_compLpL _ u)
  filter_upwards [hr.trace_eq, hc] with σ h1 h2
  filter_upwards [h1] with y hy
  simp only [hy, h2, norm_neg, Finset.univ_unique, Finset.sum_singleton]

theorem derivative_finite_of_transportPart {f : HH} {u : XX} {g : ℝ → Space → Space}
    (hg : IsTransportPart f u g) : periodLIntegral (fun σ y => ‖g σ y‖ ^ 2) < ⊤ := by
  refine periodLIntegral_lt_top_of_slices (fun _ : Unit => transportCurve f u) _ ?_
  filter_upwards [hg.2.2] with σ h1
  filter_upwards [h1] with y hy
  simp only [hy, Finset.univ_unique, Finset.sum_singleton]

/-- The field `g - tr H`, that is `fun σ y => g σ y - secondDerivTrace (H σ y)`. -/
def fullField (g : ℝ → Space → Space) (H : SecondField) : ℝ → Space → Space :=
  fun σ y => g σ y - secondDerivTrace (H σ y)

theorem transportCurve_ae (f : HH) (u : XX) : ∀ᵐ σ : ℝ,
    (transportCurve f u (σ : UnitAddCircle) : L2R) =
      toPhysH ((f : UnitAddCircle → HBar) (σ : UnitAddCircle)) -
        toPhysH (secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) := by
  refine (ae_coe_iff (fun t => (transportCurve f u t : L2R) = toPhysH ((f : UnitAddCircle → HBar) t) -
    toPhysH (secondPart ((u : UnitAddCircle → XBar) t)))).1 ?_
  unfold transportCurve
  filter_upwards [Lp.coeFn_sub (ContinuousLinearMap.compLpL 2 volume toPhysH f)
      (ContinuousLinearMap.compLpL 2 volume (toPhysH.comp secondPart) u),
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := (volume : Measure UnitAddCircle)) toPhysH f,
    ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := (volume : Measure UnitAddCircle))
      (toPhysH.comp secondPart) u] with t a b c
  exact a.trans (congrArg₂ (· - ·) b c)

theorem sub_sub_neg_self (a b : Space) : a - b - -b = a := by
  abel

theorem fullField_slices {f : HH} {u : XX} {v : VelField} {G : GradField} {H : SecondField}
    (hr : IsReadingOf u v G H) {g : ℝ → Space → Space} (hg : IsTransportPart f u g) :
    ∀ᵐ σ : ℝ, fullField g H σ =ᵐ[volume]
      (toPhysH ((f : UnitAddCircle → HBar) (σ : UnitAddCircle)) : Space → Space) := by
  filter_upwards [hg.2.2, hr.trace_eq, transportCurve_ae f u] with σ h1 h2 h3
  filter_upwards [h1, h2, Lp.coeFn_sub (toPhysH ((f : UnitAddCircle → HBar) (σ : UnitAddCircle)))
    (toPhysH (secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))))] with y a b c
  have e1 : g σ y = (toPhysH ((f : UnitAddCircle → HBar) (σ : UnitAddCircle)) : Space → Space) y -
      (toPhysH (secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) : Space → Space) y :=
    a.symm.trans ((congrArg (fun w : L2R => (w : Space → Space) y) h3).trans c)
  exact (congrArg₂ (fun p q : Space => p - q) e1 b).trans (sub_sub_neg_self _ _)

theorem isPeriodicField_fullField {f : HH} {u : XX} {v : VelField} {G : GradField} {H : SecondField}
    (hr : IsReadingOf u v G H) {g : ℝ → Space → Space} (hg : IsTransportPart f u g) :
    IsPeriodicField (fullField g H) := by
  refine ⟨hg.1.sub (continuous_secondDerivTrace.comp_aestronglyMeasurable hr.measurable_second),
    fun σ y => by simp only [fullField, hg.2.1 σ y, hr.periodic_second σ y], ?_⟩
  refine periodLIntegral_lt_top_of_slices
    (fun _ : Unit => ContinuousLinearMap.compLpL 2 volume toPhysH f) _ ?_
  have hc : ∀ᵐ σ : ℝ, (ContinuousLinearMap.compLpL 2 volume toPhysH f (σ : UnitAddCircle) : L2R) =
      toPhysH ((f : UnitAddCircle → HBar) (σ : UnitAddCircle)) :=
    (ae_coe_iff _).1 (ContinuousLinearMap.coeFn_compLpL _ f)
  filter_upwards [fullField_slices hr hg, hc] with σ h1 h2
  filter_upwards [h1] with y hy
  simp only [hy, h2, Finset.univ_unique, Finset.sum_singleton]

theorem slice_terms_integrable {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hw : ∀ j : Fin 3, IsWeakGradient (fun y => G y (unitVector j)) (fun y => (H y).flip (unitVector j)))
    {ψ : Space → Space} (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ) (j k : Fin 3) :
    Integrable (fun y => ψ y k * H y (unitVector j) (unitVector j) k) ∧
      Integrable (fun y => fderiv ℝ ψ y (unitVector j) k * G y (unitVector j) k) := by
  have ht := isTestFunction_coord hψ hψs k
  have hi1 : Integrable (fun y => ψ y k • (H y).flip (unitVector j) (unitVector j)) :=
    (locallyIntegrable_column (hw j).2.1 j).integrable_smul_left_of_hasCompactSupport ht.1.continuous ht.2
  have hi2 : Integrable (fun y => fderiv ℝ (fun y => ψ y k) y (unitVector j) • G y (unitVector j)) :=
    (hw j).1.integrable_smul_left_of_hasCompactSupport
      ((ht.1.continuous_fderiv (by simp)).clm_apply continuous_const) (ht.2.fderiv_apply (𝕜 := ℝ) _)
  have e1 := (EuclideanSpace.proj k : Space →L[ℝ] ℝ).integrable_comp hi1
  have e2 := (EuclideanSpace.proj k : Space →L[ℝ] ℝ).integrable_comp hi2
  refine ⟨e1.congr (ae_of_all _ fun y => ?_), e2.congr (ae_of_all _ fun y => ?_)⟩
  · show (ψ y k • (H y).flip (unitVector j) (unitVector j)) k = _
    simp only [PiLp.smul_apply, smul_eq_mul, ContinuousLinearMap.flip_apply]
  · show (fderiv ℝ (fun y => ψ y k) y (unitVector j) • G y (unitVector j)) k = _
    simp only [PiLp.smul_apply, smul_eq_mul, coord_dir hψ]

/-- If `H` is a weak derivative of the columns of `G` on `ℝ³` and `ψ` is smooth with compact
support, then `∫ G : ∇ψ = -∫ ⟨tr H, ψ⟩`. -/
theorem slice_byParts {G : Space → (Space →L[ℝ] Space)} {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hw : ∀ j : Fin 3, IsWeakGradient (fun y => G y (unitVector j)) (fun y => (H y).flip (unitVector j)))
    {ψ : Space → Space} (hψ : ContDiff ℝ ∞ ψ) (hψs : HasCompactSupport ψ) :
    ∫ y, matInner (G y) (fderiv ℝ ψ y) = -∫ y, inner ℝ (secondDerivTrace (H y)) (ψ y) := by
  have hI := slice_terms_integrable hw hψ hψs
  have hl : (fun y => matInner (G y) (fderiv ℝ ψ y)) =
      fun y => ∑ j : Fin 3, ∑ k : Fin 3, fderiv ℝ ψ y (unitVector j) k * G y (unitVector j) k := by
    funext y
    simp only [matInner, inner_eq_sum, mul_comm]
  have hr : (fun y => inner ℝ (secondDerivTrace (H y)) (ψ y)) =
      fun y => ∑ j : Fin 3, ∑ k : Fin 3, ψ y k * H y (unitVector j) (unitVector j) k := by
    funext y
    rw [Finset.sum_comm]
    simp only [secondDerivTrace, inner_eq_sum, sum_coord_apply]
    exact Finset.sum_congr rfl fun x _ => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hl, hr, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hI j k).2,
    integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => (hI j k).1, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => (hI j k).2, integral_finsetSum _ fun k _ => (hI j k).1,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coord_by_parts hw hψ hψs j k, neg_neg]

theorem fderiv_slice {φ : ℝ → Space → Space} (hφ : ContDiff ℝ ∞ (fun z : ℝ × Space => φ z.1 z.2))
    (s : ℝ) (y : Space) : fderiv ℝ (φ s) y =
      (fderiv ℝ (fun z : ℝ × Space => φ z.1 z.2) (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ Space) := by
  have hd : DifferentiableAt ℝ (fun z : ℝ × Space => φ z.1 z.2) (s, y) := (hφ.differentiable (by simp)) _
  exact (hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right s y)).fderiv

theorem hasCompactSupport_slice {φ : ℝ → Space → Space}
    (hφ : HasCompactSupport (fun z : ℝ × Space => φ z.1 z.2)) (s : ℝ) : HasCompactSupport (φ s) := by
  refine HasCompactSupport.intro (hφ.isCompact.image continuous_snd) fun y hy => ?_
  refine image_eq_zero_of_notMem_tsupport (f := fun z : ℝ × Space => φ z.1 z.2) (x := (s, y)) fun ht => hy ?_
  exact ⟨(s, y), ht, rfl⟩

theorem partial_continuous {φ : ℝ → Space → Space} (hφ : ContDiff ℝ ∞ (fun z : ℝ × Space => φ z.1 z.2))
    (j : Fin 3) : Continuous (fun z : ℝ × Space => fderiv ℝ (φ z.1) z.2 (unitVector j)) := by
  have h : (fun z : ℝ × Space => fderiv ℝ (φ z.1) z.2 (unitVector j)) =
      fun z => fderiv ℝ (fun z : ℝ × Space => φ z.1 z.2) z (ContinuousLinearMap.inr ℝ ℝ Space (unitVector j)) := by
    funext z
    rw [fderiv_slice hφ z.1 z.2]
    rfl
  rw [h]
  exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem partial_hasCompactSupport {φ : ℝ → Space → Space}
    (hφ : ContDiff ℝ ∞ (fun z : ℝ × Space => φ z.1 z.2))
    (hφs : HasCompactSupport (fun z : ℝ × Space => φ z.1 z.2)) (j : Fin 3) :
    HasCompactSupport (fun z : ℝ × Space => fderiv ℝ (φ z.1) z.2 (unitVector j)) := by
  have h : (fun z : ℝ × Space => fderiv ℝ (φ z.1) z.2 (unitVector j)) =
      (fun L : ℝ × Space →L[ℝ] Space => L (ContinuousLinearMap.inr ℝ ℝ Space (unitVector j))) ∘
        fderiv ℝ (fun z : ℝ × Space => φ z.1 z.2) := by
    funext z
    rw [Function.comp_apply, fderiv_slice hφ z.1 z.2]
    rfl
  rw [h]
  exact (hφs.fderiv (𝕜 := ℝ)).comp_left (by simp)

theorem column_finite_of_reading {u : XX} {v : VelField} {G : GradField} {H : SecondField}
    (hr : IsReadingOf u v G H) (j : Fin 3) :
    periodLIntegral (fun σ y => ‖G σ y (unitVector j)‖ ^ 2) < ⊤ := by
  refine periodLIntegral_lt_top_of_slices
    (fun _ : Unit => ContinuousLinearMap.compLpL 2 volume ((partialX j).comp gradPart) u) _ ?_
  have hc : ∀ᵐ σ : ℝ,
      (ContinuousLinearMap.compLpL 2 volume ((partialX j).comp gradPart) u (σ : UnitAddCircle) : L2R) =
        partialX j (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) :=
    (ae_coe_iff _).1 (ContinuousLinearMap.coeFn_compLpL _ u)
  filter_upwards [hr.velocity_eq, hr.weak_gradient, hc] with σ h1 h2 h3
  filter_upwards [column_ae_eq_partialX _ h2 h1 j] with y hy
  simp only [hy, h3, Finset.univ_unique, Finset.sum_singleton]

/-- For a reading `(v, G, H)` of `u` and a smooth compactly supported `φ` on `ℝ × ℝ³`, `G : ∇φ` is
integrable and `∫ G : ∇φ = -∫ ⟨tr H, φ⟩`. -/
theorem integral_matInner_eq {u : XX} {v : VelField} {G : GradField} {H : SecondField}
    (hr : IsReadingOf u v G H) (φ : ℝ → Space → Space) (hφ : IsSpaceTimeTestVector φ) :
    Integrable (fun z : ℝ × Space => matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) ∧
      ∫ z : ℝ × Space, matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2) =
        -∫ z : ℝ × Space, inner ℝ (secondDerivTrace (H z.1 z.2)) (φ z.1 z.2) := by
  have hcol := column_finite_of_reading hr
  have hcm : ∀ j : Fin 3, AEStronglyMeasurable (fun z : ℝ × Space => G z.1 z.2 (unitVector j)) volume :=
    fun j => (ContinuousLinearMap.apply ℝ Space (unitVector j)).continuous.comp_aestronglyMeasurable
      hr.measurable_gradient
  have hint : ∀ j : Fin 3, Integrable (fun z : ℝ × Space =>
      inner ℝ (G z.1 z.2 (unitVector j)) (fderiv ℝ (φ z.1) z.2 (unitVector j))) := fun j =>
    integrable_inner_of_periodic (F := fun σ y => G σ y (unitVector j))
      (ψ := fun z => fderiv ℝ (φ z.1) z.2 (unitVector j)) (hcm j)
      (fun σ y => by simp only [hr.periodic_gradient σ y]) (hcol j) (partial_continuous hφ.1 j)
      (partial_hasCompactSupport hφ.1 hφ.2 j)
  have hfe : (fun z : ℝ × Space => matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) =
      fun z => ∑ j : Fin 3, inner ℝ (G z.1 z.2 (unitVector j)) (fderiv ℝ (φ z.1) z.2 (unitVector j)) := by
    funext z
    simp only [matInner]
  have hfi : Integrable (fun z : ℝ × Space => matInner (G z.1 z.2) (fderiv ℝ (φ z.1) z.2)) := by
    rw [hfe]
    exact integrable_finsetSum _ fun j _ => hint j
  refine ⟨hfi, ?_⟩
  have htr : Integrable (fun z : ℝ × Space => inner ℝ (secondDerivTrace (H z.1 z.2)) (φ z.1 z.2)) :=
    integrable_inner_of_periodic (F := fun σ y => secondDerivTrace (H σ y))
      (continuous_secondDerivTrace.comp_aestronglyMeasurable hr.measurable_second)
      (fun σ y => by simp only [hr.periodic_second σ y]) (sumSecondPartials_finite_of_reading hr)
      hφ.1.continuous hφ.2
  rw [Measure.volume_eq_prod] at hfi htr ⊢
  rw [integral_prod _ hfi, integral_prod _ htr, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hr.weak_second] with σ hσ
  exact slice_byParts hσ (contDiff_slice hφ.1 σ) (hasCompactSupport_slice hφ.2 σ)

end Internal.FreePerturbation

end Breakdown.Cert
