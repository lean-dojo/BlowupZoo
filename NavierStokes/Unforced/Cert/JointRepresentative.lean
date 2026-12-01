/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.Statement
public import PDE.Analysis.Lp.Functions
public import PDE.Analysis.MeasureTheory.Product.IteratedIntegral

/-!
# Curves of `L²` fields and jointly measurable functions of time and space

The certificate chain works in `L²` spaces on the circle with values in fields on `ℝ³`, while a
certificate speaks of functions of `(σ, y)`. `Breakdown.Cert.exists_joint_representative` gives
every `c` in `L²(circle; Lᵖ(ℝ³; F))`, with `F` complete and `1 ≤ p`, an almost everywhere strongly
measurable `f(σ, y)` of period one in `σ` with `c(σ) = f(σ, ·)` almost everywhere, for almost every
`σ`. `Breakdown.Cert.exists_curve_of_joint` goes back when `p = 2`, `F` has a countable base and
`∫₀¹∫ |f|²` is finite. `NavierStokes.Unforced.Cert.ReadingExists` uses the first and
`NavierStokes.Unforced.Cert.Convection` the second.

## Motivation

The spaces of the certificate chain are `L²` spaces on the circle of times with values in a
space of fields on `ℝ³`. The conditions of a certificate and the weak equation are about
functions of `(σ, y)`. This module passes between the two descriptions. It is a tool of the
fixed point of a certificate (question `unforced`), used in the chains certificate, coercive,
cell and fractional.

## The idea

An element `c` of `L²(circle; Lᵖ(ℝ³; F))` is a class of curves whose values are classes of
functions. Approximate `c` in `L¹` by simple functions with errors `4⁻ᵏ`; the simple functions
are jointly measurable and converge almost everywhere, which gives a jointly measurable
`h(t, y)` with `c(t) = h(t, ·)` for almost every `t`. Conversely, a jointly measurable `g`
with `∫∫ |g|² < ∞` defines a curve in `L²(μ; L²(ν))` with `‖c‖² = ∫∫ |g|²`; the curve is
measurable because its distance to each point of a dense sequence is measurable. On the
circle of times a field of period one in `σ` is a function of the class of `σ`.

## Main results

* **general lemma** `Breakdown.Cert.exists_joint_representative`: let `F` be a Banach space and
  `1 ≤ p`. Every `c` in `L²(circle; Lᵖ(ℝ³; F))` has a function `f(σ, y)` on `ℝ × ℝ³` that is
  almost everywhere strongly measurable, has period one in `σ`, and satisfies
  `c(σ) = f(σ, ·)` almost everywhere, for almost every `σ`.
* **general lemma** `Breakdown.Cert.exists_curve_of_joint`: let `F` be a normed group with a
  countable base. If `f(σ, y)` is almost everywhere strongly measurable on `ℝ × ℝ³`, has period one
  in `σ` and `∫₀¹∫ |f|² < ∞`, then some `c` in `L²(circle; L²(ℝ³; F))` has `c(σ) = f(σ, ·)` almost
  everywhere, for almost every `σ`, and `‖c‖² = ∫₀¹∫ |f|²`.
* **general lemma** `Breakdown.Cert.JointRepresentativeInternal.periodic_of_coe_eq`,
  `Breakdown.Cert.JointRepresentativeInternal.ae_coe_of_ae`: a field of period one takes the
  same value at two times with the same class on the circle; a property that holds almost
  everywhere on the circle holds at the class of almost every real number.

Two further lemmas, `joint_of_stronglyMeasurable` and `measurable_eLpNorm_two_slice`, are
steps of these proofs.

* **general lemma** `Breakdown.ofReal_sq_norm_Lp`, in the last section of the file: basic facts that
  several modules use. Each has its own docstring.

## Relations

The module imports only `NavierStokes.Unforced.Cert.Statement`, for `Breakdown.IsTimePeriodic`.
`Breakdown.Cert.exists_joint_representative` is used by
`NavierStokes.Unforced.Cert.ReadingExists`, `NavierStokes.Unforced.Cert.FreeTransportReading`,
`NavierStokes.Unforced.Cert.ExtendedAdjointEnclosure` and
`NavierStokes.Unforced.Cert.ExtendedAdjointPairing`. `Breakdown.Cert.exists_curve_of_joint`
is used by `NavierStokes.Unforced.Cert.Convection`, `NavierStokes.Unforced.Cert.Data`,
`NavierStokes.Unforced.Cert.HeldMapsTo`, `NavierStokes.Unforced.Cert.Invariance`,
`NavierStokes.Unforced.Cert.TestPairing`, `NavierStokes.Unforced.Cert.ExtendedConvection`
and `NavierStokes.Unforced.Cert.ExtendedData`.

The module uses the shared lemmas `PDE.Analysis.exists_stronglyMeasurable_joint_repr_Lp` of
`PDE.Analysis.MeasureTheory.Product.IteratedIntegral`, `PDE.Analysis.exists_Lp_Lp_of_lintegral_ne_top` and
`PDE.Analysis.sq_eLpNorm_two` of `PDE.Analysis.Lp.Functions`, and
`PDE.Analysis.measurable_of_dist_dense` of `PDE.Analysis.MeasureTheory.Measurability`.

## What stays open

Nothing: the lemmas are measure theory, they do not mention the equations, and they are
proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace Breakdown.Cert

namespace JointRepresentativeInternal

variable {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F]

theorem ae_coe_of_ae {P : AddCircle (1 : ℝ) → Prop} (h : ∀ᵐ a, P a) :
    ∀ᵐ σ : ℝ, P (σ : AddCircle (1 : ℝ)) := by
  have hn : ∀ n : ℤ, ∀ᵐ σ : ℝ ∂(volume.restrict (Ioc (n : ℝ) (n + 1))), P (σ : AddCircle (1 : ℝ)) :=
    fun n => (AddCircle.measurePreserving_mk (1 : ℝ) n).quasiMeasurePreserving.ae h
  have := (ae_restrict_iUnion_iff _ _).2 hn
  rwa [iUnion_Ioc_intCast, Measure.restrict_univ] at this

theorem periodic_of_coe_eq {F : Type*} {f : ℝ → Space → F} (hper : IsTimePeriodic f) {r σ : ℝ}
    (h : (r : AddCircle (1 : ℝ)) = σ) : f r = f σ := by
  have h0 : ((r - σ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 h0
  have hr : r = σ + n • (1 : ℝ) := by linarith
  funext y
  rw [hr]
  exact (Function.Periodic.zsmul (show Function.Periodic (fun s => f s y) 1 from
    fun s => hper s y) n) σ

end JointRepresentativeInternal

/-- Let `F` be a complete normed group and `1 ≤ p`. Every `c` in `L²(circle; Lᵖ(ℝ³; F))` has a
function `f(σ, y)` on `ℝ × ℝ³` that is almost everywhere strongly measurable, has period one in `σ`,
and satisfies `c(σ) = f(σ, ·)` almost everywhere, for almost every `σ`. -/
theorem exists_joint_representative {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : Lp (α := AddCircle (1 : ℝ)) (Lp (α := Space) F p) 2) :
    ∃ f : ℝ → Space → F, AEStronglyMeasurable (fun z : ℝ × Space => f z.1 z.2) volume ∧
      IsTimePeriodic f ∧ ∀ᵐ σ : ℝ, ((c (σ : AddCircle (1 : ℝ)) : Space → F) =ᵐ[volume] f σ) := by
  obtain ⟨h, hh, hae⟩ := exists_stronglyMeasurable_joint_repr_Lp (μ := volume)
    (ν := volume) ((Lp.memLp c).mono_exponent (by norm_num))
  refine ⟨fun σ y => h ((σ : AddCircle (1 : ℝ)), y), ?_, fun σ y => ?_,
    JointRepresentativeInternal.ae_coe_of_ae hae⟩
  · rw [Measure.volume_eq_prod]
    exact (hh.comp_measurable ((AddCircle.measurable_mk'.comp measurable_fst).prodMk
      measurable_snd)).aestronglyMeasurable
  · simp only [AddCircle.coe_add_period]

/-- Let `F` be a normed group with a countable base. If `f(σ, y)` is almost everywhere strongly
measurable on `ℝ × ℝ³`, has period one in `σ` and `∫₀¹∫ |f|² < ∞`, then some `c` in
`L²(circle; L²(ℝ³; F))` has `c(σ) = f(σ, ·)` almost everywhere, for almost every `σ`, and
`‖c‖² = ∫₀¹∫ |f|²`. -/
theorem exists_curve_of_joint {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F]
    (f : ℝ → Space → F) (hf : AEStronglyMeasurable (fun z : ℝ × Space => f z.1 z.2) volume)
    (hper : IsTimePeriodic f)
    (hfin : ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (‖f σ y‖ ^ 2) < ⊤) :
    ∃ c : Lp (α := AddCircle (1 : ℝ)) (Lp (α := Space) F 2) 2,
      (∀ᵐ σ : ℝ, ((c (σ : AddCircle (1 : ℝ)) : Space → F) =ᵐ[volume] f σ)) ∧
      ‖c‖ ^ 2 = (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (‖f σ y‖ ^ 2)).toReal := by
  have hI : Ioc (0 : ℝ) (0 + 1) = Ioc 0 1 := by rw [zero_add]
  have hg : AEStronglyMeasurable (fun z : ℝ × Space => f z.1 z.2)
      ((volume.restrict (Ioc (0 : ℝ) (0 + 1))).prod volume) := by
    have := hf.restrict (s := Ioc (0 : ℝ) (0 + 1) ×ˢ (univ : Set Space))
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at this
  have hconv : ∀ σ, ∫⁻ y, ENNReal.ofReal (‖f σ y‖ ^ 2) = ∫⁻ y, ‖f σ y‖ₑ ^ 2 := fun σ => by
    congr 1
    funext y
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hIcc : (∫⁻ σ in Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (‖f σ y‖ ^ 2)) =
      ∫⁻ σ in Ioc (0 : ℝ) (0 + 1), ∫⁻ y, ‖f σ y‖ₑ ^ 2 := by
    simp_rw [hconv, hI]
    exact setLIntegral_congr Ioc_ae_eq_Icc.symm
  obtain ⟨c0, hc0, hn⟩ := exists_Lp_Lp_of_lintegral_ne_top hg (by rw [← hIcc]; exact hfin.ne)
  have hrep : MeasurePreserving (fun a : AddCircle (1 : ℝ) => (AddCircle.equivIoc 1 0 a : ℝ))
      volume (volume.restrict (Ioc (0 : ℝ) (0 + 1))) :=
    (measurePreserving_subtype_coe measurableSet_Ioc).comp (AddCircle.measurePreserving_equivIoc 1)
  refine ⟨Lp.compMeasurePreserving _ hrep c0, ?_, ?_⟩
  · have h1 := Lp.coeFn_compMeasurePreserving c0 hrep
    have h2 := hrep.quasiMeasurePreserving.ae hc0
    filter_upwards [JointRepresentativeInternal.ae_coe_of_ae (h1.and h2)] with σ hσ
    rw [hσ.1]
    refine hσ.2.trans (EventuallyEq.of_eq ?_)
    exact JointRepresentativeInternal.periodic_of_coe_eq hper AddCircle.coe_equivIoc
  · rw [Lp.norm_compMeasurePreserving, hn, hIcc]

end Breakdown.Cert

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory Filter in
open scoped ContDiff ENNReal Topology in
/-- For `f` in `Lp E 2 μ`, with `E` a normed group,
`ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ`: the squared `L²` norm of `f`
is the lower integral of the squared pointwise norm. -/
theorem ofReal_sq_norm_Lp {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
    (f : Lp E 2 μ) : ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ := by
  rw [Lp.norm_def, ← ENNReal.toReal_pow,
    ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top f)),
    sq_eLpNorm_two _ _ (Lp.aestronglyMeasurable f)]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end Breakdown
