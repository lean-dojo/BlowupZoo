/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.Nonuniqueness
public import NavierStokes.Nonuniqueness.Exact.Comparator.Definitions
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import PDE.Analysis.Lp.Functions
import PDE.FDeriv.Operators
import PDE.Fluid.Incompressible.DistributionalDivergence
import PDE.Fluid.NavierStokes.Stationary.SolenoidalDensity
import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity

/-!
# Solution of the Comparator challenge `NavierStokesNonuniquenessExact`

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Theorem 1 (p. 1) and Theorem 2
(p. 4), as the statement file `ComparatorChallenges/NavierStokesNonuniquenessExact.lean` states
them from the text of v3 alone.

## Motivation

The paper-exact proof states its two theorems with the definitions of the library
(`November.exists_lerayHopfFamily_bogovskii`, `November.exists_profileEigenpair`): level 8's
`LerayHopfFamily`, the Sobolev space `H¹(ℝ³)` of PDEAtlas and the weak equations of the
nonuniqueness folder of PDEAtlas. Do they prove the theorems as a reader of v3 would state them
with Mathlib alone, so that Comparator can check them?

## The idea

Yes, with bridges between the two sets of definitions, and with nothing assumed.

* Theorem 1. `LerayHopfFamily` has the readings of the statement file, so most clauses are the
  same proposition, or the same after unfolding where the statement file repeats level 8's
  predicates in its own namespace (`isSuitable`). Definition 1 of the statement file asks for
  `u(t) ∈ L²` at almost every `t`, which the library's spaces leave implicit: the energy
  inequality bounds the `L²` norm of `u(t)` at every `t ∈ [0, T)` (`isLerayHopf`). The
  condition (1.3) of the statement file, a finite mixed norm on every compact subset of
  `[0, T)`, gives the library's, on every `(0, T')` with `T' < T` (`isProdiSerrin`), so the
  negation passes the other way.
* Theorem 2. The profile `Ũ` is smooth, so it is in `H¹_loc` with its classical gradient
  (`memH1Loc`), and its distributional divergence vanishes at every point. The eigenfunction is
  the representative of `ṽ ∈ H¹(ℝ³)³`, with the representatives of the weak partial derivatives
  (`memH1`); it is not zero almost everywhere because the representative determines the element
  (`representative_ne_zero`). The first equation of (1.12) is the library's weak profile equation
  with Mathlib's Laplacian. The second is the library's weak eigenvalue equation after four
  families of integrations by parts against smooth compactly supported functions, each the weak
  derivative identity of `ṽ` (`integrable_and_integral_eq_zero`), and one use of `div ṽ = 0`
  (`isWeakEigenpair`). The far field and (1.8) are the library's for an `A` of degree zero, since
  `A(x/|x|) = A(x)` (`farField_eq`).

## Main results

* `NavierStokes.nonuniqueness_exact` (**one example**, the data of November 2026): the
  proposition `StatementExact` of the statement file, Theorems 1 and 2 as v3 prints them, with
  the last sentence of Theorem 1. Comparator checks this theorem.
* `theoremOne`, `theoremTwo` (**one example**): the two conjuncts.
* `theoremOne_of_lerayHopfFamily` (**all** data and sequences with `LerayHopfFamily` that miss
  the library's (1.3) on every `[0, T)`) and `theoremTwo_of_profileEigenpair` (**all** tuples
  with the library's conclusion of Theorem 2 and `ṽ ≠ 0`): the two theorems of the statement file.
* `isLerayHopf`, `isProdiSerrin`, `isWeakProfile`, `isWeakEigenpair`, `memH1`, `memH1Loc`
  (**all**): the bridges, clause by clause.

## Relations

Uses `November.exists_lerayHopfFamily_bogovskii` and `November.exists_profileEigenpair`
(`Exact/Candidates/Nonuniqueness.lean`), and from PDEAtlas the weak derivative identities of
`Stationary.representative` and the injectivity of the base coordinate of `W^{1,2}`. The
definitions of the statement file are copied in `Exact/Comparator/Definitions.lean`; five of them
are level 8's predicates of `NavierStokes.Nonuniqueness.Statement` after unfolding. Nothing uses
this module.
-/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ContDiff ENNReal Laplacian RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact.Comparator

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

/-! ### Theorem 1 -/

/-- **Definition 1 of the library gives Definition 1 of the statement file.** A Leray–Hopf
solution in the sense of `NavierStokes.Nonuniqueness.IsLerayHopf` is one in the sense of
`Printed.IsLerayHopf`. Every field but `memLp_two` is a field of the library's definition. For
`u(t) ∈ L²` at almost every `t`: the slices of `u` are measurable for almost every `t`, and the
energy inequality bounds `‖u(t)‖_{L²}` by `‖u₀‖_{L²}` at every `t ∈ [0, T)`. -/
theorem isLerayHopf {T : ℝ} {u₀ : ℝ^3 → ℝ^3} {u : ℝ → ℝ^3 → ℝ^3}
    {G : ℝ → ℝ^3 → Fin 3 → ℝ^3} (h : Nonuniqueness.IsLerayHopf T u₀ u G) :
    Printed.IsLerayHopf T u₀ u G where
  aestronglyMeasurable := h.aestronglyMeasurable
  aestronglyMeasurable_gradient := h.aestronglyMeasurable_gradient
  memLp_two := by
    have hu := h.aestronglyMeasurable
    rw [show (volume : Measure (ℝ × ℝ^3)).restrict (Ioo 0 T ×ˢ univ) =
        (volume.restrict (Ioo 0 T)).prod volume by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]] at hu
    filter_upwards [hu.prodMk_left, ae_restrict_mem measurableSet_Ioo] with t ht htm
    have ht' : AEStronglyMeasurable (u t) volume := ht
    refine memLp_iff.mpr ?_
    -- The energy inequality at `t`, without its dissipation.
    have hE := (le_add_right le_rfl).trans (h.energyInequality t ⟨htm.1.le, htm.2⟩)
    rw [ENNReal.mul_le_mul_iff_right (by simp) (by simp),
      ← PDE.Analysis.sq_eLpNorm_two _ _ ht',
      ← PDE.Analysis.sq_eLpNorm_two _ _ h.memLp_datum.aestronglyMeasurable] at hE
    exact lt_of_le_of_lt ((ENNReal.pow_le_pow_left_iff two_ne_zero).mp hE)
      h.memLp_datum.eLpNorm_lt_top
  divergenceFree := h.divergenceFree
  weakGradient := h.weakGradient
  weakForm := h.weakForm
  energyInequality := h.energyInequality

/-- **Remark 1 of the library is Remark 1 of the statement file**: `LerayHopf.IsSuitable` of
`NavierStokes.Nonuniqueness.Statement` and `Printed.IsSuitable` have the same fields, word for
word. -/
theorem isSuitable {T : ℝ} {u : ℝ → ℝ^3 → ℝ^3} {p : ℝ → ℝ^3 → ℝ} {G : ℝ → ℝ^3 → Fin 3 → ℝ^3}
    (h : LerayHopf.IsSuitable T u p G) : Printed.IsSuitable T u p G :=
  ⟨h.memLp_pressure, h.navierStokes, h.localEnergyInequality⟩

/-- **The condition (1.3) of the statement file gives the library's.** A mixed norm that is
finite on every compact subset of `[0, T)` is finite on `(0, T')` for every `T' < T`, which lies
in the compact `[0, T']`. -/
theorem isProdiSerrin {T : ℝ} {u : ℝ → ℝ^3 → ℝ^3} (h : Printed.IsProdiSerrin T u) :
    IsProdiSerrin T u := by
  obtain ⟨q, s, hq, hs, hqs, hK⟩ := h
  exact ⟨q, s, hq, hs, hqs, fun T' hT' ↦ lt_of_le_of_lt
    (eLpNorm_mono_measure _ (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))
    (hK _ isCompact_Icc (Icc_subset_Ico_right hT'.2))⟩

/-- **Theorem 1 of the statement file from the library's Theorem 1.** A datum and a sequence of
velocities with level 8's `LerayHopfFamily`, none of which satisfies the library's condition (1.3)
on any `[0, T)`, give `Printed.TheoremOne`: the clauses of `LerayHopfFamily` are the statement
file's, with its Definition 1 from the library's (`isLerayHopf`) and its (1.3) giving the
library's (`isProdiSerrin`). The weak gradients and the pressures are those of `LerayHopfFamily`. -/
theorem theoremOne_of_lerayHopfFamily {u₀ : ℝ^3 → ℝ^3} {u : ℕ → ℝ → ℝ^3 → ℝ^3}
    (hF : LerayHopfFamily u₀ u) (hPS : ∀ (n : ℕ) (T : ℝ), 0 < T → ¬IsProdiSerrin T (u n)) :
    Printed.TheoremOne := by
  have hs := hF.suitableLerayHopf
  simp only [IsSuitableLerayHopf] at hs
  choose G p hG hp using hs
  exact ⟨u₀, hF.hasCompactSupport_datum, hF.divergenceFree_datum, hF.contDiffOn_datum,
    hF.memLp_datum, u, p, G, fun n ↦ ⟨isLerayHopf (hG n), isSuitable (hp n), hF.contDiffOn n,
      hF.mixedNorm n, fun T hT hps ↦ hPS n T hT (isProdiSerrin hps)⟩, hF.distinct⟩

/-! ### Theorem 2: the definitions -/

/-- PDEAtlas's distributional divergence-freeness gives the statement file's. -/
theorem isDivergenceFree {f : ℝ^3 → ℝ^3}
    (h : IncompressibleFlow.DistributionallyDivergenceFree f) : Printed.IsDivergenceFree f := by
  intro φ hφ hφc
  simpa [IncompressibleFlow.weakDivergencePairing,
    IncompressibleFlow.weakDivergencePairingDensity] using (h φ hφ hφc).2

/-- At a point where `φ` is differentiable, the divergence of the statement file is PDEAtlas's
coordinate divergence. -/
theorem divergence_eq {φ : ℝ^3 → ℝ^3} {x : ℝ^3} (hφ : DifferentiableAt ℝ φ x) :
    Printed.divergence φ x = PDE.divergence φ x :=
  Finset.sum_congr rfl fun i _ ↦ PDE.partialDeriv_apply i i hφ

/-- A test field of the statement file is a solenoidal test field of PDEAtlas. -/
theorem isSolenoidalTestField {φ : ℝ^3 → ℝ^3} (h : Printed.IsTestField φ) :
    IsSolenoidalTestField φ :=
  ⟨h.1, h.2.1, fun x ↦ (divergence_eq (h.1.differentiable (by simp) x)).symm.trans (h.2.2 x)⟩

/-- For a smooth field, Mathlib's Laplacian is PDEAtlas's coordinate Laplacian. -/
theorem laplacian_eq {φ : ℝ^3 → ℝ^3} (hφ : ContDiff ℝ ∞ φ) (x : ℝ^3) :
    Δ φ x = PDE.laplacian φ x :=
  ((hφ.of_le (by simp)).contDiffAt).coordinate_laplacian_eq_laplacian.symm

/-- A continuous function is square integrable on every compact set. -/
theorem memLp_two_restrict {E : Type*} [NormedAddCommGroup E] {f : ℝ^3 → E} (hf : Continuous f)
    {K : Set (ℝ^3)} (hK : IsCompact K) : MemLp f 2 (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall hC))

/-- **A smooth field is in `H¹_loc`**, with its classical partial derivatives as weak gradient:
`∫ φ ∂ⱼU = -∫ (∂ⱼφ) U` is Mathlib's integration by parts, and continuous functions are square
integrable on compact sets. -/
theorem memH1Loc {U : ℝ^3 → ℝ^3} (hU : ContDiff ℝ ∞ U) : Printed.MemH1Loc U := by
  refine ⟨fun x j ↦ Printed.partialDeriv j U x, fun φ hφ hφc j ↦ ?_, fun K hK ↦
    ⟨memLp_two_restrict hU.continuous hK,
      fun j ↦ memLp_two_restrict (hU.partialDeriv j (k := 0)).continuous hK⟩⟩
  have hdφ : Continuous fun x ↦ fderiv ℝ φ x (EuclideanSpace.single j 1) :=
    (hφ.partialDeriv j (k := 0)).continuous
  have hdU : Continuous fun x ↦ fderiv ℝ U x (EuclideanSpace.single j 1) :=
    (hU.partialDeriv j (k := 0)).continuous
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    ((hdφ.smul hU.continuous).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) _).smul_right)
    ((hφ.continuous.smul hdU).integrable_of_hasCompactSupport hφc.smul_right)
    ((hφ.continuous.smul hU.continuous).integrable_of_hasCompactSupport hφc.smul_right)
    (fun x _ ↦ hφ.differentiable (by simp) x) (fun x _ ↦ hU.differentiable (by simp) x)

/-- The weak partial derivatives of `w ∈ H¹(ℝ³)³` as vectors: the `i`th coordinate of
`gradientVector w x j` is the representative of `∂ⱼwᵢ` at `x`. -/
def gradientVector (w : H) (x : ℝ^3) (j : Fin 3) : ℝ^3 :=
  WithLp.toLp 2 fun i ↦ Stationary.gradientRepresentative w x i j

/-- **The representative of `w ∈ H¹(ℝ³)³` is in `H¹`** in the sense of the statement file, with
weak gradient `gradientVector w`: componentwise this is the weak derivative identity of PDEAtlas,
and both fields are square integrable. -/
theorem memH1 (w : H) : Printed.MemH1 (Stationary.representative w) := by
  refine ⟨gradientVector w, fun φ hφ hφc j ↦ ?_, Stationary.memLp_representative w,
    fun j ↦ memLp_piLp_iff.mpr fun i ↦ Stationary.memLp_gradientRepresentative w i j⟩
  have hφ2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hdφ2 : MemLp (fun x ↦ Printed.partialDeriv j φ x) 2 volume :=
    (hφ.partialDeriv j (k := 0)).continuous.memLp_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) _)
  have hv (i : Fin 3) : MemLp (fun x ↦ Stationary.representative w x i) 2 volume :=
    memLp_piLp_iff.mp (Stationary.memLp_representative w) i
  have h1 (i : Fin 3) : Integrable fun x ↦ (φ x • gradientVector w x j) i :=
    hφ2.integrable_mul (Stationary.memLp_gradientRepresentative w i j)
  have h2 (i : Fin 3) :
      Integrable fun x ↦ (Printed.partialDeriv j φ x • Stationary.representative w x) i :=
    hdφ2.integrable_mul (hv i)
  ext i
  rw [WithLp.ofLp_neg, Pi.neg_apply, eval_integral_piLp h1, eval_integral_piLp h2]
  have hibp := Stationary.integral_representative_mul_partialDeriv w i j hφ hφc
  simp only [gradientVector, PiLp.smul_apply, smul_eq_mul]
  rw [show (fun x ↦ Printed.partialDeriv j φ x * Stationary.representative w x i) =
      fun x ↦ Stationary.representative w x i * ∂[j] φ x from funext fun x ↦ mul_comm _ _, hibp,
    neg_neg]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)

/-- **The representative determines the element**: if the representative of `w ∈ H¹(ℝ³)³`
vanishes almost everywhere, then `w = 0`. Each mass coordinate is then zero in `L²`, and the base
coordinate of `W^{1,2}(ℝ³)` is injective. -/
theorem representative_ne_zero {w : H} (hw : w ≠ 0) :
    ¬ Stationary.representative w =ᵐ[volume] 0 := by
  intro h0
  refine hw (PiLp.ext fun i ↦ ?_)
  rw [PiLp.zero_apply]
  apply wkpBaseCoordinateCLM_injective isOpen_univ
  rw [map_zero, ← Stationary.massCLM_apply]
  refine (Lp.eq_zero_iff_ae_eq_zero).mpr ?_
  simp only [domainMeasure, Measure.restrict_univ]
  filter_upwards [h0] with x hx
  rw [← Stationary.representative_apply, hx]
  rfl

/-- `A(x/|x|) = A(x)` for an `A` of degree zero, so the two forms of the far field agree at every
point; at `x = 0` both sides vanish. -/
theorem farField_eq {A : ℝ^3 → ℝ^3} (hA : ∀ x (c : ℝ), 0 < c → A (c • x) = A x) (x : ℝ^3) :
    ‖x‖⁻¹ • A (‖x‖⁻¹ • x) = ‖x‖⁻¹ • A x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [hA x _ (inv_pos.mpr (norm_pos_iff.mpr hx))]

/-! ### Theorem 2: the equations -/

variable {Ut A : ℝ^3 → ℝ^3} {w : H} {l : ℝ}

/-- **The first and third equations of (1.12).** The library's weak profile equation is the
statement file's, with PDEAtlas's coordinate Laplacian in place of Mathlib's, which agree for a
smooth test field. -/
theorem isWeakProfile (h : ProfileEigenpair Ut w l A) : Printed.IsWeakProfile Ut := by
  refine ⟨isDivergenceFree h.divergenceFree_profile, fun φ hφ ↦ ?_⟩
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
    (h.profile_eq φ (isSolenoidalTestField hφ)).2
  dsimp only
  rw [weakProfileDensity, laplacian_eq hφ.1 x, one_div]

/-- The weak derivative identity of `w ∈ H¹(ℝ³)³` against a smooth compactly supported `ψ`, in a
form that adds up: the integrand `wᵢ ∂ⱼψ + (∂ⱼwᵢ) ψ` is integrable and integrates to zero. -/
theorem integrable_and_integral_eq_zero (w : H) (i j : Fin 3) {ψ : ℝ^3 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x ↦ Stationary.representative w x i * ∂[j] ψ x +
        Stationary.gradientRepresentative w x i j * ψ x) ∧
      ∫ x, (Stationary.representative w x i * ∂[j] ψ x +
        Stationary.gradientRepresentative w x i j * ψ x) = 0 := by
  have hv : MemLp (fun x ↦ Stationary.representative w x i) 2 volume :=
    memLp_piLp_iff.mp (Stationary.memLp_representative w) i
  have h1 : Integrable fun x ↦ Stationary.representative w x i * ∂[j] ψ x :=
    hv.integrable_mul ((hψ.partialDeriv j (k := 0)).continuous.memLp_of_hasCompactSupport (p := 2)
      (hψc.fderiv_apply (𝕜 := ℝ) _))
  have h2 : Integrable fun x ↦ Stationary.gradientRepresentative w x i j * ψ x :=
    (Stationary.memLp_gradientRepresentative w i j).integrable_mul
      (hψ.continuous.memLp_of_hasCompactSupport (p := 2) hψc)
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, Stationary.integral_representative_mul_partialDeriv w i j hψ hψc,
    neg_add_cancel]

/-- Integrable functions with integral zero are closed under linear combinations. -/
private theorem zero_lincomb {f g : ℝ^3 → ℝ} (hf : Integrable f ∧ ∫ x, f x = 0)
    (hg : Integrable g ∧ ∫ x, g x = 0) (a b : ℝ) :
    Integrable (fun x ↦ a * f x + b * g x) ∧ ∫ x, (a * f x + b * g x) = 0 :=
  ⟨(hf.1.const_mul a).add (hg.1.const_mul b), by
    rw [integral_add (hf.1.const_mul a) (hg.1.const_mul b), integral_const_mul,
      integral_const_mul, hf.2, hg.2, mul_zero, mul_zero, add_zero]⟩

/-- Integrable functions with integral zero are closed under finite sums. -/
private theorem zero_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ^3 → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) ∧ ∫ x, f i x = 0) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) ∧ ∫ x, ∑ i ∈ s, f i x = 0 :=
  ⟨integrable_finsetSum s fun i hi ↦ (hf i hi).1, by
    rw [integral_finsetSum s fun i hi ↦ (hf i hi).1]
    exact Finset.sum_eq_zero fun i hi ↦ (hf i hi).2⟩

/-- **The second and fourth equations of (1.12).** The library's weak eigenvalue equation keeps
the derivatives of `ṽ` and moves the derivative of `Ũ` in `ṽ·∇Ũ` onto `ṽ ⊗ φ`; the statement
file moves every derivative onto `φ`. The two integrands differ by four families of weak
derivative identities of `ṽ`, against `Ũⱼ φᵢ`, `ξⱼ φᵢ`, `Ũ·φ` and `∂ⱼφᵢ`, by the divergence
pairing of `ṽ` with `Ũ·φ`, which vanishes as `div ṽ = 0`, and by `(div Ũ) ṽ·φ`, which vanishes
at every point. -/
theorem isWeakEigenpair (h : ProfileEigenpair Ut w l A) :
    Printed.IsWeakEigenpair Ut (Stationary.representative w) l := by
  have hvdiv :=
    Stationary.distributionallyDivergenceFree_representative h.divergenceFree_eigenfunction
  refine ⟨isDivergenceFree hvdiv, fun φ hφ ↦ ?_⟩
  obtain ⟨hφs, hφc, hφd⟩ := hφ
  have hU := h.smooth
  have hφi (i : Fin 3) : ContDiff ℝ ∞ fun y ↦ φ y i := Stationary.contDiff_component hφs i
  have hφic (i : Fin 3) : HasCompactSupport fun y ↦ φ y i :=
    Stationary.hasCompactSupport_component hφc i
  have hUj (j : Fin 3) : ContDiff ℝ ∞ fun y ↦ Ut y j := Stationary.contDiff_component hU j
  have hxj (j : Fin 3) : ContDiff ℝ ∞ fun y : ℝ^3 ↦ y j :=
    Stationary.contDiff_component contDiff_id j
  have hψ : ContDiff ℝ ∞ fun y ↦ ⟪Ut y, φ y⟫ := hU.inner ℝ hφs
  have hψc : HasCompactSupport fun y ↦ ⟪Ut y, φ y⟫ :=
    hφc.mono fun x hx h0 ↦ hx (by simp [h0])
  -- The pieces, each integrable with integral zero.
  have hlib := h.eigen_eq φ (isSolenoidalTestField ⟨hφs, hφc, hφd⟩)
  have Pa := zero_sum Finset.univ fun i _ ↦ zero_sum Finset.univ fun j _ ↦
    integrable_and_integral_eq_zero w i j ((hUj j).mul (hφi i)) (hφic i).mul_left
  have Pb := zero_sum Finset.univ fun i _ ↦ zero_sum Finset.univ fun j _ ↦
    integrable_and_integral_eq_zero w i j ((hxj j).mul (hφi i)) (hφic i).mul_left
  have P2 := zero_sum Finset.univ fun j _ ↦ integrable_and_integral_eq_zero w j j hψ hψc
  have P3 := zero_sum Finset.univ fun i _ ↦ zero_sum Finset.univ fun j _ ↦
    integrable_and_integral_eq_zero w i j ((hφi i).partialDeriv j)
      ((hφic i).fderiv_apply (𝕜 := ℝ) _)
  have hD := hvdiv _ hψ hψc
  have hF := zero_lincomb (zero_lincomb (zero_lincomb hlib Pa 1 (-1)) (zero_lincomb Pb P2 (1 / 2) 1)
    1 1) (zero_lincomb P3 ⟨hD.1, hD.2⟩ 1 1) 1 (-1)
  -- `ṽ·φ` is integrable.
  have ha : Integrable fun x ↦ ⟪Stationary.representative w x, φ x⟫ := by
    simp only [EuclideanSpace.real_inner_eq_sum]
    exact integrable_finsetSum _ fun i _ ↦
      (memLp_piLp_iff.mp (Stationary.memLp_representative w) i).integrable_mul
        ((hφi i).continuous.memLp_of_hasCompactSupport (p := 2) (hφic i))
  -- The integrand of the statement file is the sum of the pieces plus `λ̃ ṽ·φ`.
  have hdivU (x : ℝ^3) : PDE.divergence Ut x = 0 :=
    h.divergenceFree_profile.divergence_eq_zero_of_contDiffOn isOpen_univ
      (hU.of_le (by simp)).contDiffOn (mem_univ x)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
    ((integral_add hF.1 (ha.const_mul l)).trans (by rw [hF.2, integral_const_mul, zero_add]))
  dsimp only
  have hd : DifferentiableAt ℝ φ x := hφs.differentiable (by simp) x
  have hdφi (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ φ y i) x :=
    (hφi i).differentiable (by simp) x
  have hpa (i j : Fin 3) : ∂[j] (fun y ↦ Ut y j * φ y i) x =
      ∂[j] (fun y ↦ Ut y j) x * φ x i + Ut x j * ∂[j] (fun y ↦ φ y i) x :=
    PDE.partialDeriv_mul ((hUj j).differentiable (by simp) x) (hdφi i)
  have hpb (i j : Fin 3) : ∂[j] (fun y : ℝ^3 ↦ y j * φ y i) x =
      φ x i + x j * ∂[j] (fun y ↦ φ y i) x := by
    rw [PDE.partialDeriv_mul ((hxj j).differentiable (by simp) x) (hdφi i), PDE.partialDeriv_coord]
    simp
  have hlap : ⟪Stationary.representative w x, Δ φ x⟫ =
      ∑ i, ∑ j, Stationary.representative w x i * ∂[j] (∂[j] (fun y ↦ φ y i)) x := by
    rw [laplacian_eq hφs x, EuclideanSpace.real_inner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PDE.laplacian_apply_of_contDiff (hφs.of_le (by simp)) x i,
      PDE.laplacian, Finset.mul_sum]
  have hpair : IncompressibleFlow.weakDivergencePairingDensity (Stationary.representative w)
      (fun y ↦ ⟪Ut y, φ y⟫) x =
        ∑ j, ∂[j] (fun y ↦ ⟪Ut y, φ y⟫) x * Stationary.representative w x j := by
    rw [IncompressibleFlow.weakDivergencePairingDensity_eq_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hdx := hdivU x
  simp only [PDE.divergence] at hdx
  rw [hlap, hpair, weakEigenDensity]
  simp only [hpa, hpb, PDE.inner_fderiv_apply_eq_sum hd]
  simp only [EuclideanSpace.real_inner_eq_sum, Fin.sum_univ_three] at hdx ⊢
  linear_combination
    (Stationary.representative w x 0 * φ x 0 + Stationary.representative w x 1 * φ x 1 +
      Stationary.representative w x 2 * φ x 2) * hdx

/-! ### Theorem 2 -/

/-- **Theorem 2 of the statement file from the library's conclusion of Theorem 2.** For every
tuple `(Ũ, ṽ, λ̃, A)` with `ProfileEigenpair` and `ṽ ≠ 0` in `H¹(ℝ³)³`, the profile `Ũ`, the
representative of `ṽ`, `λ̃` and `A` satisfy the clauses of `Printed.TheoremTwo`. -/
theorem theoremTwo_of_profileEigenpair (h : ProfileEigenpair Ut w l A) (hw : w ≠ 0) :
    Printed.TheoremTwo :=
  ⟨Ut, Stationary.representative w, l, A, isWeakProfile h, isWeakEigenpair h, h.eigenvalue_neg,
    memH1Loc h.smooth, memH1 w, representative_ne_zero hw, h.smooth,
    by simpa only [farField_eq h.A_homogeneous] using isDivergenceFree h.datum_divergenceFree,
    by simpa only [farField_eq h.A_homogeneous] using h.isBigO_sub_datum⟩

/-! ### The November data -/

/-- **Theorem 1 of the statement file, for the November data**: the datum
`u_loc = χ u_in - B(∇χ·u_in)` and the solutions of `November.exists_lerayHopfFamily_bogovskii`. -/
theorem theoremOne : Printed.TheoremOne := by
  obtain ⟨B, R, u, -, -, hF, hPS⟩ := November.exists_lerayHopfFamily_bogovskii
  exact theoremOne_of_lerayHopfFamily hF hPS

/-- **Theorem 2 of the statement file, for the November data**: the profile and the eigenpair of
`November.exists_profileEigenpair`. -/
theorem theoremTwo : Printed.TheoremTwo := by
  obtain ⟨U, v, lam, h, hne, -, -⟩ := November.exists_profileEigenpair
  exact theoremTwo_of_profileEigenpair h hne

end NavierStokes.Nonuniqueness.Exact.Comparator

/-- **Theorems 1 and 2 of Hou, Wang and Yang**, as arXiv:2509.25116v3 prints them
(`NavierStokes.Nonuniqueness.StatementExact`, the proposition of the Comparator challenge
`NavierStokesNonuniquenessExact`), for the data of November 2026, with no hypothesis: Theorem 1
with its last sentence, that no solution satisfies the condition (1.3) of Prodi and Serrin, and
Theorem 2, the smooth self-similar profile with its unstable eigenpair. -/
theorem NavierStokes.nonuniqueness_exact : NavierStokes.Nonuniqueness.StatementExact :=
  ⟨NavierStokes.Nonuniqueness.Exact.Comparator.theoremOne,
    NavierStokes.Nonuniqueness.Exact.Comparator.theoremTwo⟩
