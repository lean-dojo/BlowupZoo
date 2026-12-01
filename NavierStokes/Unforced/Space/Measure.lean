/-
Authors: Levent Alpöge, Tristan Buckmaster

The lemmas of this file come from modules of the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419), where each was proved in
several modules. They are included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Defs
public import NavierStokes.Unforced.Space.Coord
public import PDE.Analysis.Scalar.Inequalities.Basic

/-!
# Measure and integration on `ℝ³`: null sets, weights, local integrability and `L²` pairings

Integrability and almost-everywhere facts on `ℝ³` that many modules need are proved here once:
coordinate planes are null sets, `(1 + ‖y‖) ^ (-r)` is integrable for `r > 3`, and two weak
gradients of one field agree almost everywhere. The lemma used most is
`Breakdown.locallyIntegrable_column`: if `g : ℝ³ → (ℝ³ →L[ℝ] ℝ³)` is locally integrable, then so is
each column `y ↦ g y (unitVector i)`. More than 200 modules use these lemmas, among them
`NavierStokes.Unforced.Space.Calculus`.

## Motivation

Which integrability and almost-everywhere facts on `Breakdown.Space = ℝ³` do the modules of the
library use again and again? This module proves each of them once, so that no module proves it again
(question `unforced`: the facts serve every chain of the library).

## The idea

The coordinate planes are null sets, and the reflection `ξ ↦ -ξ` preserves null sets, so
identities that hold almost everywhere pass through it. The weight
`(1 + ‖y‖)^(-r)` is integrable for `r > 3`, and a function with a bound `‖z‖^(-a)` near the origin
and `‖z‖^(-b)` far from it, `a < 3 < b`, is integrable. The inner product of two `L²` fields is
integrable and bounded by the product of the norms; the product of a continuous function and a
continuous function of compact support is integrable. Local integrability passes to coordinates, to
columns and through continuous linear maps. Two weak gradients of one field agree almost everywhere,
and `IsWeakGradient` respects equality almost everywhere. Averages against a normalized bump
function are bounded by Jensen's inequality. The proofs use Hölder's inequality for the exponents
two and two, the integrability of continuous functions of compact support, and the Mathlib lemmas
for radial weights.

## Main results

* **general lemma** `Breakdown.locallyIntegrable_column`: if `g : ℝ³ → (ℝ³ →L[ℝ] ℝ³)` is locally
  integrable, then for every index `i` the column `y ↦ g y (unitVector i)` is locally integrable
  (used in 13 modules).
* **general lemma** `Breakdown.ae_comp_neg`: if `u`, `v : ℝ³ → β` agree almost everywhere, then
  `ξ ↦ u (-ξ)` and `ξ ↦ v (-ξ)` agree almost everywhere (used in 11 modules).
* **general lemma** `Breakdown.prodVolume_addInvariant`: Lebesgue measure on `ℝ × ℝ³` is an additive
  Haar measure (used in 11 modules).
* **general lemma** `Breakdown.abs_pair`: for `f`, `g : ℝ³ → ℝ³` in `L²` (`MemLp _ 2 volume`),
  `|∫ y, inner ℝ (f y) (g y)| ≤ Real.sqrt (∫ y, ‖f y‖ ^ 2) * Real.sqrt (∫ y, ‖g y‖ ^ 2)` (used in 10
  modules).
* **general lemma** `Breakdown.normPow_convolution_le`: let `ρ = φ.normed volume` be a smooth bump
  function `φ` centred at `0` in `ℝ³` divided by its integral, `k ≥ 1` a natural number and
  `f : ℝ³ → ℝ³` with `z ↦ ‖f z‖ ^ k` integrable. Then the convolutions satisfy
  `‖(ρ ⋆ f) y‖ ^ k ≤ (ρ ⋆ fun z => ‖f z‖ ^ k) y` for every `y` (used in 9 modules).

There are 70 further lemmas of the same kind. Each has its own docstring.

* **general lemma** `Breakdown.integrable_inner_bdd`, `Breakdown.ae_coord_two_ne_zero`,
  `Breakdown.eLpNorm_six_tail_tendsto`, `Breakdown.norm_intervalIntegral_sq_le`,
  `Breakdown.sub_eq_intervalIntegral`, in the last section of the file: basic facts that several
  modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.Defs`, `NavierStokes.Unforced.Space.Coord` and
`PDE.Analysis.Scalar.Inequalities.Basic`. 266 modules of the library use at least one of its lemmas;
those that use the most are `NavierStokes.Unforced.FracCell.GivenProfilePowerModulusBound`,
`NavierStokes.Unforced.FracCert.HeldResidualLimit` and
`NavierStokes.Unforced.CellReduction.AdjointPotentialBoundPairing`.

## What stays open

Nothing is left unproved. The statements are about `ℝ³` only, because the package fixes
`Breakdown.Space`; most hold in every dimension with the same proof, and some are in Mathlib or
PDEAtlas in that generality under other names.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

section

open MeasureTheory

/-- For every continuous `f : ℝ → ℝ`, almost every `y` in `ℝ³` satisfies
`y 2 ^ 2 ≠ f (y 0 ^ 2 + y 1 ^ 2)`. For fixed `y 0` and `y 1` at most two values of `y 2` give
equality, so the set of equality is a null set by Tonelli's theorem. -/
theorem heightSq_ne_ae (f : ℝ → ℝ) (hf : Continuous f) :
    ∀ᵐ y : Breakdown.Space, y 2 ^ 2 ≠ f (y 0 ^ 2 + y 1 ^ 2) := by
  set T : Set (ℝ × (Fin 2 → ℝ)) := {p | p.1 ^ 2 = f (p.2 0 ^ 2 + p.2 1 ^ 2)} with hT
  have hTm : MeasurableSet T := (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have hslice : ∀ v : Fin 2 → ℝ, (volume : Measure ℝ) ((fun a => (a, v)) ⁻¹' T) = 0 := by
    intro v
    refine measure_mono_null (t := ({Real.sqrt (f (v 0 ^ 2 + v 1 ^ 2)), -Real.sqrt (f (v 0 ^ 2 + v 1 ^ 2))} : Set ℝ))
      ?_ ((Set.toFinite _).measure_zero _)
    intro a ha
    simp only [Set.mem_preimage, hT, Set.mem_ofPred_eq] at ha
    have h1 : Real.sqrt (f (v 0 ^ 2 + v 1 ^ 2)) = |a| := by rw [← ha, Real.sqrt_sq_eq_abs]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases le_total 0 a with h | h
    · left
      rw [h1, abs_of_nonneg h]
    · right
      rw [h1, abs_of_nonpos h, neg_neg]
  have hT0 : ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) T = 0 := by
    rw [Measure.prod_apply_symm hTm]
    simp [hslice]
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 2).comp
    (PiLp.volume_preserving_ofLp (Fin 3))
  have hpre := hmp.measure_preimage hTm.nullMeasurableSet
  have hz : (volume : Measure Breakdown.Space) {y : Breakdown.Space | y 2 ^ 2 = f (y 0 ^ 2 + y 1 ^ 2)} = 0 := by
    have hT0' : ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))) T = 0 := hT0
    rw [← hT0', ← hpre]
    congr 1
  rw [measure_eq_zero_iff_ae_notMem] at hz
  filter_upwards [hz] with y hy
  exact hy

/-- For almost every `y` in `ℝ³`, the first coordinate `y 0` is not zero. The plane `{y | y 0 = 0}`
is a proper linear subspace, so it has Lebesgue measure zero. -/
theorem ae_first_ne_zero : ∀ᵐ y : Breakdown.Space, y 0 ≠ 0 := by
  set K : Submodule ℝ Breakdown.Space := LinearMap.ker (EuclideanSpace.proj (0 : Fin 3) : Breakdown.Space →L[ℝ] ℝ).toLinearMap
  have hs : K ≠ ⊤ := by
    intro h
    have hm : Breakdown.unitVector 0 ∈ K := by rw [h]; trivial
    simp [K, Breakdown.unitVector] at hm
  have h0 := Measure.addHaar_submodule (volume : Measure Breakdown.Space) K hs
  rw [measure_eq_zero_iff_ae_notMem] at h0
  filter_upwards [h0] with y hy
  intro h
  exact hy (by simp [K, h])

/-- For an integrable `f : ℝ³ → ℝ³` and every index `i`, the coordinate `i` of `∫ y, f y` is
`∫ y, f y i`. The coordinate is a continuous linear functional and commutes with the integral. -/
theorem coord_integral {f : Space → Space} (hf : Integrable f) (i : Fin 3) :
    (∫ y, f y) i = ∫ y, f y i :=
  ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).integral_comp_comm hf).symm

end

section

open MeasureTheory
open scoped ContDiff

/-- If `IsWeakGradient f g` and `g = g'` almost everywhere, then `IsWeakGradient f g'`. Local
integrability and the integrals of the defining identity do not change. -/
theorem weakGradient_congr_ae {f : Space → Space} {g g' : Space → (Space →L[ℝ] Space)}
    (h : IsWeakGradient f g) (he : g =ᵐ[volume] g') : IsWeakGradient f g' := by
  refine ⟨h.1, h.2.1.congr he, fun φ hφ i => ?_⟩
  rw [← h.2.2 φ hφ i]
  refine integral_congr_ae ?_
  filter_upwards [he] with y hy
  rw [hy]

end

open MeasureTheory in
open scoped ContDiff Convolution Pointwise in
/-- If `f` from `ℝ³` to a normed group is locally integrable, then `y ↦ ‖f y‖` is locally
integrable. -/
theorem loc_norm {E : Type} [NormedAddCommGroup E] {f : Space → E} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun y => ‖f y‖) volume :=
  hf.mono hf.aestronglyMeasurable.norm (Filter.Eventually.of_forall fun y => by simp)

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- Let `c`, `f : ℝ³ → ℝ` with `c` continuous with compact support, `f` almost everywhere strongly
measurable and `y ↦ f y ^ 2` integrable on every compact set. Then `y ↦ c y * f y` is
integrable. On the support of `c`, `|c y * f y| ≤ M * (1 + f y ^ 2)` for a bound `M` of `c`. -/
theorem cut_int {c f : Space → ℝ} (hc : Continuous c) (hcs : HasCompactSupport c)
    (hf : AEStronglyMeasurable f volume)
    (hf2 : ∀ K : Set Space, IsCompact K → IntegrableOn (fun y => f y ^ 2) K) :
    Integrable fun y => c y * f y := by
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hcs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hK := hcs.isCompact
  have hfin : volume (tsupport c) ≠ ⊤ := hK.measure_lt_top.ne
  have hon : IntegrableOn (fun y => c y * f y) (tsupport c) := by
    refine Integrable.mono' (((integrableOn_const (C := (1 : ℝ)) hfin).add (hf2 _ hK)).const_mul M)
      (hc.aestronglyMeasurable.mul hf).restrict (Filter.Eventually.of_forall fun y => ?_)
    have h1 : ‖c y‖ ≤ M := hM y
    have h2 : |f y| ≤ 1 + f y ^ 2 := by
      rcases le_total 0 (f y) with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_nonpos h]; nlinarith
    rw [norm_mul, Real.norm_eq_abs (f y)]
    simp only [Pi.add_apply]
    calc ‖c y‖ * |f y| ≤ M * |f y| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ M * (1 + f y ^ 2) := mul_le_mul_of_nonneg_left h2 hM0
  exact hon.integrable_of_forall_notMem_eq_zero fun y hy => by
    simp [image_eq_zero_of_notMem_tsupport hy]

/-- If `y ↦ ‖y‖ • L y` is in `L²` (`MemLp _ 2 volume`) for `L : ℝ³ → ℝ³`, then `L` is almost
everywhere strongly measurable. For `y ≠ 0`, that is almost everywhere,
`L y = ‖y‖⁻¹ • (‖y‖ • L y)`. -/
theorem aesm_of_weighted {L : Breakdown.Space → Breakdown.Space} (hw : MemLp (fun y => ‖y‖ • L y) 2 volume) :
    AEStronglyMeasurable L volume := by
  have h1 : AEStronglyMeasurable (fun y : Breakdown.Space => ‖y‖⁻¹ • (‖y‖ • L y)) volume :=
    (measurable_norm.inv.aestronglyMeasurable).smul hw.aestronglyMeasurable
  refine h1.congr ?_
  have h0 : ∀ᵐ y : Breakdown.Space ∂volume, y ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [h0] with y hy
  rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy), one_smul]

/-- For all `f`, `g : ℝ → ℝ³ → ℝ≥0∞`, the sum of `∫⁻ σ in Set.Icc 0 1, ∫⁻ y, f σ y` and
`∫⁻ σ in Set.Icc 0 1, ∫⁻ y, g σ y` is at most `∫⁻ σ in Set.Icc 0 1, ∫⁻ y, (f σ y + g σ y)`. The
lower integral is superadditive without measurability assumptions, in `y` and then in `σ`. -/
theorem iter_add_le (f g : ℝ → Space → ℝ≥0∞) :
    (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, f σ y) + (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, g σ y)
      ≤ ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, (f σ y + g σ y) :=
  (le_lintegral_add _ _).trans (lintegral_mono fun _ => le_lintegral_add _ _)

/-- If `IsWeakGradient f g` holds, `f = f'` almost everywhere and `g = g'` almost everywhere, then
`IsWeakGradient f' g'` holds. Local integrability and the integrals of the defining identity
do not change under equality almost everywhere. -/
theorem isWeakGradient_congr {f f' : Space → Space} {g g' : Space → (Space →L[ℝ] Space)}
    (h : IsWeakGradient f g) (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') : IsWeakGradient f' g' := by
  refine ⟨h.1.congr hf, h.2.1.congr hg, fun φ hφ i => ?_⟩
  have e1 : (fun y => φ y • g' y (unitVector i)) =ᵐ[volume] fun y => φ y • g y (unitVector i) := by
    filter_upwards [hg] with y hy; rw [hy]
  have e2 : (fun y => fderiv ℝ φ y (unitVector i) • f' y) =ᵐ[volume]
      fun y => fderiv ℝ φ y (unitVector i) • f y := by
    filter_upwards [hf] with y hy; rw [hy]
  rw [integral_congr_ae e1, integral_congr_ae e2]
  exact h.2.2 φ hφ i

/-- For every `f : ℝ³ → ℝ` that is nonnegative at every point,
`ENNReal.ofReal (∫ y, f y) ≤ ∫⁻ y, ENNReal.ofReal (f y)`. Equality holds when `f` is
integrable; otherwise the integral on the left is zero by convention. -/
theorem ofReal_integral_le {f : Space → ℝ} (hf : ∀ y, 0 ≤ f y) :
    ENNReal.ofReal (∫ y, f y) ≤ ∫⁻ y, ENNReal.ofReal (f y) := by
  by_cases hi : Integrable f
  · rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hf)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]
    exact bot_le

end

section

open MeasureTheory
open scoped ENNReal

/-- For `F : ℝ → ℝ³ → ℝ³`, if `z ↦ F z.1 z.2` is almost everywhere strongly measurable for
Lebesgue measure on `ℝ × ℝ³`, then it is so for the product of Lebesgue measure on `ℝ`
restricted to `[0, 1]` with Lebesgue measure on `ℝ³`. This product is absolutely continuous
with respect to Lebesgue measure on `ℝ × ℝ³`. -/
theorem restrict_prod_measurable {F : ℝ → Space → Space}
    (hF : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) :
    AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
  rw [Measure.volume_eq_prod] at hF
  exact hF.mono_ac (Measure.AbsolutelyContinuous.prod
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) Measure.AbsolutelyContinuous.rfl)

/-- Let `Q` be a property of points of `ℝ³`. If `Q z.2` holds for almost every `z` in `ℝ × ℝ³`, then
`Q y` holds for almost every `y` in `ℝ³`. The property holds almost everywhere on almost every
slice `{σ} × ℝ³`, and one slice is enough. -/
theorem ae_snd {Q : Space → Prop} (h : ∀ᵐ z : ℝ × Space, Q z.2) : ∀ᵐ y : Space, Q y := by
  rw [Measure.volume_eq_prod] at h
  obtain ⟨σ, hσ⟩ := (Measure.ae_ae_of_ae_prod h).exists
  exact hσ

end

section

open MeasureTheory Filter
open scoped ContDiff ENNReal

/-- If `A : ℝ³ → (ℝ³ →L[ℝ] ℝ³)` and `b : ℝ³ → ℝ³` are almost everywhere strongly measurable, then
so is `y ↦ A y (b y)`. -/
theorem apply_meas {A : Space → (Space →L[ℝ] Space)} (hA : AEStronglyMeasurable A volume) {b : Space → Space}
    (hb : AEStronglyMeasurable b volume) : AEStronglyMeasurable (fun y => A y (b y)) volume :=
  Continuous.comp_aestronglyMeasurable₂ (g := fun (L : Space →L[ℝ] Space) (x : Space) => L x)
    (continuous_fst.clm_apply continuous_snd) hA hb

/-- For `c ≥ 0` and every real `r`, the integral `∫ y, c * (1 + ‖y‖) ^ (-r)` over `ℝ³` is
nonnegative. -/
theorem integral_decay_nonneg (c r : ℝ) (hc : 0 ≤ c) : 0 ≤ ∫ y : Space, c * (1 + ‖y‖) ^ (-r) :=
  integral_nonneg fun y => by positivity

end

open MeasureTheory Filter in
open scoped ContDiff ENNReal Topology in
/-- Let `f`, `a`, `c : ℝ × ℝ³ → ℝ` with `f` almost everywhere strongly measurable, `a` locally
integrable, `c` continuous with compact support, and `‖f z‖ ≤ a z * c z` for every `z`. Then
`f` is integrable. The product `a * c` is integrable and dominates `f`. -/
theorem integrable_of_le {f a c : ℝ × Space → ℝ} (hf : AEStronglyMeasurable f volume)
    (ha : LocallyIntegrable a volume) (hc : Continuous c) (hcs : HasCompactSupport c)
    (hle : ∀ z, ‖f z‖ ≤ a z * c z) : Integrable f volume := by
  have h : Integrable (fun z => a z • c z) volume :=
    ha.integrable_smul_right_of_hasCompactSupport hc hcs
  exact h.mono' hf (Eventually.of_forall fun z => by simpa [smul_eq_mul] using hle z)

open MeasureTheory Filter in
open scoped ContDiff ENNReal Topology Convolution in
/-- Lebesgue measure on `ℝ × ℝ³` is an additive Haar measure. -/
theorem prodVolume_addInvariant : (volume : Measure (ℝ × Space)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

open MeasureTheory Filter in
open scoped ENNReal Topology in
/-- Lebesgue measure on `ℝ × ℝ³` restricted to `[0, 1] × ℝ³` is the product of Lebesgue measure on
`ℝ` restricted to `[0, 1]` with Lebesgue measure on `ℝ³`. -/
theorem restrict_eq_prod : (volume : Measure (ℝ × Space)).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)
    = (volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

open MeasureTheory Filter Set in
open scoped ContDiff ENNReal Topology in
/-- If `IsWeakGradient f G`, `IsWeakGradient f' G'` and `f = f'` almost everywhere, then for every
index `j` the columns `y ↦ G y (unitVector j)` and `y ↦ G' y (unitVector j)` agree almost
everywhere. They have the same integral against every test function. -/
theorem col_ae {f f' : Breakdown.Space → Breakdown.Space} {G G' : Breakdown.Space → (Breakdown.Space →L[ℝ] Breakdown.Space)}
    (hG : IsWeakGradient f G) (hG' : IsWeakGradient f' G') (hf : f =ᵐ[volume] f') (j : Fin 3) :
    (fun y => G y (unitVector j)) =ᵐ[volume] fun y => G' y (unitVector j) := by
  have hc : ∀ {K : Breakdown.Space → (Breakdown.Space →L[ℝ] Breakdown.Space)}, LocallyIntegrable K volume →
      LocallyIntegrable (fun y => K y (unitVector j)) volume := fun hK =>
    locallyIntegrableOn_univ.1
      ((ContinuousLinearMap.apply ℝ Breakdown.Space (unitVector j)).locallyIntegrableOn_comp
        (locallyIntegrableOn_univ.2 hK))
  refine ae_eq_of_integral_contDiff_smul_eq (hc hG.2.1) (hc hG'.2.1) fun φ hφ hs => ?_
  rw [hG.2.2 φ ⟨hφ, hs⟩ j, hG'.2.2 φ ⟨hφ, hs⟩ j]
  congr 1
  apply integral_congr_ae
  filter_upwards [hf] with y hy
  rw [hy]

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal in
/-- If `f` from `ℝ³` to a real normed space `E` is locally integrable and `L : E →L[ℝ] G` is a
continuous linear map into a real normed space `G`, then `y ↦ L (f y)` is locally integrable. -/
theorem locint_comp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Space → E} (hf : LocallyIntegrable f)
    (L : E →L[ℝ] G) : LocallyIntegrable (fun y => L (f y)) :=
  locallyIntegrable_iff.2 fun _ hk => L.integrable_comp (hf.integrableOn_isCompact hk)

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal Convolution in
/-- If `f : ℝ³ → ℝ` is almost everywhere strongly measurable, nonnegative at every point, and
`∫⁻ y, ENNReal.ofReal (f y) < ⊤`, then `f` is integrable. -/
theorem integrable_of_lintegral_lt {f : Space → ℝ} (hf : AEStronglyMeasurable f volume) (h0 : ∀ y, 0 ≤ f y)
    (h : ∫⁻ y, ENNReal.ofReal (f y) < ⊤) : Integrable f :=
  ⟨hf, (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2 h⟩

section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal Convolution

/-- Let `ρ = φ.normed volume` be a smooth bump function `φ` centred at `0` in `ℝ³` divided by its
integral, `f : ℝ³ → ℝ³`, `k ≥ 1` a natural number and `E` integrable with `‖f z‖ ^ k ≤ E z` for
every `z`. Then the convolutions satisfy `‖(ρ ⋆ f) y‖ ^ k ≤ (ρ ⋆ fun z => ‖f z‖ ^ k) y` for
every `y`. By Jensen's inequality for the probability measure with density `ρ`. -/
theorem normPow_conv_le_of_dom (φ : ContDiffBump (0 : Breakdown.Space)) (f : Breakdown.Space → Breakdown.Space)
    (E : Breakdown.Space → ℝ) (hE : Integrable E) (k : ℕ) (hk : 1 ≤ k) (hdom : ∀ z, ‖f z‖ ^ k ≤ E z)
    (y : Breakdown.Space) :
    ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y‖ ^ k ≤
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun z => ‖f z‖ ^ k) y := by
  set ρ : Breakdown.Space → ℝ := φ.normed volume with hρ
  have hρ0 : ∀ t, 0 ≤ ρ t := fun t => φ.nonneg_normed t
  have hρc : Continuous ρ := φ.continuous_normed
  set d : Breakdown.Space → ℝ≥0 := fun t => (ρ t).toNNReal with hd
  have hdm : Measurable d := hρc.measurable.real_toNNReal
  set μ : Measure Breakdown.Space := volume.withDensity (fun t => (d t : ℝ≥0∞)) with hμ
  have hprob : IsProbabilityMeasure μ := by
    constructor
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h1 : ∫⁻ t, ENNReal.ofReal (ρ t) = ENNReal.ofReal (∫ t, ρ t) :=
      (ofReal_integral_eq_lintegral_ofReal φ.integrable_normed (ae_of_all _ hρ0)).symm
    have h2 : ∫ t, ρ t = 1 := φ.integral_normed
    rw [h2, ENNReal.ofReal_one] at h1
    exact h1
  have hint : ∀ g : Breakdown.Space → Breakdown.Space, ∫ t, g t ∂μ = ∫ t, ρ t • g t := by
    intro g
    rw [hμ, integral_withDensity_eq_integral_smul hdm]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [hd, NNReal.smul_def, Real.coe_toNNReal _ (hρ0 t)]
  have hintR : ∀ g : Breakdown.Space → ℝ, ∫ t, g t ∂μ = ∫ t, ρ t • g t := by
    intro g
    rw [hμ, integral_withDensity_eq_integral_smul hdm]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [hd, NNReal.smul_def, Real.coe_toNNReal _ (hρ0 t)]
  have hL : (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y = ∫ t, f (y - t) ∂μ := by
    rw [convolution_def, hint]
    rfl
  have hR : (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun z => ‖f z‖ ^ k) y =
      ∫ t, ‖f (y - t)‖ ^ k ∂μ := by
    rw [convolution_def, hintR]
    rfl
  rw [hL, hR]
  by_cases hfi : Integrable (fun t => f (y - t)) μ
  · obtain ⟨C, hC⟩ := hρc.bounded_above_of_compact_support φ.hasCompactSupport_normed
    have hIt : Integrable (fun t => E (y - t)) := hE.comp_sub_left y
    have hEμ : Integrable (fun t => E (y - t)) μ := by
      rw [hμ, integrable_withDensity_iff_integrable_smul hdm]
      refine (hIt.const_mul C).mono' ?_ (ae_of_all _ fun t => ?_)
      · exact (hdm.coe_nnreal_real.aestronglyMeasurable).smul hIt.aestronglyMeasurable
      · have hE0 : 0 ≤ E (y - t) := (by positivity : (0 : ℝ) ≤ ‖f (y - t)‖ ^ k).trans (hdom _)
        simp only [hd, NNReal.smul_def, Real.coe_toNNReal _ (hρ0 t), smul_eq_mul, norm_mul,
          Real.norm_eq_abs, abs_of_nonneg (hρ0 t), abs_of_nonneg hE0]
        have h1 : ρ t ≤ C := by simpa [Real.norm_eq_abs, abs_of_nonneg (hρ0 t)] using hC t
        exact mul_le_mul_of_nonneg_right h1 hE0
    have hgi : Integrable (fun t => ‖f (y - t)‖ ^ k) μ :=
      hEμ.mono' (hfi.aestronglyMeasurable.norm.pow k) (ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hdom _)
    have hconv : ConvexOn ℝ Set.univ (fun x : Breakdown.Space => ‖x‖ ^ k) :=
      (convexOn_norm convex_univ).pow (fun x _ => norm_nonneg x) k
    exact hconv.map_integral_le ((continuous_norm.pow k).continuousOn) isClosed_univ
      (ae_of_all _ fun _ => Set.mem_univ _) hfi hgi
  · rw [integral_undef hfi, norm_zero, zero_pow (by omega)]
    exact integral_nonneg fun t => by positivity

/-- For an almost everywhere strongly measurable `f : ℝ³ → ℝ³`, `MemLp f 6 volume` holds if and
only if `y ↦ ‖f y‖ ^ 6` is integrable. -/
theorem memLp_six_iff {f : Space → Space} (hf : AEStronglyMeasurable f volume) :
    MemLp f 6 volume ↔ Integrable (fun y => ‖f y‖ ^ 6) := by
  rw [← integrable_norm_rpow_iff hf (by norm_num) (by norm_num)]
  have h : ((6 : ℝ≥0∞).toReal) = ((6 : ℕ) : ℝ) := by norm_num
  simp_rw [h, Real.rpow_natCast]

/-- Let `s` be a finite set of indices, `h i : ℝ³ → ℝ` nonnegative everywhere for every `i`, and
`B` integrable with `∑ i ∈ s, h i z ≤ B z` for every `z`. Then
`∑ i ∈ s, ∫ z, h i z ≤ ∫ z, B z`. A term that is not integrable has integral zero, and the
others are summed under the integral. -/
theorem sum_integral_le {ι : Type*} (s : Finset ι) (h : ι → Space → ℝ) (B : Space → ℝ)
    (h0 : ∀ i z, 0 ≤ h i z) (hB : Integrable B) (hle : ∀ z, ∑ i ∈ s, h i z ≤ B z) :
    ∑ i ∈ s, ∫ z, h i z ≤ ∫ z, B z := by
  classical
  have e : ∑ i ∈ s, ∫ z, h i z = ∑ i ∈ s.filter (fun i => Integrable (h i)), ∫ z, h i z := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rfl
    · exact integral_undef hi
  rw [e, ← integral_finsetSum _ (fun i hi => (Finset.mem_filter.1 hi).2)]
  exact integral_mono (integrable_finsetSum _ fun i hi => (Finset.mem_filter.1 hi).2) hB fun z =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => h0 i z).trans
      (hle z)

/-- Let `ρ = φ.normed volume` be a smooth bump function `φ` centred at `0` in `ℝ³` divided by its
integral, `k ≥ 1` a natural number and `f : ℝ³ → ℝ³` with `z ↦ ‖f z‖ ^ k` integrable. Then the
convolutions satisfy `‖(ρ ⋆ f) y‖ ^ k ≤ (ρ ⋆ fun z => ‖f z‖ ^ k) y` for every `y`. By Jensen's
inequality for the probability measure with density `ρ`. -/
theorem normPow_convolution_le (φ : ContDiffBump (0 : Breakdown.Space)) (f : Breakdown.Space → Breakdown.Space) (k : ℕ) (hk : 1 ≤ k)
    (hf : Integrable (fun z => ‖f z‖ ^ k)) (y : Breakdown.Space) :
    ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) y‖ ^ k ≤
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun z => ‖f z‖ ^ k) y := by
  have hρ0 : ∀ t, 0 ≤ φ.normed volume t := φ.nonneg_normed
  have hm : Measurable (fun t => (φ.normed volume t).toNNReal) :=
    φ.continuous_normed.measurable.real_toNNReal
  let μ : Measure Breakdown.Space := volume.withDensity (fun t => ((φ.normed volume t).toNNReal : ℝ≥0∞))
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change ∫⁻ t, ENNReal.ofReal (φ.normed volume t) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal (φ.integrable_normed (μ := volume)) (ae_of_all _ hρ0),
      φ.integral_normed (μ := volume), ENNReal.ofReal_one]
  have hvec : ∀ g : Breakdown.Space → Breakdown.Space, ∫ t, g t ∂μ = ∫ t, φ.normed volume t • g t := by
    intro g
    rw [integral_withDensity_eq_integral_smul hm]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (hρ0 t)]
  have hsc : ∀ g : Breakdown.Space → ℝ, ∫ t, g t ∂μ = ∫ t, φ.normed volume t • g t := by
    intro g
    rw [integral_withDensity_eq_integral_smul hm]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [NNReal.smul_def, Real.coe_toNNReal _ (hρ0 t)]
  rw [convolution_def, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply]
  rw [← hvec (fun t => f (y - t)), ← hsc (fun t => ‖f (y - t)‖ ^ k)]
  by_cases hi : Integrable (fun t => f (y - t)) μ
  · have hex := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left (μ := volume)
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ.continuous_normed (μ := volume)) hf.locallyIntegrable y
    have hpi : Integrable (fun t => ‖f (y - t)‖ ^ k) μ := by
      refine (integrable_withDensity_iff_integrable_smul hm).2 ?_
      refine hex.integrable.congr (ae_of_all _ fun t => ?_)
      simp only [ContinuousLinearMap.lsmul_apply, NNReal.smul_def, Real.coe_toNNReal _ (hρ0 t)]
    exact ((convexOn_norm convex_univ).pow (fun x _ => norm_nonneg x) k).map_integral_le
      (continuous_norm.pow k).continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) hi hpi
  · rw [integral_undef hi, norm_zero, zero_pow (by omega)]
    exact integral_nonneg fun t => by positivity

end

open MeasureTheory Filter Topology in
open scoped ENNReal in
/-- For `f`, `g : ℝ³ → ℝ³` with `hf : MemLp f 2 volume` and `hg : MemLp g 2 volume`,
`∫ y, inner ℝ (f y) (g y) = inner ℝ (hf.toLp f) (hg.toLp g)`: the integral of the pointwise
inner product is the inner product of the classes of `f` and `g` in `L²`. -/
theorem pair_eq {f g : Space → Space} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ y, inner ℝ (f y) (g y) = inner ℝ (hf.toLp f) (hg.toLp g) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y h1 h2
  rw [h1, h2]

section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

/-- For a continuous linear map `L : E →L[ℝ] F` between real normed spaces and a locally integrable
`f : ℝ³ → E`, the map `y ↦ L (f y)` is locally integrable. -/
theorem locallyIntegrable_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : Space → E}
    (hf : LocallyIntegrable f volume) : LocallyIntegrable (fun y => L (f y)) volume :=
  locint_comp hf L

end

open MeasureTheory Filter Topology ContinuousLinearMap in
open scoped Convolution ContDiff ENNReal in
/-- Let `ρ : ℝ³ → ℝ` be nonnegative and integrable with `∫ t, ρ t = 1`, and `v : ℝ³ → ℝ³` with
`t ↦ ρ t • v t` and `t ↦ ρ t * ‖v t‖ ^ 6` integrable. Then
`‖∫ t, ρ t • v t‖ ^ 6 ≤ ∫ t, ρ t * ‖v t‖ ^ 6`. The bound `a ^ 6 + 6 * a ^ 5 * (r - a) ≤ r ^ 6`
with `r = ‖v t‖` and `a = ∫ t, ρ t * ‖v t‖` is integrated against `ρ`. -/
theorem sixth_norm_average_le {ρ : Space → ℝ} (hρ : ∀ t, 0 ≤ ρ t) (hρi : Integrable ρ)
    (hρ1 : ∫ t, ρ t = 1) {v : Space → Space} (hv : Integrable (fun t => ρ t • v t))
    (hv6 : Integrable (fun t => ρ t * ‖v t‖ ^ 6)) :
    ‖∫ t, ρ t • v t‖ ^ 6 ≤ ∫ t, ρ t * ‖v t‖ ^ 6 := by
  have hnorm : ∀ t, ‖ρ t • v t‖ = ρ t * ‖v t‖ := fun t => by
    rw [norm_smul, Real.norm_of_nonneg (hρ t)]
  have hn : Integrable (fun t => ρ t * ‖v t‖) := hv.norm.congr (Eventually.of_forall hnorm)
  obtain ⟨a, ha_def⟩ : ∃ a, ∫ t, ρ t * ‖v t‖ = a := ⟨_, rfl⟩
  have ha : 0 ≤ a := ha_def ▸ integral_nonneg fun t => mul_nonneg (hρ t) (norm_nonneg _)
  have hA : ‖∫ t, ρ t • v t‖ ≤ a := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp_rw [hnorm]
    exact ha_def
  have hpt : ∀ t, a ^ 6 * ρ t + 6 * a ^ 5 * (ρ t * ‖v t‖) - 6 * a ^ 6 * ρ t ≤
      ρ t * ‖v t‖ ^ 6 := by
    intro t
    have := mul_le_mul_of_nonneg_left (pow_add_mul_sub_le_pow_six (norm_nonneg (v t)) ha) (hρ t)
    nlinarith
  have hi1 : Integrable (fun t => a ^ 6 * ρ t + 6 * a ^ 5 * (ρ t * ‖v t‖)) :=
    (hρi.const_mul _).add (hn.const_mul _)
  have hi : Integrable (fun t => a ^ 6 * ρ t + 6 * a ^ 5 * (ρ t * ‖v t‖) - 6 * a ^ 6 * ρ t) :=
    hi1.sub (hρi.const_mul _)
  have hint : ∫ t, (a ^ 6 * ρ t + 6 * a ^ 5 * (ρ t * ‖v t‖) - 6 * a ^ 6 * ρ t) = a ^ 6 := by
    rw [integral_sub hi1 (hρi.const_mul _), integral_add (hρi.const_mul _) (hn.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hρ1, ha_def]
    ring
  calc ‖∫ t, ρ t • v t‖ ^ 6 ≤ a ^ 6 := pow_le_pow_left₀ (norm_nonneg _) hA 6
    _ = _ := hint.symm
    _ ≤ _ := integral_mono hi hv6 hpt

section

open MeasureTheory Filter Topology ContinuousLinearMap
open scoped ENNReal ContDiff Convolution

/-- For every index `i`, the coordinate plane `{y | y i = 0}` of `ℝ³` has Lebesgue measure zero. It
is a proper linear subspace. -/
theorem coord_null (i : Fin 3) : volume {y : Breakdown.Space | y i = 0} = 0 := by
  have hne : LinearMap.ker ((EuclideanSpace.proj i : Breakdown.Space →L[ℝ] ℝ) : Breakdown.Space →ₗ[ℝ] ℝ) ≠ ⊤ := by
    intro htop
    have h : EuclideanSpace.single i (1 : ℝ) ∈
        LinearMap.ker ((EuclideanSpace.proj i : Breakdown.Space →L[ℝ] ℝ) : Breakdown.Space →ₗ[ℝ] ℝ) := by
      rw [htop]
      exact Submodule.mem_top
    simp at h
  have h := Measure.addHaar_submodule volume _ hne
  convert h using 2
  ext y
  simp

/-- Let `ρ : ℝ³ → ℝ` be nonnegative and integrable with `∫ t, ρ t = 1`, and `v : ℝ³ → ℝ³` with
`t ↦ ρ t • v t` and `t ↦ ρ t * ‖v t‖ ^ 2` integrable. Then
`‖∫ t, ρ t • v t‖ ^ 2 ≤ ∫ t, ρ t * ‖v t‖ ^ 2`. With `A = ∫ t, ρ t • v t`, the inequality
`0 ≤ ρ t * ‖v t - A‖ ^ 2` is integrated. -/
theorem sq_norm_average_le {ρ : Space → ℝ} (hρ : ∀ t, 0 ≤ ρ t) (hρi : Integrable ρ)
    (hρ1 : ∫ t, ρ t = 1) {v : Space → Space} (hv : Integrable (fun t => ρ t • v t))
    (hv2 : Integrable (fun t => ρ t * ‖v t‖ ^ 2)) :
    ‖∫ t, ρ t • v t‖ ^ 2 ≤ ∫ t, ρ t * ‖v t‖ ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A, ∫ t, ρ t • v t = A := ⟨_, rfl⟩
  rw [hA]
  have hpt : ∀ t, 2 * inner ℝ A (ρ t • v t) - ρ t * ‖A‖ ^ 2 ≤ ρ t * ‖v t‖ ^ 2 := by
    intro t
    have h0 : 0 ≤ ρ t * ‖v t - A‖ ^ 2 := mul_nonneg (hρ t) (sq_nonneg _)
    rw [norm_sub_sq_real] at h0
    rw [inner_smul_right, real_inner_comm]
    nlinarith
  have hi1 : Integrable (fun t => 2 * inner ℝ A (ρ t • v t)) := (hv.const_inner A).const_mul 2
  have hi : Integrable (fun t => 2 * inner ℝ A (ρ t • v t) - ρ t * ‖A‖ ^ 2) :=
    hi1.sub (hρi.mul_const _)
  calc ‖A‖ ^ 2 = ∫ t, (2 * inner ℝ A (ρ t • v t) - ρ t * ‖A‖ ^ 2) := by
        rw [integral_sub hi1 (hρi.mul_const _), integral_const_mul, integral_inner hv, hA,
          integral_mul_const, hρ1, real_inner_self_eq_norm_sq]
        ring
    _ ≤ ∫ t, ρ t * ‖v t‖ ^ 2 := integral_mono hi hv2 hpt

end

section

open MeasureTheory Matrix Filter Topology
open scoped ContDiff ENNReal Convolution

/-- If `v : ℝ³ → ℝ³` is locally integrable, then for every index `k` the coordinate `y ↦ v y k` is
locally integrable, because `|v y k| ≤ ‖v y‖`. -/
theorem loc_coord {v : Space → Space} (hv : LocallyIntegrable v volume) (k : Fin 3) :
    LocallyIntegrable (fun y => v y k) volume :=
  hv.mono ((EuclideanSpace.proj k : Space →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
      hv.aestronglyMeasurable) (ae_of_all _ fun y => PiLp.norm_apply_le (v y) k)

/-- If `f : ℝ³ → (ℝ³ →L[ℝ] ℝ³)` and `g : ℝ³ → ℝ³` are almost everywhere strongly measurable, then
so is `y ↦ f y (g y)`. -/
theorem aesm_apply {f : Space → (Space →L[ℝ] Space)} {g : Space → Space} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) : AEStronglyMeasurable (fun y => f y (g y)) volume :=
  isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hf.prodMk hg)

end

open MeasureTheory Metric Set in
open scoped ContDiff in
/-- The function `x ↦ (1 + ‖x‖) ^ (-4)` is integrable on `ℝ³`. -/
theorem integrable_four : Integrable (fun x : Space => (1 + ‖x‖) ^ (-(4 : ℝ))) :=
  integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)

section

open MeasureTheory Real
open scoped ContDiff

/-- Let `f : ℝ³ → ℝ` be almost everywhere strongly measurable and `a < 3 < b`. If
`‖f z‖ ≤ C * ‖z‖ ^ (-a)` for `‖z‖ ≤ 1` and `‖f z‖ ≤ C * ‖z‖ ^ (-b)` for `1 ≤ ‖z‖`, then `f` is
integrable. On the unit ball `‖z‖ ^ (-a)` is integrable, and outside it
`‖z‖ ^ (-b) ≤ 2 ^ b * (1 + ‖z‖) ^ (-b)`, which is integrable. -/
theorem integrable_of_near_far {f : Breakdown.Space → ℝ} (hf : AEStronglyMeasurable f volume) {a b C : ℝ}
    (ha : a < 3) (hb : 3 < b) (hnear : ∀ z : Breakdown.Space, ‖z‖ ≤ 1 → ‖f z‖ ≤ C * ‖z‖ ^ (-a))
    (hfar : ∀ z : Breakdown.Space, 1 ≤ ‖z‖ → ‖f z‖ ≤ C * ‖z‖ ^ (-b)) : Integrable f := by
  have hfin : Module.finrank ℝ Breakdown.Space = 3 := finrank_euclideanSpace_fin
  have hC : 0 ≤ C := by
    have hn : ‖(EuclideanSpace.single 0 1 : Breakdown.Space)‖ = 1 := by simp
    have := hfar (EuclideanSpace.single 0 1) hn.ge
    rw [hn, Real.one_rpow, mul_one] at this
    exact (norm_nonneg _).trans this
  have hball : IntegrableOn f (Metric.ball 0 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := C) (by rw [hfin]; norm_num) (by rw [hfin]; exact_mod_cast ha) ?_ hf
    refine (ae_restrict_mem measurableSet_ball).mono fun z hz => hnear z ?_
    have : ‖z‖ < 1 := by simpa using hz
    exact this.le
  have hcomp : IntegrableOn f (Metric.ball (0 : Breakdown.Space) 1)ᶜ volume := by
    have hint : Integrable (fun z : Breakdown.Space => (1 + ‖z‖) ^ (-b)) :=
      integrable_one_add_norm (by rw [hfin]; exact_mod_cast hb)
    refine Integrable.mono' ((hint.const_mul (C * 2 ^ b)).integrableOn) hf.restrict ?_
    refine (ae_restrict_mem measurableSet_ball.compl).mono fun z hz => ?_
    have hz1 : 1 ≤ ‖z‖ := by simpa using hz
    have hzpos : 0 < ‖z‖ := by linarith
    have key : ‖z‖ ^ (-b) ≤ 2 ^ b * (1 + ‖z‖) ^ (-b) := by
      rw [Real.rpow_neg hzpos.le, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      rw [div_mul_eq_mul_div, one_le_div (by positivity), ← Real.mul_rpow (by norm_num) hzpos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    calc ‖f z‖ ≤ C * ‖z‖ ^ (-b) := hfar z hz1
      _ ≤ C * (2 ^ b * (1 + ‖z‖) ^ (-b)) := mul_le_mul_of_nonneg_left key hC
      _ = C * 2 ^ b * (1 + ‖z‖) ^ (-b) := by ring
  have := hball.union hcomp
  rwa [Set.union_compl_self, integrableOn_univ] at this

/-- Let `v`, `φ : ℝ³ → ℝ³` be continuous, `φ` with compact support, and `v` in `L²` or bounded.
Then there is a real `A` such that for every `w` the function `x ↦ ‖v x‖ * ‖φ (x + w)‖` is
integrable with integral at most `A`. In the first case `A` is the sum of the integrals of
`‖v x‖ ^ 2` and `‖φ x‖ ^ 2`; in the second, a bound of `‖v‖` times the integral of `‖φ x‖`. -/
theorem exists_bound_translate (v φ : Breakdown.Space → Breakdown.Space) (hv : Continuous v)
    (hv2 : MemLp v 2 volume ∨ ∃ C : ℝ, ∀ y, ‖v y‖ ≤ C) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∃ A : ℝ, ∀ w : Breakdown.Space, Integrable (fun x => ‖v x‖ * ‖φ (x + w)‖) ∧ ∫ x, ‖v x‖ * ‖φ (x + w)‖ ≤ A := by
  have hint : ∀ w : Breakdown.Space, Integrable (fun x => ‖v x‖ * ‖φ (x + w)‖) := by
    intro w
    have hc : HasCompactSupport (fun x => φ (x + w)) := hφc.comp_homeomorph (Homeomorph.addRight w)
    refine (hv.norm.mul (hφ.comp (continuous_add_const w)).norm).integrable_of_hasCompactSupport ?_
    exact hc.norm.mul_left
  have hφi : Integrable (fun x => ‖φ x‖) := (hφ.integrable_of_hasCompactSupport hφc).norm
  rcases hv2 with hL | ⟨C, hC⟩
  · have hL2 : MemLp v ((2 : ℕ) : ENNReal) volume := by exact_mod_cast hL
    have hv2i : Integrable (fun x => ‖v x‖ ^ 2) := hL2.integrable_norm_pow two_ne_zero
    have hφL : MemLp φ ((2 : ℕ) : ENNReal) volume := hφ.memLp_of_hasCompactSupport hφc
    have hφ2i : Integrable (fun x => ‖φ x‖ ^ 2) := hφL.integrable_norm_pow two_ne_zero
    refine ⟨(∫ x, ‖v x‖ ^ 2) + ∫ x, ‖φ x‖ ^ 2, fun w => ⟨hint w, ?_⟩⟩
    have hs : Integrable (fun x => ‖φ (x + w)‖ ^ 2) := hφ2i.comp_add_right w
    calc ∫ x, ‖v x‖ * ‖φ (x + w)‖ ≤ ∫ x, (‖v x‖ ^ 2 + ‖φ (x + w)‖ ^ 2) := by
          refine integral_mono (hint w) (hv2i.add hs) fun x => ?_
          nlinarith [sq_nonneg (‖v x‖ - ‖φ (x + w)‖), norm_nonneg (v x), norm_nonneg (φ (x + w))]
      _ = (∫ x, ‖v x‖ ^ 2) + ∫ x, ‖φ x‖ ^ 2 := by
          rw [integral_add hv2i hs, integral_add_right_eq_self (fun x => ‖φ x‖ ^ 2) w]
  · refine ⟨C * ∫ x, ‖φ x‖, fun w => ⟨hint w, ?_⟩⟩
    calc ∫ x, ‖v x‖ * ‖φ (x + w)‖ ≤ ∫ x, C * ‖φ (x + w)‖ := by
          refine integral_mono (hint w) ((hφi.comp_add_right w).const_mul C) fun x => ?_
          exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
      _ = C * ∫ x, ‖φ x‖ := by
          rw [integral_const_mul, integral_add_right_eq_self (fun x => ‖φ x‖) w]

end

open MeasureTheory Real in
open scoped ContDiff ENNReal FourierTransform in
/-- Let `g` from `ℝ³` to a normed group be almost everywhere strongly measurable, and `β > -3`. If
`g ξ = 0` whenever `R < ‖ξ‖`, and `‖g ξ‖ ≤ C * ‖ξ‖ ^ β` for every `ξ ≠ 0`, then `g` is
integrable. It vanishes outside the ball of radius `|R| + 1`, on which `‖ξ‖ ^ β` is integrable. -/
theorem integrable_of_rpow_bound {E : Type*} [NormedAddCommGroup E] {g : Breakdown.Space → E}
    (hm : AEStronglyMeasurable g volume) {R C β : ℝ} (hβ : -3 < β)
    (hR : ∀ ξ : Breakdown.Space, R < ‖ξ‖ → g ξ = 0) (hC : ∀ ξ : Breakdown.Space, ξ ≠ 0 → ‖g ξ‖ ≤ C * ‖ξ‖ ^ β) :
    Integrable g := by
  have hae : ∀ᵐ ξ ∂(volume : Measure Breakdown.Space), ξ ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  have hball : IntegrableOn g (Metric.ball 0 (|R| + 1)) volume := by
    refine integrableOn_ball_of_norm_le_rpow (by simp) (α := -β) (C := C) ?_ ?_ hm
    · simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat]
      linarith
    · exact ae_restrict_of_ae (hae.mono fun ξ hξ => by rw [neg_neg]; exact hC ξ hξ)
  refine hball.integrable_of_forall_notMem_eq_zero fun ξ hξ => ?_
  have : |R| + 1 ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hξ
  exact hR ξ (by linarith [le_abs_self R])

open MeasureTheory Set in
open scoped ContDiff in
/-- If `g : ℝ³ → ℝ³` is locally integrable, then for every fixed `c` in `ℝ³` the function
`y ↦ inner ℝ (g y) c` is locally integrable. -/
theorem loc_inner {g : Space → Space} (hg : LocallyIntegrable g volume) (c : Space) :
    LocallyIntegrable (fun y => inner ℝ (g y) c) volume :=
  locallyIntegrable_iff.2 fun _ hK => (hg.integrableOn_isCompact hK).inner_const c

open MeasureTheory Set in
open scoped ContDiff ENNReal in
/-- If `g : ℝ³ → (ℝ³ →L[ℝ] ℝ³)` is locally integrable, then for every index `i` the column
`y ↦ g y (unitVector i)` is locally integrable. -/
theorem locallyIntegrable_column {g : Space → (Space →L[ℝ] Space)} (hg : LocallyIntegrable g volume) (i : Fin 3) :
    LocallyIntegrable (fun y => g y (unitVector i)) volume :=
  locallyIntegrable_iff.2 fun _ hK => (hg.integrableOn_isCompact hK).apply_continuousLinearMap (unitVector i)

open MeasureTheory Set in
open scoped ENNReal in
/-- The plane `{y | y 2 = 0}` of `ℝ³` has Lebesgue measure zero. This is `coord_null` for the third
coordinate. -/
theorem plane_null : (volume : Measure Breakdown.Space) {y | y 2 = 0} = 0 := coord_null 2

open MeasureTheory Set Filter in
open scoped ContDiff in
/-- For every index `i`, the coordinate function `z ↦ z i` on `ℝ³` is measurable. -/
theorem coord_measurable (i : Fin 3) : Measurable fun z : Space => z i :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.measurable

open MeasureTheory Set Filter in
open scoped ContDiff ENNReal Topology in
/-- The product of Lebesgue measure on `ℝ` restricted to `[0, 1]` with Lebesgue measure on `ℝ³` is
Lebesgue measure on `ℝ × ℝ³` restricted to `[0, 1] × ℝ³`. -/
theorem restrict_eq : ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)).prod (volume : Measure Space) =
    (volume : Measure (ℝ × Space)).restrict (Icc 0 1 ×ˢ univ) := Eq.symm restrict_eq_prod

open MeasureTheory Set Filter in
open scoped ENNReal in
/-- If `g : ℝ³ → (ℝ³ →L[ℝ] ℝ³)` is locally integrable, then for every vector `v` the map `y ↦ g y v`
is locally integrable. -/
theorem locallyIntegrable_apply {g : Space → (Space →L[ℝ] Space)} (hg : LocallyIntegrable g volume)
    (v : Space) : LocallyIntegrable (fun y => g y v) volume :=
  locallyIntegrable_iff.2 fun K hK =>
    Integrable.apply_continuousLinearMap (locallyIntegrable_iff.1 hg K hK) v

open MeasureTheory Set Metric in
/-- If `f`, `g : ℝ³ → ℝ` are continuous and `g` has compact support, then `x ↦ f x * g x` is
integrable. -/
theorem integrable_mul_right {f g : Space → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hgc : HasCompactSupport g) : Integrable (fun x => f x * g x) :=
  (hf.mul hg).integrable_of_hasCompactSupport hgc.mul_left

section

open MeasureTheory Set Real
open scoped ContDiff ENNReal

/-- If `w : ℝ³ → ℝ³` is continuous and `∫⁻ x, ENNReal.ofReal (‖w x‖ ^ 2) ≤ ENNReal.ofReal A` for a
real `A`, then `x ↦ ‖w x‖ ^ 2` is integrable. The function is continuous and nonnegative with
finite lower integral. -/
theorem integrable_sq_of_lintegral_le {w : Space → Space} (hw : Continuous w) {A : ℝ}
    (h : ∫⁻ x, ENNReal.ofReal (‖w x‖ ^ 2) ≤ ENNReal.ofReal A) :
    Integrable (fun x => ‖w x‖ ^ 2) := by
  refine ⟨(hw.norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => by positivity)]
  exact h.trans_lt ENNReal.ofReal_lt_top

/-- Let `F : ℝ³ → ℝ` be continuous and `Φ : ℝ³ → ℝ³` have compact support. If `F x = 0` for every
`x` outside the closed support `tsupport Φ`, then `F` is integrable. -/
theorem idt_integrable {F : Space → ℝ} (hF : Continuous F) {Φ : Space → Space}
    (hc : HasCompactSupport Φ) (h : ∀ x, x ∉ tsupport Φ → F x = 0) : Integrable F :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.intro hc h)

/-- If `a`, `b : ℝ³ → ℝ³` are continuous and `x ↦ ‖a x‖ ^ 2`, `x ↦ ‖b x‖ ^ 2` are integrable, then
`x ↦ ‖(a - b) x‖ ^ 2` is integrable, because `‖a x - b x‖ ^ 2 ≤ 2 * (‖a x‖ ^ 2 + ‖b x‖ ^ 2)`. -/
theorem integrable_sq_sub_field {a b : Space → Space} (ha : Continuous a) (hb : Continuous b)
    (ha2 : Integrable (fun x => ‖a x‖ ^ 2)) (hb2 : Integrable (fun x => ‖b x‖ ^ 2)) :
    Integrable (fun x => ‖(a - b) x‖ ^ 2) := by
  have hs : Integrable (fun x => ‖a x‖ ^ 2 + ‖b x‖ ^ 2) := ha2.add hb2
  refine (hs.const_mul 2).mono' ((ha.sub hb).norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  show ‖‖a x - b x‖ ^ 2‖ ≤ 2 * (‖a x‖ ^ 2 + ‖b x‖ ^ 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := norm_sub_le (a x) (b x)
  have h2 : ‖a x - b x‖ ^ 2 ≤ (‖a x‖ + ‖b x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a x‖ - ‖b x‖)]

end

open MeasureTheory Set Real in
open scoped ContDiff ENNReal Convolution in
/-- For integrable functions `f i j : ℝ³ → ℝ`, with `i`, `j` in `Fin 3`,
`∫ x, ∑ i, ∑ j, f i j x = ∑ i, ∑ j, ∫ x, f i j x`. -/
theorem integral_sum_sum {f : Fin 3 → Fin 3 → Space → ℝ}
    (hf : ∀ i j, Integrable (f i j)) :
    ∫ x, ∑ i, ∑ j, f i j x = ∑ i, ∑ j, ∫ x, f i j x := by
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hf i j)

open MeasureTheory Set Real in
open scoped ContDiff ENNReal NNReal in
/-- Let `f : ℝ³ → ℝ` be continuous with compact support and nonnegative at every point, and let
`n ≠ 0` be a natural number. Then `eLpNorm f n volume`, the `Lⁿ` norm of `f`, equals
`ENNReal.ofReal ((∫ x, f x ^ n) ^ (1 / n))`. The power `f ^ n` is integrable, so its lower
integral is its integral. -/
theorem eLpNorm_nat_eq {f : Space → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (h0 : ∀ x, 0 ≤ f x) {n : ℕ} (hn : n ≠ 0) :
    eLpNorm f ((n : ℝ≥0) : ℝ≥0∞) volume = ENNReal.ofReal ((∫ x, f x ^ n) ^ (1 / (n : ℝ))) := by
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
  rw [eLpNorm_nnreal_eq_lintegral hn' hf.aestronglyMeasurable]
  have hpt : ∀ x, ‖f x‖ₑ ^ ((n : ℝ≥0) : ℝ) = ENNReal.ofReal (f x ^ n) := by
    intro x
    rw [NNReal.coe_natCast, ENNReal.rpow_natCast, eNorm_eq_ofReal (h0 x),
      ENNReal.ofReal_pow (h0 x)]
  simp_rw [hpt]
  have hint : Integrable (fun x => f x ^ n) volume :=
    (hf.pow n).integrable_of_hasCompactSupport
      (hc.comp_left (g := fun t : ℝ => t ^ n) (zero_pow hn))
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => pow_nonneg (h0 x) n),
    NNReal.coe_natCast, ENNReal.ofReal_rpow_of_nonneg
      (integral_nonneg fun x => pow_nonneg (h0 x) n) (by positivity)]

section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

/-- If `a`, `b : ℝ³ → ℝ³` are continuous and `b` has compact support, then
`x ↦ inner ℝ (a x) (b x)` is integrable. The function is continuous and vanishes outside the
support of `b`. -/
theorem integrable_inner_compact_right {a b : Space → Space} (ha : Continuous a) (hb : Continuous b)
    (hs : HasCompactSupport b) : Integrable (fun x => inner ℝ (a x) (b x)) := by
  refine (ha.inner hb).integrable_of_hasCompactSupport ?_
  exact hs.mono' (fun x hx => subset_tsupport _ (fun h => hx (by simp [h])))

/-- For every real `r > 3`, the function `y ↦ (1 + ‖y‖) ^ (-r)` is integrable on `ℝ³`. -/
theorem space_weight_integrable {r : ℝ} (hr : 3 < r) :
    Integrable (fun y : Space => (1 + ‖y‖) ^ (-r)) volume :=
  integrable_one_add_norm (by simpa [finrank_euclideanSpace_fin] using hr)

end

open MeasureTheory Set Real Filter in
open scoped ContDiff in
/-- If `a`, `b : ℝ³ → ℝ` are continuous and `a` has compact support, then `z ↦ a z * b z` is
integrable. -/
theorem integrable_mul_of_support {a b : Space → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hs : HasCompactSupport a) : Integrable (fun z => a z * b z) :=
  (ha.mul hb).integrable_of_hasCompactSupport (hs.mul_right (f' := b))

section

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal FourierTransform Topology

/-- For every natural number `k`, the map `ξ ↦ ENNReal.ofReal ((1 + ‖ξ‖) ^ k)` on `ℝ³` is
measurable. -/
theorem measurable_weight (k : ℕ) : Measurable (fun ξ : Space => ENNReal.ofReal ((1 + ‖ξ‖) ^ k)) :=
  (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun ξ : Space => (1 + ‖ξ‖) ^ k)).measurable

/-- For almost everywhere measurable `a`, `b : ℝ³ → ℝ≥0∞`,
`∫⁻ ξ, ∫⁻ η, a η * b (ξ - η) = (∫⁻ η, a η) * ∫⁻ η, b η`. By Tonelli's theorem and the
invariance of Lebesgue measure under translation. -/
theorem lintegral_conv (a b : Breakdown.Space → ℝ≥0∞) (ha : AEMeasurable a volume)
    (hb : AEMeasurable b volume) :
    ∫⁻ ξ, ∫⁻ η, a η * b (ξ - η) = (∫⁻ η, a η) * ∫⁻ η, b η := by
  have hm : AEMeasurable (Function.uncurry fun ξ η : Breakdown.Space => a η * b (ξ - η))
      ((volume : Measure Breakdown.Space).prod volume) :=
    (ha.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (hb.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_of_right_invariant volume volume))
  rw [lintegral_lintegral_swap hm]
  have h : ∀ η : Breakdown.Space, ∫⁻ ξ, a η * b (ξ - η) = a η * ∫⁻ ξ, b ξ := fun η => by
    have hb' : AEMeasurable (fun ξ => b (ξ - η)) volume :=
      hb.comp_quasiMeasurePreserving (measurePreserving_sub_right volume η).quasiMeasurePreserving
    rw [lintegral_const_mul'' _ hb', lintegral_sub_right_eq_self]
  simp_rw [h]
  rw [lintegral_mul_const'' _ ha]

/-- If `v : ℝ³ → ℂ` is almost everywhere strongly measurable, then for every `ξ` in `ℝ³` so is
`η ↦ v (ξ - η)`. -/
theorem aesm_shift {v : Space → ℂ} (hv : AEStronglyMeasurable v volume) (ξ : Space) :
    AEStronglyMeasurable (fun η => v (ξ - η)) volume :=
  hv.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left_of_right_invariant volume ξ)

/-- For an almost everywhere strongly measurable `f : ℝ³ → ℂ`, the `L²` norm is
`eLpNorm f 2 volume = (∫⁻ η, ‖f η‖ₑ ^ 2) ^ (1 / 2)`. -/
theorem eLpNorm_two_eq {f : Space → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 volume = (∫⁻ η, ‖f η‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  simp

/-- For every `a > 0`, the Gaussian `ξ ↦ Real.exp (-(a * ‖ξ‖ ^ 2))` is integrable on `ℝ³`. It is
the norm of a complex Gaussian, which is integrable. -/
theorem integrable_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun ξ : Breakdown.Space => Real.exp (-(a * ‖ξ‖ ^ 2))) volume := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Breakdown.Space) (b := (a : ℂ))
    (by simpa using ha) 0 0
  refine h.norm.congr (Eventually.of_forall fun ξ => ?_)
  have e : -(a : ℂ) * ((‖ξ‖ : ℝ) : ℂ) ^ 2 + 0 * ((inner ℝ (0 : Breakdown.Space) ξ : ℝ) : ℂ) =
      ((-(a * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  simp only [e, Complex.norm_exp_ofReal]

end

section

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal Topology

/-- If `f : ℝ³ → ℝ³` is continuous and `∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ≤ ENNReal.ofReal a` for a
real `a`, then `f` is in `L²` (`MemLp f 2 volume`). The square of the norm is continuous with
finite lower integral, hence integrable. -/
theorem memLp_of_energy {f : Space → Space} (hf : Continuous f) {a : ℝ}
    (h : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ≤ ENNReal.ofReal a) : MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  refine ⟨(hf.norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => by positivity)]
  exact h.trans_lt ENNReal.ofReal_lt_top

/-- Let `f`, `g : ℝ³ → ℝ³` with `f` continuous, and `a`, `b` real. If the lower integrals of
`ENNReal.ofReal (‖f x‖ ^ 2)` and `ENNReal.ofReal (‖g x‖ ^ 2)` are at most `ENNReal.ofReal a`
and `ENNReal.ofReal b` respectively, then that of `ENNReal.ofReal (‖g x - f x‖ ^ 2)` is at most
`ENNReal.ofReal (2 * |a| + 2 * |b|)`, as `‖g x - f x‖ ^ 2 ≤ 2 * ‖f x‖ ^ 2 + 2 * ‖g x‖ ^ 2`. -/
theorem lintegral_norm_sub_sq_le {f g : Breakdown.Space → Breakdown.Space} {a b : ℝ} (hfc : Continuous f)
    (hf : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ≤ ENNReal.ofReal a)
    (hg : ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ≤ ENNReal.ofReal b) :
    ∫⁻ x, ENNReal.ofReal (‖g x - f x‖ ^ 2) ≤ ENNReal.ofReal (2 * |a| + 2 * |b|) := by
  have hmf : Measurable (fun x => ENNReal.ofReal (2 * ‖f x‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((hfc.norm.pow 2).const_mul 2).measurable
  have hpt : ∀ x, ENNReal.ofReal (‖g x - f x‖ ^ 2) ≤
      ENNReal.ofReal (2 * ‖f x‖ ^ 2) + ENNReal.ofReal (2 * ‖g x‖ ^ 2) := by
    intro x
    have h1 : ‖g x - f x‖ ^ 2 ≤ 2 * ‖f x‖ ^ 2 + 2 * ‖g x‖ ^ 2 := by
      have := norm_sub_le (g x) (f x)
      nlinarith [mul_self_le_mul_self (norm_nonneg _) this, sq_nonneg (‖g x‖ - ‖f x‖)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h1
  have hsc : ∀ h : Breakdown.Space → Breakdown.Space, (∫⁻ x, ENNReal.ofReal (2 * ‖h x‖ ^ 2)) =
      ENNReal.ofReal 2 * ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ 2) := by
    intro h
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_mul (by norm_num)]
  have h2a : ENNReal.ofReal 2 * ENNReal.ofReal a ≤ ENNReal.ofReal (2 * |a|) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [le_abs_self a])
  have h2b : ENNReal.ofReal 2 * ENNReal.ofReal b ≤ ENNReal.ofReal (2 * |b|) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [le_abs_self b])
  calc ∫⁻ x, ENNReal.ofReal (‖g x - f x‖ ^ 2)
      ≤ ∫⁻ x, (ENNReal.ofReal (2 * ‖f x‖ ^ 2) + ENNReal.ofReal (2 * ‖g x‖ ^ 2)) :=
        lintegral_mono hpt
    _ = (∫⁻ x, ENNReal.ofReal (2 * ‖f x‖ ^ 2)) + ∫⁻ x, ENNReal.ofReal (2 * ‖g x‖ ^ 2) :=
        lintegral_add_left hmf _
    _ = ENNReal.ofReal 2 * (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2)) +
        ENNReal.ofReal 2 * ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) := by rw [hsc f, hsc g]
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal a + ENNReal.ofReal 2 * ENNReal.ofReal b := by
        gcongr
    _ ≤ ENNReal.ofReal (2 * |a|) + ENNReal.ofReal (2 * |b|) := add_le_add h2a h2b
    _ = ENNReal.ofReal (2 * |a| + 2 * |b|) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- If `f : ℝ³ → ℝ³` is almost everywhere strongly measurable and not almost everywhere zero, then
there is a natural number `n` for which the `L⁶` norm of `f` over the open ball of radius `n`
about `0`, `eLpNorm f 6 (volume.restrict (Metric.ball 0 n))`, is not zero. Otherwise `f`
vanishes almost everywhere on each of these balls, and they cover `ℝ³`. -/
theorem someBallNormNeZero (f : Breakdown.Space → Breakdown.Space)
    (_hf : AEStronglyMeasurable f volume) (hne : ¬ f =ᵐ[volume] 0) :
    ∃ n : ℕ, eLpNorm f 6 (volume.restrict (Metric.ball (0 : Breakdown.Space) n)) ≠ 0 := by
  by_contra h
  push Not at h
  apply hne
  have e2 : ∀ n : ℕ, ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : Breakdown.Space) n)),
      f y = (0 : Breakdown.Space → Breakdown.Space) y := fun n =>
    (eLpNorm_eq_zero_iff (by norm_num)).1 (h n)
  have e3 := (ae_restrict_iUnion_iff (fun n : ℕ => Metric.ball (0 : Breakdown.Space) n) _).2 e2
  rwa [Metric.iUnion_ball_nat, Measure.restrict_univ] at e3

end

open MeasureTheory Set Real Filter in
open scoped ENNReal FourierTransform in
/-- For almost everywhere measurable `a`, `c : ℝ³ → ℝ≥0∞`,
`(∫⁻ η, a η * c η) ^ 2 ≤ (∫⁻ η, a η) * ∫⁻ η, a η * c η ^ 2`. By Hölder's inequality with
exponents 2 and 2 for the factors `a ^ (1/2)` and `(a * c ^ 2) ^ (1/2)`. -/
theorem sq_lintegral_mul_le (a c : Space → ℝ≥0∞) (ha : AEMeasurable a) (hc : AEMeasurable c) :
    (∫⁻ η, a η * c η) ^ 2 ≤ (∫⁻ η, a η) * ∫⁻ η, a η * c η ^ 2 := by
  have hg : AEMeasurable (fun η => a η * c η ^ 2) := ha.mul (hc.pow_const 2)
  have h : ∫⁻ η, a η ^ (1 / 2 : ℝ) * (a η * c η ^ 2) ^ (1 / 2 : ℝ) ≤
      (∫⁻ η, a η) ^ (1 / 2 : ℝ) * (∫⁻ η, a η * c η ^ 2) ^ (1 / 2 : ℝ) :=
    ENNReal.lintegral_mul_norm_pow_le ha hg (by norm_num) (by norm_num) (by norm_num)
  have k1 : ∀ z : ℝ≥0∞, (z ^ 2) ^ (1 / 2 : ℝ) = z := by
    intro z
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have k2 : ∀ z : ℝ≥0∞, (z ^ (1 / 2 : ℝ)) ^ 2 = z := by
    intro z
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have e : ∀ η, a η ^ (1 / 2 : ℝ) * (a η * c η ^ 2) ^ (1 / 2 : ℝ) = a η * c η := by
    intro η
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← sq, k1, k1]
  simp_rw [e] at h
  calc (∫⁻ η, a η * c η) ^ 2
      ≤ ((∫⁻ η, a η) ^ (1 / 2 : ℝ) * (∫⁻ η, a η * c η ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = (∫⁻ η, a η) * ∫⁻ η, a η * c η ^ 2 := by rw [mul_pow, k2, k2]

open MeasureTheory Set Real Filter in
open scoped ENNReal FourierTransform SchwartzMap in
/-- If `u`, `v : ℝ³ → β` agree almost everywhere, then `ξ ↦ u (-ξ)` and `ξ ↦ v (-ξ)` agree almost
everywhere. The reflection `ξ ↦ -ξ` preserves Lebesgue measure. -/
theorem ae_comp_neg {β : Type*} {u v : Space → β} (hu : u =ᵐ[volume] v) :
    (fun ξ => u (-ξ)) =ᵐ[volume] fun ξ => v (-ξ) :=
  (Measure.measurePreserving_neg (volume : Measure Space)).quasiMeasurePreserving.ae_eq_comp hu

open MeasureTheory Set Real Filter Topology in
open scoped ENNReal ContDiff FourierTransform SchwartzMap ComplexConjugate in
/-- For every `Q : ℝ³ → ℂ` and every `y` in `ℝ³`, the inverse Fourier transform satisfies
`‖𝓕⁻ Q y‖ ≤ ∫ ξ, ‖Q ξ‖`. The norm of an integral is at most the integral of the norm, and the
exponential factor has modulus one. -/
theorem norm_inverseTransform_le_of (Q : Space → ℂ) (y : Space) : ‖𝓕⁻ Q y‖ ≤ ∫ ξ, ‖Q ξ‖ := by
  rw [Real.fourierInv_eq']
  refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun ξ => ?_)))
  simp only [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

open MeasureTheory in
open scoped ContDiff in
/-- Let `A : ℝ³ → (ℝ³ →L[ℝ] E)` be almost everywhere strongly measurable, with `E` a real normed
space. If each column `y ↦ A y (unitVector i)` is locally integrable, then `A` is locally
integrable. The norm of `A y` is at most the sum of the norms of its three columns. -/
theorem loc_of_cols {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Space → (Space →L[ℝ] E)} (hm : AEStronglyMeasurable A volume)
    (hc : ∀ i, LocallyIntegrable (fun y => A y (unitVector i)) volume) : LocallyIntegrable A volume := by
  have hs : LocallyIntegrable (fun y => ∑ i : Fin 3, ‖A y (unitVector i)‖) volume := by
    simp only [Fin.sum_univ_three]
    exact ((loc_norm (hc 0)).add (loc_norm (hc 1))).add (loc_norm (hc 2))
  refine hs.mono hm (Filter.Eventually.of_forall fun y => ?_)
  refine (norm_le_cols (A y)).trans (le_of_eq ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- For `a`, `b : ℝ³ → ℝ` nonnegative at every point and `w₀ ≥ 0`,
`ENNReal.ofReal ((∫ y, a y) + w₀ * ∫ y, b y) ≤ ∫⁻ y, ENNReal.ofReal (a y + w₀ * b y)`.
For `a` and for `b` the integral is at most the lower integral, and the lower integral is
superadditive. -/
theorem sliceEnergy_le (a b : Space → ℝ) {w₀ : ℝ} (hw : 0 ≤ w₀)
    (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y) :
    ENNReal.ofReal ((∫ y, a y) + w₀ * (∫ y, b y)) ≤ ∫⁻ y, ENNReal.ofReal (a y + w₀ * b y) := by
  have e1 : ∫⁻ y, ENNReal.ofReal (a y + w₀ * b y) =
      ∫⁻ y, (ENNReal.ofReal (a y) + ENNReal.ofReal w₀ * ENNReal.ofReal (b y)) := by
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_add (ha y) (mul_nonneg hw (hb y)), ENNReal.ofReal_mul hw]
  rw [e1]
  refine le_trans ?_ (le_lintegral_add _ _)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.ofReal_add_le.trans ?_
  rw [ENNReal.ofReal_mul hw]
  gcongr
  · exact ofReal_integral_le ha
  · exact ofReal_integral_le hb

open MeasureTheory in
open scoped ENNReal in
/-- For `F : ℝ → ℝ³ → ℝ³`, if `z ↦ F z.1 z.2` is almost everywhere strongly measurable for
Lebesgue measure on `ℝ × ℝ³`, then for almost every `σ` in `[0, 1]` the slice `F σ` is almost
everywhere strongly measurable on `ℝ³`. -/
theorem ae_slice_measurable {F : ℝ → Space → Space}
    (hF : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) :
    ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), AEStronglyMeasurable (F σ) volume :=
  (restrict_prod_measurable hF).prodMk_left

open MeasureTheory in
open scoped ENNReal ComplexOrder in
/-- For almost every `z` in `ℝ × ℝ³`, the third coordinate `z.2 2` of the space component is not
zero. The exceptional set is `ℝ × {y | y 2 = 0}`, and the plane `{y | y 2 = 0}` is a null set. -/
theorem ae_height_ne_zero : ∀ᵐ z : ℝ × Breakdown.Space, z.2 2 ≠ 0 := by
  have e : {z : ℝ × Breakdown.Space | z.2 2 = 0} = Set.univ ×ˢ {y : Breakdown.Space | y 2 = 0} := by
    ext z
    simp
  have h : volume {z : ℝ × Breakdown.Space | z.2 2 = 0} = 0 := by
    rw [e, Measure.volume_eq_prod, Measure.prod_prod, plane_null, mul_zero]
  exact measure_eq_zero_iff_ae_notMem.1 h

open MeasureTheory Filter in
open scoped ContDiff ENNReal in
/-- For `f : ℝ³ → ℝ³` with `hf : MemLp f 2 volume`, the class of `f` in `L²` satisfies
`‖hf.toLp f‖ ^ 2 = ∫ y, ‖f y‖ ^ 2`. The left side is the `L²` inner product of the class with
itself. -/
theorem norm_toLp_sq {f : Space → Space} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← pair_eq hf hf]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact real_inner_self_eq_norm_sq _

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal NNReal Convolution in
/-- Let `ρ = φ.normed volume` be a smooth bump function `φ` centred at `0` in `ℝ³` divided by its
integral, `c j : ℝ³ → ℝ³` for `j : Fin 3`, and `E` integrable with `∑ j, ‖c j z‖ ^ 2 ≤ E z` for
every `z`. Then `∑ j, (ρ ⋆ fun z => ‖c j z‖ ^ 2) y ≤ (ρ ⋆ E) y` for every `y`. The integrands
are nonnegative, and their sum is at most `ρ t * E (y - t)`, which is integrable in `t`. -/
theorem conv_sum_le (φ : ContDiffBump (0 : Space)) (c : Fin 3 → Space → Space)
    (E : Space → ℝ) (hE : Integrable E) (hdom : ∀ z, ∑ j : Fin 3, ‖c j z‖ ^ 2 ≤ E z) (y : Space) :
    ∑ j : Fin 3, (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun z => ‖c j z‖ ^ 2) y ≤
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] E) y := by
  have hex := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ) (φ.continuous_normed (μ := volume)) hE.locallyIntegrable y
  have hI : Integrable (fun t => φ.normed volume t * E (y - t)) := by
    simpa [ConvolutionExistsAt] using hex
  simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  exact sum_integral_le Finset.univ (fun j t => φ.normed volume t * ‖c j (y - t)‖ ^ 2) _
    (fun j t => mul_nonneg (φ.nonneg_normed t) (by positivity)) hI fun t => by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hdom _) (φ.nonneg_normed t)

open MeasureTheory Set Filter in
open scoped ENNReal in
/-- Two weak gradients `g`, `g'` of the same field `f` on `ℝ³` (`IsWeakGradient f g` and
`IsWeakGradient f g'`) agree almost everywhere. Their columns have the same integral against
every test function, and a linear map is determined by its three columns. -/
theorem weakGradient_unique {f : Space → Space} {g g' : Space → (Space →L[ℝ] Space)}
    (hg : IsWeakGradient f g) (hg' : IsWeakGradient f g') : g =ᵐ[volume] g' := by
  have hi : ∀ i : Fin 3, ∀ᵐ y, g y (Breakdown.unitVector i) = g' y (Breakdown.unitVector i) := fun i =>
    ae_eq_of_integral_contDiff_smul_eq (locallyIntegrable_apply hg.2.1 _)
      (locallyIntegrable_apply hg'.2.1 _) fun φ h1 h2 => by
        rw [hg.2.2 φ ⟨h1, h2⟩ i, hg'.2.2 φ ⟨h1, h2⟩ i]
  filter_upwards [ae_all_iff.2 hi] with y hy
  exact ext_of_unit hy

open MeasureTheory Set Real Filter in
open scoped ENNReal FourierTransform in
/-- For measurable `a`, `b : ℝ³ → ℝ≥0∞`,
`∫⁻ ξ, (∫⁻ η, a η * b (ξ - η)) ^ 2 ≤ (∫⁻ η, a η) ^ 2 * ∫⁻ ζ, b ζ ^ 2`. By the Cauchy-Schwarz
inequality in `η` with the weight `a`, then Tonelli's theorem and translation invariance. -/
theorem lintegral_conv_sq_le (a b : Breakdown.Space → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b) :
    ∫⁻ ξ, (∫⁻ η, a η * b (ξ - η)) ^ 2 ≤ (∫⁻ η, a η) ^ 2 * ∫⁻ ζ, b ζ ^ 2 := by
  have hm : Measurable (Function.uncurry fun ξ η : Breakdown.Space => a η * b (ξ - η) ^ 2) :=
    (ha.comp measurable_snd).mul ((hb.comp (measurable_fst.sub measurable_snd)).pow_const 2)
  calc ∫⁻ ξ, (∫⁻ η, a η * b (ξ - η)) ^ 2
      ≤ ∫⁻ ξ, (∫⁻ η, a η) * ∫⁻ η, a η * b (ξ - η) ^ 2 :=
        lintegral_mono fun ξ => sq_lintegral_mul_le a _ ha.aemeasurable
          (hb.comp (measurable_const.sub measurable_id)).aemeasurable
    _ = (∫⁻ η, a η) * ∫⁻ ξ, ∫⁻ η, a η * b (ξ - η) ^ 2 :=
        lintegral_const_mul _ hm.lintegral_prod_right'
    _ = (∫⁻ η, a η) * ∫⁻ η, ∫⁻ ξ, a η * b (ξ - η) ^ 2 := by
        rw [lintegral_lintegral_swap hm.aemeasurable]
    _ = (∫⁻ η, a η) * ∫⁻ η, a η * ∫⁻ ζ, b ζ ^ 2 := by
        congr 1
        refine lintegral_congr fun η => ?_
        have hs : Measurable fun ξ : Breakdown.Space => b (ξ - η) ^ 2 :=
          (hb.comp (measurable_id.sub measurable_const)).pow_const 2
        rw [lintegral_const_mul _ hs]
        rw [lintegral_sub_right_eq_self (fun ζ => b ζ ^ 2) η]
    _ = (∫⁻ η, a η) ^ 2 * ∫⁻ ζ, b ζ ^ 2 := by
        rw [lintegral_mul_const _ ha]
        ring

open MeasureTheory Filter in
open scoped ContDiff ENNReal in
/-- For `f`, `g : ℝ³ → ℝ³` in `L²` (`MemLp _ 2 volume`),
`|∫ y, inner ℝ (f y) (g y)| ≤ Real.sqrt (∫ y, ‖f y‖ ^ 2) * Real.sqrt (∫ y, ‖g y‖ ^ 2)`. By the
Cauchy-Schwarz inequality in `L²`. -/
theorem abs_pair {f g : Space → Space} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    |∫ y, inner ℝ (f y) (g y)| ≤ Real.sqrt (∫ y, ‖f y‖ ^ 2) * Real.sqrt (∫ y, ‖g y‖ ^ 2) := by
  rw [pair_eq hf hg, ← norm_toLp_sq hf,
    ← norm_toLp_sq hg, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- Almost every point `y` of `ℝ³` has `y 2 ≠ 0`: the plane where the third coordinate vanishes is a
null set. -/
theorem ae_coord_two_ne_zero : ∀ᵐ y ∂(volume : Measure Breakdown.Space), y 2 ≠ 0 := by
  let L : Breakdown.Space →ₗ[ℝ] ℝ := (EuclideanSpace.proj (2 : Fin 3) : Breakdown.Space →L[ℝ] ℝ).toLinearMap
  have hne : LinearMap.ker L ≠ ⊤ := by
    intro h
    have : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∈ LinearMap.ker L := by rw [h]; trivial
    simp [L] at this
  have h0 := Measure.addHaar_submodule (volume : Measure Breakdown.Space) (LinearMap.ker L) hne
  rw [ae_iff]
  convert h0 using 2
  ext y
  simp [L]

open MeasureTheory Filter Topology in
open scoped ContDiff ENNReal NNReal Convolution in
/-- For `f : ℝ³ → ℝ³` in `L⁶`, the `L⁶` norm of `f` restricted to `{y | n + 1 ≤ ‖y‖}` tends to `0` as
`n → ∞`. -/
theorem eLpNorm_six_tail_tendsto {f : Breakdown.Space → Breakdown.Space} (hf : MemLp f 6 volume) :
    Tendsto (fun n : ℕ => eLpNorm ({y : Breakdown.Space | (n : ℝ) + 1 ≤ ‖y‖}.indicator f) 6 volume) atTop
      (𝓝 0) := by
  have h6 : (6 : ℝ≥0∞) ≠ 0 := by norm_num
  have h6t : (6 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hm : ∀ n : ℕ, AEStronglyMeasurable ({y : Breakdown.Space | (n : ℝ) + 1 ≤ ‖y‖}.indicator f) volume :=
    fun n => hf.aestronglyMeasurable.indicator
      (measurableSet_le measurable_const continuous_norm.measurable)
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal h6 h6t (hm _)]
  have hfin : ∫⁻ y, ‖f y‖ₑ ^ (6 : ℝ≥0∞).toReal ≠ ⊤ :=
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top h6 h6t hf.eLpNorm_lt_top).ne
  have hlim : Tendsto (fun n : ℕ => ∫⁻ y, ‖({y : Breakdown.Space | (n : ℝ) + 1 ≤ ‖y‖}.indicator f) y‖ₑ ^
      (6 : ℝ≥0∞).toReal) atTop (𝓝 (∫⁻ _ : Breakdown.Space, 0)) := by
    refine tendsto_lintegral_of_dominated_convergence' (fun y => ‖f y‖ₑ ^ (6 : ℝ≥0∞).toReal)
      (fun n => ?_) (fun n => ae_of_all _ fun y => ?_) hfin (ae_of_all _ fun y => ?_)
    · exact ((hm n).eNorm.pow_const _)
    · dsimp only
      by_cases hy : y ∈ {y : Breakdown.Space | (n : ℝ) + 1 ≤ ‖y‖}
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
        exact zero_le
    · obtain ⟨N, hN⟩ := exists_nat_ge ‖y‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hy : y ∉ {y : Breakdown.Space | (n : ℝ) + 1 ≤ ‖y‖} := by
        simp only [Set.mem_ofPred_eq, not_le]
        linarith
      rw [Set.indicator_of_notMem hy, eNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
  rw [lintegral_zero] at hlim
  have hc := (ENNReal.continuous_rpow_const (y := 1 / (6 : ℝ≥0∞).toReal)).tendsto 0
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hc
  exact hc.comp hlim

section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- For a continuous `g : ℝ → ℝ³`, `‖∫ t in 0..1, g t‖ ^ 2 ≤ ∫ t in 0..1, ‖g t‖ ^ 2`. -/
theorem norm_intervalIntegral_sq_le {g : ℝ → Space} (hg : Continuous g) :
    ‖∫ t in (0 : ℝ)..1, g t‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2 := by
  set D := ∫ t in (0 : ℝ)..1, g t with hD
  have hi : IntervalIntegrable g volume 0 1 := hg.intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume 0 1 :=
    (hg.norm.pow 2).intervalIntegrable 0 1
  have e1 : ‖D‖ ^ 2 = ∫ t in (0 : ℝ)..1, innerSL ℝ D (g t) := by
    rw [ContinuousLinearMap.intervalIntegral_comp_comm _ hi, ← hD, innerSL_apply_apply,
      real_inner_self_eq_norm_sq]
  have e2 : ∫ t in (0 : ℝ)..1, innerSL ℝ D (g t) ≤
      ∫ t in (0 : ℝ)..1, (‖D‖ ^ 2 / 2 + ‖g t‖ ^ 2 / 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.inner hg).intervalIntegrable 0 1)
      ((continuous_const.add ((hg.norm.pow 2).div_const 2)).intervalIntegrable 0 1) fun t _ => ?_
    rw [innerSL_apply_apply]
    have := real_inner_le_norm D (g t)
    nlinarith [two_mul_le_add_sq ‖D‖ ‖g t‖]
  have e3 : ∫ t in (0 : ℝ)..1, (‖D‖ ^ 2 / 2 + ‖g t‖ ^ 2 / 2) =
      ‖D‖ ^ 2 / 2 + (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2) / 2 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hi2.div_const 2),
      intervalIntegral.integral_const, intervalIntegral.integral_div]
    simp
  linarith

/-- For a smooth `φ : ℝ³ → ℝ³` and `y`, `h` in `ℝ³`,
`φ (y + h) - φ y = ∫ t in 0..1, fderiv ℝ φ (y + t • h) h`. -/
theorem sub_eq_intervalIntegral {φ : Space → Space} (hφ : ContDiff ℝ ∞ φ) (y h : Space) :
    φ (y + h) - φ y = ∫ t in (0 : ℝ)..1, fderiv ℝ φ (y + t • h) h := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hc : Continuous (fun t : ℝ => fderiv ℝ φ (y + t • h) h) :=
    ((hφ.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => φ (y + t • h))]
  · simp
  · intro t _
    have := ((hd (y + t • h)).hasFDerivAt).comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const h).const_add y)
    simpa [Function.comp_def] using this
  · exact hc.intervalIntegrable 0 1

end

open MeasureTheory Set Real Filter in
open scoped ContDiff Topology in
/-- For a continuous `f : ℝ³ → ℝ³` with `‖f x‖ ≤ B` for all `x` and a Schwartz function `ψ`, the
function `x ↦ inner ℝ (f x) (ψ x)` is integrable. -/
theorem integrable_inner_bdd {f : Space → Space} (hf : Continuous f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (ψ : SchwartzMap Space Space) : Integrable (fun x => inner ℝ (f x) (ψ x)) := by
  refine (ψ.integrable.norm.const_mul B).mono' (hf.inner ψ.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  calc ‖inner ℝ (f x) (ψ x)‖ ≤ ‖f x‖ * ‖ψ x‖ := norm_inner_le_norm _ _
    _ ≤ B * ‖ψ x‖ := mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

end Breakdown
