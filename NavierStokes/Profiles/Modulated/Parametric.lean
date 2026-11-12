/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod
import NavierStokes.Analysis.Parametric.Rephase

public import NavierStokes.Profiles.Radial.Modulation
public import NavierStokes.Profiles.Cone.TrueLoop
import Mathlib.Geometry.Manifold.PartitionOfUnity
import PDE.Analysis.Calculus.SpaceTime.TimeFirst

/-!
# Joint periodic primitives and the realization of true-cone loops

Appendix C of the paper modulates the profiles `E, U` by one-periodic loops in the phase
`θ = N log X`, with the loops of Lemma C.1 chosen to lie in the admissible stress cone (Proposition
C.2). The modulation needs zero-mean primitives of the loops in `θ`, smooth jointly in `θ` and the
slow parameters.

The primitives here are normalized interval integrals, and their joint smoothness comes from
parameter integration over a compact interval. A plateau cutoff from
`exists_contDiff_support_eq_eq_one_iff` extends them from the region where the loop amplitude is
positive to globally smooth functions, unchanged near the compact set `K` and vanishing near the
boundary set `B`. `TrueConeRealization` packages the loop choices and this cutoff. The final section
specializes to the radial parameter `(X, η)` and shows that the realized profiles are smooth,
converge to `E, U` with all `η`-derivatives at rate `1/N`, agree with them near `B`, and produce
exactly the loop shears.

## Main definitions

* `normalizedPrimitiveFamily`: the zero-mean periodic primitive in `θ`.
* `CompactCutoff`: a plateau cutoff around a compact set.
* `extendedPrimitive`: the cutoff times the primitive of the centered source.
* `TrueConeRealization`: the loop choices and the cutoff.
* `realizedE`, `realizedU`: the modulated profiles.

## Main results

* `exists_compactCutoff`, `exists_trueConeRealization`: the cutoff and the realization exist.
* `extendedPrimitive_contDiff`: the extended primitive is globally smooth.
* `realized_profiles_contDiffAt`, `realized_profiles_uniform_eta_jets`: the realized profiles are
  smooth and converge to `E, U` with every `η` jet at rate `1/N`.
* `realized_shears_exact`: the realized profiles produce the loop shears.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition C.2: the antiderivatives (C.11), the modulated profiles (C.12), their
  shears (C.13) and the estimate (C.14).
-/

public section

noncomputable section

namespace NavierStokes.ParametricModulation

open Set Filter MeasureTheory Function
open scoped Topology ContDiff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The periodic primitive in `θ` of `q(p, ·)`, for every parameter `p`. -/
def primitiveFamily (q : P × ℝ → ℝ) (z : P × ℝ) : ℝ :=
  RadialModulation.periodicPrimitive (fun θ ↦ q (z.1, θ)) z.2

/-- The zero-mean periodic primitive in `θ` of `q(p, ·)`, for every parameter `p`. -/
def normalizedPrimitiveFamily (q : P × ℝ → ℝ) (z : P × ℝ) : ℝ :=
  RadialModulation.zeroMeanPrimitive (fun θ ↦ q (z.1, θ)) z.2

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The variable-endpoint integral is an integral over the fixed unit interval. -/
private theorem primitiveFamily_unit_interval (q : P × ℝ → ℝ) (z : P × ℝ) :
    primitiveFamily q z = z.2 * intervalIntegral (fun s ↦ q (z.1, z.2 * s)) 0 1 volume := by
  have h := intervalIntegral.smul_integral_comp_mul_left
    (fun θ ↦ q (z.1, θ)) z.2 (a := 0) (b := 1)
  simpa only [primitiveFamily, RadialModulation.periodicPrimitive, smul_eq_mul,
    mul_zero, mul_one] using h.symm

/-- Joint smoothness of the primitive; all domination comes from the
compact integration interval, through `SmoothParameterIntegral`. -/
private theorem primitiveFamily_contDiffOn
    (q : P × ℝ → ℝ) (U : Set P) (hU : IsOpen U)
    (hq : ContDiffOn ℝ ∞ q (U ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (primitiveFamily q) (U ×ˢ (univ : Set ℝ)) := by
  let F : (P × ℝ) × ℝ → ℝ := fun z ↦ q (z.1.1, z.1.2 * z.2)
  have hF : ContDiffOn ℝ ∞ F ((U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) :=
    hq.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd)).contDiffOn
      (fun z hz ↦ ⟨hz.1.1, mem_univ _⟩)
  have hi := ParametricRephase.intervalIntegral_contDiffOn_of_joint F
    (U ×ˢ (univ : Set ℝ)) (hU.prod isOpen_univ) hF 0 1 (by norm_num)
  have heq : primitiveFamily q =
      (fun z ↦ z.2 * intervalIntegral (fun s ↦ F (z, s)) 0 1 volume) :=
    funext (primitiveFamily_unit_interval q)
  rw [heq]
  exact contDiff_snd.contDiffOn.mul hi

/-- Subtracting the parameter-dependent mean preserves joint smoothness. -/
private theorem normalizedPrimitiveFamily_contDiffOn
    (q : P × ℝ → ℝ) (U : Set P) (hU : IsOpen U)
    (hq : ContDiffOn ℝ ∞ q (U ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ ∞ (normalizedPrimitiveFamily q) (U ×ˢ (univ : Set ℝ)) := by
  have hp := primitiveFamily_contDiffOn q U hU hq
  have hm := ParametricRephase.intervalIntegral_contDiffOn_of_joint
    (primitiveFamily q) U hU hp 0 1 (by norm_num)
  exact hp.sub (hm.comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The normalized primitive of a one-periodic, mean-zero slice is one-periodic. -/
private theorem normalizedPrimitiveFamily_periodic
    (q : P × ℝ → ℝ) (p : P) (hq : Continuous (fun θ ↦ q (p, θ)))
    (hper : Function.Periodic (fun θ ↦ q (p, θ)) 1)
    (hmean : intervalIntegral (fun θ ↦ q (p, θ)) 0 1 volume = 0) :
    Function.Periodic (fun θ ↦ normalizedPrimitiveFamily q (p, θ)) 1 := by
  intro θ
  unfold normalizedPrimitiveFamily RadialModulation.zeroMeanPrimitive
  dsimp only
  rw [RadialModulation.periodicPrimitive_periodic _ hq hper hmean θ]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- Exact vanishing, including the mean normalization, when the loop is nominal. -/
private theorem normalizedPrimitiveFamily_zero
    (q : P × ℝ → ℝ) (p : P) (hq : ∀ θ, q (p, θ) = 0) (θ : ℝ) :
    normalizedPrimitiveFamily q (p, θ) = 0 := by
  unfold normalizedPrimitiveFamily RadialModulation.zeroMeanPrimitive
    RadialModulation.periodicPrimitive
  simp only [hq, intervalIntegral.integral_zero, sub_zero]

/-- A cutoff which equals one around `K` and vanishes locally outside `U`. -/
structure CompactCutoff (K U : Set P) where
  /-- The cutoff function. -/
  value : P → ℝ
  /-- The cutoff is smooth on the full parameter space. -/
  smooth : ContDiff ℝ ∞ value
  /-- An open neighborhood of `K` inside `U` on which the cutoff equals one. -/
  neighborhood : Set P
  /-- The region where the cutoff is fixed to one is open. -/
  open_neighborhood : IsOpen neighborhood
  /-- The cutoff-one neighborhood contains K. -/
  contains : K ⊆ neighborhood
  /-- The cutoff-one neighborhood lies inside U. -/
  subset_domain : neighborhood ⊆ U
  /-- The cutoff equals one throughout the chosen neighborhood. -/
  one_on : ∀ p ∈ neighborhood, value p = 1
  /-- Near every point outside U the cutoff is identically zero. -/
  zero_near : ∀ p, p ∉ U → value =ᶠ[𝓝 p] (fun _ ↦ 0)

/-- A smooth plateau cutoff exists for every compact `K` inside an open `U`. It comes from
`exists_contDiff_support_eq_eq_one_iff` applied between two nested open neighborhoods of `K`. -/
theorem exists_compactCutoff (K U : Set P) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    Nonempty (CompactCutoff K U) := by
  obtain ⟨W, hW, hKW, hWU, -⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨V, hV, hKV, hVW, -⟩ := exists_open_between_and_isCompact_closure hK hW hKW
  obtain ⟨χ, hχ, -, hsupp, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW isClosed_closure hVW
  refine ⟨⟨χ, hχ, V, hV, hKV, fun p hp ↦ hWU (subset_closure (hVW (subset_closure hp))),
    fun p hp ↦ (hone p).1 (subset_closure hp), fun p hp ↦ ?_⟩⟩
  have hpW : p ∉ closure W := fun h ↦ hp (hWU h)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hpW] with y hy
  exact notMem_support.mp (by rw [hsupp]; exact fun h ↦ hy (subset_closure h))

omit [FiniteDimensional ℝ P] in
/-- Multiplication by the constructed cutoff extends a locally smooth periodic
profile to a globally smooth function, unchanged around K. -/
private theorem CompactCutoff.mul_contDiff
    {K U : Set P} (χ : CompactCutoff K U) (hU : IsOpen U)
    (f : P × ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (U ×ˢ (univ : Set ℝ))) :
    ContDiff ℝ ∞ (fun z : P × ℝ ↦ χ.value z.1 * f z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z.1 ∈ U
  · exact (χ.smooth.contDiffAt.comp z contDiffAt_fst).mul
      (hf.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩))
  · have hzero : (fun w : P × ℝ ↦ χ.value w.1 * f w) =ᶠ[𝓝 z] (fun _ ↦ 0) := by
      filter_upwards [(χ.zero_near z.1 hz).comp_tendsto continuous_fst.continuousAt] with w hw
      change χ.value w.1 = 0 at hw
      rw [hw, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

/-- The source `c(p) (f(p, θ) - m(p))`, centered by the prescribed mean `m`. -/
def centeredSource (f : P × ℝ → ℝ) (m c : P → ℝ) (z : P × ℝ) : ℝ :=
  c z.1 * (f z - m z.1)

/-- The cutoff times the normalized primitive of the centered source. -/
@[expose] def extendedPrimitive {K U : Set P} (χ : CompactCutoff K U)
    (f : P × ℝ → ℝ) (m c : P → ℝ) (z : P × ℝ) : ℝ :=
  χ.value z.1 * normalizedPrimitiveFamily (centeredSource f m c) z

omit [FiniteDimensional ℝ P] in
/-- The centered source inherits smoothness on `U × ℝ`. -/
private theorem centeredSource_contDiffOn
    (f : P × ℝ → ℝ) (m c : P → ℝ) (U : Set P)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ (univ : Set ℝ)))
    (hm : ContDiff ℝ ∞ m) (hc : ContDiff ℝ ∞ c) :
    ContDiffOn ℝ ∞ (centeredSource f m c) (U ×ˢ (univ : Set ℝ)) :=
  (hc.comp contDiff_fst).contDiffOn.mul (hf.sub (hm.comp contDiff_fst).contDiffOn)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The centered source inherits one-periodicity in `θ`. -/
private theorem centeredSource_periodic
    (f : P × ℝ → ℝ) (m c : P → ℝ) (p : P)
    (hf : Function.Periodic (fun θ ↦ f (p, θ)) 1) :
    Function.Periodic (fun θ ↦ centeredSource f m c (p, θ)) 1 := fun θ ↦
  congrArg (fun y ↦ c p * (y - m p)) (hf θ)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- When `m(p)` is the mean of `f(p, ·)`, the centered source has mean zero. -/
private theorem centeredSource_mean_zero
    (f : P × ℝ → ℝ) (m c : P → ℝ) (p : P)
    (hf : Continuous (fun θ ↦ f (p, θ)))
    (hm : intervalIntegral (fun θ ↦ f (p, θ)) 0 1 volume = m p) :
    intervalIntegral (fun θ ↦ centeredSource f m c (p, θ)) 0 1 volume = 0 := by
  change intervalIntegral (fun θ ↦ c p * (f (p, θ) - m p)) 0 1 volume = 0
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hf.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1)]
  simp [hm]

/-- The extended primitive is globally smooth. -/
private theorem extendedPrimitive_contDiff
    {K U : Set P} (χ : CompactCutoff K U) (hU : IsOpen U)
    (f : P × ℝ → ℝ) (m c : P → ℝ)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ (univ : Set ℝ)))
    (hm : ContDiff ℝ ∞ m) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (extendedPrimitive χ f m c) :=
  χ.mul_contDiff hU _ (normalizedPrimitiveFamily_contDiffOn _ U hU
    (centeredSource_contDiffOn f m c U hf hm hc))

omit [FiniteDimensional ℝ P] in
/-- The extended primitive is one-periodic in `θ` at every parameter. -/
private theorem extendedPrimitive_periodic
    {K U : Set P} (χ : CompactCutoff K U)
    (f : P × ℝ → ℝ) (m c : P → ℝ)
    (hf : ∀ p ∈ U, Continuous (fun θ ↦ f (p, θ)))
    (hper : ∀ p ∈ U, Function.Periodic (fun θ ↦ f (p, θ)) 1)
    (hm : ∀ p ∈ U, intervalIntegral (fun θ ↦ f (p, θ)) 0 1 volume = m p)
    (p : P) : Function.Periodic (fun θ ↦ extendedPrimitive χ f m c (p, θ)) 1 := by
  by_cases hp : p ∈ U
  · have hq : Continuous (fun θ ↦ centeredSource f m c (p, θ)) := by
      change Continuous (fun θ ↦ c p * (f (p, θ) - m p))
      exact continuous_const.mul ((hf p hp).sub continuous_const)
    have hP := normalizedPrimitiveFamily_periodic _ p hq
      (centeredSource_periodic f m c p (hper p hp))
      (centeredSource_mean_zero f m c p (hf p hp) (hm p hp))
    exact fun θ ↦ congrArg (χ.value p * ·) (hP θ)
  · have hz : χ.value p = 0 := (χ.zero_near p hp).eq_of_nhds
    intro θ
    simp [extendedPrimitive, hz]

omit [FiniteDimensional ℝ P] in
/-- On `K`, where the cutoff equals one, the `θ`-derivative of the extended primitive is the
centered source. -/
private theorem extendedPrimitive_hasDerivAt
    {K U : Set P} (χ : CompactCutoff K U)
    (f : P × ℝ → ℝ) (m c : P → ℝ)
    (hf : ∀ p ∈ U, Continuous (fun θ ↦ f (p, θ)))
    (p : P) (hp : p ∈ K) (θ : ℝ) :
    HasDerivAt (fun s ↦ extendedPrimitive χ f m c (p, s))
      (c p * (f (p, θ) - m p)) θ := by
  have hq : Continuous (fun θ ↦ centeredSource f m c (p, θ)) := by
    change Continuous (fun θ ↦ c p * (f (p, θ) - m p))
    exact continuous_const.mul ((hf p (χ.subset_domain (χ.contains hp))).sub continuous_const)
  have hd := (RadialModulation.zeroMeanPrimitive_hasDerivAt
    (fun θ ↦ centeredSource f m c (p, θ)) hq θ).const_mul (χ.value p)
  simpa only [extendedPrimitive, normalizedPrimitiveFamily, centeredSource,
    χ.one_on p (χ.contains hp), one_mul] using hd

omit [FiniteDimensional ℝ P] in
/-- The extended primitive vanishes at parameters where `f` equals its mean. -/
private theorem extendedPrimitive_zero
    {K U : Set P} (χ : CompactCutoff K U)
    (f : P × ℝ → ℝ) (m c : P → ℝ) (p : P)
    (hf : ∀ θ, f (p, θ) = m p) (θ : ℝ) :
    extendedPrimitive χ f m c (p, θ) = 0 := by
  rw [extendedPrimitive, normalizedPrimitiveFamily_zero _ p
    (fun s ↦ by simp only [centeredSource, hf s, sub_self, mul_zero]) θ, mul_zero]

/-- The choice data: the true-cone loop parameters and a smooth plateau cutoff. The primitives
are then defined by integrals, not chosen. -/
structure TrueConeRealization (a m p₁ p₂ : P → ℝ) (K B : Set P) where
  /-- The true-cone loop choices of Lemma C.1. -/
  choices : TrueConeLoop.FamilyChoices a m p₁ p₂ K B
  /-- A plateau cutoff around `K` inside the region where `a` is positive. -/
  cutoff : CompactCutoff K {p | 0 < a p}

/-- True-cone loop choices and a plateau cutoff exist on compact `K` and `B` under the positivity
and cone-speed conditions of Lemma C.1. -/
theorem exists_trueConeRealization
    (a m p₁ p₂ : P → ℝ) (K B : Set P)
    (hK : IsCompact K) (hB : IsCompact B)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m)
    (hp₁ : ContDiff ℝ ∞ p₁) (hp₂ : ContDiff ℝ ∞ p₂)
    (haK : ∀ p ∈ K, 0 < a p) (hPK : ∀ p ∈ K, 2 < p₁ p + p₂ p * m p)
    (htrueB : ∀ p ∈ B, 2 < TrueConeLoop.nominalSpeed (a p) (m p)) :
    Nonempty (TrueConeRealization a m p₁ p₂ K B) := by
  obtain ⟨c⟩ := TrueConeLoop.exists_family_choices a m p₁ p₂ hK hB
    ha.continuous hm.continuous hp₁.continuous hp₂.continuous haK hPK htrueB
  obtain ⟨χ⟩ := exists_compactCutoff K {p | 0 < a p} hK
    (isOpen_lt continuous_const ha.continuous) haK
  exact ⟨⟨c, χ⟩⟩

namespace TrueConeRealization

variable {a m p₁ p₂ : P → ℝ} {K B : Set P}

/-- The angular loop coordinate `a_L` of the chosen family. -/
def angularLoop (r : TrueConeRealization a m p₁ p₂ K B) : P × ℝ → ℝ :=
  TrueConeLoop.familyA a m p₂ r.choices.d r.choices.delta
    (ne_of_gt r.choices.d_pos) r.choices.delta_pos

/-- This is the signed loop coordinate `-b_L`, in the convention of TrueConeLoop. -/
def signedAxialLoop (r : TrueConeRealization a m p₁ p₂ K B) : P × ℝ → ℝ :=
  TrueConeLoop.familyC a m p₂ r.choices.d r.choices.delta
    (ne_of_gt r.choices.d_pos) r.choices.delta_pos

/-- The zero-mean primitive driving the modulation of `E`. -/
@[expose] def angularPrimitive (r : TrueConeRealization a m p₁ p₂ K B) : P × ℝ → ℝ :=
  extendedPrimitive r.cutoff r.angularLoop a (fun _ ↦ -1 / 2)

/-- The zero-mean primitive driving the modulation of `U`, weighted by `E`. -/
@[expose] def axialPrimitive (r : TrueConeRealization a m p₁ p₂ K B) (E : P → ℝ) : P × ℝ → ℝ :=
  extendedPrimitive r.cutoff r.signedAxialLoop (fun p ↦ a p * m p) (fun p ↦ -E p / 2)

/-- Both loop coordinates are smooth where `a > 0`. -/
theorem loop_smooth (r : TrueConeRealization a m p₁ p₂ K B)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂) :
    ContDiffOn ℝ ∞ r.angularLoop ({p | 0 < a p} ×ˢ (univ : Set ℝ)) ∧
      ContDiffOn ℝ ∞ r.signedAxialLoop ({p | 0 < a p} ×ˢ (univ : Set ℝ)) :=
  TrueConeLoop.family_joint_contDiffOn a m p₂ r.choices.d r.choices.delta ha hm hp₂
    (ne_of_gt r.choices.d_pos) r.choices.delta_pos

omit [FiniteDimensional ℝ P] in
/-- Both loop coordinates are one-periodic, with means `a` and `a m`. -/
theorem loop_periods_means (r : TrueConeRealization a m p₁ p₂ K B)
    (p : P) (hp : 0 < a p) :
    Function.Periodic (fun θ ↦ r.angularLoop (p, θ)) 1 ∧
      Function.Periodic (fun θ ↦ r.signedAxialLoop (p, θ)) 1 ∧
      intervalIntegral (fun θ ↦ r.angularLoop (p, θ)) 0 1 volume = a p ∧
      intervalIntegral (fun θ ↦ r.signedAxialLoop (p, θ)) 0 1 volume = a p * m p := by
  have hA := TrueConeLoop.familyA_eq_constructed a m p₂ r.choices.d r.choices.delta
    (ne_of_gt r.choices.d_pos) r.choices.delta_pos p hp
  have hC := TrueConeLoop.familyC_eq_constructed a m p₂ r.choices.d r.choices.delta
    (ne_of_gt r.choices.d_pos) r.choices.delta_pos p hp
  have hper := TrueConeLoop.constructed_periodic (a p) (m p) r.choices.d (p₂ p)
    r.choices.delta hp (ne_of_gt r.choices.d_pos) r.choices.delta_pos
  have hmean := TrueConeLoop.constructed_means (a p) (m p) r.choices.d (p₂ p)
    r.choices.delta hp (ne_of_gt r.choices.d_pos) r.choices.delta_pos
  change Function.Periodic _ 1 ∧ Function.Periodic _ 1 ∧ _ = _ ∧ _ = _
  simpa only [angularLoop, signedAxialLoop, hA, hC] using
    And.intro hper.1 (And.intro hper.2 hmean)

/-- Both primitives are globally smooth. -/
theorem primitives_smooth (r : TrueConeRealization a m p₁ p₂ K B)
    (E : P → ℝ) (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m)
    (hp₂ : ContDiff ℝ ∞ p₂) (hE : ContDiff ℝ ∞ E) :
    ContDiff ℝ ∞ r.angularPrimitive ∧ ContDiff ℝ ∞ (r.axialPrimitive E) := by
  have hs := r.loop_smooth ha hm hp₂
  have hU : IsOpen {p | 0 < a p} := isOpen_lt continuous_const ha.continuous
  exact ⟨extendedPrimitive_contDiff r.cutoff hU _ _ _ hs.1 ha contDiff_const,
    extendedPrimitive_contDiff r.cutoff hU _ _ _ hs.2 (ha.mul hm) (hE.neg.div_const 2)⟩

/-- Both primitives are one-periodic in `θ`. -/
theorem primitives_periodic (r : TrueConeRealization a m p₁ p₂ K B)
    (E : P → ℝ) (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m)
    (hp₂ : ContDiff ℝ ∞ p₂) (p : P) :
    Function.Periodic (fun θ ↦ r.angularPrimitive (p, θ)) 1 ∧
      Function.Periodic (fun θ ↦ r.axialPrimitive E (p, θ)) 1 := by
  have hs := r.loop_smooth ha hm hp₂
  have hca := fun p (hp : p ∈ _) ↦ (hs.1.contDiff_prodMk_right hp).continuous
  have hcb := fun p (hp : p ∈ _) ↦ (hs.2.contDiff_prodMk_right hp).continuous
  exact ⟨extendedPrimitive_periodic r.cutoff _ _ _ hca
      (fun p hp ↦ (r.loop_periods_means p hp).1)
      (fun p hp ↦ (r.loop_periods_means p hp).2.2.1) p,
    extendedPrimitive_periodic r.cutoff _ _ _ hcb
      (fun p hp ↦ (r.loop_periods_means p hp).2.1)
      (fun p hp ↦ (r.loop_periods_means p hp).2.2.2) p⟩

/-- On `K` the `θ`-derivatives of the primitives are the centered loop coordinates, scaled by `-1/2`
and `-E/2`. -/
private theorem primitive_derivatives (r : TrueConeRealization a m p₁ p₂ K B)
    (E : P → ℝ) (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m)
    (hp₂ : ContDiff ℝ ∞ p₂) (p : P) (hp : p ∈ K) (θ : ℝ) :
    HasDerivAt (fun s ↦ r.angularPrimitive (p, s))
        (-(r.angularLoop (p, θ) - a p) / 2) θ ∧
      HasDerivAt (fun s ↦ r.axialPrimitive E (p, s))
        (E p * (-r.signedAxialLoop (p, θ) + a p * m p) / 2) θ := by
  have hs := r.loop_smooth ha hm hp₂
  have hca := fun p (hp : p ∈ _) ↦ (hs.1.contDiff_prodMk_right hp).continuous
  have hcb := fun p (hp : p ∈ _) ↦ (hs.2.contDiff_prodMk_right hp).continuous
  constructor
  · apply (extendedPrimitive_hasDerivAt r.cutoff _ a (fun _ ↦ -1 / 2) hca p hp θ).congr_deriv
    ring
  · apply (extendedPrimitive_hasDerivAt r.cutoff _ (fun p ↦ a p * m p)
      (fun p ↦ -E p / 2) hcb p hp θ).congr_deriv
    ring

omit [FiniteDimensional ℝ P] in
/-- Both primitives vanish identically on a neighborhood of `B`. -/
theorem boundary_vanishing (r : TrueConeRealization a m p₁ p₂ K B)
    (E : P → ℝ) (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hBK : B ⊆ K) :
    ∃ N : Set P, IsOpen N ∧ B ⊆ N ∧ ∀ p ∈ N, ∀ θ,
      r.angularPrimitive (p, θ) = 0 ∧ r.axialPrimitive E (p, θ) = 0 := by
  obtain ⟨N, hN, hBN, _, hn⟩ := TrueConeLoop.family_nominal_neighborhood a m p₁ p₂
    r.choices ha.continuous hm.continuous hBK
  exact ⟨N, hN, hBN, fun p hp θ ↦
    ⟨extendedPrimitive_zero r.cutoff _ _ _ p (fun s ↦ (hn p hp s).1) θ,
      extendedPrimitive_zero r.cutoff _ _ _ p (fun s ↦ (hn p hp s).2) θ⟩⟩

omit [FiniteDimensional ℝ P] in
/-- Under the relaxed speed bound, the loops lie in the admissible stress cone at every parameter of
`K`. -/
theorem loop_trueCone (r : TrueConeRealization a m p₁ p₂ K B)
    (hrelaxed : ∀ p ∈ K, TrueConeLoop.nominalSpeed (a p) (m p) <
      ConeAlgebra.coneBound (p₁ p + p₂ p * m p) (p₂ p - p₁ p * m p)) :
    ∀ p ∈ K, ∀ θ, TrueConeLoop.InAdmissibleCone (p₁ p) (p₂ p)
      (r.angularLoop (p, θ)) (r.signedAxialLoop (p, θ)) := fun p hp θ ↦
  (TrueConeLoop.family_pointwise_properties a m p₁ p₂ r.choices hrelaxed p hp).2.2.2.2 θ

end TrueConeRealization

section RadialProfiles

/-- The radial slow parameter `(X, η)`. -/
abbrev RadialParameter := ℝ × ℝ

/-- Reassociation between slow-parameter/angle coordinates and the radial
modulation module's `(X,η,θ)` coordinates. -/
@[expose] def asRadialPrimitive (Q : RadialParameter × ℝ → ℝ) : RadialModulation.PrimitiveProfile :=
  fun z ↦ Q ((z.1, z.2.1), z.2.2)

/-- Reassociation preserves smoothness. -/
theorem asRadialPrimitive_contDiff
    (Q : RadialParameter × ℝ → ℝ) (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (asRadialPrimitive Q) :=
  hQ.comp ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd)

variable {a m p₁ p₂ : RadialParameter → ℝ} {K B : Set RadialParameter}

/-- The modulated profile `E` with phase `N log X`. -/
@[expose] def realizedE (r : TrueConeRealization a m p₁ p₂ K B) (E : RadialParameter → ℝ)
    (n X η : ℝ) : ℝ :=
  RadialModulation.modulatedE n (fun X η ↦ E (X, η))
    (asRadialPrimitive r.angularPrimitive) X η

/-- The modulated profile `U` with phase `N log X`. -/
@[expose] def realizedU (r : TrueConeRealization a m p₁ p₂ K B) (E U : RadialParameter → ℝ)
    (n X η : ℝ) : ℝ :=
  RadialModulation.modulatedU n (fun X η ↦ U (X, η))
    (asRadialPrimitive (r.axialPrimitive E)) X η

/-- Smoothness of the realized profiles follows from the constructed integral
primitives, without any primitive-smoothness assumption. -/
theorem realized_profiles_contDiffAt
    (r : TrueConeRealization a m p₁ p₂ K B) (E U : RadialParameter → ℝ)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U) (n X η : ℝ) (hX : X ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry (realizedE r E n)) (X, η) ∧
      ContDiffAt ℝ ∞ (Function.uncurry (realizedU r E U n)) (X, η) := by
  have hprim := r.primitives_smooth E ha hm hp₂ hE
  exact ⟨RadialModulation.modulatedE_contDiffAt _ _ n X η hE
      (asRadialPrimitive_contDiff _ hprim.1) hX,
    RadialModulation.modulatedU_contDiffAt _ _ n X η hU
      (asRadialPrimitive_contDiff _ hprim.2) hX⟩

/-- Every fixed `η` jet of the realized profiles is within `O(1/n)` of that of `E, U`, uniformly
on compact sets. -/
theorem realized_profiles_uniform_eta_jets
    (r : TrueConeRealization a m p₁ p₂ K B) (E U : RadialParameter → ℝ)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
    (KX Kη : Set ℝ) (hKX : IsCompact KX) (hKη : IsCompact Kη) (k : ℕ) :
    ∃ CE CU : ℝ, 0 ≤ CE ∧ 0 ≤ CU ∧ ∀ n : ℝ, 1 ≤ n → ∀ X ∈ KX, ∀ η ∈ Kη,
      |iteratedDeriv k (realizedE r E n X) η - iteratedDeriv k (fun e ↦ E (X, e)) η| ≤ CE / n ∧
      |iteratedDeriv k (realizedU r E U n X) η - iteratedDeriv k (fun e ↦ U (X, e)) η| ≤
        CU / n := by
  have hprim := r.primitives_smooth E ha hm hp₂ hE
  have hperiodA : ∀ X η, Function.Periodic
      (fun θ ↦ asRadialPrimitive r.angularPrimitive (X, η, θ)) 1 :=
    fun X η ↦ (r.primitives_periodic E ha hm hp₂ (X, η)).1
  have hperiodB : ∀ X η, Function.Periodic
      (fun θ ↦ asRadialPrimitive (r.axialPrimitive E) (X, η, θ)) 1 :=
    fun X η ↦ (r.primitives_periodic E ha hm hp₂ (X, η)).2
  obtain ⟨CE, hCE, hbE⟩ := RadialModulation.uniform_modulatedE_eta_jets
    (fun X η ↦ E (X, η)) (asRadialPrimitive r.angularPrimitive)
    hE (asRadialPrimitive_contDiff _ hprim.1) hperiodA KX Kη hKX hKη k
  obtain ⟨CU, hCU, hbU⟩ := RadialModulation.uniform_modulatedU_eta_jets
    (fun X η ↦ U (X, η)) (asRadialPrimitive (r.axialPrimitive E))
    hU (asRadialPrimitive_contDiff _ hprim.2) hperiodB KX Kη hKX hKη k
  exact ⟨CE, CU, hCE, hCU, fun n hn X hX η hη ↦ ⟨hbE n hn X hX η hη, hbU n hn X hX η hη⟩⟩

/-- The `θ`-partial of the reassociated primitive is the ordinary `θ`-derivative. -/
private theorem theta_derivative_asRadialPrimitive
    (Q : RadialParameter × ℝ → ℝ) (hQ : ContDiff ℝ ∞ Q) (X η θ : ℝ) :
    HasDerivAt (fun s ↦ Q ((X, η), s))
      (RadialModulation.partialTheta (asRadialPrimitive Q) (X, η, θ)) θ := by
  have hg := (hasDerivAt_const θ X).prodMk ((hasDerivAt_const θ η).prodMk (hasDerivAt_id θ))
  exact (((asRadialPrimitive_contDiff Q hQ).differentiable (by simp) (X, η, θ)).hasFDerivAt)
    |>.comp_hasDerivAt θ hg

/-- The prescribed loop derivatives are established for the constructed
primitives, including the sign change from `C = -b_L`. -/
private theorem realized_primitive_theta
    (r : TrueConeRealization a m p₁ p₂ K B) (E : RadialParameter → ℝ)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hE : ContDiff ℝ ∞ E) (X η θ : ℝ) (hp : (X, η) ∈ K) :
    RadialModulation.partialTheta (asRadialPrimitive r.angularPrimitive) (X, η, θ) =
        -(r.angularLoop ((X, η), θ) - a (X, η)) / 2 ∧
      RadialModulation.partialTheta (asRadialPrimitive (r.axialPrimitive E)) (X, η, θ) =
        E (X, η) * (-r.signedAxialLoop ((X, η), θ) + a (X, η) * m (X, η)) / 2 := by
  have hprim := r.primitives_smooth E ha hm hp₂ hE
  have hd := r.primitive_derivatives E ha hm hp₂ (X, η) hp θ
  exact ⟨(theta_derivative_asRadialPrimitive _ hprim.1 X η θ).unique hd.1,
    (theta_derivative_asRadialPrimitive _ hprim.2 X η θ).unique hd.2⟩

/-- Exact shear identities after composition of the constructed true-cone
loop, its integral primitives, and radial modulation. -/
theorem realized_shears_exact
    (r : TrueConeRealization a m p₁ p₂ K B) (E U : RadialParameter → ℝ)
    (ha : ContDiff ℝ ∞ a) (hm : ContDiff ℝ ∞ m) (hp₂ : ContDiff ℝ ∞ p₂)
    (hE : ContDiff ℝ ∞ E) (hU : ContDiff ℝ ∞ U)
    (n X η : ℝ) (hn : n ≠ 0) (hX : X ≠ 0) (hE0 : E (X, η) ≠ 0) (hp : (X, η) ∈ K)
    (haNom : a (X, η) = 1 - 2 * X * deriv (fun x ↦ E (x, η)) X / E (X, η))
    (hbNom : -a (X, η) * m (X, η) = 2 * X * deriv (fun x ↦ U (x, η)) X / E (X, η)) :
    (1 - 2 * X * deriv (fun x ↦ realizedE r E n x η) X / realizedE r E n X η =
      r.angularLoop ((X, η), n * Real.log X) -
        2 * X * RadialModulation.partialX (asRadialPrimitive r.angularPrimitive)
          (X, η, n * Real.log X) / n) ∧
    (2 * X * deriv (fun x ↦ realizedU r E U n x η) X / realizedE r E n X η =
      (-r.signedAxialLoop ((X, η), n * Real.log X) +
        2 * X * RadialModulation.partialX (asRadialPrimitive (r.axialPrimitive E))
          (X, η, n * Real.log X) / (n * E (X, η))) /
            Real.exp (r.angularPrimitive ((X, η), n * Real.log X) / n)) := by
  have hprim := r.primitives_smooth E ha hm hp₂ hE
  have hθ := realized_primitive_theta r E ha hm hp₂ hE X η (n * Real.log X) hp
  have hEr : DifferentiableAt ℝ (fun x ↦ E (x, η)) X :=
    (hE.differentiable (by simp) (X, η)).comp X
      (differentiableAt_id.prodMk (differentiableAt_const η))
  have hUr : DifferentiableAt ℝ (fun x ↦ U (x, η)) X :=
    (hU.differentiable (by simp) (X, η)).comp X
      (differentiableAt_id.prodMk (differentiableAt_const η))
  constructor
  · apply RadialModulation.angular_shear_exact _ _ n X η _ hn hX hE0 hEr
      ((asRadialPrimitive_contDiff _ hprim.1).differentiable (by simp) _)
    simpa only [RadialModulation.phasePoint, haNom] using hθ.1
  · apply RadialModulation.axial_shear_exact _ _ _ _ n X η _ hn hX hE0 hUr
      ((asRadialPrimitive_contDiff _ hprim.2).differentiable (by simp) _)
    change RadialModulation.partialTheta (asRadialPrimitive (r.axialPrimitive E))
      (X, η, n * Real.log X) = _
    rw [hθ.2, ← hbNom]
    ring

end RadialProfiles

end NavierStokes.ParametricModulation
