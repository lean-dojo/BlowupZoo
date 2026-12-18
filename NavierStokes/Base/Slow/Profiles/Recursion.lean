/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod

public import NavierStokes.Base.Axis.Existence
public import NavierStokes.Profiles.Axis.Regularity.Source
public import NavierStokes.Analysis.Parametric.Extension.BoundaryJets

/-!
# Local slow-order recursion from the lower profiles

The positive-order coefficients of Lemma 5.1 (Section 5.1) near the axis, built one order at a
time. The source algebra `regularAlgebra` consists of smooth functions of `(r, η)`, even in
`r`, holomorphic in the complex parameter `η` and real on real parameters. At order `n` the
sources of (5.3) to (5.5) are assembled from the lower coefficients inside this algebra. The
Volterra solution of Step 1 supplies `ϕ_n`, `U_n`, `K_n` and `Π_n`, and `V_n` follows from the
divergence relation (5.2).

The radii shrink from `core + buffer` towards `core`, so every order lives on the common
rectangle `[0, core²)`.

## Main definitions

* `regularAlgebra`: the algebra of regular radial profiles.
* `step`: one inductive step of the recursion.
* `OrderEquations`: the order-`n` equations (5.3) to (5.6).
* `LocalHierarchy`: the smooth coefficient functions with their equations.
* `buildLocalHierarchy`: the hierarchy built from a single base.

## Main results

* `LocalHierarchy.profiles_smooth`: every profile of a local hierarchy is smooth up to the
  axis.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 5.1: the positive-order profiles near the axis, solving (5.2) to (5.6).
-/

public section

noncomputable section

namespace NavierStokes.SlowRecursion

open Set Filter
open scoped Topology ContDiff

/-- Complex-valued functions of a real radius and a complex parameter. -/
abbrev Raw := ℝ × ℂ → ℂ

/-- The induction class of scalar radial profiles: smooth, holomorphic in the parameter,
even in `r` and real on real parameters. -/
structure Regular (R : ℝ) (U : Set ℂ) (F : Raw) : Prop where
  /-- The coefficient is jointly smooth on the radial interval and complex domain. -/
  smooth : ContDiffOn ℝ ∞ F (Ioo (-R) R ×ˢ U)
  /-- At each radial coordinate the coefficient is holomorphic in the parameter. -/
  holomorphic : ∀ r ∈ Ioo (-R) R, DifferentiableOn ℂ (fun z ↦ F (r, z)) U
  /-- The coefficient is even in the radial coordinate. -/
  even : ∀ z ∈ U, ∀ r ∈ Ioo (-R) R, F (-r, z) = F (r, z)
  /-- The coefficient is real-valued at real parameter values. -/
  real : ∀ r ∈ Ioo (-R) R, ∀ eta : ℝ, (eta : ℂ) ∈ U → (F (r, (eta : ℂ))).im = 0

/-- Real constants are regular. -/
theorem Regular.const (R : ℝ) (U : Set ℂ) (c : ℝ) :
    Regular R U (fun _ ↦ (c : ℂ)) :=
  ⟨contDiffOn_const, fun _ _ ↦ differentiableOn_const _, fun _ _ _ _ ↦ rfl,
    fun _ _ _ _ ↦ Complex.ofReal_im c⟩

/-- Regular functions are closed under addition. -/
theorem Regular.add {R : ℝ} {U : Set ℂ} {F G : Raw}
    (hF : Regular R U F) (hG : Regular R U G) : Regular R U (F + G) :=
  ⟨hF.smooth.add hG.smooth, fun r hr ↦ (hF.holomorphic r hr).add (hG.holomorphic r hr),
    fun z hz r hr ↦ by simp only [Pi.add_apply, hF.even z hz r hr, hG.even z hz r hr],
    fun r hr eta heta ↦ by
      simp only [Pi.add_apply, Complex.add_im, hF.real r hr eta heta, hG.real r hr eta heta,
        add_zero]⟩

/-- Regular functions are closed under multiplication. -/
theorem Regular.mul {R : ℝ} {U : Set ℂ} {F G : Raw}
    (hF : Regular R U F) (hG : Regular R U G) : Regular R U (F * G) :=
  ⟨hF.smooth.mul hG.smooth, fun r hr ↦ (hF.holomorphic r hr).mul (hG.holomorphic r hr),
    fun z hz r hr ↦ by simp only [Pi.mul_apply, hF.even z hz r hr, hG.even z hz r hr],
    fun r hr eta heta ↦ by
      simp only [Pi.mul_apply, Complex.mul_im, hF.real r hr eta heta, hG.real r hr eta heta,
        mul_zero, zero_mul, add_zero]⟩

/-- The class is a real subalgebra of functions. -/
@[expose] noncomputable def regularAlgebra (R : ℝ) (U : Set ℂ) : Subalgebra ℝ Raw where
  carrier := {F | Regular R U F}
  zero_mem' := Regular.const R U 0
  one_mem' := Regular.const R U 1
  add_mem' := Regular.add
  mul_mem' := Regular.mul
  algebraMap_mem' := fun r ↦ Regular.const R U r

/-- Elements of the regular algebra on radius `R` and parameter set `U`. -/
abbrev AxisFunction (R : ℝ) (U : Set ℂ) : Type := ↥(regularAlgebra R U)

/-- An axis function is applied through its underlying raw function. -/
instance {R : ℝ} {U : Set ℂ} : CoeFun (AxisFunction R U) (fun _ ↦ Raw) := ⟨fun F ↦ F.val⟩

/-- An axis function is smooth on its rectangle. -/
theorem AxisFunction.smooth {R : ℝ} {U : Set ℂ} (F : AxisFunction R U) :
    ContDiffOn ℝ ∞ F (Ioo (-R) R ×ˢ U) := F.property.smooth

/-- An axis function is even in the radius. -/
theorem AxisFunction.even {R : ℝ} {U : Set ℂ} (F : AxisFunction R U)
    {r : ℝ} (hr : r ∈ Ioo (-R) R) {z : ℂ} (hz : z ∈ U) : F (-r, z) = F (r, z) :=
  F.property.even z hz r hr

/-- The constant axis function with real value `c`. -/
@[expose] noncomputable def realConstant (R : ℝ) (U : Set ℂ) (c : ℝ) : AxisFunction R U :=
  algebraMap ℝ (AxisFunction R U) c

/-- Evaluation of `realConstant`. -/
@[simp] theorem realConstant_apply (R : ℝ) (U : Set ℂ) (c : ℝ) (p : ℝ × ℂ) :
    realConstant R U c p = (c : ℂ) := by rfl

/-- Evaluation of a sum. -/
@[simp] theorem add_apply {R : ℝ} {U : Set ℂ} (F G : AxisFunction R U) (p : ℝ × ℂ) :
    (F + G) p = F p + G p := by rfl
/-- Evaluation of a product. -/
@[simp] theorem mul_apply {R : ℝ} {U : Set ℂ} (F G : AxisFunction R U) (p : ℝ × ℂ) :
    (F * G) p = F p * G p := by rfl
/-- Evaluation of a difference. -/
@[simp] theorem sub_apply {R : ℝ} {U : Set ℂ} (F G : AxisFunction R U) (p : ℝ × ℂ) :
    (F - G) p = F p - G p := by rfl
/-- Evaluation of a negation. -/
@[simp] theorem neg_apply {R : ℝ} {U : Set ℂ} (F : AxisFunction R U) (p : ℝ × ℂ) :
    (-F) p = -F p := by rfl
/-- Evaluation of zero. -/
@[simp] theorem zero_apply {R : ℝ} {U : Set ℂ} (p : ℝ × ℂ) :
    (0 : AxisFunction R U) p = 0 := by rfl
/-- Evaluation of one. -/
@[simp] theorem one_apply {R : ℝ} {U : Set ℂ} (p : ℝ × ℂ) :
    (1 : AxisFunction R U) p = 1 := by rfl

/-- The axis function `r²`, whose profile is `X`. -/
noncomputable def squaredRadius (R : ℝ) (U : Set ℂ) : AxisFunction R U :=
  ⟨fun p : ℝ × ℂ ↦ ((p.1 ^ 2 : ℝ) : ℂ), {
    smooth := Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_fst.pow 2)
    holomorphic := fun r _ ↦ differentiableOn_const ((r ^ 2 : ℝ) : ℂ)
    even := fun _ _ _ _ ↦ by simp only [neg_sq]
    real := fun _ _ _ _ ↦ Complex.ofReal_im _ }⟩

/-- The axis function `η`. -/
@[expose] noncomputable def parameter (R : ℝ) (U : Set ℂ) : AxisFunction R U :=
  ⟨Prod.snd, {
    smooth := contDiffOn_snd
    holomorphic := fun _ _ ↦ differentiableOn_id
    even := fun _ _ _ _ ↦ rfl
    real := fun _ _ _ _ ↦ Complex.ofReal_im _ }⟩

/-- Symmetric intervals are monotone in the radius. -/
private theorem interval_mono {R S : ℝ} (hSR : S ≤ R) : Ioo (-S) S ⊆ Ioo (-R) R :=
  Ioo_subset_Ioo (neg_le_neg hSR) hSR

/-- Restriction of an axis function to a smaller radius. -/
noncomputable def restrict {R S : ℝ} {U : Set ℂ} (hSR : S ≤ R)
    (F : AxisFunction R U) : AxisFunction S U :=
  ⟨F, {
    smooth := F.property.smooth.mono (Set.prod_mono (interval_mono hSR) Subset.rfl)
    holomorphic := fun r hr ↦ F.property.holomorphic r (interval_mono hSR hr)
    even := fun z hz r hr ↦ F.property.even z hz r (interval_mono hSR hr)
    real := fun r hr eta heta ↦ F.property.real r (interval_mono hSR hr) eta heta }⟩

/-- Restriction does not change values. -/
@[simp] theorem restrict_apply {R S : ℝ} {U : Set ℂ} (hSR : S ≤ R)
    (F : AxisFunction R U) (p : ℝ × ℂ) : restrict hSR F p = F p := by rfl

/-- The inverse of a nonvanishing axis function. -/
@[expose] noncomputable def inverse {R : ℝ} {U : Set ℂ} (F : AxisFunction R U)
    (hF : ∀ p ∈ Ioo (-R) R ×ˢ U, F p ≠ 0) : AxisFunction R U :=
  ⟨fun p ↦ (F p)⁻¹, {
    smooth := F.property.smooth.inv hF
    holomorphic := fun r hr ↦ (F.property.holomorphic r hr).inv (fun z hz ↦ hF (r, z) ⟨hr, hz⟩)
    even := fun z hz r hr ↦ congrArg Inv.inv (F.property.even z hz r hr)
    real := fun r hr eta heta ↦ by simp [Complex.inv_im, F.property.real r hr eta heta] }⟩

/-- All derivatives of a real-valued smooth function have zero imaginary part. -/
private theorem im_iteratedDeriv_zero {S : Set ℝ} (hS : IsOpen S) {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f S) (hreal : ∀ x ∈ S, (f x).im = 0)
    {x : ℝ} (hx : x ∈ S) (n : ℕ) : (iteratedDeriv n f x).im = 0 := by
  have hc := Complex.imCLM.iteratedFDerivWithin_comp_left (hf x hx) hS.uniqueDiffOn hx
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
  have hv := congrArg (fun L : ℝ [×n]→L[ℝ] ℝ ↦ L (fun _ ↦ 1)) hc.symm
  have hm : (iteratedDeriv n f x).im = iteratedDeriv n (fun t ↦ (f t).im) x := by
    simp only [iteratedFDerivWithin_of_isOpen n hS hx,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Complex.imCLM_apply,
      Function.comp_def] at hv
    exact hv
  have he : (fun t ↦ (f t).im) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
    eventually_of_mem (hS.mem_nhds hx) hreal
  rw [hm, he.iteratedDeriv_eq n, iteratedDeriv_const, ite_self]

/-- The first radial jet of an axis function is real on real parameters. -/
private theorem radialJet_one_real {R : ℝ} {U : Set ℂ} (F : AxisFunction R U)
    {r : ℝ} (hr : r ∈ Ioo (-R) R) {eta : ℝ} (heta : (eta : ℂ) ∈ U) :
    (BoundaryAxisJets.radialJet F 1 r (eta : ℂ)).im = 0 := by
  let f : ℝ → ℂ := fun s ↦ F (s, (eta : ℂ))
  have hf : ContDiffOn ℝ ∞ f (Ioo (-R) R) :=
    F.property.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun s hs ↦ ⟨hs, heta⟩)
  have hd := VolterraRegularity.real_iteratedDeriv_contDiffOn isOpen_Ioo hf 2
  have hi : IntervalIntegrable (fun t ↦ iteratedDeriv 2 f (t * r))
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hd.continuousOn.comp (continuous_id.mul continuous_const).continuousOn
      (fun t ht ↦ BoundaryAxisJets.scaled_mem_Ioo hr ht)
  change Complex.imCLM ((1 / 2 : ℝ) • ∫ t in (0 : ℝ)..1, iteratedDeriv 2 f (t * r)) = 0
  rw [map_smul, ← Complex.imCLM.intervalIntegral_comp_comm hi]
  rw [intervalIntegral.integral_congr (f := fun t ↦ Complex.imCLM (iteratedDeriv 2 f (t * r)))
    (g := fun _ ↦ (0 : ℝ)) fun t ht ↦
    im_iteratedDeriv_zero isOpen_Ioo hf (fun s hs ↦ F.property.real s hs eta heta)
      (BoundaryAxisJets.scaled_mem_Ioo hr (by simpa only [uIcc_of_le zero_le_one] using ht)) 2]
  simp

/-- The radial derivative in the profile variable `X = r²`, as an axis function. -/
noncomputable def radialDerivative {R : ℝ} (hR : 0 < R) {U : Set ℂ} (hU : IsOpen U)
    (F : AxisFunction R U) : AxisFunction R U :=
  ⟨fun p ↦ BoundaryAxisJets.radialJet F 1 p.1 p.2, {
    smooth := BoundaryAxisJets.radialJet_joint_contDiffOn_full hR hU F.property.smooth 1
    holomorphic := fun _ hr ↦ BoundaryAxisJets.radialJet_holomorphic_full hR hU
      F.property.smooth F.property.holomorphic 1 hr
    even := fun z hz _ hr ↦ BoundaryAxisJets.radialJet_even_full hR (F.property.even z hz) 1 hr
    real := fun _ hr _ heta ↦ radialJet_one_real F hr heta }⟩

/-- The parameter derivative of an axis function is real on real parameters. -/
private theorem parameterDerivative_real {R : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (F : AxisFunction R U) {r : ℝ} (hr : r ∈ Ioo (-R) R)
    {eta : ℝ} (heta : (eta : ℂ) ∈ U) :
    (BoundaryAxisJets.complexPartial F (r, (eta : ℂ))).im = 0 := by
  have hd :=
    ((F.property.holomorphic r hr).differentiableAt (hU.mem_nhds heta)).hasDerivAt.comp_ofReal
  have hi := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt eta hd).deriv
  have he : (fun t : ℝ ↦ (F (r, (t : ℂ))).im) =ᶠ[𝓝 eta] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hU.mem_nhds heta)]
      with t ht
    exact F.property.real r hr t ht
  change deriv (fun t : ℝ ↦ (F (r, (t : ℂ))).im) eta = _ at hi
  rw [he.deriv_eq, deriv_const] at hi
  exact hi.symm

/-- The parameter derivative `∂_η`, as an axis function. -/
@[expose] noncomputable def parameterDerivative {R : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (F : AxisFunction R U) : AxisFunction R U :=
  ⟨BoundaryAxisJets.complexPartial F, {
    smooth := BoundaryAxisJets.complexPartial_contDiffOn isOpen_Ioo hU F.property.smooth
      F.property.holomorphic
    holomorphic := fun r hr ↦ (F.property.holomorphic r hr).deriv hU
    even := fun _ hz r hr ↦ Filter.EventuallyEq.deriv_eq <|
      eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ F.property.even w hw r hr
    real := fun _ hr _ heta ↦ by exact parameterDerivative_real hU F hr heta }⟩

/-- The conjugate of a function at the conjugate point has the conjugate derivative. -/
private theorem hasDerivAt_conjugate {f : ℂ → ℂ} {d z : ℂ}
    (hf : HasDerivAt f d (starRingEnd ℂ z)) :
    HasDerivAt (fun w ↦ starRingEnd ℂ (f (starRingEnd ℂ w))) (starRingEnd ℂ d) z := by
  let J := Complex.conjCLE.toContinuousLinearMap
  have hh := J.hasFDerivAt.comp z ((hf.hasFDerivAt.restrictScalars ℝ).comp z J.hasFDerivAt)
  change HasFDerivAt _ ((1 : ℂ →L[ℂ] ℂ).smulRight (starRingEnd ℂ d)) z
  apply hasFDerivAt_of_restrictScalars ℝ hh
  ext v
  simp [J, map_mul]

/-- Schwarz reflection: a holomorphic extension of the real part of the real trace. -/
noncomputable def realSymmetrization (F : Raw) (p : ℝ × ℂ) : ℂ :=
  (F p + starRingEnd ℂ (F (p.1, starRingEnd ℂ p.2))) / 2

/-- On real parameters, `realSymmetrization` is the real part. -/
private theorem realSymmetrization_real (F : Raw) (r eta : ℝ) :
    realSymmetrization F (r, (eta : ℂ)) = ((F (r, (eta : ℂ))).re : ℂ) := by
  apply Complex.ext <;> simp [realSymmetrization]

/-- The axis function obtained from a smooth, holomorphic, even function by `realSymmetrization`. -/
noncomputable def symmetrize {R : ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hconj : ∀ z ∈ U, starRingEnd ℂ z ∈ U) (F : Raw)
    (hs : ContDiffOn ℝ ∞ F (Ioo (-R) R ×ˢ U))
    (hh : ∀ r ∈ Ioo (-R) R, DifferentiableOn ℂ (fun z ↦ F (r, z)) U)
    (he : ∀ z ∈ U, ∀ r ∈ Ioo (-R) R, F (-r, z) = F (r, z)) : AxisFunction R U :=
  ⟨realSymmetrization F, {
    smooth := by
      apply ContDiffOn.div_const
      apply hs.add
      apply Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
      apply hs.comp
        (contDiff_fst.prodMk
          (Complex.conjCLE.toContinuousLinearMap.contDiff.comp contDiff_snd)).contDiffOn
      exact fun p hp ↦ ⟨hp.1, hconj p.2 hp.2⟩
    holomorphic := by
      intro r hr
      apply DifferentiableOn.div_const
      apply (hh r hr).add
      intro z hz
      exact (hasDerivAt_conjugate ((hh r hr).differentiableAt
        (hU.mem_nhds (hconj z hz))).hasDerivAt).differentiableAt.differentiableWithinAt
    even := by
      intro z hz r hr
      dsimp [realSymmetrization]
      rw [he z hz r hr, he _ (hconj z hz) r hr]
    real := fun r _ eta _ ↦ by rw [realSymmetrization_real]; rfl }⟩

/-- The real profile `(X, η) ↦ Re F(√X, η)`. -/
@[expose] noncomputable def profile {R : ℝ} {U : Set ℂ} (F : AxisFunction R U)
    (p : ℝ × ℝ) : ℝ := (F (Real.sqrt p.1, (p.2 : ℂ))).re

/-- The complex profile `(X, z) ↦ F(√X, z)`. -/
@[expose] noncomputable def complexProfile {R : ℝ} {U : Set ℂ} (F : AxisFunction R U)
    (p : ℝ × ℂ) : ℂ := F (Real.sqrt p.1, p.2)

/-- `√X` lies in the radial interval for `0 ≤ X < R²`. -/
private theorem sqrt_mem {R X : ℝ} (hR : 0 < R) (hX : X ∈ Ico (0 : ℝ) (R ^ 2)) :
    Real.sqrt X ∈ Ioo (-R) R := by
  constructor
  · linarith [Real.sqrt_nonneg X]
  · nlinarith [Real.sq_sqrt hX.1, Real.sqrt_nonneg X, hX.2]

/-- On real parameters the complex profile is the real profile. -/
private theorem complexProfile_real {R : ℝ} (hR : 0 < R) {U : Set ℂ} (F : AxisFunction R U)
    {X eta : ℝ} (hX : X ∈ Ico (0 : ℝ) (R ^ 2)) (heta : (eta : ℂ) ∈ U) :
    complexProfile F (X, (eta : ℂ)) = (profile F (X, eta) : ℂ) := by
  apply Complex.ext
  · rfl
  · exact F.property.real _ (sqrt_mem hR hX) eta heta

/-- `complexProfile F (r², z) = F (r, z)`, by evenness. -/
private theorem complexProfile_square {R : ℝ} {U : Set ℂ} (F : AxisFunction R U)
    {r : ℝ} (hr : r ∈ Ioo (-R) R) {z : ℂ} (hz : z ∈ U) :
    complexProfile F (r ^ 2, z) = F (r, z) := by
  change F (Real.sqrt (r ^ 2), z) = _
  rw [Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 r with hs | hs
  · rw [abs_of_nonneg hs]
  · rw [abs_of_neg hs, F.property.even z hz r hr]

/-- The real profile is smooth up to the axis `X = 0`, by evenness in `r`. -/
private theorem profile_smooth {R : ℝ} (hR : 0 < R) {U : Set ℂ} (hU : IsOpen U)
    (F : AxisFunction R U) :
    ContDiffOn ℝ ∞ (profile F)
      (Ico (0 : ℝ) (R ^ 2) ×ˢ PositiveAxisExistence.realParameterDomain U) := by
  let G : ℝ × ℝ → ℝ := fun p ↦ (F (p.2, (p.1 : ℂ))).re
  have hg : ContDiffOn ℝ ∞ G
      (PositiveAxisExistence.realParameterDomain U ×ˢ Ioo (-R) R) :=
    Complex.reCLM.contDiff.comp_contDiffOn (F.property.smooth.comp
      (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_fst)).contDiffOn
      (fun p hp ↦ ⟨hp.2, hp.1⟩))
  have he : ∀ eta ∈ PositiveAxisExistence.realParameterDomain U,
      ∀ r ∈ Ioo (-R) R, G (eta, -r) = G (eta, r) := fun _ heta r hr ↦
    congrArg Complex.re (F.property.even _ heta r hr)
  exact (ParametricEvenDescent.contDiffOn_descend_local
    (PositiveAxisExistence.realParameterDomain_isOpen hU) hR hg he).comp
      (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun p hp ↦ ⟨hp.2, hp.1⟩)

/-- The open rectangle `(0, R²) × {η : η ∈ U}` is a neighborhood of each of its points. -/
private theorem rectangle_mem_nhds {R : ℝ} {U : Set ℂ} (hU : IsOpen U) {X eta : ℝ}
    (hX : X ∈ Ioo (0 : ℝ) (R ^ 2)) (heta : (eta : ℂ) ∈ U) :
    Ioo (0 : ℝ) (R ^ 2) ×ˢ PositiveAxisExistence.realParameterDomain U ∈ 𝓝 (X, eta) :=
  (isOpen_Ioo.prod (PositiveAxisExistence.realParameterDomain_isOpen hU)).mem_nhds ⟨hX, heta⟩

/-- The real profile is smooth at interior points. -/
private theorem profile_contDiffAt {R : ℝ} (hR : 0 < R) {U : Set ℂ} (hU : IsOpen U)
    (F : AxisFunction R U) {X eta : ℝ} (hX : X ∈ Ioo (0 : ℝ) (R ^ 2))
    (heta : (eta : ℂ) ∈ U) : ContDiffAt ℝ ∞ (profile F) (X, eta) :=
  ((profile_smooth hR hU F).mono (Set.prod_mono Ioo_subset_Ico_self (Subset.refl _))).contDiffAt
    (rectangle_mem_nhds hU hX heta)

/-- The radial derivative axis function computes `∂_X` of the profile. -/
private theorem radialDerivative_value {R : ℝ} (hR : 0 < R) {U : Set ℂ} (hU : IsOpen U)
    (F : AxisFunction R U) {X eta : ℝ} (hX : X ∈ Ioo (0 : ℝ) (R ^ 2))
    (heta : (eta : ℂ) ∈ U) :
    complexProfile (radialDerivative hR hU F) (X, (eta : ℂ)) =
      (SimilarityProfile.partialX (profile F) (X, eta) : ℂ) := by
  have hb :=
    BoundaryAxisJets.axisJet_eq_ordinary_full hR hU F.property.smooth F.property.even 1 hX heta
  have hd := ((profile_contDiffAt hR hU F hX heta).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt X
    ((hasDerivAt_id X).prodMk (hasDerivAt_const X eta))
  change HasDerivAt (fun Y ↦ profile F (Y, eta)) (SimilarityProfile.partialX (profile F)
    (X, eta)) X at hd
  have he : (fun Y ↦ F (Real.sqrt Y, (eta : ℂ))) =ᶠ[𝓝 X]
      (fun Y ↦ (profile F (Y, eta) : ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hX] with Y hY
    exact complexProfile_real hR F ⟨hY.1.le, hY.2⟩ heta
  simp only [iteratedDeriv_one, he.deriv_eq, hd.ofReal_comp.deriv] at hb
  exact hb

/-- The parameter derivative axis function computes `∂_η` of the profile. -/
private theorem parameterDerivative_value {R : ℝ} (hR : 0 < R) {U : Set ℂ} (hU : IsOpen U)
    (F : AxisFunction R U) {X eta : ℝ} (hX : X ∈ Ioo (0 : ℝ) (R ^ 2))
    (heta : (eta : ℂ) ∈ U) :
    complexProfile (parameterDerivative hU F) (X, (eta : ℂ)) =
      (SimilarityProfile.partialEta (profile F) (X, eta) : ℂ) := by
  have hr := sqrt_mem hR ⟨hX.1.le, hX.2⟩
  have hdC := ((F.property.holomorphic _ hr).differentiableAt (hU.mem_nhds heta)).hasDerivAt
  have hdR := PositiveAxisSystem.hasDerivAt_parameterProfile
    ((profile_contDiffAt hR hU F hX heta).differentiableAt (by simp))
  apply Complex.ext
  · exact hdC.real_of_complex.deriv.symm.trans hdR.deriv
  · exact parameterDerivative_real hU F hr heta

/-- The profile of the radial derivative is `∂_X` of the profile, as germs at interior
points. -/
private theorem profile_radialDerivative_germ {R : ℝ} (hR : 0 < R) {U : Set ℂ} (hU : IsOpen U)
    (F : AxisFunction R U) {X eta : ℝ} (hX : X ∈ Ioo (0 : ℝ) (R ^ 2))
    (heta : (eta : ℂ) ∈ U) :
    profile (radialDerivative hR hU F) =ᶠ[𝓝 (X, eta)] SimilarityProfile.partialX (profile F) :=
  eventually_of_mem (rectangle_mem_nhds hU hX heta) fun _ hp ↦
    congrArg Complex.re (radialDerivative_value hR hU F hp.1 hp.2)

/-- Fixed geometric data for one analytic parameter neighborhood. -/
structure Domain (R : ℝ) (U : Set ℂ) (h : ℝ) : Prop where
  /-- The radial radius is positive. -/
  positive : 0 < R
  /-- The complex parameter domain is open. -/
  open_set : IsOpen U
  /-- The complex parameter domain is closed under conjugation. -/
  conjugate : ∀ z ∈ U, starRingEnd ℂ z ∈ U
  /-- The axis-system denominator is nonzero throughout the complex domain. -/
  denominator : ∀ z ∈ U, PositiveAxisSystem.ell (h : ℂ) z ≠ 0

/-- A domain restricts to any smaller positive radius. -/
theorem Domain.restrict {R S : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (hS : 0 < S) : Domain S U h := ⟨hS, c.open_set, c.conjugate, c.denominator⟩

/-- The denominator `L = 1 - 2hη²` as an axis function. -/
@[expose] noncomputable def denominatorFunction (R : ℝ) (U : Set ℂ) (h : ℝ) : AxisFunction R U :=
  1 - realConstant R U (2 * h) * parameter R U ^ 2

/-- Evaluation of the denominator. -/
private theorem denominatorFunction_apply (R : ℝ) (U : Set ℂ) (h : ℝ) (p : ℝ × ℂ) :
    denominatorFunction R U h p = PositiveAxisSystem.ell (h : ℂ) p.2 := by
  simp [denominatorFunction, parameter, realConstant, PositiveAxisSystem.ell]

/-- The inverse `1/L` as an axis function. -/
@[expose] noncomputable def inverseDenominator {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h) :
    AxisFunction R U :=
  inverse (denominatorFunction R U h) (fun p hp ↦ by
    rw [denominatorFunction_apply]
    exact c.denominator p.2 hp.2)

/-- The time operator `T_b` of (4.2) as an operator on axis functions. -/
noncomputable def timeOperator {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (b : ℝ) (F : AxisFunction R U) : AxisFunction R U :=
  (-realConstant R U b * F + realConstant R U (1 / 2 - h) * parameter R U *
    parameterDerivative c.open_set F + squaredRadius R U *
      radialDerivative c.positive c.open_set F) *
    inverseDenominator c

/-- The axial operator `Z_b` of (4.2) as an operator on axis functions. -/
noncomputable def axialOperator {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (b : ℝ) (F : AxisFunction R U) : AxisFunction R U :=
  (realConstant R U 2 * parameter R U * realConstant R U b * F +
    (1 - parameter R U ^ 2) * parameterDerivative c.open_set F -
    realConstant R U 2 * parameter R U * squaredRadius R U *
      radialDerivative c.positive c.open_set F) * inverseDenominator c

/-- The complex profile of a sum. -/
@[simp] theorem complexProfile_add {R : ℝ} {U : Set ℂ} (F G : AxisFunction R U) (p : ℝ × ℂ) :
    complexProfile (F + G) p = complexProfile F p + complexProfile G p := by rfl
/-- The complex profile of a difference. -/
@[simp] theorem complexProfile_sub {R : ℝ} {U : Set ℂ} (F G : AxisFunction R U) (p : ℝ × ℂ) :
    complexProfile (F - G) p = complexProfile F p - complexProfile G p := by rfl
/-- The complex profile of a product. -/
@[simp] theorem complexProfile_mul {R : ℝ} {U : Set ℂ} (F G : AxisFunction R U) (p : ℝ × ℂ) :
    complexProfile (F * G) p = complexProfile F p * complexProfile G p := by rfl
/-- The complex profile of a negation. -/
@[simp] theorem complexProfile_neg {R : ℝ} {U : Set ℂ} (F : AxisFunction R U) (p : ℝ × ℂ) :
    complexProfile (-F) p = -complexProfile F p := by rfl
/-- The complex profile of a power. -/
@[simp] theorem complexProfile_pow {R : ℝ} {U : Set ℂ} (F : AxisFunction R U) (k : ℕ) (p : ℝ × ℂ) :
    complexProfile (F ^ k) p = complexProfile F p ^ k := by rfl
/-- The complex profile of zero. -/
@[simp] theorem complexProfile_zero {R : ℝ} {U : Set ℂ} (p : ℝ × ℂ) :
    complexProfile (0 : AxisFunction R U) p = 0 := by rfl
/-- The complex profile of one. -/
@[simp] theorem complexProfile_one {R : ℝ} {U : Set ℂ} (p : ℝ × ℂ) :
    complexProfile (1 : AxisFunction R U) p = 1 := by rfl
/-- The complex profile of a constant. -/
@[simp] theorem complexProfile_realConstant (R : ℝ) (U : Set ℂ) (b : ℝ) (p : ℝ × ℂ) :
    complexProfile (realConstant R U b) p = (b : ℂ) := by rfl
/-- The complex profile of `parameter`. -/
@[simp] theorem complexProfile_parameter (R : ℝ) (U : Set ℂ) (p : ℝ × ℂ) :
    complexProfile (parameter R U) p = p.2 := by rfl
/-- The complex profile of `squaredRadius` is `X`. -/
@[simp]
private theorem complexProfile_squaredRadius (R : ℝ) (U : Set ℂ) {X : ℝ} (hX : 0 ≤ X) (z : ℂ) :
    complexProfile (squaredRadius R U) (X, z) = (X : ℂ) := by
  change ((Real.sqrt X ^ 2 : ℝ) : ℂ) = _
  rw [Real.sq_sqrt hX]
/-- The complex profile of `inverseDenominator` is `1/L`. -/
@[simp] private theorem complexProfile_inverseDenominator {R : ℝ} {U : Set ℂ} {h : ℝ}
    (c : Domain R U h) (p : ℝ × ℂ) :
    complexProfile (inverseDenominator c) p = (PositiveAxisSystem.ell (h : ℂ) p.2)⁻¹ := by
  change (denominatorFunction R U h (Real.sqrt p.1, p.2))⁻¹ = _
  rw [denominatorFunction_apply]

/-- `timeOperator` computes `T_b` on real parameters. -/
private theorem timeOperator_value {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (b : ℝ) (F : AxisFunction R U) {X eta : ℝ} (hX : X ∈ Ioo (0 : ℝ) (R ^ 2))
    (heta : (eta : ℂ) ∈ U) :
    complexProfile (timeOperator c b F) (X, (eta : ℂ)) =
      (SimilarityProfile.T h b (profile F) (X, eta) : ℂ) := by
  simp only [timeOperator, complexProfile_mul, complexProfile_add, complexProfile_neg,
    complexProfile_realConstant, complexProfile_parameter, complexProfile_squaredRadius R U hX.1.le,
    complexProfile_inverseDenominator, complexProfile_real c.positive F ⟨hX.1.le, hX.2⟩ heta,
    radialDerivative_value c.positive c.open_set F hX heta,
    parameterDerivative_value c.positive c.open_set F hX heta,
    SimilarityProfile.T, CoordinateAlgebra.timeCoeff, CoordinateAlgebra.L,
    PositiveAxisSystem.ell, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_one, div_eq_mul_inv]
  norm_num [CoordinateAlgebra.D]

/-- `axialOperator` computes `Z_b` on real parameters. -/
private theorem axialOperator_value {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (b : ℝ) (F : AxisFunction R U) {X eta : ℝ} (hX : X ∈ Ioo (0 : ℝ) (R ^ 2))
    (heta : (eta : ℂ) ∈ U) :
    complexProfile (axialOperator c b F) (X, (eta : ℂ)) =
      (SimilarityProfile.Z h b (profile F) (X, eta) : ℂ) := by
  simp only [axialOperator, complexProfile_mul, complexProfile_sub, complexProfile_add,
    complexProfile_pow, complexProfile_one, complexProfile_realConstant, complexProfile_parameter,
    complexProfile_squaredRadius R U hX.1.le, complexProfile_inverseDenominator,
    complexProfile_real c.positive F ⟨hX.1.le, hX.2⟩ heta,
    radialDerivative_value c.positive c.open_set F hX heta,
    parameterDerivative_value c.positive c.open_set F hX heta,
    SimilarityProfile.Z, CoordinateAlgebra.axialCoeff, CoordinateAlgebra.L,
    PositiveAxisSystem.ell, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_ofNat, div_eq_mul_inv]
  simp [CoordinateAlgebra.d]

/-- Two axial operators compute `Z_(b₂) Z_(b₁)`. -/
private theorem axialOperator_twice_value {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (b₁ b₂ : ℝ) (F : AxisFunction R U) {X eta : ℝ} (hX : X ∈ Ioo (0 : ℝ) (R ^ 2))
    (heta : (eta : ℂ) ∈ U) :
    complexProfile (axialOperator c b₂ (axialOperator c b₁ F)) (X, (eta : ℂ)) =
      (SimilarityProfile.Z h b₂ (SimilarityProfile.Z h b₁ (profile F)) (X, eta) : ℂ) := by
  rw [axialOperator_value c b₂ _ hX heta,
    AxisSourceRegularity.Z_congr_germ h b₂ (show profile (axialOperator c b₁ F) =ᶠ[𝓝 (X, eta)]
      SimilarityProfile.Z h b₁ (profile F) from
      eventually_of_mem (rectangle_mem_nhds c.open_set hX heta)
        fun _ hp ↦ congrArg Complex.re (axialOperator_value c b₁ F hp.1 hp.2))]

/-- The complex profile of a finite sum. -/
@[simp] private theorem complexProfile_sum {ι : Type*} {R : ℝ} {U : Set ℂ}
    (s : Finset ι) (F : ι → AxisFunction R U) (p : ℝ × ℂ) :
    complexProfile (∑ i ∈ s, F i) p = ∑ i ∈ s, complexProfile (F i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.sum_insert ha, complexProfile_add, ih]

/-- The axial viscosity `Z^[2]_(b,n-1) F_(n-1)` applied to the previous order. -/
noncomputable def priorDiffusion {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (b : ℝ) (F : ℕ → AxisFunction R U) (n : ℕ) : AxisFunction R U :=
  if n = 0 then 0 else
    axialOperator c (b + PositiveAxisSystem.slowPower h (n - 1) - PositiveAxisSystem.dScale h)
      (axialOperator c (b + PositiveAxisSystem.slowPower h (n - 1)) (F (n - 1)))

/-- `priorDiffusion` computes `precedingDiffusion`. -/
private theorem priorDiffusion_value {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (b : ℝ) (F : ℕ → AxisFunction R U) (n : ℕ) {X eta : ℝ}
    (hX : X ∈ Ioo (0 : ℝ) (R ^ 2)) (heta : (eta : ℂ) ∈ U) :
    complexProfile (priorDiffusion c b F n) (X, (eta : ℂ)) =
      (PositiveAxisSystem.precedingDiffusion h b (fun j ↦ profile (F j)) n (X, eta) : ℂ) := by
  by_cases hn : n = 0
  · simp [priorDiffusion, PositiveAxisSystem.precedingDiffusion, hn]
  · simp only [priorDiffusion, PositiveAxisSystem.precedingDiffusion, ite_eq_right hn]
    exact axialOperator_twice_value c _ _ _ hX heta

/-- The shifted axial viscosity of the radial flux coefficients, used in `Ω`. -/
noncomputable def shiftedBetaDiffusion {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (F : ℕ → AxisFunction R U) : ℕ → AxisFunction R U
  | 0 => 0
  | k + 1 => axialOperator c (AxisSourceRegularity.slowOrder h k - 1 - CoordinateAlgebra.D h)
      (axialOperator c (AxisSourceRegularity.slowOrder h k - 1) (F k))

/-- `shiftedBetaDiffusion` computes `shiftedAxialFactor`. -/
private theorem shiftedBetaDiffusion_value {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (F : ℕ → AxisFunction R U) (k : ℕ) {X eta : ℝ}
    (hX : X ∈ Ioo (0 : ℝ) (R ^ 2)) (heta : (eta : ℂ) ∈ U) :
    complexProfile (shiftedBetaDiffusion c F k) (X, (eta : ℂ)) =
      (AxisSourceRegularity.shiftedAxialFactor h (fun j ↦ profile (F j)) k (X, eta) : ℂ) := by
  cases k with
  | zero => rfl
  | succ k => exact axialOperator_twice_value c _ _ _ hX heta

/-- The radial acceleration `Ω_k / X` of (5.6) as an axis function. -/
noncomputable def radialSource {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (u beta : ℕ → AxisFunction R U) (k : ℕ) : AxisFunction R U :=
  timeOperator c (AxisSourceRegularity.slowOrder h k - 1) (beta k) +
    (∑ ij ∈ Finset.antidiagonal k,
      (beta ij.1 * (realConstant R U (1 / 2) * beta ij.2 +
        squaredRadius R U * radialDerivative c.positive c.open_set (beta ij.2)) +
      u ij.1 * axialOperator c (AxisSourceRegularity.slowOrder h ij.2 - 1) (beta ij.2))) -
    (realConstant R U 4 * radialDerivative c.positive c.open_set (beta k) +
      realConstant R U 2 * squaredRadius R U *
        radialDerivative c.positive c.open_set (radialDerivative c.positive c.open_set (beta k))) -
    shiftedBetaDiffusion c beta k

/-- `radialSource` computes `omegaDivX`. -/
private theorem radialSource_value {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (u beta : ℕ → AxisFunction R U) (k : ℕ) {X eta : ℝ}
    (hX : X ∈ Ioo (0 : ℝ) (R ^ 2)) (heta : (eta : ℂ) ∈ U) :
    complexProfile (radialSource c u beta k) (X, (eta : ℂ)) =
      (AxisSourceRegularity.omegaDivX h (fun j ↦ profile (u j)) (fun j ↦ profile (beta j))
        k (X, eta) : ℂ) := by
  simp only [radialSource, AxisSourceRegularity.omegaDivX, complexProfile_sub, complexProfile_add,
    complexProfile_mul, complexProfile_realConstant, complexProfile_sum,
    complexProfile_squaredRadius R U hX.1.le, timeOperator_value c _ _ hX heta,
    axialOperator_value c _ _ hX heta, shiftedBetaDiffusion_value c _ _ hX heta,
    radialDerivative_value c.positive c.open_set _ hX heta,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  simp only [complexProfile_real c.positive _ ⟨hX.1.le, hX.2⟩ heta]
  congr 3
  · apply Finset.sum_congr rfl
    intro ij _
    ring
  · unfold SimilarityProfile.partialX
    rw [(profile_radialDerivative_germ c.positive c.open_set (beta k) hX heta).fderiv_eq]
    rfl

/-- The shift `Ω_(n-1) / X`, zero at order zero. -/
noncomputable def previousRadialSource {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (u beta : ℕ → AxisFunction R U) : ℕ → AxisFunction R U
  | 0 => 0
  | k + 1 => radialSource c u beta k

/-- The lower-order part of the angular source of (5.3). -/
noncomputable def angularSource {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (phi u beta : ℕ → AxisFunction R U) (n : ℕ) : AxisFunction R U :=
  (∑ i ∈ Finset.range (n - 1),
    (beta (i + 1) *
      (squaredRadius R U * radialDerivative c.positive c.open_set (phi (n - (i + 1))) +
      phi (n - (i + 1))) + u (i + 1) *
      axialOperator c (PositiveAxisSystem.angularPower h + PositiveAxisSystem.slowPower h
        (n - (i + 1)))
        (phi (n - (i + 1))))) - priorDiffusion c (PositiveAxisSystem.angularPower h) phi n

/-- The lower-order part of the axial source of (5.4). -/
noncomputable def axialSource {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (u beta : ℕ → AxisFunction R U) (n : ℕ) : AxisFunction R U :=
  (∑ i ∈ Finset.range (n - 1),
    (beta (i + 1) * squaredRadius R U * radialDerivative c.positive c.open_set (u (n - (i + 1))) +
      u (i + 1) * axialOperator c
        (PositiveAxisSystem.axialPower h + PositiveAxisSystem.slowPower h (n - (i + 1)))
          (u (n - (i + 1))))) -
    priorDiffusion c (PositiveAxisSystem.axialPower h) u n

/-- The lower-order part of `∑_{i+j=n} ϕ_i ϕ_j` in (5.5). -/
noncomputable def pressureProduct {R : ℝ} {U : Set ℂ} (phi : ℕ → AxisFunction R U)
    (n : ℕ) : AxisFunction R U :=
  ∑ i ∈ Finset.range (n - 1), phi (i + 1) * phi (n - (i + 1))

/-- The eleven source inputs of order `n`, each a member of the regular algebra built from
the lower profiles. -/
noncomputable def sourceFunctions {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (phi u beta : ℕ → AxisFunction R U) (n : ℕ) : Fin 11 → AxisFunction R U :=
  ![phi 0, radialDerivative c.positive c.open_set (phi 0), parameterDerivative c.open_set (phi 0),
    u 0, radialDerivative c.positive c.open_set (u 0), parameterDerivative c.open_set (u 0), beta 0,
    angularSource c phi u beta n, axialSource c u beta n, pressureProduct phi n,
    previousRadialSource c u beta n]

/-- The complex coefficient data of order `n`, the profiles of `sourceFunctions`. -/
noncomputable def sourceData {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (phi u beta : ℕ → AxisFunction R U) (n : ℕ) : PositiveAxisSystem.CoefficientData :=
  fun i ↦ complexProfile (sourceFunctions c phi u beta n i)

/-- The source data meets the regularity required by the Volterra existence theorem. -/
private theorem sourceData_regular {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (phi u beta : ℕ → AxisFunction R U) (n : ℕ) :
    PositiveAxisExistence.LowerInputRegularity R U (h : ℂ) (sourceData c phi u beta n) := by
  refine ⟨?_, ?_, c.denominator⟩
  · intro i
    have hs := (sourceFunctions c phi u beta n i).property.smooth
    have hs' : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ sourceData c phi u beta n i (p.1 ^ 2, p.2))
        (Ioo (-R) R ×ˢ U) := hs.congr (fun p hp ↦ complexProfile_square _ hp.1 hp.2)
    simpa only [VolterraRegularity.radialDomain, Real.ball_eq_Ioo, sub_self, zero_sub,
      zero_add] using hs'
  · intro r hr i
    have hr' : r ∈ Ioo (-R) R := by
      simpa [VolterraRegularity.radialDomain, Real.ball_eq_Ioo] using hr
    exact ((sourceFunctions c phi u beta n i).property.holomorphic r hr').congr
      (fun z hz ↦ complexProfile_square _ hr' hz)

/-- On real parameters the source data agrees with the real lower history, on every radius
`S ≤ R`. -/
private theorem sourceData_real {R S : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (hS : 0 < S) (hSR : S ≤ R) (phi u beta : ℕ → AxisFunction R U) (n : ℕ) :
    PositiveAxisExistence.RealCompatible S U (sourceData c phi u beta n)
      (PositiveAxisExistence.lowerHistoryData h n (fun j ↦ profile (phi j))
        (fun j ↦ profile (u j))
        (fun j ↦ profile (beta j)) (AxisSourceRegularity.previousOmegaDivX h
          (fun j ↦ profile (u j)) (fun j ↦ profile (beta j)) n)) := by
  intro X hX eta heta i
  replace hX : X ∈ Ioo (0 : ℝ) (R ^ 2) := ⟨hX.1, hX.2.trans_le (pow_le_pow_left₀ hS.le hSR 2)⟩
  have hv (F : AxisFunction R U) := complexProfile_real c.positive F ⟨hX.1.le, hX.2⟩ heta
  have hd (F : AxisFunction R U) := radialDerivative_value c.positive c.open_set F hX heta
  have he (F : AxisFunction R U) := parameterDerivative_value c.positive c.open_set F hX heta
  fin_cases i <;>
    simp only [sourceData, sourceFunctions, PositiveAxisExistence.lowerHistoryData]
  · exact hv _
  · exact hd _
  · exact he _
  · exact hv _
  · exact hd _
  · exact he _
  · exact hv _
  · change complexProfile (angularSource c phi u beta n) (X, (eta : ℂ)) =
      ((PositiveAxisSystem.profileLowerSource h n (fun j ↦ profile (phi j))
        (fun j ↦ profile (u j))
        (fun j ↦ profile (beta j)) (AxisSourceRegularity.previousOmegaDivX h
          (fun j ↦ profile (u j)) (fun j ↦ profile (beta j)) n) (X, eta)).angular : ℂ)
    simp only [angularSource, PositiveAxisSystem.profileLowerSource, PositiveAxisSystem.lowerSource,
      PositiveAxisSystem.lowerConvolution, PositiveAxisSystem.angularConvection,
      complexProfile_sub, complexProfile_sum, complexProfile_add, complexProfile_mul,
      complexProfile_squaredRadius R U hX.1.le, hd,
      axialOperator_value c _ _ hX heta, priorDiffusion_value c _ _ _ hX heta,
      Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul,
      PositiveAxisSystem.profileJet]
    simp only [hv]
    rfl
  · change complexProfile (axialSource c u beta n) (X, (eta : ℂ)) =
      ((PositiveAxisSystem.profileLowerSource h n (fun j ↦ profile (phi j))
        (fun j ↦ profile (u j))
        (fun j ↦ profile (beta j)) (AxisSourceRegularity.previousOmegaDivX h
          (fun j ↦ profile (u j)) (fun j ↦ profile (beta j)) n) (X, eta)).axial : ℂ)
    simp only [axialSource, PositiveAxisSystem.profileLowerSource, PositiveAxisSystem.lowerSource,
      PositiveAxisSystem.lowerConvolution, PositiveAxisSystem.axialConvection,
      complexProfile_sub, complexProfile_sum, complexProfile_add, complexProfile_mul,
      complexProfile_squaredRadius R U hX.1.le, hd,
      axialOperator_value c _ _ hX heta, priorDiffusion_value c _ _ _ hX heta,
      Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul,
      PositiveAxisSystem.profileJet]
    simp only [hv]
    rfl
  · change complexProfile (pressureProduct phi n) (X, (eta : ℂ)) =
      ((PositiveAxisSystem.profileLowerSource h n (fun j ↦ profile (phi j))
        (fun j ↦ profile (u j))
        (fun j ↦ profile (beta j)) (AxisSourceRegularity.previousOmegaDivX h
          (fun j ↦ profile (u j)) (fun j ↦ profile (beta j)) n) (X, eta)).pressureProduct : ℂ)
    simp only [pressureProduct, PositiveAxisSystem.profileLowerSource,
      PositiveAxisSystem.lowerSource,
      PositiveAxisSystem.lowerConvolution, complexProfile_sum, complexProfile_mul,
      Complex.ofReal_sum, Complex.ofReal_mul, PositiveAxisSystem.profileJet]
    simp only [hv]
  · cases n with
    | zero => rfl
    | succ k => exact radialSource_value c u beta k hX heta

/-- The divergence relation (5.2) giving `V_n / X` from `U_n` and `K_n`. -/
@[expose] noncomputable def betaOperator {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (n : ℕ) (u k : AxisFunction R U) : AxisFunction R U :=
  (realConstant R U 2 * parameter R U *
      realConstant R U (PositiveAxisSystem.a h - PositiveAxisSystem.slowPower h n) * u -
    realConstant R U 2 * parameter R U *
      realConstant R U (PositiveAxisSystem.dScale h + PositiveAxisSystem.slowPower h n) * k -
    (1 - parameter R U ^ 2) *
      (parameterDerivative c.open_set u + parameterDerivative c.open_set k)) *
    inverseDenominator c

/-- `betaOperator` computes `newBeta`. -/
theorem betaOperator_value {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (n : ℕ) (u k : AxisFunction R U) {X eta : ℝ}
    (hX : X ∈ Ioo (0 : ℝ) (R ^ 2)) (heta : (eta : ℂ) ∈ U) :
    complexProfile (betaOperator c n u k) (X, (eta : ℂ)) =
      (PositiveAxisExistence.newBeta h n (profile u) (profile k) (X, eta) : ℂ) := by
  simp only [betaOperator, complexProfile_mul, complexProfile_sub, complexProfile_add,
    complexProfile_pow, complexProfile_one, complexProfile_realConstant, complexProfile_parameter,
    complexProfile_inverseDenominator, parameterDerivative_value c.positive c.open_set _ hX heta,
    PositiveAxisExistence.newBeta, PositiveAxisSystem.betaValue, PositiveAxisSystem.profileJet,
    PositiveAxisSystem.ell, PositiveAxisSystem.edge,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  simp only [complexProfile_real c.positive _ ⟨hX.1.le, hX.2⟩ heta]
  rw [div_eq_mul_inv]

/-- The five profiles `ϕ_n`, `U_n`, `K_n`, `Π_n` and `V_n / X` of one order. -/
abbrev Coefficient (R : ℝ) (U : Set ℂ) := Fin 5 → AxisFunction R U

/-- The Volterra solution of order `n` on radius `S`. -/
noncomputable def stepRaw {R S : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (hS : 0 < S) (C : ℝ) (n : ℕ) (F : ℕ → Coefficient R U) : VolterraAnalyticBounds.Field :=
  PositiveAxisExistence.positiveSolution hS.le (h : ℂ)
    ((PositiveAxisSystem.slowPower h n : ℝ) : ℂ) (C : ℂ)
    (sourceData c (fun j ↦ F j 0) (fun j ↦ F j 1) (fun j ↦ F j 4) n)

/-- Component `i` of the Volterra solution as an axis function on radius `S < R`. -/
noncomputable def stepComponent {R S : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (hS : 0 < S) (hSR : S < R) (C : ℝ) (n : ℕ) (F : ℕ → Coefficient R U)
    (i : Fin 6) (hi : i.val < 4) : AxisFunction S U := by
  let W := stepRaw c hS C n F
  have hdata := sourceData_regular c (fun j ↦ F j 0) (fun j ↦ F j 1) (fun j ↦ F j 4) n
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ W p.1 p.2 i) (Ioo (-S) S ×ˢ U) := by
    simpa only [W, stepRaw, VolterraRegularity.radialDomain, Real.ball_eq_Ioo,
      zero_sub, zero_add] using
      (contDiffOn_pi.mp (PositiveAxisExistence.positiveSolution_jointly_smooth hS.le hSR c.open_set
        ((PositiveAxisSystem.slowPower h n : ℝ) : ℂ) (C : ℂ) hdata) i)
  have hw := PositiveAxisExistence.positiveSolution_spec hS.le hSR c.open_set
    ((PositiveAxisSystem.slowPower h n : ℝ) : ℂ) (C : ℂ) hdata
  have hh : ∀ r ∈ Ioo (-S) S, DifferentiableOn ℂ (fun z ↦ W r z i) U :=
    fun r hr ↦ hw.parameter_holomorphic r ⟨hr.1.le, hr.2.le⟩ i
  have he : ∀ z ∈ U, ∀ r ∈ Ioo (-S) S, W (-r) z i = W r z i := by
    intro z hz r hr
    apply VolterraParity.first_components_even (i := i)
      (fun r hr z hz ↦ PositiveAxisExistence.positiveSolution_parity hS.le hSR c.open_set
        ((PositiveAxisSystem.slowPower h n : ℝ) : ℂ) (C : ℂ) hdata hr hz) hi hz r hr
  exact symmetrize c.open_set c.conjugate (fun p ↦ W p.1 p.2 i) hs hh he

/-- Every step component vanishes on the axis. -/
private theorem stepComponent_axis_zero {R S : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (hS : 0 < S) (hSR : S < R) (C : ℝ) (n : ℕ) (F : ℕ → Coefficient R U)
    (i : Fin 6) (hi : i.val < 4) {z : ℂ} (hz : z ∈ U) :
    stepComponent c hS hSR C n F i hi (0, z) = 0 := by
  have hw := PositiveAxisExistence.positiveSolution_spec hS.le hSR c.open_set
    ((PositiveAxisSystem.slowPower h n : ℝ) : ℂ) (C : ℂ)
    (sourceData_regular c (fun j ↦ F j 0) (fun j ↦ F j 1) (fun j ↦ F j 4) n)
  change (stepRaw c hS C n F 0 z i + starRingEnd ℂ
    (stepRaw c hS C n F 0 (starRingEnd ℂ z) i)) / 2 = 0
  have hz₁ : stepRaw c hS C n F 0 z i = 0 := congrFun (hw.axis_zero z hz) i
  have hz₂ : stepRaw c hS C n F 0 (starRingEnd ℂ z) i = 0 :=
    congrFun (hw.axis_zero _ (c.conjugate z hz)) i
  rw [hz₁, hz₂, map_zero, add_zero, zero_div]

/-- One inductive step. The first four profiles come from the convergent Volterra
solution; the fifth is the divergence formula (5.2). -/
noncomputable def step {R S : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (hS : 0 < S) (hSR : S < R) (C : ℝ) (n : ℕ) (F : ℕ → Coefficient R U) : Coefficient S U :=
  let a := stepComponent c hS hSR C n F 0 (by decide)
  let u := stepComponent c hS hSR C n F 1 (by decide)
  let k := stepComponent c hS hSR C n F 2 (by decide)
  let p := stepComponent c hS hSR C n F 3 (by decide)
  ![a, u, k, p, betaOperator (c.restrict hS) n u k]

/-- The step profiles solve the expanded order-`n` equations. -/
private theorem step_expanded {R S : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (hS : 0 < S) (hSR : S < R) (C : ℝ) (n : ℕ) (F : ℕ → Coefficient R U)
    {X eta : ℝ} (hX : X ∈ Ioo (0 : ℝ) (S ^ 2)) (heta : (eta : ℂ) ∈ U) :
    PositiveAxisSystem.ExpandedEquations h (PositiveAxisSystem.slowPower h n) C eta X
      (PositiveAxisSystem.baseAtOrderZero
        (fun j ↦ PositiveAxisSystem.profileJet (profile (F j 0)) (X, eta))
        (fun j ↦ PositiveAxisSystem.profileJet (profile (F j 1)) (X, eta))
        (fun j ↦ profile (F j 4) (X, eta)))
      (PositiveAxisSystem.profileLowerSource h n (fun j ↦ profile (F j 0))
        (fun j ↦ profile (F j 1))
        (fun j ↦ profile (F j 4)) (AxisSourceRegularity.previousOmegaDivX h
          (fun j ↦ profile (F j 1)) (fun j ↦ profile (F j 4)) n) (X, eta))
      (PositiveAxisSystem.profileJet (profile (step c hS hSR C n F 0)) (X, eta))
      (PositiveAxisSystem.profileJet (profile (step c hS hSR C n F 1)) (X, eta))
      (PositiveAxisSystem.profileJet (profile (step c hS hSR C n F 2)) (X, eta))
      (PositiveAxisSystem.profileJet (profile (step c hS hSR C n F 3)) (X, eta)) := by
  let r := Real.sqrt X
  have hr : r ∈ Ioo (-S) S := sqrt_mem hS ⟨hX.1.le, hX.2⟩
  have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hX.1).ne'
  have hrX : r ^ 2 = X := Real.sq_sqrt hX.1.le
  have hd := sourceData_regular c (fun j ↦ F j 0) (fun j ↦ F j 1) (fun j ↦ F j 4) n
  have hreal := sourceData_real c hS hSR.le (fun j ↦ F j 0) (fun j ↦ F j 1) (fun j ↦ F j 4) n
  have he := PositiveAxisExistence.positiveSolution_profiles_system hS hSR c.open_set
    h (PositiveAxisSystem.slowPower h n) C hd hreal hr hr0 heta
  have hp (i : Fin 6) (hi : i.val < 4) : profile (stepComponent c hS hSR C n F i hi) =
      PositiveAxisExistence.xProfile (stepRaw c hS C n F) i := by
    funext p
    change (realSymmetrization (fun q ↦ stepRaw c hS C n F q.1 q.2 i)
      (Real.sqrt p.1, (p.2 : ℂ))).re = _
    rw [realSymmetrization_real]
    rfl
  have hsm (i : Fin 5) : ContDiffAt ℝ ∞ (profile (step c hS hSR C n F i)) (r ^ 2, eta) := by
    rw [hrX]
    exact profile_contDiffAt hS c.open_set _ hX heta
  let G := PositiveAxisExistence.lowerHistoryData h n (fun j ↦ profile (F j 0))
    (fun j ↦ profile (F j 1)) (fun j ↦ profile (F j 4))
    (AxisSourceRegularity.previousOmegaDivX h (fun j ↦ profile (F j 1))
      (fun j ↦ profile (F j 4)) n)
  have he' : PositiveAxisSystem.ProfileSystem h (PositiveAxisSystem.slowPower h n) C r eta
      (PositiveAxisExistence.realBase G (r ^ 2, eta)) (PositiveAxisExistence.realSource G
        (r ^ 2, eta))
      (profile (step c hS hSR C n F 0)) (profile (step c hS hSR C n F 1))
      (profile (step c hS hSR C n F 2)) (profile (step c hS hSR C n F 3)) := by
    rwa [show profile (step c hS hSR C n F 0) = _ from hp 0 (by decide),
      show profile (step c hS hSR C n F 1) = _ from hp 1 (by decide),
      show profile (step c hS hSR C n F 2) = _ from hp 2 (by decide),
      show profile (step c hS hSR C n F 3) = _ from hp 3 (by decide)]
  have hout := (PositiveAxisSystem.profileSystem_iff_expanded hr0 _ _
    ((hsm 0).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    ((hsm 1).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    ((hsm 2).differentiableAt (by simp)) ((hsm 3).differentiableAt (by simp))).mp he'
  simp only [hrX] at hout ⊢
  exact hout

/-- `betaOperator` vanishes on the axis when its inputs do. -/
private theorem betaOperator_axis_zero {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (n : ℕ) (u k : AxisFunction R U)
    (hu : ∀ z ∈ U, u (0, z) = 0) (hk : ∀ z ∈ U, k (0, z) = 0)
    {z : ℂ} (hz : z ∈ U) : betaOperator c n u k (0, z) = 0 := by
  have hd (F : AxisFunction R U) (hF : ∀ z ∈ U, F (0, z) = 0) :
      parameterDerivative c.open_set F (0, z) = 0 :=
    (show (fun w ↦ F (0, w)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) from
      eventually_of_mem (c.open_set.mem_nhds hz) hF).deriv_eq.trans (deriv_const z 0)
  change (2 * z * _ * u (0, z) - 2 * z * _ * k (0, z) -
    (1 - z ^ 2) *
      (parameterDerivative c.open_set u (0, z) + parameterDerivative c.open_set k (0, z))) * _ = 0
  rw [hu z hz, hk z hz, hd u hu, hd k hk]
  ring

/-- Every step profile vanishes on the axis. -/
private theorem step_axis_zero {R S : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (hS : 0 < S) (hSR : S < R) (C : ℝ) (n : ℕ) (F : ℕ → Coefficient R U)
    (i : Fin 5) {z : ℂ} (hz : z ∈ U) : step c hS hSR C n F i (0, z) = 0 := by
  fin_cases i
  iterate 4 exact stepComponent_axis_zero c hS hSR C n F _ (by decide) hz
  exact betaOperator_axis_zero (c.restrict hS) n _ _
      (fun _ hz ↦ stepComponent_axis_zero c hS hSR C n F 1 (by decide) hz)
      (fun _ hz ↦ stepComponent_axis_zero c hS hSR C n F 2 (by decide) hz) hz

/-- Buffer radii approach a fixed positive core without ever reaching it. -/
noncomputable def radius (core buffer : ℝ) (n : ℕ) : ℝ :=
  core + buffer / ((n : ℝ) + 1)

/-- Every radius exceeds the core. -/
theorem core_lt_radius {core buffer : ℝ} (hbuffer : 0 < buffer) (n : ℕ) :
    core < radius core buffer n :=
  lt_add_of_pos_right core (div_pos hbuffer (by positivity))

/-- Every radius is positive. -/
theorem radius_pos {core buffer : ℝ} (hcore : 0 < core) (hbuffer : 0 < buffer) (n : ℕ) :
    0 < radius core buffer n := lt_trans hcore (core_lt_radius hbuffer n)

/-- The radii decrease with the order. -/
private theorem radius_antitone {core buffer : ℝ} (hbuffer : 0 ≤ buffer) :
    Antitone (radius core buffer) := fun m n hmn ↦ by
  unfold radius
  gcongr

/-- The radii decrease strictly. -/
theorem radius_succ_lt {core buffer : ℝ} (hbuffer : 0 < buffer) (n : ℕ) :
    radius core buffer (n + 1) < radius core buffer n := by
  unfold radius
  apply add_lt_add_right
  apply div_lt_div_of_pos_left hbuffer (by positivity)
  norm_num

/-- The base domain restricts to every order. -/
theorem radiusDomain {core buffer : ℝ} {U : Set ℂ} {h : ℝ}
    (c : Domain (radius core buffer 0) U h) (hcore : 0 < core) (hbuffer : 0 < buffer) (n : ℕ) :
    Domain (radius core buffer n) U h := c.restrict (radius_pos hcore hbuffer n)

/-- Only coefficients with index below `n` are accessed. The zero branch
is outside every finite source sum and is not an assumed future coefficient. -/
noncomputable def lowerHistory {core buffer : ℝ} {U : Set ℂ} (hbuffer : 0 < buffer) (n : ℕ)
    (previous : (j : ℕ) → j < n → Coefficient (radius core buffer j) U) :
    ℕ → Coefficient (radius core buffer (n - 1)) U :=
  fun j ↦ if hj : j < n then
    fun i ↦ restrict (radius_antitone hbuffer.le (by omega : j ≤ n - 1)) (previous j hj i)
  else 0

/-- `lowerHistory` returns the previous coefficient below `n`. -/
private theorem lowerHistory_apply {core buffer : ℝ} {U : Set ℂ} (hbuffer : 0 < buffer) (n : ℕ)
    (previous : (j : ℕ) → j < n → Coefficient (radius core buffer j) U)
    {j : ℕ} (hj : j < n) (i : Fin 5) (p : ℝ × ℂ) :
    lowerHistory hbuffer n previous j i p = previous j hj i p := by
  simp only [lowerHistory, dite_eq_left hj, restrict_apply]

/-- `previousOmegaDivX` depends only on the orders below `n`. -/
private theorem previousOmega_congr (h : ℝ) {n : ℕ}
    {u beta u' beta' : ℕ → SimilarityProfile.InnerProfile}
    (hu : ∀ j, j < n → u j = u' j) (hb : ∀ j, j < n → beta j = beta' j) :
    AxisSourceRegularity.previousOmegaDivX h u beta n =
      AxisSourceRegularity.previousOmegaDivX h u' beta' n := by
  cases n with
  | zero => rfl
  | succ k =>
    have hp : AxisSourceRegularity.shiftedAxialFactor h beta k =
        AxisSourceRegularity.shiftedAxialFactor h beta' k := by
      cases k with
      | zero => rfl
      | succ k => simp only [AxisSourceRegularity.shiftedAxialFactor, hb k (by omega)]
    funext w
    simp only [AxisSourceRegularity.previousOmegaDivX, AxisSourceRegularity.omegaDivX,
      hb k k.lt_succ_self, hp]
    congr 3
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have := Finset.mem_antidiagonal.mp hij
    rw [hb ij.1 (by omega), hb ij.2 (by omega), hu ij.1 (by omega)]

/-- Points of the core rectangle lie in every radius. -/
private theorem core_square_lt {core buffer X : ℝ} (hcore : 0 < core) (hbuffer : 0 < buffer)
    (hX : X < core ^ 2) (n : ℕ) : X < radius core buffer n ^ 2 := by
  have hr := core_lt_radius (core := core) hbuffer n
  nlinarith

/-- `L ≠ 0` at real parameters of the domain. -/
theorem domain_real_denominator {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    {eta : ℝ} (heta : (eta : ℂ) ∈ U) : CoordinateAlgebra.L h eta ≠ 0 := by
  have he : ((CoordinateAlgebra.L h eta : ℝ) : ℂ) = PositiveAxisSystem.ell (h : ℂ) (eta : ℂ) := by
    simp [CoordinateAlgebra.L, CoordinateAlgebra.L, PositiveAxisSystem.ell]
  intro hh
  apply c.denominator (eta : ℂ) heta
  rw [← he, hh, Complex.ofReal_zero]

/-- If `X(U + K)' + K = 0`, then the radial average of `U` is `U + K`. -/
private theorem average_from_equation {R : ℝ} (hR : 0 < R) {U : Set ℂ} (hU : IsOpen U)
    (u k : AxisFunction R U) {eta X : ℝ} (heta : (eta : ℂ) ∈ U)
    (hX : X ∈ Ioo (0 : ℝ) (R ^ 2))
    (heq : ∀ Y ∈ Ioo (0 : ℝ) (R ^ 2),
      Y * (SimilarityProfile.partialX (profile u) (Y, eta) +
        SimilarityProfile.partialX (profile k) (Y, eta)) + profile k (Y, eta) = 0) :
    ProfileHistories.average (profile u) (X, eta) = profile u (X, eta) + profile k (X, eta) := by
  have hc (F : AxisFunction R U) : ContinuousOn (fun Y ↦ profile F (Y, eta)) (Icc (0 : ℝ) X) :=
    (profile_smooth hR hU F).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun Y hY ↦ ⟨⟨hY.1, lt_of_le_of_lt hY.2 hX.2⟩, heta⟩)
  have hd (F : AxisFunction R U) (Y : ℝ) (hY : Y ∈ Ioo (0 : ℝ) X) :
      HasDerivAt (fun Z ↦ profile F (Z, eta)) (SimilarityProfile.partialX (profile F)
        (Y, eta)) Y := by
    exact ((profile_contDiffAt hR hU F ⟨hY.1, lt_trans hY.2 hX.2⟩ heta).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt Y ((hasDerivAt_id Y).prodMk (hasDerivAt_const Y eta))
  have hi : IntervalIntegrable (fun Y ↦ profile u (Y, eta)) MeasureTheory.volume 0 X := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le hX.1.le] using hc u
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hX.1.le
    (continuousOn_id.fun_mul ((hc u).fun_add (hc k)))
    (fun Y hY ↦ show HasDerivAt (fun Z ↦ Z * (profile u (Z, eta) + profile k (Z, eta)))
      (profile u (Y, eta)) Y from by
      convert! (hasDerivAt_id Y).fun_mul ((hd u Y hY).fun_add (hd k Y hY)) using 1
      have hh := heq Y ⟨hY.1, lt_trans hY.2 hX.2⟩
      simp only [id_eq, one_mul]
      linarith) hi
  have hmean : X * ProfileHistories.average (profile u) (X, eta) =
      ∫ Y in (0 : ℝ)..X, profile u (Y, eta) := by
    change X • (∫ t in (0 : ℝ)..1, profile u (t * X, eta)) = _
    rw [intervalIntegral.smul_integral_comp_mul_right (f := fun Y ↦ profile u (Y, eta)),
      zero_mul, one_mul]
  rw [he] at hmean
  simp only [id_eq, zero_mul, sub_zero] at hmean
  exact (mul_left_cancel₀ hX.1.ne' hmean)

/-- A base made from four profiles; its divergence coefficient is
computed by the same canonical derivative operator used in the recursion. -/
@[expose] noncomputable def makeBase {R : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain R U h)
    (phi u average pressure : AxisFunction R U) : Coefficient R U :=
  ![phi, u, average - u, pressure, betaOperator c 0 u (average - u)]

/-- The order-`n` equations (5.3) to (5.6) for a sequence of profile functions. -/
def OrderEquations {R : ℝ} {U : Set ℂ} (h C : ℝ) (A : ℕ → Coefficient R U)
    (n : ℕ) (w : SimilarityProfile.InnerPoint) : Prop :=
  PositiveAxisSystem.PositiveOrderEquations h C w.2 w.1 n
    (fun j ↦ PositiveAxisSystem.profileJet (profile (A j 0)) w)
    (fun j ↦ PositiveAxisSystem.profileJet (profile (A j 1)) w)
    (fun j ↦ profile (A j 4) w)
    (PositiveAxisSystem.profileJet (profile (A n 2)) w)
    (PositiveAxisSystem.profileJet (profile (A n 3)) w)
    (PositiveAxisSystem.precedingDiffusion h (PositiveAxisSystem.angularPower h)
      (fun j ↦ profile (A j 0)) n w)
    (PositiveAxisSystem.precedingDiffusion h (PositiveAxisSystem.axialPower h)
      (fun j ↦ profile (A j 1)) n w)
    (AxisSourceRegularity.previousOmegaDivX h (fun j ↦ profile (A j 1))
      (fun j ↦ profile (A j 4)) n w)

/-- A local slow hierarchy is the output, not a hypothesis on the data.
It carries smooth coefficient functions with their equations. -/
structure LocalHierarchy (R : ℝ) (U : Set ℂ) (h C : ℝ)
    (base : Fin 5 → SimilarityProfile.InnerProfile) where
  /-- The coefficient functions, indexed by order and by the five profile slots. -/
  coefficients : ℕ → Coefficient R U
  /-- The zeroth coefficient profile is the prescribed base profile. -/
  starts : ∀ i, profile (coefficients 0 i) = base i
  /-- Every positive-order coefficient vanishes on the radial axis. -/
  zero_axis : ∀ n, 0 < n → ∀ i : Fin 5, ∀ z ∈ U, coefficients n i (0, z) = 0
  /-- At positive orders, the beta profile is recovered from the other coefficient profiles. -/
  beta : ∀ n, 0 < n → ∀ X ∈ Ioo (0 : ℝ) (R ^ 2), ∀ eta : ℝ, (eta : ℂ) ∈ U →
    profile (coefficients n 4) (X, eta) = PositiveAxisExistence.newBeta h n
      (profile (coefficients n 1)) (profile (coefficients n 2)) (X, eta)
  /-- Every positive-order profile satisfies the order equations off the axis. -/
  equations : ∀ n, 0 < n → ∀ X ∈ Ioo (0 : ℝ) (R ^ 2), ∀ eta : ℝ, (eta : ℂ) ∈ U →
    OrderEquations h C coefficients n (X, eta)
  /-- The first coefficient average equals the sum of the first two profiles. -/
  average : ∀ n, 0 < n → ∀ X ∈ Ico (0 : ℝ) (R ^ 2), ∀ eta : ℝ, (eta : ℂ) ∈ U →
    ProfileHistories.average (profile (coefficients n 1)) (X, eta) =
      profile (coefficients n 1) (X, eta) + profile (coefficients n 2) (X, eta)

section Sequence

variable {core buffer : ℝ} {U : Set ℂ} {h : ℝ} (c : Domain (radius core buffer 0) U h)
  (hcore : 0 < core) (hbuffer : 0 < buffer) (C : ℝ) (base : Coefficient (radius core buffer 0) U)

/-- The step function of the well-founded recursion. -/
noncomputable def recursionStep :
    (n : ℕ) → ((j : ℕ) → j < n → Coefficient (radius core buffer j) U) →
      Coefficient (radius core buffer n) U
  | 0, _ => base
  | n + 1, previous => step (radiusDomain c hcore hbuffer n)
      (radius_pos hcore hbuffer (n + 1)) (radius_succ_lt hbuffer n) C (n + 1)
      (lowerHistory hbuffer (n + 1) previous)

/-- The sequence is built by well-founded recursion from one base
coefficient. Every recursive input has a strictly smaller slow index. -/
noncomputable def hierarchy (n : ℕ) :
    Coefficient (radius core buffer n) U :=
  Nat.lt_wfRel.wf.fix (recursionStep c hcore hbuffer C base) n

/-- The hierarchy at order `n + 1` is one `step` from the lower history. -/
private theorem hierarchy_succ (n : ℕ) :
    hierarchy c hcore hbuffer C base (n + 1) =
      step (radiusDomain c hcore hbuffer n)
        (radius_pos hcore hbuffer (n + 1)) (radius_succ_lt hbuffer n) C (n + 1)
        (lowerHistory hbuffer (n + 1) (fun j _ ↦ hierarchy c hcore hbuffer C base j)) := by
  unfold hierarchy
  rw [WellFounded.fix_eq]
  rfl

/-- All orders on the same radial rectangle and the same complex
parameter neighborhood. Restriction changes no pointwise function value. -/
noncomputable def sequence (n : ℕ) : Coefficient core U :=
  fun i ↦ restrict (core_lt_radius hbuffer n).le (hierarchy c hcore hbuffer C base n i)

/-- Restriction to the core does not change the profiles. -/
private theorem sequence_profile (n : ℕ) (i : Fin 5) :
    profile (sequence c hcore hbuffer C base n i) =
      profile (hierarchy c hcore hbuffer C base n i) := rfl

/-- The profiles of the sequence at order `n + 1`. -/
private theorem sequence_succ_profile (n : ℕ) (i : Fin 5) :
    profile (sequence c hcore hbuffer C base (n + 1) i) =
      profile (step (radiusDomain c hcore hbuffer n)
        (radius_pos hcore hbuffer (n + 1)) (radius_succ_lt hbuffer n) C (n + 1)
        (lowerHistory hbuffer (n + 1) (fun j _ ↦ hierarchy c hcore hbuffer C base j)) i) := by
  rw [sequence_profile, hierarchy_succ]

/-- Every positive order satisfies the divergence relation (5.2). -/
theorem sequence_beta {n : ℕ} (hn : 0 < n)
    {X eta : ℝ} (hX : X ∈ Ioo (0 : ℝ) (core ^ 2)) (heta : (eta : ℂ) ∈ U) :
    profile (sequence c hcore hbuffer C base n 4) (X, eta) =
      PositiveAxisExistence.newBeta h n (profile (sequence c hcore hbuffer C base n 1))
        (profile (sequence c hcore hbuffer C base n 2)) (X, eta) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [sequence_succ_profile]
  exact congrArg Complex.re (betaOperator_value ((radiusDomain c hcore hbuffer m).restrict
    (radius_pos hcore hbuffer (m + 1))) (m + 1) _ _
      ⟨hX.1, core_square_lt hcore hbuffer hX.2 (m + 1)⟩ heta)

/-- Every positive slow coefficient solves the finite convolution
equations (5.3) to (5.5), with the lower radial residual computed from the same hierarchy. -/
private theorem sequence_positive_order {n : ℕ} (hn : 0 < n)
    {X eta : ℝ} (hX : X ∈ Ioo (0 : ℝ) (core ^ 2)) (heta : (eta : ℂ) ∈ U) :
    let A := sequence c hcore hbuffer C base
    PositiveAxisSystem.PositiveOrderEquations h C eta X n
      (fun j ↦ PositiveAxisSystem.profileJet (profile (A j 0)) (X, eta))
      (fun j ↦ PositiveAxisSystem.profileJet (profile (A j 1)) (X, eta))
      (fun j ↦ profile (A j 4) (X, eta))
      (PositiveAxisSystem.profileJet (profile (A n 2)) (X, eta))
      (PositiveAxisSystem.profileJet (profile (A n 3)) (X, eta))
      (PositiveAxisSystem.precedingDiffusion h (PositiveAxisSystem.angularPower h)
        (fun j ↦ profile (A j 0)) n (X, eta))
      (PositiveAxisSystem.precedingDiffusion h (PositiveAxisSystem.axialPower h)
        (fun j ↦ profile (A j 1)) n (X, eta))
      (AxisSourceRegularity.previousOmegaDivX h (fun j ↦ profile (A j 1))
        (fun j ↦ profile (A j 4)) n (X, eta)) := by
  apply (PositiveAxisSystem.expanded_iff_positiveOrder h C eta X hn _ _ _ _ _ _ _ _
    (sequence_beta c hcore hbuffer C base hn hX heta)).mp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let A := sequence c hcore hbuffer C base
  let H := lowerHistory hbuffer (m + 1) (fun j _ ↦ hierarchy c hcore hbuffer C base j)
  have hH (j : ℕ) (hj : j < m + 1) (i : Fin 5) : profile (H j i) = profile (A j i) := by
    funext p
    exact congrArg Complex.re (lowerHistory_apply hbuffer (m + 1) _ hj i (Real.sqrt p.1, (p.2 : ℂ)))
  have hO := previousOmega_congr h (fun j hj ↦ hH j hj 1) (fun j hj ↦ hH j hj 4)
  have hS := PositiveAxisSystem.profileLowerSource_congr h
    (AxisSourceRegularity.previousOmegaDivX h (fun j ↦ profile (A j 1))
      (fun j ↦ profile (A j 4)) (m + 1))
    (fun j hj ↦ hH j hj 0) (fun j hj ↦ hH j hj 1) (fun j hj ↦ hH j hj 4) (X, eta)
  have hB : PositiveAxisSystem.baseAtOrderZero
      (fun j ↦ PositiveAxisSystem.profileJet (profile (H j 0)) (X, eta))
      (fun j ↦ PositiveAxisSystem.profileJet (profile (H j 1)) (X, eta))
      (fun j ↦ profile (H j 4) (X, eta)) =
      PositiveAxisSystem.baseAtOrderZero
      (fun j ↦ PositiveAxisSystem.profileJet (profile (A j 0)) (X, eta))
      (fun j ↦ PositiveAxisSystem.profileJet (profile (A j 1)) (X, eta))
      (fun j ↦ profile (A j 4) (X, eta)) := by rfl
  have hout := step_expanded (radiusDomain c hcore hbuffer m)
    (radius_pos hcore hbuffer (m + 1)) (radius_succ_lt hbuffer m) C (m + 1) H
    ⟨hX.1, core_square_lt hcore hbuffer hX.2 (m + 1)⟩ heta
  rw [hO, hS, hB] at hout
  simp only [A, H, ← sequence_succ_profile] at hout
  exact hout

/-- Every positive order vanishes on the axis. -/
theorem sequence_axis_zero {n : ℕ} (hn : 0 < n)
    (i : Fin 5) {z : ℂ} (hz : z ∈ U) : sequence c hcore hbuffer C base n i (0, z) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  change hierarchy c hcore hbuffer C base (m + 1) i (0, z) = 0
  rw [hierarchy_succ]
  exact step_axis_zero _ _ _ _ _ _ _ hz

/-- Construct every positive slow order from a single finite base profile.
The entire sequence uses one fixed radial core and one fixed parameter domain. -/
@[expose] noncomputable def buildLocalHierarchy :
    LocalHierarchy core U h C (fun i ↦ profile (base i)) where
  coefficients := sequence c hcore hbuffer C base
  starts i := by
    unfold sequence hierarchy
    rw [WellFounded.fix_eq]
    rfl
  zero_axis := fun _ hn i _ hz ↦ sequence_axis_zero c hcore hbuffer C base hn i hz
  beta := fun _ hn _ hX _ heta ↦ sequence_beta c hcore hbuffer C base hn hX heta
  equations := fun _ hn _ hX _ heta ↦ by
    exact sequence_positive_order c hcore hbuffer C base hn hX heta
  average n hn X hX eta heta := by
    by_cases hz : X = 0
    · subst X
      have hk : profile (sequence c hcore hbuffer C base n 2) (0, eta) = 0 := by
        change (sequence c hcore hbuffer C base n 2 (Real.sqrt 0, (eta : ℂ))).re = 0
        rw [Real.sqrt_zero, sequence_axis_zero c hcore hbuffer C base hn 2 heta]
        rfl
      simp [ProfileHistories.average, hk]
    · exact average_from_equation hcore c.open_set _ _ heta ⟨lt_of_le_of_ne hX.1 (Ne.symm hz), hX.2⟩
        (fun Y hY ↦ (sequence_positive_order c hcore hbuffer C base hn hY heta).1)

end Sequence

/-- Every profile of a local hierarchy is smooth up to the axis. -/
theorem LocalHierarchy.profiles_smooth {R : ℝ} {U : Set ℂ} {h C : ℝ}
    {base : Fin 5 → SimilarityProfile.InnerProfile} (A : LocalHierarchy R U h C base)
    (hR : 0 < R) (hU : IsOpen U) (n : ℕ) (i : Fin 5) :
    ContDiffOn ℝ ∞ (profile (A.coefficients n i))
      (Ico (0 : ℝ) (R ^ 2) ×ˢ PositiveAxisExistence.realParameterDomain U) :=
  profile_smooth hR hU _

end NavierStokes.SlowRecursion
