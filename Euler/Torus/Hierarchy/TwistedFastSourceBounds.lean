/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyTwistedFastSourceBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ActualNorms
public import Euler.Torus.Hierarchy.ConcreteCompletion
public import Euler.Torus.Hierarchy.SourceAssembly

/-!
# The advection of a phase and the phase average, in the norms of the expansion

A phase derivative costs one order and the norm of the form `Z ↦ (Z·κ)/h`, `h ≠ 0`.
`TorusEuler.HierarchyTwistedProfile.boundedWeightSeminorm_phaseAdv_le`: for a bounded time weight
`τ`, the norm of order `n` of `τ (Z·κ) ∂ₛY` is at most `hierarchyQuadraticConstant (Fin 4) n ^ 2`
times the norms `‖·‖_[n]` of this form and of `Z` and the norm of order `n+1` of `τ Y`. The phase
average does not increase these norms
(`TorusEuler.HierarchyTwistedProfile.boundedWeightSeminorm_average_le`).
`Euler.Torus.Hierarchy.PhysicalSourceTerms` uses the case of the weight `1/γ` for the terms of the
sources.

## Motivation

The sources of the expansion contain the products `(Z·κ) ∂ₛY`, in which a field `Z` advects the
phase of an oscillation `Y`, and they are split into their phase average and the rest. How
large are these in the norms `‖·‖_[n]` and `‖·‖_[n],γ`? The paper answers with the second line
of (5.39), `‖(Z·κ) ∂ₛY‖_[n],γ ≤ C_n D^C λ^(3/2) ‖Z‖_[n] ‖Y‖_[n+1],γ`, and with the bounds (D.5) for
the phase average (Section 5.5 and Lemma D.1). This module proves both for the profiles of the
expansion. They enter the bounds for the transverse sources in the proof of Theorem 5.6, which
controls the correctors of each step of the proof of Theorem 1.1.

## The idea

At a fixed time the product is a function of label and phase, and
`(Z·κ) ∂ₛY = ((Z·κ)/h) (h ∂ₛY)`. The general product estimate for such a term bounds its norm of
order `n` by the norms of order `n` of the form `Z ↦ (Z·κ)/h` and of `Z`, and the norm of order
`n + 1` of `Y`. A weight that depends on time only, such as `1/γ(t)`, can be put on `Y` before
the estimate, because the product is linear in `Y` and no derivative is taken in time. So the
weighted norm of the product needs the weight on one factor only, and the other two factors
are measured over the whole slab. The phase average of a profile is an average of its
translates in the phase, and derivatives in label and phase commute with it, so it does not
increase any of these norms. For the product of a divergence correction `C` with `Y` the
recurrence between the levels has the weighted norms of both factors: `C` vanishes before the
activation time and `γ ≤ 1`, so its norm over the slab is at most its weighted norm.

## Main results

* **definition** `TorusEuler.HierarchyTwistedProfile.scaledPhaseCoefficientProfile`: the profile
  of the linear form `Z ↦ (Z·κ)/h`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.boundedWeightSeminorm_phaseAdv_le`: for twisted
  profiles `κ`, `Z`, `Y`, a width `h ≠ 0`, a set of times of `[0, T]` and a weight `τ(t)` that is
  bounded on it, the weighted norm of order `n` of `(Z·κ) ∂ₛY` is at most
  `hierarchyQuadraticConstant (Fin 4) n ^ 2` times the norm `‖·‖_[n]` of `Z ↦ (Z·κ)/h`, the norm
  `‖Z‖_[n]` and the weighted norm of order `n + 1` of `Y`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.unweightedSeminorm_phaseAdv_le` and
  `TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm_phaseAdv_le`: its cases for the norm
  `‖·‖_[n]` over `[0, T]` and for the norm `‖·‖_[n],γ` over `[t₀, T]`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.boundedWeightSeminorm_average_le`, with its cases
  `TorusEuler.HierarchyTwistedProfile.unweightedSeminorm_average_le` and
  `TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm_average_le`: the phase average does not
  increase the norm of a twisted profile. This is the first bound of (D.5).
* **lemma**
  `TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm_centered_phaseAdv_le_of_inactive`: if `C`
  vanishes for `t < t₀` and `γ ≤ 1` on `[t₀, T]`, then the norm `‖·‖_[n],γ` of
  `(C·κ) ∂ₛY - ⟨(C·κ) ∂ₛY⟩` is at most `2 * hierarchyQuadraticConstant (Fin 4) n ^ 2` times the
  norm of the coefficient, `‖C‖_[n],γ` and `‖Y‖_[n+1],γ`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.phaseAdv_apply_slice_fderiv`: on the slab the
  phase advection of the operators on twisted profiles is `(κ·Z)` times the phase derivative of
  the slice of `Y` at that time.

## Relations

The estimate for one product of functions of label and phase is
`TorusEuler.hierarchyFastAdvection_le` (`Euler.Torus.Hierarchy.SourceBounds`), and the passage of
the time weight through the product is `TorusEuler.hierarchy_fastAdvection_timeFactors`
(`Euler.Torus.Hierarchy.SourceAssembly`). The norms and the comparison of the two norms for a
profile that vanishes before `t₀`
(`TorusEuler.HierarchyTwistedProfile.unweightedSeminorm_le_amplitudeSeminorm_of_inactive`) are in
`Euler.Torus.Hierarchy.ActualNorms`. The weighted and unweighted statements are corollaries of
the statements for a general bounded weight.

The bound for the coefficient profile is proved in `Euler.Torus.Hierarchy.TwistedCoefficientNorms`.
The advection estimates are used for the terms of the sources in
`Euler.Torus.Hierarchy.PhysicalSourceTerms` and for the remainder in
`Euler.Torus.Hierarchy.SelectedDepthTail`; the bounds for the average are used in
`Euler.Torus.Hierarchy.SlowInteractionEstimates`. The modules of the folder `Terminal` on time
derivatives of the sources use the same statements for the auxiliary theorem.

## What stays open

The bound `D² λ^(3/2)` for the norm of the coefficient is not proved here; the statements keep
that norm as a factor. The label advection `(Z·d)Z'`, the first line of (5.39), is in
`Euler.Torus.Hierarchy.TwistedSlowSourceBounds`. The norms are supremum norms.
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3}

local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "MP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)

/-- The scaled fast covector in the mixed-coordinate estimate: the twisted profile whose value at
a point is the linear form `Z ↦ (Z·κ)/h`, for a wave vector profile `κ` and a phase width `h`.
In `(Z·κ) ∂ₛY = ((Z·κ)/h) (h ∂ₛY)` it is the coefficient that carries the cost `|κ|/h` of a phase
derivative. The estimates for the advection of a phase are stated with its norm, which is
bounded for a parent in `Euler.Torus.Hierarchy.TwistedCoefficientNorms`. -/
def scaledPhaseCoefficientProfile (h : ℝ) (κ : VP) :
    HierarchyTwistedProfile T k (Vec3 →L[ℝ] ℝ) :=
  map (h⁻¹ • innerSL ℝ) κ

/-- At a time `t` of `[0, T]` and a point `x = (a, s)`, the value of
`scaledPhaseCoefficientProfile h κ` is `h⁻¹` times the inner product with `κ(t, x)`. -/
theorem scaledPhaseCoefficientProfile_apply (h : ℝ) (κ : VP) {t : ℝ}
    (ht : t ∈ Icc 0 T) (x : Vec3 × ℝ) :
    (scaledPhaseCoefficientProfile h κ).val.val.val (t, x) =
      h⁻¹ • innerSL ℝ (κ.val.val.val (t, x)) := by
  have hx : (t, x) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  rw [scaledPhaseCoefficientProfile, map_val, HierarchyPeriodicProfile.map_val,
    HierarchySmoothProfile.map_apply _ _ hx]
  rfl

/-- The physical operator uses the fast derivative of the fixed-time label–phase slice. -/
theorem phaseAdv_apply_slice_fderiv (hT : 0 < T) (G M : MP) (κ Z Y : VP)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : Vec3 × ℝ) :
    ((twistedHierarchyOperators hT G M κ).phaseAdv Z Y).val.val.val (t, x) =
      ⟪κ.val.val.val (t, x), Z.val.val.val (t, x)⟫_ℝ •
        fderiv ℝ (fun y => Y.val.val.val (t, y)) x (0, 1) := by
  have hx : (t, x) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  change (HierarchySmoothProfile.advect hT (HierarchySmoothProfile.phaseDirections κ.val.val)
    Z.val.val Y.val.val).val (t, x) = _
  rw [HierarchySmoothProfile.advect_apply hT _ _ _ hx,
    HierarchySmoothProfile.phaseDirections_apply _ _ hx]
  have hY := ((HierarchySmoothProfile.smooth Y.val.val).differentiableOn (by simp)
    (t, x) hx).hasFDerivWithinAt
  let I := ContinuousLinearMap.inr ℝ ℝ (Vec3 × ℝ)
  have hi : HasFDerivAt (fun y : Vec3 × ℝ => (t, y)) I x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hslice : fderiv ℝ (fun y => Y.val.val.val (t, y)) x =
      (fderivWithin ℝ Y.val.val.val (hierarchyProfileSlab T) (t, x)).comp I :=
    (hY.comp_hasFDerivAt x hi (Filter.Eventually.of_forall fun _ => ⟨ht, mem_univ _⟩)).fderiv
  rw [hslice]
  change fderivWithin ℝ _ _ _ (0, 0, _) = _ • fderivWithin ℝ _ _ _ (0, 0, 1)
  rw [← map_smul]
  congr 1
  simp

private theorem finiteWordNorm_restrict_unweighted
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℓ h : ℝ) (n : ℕ) (hT : 0 < T)
    {A : Set ℝ} (hA : A ⊆ Icc 0 T) (f : HierarchyTwistedProfile T k E) :
    hierarchyFiniteWordNorm False (hierarchyMixedDirection ℓ h) n
      (weightedSlices A (fun _ => 1) f) ≤ unweightedSeminorm False ℓ h n hT f := by
  exact boundedWeightSeminorm_mono_time False ℓ h n hT hA
    (Subset.rfl : Icc (0 : ℝ) T ⊆ Icc 0 T) (fun _ => 1) (C := 1) (by simp) f

set_option maxHeartbeats 3000000 in
/-- A bounded time weight on fast advection can be carried by the
differentiated profile. The advector and covector use full-slab seminorms. In detail: let `κ`,
`Z`, `Y` be twisted profiles on `[0, T]`, `h ≠ 0`, `A` a set of times of `[0, T]` and `τ` a
function of time with `|τ t| ≤ B` on `A`. Then the norm of order `n` of `τ (Z·κ) ∂ₛY` over the
times of `A` is at most `hierarchyQuadraticConstant (Fin 4) n ^ 2` times the norm `‖·‖_[n]` over
`[0, T]` of the form `Z ↦ (Z·κ)/h`, the norm `‖Z‖_[n]` over `[0, T]`, and the norm of order
`n + 1` of `τ Y` over `A`. This is the second line of the estimate (5.39) of the paper for
profiles of the expansion, with the weight on the differentiated factor; the cases `τ = 1` and
`τ = 1/γ` follow. The proof applies `hierarchyFastAdvection_le` to the time slices and moves the
factor `τ t` onto the slice of `Y`. -/
theorem boundedWeightSeminorm_phaseAdv_le (ℓ h : ℝ) (hh : h ≠ 0) (n : ℕ)
    (hT : 0 < T) (G M : MP) (κ Z Y : VP)
    {A : Set ℝ} (hA : A ⊆ Icc 0 T) (τ : ℝ → ℝ) {B : ℝ}
    (hτ : ∀ t ∈ A, ‖τ t‖ ≤ B) :
    boundedWeightSeminorm False ℓ h n hT hA τ hτ
        ((twistedHierarchyOperators hT G M κ).phaseAdv Z Y) ≤
      hierarchyQuadraticConstant (Fin 4) n ^ 2 *
        unweightedSeminorm False ℓ h n hT (scaledPhaseCoefficientProfile h κ) *
        unweightedSeminorm False ℓ h n hT Z *
        boundedWeightSeminorm False ℓ h (n + 1) hT hA τ hτ Y := by
  let D := hierarchyMixedDirection ℓ h
  let F := scaledPhaseCoefficientProfile h κ
  let κa : A → (Vec3 × ℝ) → Vec3 := fun t x => κ.val.val.val (t, x)
  let Za : A → (Vec3 × ℝ) → Vec3 := weightedSlices A (fun _ => 1) Z
  let Ya : A → (Vec3 × ℝ) → Vec3 := fun t x => Y.val.val.val (t, x)
  let Yτ : A → (Vec3 × ℝ) → Vec3 := weightedSlices A τ Y
  have h₁ : ∀ t ∈ A, ‖(1 : ℝ)‖ ≤ 1 := by simp
  have hκa (t : A) : ContDiff ℝ ∞ (κa t) :=
    HierarchySmoothProfile.contDiff_labelPhase_slice κ.val.val (hA t.property)
  have hYa (t : A) : ContDiff ℝ ∞ (Ya t) :=
    HierarchySmoothProfile.contDiff_labelPhase_slice Y.val.val (hA t.property)
  have hZa (t : A) (x : Vec3 × ℝ) : Za t x = Z.val.val.val (t, x) := one_smul ℝ _
  -- the scaled coefficient of the general estimate is the time slice of the coefficient profile
  have hF : hierarchyScaledPhaseCoefficient h κa = weightedSlices A (fun _ => 1) F := by
    funext t x
    change h⁻¹ • innerSL ℝ (κ.val.val.val (t, x)) = (1 : ℝ) • F.val.val.val (t, x)
    rw [one_smul, scaledPhaseCoefficientProfile_apply h κ (hA t.property)]
  have hFb (w : List (Fin 4)) (_ : w ∈ hierarchyAdmissibleWords (Fin 4) n) :
      BddAbove (hierarchyJetValues False D w (hierarchyScaledPhaseCoefficient h κa)) := by
    rw [hF]
    exact hierarchyTwistedMixedWord_bddAbove_weighted hT ℓ h False w F hA (fun _ => 1) h₁
  have hZb (w : List (Fin 4)) (_ : w ∈ hierarchyAdmissibleWords (Fin 4) n) :
      BddAbove (hierarchyJetValues False D w Za) :=
    hierarchyTwistedMixedWord_bddAbove_weighted hT ℓ h False w Z hA (fun _ => 1) h₁
  have hYb (w : List (Fin 4)) (_ : w ∈ hierarchyAdmissibleWords (Fin 4) (n + 1)) :
      BddAbove (hierarchyJetValues False D w Yτ) :=
    hierarchyTwistedMixedWord_bddAbove_weighted hT ℓ h False w Y hA τ hτ
  have hFle : hierarchyFiniteWordNorm False D n (hierarchyScaledPhaseCoefficient h κa) ≤
      unweightedSeminorm False ℓ h n hT F := by
    rw [hF]
    exact finiteWordNorm_restrict_unweighted ℓ h n hT hA F
  have hFfreq : hierarchyFiniteWordNorm False D n (hierarchyScaledPhaseCoefficient h κa) ≤
      unweightedSeminorm False ℓ h n hT F * (1 : ℝ) ^ (3 / 2 : ℝ) := by
    simpa only [Real.one_rpow, mul_one] using hFle
  -- the general estimate, applied to the slices of `κ`, `Z` and the weighted slices of `Y`
  have hraw := hierarchyFastAdvection_le ℓ h hh n
    hκa (weightedSlices_smooth hA (fun _ => 1) Z) (weightedSlices_smooth hA τ Y)
    hFb hZb hYb hFfreq
  rw [Real.one_rpow, mul_one] at hraw
  -- the time weight passes from the slice of `Y` to the product
  have hweights := hierarchy_fastAdvection_timeFactors (fun _ : A => 1) (fun t => τ t)
    κa Za Ya (fun t => (hYa t).differentiable (by simp))
  simp only [one_smul, one_mul] at hweights
  change (fun (t : A) x => ⟪κa t x, Za t x⟫_ℝ • fderiv ℝ (Yτ t) x (0, 1)) =
    (fun (t : A) x => τ t • (⟪κa t x, Za t x⟫_ℝ • fderiv ℝ (Ya t) x (0, 1))) at hweights
  change hierarchyFiniteWordNorm False D n
    (fun t x => ⟪κa t x, Za t x⟫_ℝ • fderiv ℝ (Yτ t) x (0, 1)) ≤ _ at hraw
  have heq : weightedSlices A τ ((twistedHierarchyOperators hT G M κ).phaseAdv Z Y) =
      fun (t : A) x => τ t • (⟪κa t x, Za t x⟫_ℝ • fderiv ℝ (Ya t) x (0, 1)) := by
    funext t x
    change τ t • ((twistedHierarchyOperators hT G M κ).phaseAdv Z Y).val.val.val (t, x) = _
    rw [phaseAdv_apply_slice_fderiv hT G M κ Z Y (hA t.property), hZa]
  rw [hweights, ← heq] at hraw
  change hierarchyFiniteWordNorm False D n
    (weightedSlices A τ ((twistedHierarchyOperators hT G M κ).phaseAdv Z Y)) ≤ _
  refine hraw.trans ?_
  -- the norms of the coefficient and of `Z` over `A` are at most their norms over the slab
  have hYnonneg : 0 ≤ hierarchyFiniteWordNorm False D (n + 1) Yτ :=
    apply_nonneg (boundedWeightSeminorm False ℓ h (n + 1) hT hA τ hτ) Y
  apply mul_le_mul_of_nonneg_right _ hYnonneg
  apply mul_le_mul_of_nonneg_left (finiteWordNorm_restrict_unweighted ℓ h n hT hA Z)
  exact mul_nonneg (sq_nonneg _) (apply_nonneg _ _)

/-- The full-time fast advection estimate for the actual profiles: for twisted profiles `κ`,
`Z`, `Y` and `h ≠ 0`, the norm `‖(Z·κ) ∂ₛY‖_[n]` over `[0, T]` is at most
`hierarchyQuadraticConstant (Fin 4) n ^ 2` times the norm `‖·‖_[n]` of the form `Z ↦ (Z·κ)/h`, the
norm `‖Z‖_[n]` and the norm `‖Y‖_[n+1]`. It is `boundedWeightSeminorm_phaseAdv_le` with the weight
one, and it is used for the products of the remainder. -/
theorem unweightedSeminorm_phaseAdv_le (ℓ h : ℝ) (hh : h ≠ 0) (n : ℕ)
    (hT : 0 < T) (G M : MP) (κ Z Y : VP) :
    unweightedSeminorm False ℓ h n hT ((twistedHierarchyOperators hT G M κ).phaseAdv Z Y) ≤
      hierarchyQuadraticConstant (Fin 4) n ^ 2 *
        unweightedSeminorm False ℓ h n hT (scaledPhaseCoefficientProfile h κ) *
        unweightedSeminorm False ℓ h n hT Z * unweightedSeminorm False ℓ h (n + 1) hT Y :=
  boundedWeightSeminorm_phaseAdv_le ℓ h hh n hT G M κ Z Y
    (Subset.rfl : Icc (0 : ℝ) T ⊆ Icc 0 T) (fun _ => 1) (B := 1) (by simp)

/-- The actual weighted fast source bound, used in particular for the supplementary
interaction between a mean advector and a weighted oscillation. In detail: for twisted profiles
`κ`, `Z`, `Y`, `h ≠ 0`, `0 ≤ t₀ ≤ T` and a weight `γ` that is continuous and positive on
`[t₀, T]`, the norm `‖(Z·κ) ∂ₛY‖_[n],γ` is at most `hierarchyQuadraticConstant (Fin 4) n ^ 2` times
the norm `‖·‖_[n]` of the form `Z ↦ (Z·κ)/h`, the norm `‖Z‖_[n]` over `[0, T]` and the norm
`‖Y‖_[n+1],γ`. With `Z` a mean `B_i` this bounds the terms `(B_i·κ) ∂ₛY_j` of the supplementary
source (5.28). It is `boundedWeightSeminorm_phaseAdv_le` with the weight `1/γ` on `[t₀, T]`. -/
theorem amplitudeSeminorm_phaseAdv_le (ℓ h : ℝ) (hh : h ≠ 0) (n : ℕ)
    (hT : 0 < T) (G M : MP) (κ Z Y : VP) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T)
    (γ : ℝ → ℝ) (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t) :
    amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos
        ((twistedHierarchyOperators hT G M κ).phaseAdv Z Y) ≤
      hierarchyQuadraticConstant (Fin 4) n ^ 2 *
        unweightedSeminorm False ℓ h n hT (scaledPhaseCoefficientProfile h κ) *
        unweightedSeminorm False ℓ h n hT Z *
        amplitudeSeminorm False ℓ h (n + 1) hT ht₀ htT γ hγ hpos Y :=
  boundedWeightSeminorm_phaseAdv_le ℓ h hh n hT G M κ Z Y
    (Icc_subset_Icc_left ht₀) (fun t => (γ t)⁻¹)
    (inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr htT) hγ hpos).choose_spec


private def meanOfPhaseTranslations (f : (Vec3 × ℝ) → Vec3) (x : Vec3 × ℝ) : Vec3 :=
  phaseMean (fun r => f (x + (0, r)))

private theorem phaseDirectionalDerivative_meanOfPhaseTranslations
    {f : (Vec3 × ℝ) → Vec3} (hf : ContDiff ℝ ∞ f) (d : Vec3 × ℝ) :
    phaseDirectionalDerivative (fun _ => d) (meanOfPhaseTranslations f) =
      meanOfPhaseTranslations (phaseDirectionalDerivative (fun _ => d) f) := by
  let F (x : Vec3 × ℝ) (r : ℝ) := f (x + (0, r))
  have hF : ContDiff ℝ ∞ (Function.uncurry F) :=
    hf.comp (contDiff_fst.add (contDiff_const.prodMk contDiff_snd))
  funext x
  have hD : fderiv ℝ (meanOfPhaseTranslations f) x =
      phaseMean (fun r => fderiv ℝ f (x + (0, r))) := by
    change fderiv ℝ (fun y => phaseMean (F y)) x = _
    rw [fderiv_phaseMean_eq_phaseMean_fderiv hF]
    simp only [F, fderiv_comp_add_right]
  let A : ((Vec3 × ℝ) →L[ℝ] Vec3) →L[ℝ] Vec3 :=
    ContinuousLinearMap.apply ℝ Vec3 d
  have hc : Continuous (fun r : ℝ => fderiv ℝ f (x + (0, r))) :=
    (hf.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_const.prodMk continuous_id))
  change fderiv ℝ (meanOfPhaseTranslations f) x d =
    phaseMean (fun r => fderiv ℝ f (x + (0, r)) d)
  rw [hD]
  exact (A.intervalIntegral_comp_comm (hc.intervalIntegrable 0 1)).symm

private theorem phaseOperatorWord_meanOfPhaseTranslations
    {ι : Type*} (d : ι → Vec3 × ℝ) (w : List ι) {f : (Vec3 × ℝ) → Vec3}
    (hf : ContDiff ℝ ∞ f) :
    phaseOperatorWord (fun i _ => d i) w (meanOfPhaseTranslations f) =
      meanOfPhaseTranslations (phaseOperatorWord (fun i _ => d i) w f) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [phaseOperatorWord, ih]
    exact phaseDirectionalDerivative_meanOfPhaseTranslations
      (contDiff_phaseOperatorWord (fun _ => contDiff_const) hf w) (d i)

private theorem weightedSlices_average_eq_meanOfPhaseTranslations (hT : 0 < T)
    (G M : MP) (κ f : VP) {A : Set ℝ} (hA : A ⊆ Icc 0 T) (τ : ℝ → ℝ) (t : A) :
    weightedSlices A τ ((twistedHierarchyOperators hT G M κ).average f) t =
      meanOfPhaseTranslations (weightedSlices A τ f t) := by
  funext ⟨a, s⟩
  have hx : (t.val, a, s) ∈ hierarchyProfileSlab T := ⟨hA t.property, mem_univ _⟩
  change τ t • (HierarchySmoothProfile.profilePhaseAverage hT f.val.val).val (t, a, s) =
    phaseMean (fun r => τ t • f.val.val.val (t, (a, s) + (0, r)))
  rw [HierarchySmoothProfile.profilePhaseAverage_apply hT f.val.val hx, ← phaseMean_const_smul]
  let q (r : ℝ) := τ t • f.val.val.val (t, a, r)
  have hper : Function.Periodic q 1 := by
    intro r
    exact congrArg (τ t • ·) (HierarchyPeriodicProfile.phasePeriodic f.val t a r)
  have heq : (fun r : ℝ => τ t • f.val.val.val (t, (a, s) + (0, r))) =
      fun r => q (r + s) := by
    funext r
    change τ t • f.val.val.val (t, a + 0, s + r) =
      τ t • f.val.val.val (t, a, r + s)
    rw [add_zero, add_comm s r]
  rw [heq]
  change phaseMean q = phaseMean (fun r => q (r + s))
  unfold phaseMean
  rw [intervalIntegral.integral_comp_add_right]
  simpa only [zero_add, add_comm (1 : ℝ) s] using (hper.intervalIntegral_add_eq s 0).symm

set_option maxHeartbeats 3000000 in
/-- Phase averaging is contractive on the finite supremum seminorm, with
any bounded time-only weight on the chosen slab. In detail: for a twisted profile `f`, a set `A`
of times of `[0, T]` and a function `τ` of time that is bounded on `A`, the norm of order `n` of
`τ ⟨f⟩` over `A` is at most that of `τ f`, where `⟨f⟩` is the phase average. This is the first
bound of (D.5) of the paper; the sources of the mean equations and the centered sources of the
transverse equations are estimated with it. The proof writes the average as the mean of the
translates of `f` in the phase, commutes it with the derivatives in label and phase, and bounds
a mean by a supremum. -/
theorem boundedWeightSeminorm_average_le (ℓ h : ℝ) (n : ℕ) (hT : 0 < T)
    (G M : MP) (κ f : VP) {A : Set ℝ} (hA : A ⊆ Icc 0 T) (τ : ℝ → ℝ) {B : ℝ}
    (hτ : ∀ t ∈ A, ‖τ t‖ ≤ B) :
    boundedWeightSeminorm False ℓ h n hT hA τ hτ
      ((twistedHierarchyOperators hT G M κ).average f) ≤
      boundedWeightSeminorm False ℓ h n hT hA τ hτ f := by
  let D := hierarchyMixedDirection ℓ h
  let F := weightedSlices A τ f
  let Fbar := weightedSlices A τ ((twistedHierarchyOperators hT G M κ).average f)
  change hierarchyFiniteWordNorm False D n Fbar ≤ hierarchyFiniteWordNorm False D n F
  unfold hierarchyFiniteWordNorm
  refine Finset.sum_le_sum fun w _ => ?_
  have hb := hierarchyTwistedMixedWord_bddAbove_weighted hT ℓ h False w f hA τ hτ
  refine csSup_le (s := hierarchyJetValues False D w Fbar) ⟨0, Or.inl rfl⟩ ?_
  rintro r (rfl | ⟨t, x, rfl⟩ | ⟨hfalse, _⟩)
  · exact le_csSup hb (Or.inl rfl)
  · have hword : phaseOperatorWord D w (Fbar t) =
        meanOfPhaseTranslations (phaseOperatorWord D w (F t)) := by
      change phaseOperatorWord D w
        (weightedSlices A τ ((twistedHierarchyOperators hT G M κ).average f) t) = _
      rw [weightedSlices_average_eq_meanOfPhaseTranslations hT G M κ f hA τ t]
      exact phaseOperatorWord_meanOfPhaseTranslations (fun i => D i 0) w
        (weightedSlices_smooth hA τ f t)
    rw [hword]
    refine norm_phaseMean_le fun s _ => ?_
    exact le_csSup hb (Or.inr (Or.inl ⟨t, x + (0, s), rfl⟩))
  · exact hfalse.elim

/-- Unweighted finite supremum seminorms decrease under phase averaging. -/
theorem unweightedSeminorm_average_le (ℓ h : ℝ) (n : ℕ) (hT : 0 < T)
    (G M : MP) (κ f : VP) :
    unweightedSeminorm False ℓ h n hT ((twistedHierarchyOperators hT G M κ).average f) ≤
      unweightedSeminorm False ℓ h n hT f :=
  boundedWeightSeminorm_average_le ℓ h n hT G M κ f
    (Subset.rfl : Icc (0 : ℝ) T ⊆ Icc 0 T) (fun _ => 1) (B := 1) (by simp)

/-- The amplitude-weighted finite supremum seminorm decreases under phase averaging. -/
theorem amplitudeSeminorm_average_le (ℓ h : ℝ) (n : ℕ) (hT : 0 < T)
    (G M : MP) (κ f : VP) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T)
    (γ : ℝ → ℝ) (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t) :
    amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos
        ((twistedHierarchyOperators hT G M κ).average f) ≤
      amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos f :=
  boundedWeightSeminorm_average_le ℓ h n hT G M κ f (Icc_subset_Icc_left ht₀)
    (fun t => (γ t)⁻¹)
    (inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr htT) hγ hpos).choose_spec

/-- The centered fast completion product has the two amplitude-weighted
factors in the oscillatory source recurrence. In detail: let `κ`, `C`, `Y` be twisted profiles,
`h ≠ 0`, `0 ≤ t₀ ≤ T`, and let `γ` be continuous on `[t₀, T]` with `0 < γ ≤ 1` there. If `C`
vanishes at all times `t < t₀`, then the norm `‖·‖_[n],γ` of `F - ⟨F⟩`, `F = (C·κ) ∂ₛY`, is at most
`2 * hierarchyQuadraticConstant (Fin 4) n ^ 2` times the norm `‖·‖_[n]` of the form
`Z ↦ (Z·κ)/h`, the norm `‖C‖_[n],γ` and the norm `‖Y‖_[n+1],γ`. With `C` a divergence correction
`C_{i-1}` this bounds the terms `(C_{i-1}·κ) ∂ₛY_j` of the transverse source, which are the ones
with the smallest gain in the paper's count of powers of `λ`. The proof bounds `F` by
`amplitudeSeminorm_phaseAdv_le`, replaces the norm of `C` over the slab by its weighted norm,
which is larger because `C` vanishes before `t₀` and `γ ≤ 1`, and bounds the average by
`amplitudeSeminorm_average_le`. -/
theorem amplitudeSeminorm_centered_phaseAdv_le_of_inactive
    (ℓ h : ℝ) (hh : h ≠ 0) (n : ℕ) (hT : 0 < T) (G M : MP) (κ C Y : VP)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hγle : ∀ t ∈ Icc t₀ T, γ t ≤ 1)
    (hzero : ∀ t ∈ Icc 0 T, t < t₀ → ∀ x : Vec3 × ℝ, C.val.val.val (t, x) = 0) :
    let A := twistedHierarchyOperators hT G M κ
    let F := A.phaseAdv C Y
    amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos (F - A.average F) ≤
      (2 * hierarchyQuadraticConstant (Fin 4) n ^ 2) *
        unweightedSeminorm False ℓ h n hT (scaledPhaseCoefficientProfile h κ) *
        amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos C *
        amplitudeSeminorm False ℓ h (n + 1) hT ht₀ htT γ hγ hpos Y := by
  let A := twistedHierarchyOperators hT G M κ
  let F := A.phaseAdv C Y
  let N := amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos (k := k) (E := Vec3)
  let N₁ := amplitudeSeminorm False ℓ h (n + 1) hT ht₀ htT γ hγ hpos (k := k) (E := Vec3)
  let NF := unweightedSeminorm False ℓ h n hT (scaledPhaseCoefficientProfile h κ)
  let K := hierarchyQuadraticConstant (Fin 4) n ^ 2
  have hc := unweightedSeminorm_le_amplitudeSeminorm_of_inactive False ℓ h n hT
    ht₀ htT γ hγ hpos hγle C hzero
  have hF : N F ≤ K * NF * N C * N₁ Y := by
    refine (amplitudeSeminorm_phaseAdv_le ℓ h hh n hT G M κ C Y ht₀ htT γ hγ hpos).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc (mul_nonneg (sq_nonneg _) (apply_nonneg _ _)))
      (apply_nonneg _ _)
  have ha : N (A.average F) ≤ N F :=
    amplitudeSeminorm_average_le ℓ h n hT G M κ F ht₀ htT γ hγ hpos
  change N (F - A.average F) ≤ 2 * K * NF * N C * N₁ Y
  calc
    _ ≤ N F + N (A.average F) := map_sub_le_add N _ _
    _ ≤ (K * NF * N C * N₁ Y) + (K * NF * N C * N₁ Y) := add_le_add hF (ha.trans hF)
    _ = _ := by ring

end

end TorusEuler.HierarchyTwistedProfile
