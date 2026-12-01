/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveStageProfileFlowBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.PhysicalVelocityBounds
public import Euler.Torus.Hierarchy.StageCoefficientCaps

/-!
# The velocity of a step pulled back to labels: the input of the flow lemma (Lemma 5.10)

The flow of the new stage is controlled by `c = (D_aX)⁻¹ (W + v∘X)`, the added velocity in the
labels of the parent. From the level bounds,
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.pulledBackProfileJetBounds_of_actualLevels`
bounds the oscillating part of `c` by `B D^(6r+8) λ^(-5/4)` through two scaled derivatives and its
phase average by `B D^(6r+8) λ^(-5/2)` through one. The stage satisfies
`TorusEuler.InductiveEulerStage.StageCoefficientCaps`, `D^r` is the loss of the level bounds, `W`
the profile of the expansion, `v` the tail of a cutoff with `K ε_Λ ≤ λ₊^(-5)`, and `B` is
`TorusEuler.profileFlowJetConstant`. `Euler.Torus.Induction.MeasuredStageReadout` uses it.

## Motivation

The new stage of a step must again have a flow whose Jacobian and inverse Jacobian are bounded by
its frequency, as (T2) of Theorem 7.1 asks. Lemma 5.10 of the paper (Section 5.6) gives this for
the flow of `V + v`, where `V = U + W` is the approximate solution and `v` is a small divergence
free field. Its proof starts from bounds on the field `c = (D_aX)⁻¹ (W + v∘X)`, the added velocity
pulled back to the labels of the parent. Do these bounds hold for the expansion over a stage and
for the tail `v = S_Λ V - V` of the frequency cutoff, with a constant fixed before the schedule?
This module proves that they do.

## The idea

Split the profile `W(t, a, s)` of the expansion into its average over the phase `s` and its
oscillating part. The inverse Jacobian `(D_aX)⁻¹` does not depend on the phase, so `c` splits in
the same way: its oscillating part is `(D_aX)⁻¹` applied to the oscillating part of `W`, and its
phase average is `(D_aX)⁻¹` applied to the average of `W` plus the pulled-back tail. The level
bounds of Theorem 5.6 give the oscillating part of `W` the size `λ^(-5/4)` through two derivatives
and the average the size `λ^(-5/2)` through one derivative, in the norms of (D.1) with the label
radius `ℓ` and the phase width `h`. The oscillating part vanishes before the activation time, so
its norm with the weight `γ ≤ 1`, taken from the activation time on, bounds its norm on the whole
slab. In these norms the inverse Jacobian has size `D`, because each label derivative costs at
most `D⁷` and `ℓ D⁷ ≤ 1`. The product rule then gives the two bounds for the oscillating part and
for the average of `c`, with one more power of `D`.

The tail of the cutoff is at most the fifth inverse power of the next frequency in `C²`, which is
below `λ^(-5/2)`. Pulled back and differentiated once it costs a factor of at most `(1 + C₁) D⁸`,
and it enters the average only. So the bounds hold for the pullback of the actual corrected
velocity and of the cutoff tail, with the exponent `6r + 8` of `D`, where `Dʳ` is the loss of the
recurrence between the levels.

## Main results

The last two theorems are in the namespace `TorusEuler.HierarchyTwistedProfile`.

* **definition** `TorusEuler.profileFlowJetPower` and `TorusEuler.profileFlowJetConstant`: the
  exponent `6r + 8` of `D`, and the constant: the sum of the costs of the oscillating part and of
  the average, each a product of a coefficient constant, the number of levels and the level
  constant, plus `1 + C₁` for the tail.
* **all** `TorusEuler.HierarchyTwistedProfile.inverseCoframe_unweighted_le_of_parent`: for
  every velocity with a flow and coefficient profiles on a slab, if `D ≥ 1`, `ℓ D⁷ ≤ 1` and the
  label derivatives of the inverse Jacobian satisfy `|DʲG| ≤ C_j D^(7j+1)`, then the inverse
  Jacobian has norm at most a constant of the order `m` times `D` in the unweighted norm of the
  order `m`.
* **all** `PhysicalApproximationData.uncutPullbackProfileJetBounds_of_actualLevels`: for every
  expansion of depth at least one over such a velocity, whose leading wave vanishes before `t₀`
  and outside a closed set, under that bound for the inverse Jacobian and the level bounds
  through the order two with the loss `Dʳ`, the oscillating part of the pullback of the profile
  has all scaled derivatives through the order two at most `Aosc D^(2r+1) λ^(-5/4)`, and its
  average has all scaled derivatives through the order one at most `Amean D^(6r+1) λ^(-5/2)`, at
  every time of the slab.
* **family** `PhysicalApproximationData.pulledBackProfileJetBounds_of_actualLevels`: for every
  stage on a slab with the coefficient bounds of
  `TorusEuler.InductiveEulerStage.StageCoefficientCaps`, every expansion of depth at least two and
  every frequency cutoff of it with the bounds (5.56) and a tail at most `λ₊^(-5)`, the pullback of
  the profile plus the tail satisfies the bounds
  `TorusEuler.TruncatedChildStage.PulledBackProfileJetBounds` with the constant
  `profileFlowJetConstant` and the exponent `profileFlowJetPower`.

## Relations

The module uses the level bounds through
`PhysicalApproximationData.velocityProfileSums_of_actualLevels`
(`Euler.Torus.Hierarchy.PhysicalVelocityBounds`), the norms of
`Euler.Torus.Hierarchy.ActualNorms`, the coefficient bounds
`TorusEuler.InductiveEulerStage.StageCoefficientCaps` (`Euler.Torus.Hierarchy.StageCoefficientCaps`)
and, for the tail, `TorusEuler.TruncatedChildStage.PulledBackProfileJetBounds.of_uncut`
(`Euler.Torus.Induction.PhysicalWaveStageClosure`).

`TorusEuler.SelectedPhysicalStageSeed.exists_scheduledPhysicalStage_of_levels`
(`Euler.Torus.Induction.MeasuredStageReadout`) uses the last theorem for the field `jets` of a
scheduled stage, and `TorusEuler.TruncatedChildStage.exists_childFlow_of_profile_jet_bounds`
turns these bounds into the flow of the new stage with the bound of Lemma 5.10. The bounds without
the tail are also used by the paper-facing form of Lemma 5.10 in `Euler.Torus.Paper.FlowBounds`.

## What stays open

The level bounds and the bounds on the coefficients are hypotheses; they are proved in
`Euler.Torus.Induction.ProfileBounds` and `Euler.Torus.Hierarchy.StageCoefficientCaps`. The module
does not construct the flow: the Gronwall argument of Lemma 5.10 in scaled variables is in
`Euler.Torus.Hierarchy.ChildFlow`. Only the two orders that this argument uses are bounded.
-/

@[expose] public section

open ContinuousLinearMap MeasureTheory Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

/-- The absolute exponent for both flow jet bounds: `6 r + 8`, where `Dʳ` is the loss of the
recurrence between the levels. The oscillating part needs `2 r + 1`, the average `6 r + 1` and
the tail of the cutoff `8`; this exponent covers the three. It is the exponent `jetPower` of a
scheduled stage. -/
def profileFlowJetPower (lossPower : ℕ) : ℕ := 6 * lossPower + 8

/-- The fixed-order cost of multiplying by the coframe and taking scaled jets. -/
def profileFlowCoframeCost (C : ℕ → ℝ) (m : ℕ) : ℝ :=
  (4 : ℝ) ^ m * hierarchyQuadraticConstant (Fin 4) m *
    InductiveEulerStage.stageCoefficientOrderConstant C m

/-- The fixed cost of the uncut oscillatory pullback. -/
def profileFlowOscillationCost (C : ℕ → ℝ) (depth : ℕ) (levelConstant : ℝ) : ℝ :=
  profileFlowCoframeCost C 2 * (2 * ((Finset.Icc 1 depth).card : ℝ) * levelConstant)

/-- The fixed cost of the uncut mean pullback. -/
def profileFlowMeanCost (C : ℕ → ℝ) (depth : ℕ) (levelConstant : ℝ) : ℝ :=
  profileFlowCoframeCost C 1 * (((Finset.Icc 1 depth).card : ℝ) * levelConstant)

/-- The common coefficient for the two uncut profiles and the cutoff tail: the cost of the
oscillating part, plus the cost of the average, plus `1 + C 1` for the tail. It depends on the
constants `C` of the coefficients of a stage, on the depth and on the constant of the level
bounds, and not on the stage. The step entry of the table of costs is at least one plus forty
times this constant, which is the hypothesis `1 + 40 B ≤ Γ` of the flow lemma. -/
def profileFlowJetConstant (C : ℕ → ℝ) (depth : ℕ) (levelConstant : ℝ) : ℝ :=
  profileFlowOscillationCost C depth levelConstant +
    profileFlowMeanCost C depth levelConstant + (1 + C 1)

private theorem profileFlowCoframeCost_nonneg (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j) (m : ℕ) :
    0 ≤ profileFlowCoframeCost C m := by
  have hQ : 0 ≤ hierarchyQuadraticConstant (Fin 4) m := by unfold hierarchyQuadraticConstant; positivity
  have hJ := InductiveEulerStage.stageCoefficientOrderConstant_nonneg C hC m
  unfold profileFlowCoframeCost
  positivity

/-- The finite flow prefactor is positive for a nonnegative level budget. -/
theorem one_le_profileFlowJetConstant (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j) (depth : ℕ)
    {levelConstant : ℝ} (hLevelC : 0 ≤ levelConstant) :
    1 ≤ profileFlowJetConstant C depth levelConstant := by
  have hOsc := profileFlowCoframeCost_nonneg C hC 2
  have hMean := profileFlowCoframeCost_nonneg C hC 1
  have h₁ := hC 1
  unfold profileFlowJetConstant profileFlowOscillationCost profileFlowMeanCost
  exact (le_add_of_nonneg_right h₁).trans
    (le_add_of_nonneg_left (add_nonneg (mul_nonneg hOsc (by positivity)) (mul_nonneg hMean (by positivity))))

namespace HierarchyTwistedProfile

variable {T : ℝ} {k : Vec3}

local notation "I" => Icc (0 : ℝ) T
local notation "VP" => HierarchyTwistedProfile T k Vec3
local notation "MP" => HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3)

private theorem inverseCoframe_mul_unweighted_le (hT : 0 < T) (ℓ h : ℝ) (m : ℕ)
    (G : MP) (f : VP) :
    unweightedSeminorm False ℓ h m hT (applyField G f) ≤
      hierarchyQuadraticConstant (Fin 4) m * unweightedSeminorm False ℓ h m hT G *
        unweightedSeminorm False ℓ h m hT f := by
  let B : (Vec3 →L[ℝ] Vec3) →L[ℝ] Vec3 →L[ℝ] Vec3 := (ContinuousLinearMap.apply ℝ Vec3).flip
  have hB : ‖B‖ ≤ 1 := by
    simp only [B, opNorm_flip, ContinuousLinearMap.apply]
    refine opNorm_le_bound _ zero_le_one fun u => ?_
    simp only [ContinuousLinearMap.coe_id', id, one_mul]
    rfl
  let UG := unweightedSeminorm False ℓ h m hT G
  let Uf := unweightedSeminorm False ℓ h m hT f
  calc
    _ ≤ (hierarchyAdmissibleWords (Fin 4) m).card * (2 : ℝ) ^ m * (2 * ‖B‖ * UG * Uf) :=
      boundedWeightSeminorm_bilinear_le B False ℓ h m hT (Subset.rfl : I ⊆ I)
        (fun _ => 1) (fun _ => 1) (fun _ => 1) (Cf := 1) (Cg := 1) (Cfg := 1)
        (by simp) (by simp) (by simp) (by simp) G f (applyField G f) (by
          intro t ht x
          have hx : (t,x) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ x⟩
          rw [applyField_val, HierarchyPeriodicProfile.applyField_val,
            HierarchySmoothProfile.applyField_eval _ _ hx]
          rfl)
    _ ≤ _ := by
      have hUG : 0 ≤ UG := apply_nonneg _ _
      have hUf : 0 ≤ Uf := apply_nonneg _ _
      calc
        _ ≤ (hierarchyAdmissibleWords (Fin 4) m).card * (2 : ℝ) ^ m * (2 * 1 * UG * Uf) := by gcongr
        _ = _ := by dsimp only [UG, Uf, hierarchyQuadraticConstant]; ring

/-- The actual inverse parent coframe has the finite label norm given
by its raw derivative bounds and the small envelope radius.

Statement: let `d` be the coefficient profiles of a velocity `U` with flow `X` on `[0, T]`, and
let `G(t, a)` be the Jacobian of the inverse flow map at the position of the label `a`. Assume
`ℓ ≥ 0`, `D ≥ 1`, `ℓ D⁷ ≤ 1`, that `G(t, ·)` is smooth, and that
`‖DʲG(t, a)‖ ≤ C j * D ^ (7 * j + 1)` for all `j`, with `C j ≥ 0`. Then the profile of `G` has
unweighted norm of the order `m` at most `stageCoefficientOrderConstant C m * D`, for every `m`
and every phase width `h`.

This is the bound (5.8) of Proposition 5.1 of the paper for the coefficient `(D_aX)⁻¹`, with the
power one of `D` and no dependence on the order. The bounds on the pulled-back profile use it for
the factor `(D_aX)⁻¹`. The proof scales each label derivative by `ℓ`: the factor `ℓʲ D^(7j)` is
at most one. -/
theorem inverseCoframe_unweighted_le_of_parent
    {U : Velocity} {X : ℝ → Velocity} {hT : 0 < T} (d : ParentGeometry hT U X k)
    {D ℓ h : ℝ} {C : ℕ → ℝ} (hℓ : 0 ≤ ℓ) (hD : 1 ≤ D)
    (hscale : ℓ * D ^ (7 : ℕ) ≤ 1) (hC : ∀ j, 0 ≤ C j) (m : ℕ)
    (hSmooth : ∀ t ∈ I, ContDiff ℝ ∞ (fun x => fderiv ℝ (X t 0) (X 0 t x)))
    (hJets : ∀ j, ∀ t ∈ I, ∀ x : Vec3,
      ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ (X t 0) (X 0 t y)) x‖ ≤ C j * D ^ (7 * j + 1)) :
    unweightedSeminorm False ℓ h m hT d.inverse ≤
      InductiveEulerStage.stageCoefficientOrderConstant C m * D := by
  let G (t : I) (x : Vec3) := fderiv ℝ (X t 0) (X 0 t x)
  have hRaw (t : I) (j : ℕ) (_hj : j ≤ m) (x : Vec3) :
      ‖iteratedFDeriv ℝ j (G t) x‖ ≤ C j * D * D ^ (7 * j) := by
    refine (hJets j t t.property x).trans_eq ?_
    rw [pow_add, pow_one]
    ring
  have hCoef := HierarchyRelayCoefficientJets.of_parent_power_bound (h := h) (q := 7)
    hℓ (zero_le_one.trans hD) (zero_le_one.trans hD) hscale
    (fun (t : I) => hSmooth t t.property) (fun j _ => hC j) hRaw
  refine (unweightedSeminorm_le_of_labelCoefficientJets hT ℓ h m d.inverse G
    (fun t x => d.inverse_value (t,x) ⟨t.property, mem_univ x⟩) hCoef).trans_eq ?_
  unfold InductiveEulerStage.stageCoefficientOrderConstant
  ring

end HierarchyTwistedProfile

namespace HierarchyTwistedProfile.PhysicalApproximationData

section PhaseSplit

variable {T : ℝ} {k : Vec3} {U : Velocity} {X : ℝ → Velocity} {p : Pressure}
  {hT : 0 < T} {d : ParentGeometry hT U X k} {P : ℕ}

local notation "VP" => HierarchyTwistedProfile T k Vec3

set_option maxHeartbeats 1800000 in
private theorem phaseMean_phaseOscillation_pullback_zero (b : PhysicalApproximationData d p P)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    let pv := b.profiles.velocity P
    let g := fun r => ChildFlow.pullbackField X b.profileVelocity 0 t (a,r)
    phaseMean g = (applyField d.inverse (b.operators.average pv)).val.val.val (t,a,s) ∧
      phaseOscillation g s =
        (applyField d.inverse (pv - b.operators.average pv)).val.val.val (t,a,s) := by
  intro pv g
  let G := fderiv ℝ (X t 0) (X 0 t a)
  have hx (r : ℝ) : (t,a,r) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  have hG (r : ℝ) : d.inverse.val.val.val (t,a,r) = G := d.inverse_value _ (hx r)
  have hApp (q : VP) (r : ℝ) :
      (applyField d.inverse q).val.val.val (t,a,r) = G (q.val.val.val (t,a,r)) := by
    rw [applyField_val, HierarchyPeriodicProfile.applyField_val,
      HierarchySmoothProfile.applyField_eval _ _ (hx r), hG r]
  have hAvg (r : ℝ) : (b.operators.average pv).val.val.val (t,a,r) =
      phaseMean (b.profileVelocity t a) := by
    change (HierarchySmoothProfile.profilePhaseAverage hT pv.val.val).val (t,a,r) = _
    exact HierarchySmoothProfile.profilePhaseAverage_apply hT pv.val.val (hx r)
  have hPull : g = fun r => G (b.profileVelocity t a r) := by
    funext r
    change G (b.profileVelocity t a r + 0) = _
    rw [add_zero]
  have hC : Continuous (b.profileVelocity t a) := by
    change Continuous (Function.uncurry (b.profileVelocity t) ∘ fun r : ℝ => (a,r))
    exact (b.profileVelocity_smooth t ht).continuous.comp (continuous_const.prodMk continuous_id)
  have hMeanG : phaseMean g = G (phaseMean (b.profileVelocity t a)) := by
    rw [hPull]
    simpa only [phaseMean, Function.comp_apply] using G.intervalIntegral_comp_comm (hC.intervalIntegrable 0 1)
  refine ⟨hMeanG.trans ((hApp (b.operators.average pv) s).trans
    (congrArg G (hAvg s))).symm, ?_⟩
  have hv : pv.val.val.val (t,a,s) = b.profileVelocity t a s := rfl
  have hSub : (pv - b.operators.average pv).val.val.val (t,a,s) =
      b.profileVelocity t a s - phaseMean (b.profileVelocity t a) := by
    change pv.val.val.val (t,a,s) - (b.operators.average pv).val.val.val (t,a,s) = _
    rw [hv, hAvg s]
  change g s - phaseMean g = _
  exact (congrArg₂ (· - ·) (congrFun hPull s) hMeanG).trans
    ((G.map_sub _ _).symm.trans
      ((congrArg G hSub.symm).trans (hApp (pv - b.operators.average pv) s).symm))

set_option maxHeartbeats 800000 in
private theorem phaseMean_phaseOscillation_pullback_zero_fun (b : PhysicalApproximationData d p P)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let pv := b.profiles.velocity P
    (fun (a : Vec3) (_ : ℝ) => phaseMean (fun r => ChildFlow.pullbackField X b.profileVelocity 0 t (a,r))) =
      (fun (a : Vec3) (s : ℝ) => (applyField d.inverse (b.operators.average pv)).val.val.val (t,a,s)) ∧
    (fun (a : Vec3) (s : ℝ) => phaseOscillation (fun r => ChildFlow.pullbackField X b.profileVelocity 0 t (a,r)) s) =
      (fun (a : Vec3) (s : ℝ) => (applyField d.inverse (pv - b.operators.average pv)).val.val.val (t,a,s)) := by
  intro pv
  exact ⟨funext fun a => funext fun s => (b.phaseMean_phaseOscillation_pullback_zero ht a s).1,
    funext fun a => funext fun s => (b.phaseMean_phaseOscillation_pullback_zero ht a s).2⟩

end PhaseSplit

variable {T : ℝ} {k : Vec3} {hT : 0 < T}
  {P : InductiveEulerParameters} {n : ℕ} {activation : ℝ} {parent : InductiveEulerStage P n activation}

local notation "I" => Icc (0 : ℝ) T
local notation "VP" => HierarchyTwistedProfile T k Vec3


private theorem coframeApplied_scaledJets {U : Velocity} {X : ℝ → Velocity}
    {d : ParentGeometry hT U X k} {D ℓ h freq : ℝ}
    {C : ℕ → ℝ} (m : ℕ)
    (hG : unweightedSeminorm False ℓ h m hT d.inverse ≤
      InductiveEulerStage.stageCoefficientOrderConstant C m * D)
    (hD : 1 ≤ D) (hf : 0 < freq) (hC : ∀ j, 0 ≤ C j) (f : VP)
    {A α : ℝ} {q : ℕ} (hA : 0 ≤ A)
    (hN : unweightedSeminorm False ℓ h m hT f ≤ A * D ^ q * freq ^ α)
    {t : ℝ} (ht : t ∈ I) :
    PhaseJetBound m (profileFlowCoframeCost C m * A * D ^ (q + 1) * freq ^ α)
      (scaledPhaseProfile ℓ h (slice (applyField d.inverse f) t)) := by
  have hq : 0 ≤ hierarchyQuadraticConstant (Fin 4) m := by unfold hierarchyQuadraticConstant; positivity
  have hJ := InductiveEulerStage.stageCoefficientOrderConstant_nonneg C hC m
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hA₀ : 0 ≤ A * D ^ q * freq ^ α := by positivity
  have hj := scaledPhaseProfile_jetBound_unweighted hT ℓ h m (applyField d.inverse f) ht
  intro j hjm x
  refine (hj j hjm x).trans ?_
  calc
    _ ≤ (4 : ℝ) ^ m * (hierarchyQuadraticConstant (Fin 4) m *
        unweightedSeminorm False ℓ h m hT d.inverse * unweightedSeminorm False ℓ h m hT f) :=
      mul_le_mul_of_nonneg_left (inverseCoframe_mul_unweighted_le hT ℓ h m d.inverse f) (by positivity)
    _ ≤ (4 : ℝ) ^ m * (hierarchyQuadraticConstant (Fin 4) m *
        (InductiveEulerStage.stageCoefficientOrderConstant C m * D) * (A * D ^ q * freq ^ α)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hG hq) hN (apply_nonneg _ _) (by positivity)) (by positivity)
    _ = _ := by rw [pow_succ]; dsimp only [profileFlowCoframeCost]; ring

private theorem centeredProfileZero_of_inactive {U : Velocity} {X : ℝ → Velocity} {p : Pressure}
    {d : ParentGeometry hT U X k} {depth : ℕ}
    (b : PhysicalApproximationData d p depth) (hDepth : 1 ≤ depth)
    {t₀ : ℝ} {S : Set Vec3} (hS : IsClosed S) (hInactive : b.leading.Inactive t₀ S) :
    ∀ t ∈ I, t < t₀ → ∀ x : Vec3 × ℝ,
      (b.profiles.velocity depth - b.operators.average (b.profiles.velocity depth)).val.val.val (t,x) = 0 := by
  obtain ⟨hSupport, _, _⟩ := physicalConstruct_support_and_tail_on_inactive hT b.time_le_one hS
    d.inverse d.strain d.covector d.mean d.oscillation
    hDepth b.leading.completionSwitch b.parentResidual b.parentResidual_average b.leading.output
    hInactive.velocity hInactive.pressure hInactive.completionSwitch
  have heq : b.profiles.velocity depth - b.operators.average (b.profiles.velocity depth) =
      ∑ i ∈ Finset.Icc 1 depth, (b.profiles.V i + b.profiles.C i) :=
    b.solvers.construct_velocity_sub_average depth b.leading.completionSwitch b.parentResidual
      b.parentResidual_average b.leading.output
  intro t ht ht₀ x
  rw [heq]
  let ev : VP →ₗ[ℝ] Vec3 := ⟨⟨fun f => f.val.val.val (t,x), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change ev (∑ i ∈ Finset.Icc 1 depth, (b.profiles.V i + b.profiles.C i)) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hx : (t,x) ∈ hierarchyInactiveRegion T t₀ S := ⟨⟨ht, mem_univ x⟩, Or.inl ht₀⟩
  change (b.profiles.V i).val.val.val (t,x) + (b.profiles.C i).val.val.val (t,x) = 0
  have hv : (b.profiles.V i).val.val.val (t,x) = 0 := (hSupport i).1 hx
  have hc : (b.profiles.C i).val.val.val (t,x) = 0 := (hSupport i).2.1 hx
  rw [hv, hc, add_zero]

set_option maxHeartbeats 2200000 in
/-- The finite measured levels give the uncut oscillatory and mean
pullbacks. These bounds apply before any choice of Eulerian perturbation.

Statement: let `b` be an expansion of depth at least one over a velocity `U` with flow `X` on
`[0, T]`, whose leading wave vanishes before the time `t₀` and outside a closed set of labels.
Assume `D ≥ 1`, `freq ≥ 1`, the bound `‖(D_aX)⁻¹‖_[m] ≤ stageCoefficientOrderConstant C m * D`
at every order `m`, and, for a continuous weight `γ` on `[t₀, T]` with values in `(0, 1]`, the
level bounds through the order two for all levels, with the loss `D ^ lossPower` and a constant
`levelConstant ≥ 0`. Let `c(t, a, s)` be the profile of the expansion multiplied by `(D_aX)⁻¹`,
in the scaled variables `(a/ℓ, s/h)`. Then at every time of the slab the oscillating part of `c`
has all derivatives through the order two at most
`Aosc * D ^ (2 * lossPower + 1) * freq ^ (-5 / 4)`, and its phase average has all derivatives
through the order one at most `Amean * D ^ (6 * lossPower + 1) * freq ^ (-5 / 2)`. Here `Aosc`
and `Amean` are the two costs `profileFlowOscillationCost` and `profileFlowMeanCost`, which are
not negative.

These are the bounds on `c_osc` and on the average of `c` in the proof of Lemma 5.10 of the
paper, without the perturbation `v`. The proof splits the profile into its average and its
oscillating part, takes their norms from the level bounds, and multiplies by `(D_aX)⁻¹` with the
product rule. For the oscillating part, the norm with the weight `γ` bounds the norm on the whole
slab, because that part vanishes before `t₀`. -/
theorem uncutPullbackProfileJetBounds_of_actualLevels
    {U : Velocity} {X : ℝ → Velocity} {p : Pressure}
    {d : ParentGeometry hT U X k} {depth lossPower : ℕ} {D ℓ h freq : ℝ} {C : ℕ → ℝ}
    (hCoefficient : ∀ m, unweightedSeminorm False ℓ h m hT d.inverse ≤
      InductiveEulerStage.stageCoefficientOrderConstant C m * D)
    (hD : 1 ≤ D) (hC : ∀ j, 0 ≤ C j) (hf : 1 ≤ freq)
    (b : PhysicalApproximationData d p depth) (hDepth : 1 ≤ depth)
    {levelConstant : ℝ} (hLevelC : 0 ≤ levelConstant)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) {S : Set Vec3} (hS : IsClosed S)
    (hInactive : b.leading.Inactive t₀ S)
    (γ : ℝ → ℝ) (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hγmax : ∀ t ∈ Icc t₀ T, γ t ≤ 1)
    (hLevels : ∀ m ≤ 2, ∀ j ∈ Finset.Icc 1 depth, HierarchyLevelBound
      (actualMeasuredLevels b.operators b.profiles depth b.leading.completionSwitch b.parentResidual
        freq (zero_le_one.trans hf) ℓ h hT ht₀ htT γ hγ hpos) freq (D ^ lossPower) levelConstant m j) :
    let Aosc := profileFlowOscillationCost C depth levelConstant
    let Amean := profileFlowMeanCost C depth levelConstant
    0 ≤ Aosc ∧ 0 ≤ Amean ∧
    (∀ t ∈ I, PhaseJetBound 2 (Aosc * D ^ (2 * lossPower + 1) * freq ^ (-5 / 4 : ℝ))
      (scaledPhaseProfile ℓ h (fun x => phaseOscillation
        (fun r => ChildFlow.pullbackField X b.profileVelocity 0 t (x, r))))) ∧
    ∀ t ∈ I, PhaseJetBound 1 (Amean * D ^ (6 * lossPower + 1) * freq ^ (-5 / 2 : ℝ))
      (scaledPhaseProfile ℓ h (fun x _ => phaseMean
        (fun r => ChildFlow.pullbackField X b.profileVelocity 0 t (x, r)))) := by
  intro Aosc Amean
  let count := ((Finset.Icc 1 depth).card : ℝ)
  let F := b.profiles.velocity depth
  let Fmean := b.operators.average F
  let Fosc := F - Fmean
  let N (m : ℕ) : Seminorm ℝ VP := unweightedSeminorm False ℓ h m hT
  have hfpos : 0 < freq := zero_lt_one.trans_le hf
  have hLoss : 1 ≤ D ^ lossPower := one_le_pow₀ hD
  have hcount : 0 ≤ count := Nat.cast_nonneg _
  have hAosc : 0 ≤ Aosc := mul_nonneg (profileFlowCoframeCost_nonneg C hC 2) (by positivity)
  have hAmean : 0 ≤ Amean := mul_nonneg (profileFlowCoframeCost_nonneg C hC 1) (mul_nonneg hcount hLevelC)
  -- the norms of the oscillating part, at the order two, and of the average, at the order one
  have hOscNorm : N 2 Fosc ≤ (2 * count * levelConstant) * D ^ (2 * lossPower) * freq ^ (-5 / 4 : ℝ) := by
    have hm := (b.velocityProfileSums_of_actualLevels hDepth 2 hf hLoss hLevelC ht₀ htT γ hγ hpos
      (hLevels 2 le_rfl)).1
    refine ((unweightedSeminorm_le_amplitudeSeminorm_of_inactive False ℓ h 2 hT ht₀ htT γ hγ hpos
      hγmax Fosc (centeredProfileZero_of_inactive b hDepth hS hInactive)).trans hm).trans_eq ?_
    rw [← pow_mul, Nat.mul_comm lossPower 2]
  have hMeanNorm : N 1 Fmean ≤ (count * levelConstant) * D ^ (6 * lossPower) * freq ^ (-5 / 2 : ℝ) := by
    refine ((b.velocityProfileSums_of_actualLevels hDepth 1 hf hLoss hLevelC ht₀ htT γ hγ hpos
      (hLevels 1 (by decide))).2.2).trans_eq ?_
    rw [← pow_mul, Nat.mul_comm lossPower 6]
  refine ⟨hAosc, hAmean, ?_, ?_⟩
  -- multiplication by the inverse Jacobian, which commutes with the splitting in the phase
  · intro t ht
    rw [(b.phaseMean_phaseOscillation_pullback_zero_fun ht).2]
    exact coframeApplied_scaledJets 2 (hCoefficient 2) hD hfpos hC Fosc
      (by positivity : 0 ≤ 2 * count * levelConstant) hOscNorm ht
  · intro t ht
    rw [(b.phaseMean_phaseOscillation_pullback_zero_fun ht).1]
    exact coframeApplied_scaledJets 1 (hCoefficient 1) hD hfpos hC Fmean
      (mul_nonneg hcount hLevelC) hMeanNorm ht

set_option maxHeartbeats 3500000 in
/-- Two oscillatory orders and one mean order, measured on the very same
selected hierarchy, give the exact jet fields needed by the cutoff flow.

Statement: let `d` be a stage on a slab `[0, T]` with the coefficient bounds
`StageCoefficientCaps d a D ℓ h freq C`, where `D ≥ 1` and `freq ≥ 1`, and let `b` be an expansion
over it of depth at least two whose leading wave vanishes before `t₀` and outside a closed set of
labels. Let `cutoff` be a frequency truncation of the approximate velocity with the cutoff bounds
of constants `cutoffC` and `cutoffK`, such that `cutoffK` times the truncation error is at most
`next ^ (-5)` at every time, where `next ≥ freq`. Assume the level bounds through the order two
for all levels, with the loss `D ^ lossPower`, a constant `levelConstant ≥ 0` and a continuous
weight on `[t₀, T]` with values in `(0, 1]`. Then `B = profileFlowJetConstant C depth levelConstant`
is not negative, and the profile of the expansion plus the tail of the truncation, pulled back by
the flow of the stage, satisfies `PulledBackProfileJetBounds` with the constant `B`, the base `D`
and the exponent `profileFlowJetPower lossPower`.

These are the bounds that the flow lemma (Lemma 5.10) needs for the flow of the truncated field,
which is the flow of the next stage. The proof takes the bounds without the tail from the
preceding theorem and raises their powers of `D` to the common exponent. The tail is at most
`next ^ (-5) ≤ freq ^ (-5 / 2)` in `C²`; pulled back and differentiated once it costs at most
`(1 + C 1) * D ^ 8`, and it is added to the bound for the average. -/
theorem pulledBackProfileJetBounds_of_actualLevels
    {d : parent.OnSlab hT k} {depth a lossPower : ℕ} {D ℓ h freq next : ℝ} {C : ℕ → ℝ}
    (cap : InductiveEulerStage.StageCoefficientCaps d a D ℓ h freq C)
    (hD : 1 ≤ D) (hC : ∀ j, 0 ≤ C j) (hf : 1 ≤ freq) (hNext : freq ≤ next)
    (b : PhysicalApproximationData d.geometry parent.pressure depth)
    (props : PhysicalApproximationProperties b) (hDepth : 2 ≤ depth)
    {Λ : ℝ} {ψ : Vec3 → ℝ} (cutoff : TruncatedChildStage T Λ ψ b.velocity b.residual)
    {cutoffC cutoffK levelConstant : ℝ}
    (hCutoff : cutoff.CutoffBounds (b.potential props) depth cutoffC cutoffK)
    (hTail : ∀ t ∈ I, cutoffK * cutoff.truncationError depth t ≤ next ^ (-5 : ℝ))
    (hLevelC : 0 ≤ levelConstant)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) {S : Set Vec3} (hS : IsClosed S)
    (hInactive : b.leading.Inactive t₀ S)
    (γ : ℝ → ℝ) (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hγmax : ∀ t ∈ Icc t₀ T, γ t ≤ 1)
    (hLevels : ∀ m ≤ 2, ∀ j ∈ Finset.Icc 1 depth, HierarchyLevelBound
      (actualMeasuredLevels b.operators b.profiles depth b.leading.completionSwitch b.parentResidual
        freq (zero_le_one.trans hf) ℓ h hT ht₀ htT γ hγ hpos) freq (D ^ lossPower) levelConstant m j) :
    let B := profileFlowJetConstant C depth levelConstant
    0 ≤ B ∧ cutoff.PulledBackProfileJetBounds parent.flow b.profileVelocity
      freq ℓ h B D (profileFlowJetPower lossPower) := by
  let power := profileFlowJetPower lossPower
  let Aosc := profileFlowOscillationCost C depth levelConstant
  let Amean := profileFlowMeanCost C depth levelConstant
  let B := profileFlowJetConstant C depth levelConstant
  let F := b.profiles.velocity depth
  have hfpos : 0 < freq := zero_lt_one.trans_le hf
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hDepth₁ : 1 ≤ depth := by omega
  -- the inverse Jacobian in the scaled label norms, and the bounds without the tail
  have hCoefficient (m : ℕ) := inverseCoframe_unweighted_le_of_parent (h := h)
    d.geometry cap.label_pos.le hD cap.label_scale hC m cap.coframeSmooth cap.rawCoframe
  obtain ⟨hAosc, hAmean, hoscs, hmeans⟩ := uncutPullbackProfileJetBounds_of_actualLevels
    hCoefficient hD hC hf b hDepth₁ hLevelC ht₀ htT hS hInactive γ hγ hpos hγmax hLevels
  have hB : 0 ≤ B := add_nonneg (add_nonneg hAosc hAmean) (add_nonneg zero_le_one (hC 1))
  have hOscPow : 2 * lossPower + 1 ≤ power := by dsimp [power, profileFlowJetPower]; omega
  have hMeanPow : 6 * lossPower + 1 ≤ power := by dsimp [power, profileFlowJetPower]; omega
  have hTailPow : 8 ≤ power := by dsimp [power, profileFlowJetPower]; omega
  have hAoscB : Aosc ≤ B :=
    (le_add_of_nonneg_right hAmean).trans (le_add_of_nonneg_right (add_nonneg zero_le_one (hC 1)))
  -- the oscillating part and the average, under the common exponent of `D`
  have hOsc (t : ℝ) (ht : t ∈ I) : PhaseJetBound 2 (B * D ^ power * freq ^ (-5 / 4 : ℝ))
      (scaledPhaseProfile ℓ h (fun x => phaseOscillation
        (fun r => ChildFlow.pullbackField parent.flow b.profileVelocity 0 t (x,r)))) := by
    intro j hj x
    exact (hoscs t ht j hj x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hAoscB (pow_le_pow_right₀ hD hOscPow) (pow_nonneg hD₀ _) hB) (by positivity))
  have hMean (t : ℝ) (ht : t ∈ I) : PhaseJetBound 1 (Amean * D ^ power * freq ^ (-5 / 2 : ℝ))
      (scaledPhaseProfile ℓ h (fun x _ => phaseMean
        (fun r => ChildFlow.pullbackField parent.flow b.profileVelocity 0 t (x,r)))) := by
    intro j hj x
    exact (hmeans t ht j hj x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hMeanPow) hAmean) (by positivity))
  -- the size of the tail of the cutoff is below the rate of the average
  have hε : next ^ (-5 : ℝ) ≤ freq ^ (-5 / 2 : ℝ) := by
    calc
      _ ≤ freq ^ (-5 : ℝ) := by
        rw [show (-5 : ℝ) = -(5 : ℝ) by ring, Real.rpow_neg (hfpos.le.trans hNext), Real.rpow_neg hfpos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hfpos _) (Real.rpow_le_rpow hfpos.le hNext (by norm_num))
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hf (by norm_num)
  -- the average plus the pulled-back tail, under the common constant
  have hBudget : Amean * D ^ power * freq ^ (-5 / 2 : ℝ) +
      max D (D * D + C 1 * D ^ (8 : ℕ)) * next ^ (-5 : ℝ) ≤ B * D ^ power * freq ^ (-5 / 2 : ℝ) := by
    have hc₁ : 0 ≤ 1 + C 1 := add_nonneg zero_le_one (hC 1)
    have hTailCoef : max D (D * D + C 1 * D ^ (8 : ℕ)) ≤ (1 + C 1) * D ^ power :=
      (cap.cutoffTailCoframeBudget hD (hC 1)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hD hTailPow) hc₁)
    calc
      _ ≤ Amean * D ^ power * freq ^ (-5 / 2 : ℝ) + (1 + C 1) * D ^ power * freq ^ (-5 / 2 : ℝ) :=
        add_le_add le_rfl (mul_le_mul hTailCoef hε (Real.rpow_nonneg (hfpos.le.trans hNext) _)
          (mul_nonneg hc₁ (pow_nonneg hD₀ _)))
      _ = (Amean + (1 + C 1)) * D ^ power * freq ^ (-5 / 2 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (add_le_add (le_add_of_nonneg_left hAosc) le_rfl) (pow_nonneg hD₀ _)) (by positivity)
  have hW : ContDiffOn ℝ ∞ (Function.uncurry fun t => Function.uncurry (b.profileVelocity t))
      (Icc 0 T ×ˢ (univ : Set ChildFlow.PhaseState)) :=
    HierarchySmoothProfile.smooth F.val.val
  -- the bounds for the pullback of the profile plus the tail
  exact ⟨hB, TruncatedChildStage.PulledBackProfileJetBounds.of_uncut cutoff hCutoff hDepth hT
    d.deformationOn.flow d.smooth_velocity (fun t _ => parent.periodic_velocity t)
    props.velocity_smooth hW (by rw [abs_of_pos cap.label_pos]; exact cap.label_le_one)
    cap.deformation cap.coframeDerivative hTail hOsc hMean hBudget⟩

end HierarchyTwistedProfile.PhysicalApproximationData

end

end TorusEuler
