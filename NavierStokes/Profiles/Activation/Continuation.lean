/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Activation.ContinuationBarriers
public import NavierStokes.Profiles.Activation.TransitionRamp

/-!
# The relaxed continuation after the first activation collar

Proposition B.5 continues past the first collar as follows. With the damping `κ₀` retained, the
shear of the continued profile is `κ₀` times the reference shear, and (B.29) gives
`P_c > 2 + c/2` and `v_s < 1`, so the relaxed cone condition (4.21) holds. The comparison uses
compactness on one bounded family of field and history jets, so its thresholds are fixed
before the reference cutoff. The two final ramps of `TransitionRamp` keep the condition, and on
the final constant-slope interval `a = 4/5` the barrier `D_X p₁ = X S_q / L - (3/5) p₁` keeps
`p₁ > 2`. The parameters are chosen in the order `Λ`, then `C`, then the short widths.

## Main definitions

* `RampParameters`: one schedule of widths and damping for the continuation.
* `ContinuationWitness`: the output of Proposition B.5 for a fixed order and tolerance.

## Main results

* `exists_continuation`: Proposition B.5, with the parameters chosen in this order.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition B.5: the continuation to `X_i` under the relaxed cone condition (4.21).
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators

namespace NavierStokes.ActivationContinuation

open ProfileHistories NaturalAxisCoefficients StressActivation

/-! ## Ordered preparation and transfer of normalized source jets -/

/-- The source bound `S_q > 5/4` on the constant-slope hold, for every profile whose jets are within
`B` of the axis model. -/
noncomputable def HoldSourceControl (h j σ Λ B : ℝ) : Prop :=
  ∀ {D : RadialDomain} (P : Profiles D) (p : Point),
    p.2 ∈ Icc (-1 : ℝ) 1 → ReferenceBounds.logSlope P p = 3 / 5 →
    |Λ * (P.U p - NaturalAxisData.U j p.2)| ≤ B →
    |Λ * (P.Ubar p - NaturalAxisData.U j p.2)| ≤ B →
    |Λ * (average (parameterPartial P.U) p - 4)| ≤ B →
    |parameterPartial P.f p / P.f p - Λ * realGradient h j σ p.2| ≤ B →
    (5 / 4 : ℝ) < ReferenceBounds.sourceQ P h p

/-- Constants chosen in the order of Proposition B.5: first `B` and the scale threshold `M` with the
hold source bound `S_q > 5/4`, then for each `Λ ≥ M` an amplitude threshold `C₀`, and then for each
`C ≥ C₀` an entrance profile with reference bounds for every short cutoff. -/
private theorem ordered_reference_preparation {h j σ ν : ℝ} {P0 : ℝ → ℝ}
    (d : AnalyticInputs h j σ P0) (hsmall : NaturalAxisData.SmallParameters h j)
    (hσ : 0 < σ) (hP0 : ContDiff ℝ ∞ P0) (hν : 0 < ν)
    (hcut : ∀ η ∈ Icc (-1 : ℝ) 1, |NaturalAxisData.Z h j P0 η| ≤ ν →
      99 / 100 < NaturalAxisData.chi h j σ η) :
    ∃ B M : ℝ, 1 < B ∧ 1 ≤ M ∧
      ∀ Λ : ℝ, ∀ hΛ : 0 < Λ, M ≤ Λ → HoldSourceControl h j σ Λ (B + 2) ∧
        ∃ C0 K : ℝ, 1 ≤ C0 ∧ 0 < K ∧
          ∀ C : ℝ, C0 ≤ C → ∃ E : NaturalEntrance.EntranceProfile d Λ C,
            ∃ r > 0, ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < r →
              ∃ hδT : 2 * δ < ReferencePath.rampLimit,
                ReferenceBounds.ReferenceBoundsOnHold E.profile hΛ hδ hδT hP0 ∧
                ReferenceJetBounds.JetBounds h j σ Λ C B K
                  ((ReferencePath.Input.ofNatural hΛ E.profile.family).refF δ)
                  ((ReferencePath.Input.ofNatural hΛ E.profile.family).refU δ) := by
  obtain ⟨B, Mj, Kerr, hB, _, _, hjets⟩ := ReferenceJetBounds.ordered_reference_bounds d hσ
  obtain ⟨Mh, _, hhold⟩ := hold_source_threshold hsmall hσ (B := B + 2) (by linarith)
  obtain ⟨Mr, _, href⟩ := ReferenceBounds.exists_reference_bounds d hsmall hσ hP0 hν hcut
  let M := max 1 (max Mj (max Mh Mr))
  refine ⟨B, M, hB, le_max_left _ _, ?_⟩
  intro Λ hΛ hM
  obtain ⟨-, hMjΛ, hMhΛ, hMrΛ⟩ : 1 ≤ Λ ∧ Mj ≤ Λ ∧ Mh ≤ Λ ∧ Mr ≤ Λ := by
    simpa only [M, max_le_iff] using hM
  refine ⟨hhold Λ hMhΛ, ?_⟩
  obtain ⟨K, hK, hj⟩ := hjets Λ hΛ hMjΛ
  obtain ⟨Cr, _, hr⟩ := href Λ hΛ hMrΛ
  let C0 := max 1 (max Cr (d.normalizationThreshold Λ))
  refine ⟨C0, K, le_max_left _ _, hK, ?_⟩
  intro C hC
  obtain ⟨-, hCrC, hnC⟩ : 1 ≤ C ∧ Cr ≤ C ∧ d.normalizationThreshold Λ ≤ C := by
    simpa only [C0, max_le_iff] using hC
  obtain ⟨E, r0, hr0, he⟩ := hr C hCrC
  obtain ⟨r1, hr1, hj1⟩ := hj C hnC E.profile
  refine ⟨E, min r0 r1, lt_min hr0 hr1, ?_⟩
  intro δ hδ hdr
  obtain ⟨hδT, hb⟩ := he δ hδ (hdr.trans_le (min_le_left _ _))
  exact ⟨hδT, hb, (hj1 δ hδ (hdr.trans_le (min_le_right _ _))).2.1⟩

/-- Fields within `1/Λ` of the reference in `U` and `∂_η U`, and within `1` in `∂_η φ / φ`, satisfy
the four source hypotheses of `hold_source_threshold` with `B + 2`. -/
private theorem nearby_source_jets {D E : RadialDomain} (P : Profiles D) (Q : Profiles E)
    {h j σ Λ C B K : ℝ} (hΛ : 0 < Λ)
    (hj : ReferenceJetBounds.JetBounds h j σ Λ C B K Q.f Q.U)
    (hu : ∀ p ∈ ReferenceJetBounds.holdRegion, |P.U p - Q.U p| ≤ 1 / Λ)
    (huη : ∀ p ∈ ReferenceJetBounds.holdRegion,
      |parameterPartial P.U p - parameterPartial Q.U p| ≤ 1 / Λ)
    (hfη : ∀ p ∈ ReferenceJetBounds.holdRegion,
      |parameterPartial P.f p / P.f p - parameterPartial Q.f p / Q.f p| ≤ 1)
    {p : Point} (hp : p ∈ ReferenceJetBounds.holdRegion) (hpD : p ∈ D.carrier) :
    |Λ * (P.U p - NaturalAxisData.U j p.2)| ≤ B + 2 ∧
    |Λ * (P.Ubar p - NaturalAxisData.U j p.2)| ≤ B + 2 ∧
    |Λ * (average (parameterPartial P.U) p - 4)| ≤ B + 2 ∧
    |parameterPartial P.f p / P.f p - Λ * realGradient h j σ p.2| ≤ B + 2 := by
  have step_bound {x y z : ℝ} (he : |x - y| ≤ 1 / Λ) (hb : |Λ * (y - z)| ≤ B) :
      |Λ * (x - z)| ≤ B + 1 := by
    have he1 : Λ * |x - y| ≤ 1 := by
      have ht := mul_le_mul_of_nonneg_left he hΛ.le
      rwa [mul_one_div_cancel hΛ.ne'] at ht
    calc
      _ = |Λ * (x - y) + Λ * (y - z)| := by congr 1; ring
      _ ≤ |Λ * (x - y)| + |Λ * (y - z)| := abs_add_le _ _
      _ ≤ 1 + B := by rw [abs_mul, abs_of_pos hΛ]; linarith
      _ = _ := by ring
  have hU : ∀ q ∈ ReferenceJetBounds.holdRegion, |Λ * (P.U q - NaturalAxisData.U j q.2)| ≤ B + 1 :=
    fun q hq ↦ step_bound (hu q hq) (hj.axial_value q hq)
  have hUη : ∀ q ∈ ReferenceJetBounds.holdRegion, |Λ * (parameterPartial P.U q - 4)| ≤ B + 1 :=
    fun q hq ↦ step_bound (huη q hq) (hj.axial_parameter q hq)
  have hh := ReferenceBounds.normalized_history_bounds P hU hUη hp hpD
  refine ⟨(hU p hp).trans (by linarith), hh.1.trans (by linarith), hh.2.trans (by linarith), ?_⟩
  calc
    _ ≤ |parameterPartial P.f p / P.f p - parameterPartial Q.f p / Q.f p| +
        |parameterPartial Q.f p / Q.f p - Λ * realGradient h j σ p.2| := abs_sub_le _ _ _
    _ ≤ 1 + B := add_le_add (hfη p hp) (hj.log_parameter p hp)
    _ ≤ _ := by linarith

/-- The continuation region `[X₀, 110] × [-1, 1]`. -/
noncomputable def continuationRegion (X0 : ℝ) : Set Point := Icc X0 110 ×ˢ Icc (-1 : ℝ) 1

/-- The comparison constants of Proposition B.5, all chosen before the reference cutoff: a stock
bound, a coefficient tolerance, a maximal damping `κ_*`, a field tolerance, and a maximal reference
width. -/
structure ComparisonScales where
  /-- The stock bound `M`. -/
  bound : ℝ
  /-- The coefficient tolerance. -/
  error : ℝ
  /-- The largest admissible retained damping `κ_*`. -/
  damping : ℝ
  /-- The field-jet tolerance that forces stock closeness. -/
  fieldTolerance : ℝ
  /-- The largest admissible reference cutoff width. -/
  referenceRadius : ℝ
  /-- The stock bound is positive. -/
  bound_pos : 0 < bound
  /-- The coefficient-error tolerance is positive. -/
  error_pos : 0 < error
  /-- The coefficient-error tolerance is at most one. -/
  error_le_one : error ≤ 1
  /-- The largest admissible retained damping is positive. -/
  damping_pos : 0 < damping
  /-- The field-jet tolerance is positive. -/
  fieldTolerance_pos : 0 < fieldTolerance
  /-- The largest admissible reference cutoff width is positive. -/
  referenceRadius_pos : 0 < referenceRadius
  /-- The tolerance makes the `P_c` error at most `1/8`. -/
  projection_error : error * projectionConstant bound ≤ 1 / 8
  /-- The damping makes the cone speed at most 1. -/
  speed_bound : damping * speedConstant bound ≤ 1
  /-- `κ_* sup p_{1,r} ≤ 4/5`, so the interpolation of `a` to `4/5` is convex. -/
  angular_bound : damping * bound ≤ 4 / 5

/-- Compactness applied to one bounded family of field and history jets: there are comparison scales
such that every short reference cutoff satisfies the stock bounds, and every profile whose field
jets stay within the field tolerance of the reference has close stocks. -/
private theorem prepare_stock_comparison {h j σ Λ C B K : ℝ} {P0 : ℝ → ℝ}
    {d : AnalyticInputs h j σ P0} (E : NaturalEntrance.EntranceProfile d Λ C)
    (hΛ : 0 < Λ) (hΛ1 : 1 ≤ Λ) (hC : 1 ≤ C)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hsmall : NaturalAxisData.SmallParameters h j)
    (hP0 : ContDiff ℝ ∞ P0) :
    ∃ c : ComparisonScales, ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < c.referenceRadius →
      ∀ hδT : 2 * δ < ReferencePath.rampLimit,
      ReferenceBounds.ReferenceBoundsOnHold E.profile hΛ hδ hδT hP0 →
      ReferenceJetBounds.JetBounds h j σ Λ C B K
        ((ReferencePath.Input.ofNatural hΛ E.profile.family).refF δ)
        ((ReferencePath.Input.ofNatural hΛ E.profile.family).refU δ) →
      let Q := ReferenceBounds.referenceProfiles E.profile hΛ hδ hδT hP0
      (∀ p ∈ continuationRegion (4 / Λ), 0 < ReferenceBounds.p1 Q h p ∧
        ReferenceBounds.p1 Q h p ≤ c.bound ∧ |ReferenceBounds.p2 Q h p| ≤ c.bound ∧
        |ReferenceBounds.p2 Q h p / ReferenceBounds.p1 Q h p| ≤ c.bound) ∧
        ∀ {D : RadialDomain} (P : Profiles D), P.pressure0 = Q.pressure0 →
          ∀ p ∈ continuationRegion (4 / Λ), p ∈ D.carrier →
            (∀ t ∈ Icc (0 : ℝ) p.1,
              ‖fieldJet P (t, p.2) - fieldJet Q (t, p.2)‖ < c.fieldTolerance) →
              |ReferenceBounds.p1 P h p - ReferenceBounds.p1 Q h p| < c.error ∧
                |ReferenceBounds.p2 P h p - ReferenceBounds.p2 Q h p| < c.error ∧
                |Q.f p / P.f p - 1| < c.error := by
  let N := ReferencePath.Input.ofNatural hΛ E.profile.family
  let S := continuationRegion (4 / Λ)
  have hX0 : 0 < 4 / Λ := div_pos (by norm_num) hΛ
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSX : ∀ p ∈ S, 0 < p.1 := fun p hp ↦ hX0.trans_le hp.1.1
  have hSη : ∀ p ∈ S, p.2 ∈ Icc (-1 : ℝ) 1 := fun _ hp ↦ hp.2
  obtain ⟨μ, r, hμ, hr, hfloor⟩ := reference_positive_uniform N
  obtain ⟨B0, hB0, hp0⟩ := pressure_initial_bound hP0
  let BF := K + B + 6
  have hBF : 0 ≤ BF := by dsimp [BF]; positivity
  obtain ⟨BS, _, hstate⟩ := stockJet_uniform_bound hBF hB0.le
  obtain ⟨M0, hM0, hstock⟩ := uniform_stock_bound (B := BS) hsmall hμ hS hSX hSη
  let α : ℝ := (6 / 5 : ℝ) * (4 / Λ)
  have hα : 0 < α := mul_pos (by norm_num) hX0
  let M := 1 + M0 + M0 / α
  have hM : 0 < M := by dsimp [M]; positivity
  have hM0M : M0 ≤ M := by dsimp [M]; linarith [div_nonneg hM0.le hα.le]
  have hratioM : M0 / α ≤ M := by dsimp [M]; linarith
  obtain ⟨ε, κs, hε, hε1, hκs, -, he, hv, ha⟩ := comparison_tolerances hM.le
  obtain ⟨τ, hτ, htransfer⟩ := uniform_stock_transfer (B := BS) hsmall hμ hε hS hSX hSη
  obtain ⟨ρ, hρ, hfield⟩ := field_to_stockJet_transfer BF hτ
  let c : ComparisonScales := ⟨M, ε, κs, ρ, r, hM, hε, hε1, hκs, hρ, hr, he, hv, ha⟩
  refine ⟨c, fun δ hδ hdr hδT href hj ↦ ?_⟩
  let Q := ReferenceBounds.referenceProfiles E.profile hΛ hδ hδT hP0
  have hqfield : ∀ p ∈ ReferenceJetBounds.holdRegion, ‖fieldJet Q p‖ ≤ BF :=
    fun p hp ↦ reference_fieldJet_bound Q hsmall hΛ1 hC hB hK hj hp
  have hqstate (p : Point) (hp : p ∈ S) : ‖stockJet Q p‖ ≤ BS :=
    hstate Q p (ReferenceBounds.reference_mem E.profile hΛ (hSX p hp).le hp.2)
      ⟨(hSX p hp).le, hp.1.2⟩ (hp0 p.2 hp.2).1 (hp0 p.2 hp.2).2
      fun t ht ↦ hqfield (t, p.2) ⟨⟨ht.1, ht.2.trans hp.1.2⟩, hp.2⟩
  have hqfloor (p : Point) (hp : p ∈ S) : 2 * μ ≤ Q.f p := hfloor δ hδ hdr p hp.1.1 hp.2
  have hqpositive (p : Point) (hp : p ∈ S) : 0 < Q.f p := by linarith [hqfloor p hp]
  have hqcoords (p : Point) (hp : p ∈ S) := stockJet_coordinates Q h
    (ReferenceBounds.reference_mem E.profile hΛ (hSX p hp).le hp.2) (hSX p hp) (hqpositive p hp).ne'
  have hlow (p : Point) (hp : p ∈ S) : α ≤ ReferenceBounds.p1 Q h p :=
    (mul_le_mul_of_nonneg_left hp.1.1 (by norm_num : (0 : ℝ) ≤ 6 / 5)).trans
      (reference_first_lower E hΛ hδ hδT hP0 hsmall href
        ⟨⟨(hSX p hp).le, hp.1.2⟩, hp.2⟩ (hSX p hp))
  have hbnd (p : Point) (hp : p ∈ S) :
      |ReferenceBounds.p1 Q h p| ≤ M0 ∧ |ReferenceBounds.p2 Q h p| ≤ M0 := by
    have hh :=
        hstock p hp (stockJet Q p) (hqstate p hp) (by change μ ≤ Q.f p; linarith [hqfloor p hp])
    rwa [(hqcoords p hp).1, (hqcoords p hp).2] at hh
  refine ⟨fun p hp ↦ ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hα.trans_le (hlow p hp)
  · exact (le_abs_self _).trans ((hbnd p hp).1.trans hM0M)
  · exact (hbnd p hp).2.trans hM0M
  · rw [abs_div, abs_of_pos (hα.trans_le (hlow p hp))]
    exact (div_le_div₀ hM0.le (hbnd p hp).2 hα (hlow p hp)).trans hratioM
  · intro D P hp0eq p hp hpD hclose
    have hpQ := ReferenceBounds.reference_mem E.profile hΛ (hSX p hp).le hp.2
    have hhstate := hfield P Q hp0eq p hpD hpQ ⟨(hSX p hp).le, hp.1.2⟩
      (fun t ht ↦ hqfield (t, p.2) ⟨⟨ht.1, ht.2.trans hp.1.2⟩, hp.2⟩) hclose
    have hh := htransfer p hp (stockJet Q p) (stockJet P p) (hqstate p hp) (hqfloor p hp) hhstate
    have hPf : 0 < P.f p := hμ.trans hh.1
    have hpc := stockJet_coordinates P h hpD (hSX p hp) hPf.ne'
    refine ⟨?_, ?_, hh.2.2.2⟩
    · simpa only [hpc.1, (hqcoords p hp).1] using hh.2.1
    · simpa only [hpc.2, (hqcoords p hp).2] using hh.2.2.1

/-! ## The two terminal ramps preserve the relaxed inequality -/

/-- Both final ramps keep the relaxed condition: during the axial cutoff `P_c > 2` and `v_s < 1`,
and during the interpolation of `a` to `4/5` the axial shear is zero while `p₁ ≥ 3`. -/
private theorem two_ramp_relaxed (c : ComparisonScales) {κ A B p q R b w₁ w₂ y : ℝ}
    (hκ : 0 < κ) (hκc : κ ≤ c.damping) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hA : 0 < A) (hAM : A ≤ c.bound) (hB : |B| ≤ c.bound)
    (hBA : |B / A| ≤ c.bound)
    (hp : |p - A| < c.error) (hq : |q - B| < c.error) (hR : |R - 1| < c.error)
    (hc : (9 / 4 : ℝ) ≤ A + B ^ 2 / A) (hbig : b ≤ y → 3 ≤ A) :
    Relaxed
      ((1 - TransitionRamp.step (b + w₁) w₂ y) * κ * A +
        (4 / 5 : ℝ) * TransitionRamp.step (b + w₁) w₂ y)
      (κ * (1 - TransitionRamp.step b w₁ y) * B * R) p q := by
  let θ := 1 - TransitionRamp.step b w₁ y
  have hθ : θ ∈ Icc (0 : ℝ) 1 := by
    have hh := TransitionRamp.step_mem b w₁ y
    constructor <;> dsimp [θ] <;> linarith [hh.1, hh.2]
  have hv : κ * speedConstant c.bound ≤ 1 :=
    (mul_le_mul_of_nonneg_right hκc (speedConstant_nonneg c.bound_pos.le)).trans c.speed_bound
  by_cases hy : y ≤ b + w₁
  · rw [TransitionRamp.step_zero hw₂ hy]
    simp only [sub_zero, one_mul, mul_zero, add_zero]
    apply damped_relaxed hκ hA hAM c.error_pos.le c.error_le_one hθ
      hB hBA hp.le hq.le hR.le ?_ c.projection_error hv
    by_cases hyb : y ≤ b
    · have hz : θ = 1 := by dsimp [θ]; rw [TransitionRamp.step_zero hw₁ hyb]; norm_num
      change (9 / 4 : ℝ) ≤ A + θ * B ^ 2 / A
      simpa only [hz, one_mul] using hc
    · have hAg := hbig (le_of_not_ge hyb)
      have hn : 0 ≤ θ * B ^ 2 / A := div_nonneg (mul_nonneg hθ.1 (sq_nonneg B)) hA.le
      change (9 / 4 : ℝ) ≤ A + θ * B ^ 2 / A
      linarith
  · have hyb : b ≤ y := by linarith [lt_of_not_ge hy]
    rw [TransitionRamp.step_one hw₁ (le_of_not_ge hy)]
    simp only [sub_self, mul_zero, zero_mul]
    have ha4 : κ * A ≤ 4 / 5 :=
      (mul_le_mul hκc hAM hA.le c.damping_pos.le).trans c.angular_bound
    have ha := convex_final_shear (mul_pos hκ hA) ha4 (TransitionRamp.step_mem (b + w₁) w₂ y)
    have hae : (1 - TransitionRamp.step (b + w₁) w₂ y) * κ * A +
        (4 / 5 : ℝ) * TransitionRamp.step (b + w₁) w₂ y =
      (1 - TransitionRamp.step (b + w₁) w₂ y) * (κ * A) +
        TransitionRamp.step (b + w₁) w₂ y * (4 / 5) := by ring
    rw [hae]
    exact zero_axial_relaxed ha.1 (ha.2.trans (by norm_num))
      (by linarith [(abs_lt.mp hp).1, hbig hyb, c.error_le_one])

/-! ## Binding the constructed physical ramp to the cone coordinates -/

section PhysicalRamp

open ReferencePath TransitionRamp

variable {h j σ Λ C δ T κ w₁ w₂ : ℝ} {P0 : ℝ → ℝ}
    {d : AnalyticInputs h j σ P0} (F : NaturalProfile.ProfileFamily d Λ C)
    (hΛ : 0 < Λ) (hsmall : NaturalAxisData.SmallParameters h j)
    (hδ : 0 < δ) (hδT : 2 * δ < rampLimit) (hP0 : ContDiff ℝ ∞ P0)
    (hT : 0 < T) (hb : δ ≤ (ofNatural F hΛ hsmall hδ hδT hP0).bigTime)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)

/-- Past the activation width, the shear of the continued profile is
`a = (1 - σ) κ p_{1,r} + (4/5) σ` and `-b_s = κ β p_{2,r} E_r / E`, as in (B.29). -/
private theorem physical_shear_equations {p : Point} (hp : p.2 ∈ parameterInterval) (hX : 0 < p.1)
    (ht : T ≤ (ofNatural F hΛ hsmall hδ hδT hP0).logTime p.1) :
    let R := ofNatural F hΛ hsmall hδ hδT hP0
    let P := physicalProfiles F hΛ hsmall hδ hδT hP0 (κ := κ) hT hb hw₁ hw₂
    shearA P p = (1 - step (R.bigTime + w₁) w₂ (R.logTime p.1)) * κ *
        ReferenceBounds.p1 R.profiles h p + (4 / 5 : ℝ) * step (R.bigTime + w₁) w₂ (R.logTime p.1) ∧
    shearB P p = κ * (1 - step R.bigTime w₁ (R.logTime p.1)) *
      ReferenceBounds.p2 R.profiles h p * (R.profiles.f p / P.f p) := by
  let R := ofNatural F hΛ hsmall hδ hδT hP0
  let P := physicalProfiles F hΛ hsmall hδ hδT hP0 (κ := κ) hT hb hw₁ hw₂
  have hd := physical_radial_equations F hΛ hsmall hδ hδT hP0 (κ := κ) hT hb hw₁ hw₂ hp hX
  change (p.1 * radialPartial P.f p / P.f p =
      angularSlope T κ R.bigTime w₁ w₂ R.angularStock (R.logPoint p)) ∧
    (p.1 * radialPartial P.U p = axialSlope T κ R.bigTime w₁ R.axialStock (R.logPoint p)) at hd
  have hc : R.chart (R.logPoint p) = p := R.chart_logTime hX
  have ha : R.angularStock (R.logPoint p) = ReferenceBounds.p1 R.profiles h p := by
    change ActivationStocks.profileStockOne R.profiles h (R.chart (R.logPoint p)) = _
    rw [hc]
    rfl
  have hu : R.axialStock (R.logPoint p) = p.1 * ReferenceBounds.ns R.profiles h p := by
    change (R.chart (R.logPoint p)).1 * R.profiles.axialLag h (R.chart (R.logPoint p)) /
      NaturalAxisData.L h p.2 = _
    rw [hc]
    unfold ReferenceBounds.ns
    ring
  have hpf : 0 < P.f p := physicalF_positive F hΛ hsmall hδ hδT hP0 T κ w₁ w₂
    ⟨lt_of_lt_of_le (by norm_num) (mul_nonneg hΛ.le hX.le), hp⟩ hX.le
  have hrf : 0 < R.profiles.f p :=
    hc ▸ (R.f_pos (R.logTime p.1) p.2 hp : 0 < R.profiles.f (R.chart (R.logPoint p)))
  constructor
  · change shearA P p = _
    calc
      _ = -2 * (p.1 * radialPartial P.f p / P.f p) := by unfold shearA; ring
      _ = -2 * angularSlope T κ R.bigTime w₁ w₂ R.angularStock (R.logPoint p) := by rw [hd.1]
      _ = _ := by
        unfold angularSlope baseSlope
        rw [show damping T κ (R.logPoint p).1 = κ from damping_eq_constant hT κ ht, ha]
        dsimp only [StockReference.logPoint]
        ring
  · change shearB P p = _
    calc
      _ = -2 * (p.1 * radialPartial P.U p) / P.E p := by unfold shearB; ring
      _ = -2 * axialSlope T κ R.bigTime w₁ R.axialStock (R.logPoint p) / P.E p := by rw [hd.2]
      _ = κ * (1 - step R.bigTime w₁ (R.logTime p.1)) * (p.1 * ReferenceBounds.ns R.profiles h p) /
          P.E p := by
        unfold axialSlope baseSlope
        rw [show damping T κ (R.logPoint p).1 = κ from damping_eq_constant hT κ ht, hu]
        dsimp only [StockReference.logPoint]
        ring
      _ = _ := by
        unfold ReferenceBounds.p2 Profiles.E
        dsimp only [R, P] at hpf hrf ⊢
        field_simp (disch := cas_nonvanishing)

/-- Up to the analytic endpoint, the continued profile has the same field jet as the reference. -/
private theorem physical_fieldJet_before {p : Point}
    (hp : p ∈ (Input.ofNatural hΛ F).radialDomain.carrier)
    (hx : p.1 ≤ (Input.ofNatural hΛ F).endpoint) :
    let R := ofNatural F hΛ hsmall hδ hδT hP0
    let P := physicalProfiles F hΛ hsmall hδ hδT hP0 (κ := κ) hT hb hw₁ hw₂
    fieldJet P p = fieldJet R.profiles p := by
  let R := ofNatural F hΛ hsmall hδ hδT hP0
  let P := physicalProfiles F hΛ hsmall hδ hδT hP0 (κ := κ) hT hb hw₁ hw₂
  have hf : (fun η ↦ P.f (p.1, η)) = (fun η ↦ R.profiles.f (p.1, η)) := by
    funext η
    exact R.physicalF_before T κ w₁ w₂ hx
  have hu : (fun η ↦ P.U (p.1, η)) = (fun η ↦ R.profiles.U (p.1, η)) := by
    funext η
    exact R.physicalU_before T κ w₁ hx
  have hfη : parameterPartial P.f p = parameterPartial R.profiles.f p := by
    have hd := parameterPartial_hasDerivAt (Input.ofNatural hΛ F).radialDomain P.f_smooth hp
    rw [hf] at hd
    exact hd.unique
        (parameterPartial_hasDerivAt (Input.ofNatural hΛ F).radialDomain R.profiles.f_smooth hp)
  have huη : parameterPartial P.U p = parameterPartial R.profiles.U p := by
    have hd := parameterPartial_hasDerivAt (Input.ofNatural hΛ F).radialDomain P.U_smooth hp
    rw [hu] at hd
    exact hd.unique
        (parameterPartial_hasDerivAt (Input.ofNatural hΛ F).radialDomain R.profiles.U_smooth hp)
  change fieldJet P p = fieldJet R.profiles p
  unfold fieldJet
  rw [show P.f p = R.profiles.f p from congrFun hf p.2,
    show P.U p = R.profiles.U p from congrFun hu p.2, hfη, huη]

/-- Physical control rewritten against the natural endpoint: `U`, `∂_η U`, and `∂_η φ / φ` stay
within `ε` of their values at `X₀`. -/
private theorem physical_endpoint_control {ε : ℝ}
    (hc : (ofNatural F hΛ hsmall hδ hδT hP0).SmallPhysicalControl
      (Icc (-1 : ℝ) 1) 1 ε T κ w₁ w₂)
    {p : Point} (hp : p ∈ continuationRegion (4 / Λ)) :
    let N := Input.ofNatural hΛ F
    let P := physicalProfiles F hΛ hsmall hδ hδT hP0 (κ := κ) hT hb hw₁ hw₂
    |P.U p - N.U (N.endpoint, p.2)| < ε ∧
    |parameterPartial P.U p - parameterPartial N.U (N.endpoint, p.2)| < ε ∧
    |parameterPartial P.f p / P.f p - parameterPartial N.f (N.endpoint, p.2) /
      N.f (N.endpoint, p.2)| < ε := by
  let N := Input.ofNatural hΛ F
  let R := ofNatural F hΛ hsmall hδ hδT hP0
  let P := physicalProfiles F hΛ hsmall hδ hδT hP0 (κ := κ) hT hb hw₁ hw₂
  have hm := ReferenceJetBounds.reference_mem N ((N.endpoint_pos).le.trans hp.1.1) hp.2
  have hme := ReferenceJetBounds.endpoint_mem N hp.2
  have hUi : R.initialU = fun η ↦ N.U (N.endpoint, η) := by
    funext η
    exact N.refU_eq_natural_initial δ le_rfl
  have hLi : R.initialLog = fun η ↦ Real.log (N.f (N.endpoint, η)) := by
    funext η
    exact congrArg Real.log (N.refF_eq_natural_initial δ le_rfl)
  have hu0 := hc.axial_jets p.1 hp.1 p.2 hp.2 0 (by norm_num)
  have hu1 := hc.axial_jets p.1 hp.1 p.2 hp.2 1 le_rfl
  have hl1 := hc.positive_log_jets p.1 hp.1 p.2 hp.2 1 le_rfl (by norm_num)
  change |iteratedDeriv 0 (fun η ↦ P.U (p.1, η) - R.initialU η) p.2| < ε at hu0
  change |iteratedDeriv 1 (fun η ↦ P.U (p.1, η) - R.initialU η) p.2| < ε at hu1
  change |iteratedDeriv 1 (fun η ↦ Real.log (P.f (p.1, η)) - R.initialLog η) p.2| < ε at hl1
  rw [hUi, iteratedDeriv_zero] at hu0
  rw [hUi, ReferenceJetBounds.first_parameter_difference
    (P.U_smooth.contDiffAt (N.radialDomain.isOpen.mem_nhds hm))
    (N.U_smooth.contDiffAt ((NaturalProfile.domain_isOpen N.scale).mem_nhds hme))] at hu1
  have hPf : 0 < P.f p := physicalF_positive F hΛ hsmall hδ hδT hP0 T κ w₁ w₂ hm
    (N.endpoint_pos.le.trans hp.1.1)
  rw [hLi, ReferenceJetBounds.first_log_difference
    (P.f_smooth.contDiffAt (N.radialDomain.isOpen.mem_nhds hm))
    (N.f_smooth.contDiffAt ((NaturalProfile.domain_isOpen N.scale).mem_nhds hme))
    hPf.ne' (N.endpoint_f_pos (original_interval_interior hp.2)).ne'] at hl1
  exact ⟨hu0, hu1, hl1⟩

end PhysicalRamp

/-! ## Uniform logarithmic-to-physical jet conversion -/

/-- Closeness of `log φ` and of `∂_η φ / φ` to the endpoint values gives closeness of `φ` and
`∂_η φ`. -/
private theorem angular_endpoint_transfer (N : ReferencePath.Input) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, ∀ {D : RadialDomain} (P : Profiles D) (p : Point),
      p.2 ∈ Icc (-1 : ℝ) 1 → 0 < P.f p →
      |Real.log (P.f p) - Real.log (N.f (N.endpoint, p.2))| < τ →
      |parameterPartial P.f p / P.f p - parameterPartial N.f (N.endpoint, p.2) /
        N.f (N.endpoint, p.2)| < τ →
      |P.f p - N.f (N.endpoint, p.2)| < ε ∧
      |parameterPartial P.f p - parameterPartial N.f (N.endpoint, p.2)| < ε := by
  obtain ⟨B, _, hb⟩ := endpointLogJet_bound N
  obtain ⟨τ, hτ, ht⟩ := expJet_uniform B hε
  refine ⟨τ, hτ, ?_⟩
  intro D P p hp hPf hv hd
  let z := endpointLogJet N p.2
  let w : ℝ × ℝ := (Real.log (P.f p), parameterPartial P.f p / P.f p)
  have he : ‖w - z‖ < τ := by
    rw [Prod.norm_def, max_lt_iff]
    exact ⟨hv, hd⟩
  have hh := ht z w (hb p.2 hp) he
  have hNf := N.endpoint_f_pos (original_interval_interior hp)
  have hw : expJet w = (P.f p, parameterPartial P.f p) := by
    dsimp [expJet, w]
    rw [Real.exp_log hPf, mul_div_cancel₀ _ hPf.ne']
  have hz : expJet z = (N.f (N.endpoint, p.2), parameterPartial N.f (N.endpoint, p.2)) := by
    dsimp [expJet, z, endpointLogJet]
    rw [Real.exp_log hNf, mul_div_cancel₀ _ hNf.ne']
  rw [hw, hz, Prod.norm_def, max_lt_iff] at hh
  exact hh

/-! ## Parameters and profiles of one common continuation -/

/-- One schedule for the continuation: reference cutoff width `δ`, activation width `t₁`, retained
damping `κ₀`, axial cutoff width, and angular interpolation width, with both final ramps between
`X_b = 100` and `X_i = 110`. -/
structure RampParameters {h j σ Λ C : ℝ} {P0 : ℝ → ℝ}
    {d : AnalyticInputs h j σ P0} (F : NaturalProfile.ProfileFamily d Λ C)
    (hΛ : 0 < Λ) (hsmall : NaturalAxisData.SmallParameters h j)
    (hP0 : ContDiff ℝ ∞ P0) where
  /-- The reference cutoff width `δ`. -/
  refTime : ℝ
  /-- The activation width `t₁`. -/
  actTime : ℝ
  /-- The retained damping `κ₀`. -/
  kappa : ℝ
  /-- The width of the axial cutoff. -/
  widthU : ℝ
  /-- The width of the interpolation of `a` to `4/5`. -/
  widthA : ℝ
  /-- The reference cutoff width is positive. -/
  refTime_pos : 0 < refTime
  /-- Twice the reference cutoff width lies below the reference ramp limit. -/
  refTime_bound : 2 * refTime < ReferencePath.rampLimit
  /-- The activation width is positive. -/
  actTime_pos : 0 < actTime
  /-- The activation width is at most the reference cutoff width. -/
  actTime_le : actTime ≤ refTime
  /-- The retained damping is positive. -/
  kappa_pos : 0 < kappa
  /-- The retained damping is smaller than one. -/
  kappa_lt_one : kappa < 1
  /-- The axial cutoff width is positive. -/
  widthU_pos : 0 < widthU
  /-- The angular-coefficient interpolation width is positive. -/
  widthA_pos : 0 < widthA
  /-- The reference cutoff ends before `X_b`. -/
  before_big : refTime ≤
    (TransitionRamp.ofNatural F hΛ hsmall refTime_pos refTime_bound hP0).bigTime
  /-- Both final ramps end before `X_i`. -/
  finish_before :
    (TransitionRamp.ofNatural F hΛ hsmall refTime_pos refTime_bound hP0).bigTime + widthU + widthA <
      (TransitionRamp.ofNatural F hΛ hsmall refTime_pos refTime_bound hP0).finalTime

namespace RampParameters

variable {h j σ Λ C : ℝ} {P0 : ℝ → ℝ}
    {d : AnalyticInputs h j σ P0} {F : NaturalProfile.ProfileFamily d Λ C}
    {hΛ : 0 < Λ} {hsmall : NaturalAxisData.SmallParameters h j}
    {hP0 : ContDiff ℝ ∞ P0} (r : RampParameters F hΛ hsmall hP0)

/-- The natural reference for the chosen cutoff width. -/
@[expose]
noncomputable def reference : TransitionRamp.StockReference ReferencePath.parameterInterval :=
  TransitionRamp.ofNatural F hΛ hsmall r.refTime_pos r.refTime_bound hP0

/-- The continued profiles for the chosen schedule. -/
noncomputable def profiles : Profiles (ReferencePath.Input.ofNatural hΛ F).radialDomain :=
  TransitionRamp.physicalProfiles F hΛ hsmall r.refTime_pos r.refTime_bound hP0
    (κ := r.kappa) r.actTime_pos r.before_big r.widthU_pos r.widthA_pos

/-- The end `X₀ e^{t₁}` of the first activation collar. -/
noncomputable def startRadius : ℝ := radius r.reference.radius0 r.actTime
/-- The log time at which both final ramps are complete. -/
noncomputable def holdTime : ℝ := r.reference.bigTime + r.widthU + r.widthA
/-- The radius at which both final ramps are complete. -/
noncomputable def holdRadius : ℝ := radius r.reference.radius0 r.holdTime

/-- The continued amplitude is positive. -/
private theorem profiles_positive {p : Point} (hp : p.2 ∈ ReferencePath.parameterInterval)
    (hX : 0 ≤ p.1) :
    0 < r.profiles.f p :=
  TransitionRamp.physicalF_positive F hΛ hsmall r.refTime_pos r.refTime_bound hP0
    r.actTime r.kappa r.widthU r.widthA
    ⟨lt_of_lt_of_le (by norm_num) (mul_nonneg hΛ.le hX), hp⟩ hX

/-- Points at nonnegative radius with `η ∈ [-1, 1]` lie in the domain. -/
private theorem profiles_mem {p : Point} (hp : p.2 ∈ Icc (-1 : ℝ) 1) (hX : 0 ≤ p.1) :
    p ∈ r.reference.domain.carrier :=
  ReferenceJetBounds.reference_mem _ hX hp

/-- The collar end is positive. -/
private theorem startRadius_pos : 0 < r.startRadius :=
  mul_pos r.reference.radius0_pos (Real.exp_pos _)

/-- The hold radius is positive. -/
private theorem holdRadius_pos : 0 < r.holdRadius :=
  mul_pos r.reference.radius0_pos (Real.exp_pos _)

/-- The first collar has positive width. -/
private theorem radius0_lt_start : r.reference.radius0 < r.startRadius := by
  change r.reference.radius0 < r.reference.radius0 * Real.exp r.actTime
  have he : 1 < Real.exp r.actTime := (Real.one_lt_exp_iff).mpr r.actTime_pos
  nlinarith [r.reference.radius0_pos]

/-- The final ramps end before `X_i = 110`. -/
theorem holdRadius_lt_110 : r.holdRadius < (110 : ℝ) := by
  have hfit : r.holdTime < r.reference.finalTime := r.finish_before
  have hm := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hfit) r.reference.radius0_pos
  have hx : r.reference.radius0 * Real.exp r.reference.finalTime = 110 := by
    rw [TransitionRamp.StockReference.finalTime,
        Real.exp_log (div_pos (by norm_num) r.reference.radius0_pos)]
    field_simp [r.reference.radius0_pos.ne']
  rwa [hx] at hm

/-- The first collar ends before the final hold. -/
private theorem start_le_hold : r.startRadius ≤ r.holdRadius := by
  apply mul_le_mul_of_nonneg_left _ r.reference.radius0_pos.le
  apply Real.exp_le_exp.mpr
  have hb : r.refTime ≤ r.reference.bigTime := r.before_big
  dsimp [holdTime]
  linarith [r.actTime_le, r.widthU_pos, r.widthA_pos]

/-- Past the collar, the shear of the continued profile is given by the two ramps applied to the
reference coefficients. -/
theorem physical_shears {p : Point} (hη : p.2 ∈ Icc (-1 : ℝ) 1) (hx : r.startRadius ≤ p.1) :
    shearA r.profiles p =
      (1 - TransitionRamp.step (r.reference.bigTime + r.widthU) r.widthA (r.reference.logTime p.1))
          *
        r.kappa * ReferenceBounds.p1 r.reference.profiles h p +
      (4 / 5 : ℝ) *
          TransitionRamp.step (r.reference.bigTime + r.widthU) r.widthA (r.reference.logTime p.1) ∧
    shearB r.profiles p = r.kappa * (1 - TransitionRamp.step r.reference.bigTime r.widthU
      (r.reference.logTime p.1)) * ReferenceBounds.p2 r.reference.profiles h p *
        (r.reference.profiles.f p / r.profiles.f p) :=
  physical_shear_equations F hΛ hsmall r.refTime_pos r.refTime_bound hP0
    r.actTime_pos r.before_big r.widthU_pos r.widthA_pos
      (original_interval_interior hη) (r.startRadius_pos.trans_le hx)
      (((ReferencePath.Input.ofNatural hΛ F).le_logTime_iff (r.startRadius_pos.trans_le hx)).mpr hx)

/-- On the final hold, `a = 4/5` and `b_s = 0`. -/
private theorem shears_eq_of_holdRadius_le {p : Point} (hη : p.2 ∈ Icc (-1 : ℝ) 1)
    (hx : r.holdRadius ≤ p.1) :
    shearA r.profiles p = 4 / 5 ∧ shearB r.profiles p = 0 := by
  have hy : r.holdTime ≤ r.reference.logTime p.1 :=
    ((ReferencePath.Input.ofNatural hΛ F).le_logTime_iff (r.holdRadius_pos.trans_le hx)).mpr hx
  have hh := r.physical_shears hη (r.start_le_hold.trans hx)
  have hA :
      TransitionRamp.step (r.reference.bigTime + r.widthU) r.widthA (r.reference.logTime p.1) = 1 :=
    TransitionRamp.step_one r.widthA_pos hy
  have hU : TransitionRamp.step r.reference.bigTime r.widthU (r.reference.logTime p.1) = 1 :=
    TransitionRamp.step_one r.widthU_pos (by dsimp [holdTime] at hy; linarith [r.widthA_pos])
  simpa only [hA, hU, sub_self, zero_mul, mul_zero, mul_one, zero_add] using hh

/-- On the final hold, `l = 3/5`. -/
private theorem logSlope_eq_of_holdRadius_le {p : Point} (hη : p.2 ∈ Icc (-1 : ℝ) 1)
    (hx : r.holdRadius ≤ p.1) :
    ReferenceBounds.logSlope r.profiles p = 3 / 5 := by
  rw [logSlope_eq_shear, (r.shears_eq_of_holdRadius_le hη hx).1]
  norm_num

end RampParameters

/-- The first-collar estimates of Proposition B.5 for the chosen activation width and damping:
`P_c - v_s ≥ eₐ`, `P_c > 2 + 1/32`, the quadratic test `(v_s - 2) J_c² < 2 (P_c - v_s)²`, the
relaxed inequality, and `v_s > 2 + 1/16` on an inner collar `y ≤ θ t₁`. -/
noncomputable def InitialActivationBound {h j σ Λ C : ℝ} {P0 : ℝ → ℝ}
    {d : AnalyticInputs h j σ P0} {F : NaturalProfile.ProfileFamily d Λ C}
    {hΛ : 0 < Λ} {hsmall : NaturalAxisData.SmallParameters h j}
    {hP0 : ContDiff ℝ ∞ P0} (r : RampParameters F hΛ hsmall hP0) : Prop :=
  let N := ReferencePath.Input.ofNatural hΛ F
  let L := StressActivation.FromReference.refLog N r.refTime
  let U := StressActivation.FromReference.refAxial N r.refTime
  let I := ActivationStocks.FromReference.initial N r.refTime_pos r.refTime_bound P0 hP0
  ∃ θ > 0, θ ≤ 1 ∧ ∀ y ∈ Ioc (0 : ℝ) r.actTime, ∀ η ∈ Icc (-1 : ℝ) 1,
    activation r.actTime r.kappa y ≤
      ActivationCone.activatedProjection h N.endpoint I L U r.actTime r.kappa (y, η) -
        StressActivation.shearSize r.actTime r.kappa N.endpoint L U (y, η) ∧
    2 + 1 / 32 < ActivationCone.activatedProjection h N.endpoint I L U r.actTime r.kappa (y, η) ∧
    (StressActivation.shearSize r.actTime r.kappa N.endpoint L U (y, η) - 2) *
        ActivationCone.activatedCross h N.endpoint I L U r.actTime r.kappa (y, η) ^ 2 <
      2 * (ActivationCone.activatedProjection h N.endpoint I L U r.actTime r.kappa (y, η) -
        StressActivation.shearSize r.actTime r.kappa N.endpoint L U (y, η)) ^ 2 ∧
    StressActivation.shearSize r.actTime r.kappa N.endpoint L U (y, η) <
      ConeAlgebra.coneBound
        (ActivationCone.activatedProjection h N.endpoint I L U r.actTime r.kappa (y, η))
        (ActivationCone.activatedCross h N.endpoint I L U r.actTime r.kappa (y, η)) ∧
    (y ≤ θ * r.actTime → 2 + 1 / 16 <
      StressActivation.shearSize r.actTime r.kappa N.endpoint L U (y, η))

/-- The quantitative facts for one constructed schedule: reference bounds, damping at most
`κ_*`, stock bounds, stock closeness before the hold, and the four source hypotheses. -/
structure ComparableRamp {h j σ Λ C B : ℝ} {P0 : ℝ → ℝ}
    {d : AnalyticInputs h j σ P0} (E : NaturalEntrance.EntranceProfile d Λ C)
    {hΛ : 0 < Λ} {hsmall : NaturalAxisData.SmallParameters h j}
    {hP0 : ContDiff ℝ ∞ P0} (r : RampParameters E.profile.family hΛ hsmall hP0)
    (c : ComparisonScales) : Prop where
  /-- The bounds of Lemma B.4 for the reference. -/
  reference_bounds :
      ReferenceBounds.ReferenceBoundsOnHold E.profile hΛ r.refTime_pos r.refTime_bound hP0
  /-- The retained damping is at most `κ_*`. -/
  damping_le : r.kappa ≤ c.damping
  /-- The reference coefficients are bounded by the stock bound. -/
  stock_bounds : ∀ p ∈ continuationRegion (4 / Λ), 0 < ReferenceBounds.p1 r.reference.profiles h p ∧
    ReferenceBounds.p1 r.reference.profiles h p ≤ c.bound ∧
    |ReferenceBounds.p2 r.reference.profiles h p| ≤ c.bound ∧
    |ReferenceBounds.p2 r.reference.profiles h p / ReferenceBounds.p1 r.reference.profiles h p| ≤
      c.bound
  /-- Before the hold, the continued coefficients are close to the reference ones. -/
  stock_close : ∀ p ∈ continuationRegion (4 / Λ), p.1 ≤ r.holdRadius →
    |ReferenceBounds.p1 r.profiles h p - ReferenceBounds.p1 r.reference.profiles h p| < c.error ∧
      |ReferenceBounds.p2 r.profiles h p - ReferenceBounds.p2 r.reference.profiles h p| < c.error ∧
      |r.reference.profiles.f p / r.profiles.f p - 1| < c.error
  /-- The four source hypotheses hold with `B + 2`. -/
  source_jets : ∀ p ∈ ReferenceJetBounds.holdRegion,
    |Λ * (r.profiles.U p - NaturalAxisData.U j p.2)| ≤ B + 2 ∧
    |Λ * (r.profiles.Ubar p - NaturalAxisData.U j p.2)| ≤ B + 2 ∧
    |Λ * (average (parameterPartial r.profiles.U) p - 4)| ≤ B + 2 ∧
    |parameterPartial r.profiles.f p / r.profiles.f p - Λ * realGradient h j σ p.2| ≤ B + 2

/-- One schedule satisfying the comparison, the first-collar estimates, and logarithmic control of
any extra order `N` and tolerance `ε`. The extra tolerance is intersected with the cone
tolerances, so later matching reuses this schedule. -/
private theorem exists_comparable_ramp {h j σ Λ C B K r0 : ℝ} {P0 : ℝ → ℝ}
    {d : AnalyticInputs h j σ P0} (E : NaturalEntrance.EntranceProfile d Λ C)
    (hΛ : 0 < Λ) (hΛ1 : 1 ≤ Λ) (hC : 1 ≤ C) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hsmall : NaturalAxisData.SmallParameters h j) (hP0 : ContDiff ℝ ∞ P0)
    (hr0 : 0 < r0)
    (href : ∀ δ : ℝ, ∀ hδ : 0 < δ, δ < r0 →
      ∃ hδT : 2 * δ < ReferencePath.rampLimit,
        ReferenceBounds.ReferenceBoundsOnHold E.profile hΛ hδ hδT hP0 ∧
        ReferenceJetBounds.JetBounds h j σ Λ C B K
          ((ReferencePath.Input.ofNatural hΛ E.profile.family).refF δ)
          ((ReferencePath.Input.ofNatural hΛ E.profile.family).refU δ))
    (Nextra : ℕ) {εextra : ℝ} (hεextra : 0 < εextra) :
    ∃ r : RampParameters E.profile.family hΛ hsmall hP0, ∃ c : ComparisonScales,
      ComparableRamp (B := B) E r c ∧ InitialActivationBound r ∧
      r.reference.SmallLogControl (Icc (-1 : ℝ) 1) Nextra εextra
        r.actTime r.kappa r.widthU r.widthA := by
  let N := ReferencePath.Input.ofNatural hΛ E.profile.family
  obtain ⟨c, hcompare⟩ := prepare_stock_comparison E hΛ hΛ1 hC hB hK hsmall hP0
  let εF := c.fieldTolerance / 4
  have hεF : 0 < εF := div_pos c.fieldTolerance_pos (by norm_num)
  let εU := min εF (1 / (4 * Λ))
  have hεU : 0 < εU := lt_min hεF (one_div_pos.mpr (mul_pos (by norm_num) hΛ))
  obtain ⟨τ, hτ, hang⟩ := angular_endpoint_transfer N hεF
  let εA := min εU (min τ (1 / 4 : ℝ))
  have hεA : 0 < εA := lt_min hεU (lt_min hτ (by norm_num))
  have hAU : εA ≤ εU := min_le_left _ _
  have hAτ : εA ≤ τ := (min_le_right _ _).trans (min_le_left _ _)
  have hA4 : εA ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨rE, hrE, hend⟩ := reference_endpoint_control N hεU hεF (by norm_num : (0 : ℝ) < 1 / 4)
  let rmin := min r0 (min c.referenceRadius rE)
  have hrmin : 0 < rmin := lt_min hr0 (lt_min c.referenceRadius_pos hrE)
  let δ := rmin / 2
  have hδ : 0 < δ := div_pos hrmin (by norm_num)
  have hδmin : δ < rmin := by dsimp [δ]; linarith
  obtain ⟨hdr0, hdrc, hdrE⟩ : δ < r0 ∧ δ < c.referenceRadius ∧ δ < rE := by
    simpa only [rmin, lt_min_iff] using hδmin
  obtain ⟨hδT, hRef, hJet⟩ := href δ hδ hdr0
  obtain ⟨hEnd, hEndLog⟩ := hend δ hδ hdrE
  obtain ⟨hStocks, hTransfer⟩ := hcompare δ hδ hdrc hδT hRef hJet
  let R := TransitionRamp.ofNatural E.profile.family hΛ hsmall hδ hδT hP0
  have hb : δ ≤ R.bigTime := (N.le_logTime_iff (by norm_num : (0 : ℝ) < 100)).mpr
    ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : δ ≤ 2 * δ))
      N.endpoint_pos.le).trans (N.freeze_before_Xbig hΛ1 hδT).le)
  obtain ⟨Tstar, θ, hTstar, _, hθ, hθ1, hInitial⟩ :=
    ActivationCone.natural_initial_activation hΛ E hP0 hsmall hδ hδT
  let εall := min εA εextra
  have hεall : 0 < εall := lt_min hεA hεextra
  obtain ⟨T0, hT0, κ0, hκ0, w0, hw0, hT0δ, hκ01, _, hControls⟩ :=
    TransitionRamp.exists_joint_small_control E.profile.family hΛ hsmall hδ hδT hP0
      isCompact_Icc original_interval_interior (max Nextra 1) hεall hb
  let T := min T0 Tstar / 2
  have hT : 0 < T := div_pos (lt_min hT0 hTstar) (by norm_num)
  obtain ⟨hTT0, hTTstar⟩ := lt_min_iff.mp (half_lt_self (lt_min hT0 hTstar))
  let κ := min κ0 c.damping / 2
  have hκ : 0 < κ := div_pos (lt_min hκ0 c.damping_pos) (by norm_num)
  obtain ⟨hκκ0, hκc⟩ := lt_min_iff.mp (half_lt_self (lt_min hκ0 c.damping_pos))
  have hκ1 : κ < 1 := hκκ0.trans hκ01
  let w := w0 / 2
  have hw : 0 < w := div_pos hw0 (by norm_num)
  have hww0 : w < w0 := half_lt_self hw0
  have hJoint := hControls T ⟨hT, hTT0⟩ κ ⟨hκ.le, hκκ0⟩ w ⟨hw, hww0⟩ w ⟨hw, hww0⟩
  have hAll : R.SmallPhysicalControl (Icc (-1 : ℝ) 1) (max Nextra 1) εall T κ w w := hJoint.2
  have h1 : 1 ≤ max Nextra 1 := le_max_right _ _
  have hOne : R.SmallPhysicalControl (Icc (-1 : ℝ) 1) 1 εA T κ w w :=
    ⟨hAll.finish_before,
      fun X hX η hη k hk ↦ (hAll.axial_jets X hX η hη k (hk.trans h1)).trans_le (min_le_left _ _),
      fun X hX η hη k hk hk0 ↦
        (hAll.positive_log_jets X hX η hη k (hk.trans h1) hk0).trans_le (min_le_left _ _),
      fun X hX η hη ↦ (hAll.log_value X hX η hη).trans_le (min_le_left _ _)⟩
  let r : RampParameters E.profile.family hΛ hsmall hP0 := {
    refTime := δ, actTime := T, kappa := κ, widthU := w, widthA := w
    refTime_pos := hδ, refTime_bound := hδT, actTime_pos := hT
    actTime_le := hTT0.le.trans hT0δ, kappa_pos := hκ, kappa_lt_one := hκ1
    widthU_pos := hw, widthA_pos := hw, before_big := hb, finish_before := hAll.finish_before }
  let P := r.profiles
  let Q := r.reference.profiles
  have tri {x y z a b : ℝ} (hx : |x - z| < a) (hy : |y - z| < b) : |x - y| < a + b :=
    (abs_sub_le x z y).trans_lt (by rw [abs_sub_comm z y]; exact add_lt_add hx hy)
  have hUscale : εU + εU ≤ 1 / Λ := by
    have hu : εU ≤ (1 / Λ) / 4 := (min_le_right _ _).trans_eq (by ring)
    linarith [one_div_pos.mpr hΛ]
  have hFraw : εF + εF < c.fieldTolerance := by dsimp [εF]; linarith [c.fieldTolerance_pos]
  have hUraw : εU + εU < c.fieldTolerance := by linarith [(min_le_left _ _ : εU ≤ εF)]
  have hAct (p : Point) (hp : p ∈ continuationRegion (4 / Λ)) :=
    physical_endpoint_control E.profile.family hΛ hsmall hδ hδT hP0 hT hb hw hw hOne hp
  have hBefore (p : Point) (hp : p ∈ ReferenceJetBounds.holdRegion) (hx : p.1 ≤ 4 / Λ) :
      fieldJet P p = fieldJet Q p :=
    physical_fieldJet_before E.profile.family hΛ hsmall hδ hδT hP0 hT hb hw hw
      (r.profiles_mem hp.2 hp.1.1) hx
  have hGlobal (p : Point) (hp : p ∈ ReferenceJetBounds.holdRegion) :
      |P.U p - Q.U p| ≤ 1 / Λ ∧
      |parameterPartial P.U p - parameterPartial Q.U p| ≤ 1 / Λ ∧
      |parameterPartial P.f p / P.f p - parameterPartial Q.f p / Q.f p| ≤ 1 := by
    by_cases hx : p.1 ≤ 4 / Λ
    · have hh := hBefore p hp hx
      simp only [show P.U p = Q.U p from congrFun hh 1, show P.f p = Q.f p from congrFun hh 0,
        show parameterPartial P.U p = parameterPartial Q.U p from congrFun hh 3,
        show parameterPartial P.f p = parameterPartial Q.f p from congrFun hh 2, sub_self, abs_zero]
      exact ⟨(one_div_pos.mpr hΛ).le, (one_div_pos.mpr hΛ).le, zero_le_one⟩
    · have hps : p ∈ continuationRegion (4 / Λ) := ⟨⟨(le_of_not_ge hx), hp.1.2⟩, hp.2⟩
      have ha := hAct p hps
      exact ⟨(tri (ha.1.trans_le hAU) (hEnd.U_value p hps.1.1 hp.2)).le.trans hUscale,
        (tri (ha.2.1.trans_le hAU) (hEnd.U_parameter p hps.1.1 hp.2)).le.trans hUscale,
        (tri (ha.2.2.trans_le hA4) (hEndLog p hps.1.1 hp.2)).le.trans (by norm_num)⟩
  have hPrefix (p : Point) (hp : p ∈ ReferenceJetBounds.holdRegion) (hxend : p.1 ≤ r.holdRadius) :
      ‖fieldJet P p - fieldJet Q p‖ < c.fieldTolerance := by
    by_cases hx : p.1 ≤ 4 / Λ
    · rw [hBefore p hp hx, sub_self, norm_zero]
      exact c.fieldTolerance_pos
    · have hps : p ∈ continuationRegion (4 / Λ) := ⟨⟨le_of_not_ge hx, hp.1.2⟩, hp.2⟩
      have ha := hAct p hps
      have hl : |Real.log (P.f p) - Real.log (N.f (N.endpoint, p.2))| < εA := by
        have hh := hOne.log_value p.1 ⟨hps.1.1, hxend⟩ p.2 hp.2
        rwa [show R.initialLog p.2 = Real.log (N.f (N.endpoint, p.2)) from
          congrArg Real.log (N.refF_eq_natural_initial δ le_rfl)] at hh
      have hf := hang P p hp.2 (r.profiles_positive (original_interval_interior hp.2) hp.1.1)
        (hl.trans_le hAτ) (ha.2.2.trans_le hAτ)
      refine (pi_norm_lt_iff c.fieldTolerance_pos).2 fun i ↦ ?_
      rw [Real.norm_eq_abs]
      fin_cases i
      exacts [(tri hf.1 (hEnd.f_value p hps.1.1 hp.2)).trans hFraw,
        (tri (ha.1.trans_le hAU) (hEnd.U_value p hps.1.1 hp.2)).trans hUraw,
        (tri hf.2 (hEnd.f_parameter p hps.1.1 hp.2)).trans hFraw,
        (tri (ha.2.1.trans_le hAU) (hEnd.U_parameter p hps.1.1 hp.2)).trans hUraw]
  refine ⟨r, c, ⟨hRef, hκc.le, hStocks, ?_, ?_⟩,
    ⟨θ, hθ, hθ1, fun y hy η hη ↦ hInitial T ⟨hT, hTTstar.le⟩ κ ⟨hκ, hκ1⟩ y hy η hη⟩,
    TransitionRamp.StockReference.SmallLogControl.mono R hJoint.1 (le_max_left _ _)
      (min_le_right _ _)⟩
  -- The pressures agree through `P0`: a bare `rfl` makes the kernel compare the two profiles,
  -- which does not end when the bodies of Mathlib's definitions are visible.
  · exact fun p hp hendp ↦ hTransfer P ((show P.pressure0 = P0 from rfl).trans rfl) p hp
      (r.profiles_mem hp.2 ((div_pos (by norm_num) hΛ).le.trans hp.1.1))
      fun t ht ↦ hPrefix (t, p.2) ⟨⟨ht.1, ht.2.trans hp.1.2⟩, hp.2⟩ (ht.2.trans hendp)
  · exact fun p hp ↦ nearby_source_jets P Q hΛ hJet (fun q hq ↦ (hGlobal q hq).1)
      (fun q hq ↦ (hGlobal q hq).2.1) (fun q hq ↦ (hGlobal q hq).2.2)
      hp (r.profiles_mem hp.2 hp.1.1)

/-! ## Cone comparison followed by the lag barrier -/

/-- Between the collar and the hold radius, the comparison makes the continued profile relaxed. -/
private theorem comparable_relaxed_before_hold {h j σ Λ C B : ℝ} {P0 : ℝ → ℝ}
    {d : AnalyticInputs h j σ P0} (E : NaturalEntrance.EntranceProfile d Λ C)
    {hΛ : 0 < Λ} {hsmall : NaturalAxisData.SmallParameters h j}
    {hP0 : ContDiff ℝ ∞ P0}
    (r : RampParameters E.profile.family hΛ hsmall hP0) (c : ComparisonScales)
    (hc : ComparableRamp (B := B) E r c) {p : Point}
    (hp : p ∈ continuationRegion (4 / Λ))
    (hstart : r.startRadius ≤ p.1) (hend : p.1 ≤ r.holdRadius) :
    IsRelaxed r.profiles h p := by
  have hX := r.startRadius_pos.trans_le hstart
  have hpH : p ∈ ReferenceJetBounds.holdRegion := ⟨⟨hX.le, hp.1.2⟩, hp.2⟩
  have hs := r.physical_shears hp.2 hstart
  have hclose := hc.stock_close p hp hend
  have hrefcone : (9 / 4 : ℝ) < ReferenceBounds.p1 r.reference.profiles h p +
      ReferenceBounds.p2 r.reference.profiles h p ^ 2 /
          ReferenceBounds.p1 r.reference.profiles h p :=
    hc.reference_bounds.cone_margin p hpH hp.1.1
  have hlarge : r.reference.bigTime ≤ r.reference.logTime p.1 →
      3 ≤ ReferenceBounds.p1 r.reference.profiles h p := by
    intro hy
    change Real.log (100 / r.reference.radius0) ≤ Real.log (p.1 / r.reference.radius0) at hy
    have hd := (Real.log_le_log_iff (div_pos (by norm_num) r.reference.radius0_pos)
      (div_pos hX r.reference.radius0_pos)).mp hy
    have h100 : (100 : ℝ) ≤ p.1 := (div_le_div_iff_of_pos_right r.reference.radius0_pos).mp hd
    have hh := reference_first_lower E hΛ r.refTime_pos r.refTime_bound hP0 hsmall
      hc.reference_bounds hpH hX
    change (6 / 5 : ℝ) * p.1 ≤ ReferenceBounds.p1 r.reference.profiles h p at hh
    linarith
  unfold IsRelaxed
  rw [hs.1, hs.2]
  exact two_ramp_relaxed c r.kappa_pos hc.damping_le r.widthU_pos r.widthA_pos
    (hc.stock_bounds p hp).1 (hc.stock_bounds p hp).2.1 (hc.stock_bounds p hp).2.2.1
    (hc.stock_bounds p hp).2.2.2 hclose.1 hclose.2.1 hclose.2.2 hrefcone.le hlarge

/-- On `[X_hold, 110]`, `p₁ > 2` for the continued profile, by the hold barrier. -/
private theorem two_lt_p1_of_comparableRamp {h j σ Λ C B X η : ℝ} {P0 : ℝ → ℝ}
    {d : AnalyticInputs h j σ P0} (E : NaturalEntrance.EntranceProfile d Λ C)
    {hΛ : 0 < Λ} {hsmall : NaturalAxisData.SmallParameters h j}
    {hP0 : ContDiff ℝ ∞ P0}
    (r : RampParameters E.profile.family hΛ hsmall hP0) (c : ComparisonScales)
    (hc : ComparableRamp (B := B) E r c)
    (hsource : HoldSourceControl h j σ Λ (B + 2))
    (hη : η ∈ Icc (-1 : ℝ) 1) (hX : X ∈ Icc r.holdRadius (110 : ℝ)) :
    2 < ReferenceBounds.p1 r.profiles h (X, η) := by
  have hr0 : 4 / Λ ≤ r.holdRadius := r.radius0_lt_start.le.trans r.start_le_hold
  have hp0 : (r.holdRadius, η) ∈ continuationRegion (4 / Λ) :=
    ⟨⟨hr0, r.holdRadius_lt_110.le⟩, hη⟩
  have hi := comparable_relaxed_before_hold E r c hc hp0 r.start_le_hold le_rfl
  have hinit : 2 < ReferenceBounds.p1 r.profiles h (r.holdRadius, η) := by
    have hp := hi.projection_positive
    change 2 < projection _ _ _ _ at hp
    rw [(r.shears_eq_of_holdRadius_le hη (le_rfl : r.holdRadius ≤ r.holdRadius)).2] at hp
    simpa only [projection, zero_div, mul_zero, add_zero] using hp
  have h100 : (100 : ℝ) < r.holdRadius := by
    have he : r.reference.bigTime < r.holdTime := by
      dsimp [RampParameters.holdTime]; linarith [r.widthU_pos, r.widthA_pos]
    have hm := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr he) r.reference.radius0_pos
    have hx : r.reference.radius0 * Real.exp r.reference.bigTime = 100 := by
      rw [TransitionRamp.StockReference.bigTime,
          Real.exp_log (div_pos (by norm_num) r.reference.radius0_pos)]
      field_simp [r.reference.radius0_pos.ne']
    rwa [hx] at hm
  apply profile_hold_barrier r.profiles (by linarith) hX.1
    (NaturalAxisData.L_pos hsmall hη) (NaturalEntrance.L_le_one (NaturalAxisRange.ofSmall hsmall) η)
    (fun t ht ↦ r.profiles_mem hη (r.holdRadius_pos.le.trans ht.1))
    (fun t ht ↦
        r.profiles_positive (original_interval_interior hη) (r.holdRadius_pos.le.trans ht.1))
    (fun t ht ↦ r.logSlope_eq_of_holdRadius_le hη ht.1) ?_ hinit
  intro t ht
  have hp : (t, η) ∈ ReferenceJetBounds.holdRegion :=
    ⟨⟨r.holdRadius_pos.le.trans ht.1, ht.2.trans hX.2⟩, hη⟩
  obtain ⟨hu, hv, hvη, hg⟩ := hc.source_jets (t, η) hp
  have hq := hsource r.profiles (t, η) hη (r.logSlope_eq_of_holdRadius_le hη ht.1) hu hv hvη hg
  linarith

/-- The continued profile is relaxed on `[X₀ e^{t₁}, 110]`. -/
private theorem comparable_relaxed {h j σ Λ C B : ℝ} {P0 : ℝ → ℝ}
    {d : AnalyticInputs h j σ P0} (E : NaturalEntrance.EntranceProfile d Λ C)
    {hΛ : 0 < Λ} {hsmall : NaturalAxisData.SmallParameters h j}
    {hP0 : ContDiff ℝ ∞ P0}
    (r : RampParameters E.profile.family hΛ hsmall hP0) (c : ComparisonScales)
    (hc : ComparableRamp (B := B) E r c)
    (hsource : HoldSourceControl h j σ Λ (B + 2))
    {p : Point} (hη : p.2 ∈ Icc (-1 : ℝ) 1) (hX : p.1 ∈ Icc r.startRadius (110 : ℝ)) :
    IsRelaxed r.profiles h p := by
  by_cases hend : p.1 ≤ r.holdRadius
  · exact comparable_relaxed_before_hold E r c hc
      ⟨⟨r.radius0_lt_start.le.trans hX.1, hX.2⟩, hη⟩ hX.1 hend
  · have hhold : r.holdRadius ≤ p.1 := (lt_of_not_ge hend).le
    have hfirst := two_lt_p1_of_comparableRamp E r c hc hsource hη ⟨hhold, hX.2⟩
    have hs := r.shears_eq_of_holdRadius_le hη hhold
    unfold IsRelaxed
    rw [hs.1, hs.2]
    exact zero_axial_relaxed (by norm_num) (by norm_num) hfirst

/-! ## The complete ordered existence statement -/

/-- The output of Proposition B.5 for fixed order `N` and tolerance `ε`: a schedule with
first-collar estimates, the relaxed condition up to `X_i = 110`, `p₁ > 2` on the hold, and
logarithmic control. -/
structure ContinuationWitness {h j σ Λ C : ℝ} {P0 : ℝ → ℝ}
    {d : AnalyticInputs h j σ P0} (E : NaturalEntrance.EntranceProfile d Λ C)
    (hΛ : 0 < Λ) (hsmall : NaturalAxisData.SmallParameters h j)
    (hP0 : ContDiff ℝ ∞ P0) (N : ℕ) (ε : ℝ) where
  /-- The schedule. -/
  parameters : RampParameters E.profile.family hΛ hsmall hP0
  /-- The first-collar estimates. -/
  initial_activation : InitialActivationBound parameters
  /-- The relaxed condition from the collar end to `X_i`. -/
  relaxed : ∀ p : Point, p.2 ∈ Icc (-1 : ℝ) 1 →
    p.1 ∈ Icc parameters.startRadius (110 : ℝ) → IsRelaxed parameters.profiles h p
  /-- `p₁ > 2` on the hold. -/
  final_first : ∀ X ∈ Icc parameters.holdRadius (110 : ℝ), ∀ η ∈ Icc (-1 : ℝ) 1,
    2 < ReferenceBounds.p1 parameters.profiles h (X, η)
  /-- Logarithmic control of order `N` and tolerance `ε`. -/
  logarithmic_control : parameters.reference.SmallLogControl (Icc (-1 : ℝ) 1) N ε
    parameters.actTime parameters.kappa parameters.widthU parameters.widthA

/-- Proposition B.5: after `Λ ≥ M` and then `C ≥ C₀` are fixed, the entrance profile admits, for
each order and tolerance, a continuation to `X_i = 110` which is relaxed after the first collar and
has `a = 4/5`, `D_X U = 0`, and `p₁ > 2` at the end. -/
theorem exists_continuation {h j σ ν : ℝ} {P0 : ℝ → ℝ}
    (d : AnalyticInputs h j σ P0) (hsmall : NaturalAxisData.SmallParameters h j)
    (hσ : 0 < σ) (hP0 : ContDiff ℝ ∞ P0) (hν : 0 < ν)
    (hcut : ∀ η ∈ Icc (-1 : ℝ) 1, |NaturalAxisData.Z h j P0 η| ≤ ν →
      99 / 100 < NaturalAxisData.chi h j σ η) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ Λ : ℝ, ∀ hΛ : 0 < Λ, M ≤ Λ →
      ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ C : ℝ, C0 ≤ C →
        ∃ E : NaturalEntrance.EntranceProfile d Λ C,
          ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → Nonempty (ContinuationWitness E hΛ hsmall hP0 N ε) := by
  obtain ⟨B, M, hB, hM, hprep⟩ := ordered_reference_preparation d hsmall hσ hP0 hν hcut
  refine ⟨M, hM, fun Λ hΛ hMΛ ↦ ?_⟩
  obtain ⟨hsource, C0, K, hC0, hK, hprofiles⟩ := hprep Λ hΛ hMΛ
  refine ⟨C0, hC0, fun C hC ↦ ?_⟩
  obtain ⟨E, r0, hr0, href⟩ := hprofiles C hC
  refine ⟨E, fun N ε hε ↦ ?_⟩
  obtain ⟨r, c, hc, hinit, hlog⟩ := exists_comparable_ramp E hΛ (hM.trans hMΛ)
    (hC0.trans hC) (zero_lt_one.trans hB).le hK.le hsmall hP0 hr0 href N hε
  refine ⟨{
    parameters := r
    initial_activation := hinit
    relaxed := fun p hη hX ↦ comparable_relaxed E r c hc hsource hη hX
    final_first := fun X hX η hη ↦ two_lt_p1_of_comparableRamp E r c hc hsource hη hX
    logarithmic_control := hlog }⟩

/-! ## Exact data passed to the shape transition -/

namespace RampParameters

variable {h j σ Λ C : ℝ} {P0 : ℝ → ℝ}
    {d : AnalyticInputs h j σ P0} {F : NaturalProfile.ProfileFamily d Λ C}
    {hΛ : 0 < Λ} {hsmall : NaturalAxisData.SmallParameters h j}
    {hP0 : ContDiff ℝ ∞ P0} (r : RampParameters F hΛ hsmall hP0)

/-- On the activation collar, the continued fields coincide with the activation fields of
`StressActivation`. -/
theorem initial_fields {p : Point} (hη : p.2 ∈ ReferencePath.parameterInterval)
    (hX : p.1 ≤ (ReferencePath.Input.ofNatural hΛ F).endpoint * Real.exp r.refTime) :
    r.profiles.f p = StressActivation.FromReference.f (ReferencePath.Input.ofNatural hΛ F)
      r.actTime r.kappa r.refTime p ∧
    r.profiles.U p = StressActivation.FromReference.U (ReferencePath.Input.ofNatural hΛ F)
      r.actTime r.kappa r.refTime p :=
  TransitionRamp.physical_fields_eq_activation F hΛ hsmall r.refTime_pos r.refTime_bound hP0
    r.actTime_pos r.before_big r.widthU_pos r.widthA_pos hη hX

end RampParameters

end NavierStokes.ActivationContinuation
