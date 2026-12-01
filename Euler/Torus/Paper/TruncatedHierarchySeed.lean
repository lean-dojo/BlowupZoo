/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperTruncatedHierarchySeed.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Launch.LaterWaveHierarchyInput
public import Euler.Torus.Paper.TruncatedHierarchyBounds

/-!
# The seed on the envelope, from the wave prescribed at the origin

## Motivation

Does the wave prescribed at the origin extend to a seed that stays close to it nearby?
In Subsection 5.1 of the paper the wave of a step is prescribed at the origin only: a solution
`a(t, 0)` of the seed equation along the fixed particle, perpendicular to the wave vector. At
the other labels the seed is defined by solving the seed equation (3.2) from the projection
(5.4) of the central amplitude onto the plane perpendicular to `κ(t₀, a)`. Lemma 5.3 then says
that on the envelope the seed stays within a factor two of its value at the origin and that
`κ·Ma > 0`, which is (5.19). This module proves that this seed exists for every parent with the
hypotheses of Subsection 5.1 and has what the expansion needs: the properties (5.19), joint
smoothness, and evenness in the label. Theorem 5.6 and Lemmas 5.8 to 5.10 start from it.

## The idea

At each label the seed equation is a linear ordinary differential equation with smooth
coefficients, so the solution from the projected datum exists on `[t₀, T]` and depends smoothly
on the label. The coefficients at a label `a` differ from those at the origin by at most
`C D^C |a|`, because their label derivatives are bounded by powers of `D`. In coordinates of a
fixed plane the difference between the seed at `a` and the seed at the origin solves the
equation at the origin with a small source and small initial value, and the first condition
of (5.5) bounds its growth against the seed itself. So the relative difference is at most
`C D^C |a|`, which is below one half once the radius `ℓ = D⁻ᵃ` is small. The same closeness
gives the sign of `κ·Ma` from the second condition of (5.5). The parent is odd, so its flow
fixes the origin and the coefficients are even in the label; the datum is even, hence so is
the seed.

## Main results

* **family** `TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_localizedSeed`:
  there is `A ≥ 3` such that for every odd parent with the hypotheses of Subsection 5.1 (numbers
  `D`, `λ`), every `0 ≤ t₀ < T`, every `a ≥ A` with `ℓ = D⁻ᵃ`, and every central wave with
  `|κ(t₀, 0)| = λ` that satisfies the two conditions (5.5) with `D`, there is a seed on the
  envelope of radius `ℓ` (`TorusEuler.LocalizedAmplitude.SeedOn`): it equals the central
  amplitude at the origin, starts from the projection (5.4), solves the seed equation at every
  label, is perpendicular to `κ`, and for `|a| ≤ 2ℓ` satisfies
  `½ |a(t, 0)| ≤ |a(t, a)| ≤ 2 |a(t, 0)|` and `κ·Ma > 0`. Moreover it is smooth on `[t₀, T] × ℝ³`
  and even in the label, with `2ℓ < 1/2`.

## Relations

The seed is `TorusEuler.LocalizedAmplitude.exists_seedOn_of_parent_bounds`
(`Euler.Torus.Amplification.LocalizedSeed`) applied with the derivative bounds
`TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_velocityJetBounds`
(`Euler.Torus.Paper.TruncatedHierarchyBounds`); its smoothness and evenness are
`TorusEuler.LocalizedAmplitude.SeedOn.hierarchyRegularity_of_parent`
(`Euler.Torus.Launch.LaterWaveHierarchyInput`). `Euler.Torus.Paper.HierarchyConstruction` and
`Euler.Torus.Paper.GenericWaveSwitchDepth` use the theorem to state Theorem 5.6 from the
central wave. The clause (5.19) in the form of the paper is
`TorusEuler.LocalizedAmplitude.paper_hierarchy_near_seed` (`Euler.Torus.Paper.HierarchyInverse`).
Neither main theorem uses this module: the induction builds the seeds of its own steps from
the same working theorem.

## What stays open

The two conditions (5.5) on the central wave are hypotheses; Section 6 supplies them. The
statement contains a rate `r ≥ 0` of a switch only as a parameter of the regularity record; the
seed does not depend on it. The radius exponent is any `a ≥ A`, with `A` not computed, and the
constant `Cseed` of the closeness to the center is an explicit function of `D` that is not
bounded here.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent

open LocalizedAmplitude

set_option maxHeartbeats 2000000 in
/-- One width threshold gives the actual localized seed for the prescribed
central wave. The seed shares the parent carrier and has the smoothness
and evenness needed by the switched hierarchy.

Statement. There is `A ≥ 3` with the following property. Let `data` be the hypotheses of
Subsection 5.1 for a parent `U` with the numbers `D`, `freq`, and let `U` be odd. Let `0 ≤ t₀ < T`,
`r ≥ 0`, `a ≥ A`, `ℓ = D⁻ᵃ`, `h = freq^(-1/2)`, `M = (∇U)∘X` and `κ = (D_aX)⁻ᵀ k`. Assume
`|κ(t₀, 0)| = freq` and the two conditions (5.5) for `center` at the origin with the constant `D`.
Then there are a constant `Cseed` and a seed `w` on the envelope of radius `ℓ` with central value
`center` (a record `SeedOn`, which contains the seed equation, the projected datum (5.4),
transversality and the bounds (5.19) for `|a| ≤ 2ℓ`), such that `w` is smooth on `[t₀, T] × ℝ³`,
the envelope fits in the cell (`2ℓ < 1/2`), `0 < h ≤ 1`, and the amplitude is even in the label at
every time of `[t₀, T]`.

Use. `exists_paper_hierarchy_depth_from_center` and the version for every smooth switch take
the seed from here, so that Theorem 5.6 starts from the central wave alone.

Proof. The parent is odd, so its flow fixes the origin and the central conditions can be read
along the fixed particle. The time-zero vector `k` is recovered from `κ(t₀, 0)` by the
deformation, and it is nonzero because `freq ≥ 1`. The working theorem then gives the seed, and
the regularity of the flow gives its smoothness and evenness. -/
theorem exists_localizedSeed :
    ∃ A : ℕ, 3 ≤ A ∧
      ∀ {U : Velocity} {X : ℝ → Velocity} {p : Pressure} {T t₀ D freq r : ℝ}
        {hT : 0 < T} {k : Vec3} {center : ℝ → Vec3} {d : ParentGeometry hT U X k},
        TruncatedHierarchyParent d p D freq →
        (∀ t ∈ Icc 0 T, Function.Odd (U t)) →
        0 ≤ t₀ → t₀ < T → 0 ≤ r →
        ∀ a : ℕ, A ≤ a →
        let ℓ := (D ^ a)⁻¹;
        let h := freq ^ (-1 / 2 : ℝ);
        let M (t : ℝ) (x : Vec3) := fderiv ℝ (U t) (X 0 t x);
        let κ (t : ℝ) (x : Vec3) := labelWaveVector X 0 x k t;
        ‖κ t₀ 0‖ = freq →
        CenterWaveOn (fun t => M t 0) (fun t => κ t 0) center t₀ T D →
        ∃ Cseed : ℝ, ∃ w : SeedOn M κ center t₀ T ℓ D Cseed,
          w.HierarchyRegularity r h ∧ ∀ t ∈ Icc t₀ T, Function.Even (w.amplitude t) := by
  -- the derivative bounds of the parent, and the seed for a parent with such bounds
  obtain ⟨V, hV, hVelocity⟩ := exists_velocityJetBounds
  obtain ⟨C, A, _, hA, hSeed⟩ := exists_seedOn_of_parent_bounds V hV
  refine ⟨A, hA, ?_⟩
  intro U X p T t₀ D freq r hT k center d data hOdd ht₀ htT hr a ha ℓ h M κ hFreq hCenter
  have hD : 1 ≤ D := one_le_two.trans data.scale_ge_two
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hVel := hVelocity data
  have hℓ : 0 < ℓ := inv_pos.mpr (pow_pos hDpos _)
  have hWidth {j : ℕ} (hj : j ≤ a) : ℓ ≤ (D ^ j)⁻¹ :=
    inv_anti₀ (pow_pos hDpos _) (pow_le_pow_right₀ hD hj)
  -- the envelope of radius `2ℓ` fits inside the cell
  have hfit : 2 * ℓ < 1 / 2 := by
    have hCube : (2 : ℝ) ^ 3 ≤ D ^ 3 := pow_le_pow_left₀ zero_le_two data.scale_ge_two 3
    have hEighth : ℓ ≤ (1 / 8 : ℝ) := (hWidth (hA.trans ha)).trans (by
      simpa only [show ((2 : ℝ) ^ 3)⁻¹ = 1 / 8 by norm_num] using
        inv_anti₀ (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 3) hCube)
    linarith only [hEighth]
  have hU₂ : ContDiffOn ℝ 2 (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) :=
    data.velocity_smooth.of_le (by simp)
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have hStart : t₀ ∈ Icc 0 T := ⟨ht₀, htT.le⟩
  obtain ⟨L, hL⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT
    (hU₂.of_le (by norm_num)) data.velocity_periodic
  -- the flow of an odd velocity fixes the origin
  have hFix (t : ℝ) (ht : t ∈ Icc 0 T) : X 0 t (0 : Vec3) = 0 := by
    have he := data.flow.odd hL hOdd h0 ht (0 : Vec3)
    rw [neg_zero] at he
    ext i
    have hi := congrArg (fun y : Vec3 => y i) he
    simp only [PiLp.neg_apply] at hi
    simpa only [PiLp.zero_apply] using (show (X 0 t 0) i = 0 by linarith)
  have hCenterAtOrigin : CenterWaveOn (fun t => fderiv ℝ (U t) (0 : Vec3))
      (fun t => κ t 0) center t₀ T D :=
    hCenter.congr_gradient (fun t ht => by simp only [M, hFix t ⟨ht₀.trans ht.1, ht.2⟩])
  have hInverse := (data.flow.labelDerivative_inverse hT hU₂ data.velocity_periodic h0 hStart
    (0 : Vec3)).1
  -- the time-zero vector `k` is `(D_aX)ᵀ κ` at the origin and the activation time
  have hLaunch : (fderiv ℝ (X 0 t₀) (0 : Vec3)).adjoint (κ t₀ 0) = k := by
    change ((fderiv ℝ (X 0 t₀) (0 : Vec3)).adjoint.comp
      (fderiv ℝ (X t₀ 0) (X 0 t₀ 0)).adjoint) k = k
    rw [← ContinuousLinearMap.adjoint_comp, hInverse, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply]
  have hk : k ≠ 0 := by
    intro he
    have hZero : κ t₀ 0 = 0 := by simp [κ, labelWaveVector, he]
    have hFalse : (0 : ℝ) = freq := by simpa only [hZero, norm_zero] using hFreq
    linarith only [hFalse, data.frequency_ge_one]
  -- the seed on the envelope, then its smoothness and evenness
  have hw := hSeed hT data.time_le_one hStart data.scale_ge_two data.flow data.velocity_smooth
    data.velocity_periodic hOdd data.deformation_le data.inverse_deformation_le
    data.velocity_gradient_le hVel hCenterAtOrigin hℓ (hWidth ha)
  rw [hLaunch] at hw
  obtain ⟨w⟩ := hw
  obtain ⟨reg, hEven, _, _⟩ := SeedOn.hierarchyRegularity_of_parent ht₀ htT data.flow
    data.velocity_smooth data.velocity_periodic hOdd hk w hr hℓ hfit
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le data.frequency_ge_one) _)
    (Real.rpow_le_one_of_one_le_of_nonpos data.frequency_ge_one (by norm_num : (-1 / 2 : ℝ) ≤ 0))
  exact ⟨amplitudeLabelSlope D (C * D ^ 24) (C * D ^ 24) (C * D ^ 24) (C * D ^ 24),
    w, reg, hEven⟩

end TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent
