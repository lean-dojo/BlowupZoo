/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyNormalizedTransverseBudget.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.InductiveTransverseBudget

/-!
# The transverse inverse of a stage with the normalized weight of the paper

Multiplying the weight `γ` by a constant `c > 0` divides the weighted norm `‖f‖_[n],γ` by `c`.
`TorusEuler.InductiveEulerStage.OnSlab.exists_normalizedPhysicalTransverseSolveBudget_of_stage` uses
this to pass, in the bound of the transverse solve over a stage of the induction, from the weight
`|b(t)|` of `Euler.Torus.Hierarchy.InductiveTransverseBudget` to `γ(t) = freq^(3/4) |b(t)|`. Under
the same hypotheses the bound is `‖V_i‖_[m],γ + freq ‖p_i‖_[m],γ ≤ Krec m (μ⁹)^20 ‖f_i +
f_i^S‖_[m],γ` at the levels `2 ≤ i ≤ N`, with `μ` the frequency of the stage.
`Euler.Torus.Induction.ProfileBounds` and `Euler.Torus.Terminal.InductiveTransverseTime` use it.

## Motivation

Does the bound (5.21) of Lemma 5.3 hold for the oscillatory corrections over a stage of the
induction when the weight is `γ(t) = λ^(3/4) |a(t, 0)|`, the size of the seed at the origin
relative to its maximum `λ^(-3/4)`, as in Section 5.1 of the paper? The module
`Euler.Torus.Hierarchy.InductiveTransverseBudget` proves the bound with the weight `|a(t, 0)|`.
This module normalizes the weight by the constant `λ^(3/4)`, so that the bounds of the levels in
Theorem 5.6 can be stated with `γ`.

## The idea

The weighted norm `‖f‖_[n],γ` of Appendix D divides the profile by `γ(t)` at each time before any
derivative in label or phase is taken. Replacing `γ` by `c γ` with a constant `c > 0` therefore
divides the norm by `c`. The bound (5.21), `‖V‖_[n],γ + λ ‖p‖_[n],γ ≤ C_n D^C ‖f‖_[n],γ`, has
weighted norms on both sides, so both sides are divided by `c` and the inequality is unchanged.

## Main results

* **lemma** `TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm_mul_weight`: for every profile,
  every order `n` and every constant `c > 0`, the norm with the weight `c γ` is `c⁻¹` times the
  norm with the weight `γ`. Here `γ` is continuous and positive on `[t₀, T]`.
* **family**
  `TorusEuler.InductiveEulerStage.OnSlab.exists_normalizedPhysicalTransverseSolveBudget_of_stage`:
  there are an exponent `A ≥ 30` and constants `K_m ≥ 0` with the following property. Take a
  stage of the induction with frequency `μ ≥ 2` on a time slab `[0, T]`, put `D = μ⁹`, and take a
  wave over it with activation time `0 ≤ t₀ < T`, a wave vector at the origin that is carried by
  the flow of the stage and has length `λ > 0` at `t₀`, an envelope of radius `0 < ℓ ≤ D^(-A)`,
  and a seed `b` at the origin that satisfies the two conditions (5.5) with the constant `D`.
  Then for every expansion of depth `N ≥ 1` over this stage whose leading profiles vanish before
  `t₀` and outside the envelope, every order `m` and every level `2 ≤ i ≤ N`,
  `‖V_i‖_[m],γ + λ ‖p_i‖_[m],γ ≤ K_m D²⁰ ‖f_i + f_i^S‖_[m],γ` with `γ(t) = λ^(3/4) |b(t)|`.

## Relations

`exists_normalizedPhysicalTransverseSolveBudget_of_stage` is a corollary of
`TorusEuler.InductiveEulerStage.OnSlab.exists_physicalTransverseSolveBudget_of_stage`
(`Euler.Torus.Hierarchy.InductiveTransverseBudget`), which has the weight `|b(t)|`, by
`TorusEuler.HierarchyTwistedProfile.actualMeasuredLevels_mul_weight_osc`. The norm is
`TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm` and the table of the norms of the levels
is `TorusEuler.HierarchyTwistedProfile.actualMeasuredLevels` (`Euler.Torus.Hierarchy.ActualNorms`).
The corollary is one of the inputs of the uniform bounds for the profiles of a stage in
`Euler.Torus.Induction.ProfileBounds`, and `Euler.Torus.Terminal.InductiveTransverseTime` extends
it to the time derivatives. `actualMeasuredLevels_mul_weight_osc` is also used in
`Euler.Torus.Paper.TruncatedHierarchyBounds`.

## What stays open

The estimate itself is proved in `Euler.Torus.Hierarchy.TransverseBudgets` and
`Euler.Torus.Hierarchy.InductiveTransverseBudget`. The two conditions (5.5) on the seed at the
origin, the vanishing of the leading profiles outside the envelope and before `t₀`, and the
smallness of the radius `ℓ` are hypotheses. The folders `Amplification`, `Launch` and `Induction`
supply them for the waves of the construction. The exponent `20` of `D` and the constants `K_m`
do not depend on the stage. Nothing is said about how `K_m` grows with the order `m`.
-/

@[expose] public section

open Set

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

/-- Multiplying the amplitude weight by a positive constant divides the seminorm by it: for
every profile `f`, every order `n` and every `c > 0`, `‖f‖_[n],cγ = c⁻¹ ‖f‖_[n],γ`, where `γ` is
continuous and positive on `[t₀, T]`. This carries the bound (5.21) from the weight `|a(t, 0)|`
to the weight `γ = λ^(3/4) |a(t, 0)|` of the paper. The proof uses that the weight enters only
through the factor `1/γ(t)` on the time slices and that a seminorm is homogeneous. -/
theorem amplitudeSeminorm_mul_weight {T : ℝ} {k : Vec3} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (holder : Prop) (ℓ h : ℝ) (n : ℕ) (hT : 0 < T)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    {c : ℝ} (hc : 0 < c)
    (hγ' : ContinuousOn (fun t => c * γ t) (Icc t₀ T))
    (hpos' : ∀ t ∈ Icc t₀ T, 0 < c * γ t)
    (f : HierarchyTwistedProfile T k E) :
    amplitudeSeminorm holder ℓ h n hT ht₀ htT (fun t => c * γ t) hγ' hpos' f =
      c⁻¹ * amplitudeSeminorm holder ℓ h n hT ht₀ htT γ hγ hpos f := by
  have hSlices :
      weightedSlices (Icc t₀ T) (fun t => (c * γ t)⁻¹) f =
        weightedSlices (Icc t₀ T) (fun t => (γ t)⁻¹) (c⁻¹ • f) := by
    funext t x
    change (c * γ t)⁻¹ • f.val.val.val (t, x) = (γ t)⁻¹ • c⁻¹ • f.val.val.val (t, x)
    rw [mul_inv_rev, smul_smul]
  calc
    _ = amplitudeSeminorm holder ℓ h n hT ht₀ htT γ hγ hpos (c⁻¹ • f) := by
      simp only [amplitudeSeminorm_apply, hSlices]
    _ = _ := by rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]

/-- The oscillation and its forcing scale by the same reciprocal weight factor: for `c > 0`, the
entries `osc` (the norm of `V_i` plus `freq` times the norm of `p_i`) and `oscSource` (the norm
of the source of the transverse equation of level `i`) of the table of levels with the weight
`c γ` are `c⁻¹` times the entries with the weight `γ`, at every order `n` and level `i`. -/
theorem actualMeasuredLevels_mul_weight_osc {T : ℝ} {k : Vec3}
    (A : HierarchyOperators (HierarchyTwistedProfile T k Vec3) (HierarchyTwistedProfile T k ℝ))
    (u : HierarchyProfiles (HierarchyTwistedProfile T k Vec3) (HierarchyTwistedProfile T k ℝ))
    (P : ℕ) (completionSwitch parentResidual : HierarchyTwistedProfile T k Vec3)
    (freq : ℝ) (hf : 0 ≤ freq) (ℓ h : ℝ) (hT : 0 < T)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    {c : ℝ} (hc : 0 < c)
    (hγ' : ContinuousOn (fun t => c * γ t) (Icc t₀ T))
    (hpos' : ∀ t ∈ Icc t₀ T, 0 < c * γ t) (n i : ℕ) :
    let old := actualMeasuredLevels A u P completionSwitch parentResidual freq hf ℓ h hT ht₀ htT
      γ hγ hpos
    let new := actualMeasuredLevels A u P completionSwitch parentResidual freq hf ℓ h hT ht₀ htT
      (fun t => c * γ t) hγ' hpos'
    new.osc n i = c⁻¹ * old.osc n i ∧ new.oscSource n i = c⁻¹ * old.oscSource n i := by
  intro old new
  constructor
  · change
      amplitudeSeminorm False ℓ h n hT ht₀ htT (fun t => c * γ t) hγ' hpos' (u.V i) +
        freq * amplitudeSeminorm False ℓ h n hT ht₀ htT (fun t => c * γ t) hγ' hpos' (u.p i) = _
    rw [amplitudeSeminorm_mul_weight False ℓ h n hT ht₀ htT γ hγ hpos hc hγ' hpos',
      amplitudeSeminorm_mul_weight False ℓ h n hT ht₀ htT γ hγ hpos hc hγ' hpos']
    change _ = c⁻¹ * (amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos (u.V i) +
      freq * amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos (u.p i))
    ring
  · let H := A.sourceBeforeMean u P completionSwitch i
    let F := -(H - A.average H) - hierarchyAdvectionAtLevel P 1 i (A.meanPhaseProduct u)
    change (if i = 1 then 0 else amplitudeSeminorm False ℓ h n hT ht₀ htT
        (fun t => c * γ t) hγ' hpos' F) =
      c⁻¹ * (if i = 1 then 0 else amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hpos F)
    by_cases hi : i = 1
    · simp only [hi, ite_true, mul_zero]
    · simp only [ite_eq_right hi,
        amplitudeSeminorm_mul_weight False ℓ h n hT ht₀ htT γ hγ hpos hc hγ' hpos']

end

end TorusEuler.HierarchyTwistedProfile

namespace TorusEuler.InductiveEulerStage.OnSlab

open HierarchyTwistedProfile

/-- The selected transverse solve obeys its budget with the normalized central amplitude. There
are an exponent `A ≥ 30` and constants `Krec m ≥ 0` such that the following holds for every
stage `s` of the induction on a slab `[0, T]` with frequency `μ = P.frequency n ≥ 2`. Let
`0 ≤ t₀ < T`, let the radius satisfy `0 < ℓ ≤ (μ⁹)^(-A)`, let `κ` be the wave vector at the
origin, with `‖κ t₀‖ = freq > 0` and with `k` its pullback to the labels at `t₀`, and let `b` be
a seed at the origin with the two conditions (5.5) for the constant `μ⁹` (`CenterWaveOn`). Then
for every expansion `cfg` of depth `N ≥ 1` over the stage whose leading profiles vanish before
`t₀` and outside the support of the envelope, every order `m` and every level `2 ≤ i ≤ N`, the
norm of `V_i` plus `freq` times the norm of `p_i` is at most `Krec m * (μ⁹) ^ 20` times the norm
of the source of the transverse equation of level `i`, all in the norm of order `m` with the
weight `γ(t) = freq^(3/4) ‖b t‖`. This is the bound (5.21) of Lemma 5.3 for the stages, in the
form that the bounds of the levels in `Euler.Torus.Induction.ProfileBounds` use. The proof
applies `exists_physicalTransverseSolveBudget_of_stage`, which has the weight `‖b t‖`, and
divides both sides by `freq^(3/4)`. -/
theorem exists_normalizedPhysicalTransverseSolveBudget_of_stage :
    ∃ (A : ℕ) (Krec : ℕ → ℝ), 30 ≤ A ∧ (∀ m, 0 ≤ Krec m) ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} {activation T t₀ ℓ h freq : ℝ}
        {s : InductiveEulerStage P n activation} {hT : 0 < T} {k : Vec3} {κ b : ℝ → Vec3},
        (d : s.OnSlab hT k) → 2 ≤ P.frequency n →
        (ht₀ : 0 ≤ t₀) → (htT : t₀ < T) → 0 < ℓ → ℓ ≤ ((P.frequency n ^ 9) ^ A)⁻¹ →
        (hfreq : 0 < freq) → ‖κ t₀‖ = freq →
        k = (fderiv ℝ (s.flow 0 t₀) (0 : Vec3)).adjoint (κ t₀) →
        LocalizedAmplitude.CenterWaveOn (fun t => fderiv ℝ (s.velocity t) 0) κ b t₀ T
          (P.frequency n ^ 9) →
        ∀ {p : Pressure} {N : ℕ}, (cfg : PhysicalApproximationData d.geometry p N) → 1 ≤ N →
          cfg.leading.Inactive t₀ (tsupport (periodizeCentered (radialEnvelope ℓ))) →
          ∀ (hγ : ContinuousOn (fun t => freq ^ (3 / 4 : ℝ) * ‖b t‖) (Icc t₀ T))
            (hγ₀ : ∀ t ∈ Icc t₀ T, 0 < freq ^ (3 / 4 : ℝ) * ‖b t‖),
          let levels := actualMeasuredLevels cfg.operators cfg.profiles N cfg.leading.completionSwitch
            cfg.parentResidual freq hfreq.le ℓ h hT ht₀ htT.le
            (fun t => freq ^ (3 / 4 : ℝ) * ‖b t‖) hγ hγ₀
          ∀ m i : ℕ, i ∈ Finset.Icc 2 N →
            levels.osc m i ≤ Krec m * (P.frequency n ^ 9) ^ 20 * levels.oscSource m i := by
  obtain ⟨A, Krec, hA, hK, hbudget⟩ := exists_physicalTransverseSolveBudget_of_stage
  refine ⟨A, Krec, hA, hK, ?_⟩
  intro P n activation T t₀ ℓ h freq s hT k κ b d hparent ht₀ htT hℓ hAℓ hfreq hFreq hLaunch
    hCenter p N cfg hN hInactive hγ hγ₀ levels m i hi
  have hγraw : ContinuousOn (fun t => ‖b t‖) (Icc t₀ T) :=
    (HasDerivWithinAt.continuousOn hCenter.amplitude).norm
  have hγraw₀ (t : ℝ) (ht : t ∈ Icc t₀ T) : 0 < ‖b t‖ :=
    norm_pos_iff.mpr (hCenter.nonzero t ht).2.1
  have hc : 0 < freq ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hfreq _
  have hs := actualMeasuredLevels_mul_weight_osc cfg.operators cfg.profiles N
    cfg.leading.completionSwitch cfg.parentResidual freq hfreq.le ℓ h hT ht₀ htT.le
    (fun t => ‖b t‖) hγraw hγraw₀ hc hγ hγ₀ m i
  dsimp only at hs
  have hbound := hbudget (h := h) d hparent ht₀ htT hℓ hAℓ hfreq hFreq hLaunch
    hCenter cfg hN hInactive hγraw hγraw₀ m i hi
  dsimp only [levels]
  rw [hs.1, hs.2]
  simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hc.le)

end TorusEuler.InductiveEulerStage.OnSlab
