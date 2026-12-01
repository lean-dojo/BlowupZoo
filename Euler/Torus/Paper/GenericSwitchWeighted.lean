/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperGenericSwitchWeighted.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ParentSeedJetBudgets

/-!
# The size of the leading wave in the weighted norms, for an arbitrary cutoff in time

## Motivation

Part (iii) of Lemma 5.3 of the paper (Subsection 5.4) bounds the leading oscillation and its
pressure against the seed: `‖A₁‖ + λ ‖𝗽[A₁]‖ ≤ C_n 𝖣^C λ^(-5/4)` in the norm `‖·‖_[n],γ`, which
is (5.22). Theorem 5.6 starts its induction over the levels from this bound for the switched
wave `V₁ = χ A₁`, using only `0 ≤ χ ≤ 1`. The working estimates of the library are for the
switch of the construction. Does the bound hold for the leading wave of every cutoff in
time, with constants that do not depend on the cutoff? This module proves it for every
factor of time of modulus at most one. Neither main theorem uses this module.

## The idea

The norm `‖f‖_[n],γ` takes derivatives in the label and the phase only, at each fixed time,
and divides by `γ(t)`. A factor `c(t)` that depends on time alone passes through all these
derivatives. So if `|c(t)| ≤ 1`, every term of the norm of `c A₁` at the time `t` is at most
the corresponding term for `A₁`, and the bound for `A₁` at each time gives the bound for
`c A₁`. The profiles of the expansion are extended from the label cell to all labels with a
shift of the phase, and the derivatives at an arbitrary label are those at its
representative in the cell, so it is enough to know the profile on the cell.

## Main results

* **family** `TorusEuler.LocalizedAmplitude.exists_parent_seed_genericSwitch_ampSeminorm_le`:
  for given constants of the derivative bounds of the parent there is an exponent `A ≥ 30`
  and, for every order `n`, a constant `C` such that the following holds. Under the standing
  hypotheses of a step with a parent bound `D ≥ 2`, a radius `ℓ ≤ D^(-A)`, the frequency `λ` and
  the width `h = λ^(-1/2)`, for every central wave with the conditions (5.5), every localized
  seed, every function `c` with `|c| ≤ 1` on `[t₀, T]`, and every pair of profiles `v`, `p` that
  equal `c A₁` and `c 𝗽[A₁]` on the label cell for `t` in `[t₀, T]`:
  `‖v‖_[n],γ + λ ‖p‖_[n],γ ≤ C D^20 λ^(-5/4)`, with `γ(t) = λ^(3/4) |a(t, 0)|`.

## Relations

The bound at each time for `c A₁` and `c 𝗽[A₁]` in scaled variables is
`TorusEuler.LocalizedAmplitude.exists_parent_seed_leadingScaledJetBounds`
(`Euler.Torus.Hierarchy.ParentSeedJetBudgets`); the same module has the statement for the
switch of the construction,
`TorusEuler.LocalizedAmplitude.exists_parent_seed_twistedLeading_ampSeminorm_le`, which the
working proof uses. The norm is `TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm`
(`Euler.Torus.Hierarchy.ActualNorms`). `Euler.Torus.Paper.GenericWaveSwitchDepth` applies this
module with `c = χ` to start Theorem 5.6 for the expansion of an arbitrary cutoff.

## What stays open

The constants `A` and `C` are not computed; the power of `D` is `20` at every order. The
existence of the seed and of the central wave, and the regularity record of the seed, are
hypotheses here; `Euler.Torus.Paper.TruncatedHierarchySeed` constructs the seed. The bound is
for the unweighted suprema of derivatives, without Hölder quotients.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.LocalizedAmplitude

/-- The slice at a fixed time of a seed field, with the hypothesis written as the seed fields are
stated: `contDiff_spatialSlice` for a function of `(t, (a, s))`. -/
private theorem contDiff_seedSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t₀ T t : ℝ} {f : ℝ → Vec3 × ℝ → E}
    (hf : ContDiffOn ℝ ∞ (fun x : ℝ × Vec3 × ℝ => f x.1 x.2) (Icc t₀ T ×ˢ univ))
    (ht : t ∈ Icc t₀ T) : ContDiff ℝ ∞ (f t) :=
  contDiff_spatialSlice (f := f) hf ht

set_option maxHeartbeats 1800000 in
/-- The leading estimate depends only on the value of the cutoff at each
time. A smooth wrapped pair agreeing with the scaled seed on the centered
cell inherits the same weighted budget for every cutoff bounded by one.

Let `W` be nonnegative constants. Then there is an exponent `A ≥ 30` and, for every order `n`,
a constant `C ≥ 0` with the following property. Let `U` be a smooth periodic velocity on
`[0, T]`, `T ≤ 1`, with flow `X`, with `|DX(0, t)| ≤ D` and `|DX(t, 0)| ≤ D` for a `D ≥ 2`, and with
`|DʲU| ≤ W n · Dʲ` for `1 ≤ j ≤ n`. Let `0 < ℓ ≤ D^(-A)`, let `λ = freq ≥ 1` be the length of the
wave vector at the origin at the time `t₀`, and `h = λ^(-1/2)`. Let `center` be a central wave
over the parent (`CenterWaveOn`, with the two conditions (5.5)) and `w` a localized seed with
its regularity record, and put `γ(t) = λ^(3/4) |center t|`. Then for every function `c` with
`|c(t)| ≤ 1` on `[t₀, T]` and every pair of profiles `v`, `p` with `v = c A₁` and `p = c 𝗽[A₁]` on
the label cell for `t` in `[t₀, T]`, one has `‖v‖_[n],γ + λ ‖p‖_[n],γ ≤ C D^20 λ^(-5/4)`.

This is (5.22) of Lemma 5.3(iii) for the wave multiplied by any factor of time of modulus at
most one, with the absolute exponent `20` for `𝖣`. It is the seed of the induction of
Theorem 5.6 for an arbitrary cutoff. The proof takes the bound for the scaled derivatives at
each time from `exists_parent_seed_leadingScaledJetBounds`, transfers it from the label cell
to all labels, and sums over the sorted words of the norm. -/
theorem exists_parent_seed_genericSwitch_ampSeminorm_le (W : ℕ → ℝ) (hW : ∀ m, 0 ≤ W m) :
    ∃ A : ℕ, 30 ≤ A ∧ ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {U : Velocity} {X : ℝ → Velocity} {T t₀ D ℓ Cseed freq r : ℝ}
        {k : Vec3} {center : ℝ → Vec3},
      T ≤ 1 → 2 ≤ D → 0 < ℓ → ℓ ≤ (D ^ A)⁻¹ →
      ∀ (hf : 1 ≤ freq), ‖labelWaveVector X 0 0 k t₀‖ = freq →
      IsLabelFlowOn U X (Icc 0 T) →
      ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) →
      (∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t)) →
      (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X 0 t) a‖ ≤ D) →
      (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X t 0) (X 0 t a)‖ ≤ D) →
      (∀ n j : ℕ, 1 ≤ j → j ≤ n → ∀ t ∈ Icc 0 T, ∀ x,
        ‖iteratedFDeriv ℝ j (U t) x‖ ≤ W n * D ^ j) →
      let M (t : ℝ) (a : Vec3) := fderiv ℝ (U t) (X 0 t a)
      let κ (t : ℝ) (a : Vec3) := labelWaveVector X 0 a k t
      ∀ (hc : CenterWaveOn (fun t => M t 0) (fun t => κ t 0) center t₀ T D)
        (w : SeedOn M κ center t₀ T ℓ D Cseed),
      let h := freq ^ (-1 / 2 : ℝ)
      ∀ (d : w.HierarchyRegularity r h),
      let γ (t : ℝ) := freq ^ (3 / 4 : ℝ) * ‖center t‖
      let hγ : ContinuousOn γ (Icc t₀ T) :=
        (HasDerivWithinAt.continuousOn hc.amplitude).norm.const_mul _
      let hpos (t : ℝ) (ht : t ∈ Icc t₀ T) : 0 < γ t :=
        mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hf) _)
          (norm_pos_iff.mpr (hc.nonzero t ht).2.1)
      ∀ (c : ℝ → ℝ) (v : HierarchyTwistedProfile T k Vec3) (p : HierarchyTwistedProfile T k ℝ),
      (∀ t ∈ Icc t₀ T, |c t| ≤ 1) →
      (∀ t ∈ Icc t₀ T, ∀ a ∈ centeredCell, ∀ z,
        v.val.val.val (t, a, z) = c t • w.leading h t a z) →
      (∀ t ∈ Icc t₀ T, ∀ a ∈ centeredCell, ∀ z,
        p.val.val.val (t, a, z) = c t * w.leadingPressure h t a z) →
      HierarchyTwistedProfile.amplitudeSeminorm False ℓ h n d.end_pos d.nonneg_start
          d.start_lt_end.le γ hγ hpos v +
        freq * HierarchyTwistedProfile.amplitudeSeminorm False ℓ h n d.end_pos d.nonneg_start
          d.start_lt_end.le γ hγ hpos p ≤ C * D ^ 20 * freq ^ (-5 / 4 : ℝ) := by
  obtain ⟨A, hA, hRawAll⟩ := exists_parent_seed_leadingScaledJetBounds W hW
  refine ⟨A, hA, fun n => ?_⟩
  obtain ⟨C₀, hC₀, hRaw⟩ := hRawAll n
  let count : ℝ := (hierarchyAdmissibleWords (Fin 4) n).card
  let C := 2 * count * C₀
  have hC₀' := zero_le_one.trans hC₀
  refine ⟨C, mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hC₀', ?_⟩
  intro U X T t₀ D ℓ Cseed freq r k center hT hD hℓ hℓA hf hfreq
    hX hU hper hF hG hUjets M κ hc w h d γ hγ hpos c v p hc₁ hv hp
  let B := C₀ * D ^ 20 * freq ^ (-5 / 4 : ℝ)
  have hD₀ : 0 ≤ D := by linarith
  have hf₀ := zero_le_one.trans hf
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let P : HierarchyTwistedProfile T k ℝ := freq • p
  have hVwhole := w.contDiffOn_leading d.envelope_pos d.phase_pos d.phase_le_one d.amplitude_smooth
  have hPwhole := w.contDiffOn_leadingPressure d.envelope_pos d.phase_pos d.phase_le_one
    d.strain_smooth d.covector_smooth d.covector_nonzero d.amplitude_smooth
  -- at each active time: the scaled derivatives of `v` and of `λ p`, from the label cell
  have hWrap (t : ℝ) (ht : t ∈ Icc t₀ T) :
      PhaseJetBound n (γ t * B) (scaledPhaseProfile ℓ h (fun a z => v.val.val.val (t, a, z))) ∧
      PhaseJetBound n (γ t * B) (scaledPhaseProfile ℓ h (fun a z => P.val.val.val (t, a, z))) := by
    have hVraw : ContDiff ℝ ∞ (fun z : Vec3 × ℝ => w.leading h t z.1 z.2) :=
      contDiff_seedSlice (f := fun t z => w.leading h t z.1 z.2) hVwhole ht
    have hPraw : ContDiff ℝ ∞ (fun z : Vec3 × ℝ => w.leadingPressure h t z.1 z.2) :=
      contDiff_seedSlice (f := fun t z => w.leadingPressure h t z.1 z.2) hPwhole ht
    have hVr : ContDiff ℝ ∞ (Function.uncurry (fun a z => c t • w.leading h t a z)) := by
      rw [show Function.uncurry (fun a z => c t • w.leading h t a z) =
        (fun z : Vec3 × ℝ => c t • w.leading h t z.1 z.2) from funext fun ⟨_, _⟩ => rfl]
      exact hVraw.const_smul (c t)
    have hPr : ContDiff ℝ ∞ (Function.uncurry (fun a z => freq * (c t * w.leadingPressure h t a z))) := by
      rw [show Function.uncurry (fun a z => freq * (c t * w.leadingPressure h t a z)) =
        (fun z : Vec3 × ℝ => freq * (c t * w.leadingPressure h t z.1 z.2)) from funext fun ⟨_, _⟩ => rfl]
      exact (contDiff_const (c := freq)).mul ((contDiff_const (c := c t)).mul hPraw)
    have hPcell (a : Vec3) (ha : a ∈ centeredCell) (z : ℝ) :
        P.val.val.val (t, a, z) = freq * (c t * w.leadingPressure h t a z) :=
      congrArg (fun x : ℝ => freq * x) (hp t ht a ha z)
    have ht' : t ∈ Icc 0 T := ⟨d.nonneg_start.trans ht.1, ht.2⟩
    -- the bound (5.22) at the time `t` for the factor `c t`, which has modulus at most one
    obtain ⟨hVjet, hPjet⟩ := hRaw d.nonneg_start d.start_lt_end hT hD hℓ hℓA hf hfreq
      hX hU hper hF hG hUjets hc w (hc₁ t ht) t ht
    exact ⟨HierarchyTwistedProfile.phaseJetBound_of_centeredCell ht' hℓ.ne' d.phase_pos.ne'
      hVr (hv t ht) hVjet,
      HierarchyTwistedProfile.phaseJetBound_of_centeredCell ht' hℓ.ne' d.phase_pos.ne'
        hPr hPcell hPjet⟩
  let NV : Seminorm ℝ (HierarchyTwistedProfile T k Vec3) :=
    HierarchyTwistedProfile.amplitudeSeminorm False ℓ h n d.end_pos d.nonneg_start
      d.start_lt_end.le γ hγ hpos
  let NP : Seminorm ℝ (HierarchyTwistedProfile T k ℝ) :=
    HierarchyTwistedProfile.amplitudeSeminorm False ℓ h n d.end_pos d.nonneg_start
      d.start_lt_end.le γ hγ hpos
  -- sum over the sorted words: the weighted norms of `v` and of `λ p`
  have hvBound : NV v ≤ count * B :=
    HierarchyTwistedProfile.amplitudeSeminorm_le_of_scaledJetBound d.end_pos
      d.nonneg_start d.start_lt_end.le hγ hpos hℓ.ne' d.phase_pos.ne' hB fun t ht => (hWrap t ht).1
  have hpBound : NP P ≤ count * B :=
    HierarchyTwistedProfile.amplitudeSeminorm_le_of_scaledJetBound d.end_pos
      d.nonneg_start d.start_lt_end.le hγ hpos hℓ.ne' d.phase_pos.ne' hB fun t ht => (hWrap t ht).2
  change NP (freq • p) ≤ _ at hpBound
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hf₀] at hpBound
  calc
    _ ≤ count * B + count * B := add_le_add hvBound hpBound
    _ = _ := by dsimp only [B, C]; ring

end TorusEuler.LocalizedAmplitude
