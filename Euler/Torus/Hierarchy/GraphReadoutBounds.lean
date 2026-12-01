/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyGraphReadoutBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.GraphNorms

/-!
# Eulerian derivatives of a profile: the whole slab and the means

The Eulerian derivatives of a profile are bounded here in two more cases: the norm without weight on
`[0, T]`, and a profile that does not depend on the phase. For the second,
`TorusEuler.HierarchyTwistedProfile.graphRead_frequency_jetBound_mean` shows that an Eulerian
derivative costs a power of `D` and no power of `freq`. If `‖f‖_[n] ≤ C D^p freq^α`, `ℓ⁻¹ ≤ D^a` and
the Jacobian of `A` is bounded, the derivatives through order `n` are at most a constant times
`D^{(a+1) n + p} freq^α`. The first case is
`TorusEuler.HierarchyTwistedProfile.graphRead_frequency_jetBound_unweighted`, and
`Euler.Torus.Hierarchy.PhysicalVelocityBounds` uses both.

## Motivation

What do the Eulerian derivatives of a profile cost when the profile is measured without the
weight, or does not depend on the phase? Lemma 5.7 of the paper (Section 5.6) ends with two
variants of its estimate (5.44): the bound holds on all of `[0, T]` with the weight `γ` replaced
by one, and for a field that does not depend on the phase the cost `D^C λ^{3/2}` of an Eulerian
derivative is replaced by `D^C`. This module proves these two variants, the whole-slab and the
phase-independent quantitative graph readout, for the norms of Appendix D. The first is used for
the remainder of the expansion, which is measured without weight, and the second for the mean
corrections, which is why the means cost no power of the frequency when they are differentiated.
Both enter the residual and velocity estimates of each step of the construction of Theorem 1.1.

## The idea

The unweighted norm on `[0, T]` is the weighted norm with the weight one and the starting time
zero, so the first variant is the weighted estimate for this weight. For the second, a profile
that does not depend on the phase is read on the graph as the composition of a function of the
label alone with the inverse label map `A`. Its Eulerian derivatives involve the Jacobian of `A`
and the scale `ℓ⁻¹` only: the wave vector and the width of the profile do not enter.

## Main results

* **lemma** `TorusEuler.HierarchyTwistedProfile.graphRead_frequency_jetBound_unweighted`: for
  every twisted profile `f` and every time `t ∈ [0, T]`, under the hypotheses on `ℓ`, `h`, `k` and
  on the Jacobian of `A t` of the weighted estimate: if `‖f‖_[n] ≤ C D^p freq^α`, then all
  derivatives through order `n` of `x ↦ f(t, A t x, k·A t x)` are at most
  `(3 · 2ⁿ · 2L)ⁿ 4ⁿ C D^{(max(a,1)+1) n + p} freq^{3n/2 + α}`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.graphRead_frequency_jetBound_mean`: if moreover
  `f` does not depend on the phase, they are at most `(3 · 2ⁿ L)ⁿ 4ⁿ C D^{(a+1) n + p} freq^α`,
  with no power of `freq` from the derivatives; here only `ℓ > 0`, `ℓ⁻¹ ≤ D^a`, `freq > 0` and the
  bound for the Jacobian are needed.

## Relations

`graphRead_frequency_jetBound_unweighted` is a corollary of
`TorusEuler.HierarchyTwistedProfile.graphRead_frequency_jetBound_weighted`
(`Euler.Torus.Hierarchy.GraphNorms`). `graphRead_frequency_jetBound_mean` uses
`TorusEuler.HierarchyTwistedProfile.scaledPhaseProfile_jetBound_of_mean` of the same module and
`TorusEuler.transportedHierarchyMean_frequency_jetBound`
(`Euler.Torus.Hierarchy.PhysicalHierarchyProfileBounds`). Both are used in
`Euler.Torus.Hierarchy.PhysicalVelocityBounds`; the bound for means is also used in
`Euler.Torus.Hierarchy.CentralRemainder` and `Euler.Torus.Terminal.MaterialGraphBounds`.

## What stays open

As in `Euler.Torus.Hierarchy.GraphNorms`, the bound for the Jacobian of the inverse label map is
a hypothesis (Proposition 5.1), and the Hölder form (5.45) is not proved here.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Profile" => HierarchyTwistedProfile T k E

set_option maxHeartbeats 1100000 in
/-- The whole-slab depth remainder incurs the same frequency factor as the
weighted graph readout with unit amplitude.

Statement: let `f` be a twisted profile and `t ∈ [0, T]`. Let `ℓ, h > 0`, `D, freq, L ≥ 1`,
`C ≥ 0`, `ℓ⁻¹ ≤ D^a`, `h = freq^{-1/2}`, `|k| ≤ D freq`, and let `A t` be smooth with Jacobian
`B(A t x)`, where `B` is smooth and `ℓ^j |D^j B| ≤ L D` for `j ≤ n`. If
`‖f‖_[n] ≤ C D^p freq^α`, then every derivative through order `n` of `x ↦ f(t, A t x, k·A t x)` has
norm at most `(3 · 2ⁿ · 2L)ⁿ 4ⁿ C D^{(max(a,1)+1) n + p} freq^{3n/2 + α}`. This is Lemma 5.7 on
`[0, T]` with `γ` replaced by one; the bound for the remainder `R_P` in Eulerian norms uses it. It
is `graphRead_frequency_jetBound_weighted` for the weight one and `t₀ = 0`. -/
theorem graphRead_frequency_jetBound_unweighted (hT : 0 < T) (f : Profile)
    {A : Velocity} {t ℓ h D freq L C α : ℝ} {n a p : ℕ} {B : Vec3 → Vec3 →L[ℝ] Vec3}
    (ht : t ∈ Icc 0 T) (hℓ : 0 < ℓ) (hh : 0 < h) (hD : 1 ≤ D) (hf : 1 ≤ freq)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hLabel : ℓ⁻¹ ≤ D ^ a) (hWidth : h = freq ^ (-1 / 2 : ℝ))
    (hCarrier : ‖k‖ ≤ D * freq) (hA : ContDiff ℝ ∞ (A t))
    (hB : ∀ x, B (A t x) = fderiv ℝ (A t) x) (hBreg : ContDiff ℝ ∞ B)
    (hcoeff : ∀ j ≤ n, ∀ x, ℓ ^ j * ‖iteratedFDeriv ℝ j B x‖ ≤ L * D)
    (hNorm : unweightedSeminorm False ℓ h n hT f ≤ C * D ^ p * freq ^ α) :
    PhaseJetBound n
      (((3 : ℝ) * (2 : ℝ) ^ n * (2 * L)) ^ n * ((4 : ℝ) ^ n * C) *
        D ^ ((max a 1 + 1) * n + p) * freq ^ ((3 : ℝ) * n / 2 + α)) (graphRead A f t) := by
  have hγ : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 T) := continuousOn_const
  have hpos : ∀ r ∈ Icc 0 T, (0 : ℝ) < 1 := fun _ _ => zero_lt_one
  have hBound : amplitudeSeminorm False ℓ h n hT le_rfl hT.le (fun _ => 1) hγ hpos f ≤
      C * D ^ p * freq ^ α := by
    simpa only [amplitudeSeminorm_apply, unweightedSeminorm, boundedWeightSeminorm_apply, inv_one] using hNorm
  have hj := graphRead_frequency_jetBound_weighted (a := a) (p := p) hT le_rfl hT.le (fun _ => 1) hγ hpos
    f ht hℓ hh hD hf hL hC hLabel hWidth hCarrier hA hB hBreg hcoeff hBound
  simpa only [one_mul] using hj

set_option maxHeartbeats 1100000 in
/-- The mean and its force only incur the label-derivative costs through
the same inverse parent graph.

Statement: let `f` be a twisted profile that does not depend on the phase and `t ∈ [0, T]`. Let
`ℓ > 0`, `D, L ≥ 1`, `freq > 0`, `C ≥ 0`, `ℓ⁻¹ ≤ D^a`, and let `A t` be smooth with Jacobian
`B(A t x)`, where `B` is smooth and `ℓ^j |D^j B| ≤ L D` for `j ≤ n`. If
`‖f‖_[n] ≤ C D^p freq^α`, then every derivative through order `n` of `x ↦ f(t, A t x, k·A t x)` has
norm at most `(3 · 2ⁿ L)ⁿ 4ⁿ C D^{(a+1) n + p} freq^α`. This is the last assertion of Lemma 5.7:
for a field without phase an Eulerian derivative costs a power of `D` only. The bounds for the
mean corrections and their sources use it. The proof writes the reading as the composition of
`a ↦ f(t, a, 0)` with `A t` and applies `transportedHierarchyMean_frequency_jetBound`. -/
theorem graphRead_frequency_jetBound_mean (hT : 0 < T) (f : Profile)
    (hmean : HierarchyPeriodicProfile.PhaseIndependent f.val.val)
    {A : Velocity} {t ℓ h D freq L C α : ℝ} {n a p : ℕ} {B : Vec3 → Vec3 →L[ℝ] Vec3}
    (ht : t ∈ Icc 0 T) (hℓ : 0 < ℓ) (hD : 1 ≤ D) (hf : 0 < freq)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hLabel : ℓ⁻¹ ≤ D ^ a) (hA : ContDiff ℝ ∞ (A t))
    (hB : ∀ x, B (A t x) = fderiv ℝ (A t) x) (hBreg : ContDiff ℝ ∞ B)
    (hcoeff : ∀ j ≤ n, ∀ x, ℓ ^ j * ‖iteratedFDeriv ℝ j B x‖ ≤ L * D)
    (hNorm : unweightedSeminorm False ℓ h n hT f ≤ C * D ^ p * freq ^ α) :
    PhaseJetBound n
      (((3 : ℝ) * (2 : ℝ) ^ n * L) ^ n * ((4 : ℝ) ^ n * C) * D ^ ((a + 1) * n + p) * freq ^ α)
      (graphRead A f t) := by
  let mean (x : Vec3) := slice f t x 0
  have hm : ContDiff ℝ ∞ mean := (contDiff_slice f ht).comp (contDiff_id.prodMk contDiff_const)
  have hs := scaledPhaseProfile_jetBound_of_mean hT ℓ h n f hmean ht
  have hj : PhaseJetBound n (((4 : ℝ) ^ n * C) * D ^ p * freq ^ α)
      (scaledPhaseProfile ℓ 1 (fun x _ => mean x)) := by
    intro j hj x
    refine (hs j hj x).trans ?_
    calc
      _ ≤ (4 : ℝ) ^ n * (C * D ^ p * freq ^ α) := mul_le_mul_of_nonneg_left hNorm (by positivity)
      _ = _ := by ring
  have hGraph : graphRead A f t = mean ∘ A t := by
    funext x
    exact hmean (t,A t x,0) ⟨ht,mem_univ _⟩ _
  rw [hGraph]
  exact transportedHierarchyMean_frequency_jetBound (C := (4 : ℝ) ^ n * C) (a := a) (p := p)
    hℓ hD hf hL (by positivity) hLabel hA hB hBreg hm hcoeff hj

end

end TorusEuler.HierarchyTwistedProfile
