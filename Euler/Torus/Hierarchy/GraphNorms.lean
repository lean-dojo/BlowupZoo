/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyGraphNorms.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ActualNorms
public import Euler.Torus.Hierarchy.PhysicalGraph
public import Euler.Torus.Hierarchy.PhysicalHierarchyProfileBounds

/-!
# From the norms of a profile to Eulerian derivatives (Lemma 5.7)

Read at the label `a = A(t, x)` and phase `s = k·a`, a profile `f(t, a, s)` is an Eulerian field.
`TorusEuler.HierarchyTwistedProfile.graphRead_frequency_jetBound_weighted`: if
`‖f‖_[n],γ ≤ C D^p freq^α`, the Eulerian derivatives through order `n` at a time `t` of `[t₀, T]`
are at most a constant times `D^{(max(a,1)+1) n + p} γ(t) freq^{3n/2 + α}`. Each derivative costs a
power of `D` times `freq^{3/2}`, under `ℓ⁻¹ ≤ D^a`, `h = freq^{-1/2}`, `|k| ≤ D freq` and a bound
for the Jacobian of `A`. `Euler.Torus.Hierarchy.GraphReadoutBounds` and
`Euler.Torus.Hierarchy.PhysicalVelocityBounds` use it.

## Motivation

What does a bound for a profile in the norms of Appendix D say about the field in Eulerian
variables? A profile `g(t, a, s)` is read at the inverse label `a = X(t, ·)⁻¹(x)` and the
transported phase `s = k·a`. Lemma 5.7 of the paper (Section 5.6), estimate (5.44), bounds the
Eulerian derivatives of order `m` of this field by `C_m (D^C λ^{3/2})^m γ(t) ‖g‖_[m],γ`. This
module proves the estimate for the measured finite profile norms, on the actual Eulerian graph.
The bounds of a step of the construction of Theorem 1.1 in Eulerian norms (Lemmas 5.8 to 5.10)
all pass through it.

## The idea

The norm of order `n` controls the mixed derivatives of the profile in the scaled directions,
one for each sorted word. In the coordinates `(a/ℓ, s/h)` the profile therefore has ordinary
derivatives through order `n` that are at most `4ⁿ` times its norm, and at most `γ(t)` times that
for the weighted norm at a time of `[t₀, T]`. The Eulerian field is this rescaled profile composed
with the map `x ↦ (A(x)/ℓ, k·A(x)/h)`, where `A` is the inverse label map. The derivative of that
map has size `(ℓ⁻¹ + |k|/h) |DA|`, at most a fixed power of `D` times `freq^{3/2}` when
`ℓ⁻¹ ≤ D^a`, `h = freq^{-1/2}` and `|k| ≤ D freq`. The chain rule for higher derivatives gives one
such factor for each Eulerian derivative.

## Main results

* **lemma** `TorusEuler.HierarchyTwistedProfile.graphRead_frequency_jetBound_weighted`: for every
  twisted profile `f`, every time `t ∈ [t₀, T]` and every smooth map `A t` whose Jacobian, as a
  function `B` of the label, satisfies `ℓ^j |D^j B| ≤ L D` for `j ≤ n`: if `ℓ⁻¹ ≤ D^a`,
  `h = freq^{-1/2}`, `|k| ≤ D freq` and `‖f‖_[n],γ ≤ C D^p freq^α`, then all derivatives through
  order `n` of `x ↦ f(t, A t x, k·A t x)` are at most
  `(3 · 2ⁿ · 2L)ⁿ 4ⁿ C D^{(max(a,1)+1) n + p} γ(t) freq^{3n/2 + α}`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.scaledPhaseProfile_jetBound_weighted`: at a time
  `t ∈ [t₀, T]`, the derivatives through order `n` of the profile in the coordinates `(a/ℓ, s/h)`
  are at most `γ(t) 4ⁿ ‖f‖_[n],γ`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.scaledPhaseProfile_jetBound_unweighted`: at a
  time `t ∈ [0, T]`, they are at most `4ⁿ ‖f‖_[n]`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.scaledPhaseProfile_jetBound_of_mean`: for a
  profile that does not depend on the phase, the same bound holds for its values at phase zero,
  with the phase scale set to one.
* **definition** `TorusEuler.HierarchyTwistedProfile.slice`: the profile at one time, as a
  function of label and phase.

## Relations

The norms are `TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm` and
`TorusEuler.HierarchyTwistedProfile.unweightedSeminorm` (`Euler.Torus.Hierarchy.ActualNorms`),
and the Eulerian reading is `TorusEuler.HierarchyTwistedProfile.graphRead`
(`Euler.Torus.Hierarchy.PhysicalGraph`). The passage from words to derivatives and the chain
rule on the graph are `TorusEuler.scaledPhaseProfile_jetBound_of_actual_weightedWordNorm` and
`TorusEuler.transportedHierarchyProfile_frequency_jetBound`
(`Euler.Torus.Hierarchy.PhysicalHierarchyProfileBounds`).
`graphRead_frequency_jetBound_weighted` is used in `Euler.Torus.Hierarchy.GraphReadoutBounds`,
which derives the unweighted form from it and proves the form for means,
in `Euler.Torus.Hierarchy.CentralRemainder`, in `Euler.Torus.Hierarchy.PhysicalVelocityBounds`,
in `Euler.Torus.Terminal.MaterialGraphBounds`, and in `Euler.Torus.Paper.GraphReadout`, which
states Lemma 5.7 (`TorusEuler.HierarchyTwistedProfile.paperLemma57_graphWeighted`).

## What stays open

The bound for the Jacobian of the inverse label map and its derivatives is a hypothesis. It is
the coefficient bound of Proposition 5.1 for `(D_a X)⁻¹`. The Hölder form (5.45) of the lemma is
not proved here; `Euler.Torus.Paper.GraphReadout` derives it from the bounds of this module at
one order more.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Profile" => HierarchyTwistedProfile T k E

/-- The field in one actual time slice, still in label and phase variables.

For a twisted profile `f` and a time `t`, `slice f t` is the function `(a, s) ↦ f(t, a, s)`. The
Eulerian field of `f` at time `t` is this function read at the inverse label and the transported
phase, and the bounds of this module are bounds for its derivatives. -/
def slice (f : Profile) (t : ℝ) (a : Vec3) (s : ℝ) : E :=
  f.val.val.val (t,a,s)

/-- At a time of `[0, T]`, the slice of a twisted profile is a smooth function of label and
phase. -/
theorem contDiff_slice (f : Profile) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (Function.uncurry (slice f t)) := by
  simpa only [weightedSlices, LinearMap.coe_mk, AddHom.coe_mk, one_smul, slice, Function.uncurry_def]
    using weightedSlices_smooth (Subset.rfl : Icc (0 : ℝ) T ⊆ Icc 0 T) (fun _ => 1) f ⟨t,ht⟩

/-- The true unweighted hierarchy seminorm supplies the scaled Fréchet jets
uniformly on the whole time slab.

Statement: for a twisted profile `f` and a time `t ∈ [0, T]`, every derivative through order `n`
of `(a, s) ↦ f(t, ℓ a, h s)` has norm at most `4ⁿ ‖f‖_[n]` at every point. The norm is a sum over
sorted words of derivatives; this lemma turns it into a bound for the full derivatives, which the
chain rule on the graph needs. The proof bounds each word by the norm and applies
`scaledPhaseProfile_jetBound_of_hierarchyRelayWordBound`. -/
theorem scaledPhaseProfile_jetBound_unweighted (hT : 0 < T) (ℓ h : ℝ) (n : ℕ)
    (f : Profile) {t : ℝ} (ht : t ∈ Icc 0 T) :
    PhaseJetBound n ((4 : ℝ) ^ n * unweightedSeminorm False ℓ h n hT f)
      (scaledPhaseProfile ℓ h (slice f t)) := by
  let I := Icc (0 : ℝ) T
  have hBound (w : List (Fin 4)) (_hw : w ∈ hierarchyAdmissibleWords (Fin 4) n) :
      BddAbove (hierarchyJetValues False (hierarchyMixedDirection ℓ h) w
        (weightedSlices I (fun _ => 1) f)) :=
    hierarchyTwistedMixedWord_bddAbove_weighted hT ℓ h False w f (Subset.rfl : I ⊆ I)
      (fun _ => 1) (B := 1) (by simp)
  have hRelay := hierarchyRelayWordBound_of_finiteNorm hBound
  have hSlice : (weightedSlices I (fun _ => 1) f) =
      (fun (r : I) => Function.uncurry (slice f (r : ℝ))) := by
    ext r x
    exact one_smul ℝ _
  have hW : HierarchyRelayWordBound ℓ h n (unweightedSeminorm False ℓ h n hT f)
      (fun (r : I) => Function.uncurry (slice f (r : ℝ))) := by
    rw [← hSlice]
    exact hRelay
  exact scaledPhaseProfile_jetBound_of_hierarchyRelayWordBound hW (⟨t,ht⟩ : I)
    (contDiff_slice f ht)

/-- The actual weighted norm restores the seed amplitude on every active
slice before the change to Eulerian coordinates.

Statement: for a twisted profile `f`, a weight `γ` that is continuous and positive on `[t₀, T]`
and a time `t ∈ [t₀, T]`, every derivative through order `n` of `(a, s) ↦ f(t, ℓ a, h s)` has norm
at most `γ(t) 4ⁿ ‖f‖_[n],γ` at every point. This is the remark in the proof of Lemma 5.7 that at
each time a field is at most `γ(t)` times its weighted norm. The proof applies
`scaledPhaseProfile_jetBound_of_actual_weightedWordNorm` to the slices divided by `γ`. -/
theorem scaledPhaseProfile_jetBound_weighted (hT : 0 < T) (ℓ h : ℝ) (n : ℕ)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hγpos : ∀ r ∈ Icc t₀ T, 0 < γ r)
    (f : Profile) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    PhaseJetBound n (γ t * ((4 : ℝ) ^ n * amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hγpos f))
      (scaledPhaseProfile ℓ h (slice f t)) := by
  let I := Icc t₀ T
  obtain ⟨B, hB⟩ := inverse_amplitude_has_bound isCompact_Icc (nonempty_Icc.mpr htT) hγ hγpos
  have hBound (w : List (Fin 4)) (_hw : w ∈ hierarchyAdmissibleWords (Fin 4) n) :
      BddAbove (hierarchyJetValues False (hierarchyMixedDirection ℓ h) w
        (fun r : I => (γ r)⁻¹ • Function.uncurry (slice f (r : ℝ)))) :=
    hierarchyTwistedMixedWord_bddAbove_weighted hT ℓ h False w f (Icc_subset_Icc_left ht₀)
      (fun r => (γ r)⁻¹) hB
  exact scaledPhaseProfile_jetBound_of_actual_weightedWordNorm hBound (⟨t,ht⟩ : I) (hγpos t ht)
    (contDiff_slice f ⟨ht₀.trans ht.1,ht.2⟩)

/-- A phase-independent field uses the same scaled jets with the phase scale
set to one. Its label value at phase zero determines the entire profile.

Statement: for a twisted profile `f` that does not depend on the phase and a time `t ∈ [0, T]`,
every derivative through order `n` of `(a, s) ↦ f(t, ℓ a, 0)` has norm at most `4ⁿ ‖f‖_[n]`. The
means of the expansion are read on the graph with this bound, which has no factor from the phase
(`graphRead_frequency_jetBound_mean`). The proof is the unweighted bound, since the rescaled
profile does not depend on the phase scale. -/
theorem scaledPhaseProfile_jetBound_of_mean (hT : 0 < T) (ℓ h : ℝ) (n : ℕ)
    (f : Profile) (hf : HierarchyPeriodicProfile.PhaseIndependent f.val.val)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    PhaseJetBound n ((4 : ℝ) ^ n * unweightedSeminorm False ℓ h n hT f)
      (scaledPhaseProfile ℓ 1 (fun a _ => slice f t a 0)) := by
  have hs := scaledPhaseProfile_jetBound_unweighted hT ℓ h n f ht
  have heq : scaledPhaseProfile ℓ h (slice f t) = scaledPhaseProfile ℓ 1 (fun a _ => slice f t a 0) := by
    funext x
    exact (hf (t,ℓ • x.1,0) ⟨ht,mem_univ _⟩ (h * x.2))
  rwa [heq] at hs

set_option maxHeartbeats 1500000 in
/-- Quantitative Eulerian graph evaluation of the actual weighted profile.

Statement: let `f` be a twisted profile, `γ` continuous and positive on `[t₀, T]`, and
`t ∈ [t₀, T]`. Let `ℓ, h > 0`, `D, freq, L ≥ 1`, `C ≥ 0`, `ℓ⁻¹ ≤ D^a`, `h = freq^{-1/2}` and
`|k| ≤ D freq`. Let `A t` be smooth with Jacobian `B(A t x)` at `x`, where `B` is smooth and
`ℓ^j |D^j B| ≤ L D` for `j ≤ n`. If `‖f‖_[n],γ ≤ C D^p freq^α`, then every derivative through order
`n` of the Eulerian field `x ↦ f(t, A t x, k·A t x)` has norm at most
`(3 · 2ⁿ · 2L)ⁿ 4ⁿ C D^{(max(a,1)+1) n + p} γ(t) freq^{3n/2 + α}`.

This is (5.44) of Lemma 5.7 for the weighted norm of Appendix D: each Eulerian derivative costs
a fixed power of `D` times `freq^{3/2}`. The bounds for the velocity, the pressure and the
residual of a step in Eulerian norms use it. The proof bounds the derivatives of the rescaled
slice by `scaledPhaseProfile_jetBound_weighted` and applies the chain rule on the graph,
`transportedHierarchyProfile_frequency_jetBound`. -/
theorem graphRead_frequency_jetBound_weighted (hT : 0 < T) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T)
    (γ : ℝ → ℝ) (hγ : ContinuousOn γ (Icc t₀ T)) (hγpos : ∀ r ∈ Icc t₀ T, 0 < γ r)
    (f : Profile) {A : Velocity} {t ℓ h D freq L C α : ℝ} {n a p : ℕ} {B : Vec3 → Vec3 →L[ℝ] Vec3}
    (ht : t ∈ Icc t₀ T) (hℓ : 0 < ℓ) (hh : 0 < h) (hD : 1 ≤ D) (hf : 1 ≤ freq)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hLabel : ℓ⁻¹ ≤ D ^ a) (hWidth : h = freq ^ (-1 / 2 : ℝ))
    (hCarrier : ‖k‖ ≤ D * freq) (hA : ContDiff ℝ ∞ (A t))
    (hB : ∀ x, B (A t x) = fderiv ℝ (A t) x) (hBreg : ContDiff ℝ ∞ B)
    (hcoeff : ∀ j ≤ n, ∀ x, ℓ ^ j * ‖iteratedFDeriv ℝ j B x‖ ≤ L * D)
    (hNorm : amplitudeSeminorm False ℓ h n hT ht₀ htT γ hγ hγpos f ≤ C * D ^ p * freq ^ α) :
    PhaseJetBound n
      (((3 : ℝ) * (2 : ℝ) ^ n * (2 * L)) ^ n * ((4 : ℝ) ^ n * C) *
        D ^ ((max a 1 + 1) * n + p) * (γ t * freq ^ ((3 : ℝ) * n / 2 + α))) (graphRead A f t) := by
  have hs := scaledPhaseProfile_jetBound_weighted hT ℓ h n ht₀ htT γ hγ hγpos f ht
  have hjet : PhaseJetBound n (γ t * (((4 : ℝ) ^ n * C) * D ^ p * freq ^ α))
      (scaledPhaseProfile ℓ h (slice f t)) := by
    intro j hj x
    refine (hs j hj x).trans ?_
    calc
      _ ≤ γ t * ((4 : ℝ) ^ n * (C * D ^ p * freq ^ α)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNorm (by positivity)) (hγpos t ht).le
      _ = _ := by ring
  have hC' : 0 ≤ ((4 : ℝ) ^ n * C) := by positivity
  change PhaseJetBound n _ (transportedProfile A k (slice f) t)
  exact transportedHierarchyProfile_frequency_jetBound (A := A) (k := k) (f := slice f)
    (C := ((4 : ℝ) ^ n * C)) (gamma := γ t) (alpha := α) (p := p) (n := n) (a := a)
    hℓ hh hD hf hL hC' (hγpos t ht).le hLabel hWidth hCarrier hA hB hBreg
    (contDiff_slice f ⟨ht₀.trans ht.1,ht.2⟩) hcoeff hjet


end

end TorusEuler.HierarchyTwistedProfile
