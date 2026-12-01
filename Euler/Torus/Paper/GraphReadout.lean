/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperGraphReadout.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.GraphReadoutBounds

/-!
# Lemma 5.7: from the norms of a profile to the norms of its Eulerian reading

## Motivation

The expansion of a step is estimated in the label and phase variables, in the norms
`‖·‖_[n]` and `‖·‖_[n],γ` of Appendix D. The approximate solution is the Eulerian reading
`f♮(t, x) = f(t, a, k·a)` with `a` the label of the particle at `x`. Lemma 5.7 of the paper
(Subsection 5.6) converts the one into the other: each Eulerian derivative of an oscillatory
profile costs `𝖣^C λ^(3/2)`, which gives (5.44) for suprema and (5.45) for the `C^{m,1/2}` norm,
and for a field without phase the cost is `𝖣^C` only. Lemmas 5.8, 5.9 and 5.10 and the
truncation estimate of Theorem 7.1 read their bounds through it. Does the library prove the
lemma, in its weighted form, on the whole time interval, for fields without phase, and with
the periodic extension from the label cell? This module states the five forms. Neither main
theorem uses this module.

## The idea

By the chain rule (3.1), an Eulerian derivative of `f♮` is the reading of
`(DₐX)⁻ᵀ(∇ₐ + k ∂ₛ) f`. In the norm that weights a label derivative by the radius `ℓ` and a
phase derivative by the width `h`, the label part costs `ℓ⁻¹ ≤ 𝖣^a` and the phase part costs
`|k|/h ≤ 𝖣 λ^(3/2)`, since `h = λ^(-1/2)` and `|k| ≤ 𝖣 λ`; the coefficient `(DₐX)⁻¹` costs a
power of `𝖣`. Iterating `m` times bounds all derivatives of order `m` of the reading at a
time `t` by `(𝖣^C λ^(3/2))^m γ(t)` times the weighted norm of order `m`. The Hölder norm of
order `m` is bounded by the suprema of the derivatives up to the order `m + 1`. A field
without phase has no phase derivative, so the factor `λ^(3/2)` does not occur. In the paper
the oscillatory profiles live on the label cell and are extended periodically; the last
statement shows that the extension is smooth and keeps the bounds when the profile does not
depend on the phase near the faces of the cell.

## Main results

Here `A t` is the inverse label map at the time `t`, `ℓ⁻¹ ≤ D^a`, `h = λ^(-1/2)`, `|k| ≤ D λ`,
and the weighted derivatives of the gradient of `A t`, as a function of the label, are at
most `L D` up to the order `m + 1`.

* **family** `TorusEuler.HierarchyTwistedProfile.paperLemma57_graphWeighted`: (5.44) and
  (5.45). For a profile `f` and `t` in `[t₀, T]`, the sum over the lists of `m` coordinates of
  the suprema of the derivatives of `f♮(t)` is at most `3^m F(m) γ(t) ‖f‖_[m],γ`, and
  `‖f♮(t)‖ ≤ 3(m + 1) F(m + 1) γ(t) ‖f‖_[m+1],γ` in `C^{m,1/2}`, where
  `F(n) = oscillatoryGraphJetCost L n · D^((max(a, 1) + 1) n) λ^(3n/2)`.
* **family** `TorusEuler.HierarchyTwistedProfile.paperLemma57_graphUnweighted`: the same on
  `[0, T]` with `γ` replaced by one and the norms `‖f‖_[n]`.
* **family** `TorusEuler.HierarchyTwistedProfile.paperLemma57_graphMeanWeighted` and
  `TorusEuler.HierarchyTwistedProfile.paperLemma57_graphMean`: for a profile that does not
  depend on the phase, the same two pairs of bounds with
  `F(n) = meanGraphJetCost L n · D^((a + 1) n)`, without a power of `λ`.
* **family** `TorusEuler.paperLemma57_periodicGraphFromCell`: for a profile on the label cell
  that equals a periodic field without phase near the faces of the cell, the periodic
  Eulerian reading is smooth and periodic and satisfies the bounds of the first statement.
* **definition** `TorusEuler.HierarchyTwistedProfile.oscillatoryGraphJetCost` and
  `TorusEuler.HierarchyTwistedProfile.meanGraphJetCost`: the constants
  `(3 · 2^m · 2L)^m 4^m` and `(3 · 2^m · L)^m 4^m` of these bounds.

## Relations

The bound for all derivatives of the reading is
`TorusEuler.HierarchyTwistedProfile.graphRead_frequency_jetBound_weighted`
(`Euler.Torus.Hierarchy.GraphNorms`), and for a field without phase
`TorusEuler.transportedHierarchyMean_frequency_jetBound`; the passage to sums of coordinate
derivatives and to the Hölder norm is `TorusEuler.sum_spatialDerivativeWord_sup_le_of_jetBound`
and `TorusEuler.spatialHolderHalfNorm_le_of_uniformJets`, and the extension from the cell is
`TorusEuler.periodicHierarchyProfile_jetBound`
(`Euler.Torus.Hierarchy.PhysicalHierarchyProfileBounds`). The norms are
`TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm` and
`TorusEuler.HierarchyTwistedProfile.unweightedSeminorm`. `Euler.Torus.Paper.ApproximateSolution`
uses the weighted statement for the oscillation of Lemma 5.8, and
`Euler.Torus.Paper.ParentGraphReadout` supplies the hypotheses on `A t` from a parent flow.

## What stays open

The bounds on the gradient of the inverse label map are hypotheses; for a parent they are
Proposition 5.1. The sums of derivatives run over ordered lists of coordinates, which
contain every multi-index. The profiles of the first four statements are defined on all
labels and are invariant under the lattice shifts of label and phase, so no extension is
needed for them; the hypothesis of the paper that the profile does not depend on the phase
outside the envelope appears only in the last statement, in the form of a collar at the
faces of the cell. The constants are explicit and are not claimed to be the best ones.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smooth_graph_slice (f : HierarchyTwistedProfile T k E) {A : Velocity} {t : ℝ}
    (ht : t ∈ Icc 0 T) (hA : ContDiff ℝ ∞ (A t)) : ContDiff ℝ ∞ (graphRead A f t) := by
  let L : Vec3 →L[ℝ] ℝ := innerSL ℝ k
  exact (contDiff_slice f ht).comp (hA.prodMk (L.contDiff.comp hA))

/-- The explicit order prefactor for the oscillatory graph readout: the number
`(3 · 2^m · 2L)^m · 4^m`, where `L` bounds the coefficients of the inverse label map. It is the
constant `C_m` of (5.44) for an oscillatory profile, before the powers of `𝖣` and `λ`. -/
def oscillatoryGraphJetCost (L : ℝ) (m : ℕ) : ℝ :=
  ((3 : ℝ) * (2 : ℝ) ^ m * (2 * L)) ^ m * (4 : ℝ) ^ m

/-- The explicit order prefactor for the phase-independent graph readout: the number
`(3 · 2^m · L)^m · 4^m`. It is the constant `C_m` of (5.44) for a field without phase. -/
def meanGraphJetCost (L : ℝ) (m : ℕ) : ℝ :=
  ((3 : ℝ) * (2 : ℝ) ^ m * L) ^ m * (4 : ℝ) ^ m

/-- The weighted graph estimates in (5.44) and (5.45). The ordered spatial
word sum controls the multi-index sum, and the Hölder bound spends one
additional spatial derivative.

Let `f` be a profile on `[0, T]`, let `γ` be continuous and positive on `[t₀, T]`, and let `t`
be in `[t₀, T]`. Let `ell > 0`, `h > 0`, `D ≥ 1`, `λ = freq ≥ 1`, `L ≥ 1`, `ell⁻¹ ≤ D^a`,
`h = λ^(-1/2)` and `|k| ≤ D λ`. Let `A t` be smooth with gradient `B(A t x)` at `x`, where `B` is
smooth and `ell^j |DʲB| ≤ L D` for `j ≤ m + 1`. Put
`F(n) = oscillatoryGraphJetCost L n · D^((max(a, 1) + 1) n) · λ^(3n/2)` and let `N(n)` be the
weighted norm `‖f‖_[n],γ`. Then the sum over all lists of `m` coordinates of the suprema of the
corresponding derivatives of the reading `x ↦ f(t, A t x, k·A t x)` is at most
`3^m F(m) γ(t) N(m)`; the reading is of class `C^{m,1/2}`; and its `C^{m,1/2}` norm is at most
`3 (m + 1) F(m + 1) γ(t) N(m + 1)`.

These are (5.44) and (5.45) with `𝖣^C λ^(3/2)` made explicit as `D^(max(a, 1) + 1) λ^(3/2)`
per derivative. Lemma 5.8 reads the oscillation and the residual of the approximate solution
through them. The proof bounds all derivatives of the reading up to the order `m + 1` by
`graphRead_frequency_jetBound_weighted`, sums the coordinate derivatives of order `m`, and
bounds the Hölder quotients of the derivatives of order at most `m` by the suprema of the
next derivatives. -/
theorem paperLemma57_graphWeighted (hT : 0 < T) (f : HierarchyTwistedProfile T k E)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hγpos : ∀ r ∈ Icc t₀ T, 0 < γ r)
    {A : Velocity} {t ell h D freq L : ℝ} {m a : ℕ} {B : Vec3 → Vec3 →L[ℝ] Vec3}
    (ht : t ∈ Icc t₀ T) (hell : 0 < ell) (hh : 0 < h) (hD : 1 ≤ D) (hf : 1 ≤ freq) (hL : 1 ≤ L)
    (hLabel : ell⁻¹ ≤ D ^ a) (hWidth : h = freq ^ (-1 / 2 : ℝ)) (hCarrier : ‖k‖ ≤ D * freq)
    (hA : ContDiff ℝ ∞ (A t)) (hB : ∀ x, B (A t x) = fderiv ℝ (A t) x) (hBreg : ContDiff ℝ ∞ B)
    (hcoeff : ∀ j ≤ m + 1, ∀ x, ell ^ j * ‖iteratedFDeriv ℝ j B x‖ ≤ L * D) :
    let N (n : ℕ) := amplitudeSeminorm False ell h n hT ht₀ htT γ hγ hγpos f
    let factor (n : ℕ) := oscillatoryGraphJetCost L n * D ^ ((max a 1 + 1) * n) *
      freq ^ ((3 : ℝ) * n / 2)
    (∑ i : Fin m → Fin 3, spatialSupNorm (spatialDerivativeWord (List.ofFn i) (graphRead A f t))) ≤
        (3 : ℝ) ^ m * factor m * γ t * N m ∧
      SpatialHolderHalf m (graphRead A f t) ∧
      spatialHolderHalfNorm m (graphRead A f t) ≤
        (3 * (m + 1) : ℝ) * factor (m + 1) * γ t * N (m + 1) := by
  intro N factor
  have hN (n : ℕ) : 0 ≤ N n := apply_nonneg (amplitudeSeminorm False ell h n hT ht₀ htT γ hγ hγpos) f
  have hJets (n : ℕ) (hn : n ≤ m + 1) :
      PhaseJetBound n (factor n * γ t * N n) (graphRead A f t) := by
    have h := graphRead_frequency_jetBound_weighted hT ht₀ htT γ hγ hγpos f
      (t := t) (A := A) (B := B) (ℓ := ell) (D := D) (L := L)
      (n := n) (a := a) (p := 0) (α := 0) (C := N n)
      ht hell hh hD hf hL (hN n) hLabel hWidth hCarrier hA hB hBreg
      (fun j hj => hcoeff j (hj.trans hn)) (by simp only [N, pow_zero, Real.rpow_zero, mul_one, le_refl])
    intro j hj x
    refine (h j hj x).trans_eq ?_
    simp only [add_zero, factor, oscillatoryGraphJetCost]
    ring
  have hg := smooth_graph_slice f ⟨ht₀.trans ht.1, ht.2⟩ hA
  refine ⟨(sum_spatialDerivativeWord_sup_le_of_jetBound hg (hJets m (by omega))).trans_eq (by ring), ?_⟩
  have hNonneg : 0 ≤ factor (m + 1) * γ t * N (m + 1) := by
    have hD₀ := zero_le_one.trans hD
    have hfreq₀ := zero_le_one.trans hf
    have hγ₀ := (hγpos t ht).le
    have hL₀ := zero_le_one.trans hL
    have hn := hN (m + 1)
    dsimp only [factor, oscillatoryGraphJetCost]
    positivity
  obtain ⟨hHolder, hSize⟩ := spatialHolderHalfNorm_le_of_uniformJets hg hNonneg (hJets (m + 1) le_rfl)
  exact ⟨hHolder, hSize.trans_eq (by ring)⟩

/-- The full closed-slab form of Lemma 5.7 uses the unit weight. Under the hypotheses of
`paperLemma57_graphWeighted` on `ell`, `h`, `D`, `λ`, `L`, `k`, `A t` and `B`, for every `t` in
`[0, T]`: the sum over the lists of `m` coordinates of the suprema of the derivatives of the
reading of `f` at the time `t` is at most `3^m F(m) ‖f‖_[m]`, and the reading is of class
`C^{m,1/2}` with norm at most `3 (m + 1) F(m + 1) ‖f‖_[m+1]`, with the same `F`. This is the
sentence of Lemma 5.7 that both bounds hold on `[0, T]` with `γ` replaced by one; the bound for
the remainder of the expansion uses it. It is `paperLemma57_graphWeighted` with `t₀ = 0` and
`γ ≡ 1`. -/
theorem paperLemma57_graphUnweighted (hT : 0 < T) (f : HierarchyTwistedProfile T k E)
    {A : Velocity} {t ell h D freq L : ℝ} {m a : ℕ} {B : Vec3 → Vec3 →L[ℝ] Vec3}
    (ht : t ∈ Icc 0 T) (hell : 0 < ell) (hh : 0 < h) (hD : 1 ≤ D) (hf : 1 ≤ freq) (hL : 1 ≤ L)
    (hLabel : ell⁻¹ ≤ D ^ a) (hWidth : h = freq ^ (-1 / 2 : ℝ)) (hCarrier : ‖k‖ ≤ D * freq)
    (hA : ContDiff ℝ ∞ (A t)) (hB : ∀ x, B (A t x) = fderiv ℝ (A t) x) (hBreg : ContDiff ℝ ∞ B)
    (hcoeff : ∀ j ≤ m + 1, ∀ x, ell ^ j * ‖iteratedFDeriv ℝ j B x‖ ≤ L * D) :
    let N (n : ℕ) := unweightedSeminorm False ell h n hT f
    let factor (n : ℕ) := oscillatoryGraphJetCost L n * D ^ ((max a 1 + 1) * n) *
      freq ^ ((3 : ℝ) * n / 2)
    (∑ i : Fin m → Fin 3, spatialSupNorm (spatialDerivativeWord (List.ofFn i) (graphRead A f t))) ≤
        (3 : ℝ) ^ m * factor m * N m ∧
      SpatialHolderHalf m (graphRead A f t) ∧
      spatialHolderHalfNorm m (graphRead A f t) ≤
        (3 * (m + 1) : ℝ) * factor (m + 1) * N (m + 1) := by
  simpa only [amplitudeSeminorm_apply, unweightedSeminorm, boundedWeightSeminorm_apply, inv_one, mul_one] using
    paperLemma57_graphWeighted hT f le_rfl hT.le (fun _ => 1) continuousOn_const
      (fun _ _ => zero_lt_one) ht hell hh hD hf hL hLabel hWidth hCarrier hA hB hBreg hcoeff

/-- A phase-independent field loses only label derivative powers in the
physical graph estimate, also in the weighted version. Let `f` be a profile that does not
depend on the phase, `γ` continuous and positive on `[t₀, T]` and `t` in `[t₀, T]`. Let
`ell > 0`, `D ≥ 1`, `L ≥ 1`, `ell⁻¹ ≤ D^a`, and let `A t` and `B` be as in
`paperLemma57_graphWeighted`. Put `F(n) = meanGraphJetCost L n · D^((a + 1) n)`. Then the sum
over the lists of `m` coordinates of the suprema of the derivatives of the reading of `f` at
the time `t` is at most `3^m F(m) γ(t) ‖f‖_[m],γ`, and the reading is of class `C^{m,1/2}` with
norm at most `3 (m + 1) F(m + 1) γ(t) ‖f‖_[m+1],γ`. This is the last sentence of Lemma 5.7: for
a field without phase the cost of a derivative is `𝖣^C`, with no power of `λ`. The reading is
the composition of a function of the label with `A t`, and the proof applies the chain rule
for that composition (`transportedHierarchyMean_frequency_jetBound`). -/
theorem paperLemma57_graphMeanWeighted (hT : 0 < T) (f : HierarchyTwistedProfile T k E)
    (hmean : HierarchyPeriodicProfile.PhaseIndependent f.val.val)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hγpos : ∀ r ∈ Icc t₀ T, 0 < γ r)
    {A : Velocity} {t ell h D L : ℝ} {m a : ℕ} {B : Vec3 → Vec3 →L[ℝ] Vec3}
    (ht : t ∈ Icc t₀ T) (hell : 0 < ell) (hD : 1 ≤ D) (hL : 1 ≤ L)
    (hLabel : ell⁻¹ ≤ D ^ a)
    (hA : ContDiff ℝ ∞ (A t)) (hB : ∀ x, B (A t x) = fderiv ℝ (A t) x) (hBreg : ContDiff ℝ ∞ B)
    (hcoeff : ∀ j ≤ m + 1, ∀ x, ell ^ j * ‖iteratedFDeriv ℝ j B x‖ ≤ L * D) :
    let N (n : ℕ) := amplitudeSeminorm False ell h n hT ht₀ htT γ hγ hγpos f
    let factor (n : ℕ) := meanGraphJetCost L n * D ^ ((a + 1) * n)
    (∑ i : Fin m → Fin 3, spatialSupNorm (spatialDerivativeWord (List.ofFn i) (graphRead A f t))) ≤
        (3 : ℝ) ^ m * factor m * γ t * N m ∧
      SpatialHolderHalf m (graphRead A f t) ∧
      spatialHolderHalfNorm m (graphRead A f t) ≤
        (3 * (m + 1) : ℝ) * factor (m + 1) * γ t * N (m + 1) := by
  intro N factor
  have ht' : t ∈ Icc 0 T := ⟨ht₀.trans ht.1, ht.2⟩
  let mean (a : Vec3) := slice f t a 0
  have hReg : ContDiff ℝ ∞ mean := (contDiff_slice f ht').comp (contDiff_id.prodMk contDiff_const)
  have hScaled : scaledPhaseProfile ell h (slice f t) = scaledPhaseProfile ell 1 (fun x _ => mean x) := by
    funext z
    exact hmean (t, ell • z.1, 0) ⟨ht', mem_univ _⟩ (h * z.2)
  have hGraph : graphRead A f t = mean ∘ A t := by
    funext x
    exact hmean (t, A t x, 0) ⟨ht', mem_univ _⟩ _
  have hN (n : ℕ) : 0 ≤ N n := apply_nonneg (amplitudeSeminorm False ell h n hT ht₀ htT γ hγ hγpos) f
  have hNonneg (n : ℕ) : 0 ≤ factor n * γ t * N n := by
    have hD₀ := zero_le_one.trans hD
    have hγ₀ := (hγpos t ht).le
    have hL₀ := zero_le_one.trans hL
    have hn := hN n
    dsimp only [factor, meanGraphJetCost]
    positivity
  have hJets (n : ℕ) (hn : n ≤ m + 1) :
      PhaseJetBound n (factor n * γ t * N n) (graphRead A f t) := by
    have hRaw := scaledPhaseProfile_jetBound_weighted hT ell h n ht₀ htT γ hγ hγpos f ht
    rw [hScaled] at hRaw
    let C := γ t * ((4 : ℝ) ^ n * N n)
    have hC : 0 ≤ C := mul_nonneg (hγpos t ht).le (mul_nonneg (by positivity) (hN n))
    have h :=
      transportedHierarchyMean_frequency_jetBound (a := a) (p := 0) (freq := 1) (alpha := 0) (C := C)
        hell hD zero_lt_one hL hC hLabel hA hB hBreg hReg
        (fun j hj => hcoeff j (hj.trans hn)) (by simpa only [pow_zero, Real.rpow_zero, mul_one] using hRaw)
    rw [hGraph]
    intro j hj x
    refine (h j hj x).trans_eq ?_
    simp only [Real.rpow_zero, add_zero, mul_one, C, factor, meanGraphJetCost]
    ring
  have hg := smooth_graph_slice f ht' hA
  obtain ⟨hHolder, hSize⟩ := spatialHolderHalfNorm_le_of_uniformJets hg (hNonneg (m + 1)) (hJets (m + 1) le_rfl)
  exact ⟨(sum_spatialDerivativeWord_sup_le_of_jetBound hg (hJets m (by omega))).trans_eq (by ring),
    hHolder, hSize.trans_eq (by ring)⟩

/-- The full-slab estimate for a phase-independent field: the bounds of
`paperLemma57_graphMeanWeighted` for every `t` in `[0, T]`, with `γ` replaced by one and the
unweighted norms `‖f‖_[n]`. The mean corrections of the expansion, which are present on the
whole time interval, are read through it. It is the weighted statement with `t₀ = 0` and
`γ ≡ 1`. -/
theorem paperLemma57_graphMean (hT : 0 < T) (f : HierarchyTwistedProfile T k E)
    (hmean : HierarchyPeriodicProfile.PhaseIndependent f.val.val)
    {A : Velocity} {t ell h D L : ℝ} {m a : ℕ} {B : Vec3 → Vec3 →L[ℝ] Vec3}
    (ht : t ∈ Icc 0 T) (hell : 0 < ell) (hD : 1 ≤ D) (hL : 1 ≤ L) (hLabel : ell⁻¹ ≤ D ^ a)
    (hA : ContDiff ℝ ∞ (A t)) (hB : ∀ x, B (A t x) = fderiv ℝ (A t) x) (hBreg : ContDiff ℝ ∞ B)
    (hcoeff : ∀ j ≤ m + 1, ∀ x, ell ^ j * ‖iteratedFDeriv ℝ j B x‖ ≤ L * D) :
    let N (n : ℕ) := unweightedSeminorm False ell h n hT f
    let factor (n : ℕ) := meanGraphJetCost L n * D ^ ((a + 1) * n)
    (∑ i : Fin m → Fin 3, spatialSupNorm (spatialDerivativeWord (List.ofFn i) (graphRead A f t))) ≤
        (3 : ℝ) ^ m * factor m * N m ∧
      SpatialHolderHalf m (graphRead A f t) ∧
      spatialHolderHalfNorm m (graphRead A f t) ≤
        (3 * (m + 1) : ℝ) * factor (m + 1) * N (m + 1) := by
  simpa only [amplitudeSeminorm_apply, unweightedSeminorm, boundedWeightSeminorm_apply, inv_one, mul_one] using
    paperLemma57_graphMeanWeighted (h := h) hT f hmean le_rfl hT.le (fun _ => 1) continuousOn_const
      (fun _ _ => zero_lt_one) ht hell hD hL hLabel hA hB hBreg hcoeff

end

end TorusEuler.HierarchyTwistedProfile

namespace TorusEuler

open HierarchyTwistedProfile

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For data given on the centered label cell, extend the mean and
oscillation to the physical periodic graph with the same jet budgets,
including at the cell faces. This is the collar formulation of Lemma 5.7.

Let `A t` be smooth with a continuous two-sided inverse, commuting with the lattice
translations, with gradient `B(A t x)` and `ell^j |DʲB| ≤ L D` for `j ≤ m + 1`. Let `f t` be a
smooth function of the label and the phase, and `mean t` a smooth periodic function of the
label, such that `f t x q = mean t x` for all phases `q` at every label `x` with
`|xᵢ| > 1/2 - δ` for some coordinate `i`, where `0 < δ ≤ 1/2`. Let `ell, h > 0`, `D, λ, L ≥ 1`,
`ell⁻¹ ≤ D^a`, `h = λ^(-1/2)`, `|k| ≤ D λ`, `γ ≥ 0` and `N(n) ≥ 0`, and assume that the scaled
derivatives of `f t` up to the order `n` are at most `γ N(n)` for `n ≤ m + 1`. Then the Eulerian
reading `g = periodicHierarchyProfile A k f mean t` is smooth and periodic; the sum over the
lists of `m` coordinates of the suprema of its derivatives is at most `3^m K(m)`; and `g` is of
class `C^{m,1/2}` with norm at most `3 (m + 1) K(m + 1)`, where
`K(n) = (3 · 2^n · 2L)^n N(n) D^((max(a, 1) + 1) n) γ λ^(3n/2)`.

This is Lemma 5.7 with its hypotheses as the paper states them: the profile is given on the
label cell, it does not depend on the phase near the faces of the cell, and its phase
average extends periodically. The proof bounds the derivatives of the reading on the cell
(`transportedHierarchyProfile_frequency_jetBound`) and passes to the periodic extension
without loss (`periodicHierarchyProfile_jetBound`). -/
theorem paperLemma57_periodicGraphFromCell
    {A : Velocity} {X : Vec3 → Vec3} {k : Vec3}
    {t δ ell h D freq L γ : ℝ} {f : ℝ → Vec3 → ℝ → E} {mean : ℝ → Vec3 → E}
    {m a : ℕ} {B : Vec3 → Vec3 →L[ℝ] Vec3} {N : ℕ → ℝ}
    (hA : ContDiff ℝ ∞ (A t)) (hX : Continuous X)
    (hLeft : Function.LeftInverse X (A t)) (hRight : Function.LeftInverse (A t) X)
    (hAper : ∀ n : Fin 3 → ℤ, ∀ x, A t (x + latticeVector n) = A t x + latticeVector n)
    (hf : ContDiff ℝ ∞ (Function.uncurry (f t))) (hmean : ContDiff ℝ ∞ (mean t))
    (hmeanPer : SpatiallyPeriodic (mean t)) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 2)
    (hcollar : ∀ x, (∃ i : Fin 3, 1 / 2 - δ < |x i|) → ∀ q, f t x q = mean t x)
    (hell : 0 < ell) (hh : 0 < h) (hD : 1 ≤ D) (hfreq : 1 ≤ freq) (hL : 1 ≤ L)
    (hγ : 0 ≤ γ) (hN : ∀ n, 0 ≤ N n) (hLabel : ell⁻¹ ≤ D ^ a)
    (hWidth : h = freq ^ (-1 / 2 : ℝ)) (hCarrier : ‖k‖ ≤ D * freq)
    (hB : ∀ x, B (A t x) = fderiv ℝ (A t) x) (hBreg : ContDiff ℝ ∞ B)
    (hcoeff : ∀ j ≤ m + 1, ∀ x, ell ^ j * ‖iteratedFDeriv ℝ j B x‖ ≤ L * D)
    (hprofile : ∀ n ≤ m + 1, PhaseJetBound n (γ * N n) (scaledPhaseProfile ell h (f t))) :
    let g := periodicHierarchyProfile A k f mean t
    let K (n : ℕ) := ((3 : ℝ) * (2 : ℝ) ^ n * (2 * L)) ^ n * N n *
      D ^ ((max a 1 + 1) * n) * (γ * freq ^ ((3 : ℝ) * n / 2))
    ContDiff ℝ ∞ g ∧ SpatiallyPeriodic g ∧
      (∑ i : Fin m → Fin 3, spatialSupNorm (spatialDerivativeWord (List.ofFn i) g)) ≤ (3 : ℝ) ^ m * K m ∧
      SpatialHolderHalf m g ∧ spatialHolderHalfNorm m g ≤ (3 * (m + 1) : ℝ) * K (m + 1) := by
  intro g K
  have hj (n : ℕ) (hn : n ≤ m + 1) : PhaseJetBound n (K n) (transportedProfile A k f t) := by
    have hRaw := transportedHierarchyProfile_frequency_jetBound (a := a) (n := n) (p := 0)
      (alpha := 0) (C := N n) (gamma := γ) (f := f)
      hell hh hD hfreq hL (hN n) hγ hLabel hWidth hCarrier hA hB hBreg hf
      (fun j hj => hcoeff j (hj.trans hn))
      (by simpa only [pow_zero, Real.rpow_zero, mul_one] using hprofile n hn)
    simpa only [pow_zero, add_zero, K] using hRaw
  obtain ⟨hg, hPer, hm⟩ := periodicHierarchyProfile_jetBound hA hX hLeft hRight
    hAper hf hmean hmeanPer hδ hδ₁ hcollar (hj m (by omega))
  obtain ⟨_, _, hm₁⟩ := periodicHierarchyProfile_jetBound hA hX hLeft hRight
    hAper hf hmean hmeanPer hδ hδ₁ hcollar (hj (m + 1) le_rfl)
  have hK : 0 ≤ K (m + 1) := by
    have hD₀ := zero_le_one.trans hD
    have hf₀ := zero_le_one.trans hfreq
    have hL₀ := zero_le_one.trans hL
    have hn := hN (m + 1)
    dsimp only [K]
    positivity
  exact ⟨hg, hPer, sum_spatialDerivativeWord_sup_le_of_jetBound hg hm,
    spatialHolderHalfNorm_le_of_uniformJets hg hK hm₁⟩

end

end TorusEuler
