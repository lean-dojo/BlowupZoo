/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalMaterialGraphBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.TimeGraphBounds

/-!
# Space derivatives of the Eulerian reading of the time derivatives of a profile

The Eulerian reading of a profile takes it at the label and phase of the particle at `x`.
`TorusEuler.HierarchyTwistedProfile.norm_iteratedFDeriv_materialGraphRead_weighted_le`: if its time
derivatives have norms weighted by `1/γ` at most `C D^p λ^α`, the derivative of order `m ≤ N` of
their readings is at most a constant times `C D^p γ(t) λ^α (D^(max(a,1)+1) λ^(3/2))^m`. It assumes
`ℓ⁻¹ ≤ D^a`, `h = λ^(-1/2)`, `‖k‖ ≤ D λ` and bounds for the gradient of the inverse flow. Without
phase each derivative costs `D^(a+1)` only
(`TorusEuler.HierarchyTwistedProfile.norm_iteratedFDeriv_materialGraphRead_mean_le`), and
`Euler.Torus.Terminal.PhysicalTimeReadout` uses both.

## Motivation

A profile `f(t, a, s)` of the expansion is read as an Eulerian field `f♮(t, x)` by inserting the
label and the phase of the particle at `x`. The time derivative of `f` at a fixed label and
phase, read in this way, is the material derivative of `f♮`. Section 2 of the auxiliary note
needs the space derivatives of these readings, in the paragraph on Eulerian time derivatives:
Lemma 5.7 of the paper converts bounds in the norms `J_q` into Eulerian bounds, and each space
derivative costs a power of the scale `D` of the parent times `λ^(3/2)` for an oscillatory
profile, and a power of `D` only for a profile without phase. What is the bound, uniformly in
the time order and in the spatial order up to a fixed `N`? This module states it in the form
that the Eulerian time estimates use, for the auxiliary theorem on terminal smoothness.

## The idea

For each time derivative of the profile separately, the bound of Lemma 5.7 applies: the
reading is the composition of the slice of the profile at the time `t` with the map
`x ↦ (A(t, x), k·A(t, x))`, where `A` is the inverse flow, and the chain rule bounds its
derivatives of order `m` by the norm of order `m` of the profile, times a factor that depends
on `m` and on the bounds for the gradient of `A`, times `D^(a+1)` for each derivative if the
profile has no phase, and times `D^(max(a,1)+1) λ^(3/2)` for each derivative if it has. Here
`D^a` bounds the inverse of the label length. The factor that depends on the order increases
with the order, so for `m ≤ N` it may be replaced by its value at `N`. This gives a bound that
is geometric in `m`, with one constant for all `m ≤ N` and all time orders up to `q`.

## Main results

* **definition** `HierarchyTwistedProfile.materialGraphFactor`: the factor
  `(3 · 2^N · L)^N · 4^N` of the chain rule on the graph, at the order `N`, where `L D` bounds
  the gradient of the inverse flow and its label derivatives multiplied by the label length.
* **lemma** `HierarchyTwistedProfile.norm_iteratedFDeriv_materialGraphRead_mean_le`: for a
  profile without phase whose time derivatives up to the order `q` have unweighted norm of
  every order `m ≤ N` at most `C D^p λ^α`, the space derivative of order `m ≤ N` of the reading
  of the time derivative of order `j ≤ q` is at most
  `materialGraphFactor L N * C * D^p * λ^α * (D^(a+1))^m`.
* **lemma** `HierarchyTwistedProfile.norm_iteratedFDeriv_materialGraphRead_weighted_le`: for a
  profile whose time derivatives have norm weighted by `1/γ` at most `C D^p λ^α`, with
  `h = λ^(-1/2)` and a label wave vector of length at most `D λ`, the space derivative of order
  `m ≤ N` of the reading of the time derivative of order `j ≤ q` at a time `t ≥ t₀` is at most
  `materialGraphFactor (2 L) N * C * D^p * γ(t) λ^α * (D^(max(a,1)+1) λ^(3/2))^m`.

## Relations

The two lemmas are `HierarchyTwistedProfile.graphRead_frequency_jetBound_mean`
(`Euler.Torus.Hierarchy.GraphReadoutBounds`) and
`HierarchyTwistedProfile.graphRead_frequency_jetBound_weighted`
(`Euler.Torus.Hierarchy.GraphNorms`), the two parts of Lemma 5.7 of the paper, applied to the
time derivatives `HierarchyTwistedProfile.timeJet` of a profile, with
`HierarchyTwistedProfile.timeJet_phaseIndependent` for the profile without phase. They are used
in `Euler.Torus.Terminal.PhysicalTimeReadout`, which passes from these readings to the Eulerian
time derivatives of the fields, and the factor enters the constants of
`Euler.Torus.Terminal.ScheduledGraphScalars` and `Euler.Torus.Terminal.ScheduledGraphReadout`.

## What stays open

The bounds for the time derivatives of the profile in the profile norms and the bounds for the
gradient of the inverse flow are hypotheses. The Eulerian time derivative at a fixed point of
space differs from the reading of the time derivative of the profile by advection terms, which
are treated in `Euler.Torus.Terminal.PhysicalTimeReadout`.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fixed-order graph factor in the mean and oscillatory material readouts: the constant
`(3 * 2 ^ N * L) ^ N * 4 ^ N` of the chain rule for the Eulerian reading of a profile at the
order `N`, when the gradient of the inverse flow and its scaled label derivatives up to the
order `N` are at most `L` times the scale of the parent. For `L ≥ 1` it increases with `N`, so
it bounds the factor of every order `m ≤ N`. -/
def materialGraphFactor (L : ℝ) (N : ℕ) : ℝ :=
  ((3 : ℝ) * (2 : ℝ) ^ N * L) ^ N * (4 : ℝ) ^ N

private theorem materialGraphFactor_mono {L : ℝ} (hL : 1 ≤ L) :
    Monotone (materialGraphFactor L) := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  intro m n hmn
  unfold materialGraphFactor
  have hbase : (3 : ℝ) * (2 : ℝ) ^ m * L ≤ 3 * 2 ^ n * L :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) hmn) (by norm_num)) hL₀
  have hbase1 : 1 ≤ (3 : ℝ) * (2 : ℝ) ^ n * L :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ (by norm_num))) hL
  exact mul_le_mul ((pow_le_pow_left₀ (by positivity) hbase _).trans (pow_le_pow_right₀ hbase1 hmn))
    (pow_le_pow_right₀ (by norm_num) hmn) (by positivity) (by positivity)

local notation "I" => Icc (0 : ℝ) T

/-- The time jets of a phase-independent profile incur only the fixed label
scale on the Eulerian graph. Let `f` be a profile on `[0, T]` that does not depend on the
phase, and `t` a time of `[0, T]`. Let `ℓ > 0`, `D ≥ 1`, `L ≥ 1`, `freq > 0`, `C ≥ 0` and
`ℓ⁻¹ ≤ D ^ a`. Let `A t` be a smooth map from positions to labels whose gradient at `x` is
`B (A t x)`, with `B` smooth and `ℓ ^ m * ‖∇ᵐB‖ ≤ L * D` for `m ≤ N`. Suppose that for all
`i ≤ q` and `m ≤ N` the unweighted norm of order `m` of the time derivative of order `i` of `f`
is at most `C * D ^ p * freq ^ α`. Then for `j ≤ q` and `m ≤ N` the space derivative of order `m`
of the Eulerian reading `x ↦ (∂ₜʲ f)(t, A t x, k·A t x)` has norm at most
`materialGraphFactor L N * C * D ^ p * freq ^ α * (D ^ (a + 1)) ^ m` at every point. No power of
`freq` is lost for a space derivative. This is the last assertion of Lemma 5.7 of the paper for
the time derivatives of a mean, and the bound (2.4) of the auxiliary note for the mean part of
the correction rests on it. The proof applies the bound for one profile to the time derivative
of order `j` and replaces the factor of the order `m` by that of the order `N`. -/
theorem norm_iteratedFDeriv_materialGraphRead_mean_le
    (hT : 0 < T) (f : HierarchyTwistedProfile T k E)
    (hmean : HierarchyPeriodicProfile.PhaseIndependent f.val.val)
    {A : Velocity} {t ℓ h D freq L C α : ℝ} {N j q a p : ℕ}
    {B : Vec3 → Vec3 →L[ℝ] Vec3}
    (ht : t ∈ I) (hℓ : 0 < ℓ) (hD : 1 ≤ D) (hf : 0 < freq)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hLabel : ℓ⁻¹ ≤ D ^ a)
    (hA : ContDiff ℝ ∞ (A t)) (hB : ∀ x, B (A t x) = fderiv ℝ (A t) x)
    (hBreg : ContDiff ℝ ∞ B)
    (hcoeff : ∀ m ≤ N, ∀ x, ℓ ^ m * ‖iteratedFDeriv ℝ m B x‖ ≤ L * D)
    (hNorm : ∀ i ≤ q, ∀ m ≤ N, unweightedSeminorm False ℓ h m hT (timeJet hT i f) ≤
      C * D ^ p * freq ^ α)
    (hj : j ≤ q) (m : ℕ) (hm : m ≤ N) (x : Vec3) :
    ‖iteratedFDeriv ℝ m (graphRead A (timeJet hT j f) t) x‖ ≤
      ((((3 : ℝ) * (2 : ℝ) ^ N * L) ^ N * (4 : ℝ) ^ N) * C * D ^ p * freq ^ α) *
        (D ^ (a + 1)) ^ m := by
  have h := graphRead_frequency_jetBound_mean hT (timeJet hT j f)
    (timeJet_phaseIndependent hT f hmean j) (a := a) ht hℓ hD hf hL hC hLabel
    hA hB hBreg (fun i hi => hcoeff i (hi.trans hm)) (hNorm j hj m hm)
  refine (h m le_rfl x).trans ?_
  have hfα := Real.rpow_nonneg hf.le α
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  calc
    _ = (materialGraphFactor L m * C * D ^ p * freq ^ α) * (D ^ (a + 1)) ^ m := by
      rw [pow_add D ((a + 1) * m) p, pow_mul D (a + 1) m]
      unfold materialGraphFactor
      ring
    _ ≤ (materialGraphFactor L N * C * D ^ p * freq ^ α) * (D ^ (a + 1)) ^ m := by
      gcongr
      exact materialGraphFactor_mono hL hm

/-- The oscillatory graph rate preserves the amplitude weight and incurs
one carrier and one phase-width cost for each added spatial derivative. Let `f` be a profile on
`[0, T]`, `γ` continuous and positive on `[t₀, T]`, and `t` a time of `[t₀, T]`. Let `ℓ > 0`,
`D ≥ 1`, `L ≥ 1`, `freq ≥ 1`, `C ≥ 0`, `ℓ⁻¹ ≤ D ^ a`, let the phase length be
`h = freq ^ (-1 / 2)` and the label wave vector satisfy `‖k‖ ≤ D * freq`. Let `A t` and `B` be as
in `norm_iteratedFDeriv_materialGraphRead_mean_le`. Suppose that for all `i ≤ q` and `m ≤ N` the
norm of order `m` weighted by `1/γ` of the time derivative of order `i` of `f` is at most
`C * D ^ p * freq ^ α`. Then for `j ≤ q` and `m ≤ N` the space derivative of order `m` of the
Eulerian reading of the time derivative of order `j` of `f` at the time `t` has norm at most
`materialGraphFactor (2 * L) N * C * D ^ p * (γ t * freq ^ α)` times
`(D ^ (max a 1 + 1) * freq ^ (3 / 2)) ^ m`. Each space derivative costs a power of `D` times
`freq ^ (3 / 2)`, and the size `γ t` of the seed is kept. This is (5.44) of Lemma 5.7 of the
paper for the time derivatives of an oscillatory profile. The proof applies the bound for one
profile to the time derivative of order `j` and replaces the factor of the order `m` by that of
the order `N`. -/
theorem norm_iteratedFDeriv_materialGraphRead_weighted_le
    (hT : 0 < T) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T)
    (γ : ℝ → ℝ) (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ r ∈ Icc t₀ T, 0 < γ r)
    (f : HierarchyTwistedProfile T k E)
    {A : Velocity} {t ℓ h D freq L C α : ℝ} {N j q a p : ℕ}
    {B : Vec3 → Vec3 →L[ℝ] Vec3}
    (ht : t ∈ Icc t₀ T) (hℓ : 0 < ℓ) (hh : 0 < h) (hD : 1 ≤ D) (hf : 1 ≤ freq)
    (hL : 1 ≤ L) (hC : 0 ≤ C) (hLabel : ℓ⁻¹ ≤ D ^ a) (hWidth : h = freq ^ (-1 / 2 : ℝ))
    (hCarrier : ‖k‖ ≤ D * freq)
    (hA : ContDiff ℝ ∞ (A t)) (hB : ∀ x, B (A t x) = fderiv ℝ (A t) x)
    (hBreg : ContDiff ℝ ∞ B)
    (hcoeff : ∀ m ≤ N, ∀ x, ℓ ^ m * ‖iteratedFDeriv ℝ m B x‖ ≤ L * D)
    (hNorm : ∀ i ≤ q, ∀ m ≤ N,
      amplitudeSeminorm False ℓ h m hT ht₀ htT γ hγ hpos (timeJet hT i f) ≤
        C * D ^ p * freq ^ α)
    (hj : j ≤ q) (m : ℕ) (hm : m ≤ N) (x : Vec3) :
    ‖iteratedFDeriv ℝ m (graphRead A (timeJet hT j f) t) x‖ ≤
      ((((3 : ℝ) * (2 : ℝ) ^ N * (2*L)) ^ N * (4 : ℝ) ^ N) * C * D ^ p * (γ t * freq ^ α)) *
        (D ^ (max a 1 + 1) * freq ^ (3/2 : ℝ)) ^ m := by
  have hs := graphRead_frequency_jetBound_weighted (a := a) (p := p)
    hT ht₀ htT γ hγ hpos (timeJet hT j f) ht hℓ hh hD hf hL hC hLabel hWidth hCarrier
    hA hB hBreg (fun i hi => hcoeff i (hi.trans hm)) (hNorm j hj m hm)
  refine (hs m le_rfl x).trans ?_
  have hf' : 0 < freq := zero_lt_one.trans_le hf
  have hfα := Real.rpow_nonneg hf'.le α
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hγ₀ : 0 ≤ γ t := (hpos t ht).le
  have hL' : 1 ≤ 2 * L := one_le_mul_of_one_le_of_one_le (by norm_num) hL
  have hExp : (3 : ℝ) * m / 2 + α = (3/2 : ℝ) * m + α := by ring
  calc
    _ = (materialGraphFactor (2*L) m * C * D ^ p * (γ t * freq ^ α)) *
          (D ^ (max a 1 + 1) * freq ^ (3/2 : ℝ)) ^ m := by
      rw [hExp, Real.rpow_add hf', Real.rpow_mul_natCast hf'.le,
        mul_pow (D ^ (max a 1 + 1)) (freq ^ (3/2 : ℝ)) m,
        ← pow_mul D (max a 1 + 1) m, pow_add D ((max a 1 + 1) * m) p]
      unfold materialGraphFactor
      ring
    _ ≤ (materialGraphFactor (2*L) N * C * D ^ p * (γ t * freq ^ α)) *
          (D ^ (max a 1 + 1) * freq ^ (3/2 : ℝ)) ^ m := by
      gcongr
      exact materialGraphFactor_mono hL' hm

end

end TorusEuler.HierarchyTwistedProfile
