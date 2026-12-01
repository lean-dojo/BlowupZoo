/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperApproximateSolution.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.CentralRemainder
public import Euler.Torus.Hierarchy.PhysicalPressureBounds
public import Euler.Torus.Hierarchy.PhysicalVelocityBounds
public import Euler.Torus.Paper.GraphReadout

/-!
# Lemmas 5.8 and 5.9: the approximate solution, its pressure and its gradient at the origin

## Motivation

Subsection 5.6 of the paper reads the expansion of depth `P` over a parent `U` in Eulerian
coordinates: `V = U + W♮` and `Π = p_U + 𝖯♮`, where `f♮(t, X(t, a)) = f(t, a, k·a)`. Lemma 5.8
says that `V` is smooth, odd and divergence free, that `∂ₜV + (V·∇)V + ∇Π = R_P♮ + R_χ♮`,
which is (5.46), and gives the bounds (5.47) and (5.48). Lemma 5.9 gives the two facts that the
next step needs: the added pressure has Hessian at most `C_step λ^(-1/4) Id`, which is (5.49),
and at the origin `∇V = ∇U + χ a ⊗ κ + E_c` with `|E_c| ≤ λ^(-1/3)`, which is (5.50). The first
keeps the endpoint problem of the next step coercive; the second is the shear that amplifies
the next wave. Does the library prove these statements for the expansion that it constructs?
This module proves the equation, the Hölder bound for the oscillation and the two conclusions
of Lemma 5.9, each from the bounds of Theorem 5.6 for the levels. Neither main theorem uses
this module.

## The idea

The equation is the profile identity of Proposition 5.4 read on the graph `s = k·a`: there
the Eulerian gradient, the material derivative and the advection of a profile become the
operators of the expansion, so the Euler residual of `(V, Π)` is the reading of the remainder
`R_P` and of the two terms that the derivative of the switch leaves. For the bounds, an
Eulerian derivative of an oscillatory profile costs a power of `𝖣` and `λ^(3/2)`, by Lemma
5.7, and the sum over the levels of the bounds of Theorem 5.6 is of the size of the leading
wave, `λ^(-5/4)`. The pressure is split into three parts. For the leading pressure the Hessian
has the leading term `-c F_h' κ ⊗ κ` with `c ≥ 0`, and `F_h' ≥ -C h` bounds it from above; this
is the only part that is bounded only as a quadratic form. The higher oscillatory pressures
and the mean pressures are bounded in norm, by `λ^(-5/12)` and `λ^(-5/2)`. At the origin the
leading wave has the gradient `χ a ⊗ κ`, because the envelope is one and the profile has
slope one there; everything else is at most `C_step λ^(-5/12)`, and the condition
`C_step λ^(-1/12) ≤ 1` turns this into `λ^(-1/3)`.

## Main results

Here `b` is the data of an expansion of depth `P` over a parent with flow `X` on `[0, T]`
(`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData`).

* **family**
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paperLemma58_approximateEquation`:
  (5.46). If `b` has the properties of an approximate solution, then `V` and `Π` are smooth on
  `[0, T] × ℝ³`, `V` is odd and divergence free, and the Euler residual of `(V, Π)` is the
  reading on the graph of `R_P` plus that of the two switch terms.
* **family**
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paperLemma58_oscillationHolder`:
  the first bound of (5.48). If the levels `1, …, P` satisfy the bounds of Theorem 5.6 at the
  order `m + 1` with the loss `D^r` and the constant `C`, then
  `‖W_osc♮(t)‖ ≤ C_m D^(b(m+2)) λ^(3(m+1)/2 - 5/4)` in `C^{m,1/2}` for every `t` in `[0, T]`, with
  an explicit `C_m` and any `b ≥ max(a, 1) + 1, 2r`.
* **family**
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paperLemma59_leadingSeedReadout`:
  when the leading wave of `b` is the switched wave of a localized seed with a pressure budget
  `B`, `K`, the leading pressure has Hessian at most `(2B³ + (3B⁴ + B²)K) λ^(-1/4) Id`, and the
  leading velocity has the gradient `χ(t) a(t, 0) ⊗ κ(t, 0)` at the origin.
* **family**
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paperLemma59_higherMeanHessians`:
  from the bounds of the levels at the orders up to two, the Hessian of the sum of the higher
  oscillatory pressures is at most a constant times `λ^(-5/12)`, which is (5.52), and the
  Hessian of the sum of the mean pressures is at most a constant times
  `D^(6r+2a+2) λ^(-5/2)`.
* **family**
  `TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.paperLemma59_pressureCenter`:
  Lemma 5.9. If the three Hessian bounds hold with constants whose sum is at most the step
  constant, the leading velocity has the gradient `χ a ⊗ κ` at the origin on `[t₀, T]`, the
  levels satisfy the bounds of Theorem 5.6 at the order one, and `C_step λ^(-1/12) ≤ 1`, then
  `D²(Π - p_U) ≤ C_step λ^(-1/4) Id` on `[0, T] × ℝ³` and
  `∇V(t, 0) = ∇U(t, 0) + χ(t) a(t) ⊗ κ(t) + E(t)` with `|E(t)| ≤ λ^(-1/3)` on `[t₀, T]`.

## Relations

The properties of an approximate solution are
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationProperties`, proved by
`TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData.assemble`
(`Euler.Torus.Hierarchy.PhysicalApproximation`). The residual identity is
`PhysicalApproximationData.residual_eq_graph_tail_add_switch`, and the sums over the levels
are `PhysicalApproximationData.velocityProfileSums_of_actualLevels`
(`Euler.Torus.Hierarchy.PhysicalVelocityBounds`). The graph estimate is
`TorusEuler.HierarchyTwistedProfile.paperLemma57_graphWeighted`
(`Euler.Torus.Paper.GraphReadout`). The three Hessian bounds and their sum are
`PhysicalApproximationData.leadingPressure_hessian_upper_of_seed`,
`PhysicalApproximationData.norm_higherOscillatoryPressure_hessian_le_of_actualLevels`,
`PhysicalApproximationData.norm_meanPressure_hessian_le_of_orderTwo` and
`PhysicalApproximationData.pressureCorrection_hessian_upper_at_stepScale`
(`Euler.Torus.Hierarchy.PhysicalPressureBounds`), and the error at the origin is
`PhysicalApproximationData.norm_centralRemainder_le`
(`Euler.Torus.Hierarchy.CentralRemainder`). The other bounds of Lemma 5.8 are
`PhysicalApproximationData.oscillation_sup_of_actualLevels`,
`PhysicalApproximationData.meanCorrection_holder_of_actualLevels` and
`PhysicalApproximationData.residual_holder_of_measuredTail_and_primary`.
`Euler.Torus.Paper.PhysicalStepStatements` imports this module, and
`TorusEuler.HierarchyTwistedProfile.TruncatedHierarchyParent.exists_paper_physicalLaterStep`
(`Euler.Torus.Paper.PhysicalLaterStep`) states Lemmas 5.8, 5.9 and 5.10 together for the
expansion of every admissible switch.

## What stays open

The statements here are conditional. The bounds of Theorem 5.6 for the levels, written with
`TorusEuler.HierarchyLevelBound`, the bounds for the coefficients of the parent, and in
`paperLemma59_pressureCenter` the three Hessian bounds are hypotheses; other modules of this
folder supply them from the standing hypotheses of a step. The constants are explicit and
are not the `C_{m,P}` of the paper; the exponent of `𝖣` is linear in the order as in (5.48).
The bounds for the mean and for the residual in (5.48), and the bound (5.47), are not in this
module.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData

open HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3} {U : Velocity} {X : ℝ → Velocity} {p : Pressure}
  {hT : 0 < T} {d : ParentGeometry hT U X k} {P : ℕ}
  (b : PhysicalApproximationData d p P)

local notation "I" => Icc (0 : ℝ) T
local notation "J" => Set.prod (Icc (0 : ℝ) T) (univ : Set Vec3)

/-- The exact approximate equation and its two residual terms, in the
notation of (5.46). Let `b` be the data of an expansion of depth `P` over a parent `(U, p)` with
flow `X` on `[0, T]`, with the properties `PhysicalApproximationProperties b`. Then the velocity
`V = U + W♮` and the pressure `Π = p + 𝖯♮` are smooth on `[0, T] × ℝ³`; at each time of `[0, T]`
the velocity is odd and divergence free; and `∂ₜV + (V·∇)V + ∇Π` is the reading on the graph of
the remainder `R_P` of the expansion plus the reading of the two switch terms, the one of the
leading wave and the one of its divergence correction. Their sum is `R_χ` of (3.8). This is
the first assertion of Lemma 5.8: the residual of the parent is cancelled exactly. The proof
combines the fields of `props` with `residual_eq_graph_tail_add_switch`. -/
theorem paperLemma58_approximateEquation (props : PhysicalApproximationProperties b) :
    ContDiffOn ℝ ∞ (Function.uncurry b.velocity) J ∧
    ContDiffOn ℝ ∞ (Function.uncurry b.pressure) J ∧
    (∀ t ∈ I, Function.Odd (b.velocity t) ∧ ∀ x, divergence (b.velocity t) x = 0) ∧
    ∀ t ∈ I, momentumResidual I b.velocity b.pressure t =
      graphRead (fun r => X r 0) (b.operators.remainder b.profiles P) t +
      graphRead (fun r => X r 0) (b.leading.leadingSwitch + b.leading.completionSwitch) t := by
  refine ⟨props.velocity_smooth, props.pressure_smooth,
    fun t ht => ⟨(props.reflection t ht).1, props.divergence_free t ht⟩, ?_⟩
  intro t ht
  rw [show momentumResidual I b.velocity b.pressure t = b.residual t from funext (props.residual_exact t ht)]
  exact b.residual_eq_graph_tail_add_switch t

/-- The oscillatory Hölder estimate in (5.48), through any prescribed
spatial order. Its parent exponent is linear in the spatial order and
its carrier exponent is exactly the one in the paper.

Let `P ≥ 1`, `λ = freq ≥ 1`, `D ≥ 1`, `L ≥ 1`, `C ≥ 0`, let the radius `ell` and the width `h` be
positive with `ell⁻¹ ≤ D^a` and `h = λ^(-1/2)`, let `|k| ≤ D λ`, and let `bExp ≥ max(a, 1) + 1` and
`bExp ≥ 2r`. Let `γ` be continuous and positive with `γ ≤ 1` on `[t₀, T]`, and let the
oscillation vanish before `t₀`. Assume that every level `1 ≤ i ≤ P` satisfies the bounds of
Theorem 5.6 at the order `m + 1` (`HierarchyLevelBound`, with the loss `D^r` and the constant
`C`), and that the gradient of the inverse flow, as a function `B` of the label, has weighted
derivatives up to the order `m + 1` at most `L D`. Then for every `t` in `[0, T]` the oscillation
`W_osc♮(t)` is of class `C^{m,1/2}` and
`‖W_osc♮(t)‖ ≤ C_m D^(bExp (m + 2)) λ^(3(m + 1)/2 - 5/4)`, where
`C_m = 3 (m + 1) · oscillatoryGraphJetCost L (m + 1) · 2 P C`.

This is the first bound of (5.48); in Theorem 7.1 it controls the Fourier tail of the
truncation. The proof sums the bounds of the levels to `‖W_osc‖ ≤ 2 P C D^(2r) λ^(-5/4)` in
the weighted norm of order `m + 1` and applies `paperLemma57_graphWeighted`; before `t₀` the
oscillation is zero. -/
theorem paperLemma58_oscillationHolder (hP : 1 ≤ P)
    {ell h freq C D L : ℝ} {a r bExp m : ℕ}
    (hf : 1 ≤ freq) (hC : 0 ≤ C) (hell : 0 < ell) (hh : 0 < h)
    (hD : 1 ≤ D) (hL : 1 ≤ L) (hLabel : ell⁻¹ ≤ D ^ a)
    (hWidth : h = freq ^ (-1 / 2 : ℝ)) (hCarrier : ‖k‖ ≤ D * freq)
    (hExp : max a 1 + 1 ≤ bExp) (hr : 2 * r ≤ bExp)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hγmax : ∀ t ∈ Icc t₀ T, γ t ≤ 1)
    (hinactive : ∀ t ∈ I, t < t₀ → b.oscillation t = 0)
    (hlevels : ∀ i ∈ Finset.Icc 1 P, HierarchyLevelBound
      (actualMeasuredLevels b.operators b.profiles P b.leading.completionSwitch b.parentResidual
        freq (zero_le_one.trans hf) ell h hT ht₀ htT γ hγ hpos) freq (D ^ r) C (m + 1) i)
    (B : ℝ → Vec3 → Vec3 →L[ℝ] Vec3)
    (hA : ∀ t ∈ I, ContDiff ℝ ∞ (X t 0))
    (hB : ∀ t ∈ I, ∀ x, B t (X t 0 x) = fderiv ℝ (X t 0) x)
    (hBreg : ∀ t ∈ I, ContDiff ℝ ∞ (B t))
    (hcoeff : ∀ t ∈ I, ∀ j ≤ m + 1, ∀ x, ell ^ j * ‖iteratedFDeriv ℝ j (B t) x‖ ≤ L * D) :
    let Cm := (3 * (m + 1) : ℝ) * oscillatoryGraphJetCost L (m + 1) *
      (2 * ((Finset.Icc 1 P).card : ℝ) * C)
    ∀ t ∈ I, SpatialHolderHalf m (b.oscillation t) ∧
      spatialHolderHalfNorm m (b.oscillation t) ≤
        Cm * D ^ (bExp * (m + 2)) * freq ^ ((3 : ℝ) * ((m : ℝ) + 1) / 2 - 5 / 4) := by
  intro Cm t ht
  let F := b.profiles.velocity P - b.operators.average (b.profiles.velocity P)
  let N := amplitudeSeminorm False ell h (m + 1) hT ht₀ htT γ hγ hpos F
  let prefactor := (3 * (m + 1) : ℝ) * oscillatoryGraphJetCost L (m + 1)
  let C₀ := 2 * ((Finset.Icc 1 P).card : ℝ) * C
  let dExp := (max a 1 + 1) * (m + 1)
  have hCm : Cm = prefactor * C₀ := rfl
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hPre : 0 ≤ prefactor := by
    have hL₀ := zero_le_one.trans hL
    dsimp only [prefactor, oscillatoryGraphJetCost]
    positivity
  have hPower : dExp + 2 * r ≤ bExp * (m + 2) := by
    dsimp only [dExp]
    calc
      _ ≤ bExp * (m + 1) + bExp := Nat.add_le_add (Nat.mul_le_mul_right _ hExp) hr
      _ = _ := by
        rw [show m + 2 = m + 1 + 1 by omega]
        simp only [Nat.mul_add, Nat.mul_one]
  by_cases hactive : t₀ ≤ t
  -- after the activation time: sum the bounds of the levels in the weighted norm
  · have ht' : t ∈ Icc t₀ T := ⟨hactive, ht.2⟩
    have hMeasured := (b.velocityProfileSums_of_actualLevels hP (m + 1) hf
      (one_le_pow₀ hD) hC ht₀ htT γ hγ hpos hlevels).1
    have hNorm : N ≤ C₀ * D ^ (2 * r) * freq ^ (-5 / 4 : ℝ) := by
      refine hMeasured.trans_eq ?_
      rw [← pow_mul, Nat.mul_comm r 2]
    -- read the oscillatory profile on the graph: each derivative costs `D^(max a 1 + 1) λ^(3/2)`
    obtain ⟨_, hreg, hsize⟩ :=
      paperLemma57_graphWeighted hT F ht₀ htT γ hγ hpos
        (A := fun s => X s 0) (B := B t) (m := m) (a := a) (L := L)
        ht' hell hh hD hf hL hLabel hWidth hCarrier
        (hA t ht) (hB t ht) (hBreg t ht) (hcoeff t ht)
    change SpatialHolderHalf m (b.oscillation t) at hreg
    change spatialHolderHalfNorm m (b.oscillation t) ≤
      (3 * (m + 1) : ℝ) * (oscillatoryGraphJetCost L (m + 1) * D ^ dExp *
        freq ^ ((3 : ℝ) * ↑(m + 1) / 2)) * γ t * N at hsize
    refine ⟨hreg, hsize.trans ?_⟩
    have hDP : 0 ≤ D ^ dExp := pow_nonneg (zero_le_one.trans hD) _
    have hf₀ := zero_lt_one.trans_le hf
    have hF := Real.rpow_nonneg hf₀.le ((3 : ℝ) * ↑(m + 1) / 2)
    have hG := (hpos t ht').le
    -- combine the two bounds, with `γ ≤ 1`, and collect the powers of `D` and `λ`
    calc
      _ = (prefactor * D ^ dExp * freq ^ ((3 : ℝ) * ↑(m + 1) / 2)) * γ t * N := by
        dsimp only [prefactor]
        ring_nf
      _ ≤ (prefactor * D ^ dExp * freq ^ ((3 : ℝ) * ↑(m + 1) / 2)) * 1 *
          (C₀ * D ^ (2 * r) * freq ^ (-5 / 4 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hγmax t ht') (mul_nonneg (mul_nonneg hPre hDP) hF))
          hNorm (apply_nonneg _ _) (by positivity)
      _ = Cm * D ^ (dExp + 2 * r) * freq ^ ((3 : ℝ) * ((m : ℝ) + 1) / 2 - 5 / 4) := by
        rw [hCm, pow_add, sub_eq_add_neg, Real.rpow_add hf₀]
        push_cast
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hPower) (hCm ▸ mul_nonneg hPre hC₀))
        (by positivity)
  -- before the activation time the oscillation vanishes
  · rw [hinactive t ht (lt_of_not_ge hactive)]
    have hZeroJets : PhaseJetBound (m + 1) 0 (0 : Vec3 → Vec3) := by
      intro j hj x
      simp
    have hs : ContDiff ℝ ∞ (0 : Vec3 → Vec3) := contDiff_const
    obtain ⟨hzero, hzeroNorm⟩ := spatialHolderHalfNorm_le_of_uniformJets (m := m) hs le_rfl hZeroJets
    have hCpos := hCm ▸ mul_nonneg hPre hC₀
    exact ⟨hzero, (by simpa only [mul_zero] using hzeroNorm : spatialHolderHalfNorm m (0 : Vec3 → Vec3) ≤ 0).trans
      (by positivity)⟩

/-- The same leading seed gives the signed pressure Hessian and the exact
central rank-one velocity derivative used in Lemma 5.9. Let `seed` be a localized seed over
the parent, for the gradient `M = ∇U ∘ X` and the wave vector `κ = (DₐX)⁻ᵀ k`, with the
amplitude `center t` at the origin, and let the leading velocity and pressure of `b` be the
switched wave and the switched pressure of this seed. Let `U` be smooth, periodic and odd with
flow `X`, and let the seed satisfy the pressure budget with constants `B` and `K` at every
time of `[0, T]`. Then at every time of `[0, T]` and every point,
`v·D²𝗽₁♮ v ≤ (2B³ + (3B⁴ + B²)K) λ^(-1/4) |v|²` for all `v`, and the gradient of the leading
velocity at the origin is `χ(t) a(t, 0) ⊗ κ(t, 0)`, with `χ` the switch.

These are the two properties of the leading wave in the proof of Lemma 5.9: the bound from
above for the first tensor of (5.51), and the rank-one gradient of (5.50). They follow from
`leadingPressure_hessian_upper_of_seed` and
`LocalizedAmplitude.SeedOn.hasFDerivAt_twistedLeading_parentGraph_origin`. -/
theorem paperLemma59_leadingSeedReadout
    {center : ℝ → Vec3} {t₀ ell D C rate h freq B K : ℝ}
    (seed : LocalizedAmplitude.SeedOn (fun t a => fderiv ℝ (U t) (X 0 t a))
      (fun t a => labelWaveVector X 0 a k t) center t₀ T ell D C)
    (reg : seed.HierarchyRegularity rate h)
    (hSeedVelocity : b.leading.output.V = seed.twistedLeading reg k)
    (hSeedPressure : b.leading.output.p = seed.twistedPressure reg k)
    (hX : IsLabelFlowOn U X I) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hPer : ∀ t ∈ I, SpatiallyPeriodic (U t)) (hOdd : ∀ t ∈ I, Function.Odd (U t))
    (hBudget : ∀ t ∈ I, seed.PrimaryPressureBudget (fun u => X u 0) k rate h t freq B K) :
    (∀ t ∈ I, ∀ x v, ⟪v, fderiv ℝ (gradient (b.leadingPressure t)) x v⟫_ℝ ≤
      ((2 * B ^ 3 + (3 * B ^ 4 + B ^ 2) * K) * freq ^ (-1 / 4 : ℝ)) * ‖v‖ ^ 2) ∧
    ∀ t ∈ I, fderiv ℝ (b.leadingVelocity t) 0 = waveSwitch t₀ rate t •
      InnerProductSpace.rankOne ℝ (center t) (labelWaveVector X 0 0 k t) := by
  refine ⟨b.leadingPressure_hessian_upper_of_seed seed reg hSeedPressure hX hU hPer hBudget, ?_⟩
  intro t ht
  rw [leadingVelocity, hSeedVelocity]
  exact (LocalizedAmplitude.SeedOn.hasFDerivAt_twistedLeading_parentGraph_origin
    (seed := seed) reg hX hU hPer hOdd ht).fderiv

/-- The two nonleading pressure Hessians in Lemma 5.9 follow from the
same order-two measured hierarchy. The mean pressure uses its physical
Poisson equation and the selected mean velocity and force.

Let `P ≥ 1`, let `U` be smooth, periodic and divergence free with flow `X`, and let the leading
input vanish before `t₀` and at the labels outside a closed set `S`. Let `D ≥ 1`, `λ = freq ≥ 1`,
`h = λ^(-1/2)`, `ell⁻¹ ≤ Aell`, `|k| ≤ Kwave λ`, `ell⁻¹ Cjet ≤ D^a`, and let `γ` be continuous and
positive with `γ ≤ 1` on `[t₀, T]`. Assume that the weighted label derivatives of the inverse
deformation up to the order two, and of its adjoint, of the gradient of the parent along the
flow and of the projection `P_κ` up to the order one, are at most `Cjet`; that `∇U(t)` has
`C^{0,1/2}` norm at most `Cparent D²`; and that the levels `1, …, P` satisfy the bounds of
Theorem 5.6 at the orders `n ≤ 2`, with the loss `D^r` and the constant `C`. Then on
`[0, T] × ℝ³` the Hessian of the sum of the oscillatory pressures of the levels `2, …, P` has
norm at most `higherOscillatoryHessianPrefactor P C (D^r) Cjet Aell Kwave · λ^(-5/12)`, and the
Hessian of the sum of the mean pressures has norm at most
`48 ‖pressureHessianMultiplier‖ · 13824 (P - 1) C (1 + Cparent) · D^(6r + 2a + 2) λ^(-5/2)`.

The first bound is (5.52); the second is the bound for the mean pressures at the end of the
proof of Lemma 5.9, where the pressure solves a Poisson equation and `D²Δ⁻¹` is bounded on
`C^{0,1/2}`. They are `norm_higherOscillatoryPressure_hessian_le_of_actualLevels` and
`norm_meanPressure_hessian_le_of_orderTwo`. -/
theorem paperLemma59_higherMeanHessians (hP : 1 ≤ P)
    (hX : IsLabelFlowOn U X I) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hPer : ∀ t ∈ I, SpatiallyPeriodic (U t))
    (hDiv : ∀ t ∈ I, ∀ x, divergence (U t) x = 0)
    {D freq ell h C Cjet Cparent Aell Kwave t₀ : ℝ} {r a : ℕ} {S : Set Vec3}
    (hS : IsClosed S) (hInactive : b.leading.Inactive t₀ S)
    (hD : 1 ≤ D) (hf : 1 ≤ freq) (hell : 0 < ell) (hWidth : h = freq ^ (-1 / 2 : ℝ))
    (hEllInv : ell⁻¹ ≤ Aell) (hCarrier : ‖k‖ ≤ Kwave * freq)
    (hC : 0 ≤ C) (hCjet : 0 ≤ Cjet) (hCparent : 0 ≤ Cparent)
    (hMeanCost : ell⁻¹ * Cjet ≤ D ^ a)
    (hParent : ∀ t ∈ I, SpatialHolderHalf 0 (fderiv ℝ (U t)) ∧
      spatialHolderHalfNorm 0 (fderiv ℝ (U t)) ≤ Cparent * D ^ 2)
    (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T) (γ : ℝ → ℝ)
    (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hγle : ∀ t ∈ Icc t₀ T, γ t ≤ 1)
    (hCoframe : ∀ t ∈ I, ∀ j ≤ 2, ∀ x,
      ell ^ j * ‖iteratedFDeriv ℝ j (fun y => d.inverse.val.val.val (t, y, 0)) x‖ ≤ Cjet)
    (hAdjoint : ∀ t ∈ I, ∀ j ≤ 1, ∀ x,
      ell ^ j * ‖iteratedFDeriv ℝ j (fun y => (d.inverse.val.val.val (t, y, 0)).adjoint) x‖ ≤ Cjet)
    (hStrain : ∀ t ∈ I, ∀ j ≤ 1, ∀ x,
      ell ^ j * ‖iteratedFDeriv ℝ j (fun y => d.strain.val.val.val (t, y, 0)) x‖ ≤ Cjet)
    (hProjection : ∀ t ∈ I, ∀ j ≤ 1, ∀ x,
      ell ^ j * ‖iteratedFDeriv ℝ j
        (fun y => hierarchyLongitudinalProjection (d.covector.val.val.val (t, y, 0))) x‖ ≤ Cjet)
    (hLevels : ∀ n ≤ 2, ∀ i ∈ Finset.Icc 1 P, HierarchyLevelBound
      (actualMeasuredLevels b.operators b.profiles P b.leading.completionSwitch b.parentResidual
        freq (zero_le_one.trans hf) ell h hT ht₀ htT γ hγ hpos) freq (D ^ r) C n i) :
    let Cmean := ((Finset.Icc 2 P).card : ℝ) * C
    (∀ t ∈ I, ∀ x, ‖fderiv ℝ (gradient (b.higherOscillatoryPressure t)) x‖ ≤
      higherOscillatoryHessianPrefactor P C (D ^ r) Cjet Aell Kwave * freq ^ (-5 / 12 : ℝ)) ∧
    (∀ t ∈ I, ∀ x, ‖fderiv ℝ (gradient (b.meanPressure t)) x‖ ≤
      (48 * ‖pressureHessianMultiplier‖ * (13824 * Cmean) * (1 + Cparent)) *
        D ^ (6 * r + 2 * a + 2) * freq ^ (-5 / 2 : ℝ)) := by
  intro Cmean
  have includeLevel {i : ℕ} (hi : i ∈ Finset.Icc 2 P) : i ∈ Finset.Icc 1 P :=
    Finset.mem_Icc.mpr ⟨(by decide : 1 ≤ 2).trans (Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2⟩
  refine ⟨b.norm_higherOscillatoryPressure_hessian_le_of_actualLevels hP hX hU hPer hS hInactive hf
    hell hWidth hEllInv hCarrier hC (pow_nonneg (zero_le_one.trans hD) _) hCjet ht₀ htT γ hγ hpos hγle
    (fun t ht j hj => hCoframe t ht j (hj.trans (by decide))) hAdjoint hStrain hProjection
    (fun n hn i hi => hLevels n (Finset.mem_Icc.mp hn).2 i (includeLevel hi)), ?_⟩
  obtain ⟨hMeanVel, hMeanForce⟩ := b.meanProfileSums_le_of_actualLevels hf (one_le_pow₀ hD) hC
    ht₀ htT γ hγ hpos (fun i hi => hLevels 2 le_rfl i (includeLevel hi))
  have hCmean : 0 ≤ Cmean := mul_nonneg (Nat.cast_nonneg _) hC
  refine b.norm_meanPressure_hessian_le_of_orderTwo hP hX hU hPer hDiv hD (zero_lt_one.trans_le hf)
    (h := h) (e := 6 * r) hell hCjet hCparent hCmean hMeanCost hCoframe hParent ?_ ?_
  · simpa only [Cmean, pow_mul, Nat.mul_comm 6 r, mul_assoc] using hMeanVel
  · simpa only [Cmean, pow_mul, Nat.mul_comm 6 r, mul_assoc] using hMeanForce

/-- The leading, higher, and mean Hessian estimates assemble into (5.49).
The central error comes from the actual measured hierarchy at order one, and the
small step condition converts its bound into (5.50).

Let `b` have the properties of an approximate solution, `P ≥ 1`, `λ = freq ≥ 1`, and let
`Cstep λ^(-1/12) ≤ 1`. Assume the three Hessian bounds: `v·D²𝗽₁♮ v ≤ leading · λ^(-1/4) |v|²`
for the leading pressure, norm at most `higher · λ^(-5/12)` for the higher oscillatory
pressures and at most `mean · λ^(-5/2)` for the mean pressures, with
`leading + higher + mean ≤ Cstep`. Assume that on `[t₀, T]` the leading velocity has the
gradient `χ(t) amp(t) ⊗ κ(t)` at the origin, that the levels `1, …, P` satisfy the bounds of
Theorem 5.6 at the order one, and that the constant of the error at the origin is at most
`Cstep` (`hCentralCost`). Then `v·D²(Π - p)(t, x) v ≤ Cstep λ^(-1/4) |v|²` for all `t` in
`[0, T]`, all `x` and all `v`, which is (5.49); and there is `E` such that, for `t` in `[t₀, T]`,
`∇V(t, 0) = ∇U(t, 0) + χ(t) amp(t) ⊗ κ(t) + E(t)` and `|E(t)| ≤ λ^(-1/3)`, which is (5.50).

The first conclusion propagates the hypothesis `D²p_U - ∇R_U ≤ Id` to the next parent; the
second gives the next wave the gradient (6.5). The proof adds the three Hessian bounds
(`pressureCorrection_hessian_upper_at_stepScale`), splits `V` into the parent, the leading
wave, the remaining oscillations and the mean, and bounds the gradient of the last two at
the origin by `Cstep λ^(-5/12)` with `norm_centralRemainder_le`. -/
theorem paperLemma59_pressureCenter (props : PhysicalApproximationProperties b) (hP : 1 ≤ P)
    {freq Cstep leading higher mean t₀ : ℝ} {χ : ℝ → ℝ} {amp κ : ℝ → Vec3}
    (hf : 1 ≤ freq) (ht₀ : 0 ≤ t₀) (htT : t₀ ≤ T)
    (hsmall : Cstep * freq ^ (-1 / 12 : ℝ) ≤ 1)
    (hX : IsLabelFlowOn U X I)
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J)
    (hPer : ∀ t ∈ I, SpatiallyPeriodic (U t))
    (hLeading : ∀ t ∈ Icc t₀ T, fderiv ℝ (b.leadingVelocity t) 0 =
      χ t • InnerProductSpace.rankOne ℝ (amp t) (κ t))
    (hHigher₀ : 0 ≤ higher) (hMean₀ : 0 ≤ mean)
    (hPressureCost : leading + higher + mean ≤ Cstep)
    (hLead : ∀ t ∈ I, ∀ x v,
      ⟪v, fderiv ℝ (gradient (b.leadingPressure t)) x v⟫_ℝ ≤
        (leading * freq ^ (-1 / 4 : ℝ)) * ‖v‖ ^ 2)
    (hHigher : ∀ t ∈ I, ∀ x,
      ‖fderiv ℝ (gradient (b.higherOscillatoryPressure t)) x‖ ≤ higher * freq ^ (-5 / 12 : ℝ))
    (hMean : ∀ t ∈ I, ∀ x,
      ‖fderiv ℝ (gradient (b.meanPressure t)) x‖ ≤ mean * freq ^ (-5 / 2 : ℝ))
    (γ : ℝ → ℝ) (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    (hγle : ∀ t ∈ Icc t₀ T, γ t ≤ 1)
    {ell h D L C : ℝ} {a r : ℕ}
    (hell : 0 < ell) (hh : 0 < h) (hD : 1 ≤ D) (hL : 1 ≤ L)
    (hC : 0 ≤ C)
    (hLabel : ell⁻¹ ≤ D ^ a) (hWidth : h = freq ^ (-1 / 2 : ℝ)) (hCarrier : ‖k‖ ≤ D * freq)
    (hCoeff : ∀ t ∈ I, ∀ j ≤ 1, ∀ x,
      ell ^ j * ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ (X t 0) (X 0 t y)) x‖ ≤ L * D)
    (hLevels : ∀ i ∈ Finset.Icc 1 P, HierarchyLevelBound
      (actualMeasuredLevels b.operators b.profiles P b.leading.completionSwitch b.parentResidual
        freq (zero_le_one.trans hf) ell h hT ht₀ htT γ hγ hpos) freq (D ^ r) C 1 i)
    (hCentralCost : let count := ((Finset.Icc 1 P).card : ℝ)
      48 * L * (2 * count * C) * D ^ (max a 1 + 1 + 2 * r) +
        24 * L * (count * C) * D ^ (a + 1 + 6 * r) ≤ Cstep) :
    (∀ t ∈ I, ∀ x v, ⟪v, fderiv ℝ (gradient (b.pressure t - p t)) x v⟫_ℝ ≤
      (Cstep * freq ^ (-1 / 4 : ℝ)) * ‖v‖ ^ 2) ∧
    ∃ E : ℝ → Vec3 →L[ℝ] Vec3, ∀ t ∈ Icc t₀ T,
      fderiv ℝ (b.velocity t) 0 = fderiv ℝ (U t) 0 +
        χ t • InnerProductSpace.rankOne ℝ (amp t) (κ t) + E t ∧
      ‖E t‖ ≤ freq ^ (-1 / 3 : ℝ) := by
  let E (t : ℝ) := fderiv ℝ (b.oscillationRemainder t) 0 + fderiv ℝ (b.meanCorrection t) 0
  refine ⟨?_, E, ?_⟩
  -- the Hessian of the added pressure: the sum of the three bounds, at the scale `λ^(-1/4)`
  · intro t ht x v
    refine (b.pressureCorrection_hessian_upper_at_stepScale hP hX hU hPer hf hHigher₀ hMean₀
      hLead hHigher hMean t ht x v).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hPressureCost (Real.rpow_nonneg (zero_le_one.trans hf) _)) (sq_nonneg _)
  intro t ht
  have ht' : t ∈ I := ⟨ht₀.trans ht.1, ht.2⟩
  obtain ⟨hA, hB, hBreg⟩ := graphCoframe_geometry hT hX hU hPer ht'
  let count := ((Finset.Icc 1 P).card : ℝ)
  have hCount : 0 ≤ count := Nat.cast_nonneg _
  -- the sums over the levels of the oscillations beyond the leading wave and of the means
  obtain ⟨_, hOsc, hMeanVelocity⟩ := b.velocityProfileSums_of_actualLevels hP 1 hf (one_le_pow₀ hD)
    hC ht₀ htT γ hγ hpos hLevels
  have hOscNorm : amplitudeSeminorm False ell h 1 hT ht₀ htT γ hγ hpos
      (b.profiles.velocity P - b.operators.average (b.profiles.velocity P) - b.profiles.V 1) ≤
      (2 * count * C) * D ^ (2 * r) * freq ^ (-23 / 12 : ℝ) := by
    simpa only [count, pow_mul, Nat.mul_comm 2 r] using hOsc
  have hMeanNorm : unweightedSeminorm False ell h 1 hT (b.operators.average (b.profiles.velocity P)) ≤
      (count * C) * D ^ (6 * r) * freq ^ (-5 / 2 : ℝ) := by
    simpa only [count, pow_mul, Nat.mul_comm 6 r] using hMeanVelocity
  -- their gradients at the origin are at most `Cstep λ^(-5/12)`
  have hError := (b.norm_centralRemainder_le hP ht₀ htT γ hγ hpos hγle ht hell hh hD hf hL
    (by positivity : 0 ≤ 2 * count * C) (mul_nonneg hCount hC)
    hLabel hWidth hCarrier hA hB hBreg (hCoeff t ht') hOscNorm hMeanNorm).trans
      (mul_le_mul_of_nonneg_right hCentralCost (Real.rpow_nonneg (zero_le_one.trans hf) _))
  have sliceReg {f : Velocity} (h : ContDiffOn ℝ ∞ (Function.uncurry f) J) :
      ContDiff ℝ ∞ (f t) :=
    contDiffOn_univ.mp (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨ht', mem_univ x⟩))
  have hLeadReg : ContDiffOn ℝ ∞ (Function.uncurry b.leadingVelocity) J :=
    HierarchySmoothProfile.contDiffOn_graphRead k _ (hX.contDiffOn_inverseLabelFlow hT hU hPer)
  have hU₁ : Differentiable ℝ (U t) := (sliceReg hU).differentiable (by simp)
  have hL₁ : Differentiable ℝ (b.leadingVelocity t) := (sliceReg hLeadReg).differentiable (by simp)
  have hO₁ : Differentiable ℝ (b.oscillationRemainder t) :=
    (sliceReg (b.oscillationRemainder_smooth hX hU hPer)).differentiable (by simp)
  have hM₁ : Differentiable ℝ (b.meanCorrection t) := (sliceReg props.mean_smooth).differentiable (by simp)
  -- the velocity is the parent, the leading wave, the remaining oscillations and the mean
  have hSplit : b.velocity t = U t + b.leadingVelocity t + b.oscillationRemainder t + b.meanCorrection t :=
    congrFun (b.velocity_eq_parent_add_leading_add_remainder_add_mean hP) t
  refine ⟨?_, ?_⟩
  · rw [hSplit, fderiv_add (((hU₁.add hL₁).add hO₁) 0) (hM₁ 0),
      fderiv_add ((hU₁.add hL₁) 0) (hO₁ 0), fderiv_add (hU₁ 0) (hL₁ 0), hLeading t ht]
    dsimp only [E]
    abel
  · calc
      ‖E t‖ ≤ ‖fderiv ℝ (b.oscillationRemainder t) 0‖ + ‖fderiv ℝ (b.meanCorrection t) 0‖ := norm_add_le _ _
      _ ≤ Cstep * freq ^ (-5 / 12 : ℝ) := hError
      _ = (Cstep * freq ^ (-1 / 12 : ℝ)) * freq ^ (-1 / 3 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hf)]
        norm_num
      _ ≤ _ := mul_le_of_le_one_left (Real.rpow_nonneg (zero_le_one.trans hf) _) hsmall

end

end TorusEuler.HierarchyTwistedProfile.PhysicalApproximationData
