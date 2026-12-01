/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperGenericPhysicalPressure.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Launch.LaterWavePrimaryPressureBound
public import Euler.Torus.Paper.GenericWaveSwitch

/-!
# Lemma 5.9 for the leading wave with an arbitrary cutoff in time

## Motivation

Lemma 5.9 of the paper (Subsection 5.6) has two parts that come from the leading wave
`V₁ = χ A₁` alone. Its pressure `χ 𝗽[A₁]`, read in Eulerian coordinates, has a Hessian that is
bounded from above by a small multiple of the identity; this is the first tensor of (5.51)
and the main term of (5.49). And its velocity has the gradient `χ(t) a(t, 0) ⊗ κ(t, 0)` at the
origin, the rank-one term of (5.50), which is the shear that the next wave sees. In the paper
`χ` is the cutoff of the step: the constant one for the first wave, and the switch of
Subsection 6.2 for a later wave. The working estimates of the library are for that switch.
Do the two properties hold for every smooth cutoff with values in `[0, 1]` that vanishes
before the activation time? This module proves that they do. Neither main theorem uses this
module.

## The idea

The gradient at the origin is a computation: the envelope is one near the origin, the
profile vanishes at zero with slope one, and the flow of an odd velocity fixes the origin,
so only the derivative of the phase contributes, and it gives `χ(t) a ⊗ κ`. For the pressure
no new estimate is made. At a time `u` after the activation time, choose the switch of the
library with the rate `1/(u - t₀)`; it equals one at `u`. So at the time `u` the pressure of
the wave with that switch is the pressure of the unswitched wave, and its Hessian is at most
`Q Id` by the working bound, which is uniform in the rate. Multiplying by the number `χ(u)` in
`[0, 1]` keeps the bound, because `Q ≥ 0`. Before the activation time the pressure is zero,
and at the activation time the bound follows by continuity in time.

## Main results

* **family** `TorusEuler.LocalizedAmplitude.SeedOn.genericLeading_parentGraph_center`: for a
  localized seed over a smooth, periodic, odd parent with flow `X` and every cutoff `χ`, the
  Eulerian reading of `χ A₁` has the gradient `χ(t) a(t, 0) ⊗ κ(t, 0)` at the origin for `t` in
  `[t₀, T]`.
* **family**
  `TorusEuler.LocalizedAmplitude.SeedOn.genericPressure_hessian_upper_of_switch_family`: if
  for every rate the pressure of the wave with the switch of that rate has Hessian at most
  `Q Id`, `Q ≥ 0`, on `[0, T] × ℝ³`, then so has the pressure `χ 𝗽[A₁]` for every cutoff `χ`.
* **family** `TorusEuler.exists_parent_genericLeading_pressure_hessian_bound`: there are an
  exponent `A ≥ 30` and a constant `C`, depending only on the constants of the derivative
  bounds of the parent, such that under the standing hypotheses of a step with radius
  `D^(-a)`, `a ≥ A`, the pressure `χ 𝗽[A₁]` of every cutoff has Hessian at most
  `C D^(2a + 74) λ^(-1/4) Id` on `[0, T] × ℝ³`.

## Relations

The cutoff is the record `TorusEuler.PaperWaveCutoff` and the profiles are
`TorusEuler.LocalizedAmplitude.SeedOn.genericLeading` and
`TorusEuler.LocalizedAmplitude.SeedOn.genericPressure` (`Euler.Torus.Paper.GenericWaveSwitch`).
The working bound for the switch of the library is
`TorusEuler.exists_parent_leading_pressure_hessian_bound`
(`Euler.Torus.Launch.LaterWavePrimaryPressureBound`), which the main theorem uses through
`TorusEuler.nonempty_laterPrimaryCosts`. The gradient at the origin is
`TorusEuler.hasFDerivAt_inductionPrimaryWave_origin`
(`Euler.Torus.Induction.ChildEstimates`). `Euler.Torus.Paper.PhysicalLaterStep` uses the first
and the third theorem to state Lemmas 5.8, 5.9 and 5.10 for the expansion of every cutoff.

## What stays open

Only the leading pressure and the leading velocity are treated here. The Hessians of the
higher oscillatory pressures and of the mean pressures, and the error at the origin, are in
`Euler.Torus.Paper.ApproximateSolution`. The constant `C` and the exponent `A` are not
computed; the power `2a + 74` of `D` is the one of the working bound.
-/

@[expose] public section

open ContinuousLinearMap Filter InnerProductSpace Set
open scoped ContDiff InnerProductSpace Topology

namespace TorusEuler

noncomputable section

local notation "I(" T ")" => Icc (0 : ℝ) T
local notation "J(" T ")" => Set.prod (Icc (0 : ℝ) T) (univ : Set Vec3)
local notation "Hess[" f "]" => fderiv ℝ (gradient f)

private theorem spatialDerivative_smoothOn_slab
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {f : ℝ → Vec3 → E} (hT : 0 < T)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) J(T)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Vec3 => fderiv ℝ (f p.1) p.2) J(T) := by
  have hJ : UniqueDiffOn ℝ J(T) := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  refine ((hf.fderivWithin hJ (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := inr ℝ ℝ Vec3))).congr ?_
  rintro ⟨t, x⟩ hx
  exact (((hf.differentiableOn (by simp)) (t, x) hx).hasFDerivWithinAt.comp_hasFDerivAt x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x) (Eventually.of_forall fun y => ⟨hx.1, mem_univ y⟩)).fderiv

private theorem hessian_const_smul (c : ℝ) (f : Vec3 → ℝ) :
    Hess[c • f] = c • Hess[f] := by
  have heq : gradient (c • f) = c • gradient f := by
    funext x
    change (InnerProductSpace.toDual ℝ Vec3).symm (fderiv ℝ (c • f) x) =
      c • (InnerProductSpace.toDual ℝ Vec3).symm (fderiv ℝ f x)
    rw [fderiv_const_smul_field, Pi.smul_apply, map_smul]
  rw [heq, fderiv_const_smul_field]

namespace LocalizedAmplitude.SeedOn

open HierarchyTwistedProfile

variable {T t₀ ell D C r h : ℝ} {center : ℝ → Vec3}
  {U : Velocity} {X : ℝ → Velocity} {k : Vec3}
  {seed : SeedOn (fun t a => fderiv ℝ (U t) (X 0 t a))
    (fun t a => labelWaveVector X 0 a k t) center t₀ T ell D C}

/-- The derivative at the fixed origin includes the value of the chosen cutoff
and the transported central amplitude and covector. Let `seed` be a localized seed over a
parent `U` with flow `X` on `[0, T]`, where `U` is smooth, periodic and odd, and let `χ` be a
cutoff. Then for every `t` in `[t₀, T]` the Eulerian reading of the leading velocity `χ A₁`
has, at the origin, the gradient `χ(t) a(t, 0) ⊗ κ(t, 0)`, where `a(t, 0) = center t` is the
amplitude at the origin and `κ(t, 0) = (DₐX)⁻ᵀ k` at the label zero. This is the rank-one
term of (5.50) for an arbitrary cutoff. The proof uses that the flow of an odd velocity fixes
the origin, that the envelope is one there and that the profile `F_h` has `F_h(0) = 0` and
`F_h'(0) = 1` (`hasFDerivAt_inductionPrimaryWave_origin`). -/
theorem genericLeading_parentGraph_center (reg : seed.HierarchyRegularity r h)
    (χ : PaperWaveCutoff t₀ T)
    (hX : IsLabelFlowOn U X I(T)) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J(T))
    (hper : ∀ t ∈ I(T), SpatiallyPeriodic (U t)) (hodd : ∀ t ∈ I(T), Function.Odd (U t))
    {t : ℝ} (ht : t ∈ Icc t₀ T) :
    fderiv ℝ (graphRead (fun u => X u 0) (genericLeading (w := seed) reg k χ) t) 0 =
      χ.value t • rankOne ℝ (center t) (labelWaveVector X 0 0 k t) := by
  let A (u : ℝ) := X u 0
  let V (u : ℝ) (a : Vec3) (s : ℝ) :=
    (χ.value u * radialEnvelope ell a * waveProfile h s) • seed.amplitude u a
  have htI : t ∈ I(T) := ⟨reg.nonneg_start.trans ht.1, ht.2⟩
  have h0 : (0 : ℝ) ∈ I(T) := ⟨le_rfl, reg.end_pos.le⟩
  obtain ⟨K, hLip⟩ := exists_lipschitzWith_of_contDiffOn_periodic reg.end_pos (hU.of_le (by simp)) hper
  have hA := contDiff_spatialSlice (f := A) (hX.contDiffOn_inverseLabelFlow reg.end_pos hU hper) htI
  have hneg : A t 0 = -A t 0 := by
    simpa only [A, neg_zero] using hX.odd hLip hodd htI h0 (0 : Vec3)
  have hA₀ : A t 0 = 0 := by
    have h2 : (2 : ℝ) • A t 0 = 0 := calc
      _ = A t 0 + A t 0 := two_smul ℝ _
      _ = A t 0 + -A t 0 := congrArg (A t 0 + ·) hneg
      _ = 0 := by simp
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hInv := (hX.inverse hLip h0 htI).2 (0 : Vec3)
  change X 0 t (A t 0) = 0 at hInv
  rw [hA₀] at hInv
  have hκ : (fderiv ℝ (A t) 0).adjoint k = labelWaveVector X 0 0 k t := by
    simp only [labelWaveVector, hInv, A]
  have hLead : graphRead A (genericLeading (w := seed) reg k χ) t =
      localizedTransportedProfile A k V t := by
    funext x
    change (genericLeading (w := seed) reg k χ).val.val.val
      (t, A t x, ⟪k, A t x⟫_ℝ) = _
    rw [genericLeading_eval (w := seed) reg k χ htI, ← phaseTwistedPeriodizeCentered_on_graph]
    simp only [phaseTwistedPeriodizeCentered, V, SeedOn.leading, smul_smul, mul_assoc]
  have ha : ContDiff ℝ ∞ (seed.amplitude t) :=
    contDiffOn_univ.mp (reg.amplitude_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨ht, mem_univ x⟩))
  have hF := hasFDerivAt_inductionPrimaryWave_origin (A := A) (a := seed.amplitude) (k := k)
    (chi := χ.value) reg.phase_pos reg.phase_le_one
    reg.envelope_pos reg.envelope_fits ((hA.differentiable (by simp) 0).hasFDerivAt) hA₀
    (ha.differentiable (by simp) 0)
  have ha₀ : seed.amplitude t 0 = center t := seed.at_center ht
  change HasFDerivAt (localizedTransportedProfile A k V t)
    (χ.value t • rankOne ℝ (seed.amplitude t 0) ((fderiv ℝ (A t) 0).adjoint k)) 0 at hF
  rw [ha₀, hκ] at hF
  rw [show (fun u => X u 0) = A from rfl, hLead]
  exact hF.fderiv

set_option maxHeartbeats 4000000 in
/-- A time-only multiplier in `[0,1]` preserves the signed bound of the
saturated selected switches. The closed active endpoint follows by continuity. Let `Q ≥ 0`,
and assume that for every rate and every regularity record of the seed with that rate, the
Eulerian reading `q` of the pressure of the wave with the switch of that rate satisfies
`v·D²q(t, x) v ≤ Q |v|²` for all `t` in `[0, T]`, all `x` and all `v`. Then for every cutoff `χ`
the reading `p` of the pressure `χ 𝗽[A₁]` satisfies `v·D²p(t, x) v ≤ Q |v|²` on the same set.
So the bound from above for the Hessian of the leading pressure does not depend on the
shape of the cutoff. The proof treats three cases: before `t₀` the pressure vanishes; at a
time `u > t₀` the switch of rate `1/(u - t₀)` equals one, so `p(u) = χ(u) q(u)` with
`0 ≤ χ(u) ≤ 1`; and the time `t₀` is reached by continuity. -/
theorem genericPressure_hessian_upper_of_switch_family (reg : seed.HierarchyRegularity r h)
    (χ : PaperWaveCutoff t₀ T)
    (hX : IsLabelFlowOn U X I(T)) (hU : ContDiffOn ℝ ∞ (Function.uncurry U) J(T))
    (hper : ∀ t ∈ I(T), SpatiallyPeriodic (U t))
    {Q : ℝ} (hQ : 0 ≤ Q)
    (hFamily : ∀ rate (reg' : seed.HierarchyRegularity rate h), ∀ t ∈ I(T), ∀ x v : Vec3,
      ⟪v, Hess[graphRead (fun u => X u 0) (seed.twistedPressure reg' k) t] x v⟫_ℝ ≤ Q * ‖v‖ ^ 2) :
    ∀ t ∈ I(T), ∀ x v : Vec3,
      ⟪v, Hess[graphRead (fun u => X u 0) (genericPressure (w := seed) reg k χ) t] x v⟫_ℝ ≤
        Q * ‖v‖ ^ 2 := by
  let A (t : ℝ) := X t 0
  let p := graphRead A (genericPressure (w := seed) reg k χ)
  intro t ht x v
  change ⟪v, Hess[p t] x v⟫_ℝ ≤ Q * ‖v‖ ^ 2
  by_cases hpre : t < t₀
  -- before the activation time the pressure is zero
  · have heq : p t = 0 := by
      funext y
      change (genericPressure (w := seed) reg k χ).val.val.val (t, A t y, ⟪k, A t y⟫_ℝ) = 0
      rw [genericPressure_eval (w := seed) reg k χ ht, χ.zero_before t ht hpre, zero_mul]
    rw [heq]
    have hz : (0 : Vec3 → ℝ) = fun _ => 0 := rfl
    rw [hz, gradient_fun_const', fderiv_fun_const]
    simp only [Pi.zero_apply, zero_apply, inner_zero_right]
    positivity
  -- after it: compare with the switch of rate `1/(u - t₀)`, which equals one at the time `u`
  have hInterior (u : ℝ) (hu : u ∈ Ioc t₀ T) : ⟪v, Hess[p u] x v⟫_ℝ ≤ Q * ‖v‖ ^ 2 := by
    have huI : u ∈ I(T) := ⟨reg.nonneg_start.trans hu.1.le, hu.2⟩
    let rate := (u - t₀)⁻¹
    have hr : 0 < rate := inv_pos.mpr (sub_pos.mpr hu.1)
    let reg' : seed.HierarchyRegularity rate h :=
      { reg with rate_nonneg := hr.le }
    have hOne : waveSwitch t₀ rate u = 1 := by
      apply Real.smoothTransition.one_of_one_le
      change 1 ≤ (u - t₀)⁻¹ * (u - t₀)
      rw [inv_mul_cancel₀ (sub_ne_zero.mpr hu.1.ne')]
    let q := graphRead A (seed.twistedPressure reg' k)
    have heq : p u = χ.value u • q u := by
      funext y
      change (genericPressure (w := seed) reg k χ).val.val.val (u, A u y, ⟪k, A u y⟫_ℝ) =
        χ.value u * (seed.twistedPressure reg' k).val.val.val (u, A u y, ⟪k, A u y⟫_ℝ)
      rw [genericPressure_eval (w := seed) reg k χ huI, twistedPressure_eval reg' k huI]
      simp only [phaseTwistedPeriodizeCentered, SeedOn.switchedPressure, hOne, one_mul]
    rw [heq, hessian_const_smul]
    change ⟪v, χ.value u • Hess[q u] x v⟫_ℝ ≤ Q * ‖v‖ ^ 2
    rw [real_inner_smul_right]
    exact (mul_le_mul_of_nonneg_left (hFamily rate reg' u huI x v) (χ.range u huI).1).trans
      (mul_le_of_le_one_left (by positivity) (χ.range u huI).2)
  -- at the activation time: the Hessian is continuous in time, so the bound passes to `t₀`
  have hP : ContDiffOn ℝ ∞ (Function.uncurry p) J(T) :=
    HierarchySmoothProfile.contDiffOn_graphRead k _
      (hX.contDiffOn_inverseLabelFlow reg.end_pos hU hper)
  have hG : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => gradient (p z.1) z.2) J(T) :=
    (InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp_contDiffOn
      (spatialDerivative_smoothOn_slab reg.end_pos hP)
  have hH := spatialDerivative_smoothOn_slab (f := fun t => gradient (p t)) reg.end_pos hG
  have hXcont : ContinuousOn (fun u => Hess[p u] x) I(T) :=
    hH.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hu => ⟨hu, mem_univ _⟩)
  have hTime : ContinuousOn (fun u => ⟪v, Hess[p u] x v⟫_ℝ) I(T) :=
    continuousOn_const.inner (hXcont.clm_apply continuousOn_const)
  have hClosure : closure (Ioc t₀ T) = Icc t₀ T := closure_Ioc reg.start_lt_end.ne
  have htClosure : t ∈ closure (Ioc t₀ T) := by
    rw [hClosure]
    exact ⟨le_of_not_gt hpre, ht.2⟩
  apply le_on_closure hInterior _ continuousOn_const htClosure
  rw [hClosure]
  exact hTime.mono (Icc_subset_Icc_left reg.nonneg_start)

end LocalizedAmplitude.SeedOn

open HierarchyTwistedProfile LocalizedAmplitude

set_option maxHeartbeats 2400000 in
/-- The uniform signed leading pressure cap for all paper cutoffs. Let `W` be nonnegative
constants. Then there are an exponent `A ≥ 30` and a constant `C ≥ 0` with the following
property. Let `U` be a smooth periodic velocity on `[0, T]`, `0 < T ≤ 1`, with flow `X`, with
`|DX(0, t)| ≤ D` and `|DX(t, 0)| ≤ D` for a `D ≥ 2`, and with `|DʲU| ≤ W n · Dʲ` for
`1 ≤ j ≤ n`. Let `λ = freq ≥ 1` be the length of the wave vector at the origin at the time
`t₀`, `|k| ≤ D λ`, let the radius be `ell = D^(-a)` with `a ≥ A`, and let the amplitude at the
origin satisfy `|center t| ≤ λ^(-3/4)` on `[t₀, T]` and the conditions of a central wave
(`CenterWaveOn`, which contains the two conditions (5.5)). Then for every localized seed with
its regularity record at the width `λ^(-1/2)`, every cutoff `χ`, every `t` in `[0, T]`, every
`x` and every `v`, the Eulerian reading `p` of `χ 𝗽[A₁]` satisfies
`v·D²p(t, x) v ≤ C D^(2a + 74) λ^(-1/4) |v|²`.

This is the bound from above for the leading pressure in Lemma 5.9, the main term of (5.49),
for every cutoff. It follows from `exists_parent_leading_pressure_hessian_bound` and
`SeedOn.genericPressure_hessian_upper_of_switch_family`. -/
theorem exists_parent_genericLeading_pressure_hessian_bound
    (W : ℕ → ℝ) (hW : ∀ j, 0 ≤ W j) :
    ∃ (A : ℕ) (C : ℝ), 30 ≤ A ∧ 0 ≤ C ∧
      ∀ {U : Velocity} {X : ℝ → Velocity} {T t₀ D ell Cseed freq rate : ℝ}
        {a : ℕ} {k : Vec3} {center : ℝ → Vec3},
        0 < T → T ≤ 1 → 2 ≤ D → 1 ≤ freq → A ≤ a → ell⁻¹ = D ^ a →
        ‖labelWaveVector X 0 0 k t₀‖ = freq → ‖k‖ ≤ D * freq →
        IsLabelFlowOn U X (Icc 0 T) →
        ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) →
        (∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t)) →
        (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (X 0 t) x‖ ≤ D) →
        (∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (X t 0) (X 0 t x)‖ ≤ D) →
        (∀ n j : ℕ, 1 ≤ j → j ≤ n → ∀ t ∈ Icc 0 T, ∀ x,
          ‖iteratedFDeriv ℝ j (U t) x‖ ≤ W n * D ^ j) →
        (∀ t ∈ Icc t₀ T, ‖center t‖ ≤ freq ^ (-3 / 4 : ℝ)) →
        let M (t : ℝ) (x : Vec3) := fderiv ℝ (U t) (X 0 t x)
        let κ (t : ℝ) (x : Vec3) := labelWaveVector X 0 x k t
        CenterWaveOn (fun t => M t 0) (fun t => κ t 0) center t₀ T D →
        ∀ (seed : SeedOn M κ center t₀ T ell D Cseed)
          (reg : seed.HierarchyRegularity rate (freq ^ (-1 / 2 : ℝ))),
        ∀ χ : PaperWaveCutoff t₀ T, ∀ t ∈ Icc 0 T, ∀ x v : Vec3,
          ⟪v, fderiv ℝ (gradient (graphRead (fun u => X u 0) (SeedOn.genericPressure (w := seed) reg k χ) t)) x v⟫_ℝ ≤
            (C * D ^ (2 * a + 74) * freq ^ (-1 / 4 : ℝ)) * ‖v‖ ^ 2 := by
  obtain ⟨A, C, hA, hC, hBound⟩ := exists_parent_leading_pressure_hessian_bound W hW
  refine ⟨A, C, hA, hC, ?_⟩
  intro U X T t₀ D ell Cinput freq rate a k center hT hTime hD hfreq ha hRadius
    hLaunch hCarrier hX hU hper hF hG hVel hCap M κ hCenter seed reg χ
  have hQ : 0 ≤ C * D ^ (2 * a + 74) * freq ^ (-1 / 4 : ℝ) :=
    mul_nonneg (mul_nonneg hC (pow_nonneg (zero_le_two.trans hD) _))
      (Real.rpow_nonneg (zero_le_one.trans hfreq) _)
  apply SeedOn.genericPressure_hessian_upper_of_switch_family reg χ hX hU hper hQ
  intro _ reg'
  exact hBound hT hTime hD hfreq ha hRadius hLaunch hCarrier hX hU hper hF hG hVel hCap
    hCenter seed reg'

end

end TorusEuler
