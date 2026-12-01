/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalParentTime.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Terminal.LeraySup
public import Euler.Torus.Terminal.ParentTimeBand
public import Euler.Torus.Terminal.TimeAdvection
public import Euler.Torus.Terminal.TimeCutoffCommutation

/-!
# The time derivatives of a stage: the differentiated Leray equation and bound (2.1)

Differentiating the equation `∂ₜU = R_U - ℙ((U·∇)U)` of a stage shows that the time derivative of
order `q + 1` of `U` needs the residual `R_U` only to the order `q`.
`TorusEuler.InductiveEulerStage.exists_terminalParentTime_bounds` turns bounds `μ^A` for `∂ₜ^i U`
and `λ_{n+1}^(-5/2)` for `∂ₜ^i R_U`, `i ≤ q`, into `|Dᵐ ∂ₜ^i U| ≤ K m μ^(A'+5m)` for `i ≤ q + 1` and
all `m`. Here `μ = λ_n ≥ 2` is the frequency of the stage, and `A'` and `K m` depend only on `q` and
`A`. `Euler.Torus.Terminal.ScheduledParentJets` uses it.

## Motivation

How are the time derivatives of the velocity of a stage controlled when only the stage and its
residual are known? In Section 2 of the auxiliary note on terminal smoothness, the paragraph on
the time derivatives of the parent differentiates equation (7.5) of the paper,
`∂ₜU = -ℙ div(U ⊗ U) + R_U`: the time derivative of order `q` of `U` contains `U` and `R_U` only
to the time order `q - 1`. This gives a bound for `∂ₜ^q U` by a power of the frequency and then
bound (2.1) of the note for all spatial derivatives. This module proves the identity and the
bounds for every stage. They are the reason why the induction on the time order closes: at the
time order `q`, a step uses the residual of its parent only to the order `q - 1`. The module
serves the auxiliary theorem on terminal smoothness.

## The idea

A stage `U` is divergence free, so (7.5) reads `∂ₜU = R_U - ℙ((U·∇)U)`. The Leray projection is a
bounded linear map on the Hölder space `C^{0,1/2}` of the torus, so it commutes with time
derivatives: `∂ₜ^(q+1) U = ∂ₜ^q R_U - ℙ ∂ₜ^q ((U·∇)U)`. By the Leibniz rule, `∂ₜ^q ((U·∇)U)` is a
sum of products of `∂ₜ^i U` and `∇ ∂ₜ^(q-i) U` with `i ≤ q`. The stage has Fourier modes of size at
most `2 μ⁵` only, with `μ` its frequency, and so have its time derivatives; Bernstein's
inequality (B.1) therefore bounds each spatial derivative by a factor `μ⁵`. The projection of a
periodic field is bounded pointwise by the suprema of the field and of its gradient. So if
`|∂ₜ^i U| ≤ μ^A` for `i ≤ q` and `|∂ₜ^q R_U| ≤ 1`, then `|∂ₜ^(q+1) U| ≤ C μ^(2A+10)`, and since
`μ ≥ 2` the constant is absorbed by a further power of `μ`.

## Main results

* **family** `TorusEuler.InductiveEulerStage.slabTimeJet_succ_stage_eq`: for every stage on its
  slab `[0, S]`, `S > 0`, every `q`, every `t ∈ [0, S]` and every `x`:
  `∂ₜ^(q+1) U = ∂ₜ^q R_U - ℙ ∂ₜ^q ((U·∇)U)` at `(t, x)`, with time derivatives within `[0, S]`.
* **family** `TorusEuler.InductiveEulerStage.slabTimeJet_one_stage_eq`: the case `q = 0`, which
  is equation (7.5): `∂ₜU = R_U - ℙ((U·∇)U)`.
* **family** `TorusEuler.InductiveEulerStage.exists_slabTimeJet_succ_velocity_bound`: for all `q`
  and `A` there is `A' ≥ A` such that for every stage with `S > 0` and frequency `μ ≥ 2`: if
  `|∂ₜ^i U| ≤ μ^A` for `i ≤ q` and `|∂ₜ^q R_U| ≤ 1` on the slab, then `|∂ₜ^i U| ≤ μ^A'` for
  `i ≤ q + 1`.
* **family** `TorusEuler.InductiveEulerStage.exists_terminalParentTime_bounds`: for all `q` and
  `A` there are `A' ≥ A` and constants `K m ≥ 0` such that for every stage of index `n` with
  `S > 0` and `μ = λ_n ≥ 2`: if `|∂ₜ^i U| ≤ μ^A` and `|∂ₜ^i R_U| ≤ λ_{n+1}^(-5/2)` for `i ≤ q` on
  the slab, then `|∂ₜ^i U| ≤ μ^A'` and `|Dᵐ ∂ₜ^i U| ≤ K m μ^(A'+5m)` for `i ≤ q + 1`, and
  `|Dᵐ ∂ₜ^i R_U| ≤ K m μ^(5m) λ_{n+1}^(-5/2)` for `i ≤ q`, for all `m`. This is bound (2.1).
* **family** `TorusEuler.InductiveEulerStage.smooth_stage_residual`: the residual of a stage is
  smooth on `[0, S] × ℝ³`.

## Relations

The module uses the Fourier support and the Bernstein bounds of the time derivatives,
`TorusEuler.InductiveEulerStage.exists_slabTimeJet_bernsteinBounds`; the Leibniz rule for the
advection term, `TorusEuler.norm_slabTimeJet_slabAdvection_and_fderiv_le`; the pointwise bound
for the Leray projection, `TorusEuler.norm_periodicLerayHolderLift_le_sup_and_fderiv`; the
commutation of the projection with time derivatives,
`TorusEuler.slabTimeJet_periodicLerayHolderLift`; and equation (7.5) for a stage,
`TorusEuler.hasDerivWithinAt_of_closedSlabLerayMomentum` (`Euler.Torus.Limit.PeriodicEulerLimit`).
The last theorem is the second one followed by the Bernstein bounds. Later use:
`TorusEuler.ScheduledEulerConstruction.exists_scheduledParentMixedJetBounds` restates
`exists_terminalParentTime_bounds` for the parent of a scheduled step on the slab of its child,
and the bounds for the time derivatives of all coefficients of the step start from there.

## What stays open

The bounds for `∂ₜ^i U` and `∂ₜ^i R_U` with `i ≤ q` are hypotheses: they are the statement of
Lemma 1.3 of the note at the time order `q`
(`TorusEuler.InductiveEulerStages.StageTimeBounds`), which the induction on the time order
supplies. Nothing is proved here about the time derivative of order `q + 1` of the residual;
the note does not use it either. The exponent `A'` and the constants `K m` exist and are not
computed.
-/

@[expose] public section

open Set
open scoped ContDiff

namespace TorusEuler

noncomputable section

namespace InductiveEulerStage

section StageEquations

variable {P : InductiveEulerParameters} {n : ℕ} {activation : ℝ}

local notation "S" => P.slab n activation

/-- The residual `∂ₜU + (U·∇)U + ∇π` of a stage is smooth on the slab `[0, S] × ℝ³` of the stage,
`S > 0`, because the velocity and the pressure of the stage are. The time derivatives of the
residual are taken on this slab. -/
theorem smooth_stage_residual (s : InductiveEulerStage P n activation) (hS : 0 < S) :
    ContDiffOn ℝ ∞ (Function.uncurry s.residual) (Icc 0 S ×ˢ (univ : Set Vec3)) :=
  contDiffOn_closedSlab_momentumResidual (u := s.velocity) hS s.smooth_velocity s.smooth_pressure

/-- The first within-slab derivative satisfies the exact Leray equation: for every stage `U` on
its slab `[0, S]`, `S > 0`, with residual `R_U`, at every time `t ∈ [0, S]` and every point,
`∂ₜU = R_U - ℙ((U·∇)U)`, with the time derivative taken within `[0, S]` and `ℙ` the periodic Leray
projection. This is equation (7.5) of the paper for a stage, written with the advection term;
`slabTimeJet_succ_stage_eq` differentiates it. The proof is the definition of the residual of a
stage as the Leray projection of `∂ₜU + (U·∇)U`, with `div(U ⊗ U) = (U·∇)U` for the divergence
free `U`. -/
theorem slabTimeJet_one_stage_eq (s : InductiveEulerStage P n activation) (hS : 0 < S)
    {t : ℝ} (ht : t ∈ Icc 0 S) (x : Vec3) :
    slabTimeJet 0 S 1 s.velocity t x =
      s.residual t x - periodicLerayHolderLift (slabAdvection s.velocity s.velocity t) x := by
  have hAd := momentumTensorDivergence_self_eq_advection
    ((contDiff_spatialSlice (f := s.velocity) s.smooth_velocity ht).differentiable (by simp))
    (s.divergence_free t ht)
  have hEq := hasDerivWithinAt_of_closedSlabLerayMomentum hS
    (u := s.velocity) (R := s.residual) s.smooth_velocity (fun r _ => s.periodic_velocity r)
    s.divergence_free (fun r hr => (s.projected_eq r hr).symm) ht x
  rw [hAd] at hEq
  rw [slabTimeJet_succ, slabTimeJet_zero]
  exact hEq.derivWithin (uniqueDiffOn_Icc hS t ht)

/-- The differentiated stage momentum equation uses only the residual jet
one order below the resulting velocity derivative. In detail: for every stage `U` on its slab
`[0, S]`, `S > 0`, with residual `R_U`, for every `q`, every `t ∈ [0, S]` and every point,
`∂ₜ^(q+1) U = ∂ₜ^q R_U - ℙ ∂ₜ^q ((U·∇)U)`, with all time derivatives taken at a fixed point within
`[0, S]`. This is the differentiated form of (7.5) in Section 2 of the auxiliary note: the time
derivative of order `q + 1` of the velocity needs the residual only to the order `q`.
`exists_slabTimeJet_succ_velocity_bound` bounds the right side. The proof applies `q` time
derivatives to `slabTimeJet_one_stage_eq`; the Leray projection commutes with them
(`slabTimeJet_periodicLerayHolderLift`). -/
theorem slabTimeJet_succ_stage_eq (s : InductiveEulerStage P n activation) (hS : 0 < S)
    (q : ℕ) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Vec3) :
    slabTimeJet 0 S (q + 1) s.velocity t x = slabTimeJet 0 S q s.residual t x -
      periodicLerayHolderLift (slabTimeJet 0 S q (slabAdvection s.velocity s.velocity) t) x := by
  let adv := slabAdvection s.velocity s.velocity
  have hAdv := smooth_slabAdvection hS (v := s.velocity) (w := s.velocity) s.smooth_velocity s.smooth_velocity
  have hPer (r : ℝ) (hr : r ∈ Icc 0 S) : SpatiallyPeriodic (adv r) :=
    slabAdvection_periodic
      ((contDiff_spatialSlice (f := s.velocity) s.smooth_velocity hr).differentiable (by simp))
      (s.periodic_velocity r) (s.periodic_velocity r)
  have hProj (r : ℝ) (hr : r ∈ Icc 0 S) :
      periodicLerayHolderLift (adv r) x = s.residual r x - slabTimeJet 0 S 1 s.velocity r x := by
    rw [s.slabTimeJet_one_stage_eq hS hr x]
    abel
  have hR := contDiffOn_timeSlice (s.smooth_stage_residual hS) x
  have hU := contDiffOn_timeSlice (slabTimeJet_smooth hS (f := s.velocity) s.smooth_velocity 1) x
  have hJetEq (r : ℝ) :
      iteratedDerivWithin q (fun v => slabTimeJet 0 S 1 s.velocity v x) (Icc 0 S) r =
        slabTimeJet 0 S (q + 1) s.velocity r x := by
    change iteratedDerivWithin q (fun v => iteratedDerivWithin 1 (fun z => s.velocity z x) (Icc 0 S) v)
      (Icc 0 S) r = iteratedDerivWithin (q + 1) (fun z => s.velocity z x) (Icc 0 S) r
    simp only [iteratedDerivWithin_one]
    exact (congrFun (iteratedDerivWithin_succ' (n := q) (f := fun z => s.velocity z x)
      (s := Icc 0 S)) r).symm
  have h := slabTimeJet_periodicLerayHolderLift hS hAdv hPer q ht x
  change iteratedDerivWithin q (fun r => periodicLerayHolderLift (adv r) x) (Icc 0 S) t = _ at h
  rw [iteratedDerivWithin_congr hProj ht,
    ← Pi.sub_def, iteratedDerivWithin_sub ht (uniqueDiffOn_Icc hS)
      ((hR.of_le (by simp)) t ht) ((hU.of_le (by simp)) t ht), hJetEq] at h
  rw [← h]
  abel

end StageEquations

/-- A pointwise parent bound through time order `q`, together with the
residual through order `q`, bounds velocity through order `q+1` by
one absolute power of the old frequency. In detail: for all `q` and `A` there is `A' ≥ A` such
that the following holds for every stage `U` of every schedule, on its slab `[0, S]` with
`S > 0`, with frequency `μ ≥ 2` and residual `R_U`. If `|∂ₜ^i U| ≤ μ ^ A` at every time and point
of the slab for all `i ≤ q`, and `|∂ₜ^q R_U| ≤ 1` there, then `|∂ₜ^i U| ≤ μ ^ A'` for all
`i ≤ q + 1`. The exponent `A'` depends on `q` and `A` only. This is the bound of `∂ₜ^q U` by an
old-parent polynomial in Section 2 of the auxiliary note; `exists_terminalParentTime_bounds`
adds the spatial derivatives. The proof bounds the right side of
`slabTimeJet_succ_stage_eq`: the Bernstein bounds give `|∇ ∂ₜ^i U| ≤ K 1 μ ^ (A + 5)` and
`|∇² ∂ₜ^i U| ≤ K 2 μ ^ (A + 10)`, the Leibniz rule bounds `∂ₜ^q ((U·∇)U)` and its gradient, and the
Leray projection is bounded by these two suprema. -/
theorem exists_slabTimeJet_succ_velocity_bound (q A : ℕ) :
    ∃ A' : ℕ, A ≤ A' ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} {activation : ℝ}
        (s : InductiveEulerStage P n activation), 0 < P.slab n activation → 2 ≤ P.frequency n →
        (∀ i ≤ q, ∀ t ∈ Icc 0 (P.slab n activation), ∀ x,
          ‖slabTimeJet 0 (P.slab n activation) i s.velocity t x‖ ≤ P.frequency n ^ A) →
        (∀ t ∈ Icc 0 (P.slab n activation), ∀ x,
          ‖slabTimeJet 0 (P.slab n activation) q s.residual t x‖ ≤ 1) →
        ∀ i ≤ q + 1, ∀ t ∈ Icc 0 (P.slab n activation), ∀ x,
          ‖slabTimeJet 0 (P.slab n activation) i s.velocity t x‖ ≤ P.frequency n ^ A' := by
  obtain ⟨K, hK, hBernstein⟩ := exists_slabTimeJet_bernsteinBounds
  let L := Real.sqrt 2 * ‖endpointStrongSpatialLeray‖
  -- the constant `C` of the estimate, and an exponent `e` with `C < 2 ^ e` that absorbs it
  let C := L * (2 ^ q * (3 * K 1 + (K 1 * K 1 + K 2))) + 1
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 2 by norm_num)
  let A' := (2 * A + 10) + e
  refine ⟨A', by dsimp only [A']; omega, ?_⟩
  intro P n activation s hS hμ hU hR i hi t ht x
  let S := P.slab n activation
  let μ := P.frequency n
  have hμ₁ : 1 ≤ μ := one_le_two.trans hμ
  have hμp : 0 < μ := zero_lt_one.trans_le hμ₁
  -- the orders `i ≤ q` are the hypothesis; the new order is `i = q + 1`
  by_cases hiq : i ≤ q
  · exact (hU i hiq t ht x).trans (pow_le_pow_right₀ hμ₁ (by dsimp only [A']; omega))
  have hiEq : i = q + 1 := by omega
  subst i
  let W := μ ^ A
  let W₁ := K 1 * μ ^ (A + 5)
  let W₂ := K 2 * μ ^ (A + 10)
  have hW : 0 ≤ W := pow_nonneg hμp.le _
  have hW₁ : 0 ≤ W₁ := mul_nonneg (hK 1) (pow_nonneg hμp.le _)
  have hW₂ : 0 ≤ W₂ := mul_nonneg (hK 2) (pow_nonneg hμp.le _)
  -- Bernstein: each spatial derivative of a time derivative of the velocity costs `μ ^ 5`
  have hDeriv (j : ℕ) (hj : j ≤ q) (m : ℕ) (y : Vec3) :
      ‖iteratedFDeriv ℝ m (slabTimeJet 0 S j s.velocity t) y‖ ≤ K m * μ ^ (A + 5 * m) := by
    have h := (hBernstein s hS hμp j W 0 hW le_rfl).1 (hU j hj) m t ht y
    simpa only [W, pow_add, pow_mul, mul_assoc] using h
  have hD (j : ℕ) (hj : j ≤ q) (y : Vec3) :
      ‖fderiv ℝ (slabTimeJet 0 S j s.velocity t) y‖ ≤ W₁ := by
    simpa only [norm_iteratedFDeriv_one, Nat.mul_one, W₁] using hDeriv j hj 1 y
  have hD₂ (j : ℕ) (hj : j ≤ q) (y : Vec3) :
      ‖iteratedFDeriv ℝ 2 (slabTimeJet 0 S j s.velocity t) y‖ ≤ W₂ :=
    hDeriv j hj 2 y
  let adv := slabAdvection s.velocity s.velocity
  let f := slabTimeJet 0 S q adv t
  have hAd := smooth_slabAdvection hS (v := s.velocity) (w := s.velocity) s.smooth_velocity s.smooth_velocity
  have hSmooth := slabTimeJet_slice_smooth hS hAd q ht
  have hPer := slabTimeJet_periodic (f := adv) (fun r hr => slabAdvection_periodic
    ((contDiff_spatialSlice (f := s.velocity) s.smooth_velocity hr).differentiable (by simp))
    (s.periodic_velocity r) (s.periodic_velocity r)) q ht
  let amp := 2 ^ q * (W₁ * W)
  let grad := 2 ^ q * (W₁ * W₁ + W₂ * W)
  -- the time derivative of order `q` of the advection term and its gradient, by Leibniz
  have hF (y : Vec3) : ‖f y‖ ≤ amp ∧ ‖fderiv ℝ f y‖ ≤ grad :=
    norm_slabTimeJet_slabAdvection_and_fderiv_le (u := s.velocity) hS s.smooth_velocity q ht
      hW₁ hW₂ (fun j hj => hU j hj t ht) hD hD₂ y
  -- the Leray projection is bounded by the suprema of the field and of its gradient
  have hL (y : Vec3) : ‖periodicLerayHolderLift f y‖ ≤ L * (3 * amp + grad) :=
    norm_periodicLerayHolderLift_le_sup_and_fderiv (hSmooth.differentiable (by simp)) hPer
      (fun y => (hF y).1) (fun y => (hF y).2) y
  have hExpo : μ ^ (2 * A + 5) ≤ μ ^ (2 * A + 10) :=
    pow_le_pow_right₀ hμ₁ (by omega)
  have hAmp : amp ≤ (2 ^ q * K 1) * μ ^ (2 * A + 10) := by
    have heq : amp = (2 ^ q * K 1) * μ ^ (2 * A + 5) := by
      dsimp only [amp, W, W₁]
      simp only [pow_add, two_mul]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hExpo
      (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) (hK 1))
  have hGrad : grad = (2 ^ q * (K 1 * K 1 + K 2)) * μ ^ (2 * A + 10) := by
    dsimp only [grad, W, W₁, W₂]
    simp only [pow_add, two_mul]
    rw [show μ ^ (10 : ℕ) = μ ^ (5 : ℕ) * μ ^ (5 : ℕ) by rw [← pow_add]]
    ring
  have hProj : ‖periodicLerayHolderLift f x‖ ≤ (C - 1) * μ ^ (2 * A + 10) := by
    refine (hL x).trans ?_
    calc
      _ ≤ L * (3 * ((2 ^ q * K 1) * μ ^ (2 * A + 10)) +
        (2 ^ q * (K 1 * K 1 + K 2)) * μ ^ (2 * A + 10)) := by
          rw [hGrad]
          gcongr
      _ = _ := by dsimp only [C]; ring
  have hOne : 1 ≤ μ ^ (2 * A + 10) := one_le_pow₀ hμ₁
  have hCe : C ≤ μ ^ e := he.le.trans (pow_le_pow_left₀ zero_le_two hμ e)
  -- the differentiated Leray equation: residual of order `q` minus the projected advection
  rw [s.slabTimeJet_succ_stage_eq hS q ht x]
  change ‖slabTimeJet 0 S q s.residual t x - periodicLerayHolderLift f x‖ ≤ _
  calc
    _ ≤ 1 + (C - 1) * μ ^ (2 * A + 10) :=
      (norm_sub_le _ _).trans (add_le_add (hR t ht x) hProj)
    _ ≤ μ ^ (2 * A + 10) + (C - 1) * μ ^ (2 * A + 10) :=
      add_le_add hOne le_rfl
    _ = C * μ ^ (2 * A + 10) := by ring
    _ ≤ μ ^ e * μ ^ (2 * A + 10) := mul_le_mul_of_nonneg_right hCe (pow_nonneg hμp.le _)
    _ = μ ^ A' := by
      dsimp only [A']
      rw [mul_comm, ← pow_add]

/-- The old parent's mixed spatial estimates are uniform in the spatial
order apart from its Bernstein factor. The highest velocity time
derivative uses the residual only one order lower. In detail: for all `q` and `A` there are
`A' ≥ A` and constants `K m ≥ 0` such that the following holds for every stage `U` of index `n`
of every schedule, on its slab `[0, S]` with `S > 0`, with frequency `μ = λ_n ≥ 2` and residual
`R_U`. Assume `|∂ₜ^i U| ≤ μ ^ A` and `|∂ₜ^i R_U| ≤ λ_{n+1} ^ (-5/2)` at every time and point of the
slab, for all `i ≤ q`. Then, at every time and point of the slab and for every spatial order
`m`: `|∂ₜ^i U| ≤ μ ^ A'` and `|Dᵐ ∂ₜ^i U| ≤ K m * μ ^ (A' + 5 * m)` for `i ≤ q + 1`, and
`|Dᵐ ∂ₜ^i R_U| ≤ K m * μ ^ (5 * m) * λ_{n+1} ^ (-5/2)` for `i ≤ q`. This is bound (2.1) of the
auxiliary note, with `Λ_U = μ⁵`: the velocity is controlled through one time order more than
the residual. `ScheduledEulerConstruction.exists_scheduledParentMixedJetBounds` restates it on
the slab of the child. The proof is `exists_slabTimeJet_succ_velocity_bound` followed by the
Bernstein bounds `exists_slabTimeJet_bernsteinBounds`. -/
theorem exists_terminalParentTime_bounds (q A : ℕ) :
    ∃ A' : ℕ, ∃ K : ℕ → ℝ, A ≤ A' ∧ (∀ m, 0 ≤ K m) ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} {activation : ℝ}
        (s : InductiveEulerStage P n activation), 0 < P.slab n activation → 2 ≤ P.frequency n →
        (∀ i ≤ q, ∀ t ∈ Icc 0 (P.slab n activation), ∀ x,
          ‖slabTimeJet 0 (P.slab n activation) i s.velocity t x‖ ≤ P.frequency n ^ A) →
        (∀ i ≤ q, ∀ t ∈ Icc 0 (P.slab n activation), ∀ x,
          ‖slabTimeJet 0 (P.slab n activation) i s.residual t x‖ ≤ P.frequency (n + 1) ^ (-(5 / 2) : ℝ)) →
        (∀ i ≤ q + 1, ∀ t ∈ Icc 0 (P.slab n activation), ∀ x,
          ‖slabTimeJet 0 (P.slab n activation) i s.velocity t x‖ ≤ P.frequency n ^ A') ∧
        (∀ i ≤ q + 1, ∀ m, ∀ t ∈ Icc 0 (P.slab n activation), ∀ x,
          ‖iteratedFDeriv ℝ m (slabTimeJet 0 (P.slab n activation) i s.velocity t) x‖ ≤
            K m * P.frequency n ^ (A' + 5 * m)) ∧
        (∀ i ≤ q, ∀ m, ∀ t ∈ Icc 0 (P.slab n activation), ∀ x,
          ‖iteratedFDeriv ℝ m (slabTimeJet 0 (P.slab n activation) i s.residual t) x‖ ≤
            K m * P.frequency n ^ (5 * m) * P.frequency (n + 1) ^ (-(5 / 2) : ℝ)) := by
  obtain ⟨A', hA', hStep⟩ := exists_slabTimeJet_succ_velocity_bound q A
  obtain ⟨K, hK, hBernstein⟩ := exists_slabTimeJet_bernsteinBounds
  refine ⟨A', K, hA', hK, ?_⟩
  intro P n activation s hS hμ hU hR
  let μ := P.frequency n
  let ν := P.frequency (n + 1)
  have hμ₁ : 1 ≤ μ := one_le_two.trans hμ
  have hμp : 0 < μ := zero_lt_one.trans_le hμ₁
  have hν : 1 ≤ ν := by
    dsimp only [ν]
    rw [P.frequency_step n]
    exact one_le_pow₀ hμ₁
  have hνp : 0 < ν := zero_lt_one.trans_le hν
  have hUp := hStep s hS hμ hU (fun t ht x => (hR q le_rfl t ht x).trans
    (Real.rpow_le_one_of_one_le_of_nonpos hν (by norm_num)))
  refine ⟨hUp, ?_, ?_⟩
  · intro i hi m t ht x
    have h := (hBernstein s hS hμp i (μ ^ A') 0 (pow_nonneg hμp.le _) le_rfl).1
      (hUp i hi) m t ht x
    simpa only [pow_add, pow_mul, mul_assoc] using h
  · intro i hi m t ht x
    have h := (hBernstein s hS hμp i 0 (ν ^ (-(5 / 2) : ℝ)) le_rfl (Real.rpow_nonneg hνp.le _)).2
      (hR i hi) m t ht x
    simpa only [pow_mul, mul_right_comm] using h

end InductiveEulerStage

end

end TorusEuler
