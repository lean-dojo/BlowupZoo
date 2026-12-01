/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductiveParentGeometry.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ParentGeometry
public import Euler.Torus.Induction.StageConstruction
public import Euler.Torus.Induction.TruncatedChildStage

/-!
# A stage of the induction as the parent of the next step

Each step works over its parent on a shorter time interval and needs bounds there: inverse
deformation at most `λ_n`, strain at most `λ_n^9`, residual with `|∇R| ≤ 1/2`.
`TorusEuler.InductiveEulerStage.exists_onSlab_threshold` gives `N ≥ 4` such that for `λ_0 ≥ N` every
stage has a `TorusEuler.InductiveEulerStage.OnSlab` on `[0, T]`, for every `0 < T ≤ S_n` and every
carrier `k ≠ 0`. `Euler.Torus.Induction.FirstWaveSelection` and
`Euler.Torus.Induction.LaterWaveSelection` apply it to the shear and to every later parent, and
`Euler.Torus.Induction.PhysicalApproximation` builds the expansion over the record.

## Motivation

Section 5 of the paper works over a parent: a field `U` on a time interval `[0, T]`, `T ≤ 1`,
with the bounds (5.1) for its gradient and for the Jacobians of its flow, the inequality (5.2)
for its pressure and its residual, and the bound (5.6) for the residual. Does a stage of the
induction, which has the properties (T1) to (T3) of Theorem 7.1, satisfy these hypotheses on
the shorter time interval of the next step? This is item 1 of the proof of Theorem 7.1
(Subsection 7.2). Every step applies it before it adds its wave, to obtain the coefficients of
the two linear problems of Section 5.

## The idea

Let `U` be the stage of index `n`, with frequency `μ = λ_n`, on `[0, S_n]`, and let
`0 < T ≤ S_n`. The bounds of the stage hold on `[0, T]`. Its Fourier support and Bernstein's
inequality give `|∇U| ≤ μ^9`, the first bound of (7.6), and (T2) bounds the Jacobians of the
flow by `μ`; so (5.1) holds with `D = μ^9`. The residual `R` is the Leray projection of
`∂ₜU + (U·∇)U`. It is supported on frequencies at most `4 μ^5`, and `|R| ≤ λ_{n+1}^{-3}` by
(T2), so Bernstein's inequality gives `|∇R| ≤ K μ^5 λ_{n+1}^{-3}`. This is at most `1/2` when
`μ ≥ 2K`, because `λ_{n+1} ≥ μ²`. By (T3) the Hessian of the pressure is at most the sum of
the `λ_i⁻¹`, `i < n`, which is at most `2/λ_0 ≤ 1/2` when `λ_0 ≥ 4`. Together,
`D²π - ∇R ≤ Id`, which is (5.2).

With (5.1) and (5.2) the coefficients of Section 5 exist for every nonzero carrier `k`: the
inverse deformation, the strain along the flow and the transported wave vector, with the
coercivity that the endpoint problem needs. Two facts are recorded besides. The residual of
the stage, whose time derivative is taken within `[0, S_n]`, is also the residual computed
within `[0, T]`. And the residual in label coordinates, `R ∘ X`, is a profile that does not
depend on the phase and is odd; it is the term that the first mean equation of the expansion
removes.

## Main results

* **definition** `TorusEuler.InductiveEulerStage.OnSlab`: a stage `s` as a parent on `[0, T]`
  with a carrier `k`: `[0, T] ⊆ [0, S_n]`, the coefficients of Section 5 with the bounds `λ_n`
  for the inverse deformation and `λ_n^9` for the strain, the residual on `[0, T]` with its
  Fourier support in `4 λ_n^5`, its bound `λ_{n+1}^{-3}` and `|∇R| ≤ 1/2`, and the residual in
  label coordinates as an odd profile without phase dependence.
* **family** `TorusEuler.InductiveEulerStage.exists_onSlab_threshold`: there is `N ≥ 4` such
  that for every schedule with `λ_0 ≥ N`, every stage of any index `n` and activation time,
  every `T` with `0 < T ≤ S_n` and every `k ≠ 0`, the stage is a parent on `[0, T]` with the
  carrier `k`.
* **family** `TorusEuler.InductiveEulerStage.OnSlab.deformationOn`: on `[0, T]` the flow of the
  stage has both Jacobians at most `λ_n`.

## Relations

The bounds for the gradient and for the residual are
`TorusEuler.exists_parent_projectedMomentum_bounds`
(`Euler.Torus.Amplification.LaterPhysicalAmplification`), which rests on
`TorusEuler.exists_parentDerivedLowBounds` (`Euler.Torus.Induction.ParentVelocityEstimates`).
The inequality (5.2) is `TorusEuler.inductionPressure_eulerianCoercivity`, the coefficients are
`TorusEuler.HierarchyTwistedProfile.exists_parentGeometry_withBounds`, and the residual in
label coordinates is `TorusEuler.HierarchyTwistedProfile.exists_pulledBackParentResidual` (all
in `Euler.Torus.Hierarchy.ParentGeometry`). The oddness of the residual is
`TorusEuler.odd_closedSlab_momentumResidual_of_projectedData`
(`Euler.Torus.Induction.TruncatedChildStage`).

`Euler.Torus.Induction.FirstWaveSelection` and `Euler.Torus.Induction.LaterWaveSelection` use
the existence statement for the shear and for every later parent.
`Euler.Torus.Induction.PhysicalApproximation` builds the expansion over an `OnSlab`, and the
modules of this folder and of the folders `Hierarchy` and `Terminal` that estimate the
expansion take an `OnSlab` as their parent.

## What stays open

The threshold `N` is not computed: it is the largest of `4`, the threshold of
`exists_parent_projectedMomentum_bounds` and twice the constant `K` of that statement. The
carrier `k` is arbitrary here; the selection of the wave fixes it. The record does not contain
the bound (5.6) in the form `|R| ≤ λ^{-5/2}`: it keeps the stronger `|R| ≤ λ_{n+1}^{-3}` of (T2).
-/

@[expose] public section

open Set UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace TorusEuler.InductiveEulerStage

noncomputable section

variable {P : InductiveEulerParameters} {n : ℕ} {activation T : ℝ}
local notation "Time(" T ")" => Icc (0 : ℝ) T
local notation "Slab(" T ")" => Set.prod (Icc (0 : ℝ) T) (univ : Set Vec3)
local notation "Labels" => UnitAddTorus (Fin 3)

/-- The same inductive stage on the smaller endpoint slab, with its actual
parent coefficients and pulled-back residual. For a stage `s` of index `n`, a time `T > 0` and
a carrier `k` the record holds: the inclusion of `[0, T]` in the time interval of the stage;
the coefficients of Section 5 for the velocity and the flow of `s` on `[0, T]` and the carrier
`k` (`geometry`), with the bound `λ_n` for the inverse deformation and `λ_n^9` for the strain;
the fact that the residual of the stage is the residual computed within `[0, T]`, in its two
forms; the residual as a continuous field on the torus, supported on frequencies at most
`4 λ_n^5`, of size at most `λ_{n+1}^{-3}`, and with a gradient of norm at most `1/2`; and the
residual in label coordinates as a profile that equals its own phase average and is odd. These
are the hypotheses of Subsection 5.1 on a parent, for the step that adds the next wave on
`[0, T]`; the expansion of that step is built over such a record. -/
structure OnSlab (s : InductiveEulerStage P n activation) (hT : 0 < T) (k : Vec3) where
  subset : Time(T) ⊆ Icc 0 (P.slab n activation)
  geometry : HierarchyTwistedProfile.ParentGeometry hT s.velocity s.flow k
  inverse_bound : geometry.mean.inverse_bound = P.frequency n
  strain_bound : geometry.mean.strain_bound = P.frequency n ^ 9
  momentum_same : ∀ t ∈ Time(T), momentumResidual Time(T) s.velocity s.pressure t = s.residual t
  projected_same : ∀ t ∈ Time(T), closedSlabLerayMomentum 0 T s.velocity t = s.residual t
  residualTorus : ℝ → C(Labels, Vec3)
  residualTorus_value : ∀ t ∈ Time(T), ∀ x, residualTorus t (toUnitTorus x) = s.residual t x
  residualTorus_band : ∀ t ∈ Time(T), RealTorusFourierBand (4 * P.frequency n ^ 5) (residualTorus t)
  residualTorus_bound : ∀ t ∈ Time(T), ‖residualTorus t‖ ≤ P.frequency (n + 1) ^ (-3 : ℝ)
  residual_derivative : ∀ t ∈ Time(T), ∀ x, ‖fderiv ℝ (s.residual t) x‖ ≤ 1 / 2
  residualProfile : HierarchyTwistedProfile T k Vec3
  residualProfile_mean :
    (HierarchyTwistedProfile.twistedHierarchyOperators hT geometry.inverse geometry.strain geometry.covector).average
      residualProfile = residualProfile
  residualProfile_value : ∀ x ∈ hierarchyProfileSlab T,
    residualProfile.val.val.val x = s.residual x.1 (s.flow 0 x.1 x.2.1)
  residualProfile_odd : HierarchyProfileReflectionParity (-1) residualProfile.val.val.val

namespace OnSlab

variable {s : InductiveEulerStage P n activation} {hT : 0 < T} {k : Vec3}

/-- On the shorter interval `[0, T]` the flow of the stage is still a flow of its velocity that
commutes with the lattice translations, and both of its Jacobians are at most `λ_n`. This is
the second bound of (5.1) for the stage as a parent. -/
theorem deformationOn (d : s.OnSlab hT k) :
    ChildFlow.DeformationOn s.velocity s.flow T (P.frequency n) :=
  ⟨s.deformation.flow.mono d.subset,
    fun r hr t ht => s.deformation.lattice r (d.subset hr) t (d.subset ht),
    fun t ht => s.deformation.bounds t (d.subset ht)⟩

/-- The velocity of the stage is smooth on `[0, T] × ℝ³`. -/
theorem smooth_velocity (d : s.OnSlab hT k) :
    ContDiffOn ℝ ∞ (Function.uncurry s.velocity) Slab(T) :=
  s.smooth_velocity.mono (prod_mono_left d.subset)

/-- The pressure of the stage is smooth on `[0, T] × ℝ³`. -/
theorem smooth_pressure (d : s.OnSlab hT k) :
    ContDiffOn ℝ ∞ (Function.uncurry s.pressure) Slab(T) :=
  s.smooth_pressure.mono (prod_mono_left d.subset)

/-- The residual of the stage is smooth on `[0, T] × ℝ³`, because on this set it is the residual
computed within `[0, T]` from the smooth velocity and pressure. -/
theorem smooth_residual (d : s.OnSlab hT k) : ContDiffOn ℝ ∞ (Function.uncurry s.residual) Slab(T) := by
  exact (contDiffOn_closedSlab_momentumResidual hT d.smooth_velocity d.smooth_pressure).congr
    fun x hx => (congrFun (d.momentum_same x.1 hx.1) x.2).symm

end OnSlab

private theorem stage_frequency_lower (P : InductiveEulerParameters) (h₀ : 4 ≤ P.frequency 0) :
    (∀ j, P.frequency 0 ≤ P.frequency j) ∧
    (∀ j, 2 * P.frequency j ≤ P.frequency (j + 1)) ∧
    ∀ j, P.frequency j ^ 2 ≤ P.frequency (j + 1) := by
  have hexp (j : ℕ) : 2 ≤ frequencyExponent P.exponentParameter (P.order (j + 1)) := by
    unfold frequencyExponent
    calc
      2 ≤ 320 * 1 * 1 := by decide
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left 320 P.exponentParameter_ge) (by omega)
  have hnext {j : ℕ} (hj : 4 ≤ P.frequency j) : P.frequency j ^ 2 ≤ P.frequency (j + 1) := by
    rw [P.frequency_step]
    exact pow_le_pow_right₀ (by linarith) (hexp j)
  have hdouble {j : ℕ} (hj : 4 ≤ P.frequency j) : 2 * P.frequency j ≤ P.frequency j ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ P.frequency j by linarith) (show 0 ≤ P.frequency j - 2 by linarith)]
  have hle (j : ℕ) : P.frequency 0 ≤ P.frequency j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have hj := h₀.trans ih
      have hbase : P.frequency j ≤ 2 * P.frequency j := by linarith
      exact ih.trans (hbase.trans ((hdouble hj).trans (hnext hj)))
  exact ⟨hle, fun j => (hdouble (h₀.trans (hle j))).trans (hnext (h₀.trans (hle j))),
    fun j => hnext (h₀.trans (hle j))⟩

private theorem scheduled_residual_derivative_budget {f g K : ℝ}
    (hf : 1 ≤ f) (hK : 0 ≤ K) (hfreq : 2 * K ≤ f) (hg : f ^ 2 ≤ g) :
    K * f ^ 5 * g ^ (-3 : ℝ) ≤ 1 / 2 := by
  have hfpos : 0 < f := zero_lt_one.trans_le hf
  have hgpos : 0 < g := (sq_pos_of_pos hfpos).trans_le hg
  have hpow : f ^ 6 ≤ g ^ 3 := by
    rw [show (f ^ (6 : ℕ)) = (f ^ (2 : ℕ)) ^ (3 : ℕ) by ring]
    exact pow_le_pow_left₀ (sq_nonneg f) hg _
  rw [Real.rpow_neg hgpos.le, Real.rpow_ofNat]
  calc
    _ ≤ K * f ^ 5 * (f ^ (6 : ℕ))⁻¹ :=
      mul_le_mul_of_nonneg_left ((inv_le_inv₀ (pow_pos hgpos 3) (pow_pos hfpos 6)).mpr hpow)
        (mul_nonneg hK (pow_nonneg hfpos.le 5))
    _ = K / f := by field_simp [ne_of_gt hfpos]
    _ ≤ 1 / 2 := (div_le_iff₀ hfpos).mpr (by linarith)

set_option maxHeartbeats 3200000 in
/-- The actual T1–T3 data on the parent slab give the coframe, coercivity,
and mean residual on the next endpoint slab. The statement: there is `N ≥ 4` such that for
every schedule `P` with `N ≤ P.frequency 0`, every stage `s` of `P`, of any index and
activation time, every `T` with `0 < T ≤ P.slab n activation` and every `k ≠ 0`, an
`s.OnSlab hT k` exists. This is item 1 of the proof of Theorem 7.1: a stage with (T1) to (T3)
satisfies the hypotheses (5.1) and (5.2) of Section 5 on the interval of the next step, with
`D` the ninth power of its frequency. The selection of the first wave and of every later wave
starts from it.

The proof takes the bounds `|∇U| ≤ λ_n^9` and `|∇R| ≤ K λ_n^5 λ_{n+1}^{-3}` from the Fourier
support of the stage, makes the second at most `1/2` by `λ_n ≥ 2K` and `λ_{n+1} ≥ λ_n²`, bounds
the Hessian of the pressure by `1/2` with (T3) and `λ_0 ≥ 4`, and so obtains
`D²π - ∇R ≤ Id`. The coefficients then exist by `exists_parentGeometry_withBounds`, and the
residual in label coordinates by `exists_pulledBackParentResidual`. -/
theorem exists_onSlab_threshold :
    ∃ N : ℝ, 4 ≤ N ∧
      ∀ (P : InductiveEulerParameters), N ≤ P.frequency 0 →
        ∀ {n : ℕ} {activation T : ℝ}, (s : InductiveEulerStage P n activation) →
          ∀ (hT : 0 < T), T ≤ P.slab n activation → ∀ {k : Vec3}, k ≠ 0 →
          Nonempty (s.OnSlab hT k) := by
  -- the bounds of a parent from its Fourier support, and the threshold for the first frequency
  obtain ⟨N₀,K,hN₀,hK,hBounds⟩ := exists_parent_projectedMomentum_bounds
  let N := max 4 (max N₀ (2 * K))
  refine ⟨N, le_max_left _ _, ?_⟩
  intro P hN n activation T s hT hTold k hk
  let old := P.slab n activation
  let f := P.frequency n
  let next := P.frequency (n + 1)
  have hold : 0 < old := hT.trans_le hTold
  -- every frequency is at least `4`, and the next one is at least its double and its square
  have hbase : 4 ≤ P.frequency 0 := (le_max_left _ _).trans hN
  obtain ⟨hfreq,hgrow,hsq⟩ := stage_frequency_lower P hbase
  have hNf : N₀ ≤ f := ((le_max_left N₀ (2 * K)).trans (le_max_right _ _)).trans (hN.trans (hfreq n))
  have hKf : 2 * K ≤ f := ((le_max_right N₀ (2 * K)).trans (le_max_right _ _)).trans (hN.trans (hfreq n))
  have hf : 1 ≤ f := (by norm_num : (1 : ℝ) ≤ 4).trans (hbase.trans (hfreq n))
  have hnext : 1 ≤ next := (by norm_num : (1 : ℝ) ≤ 4).trans (hbase.trans (hfreq (n + 1)))
  -- the velocity, the pressure and the flow of the stage on the shorter interval `[0, T]`
  have hsub : Time(T) ⊆ Icc 0 old := Icc_subset_Icc_right hTold
  have hu : ContDiffOn ℝ ∞ (Function.uncurry s.velocity) Slab(T) :=
    s.smooth_velocity.mono (prod_mono_left hsub)
  have hp : ContDiffOn ℝ ∞ (Function.uncurry s.pressure) Slab(T) :=
    s.smooth_pressure.mono (prod_mono_left hsub)
  have hper (t : ℝ) (_ : t ∈ Time(T)) : SpatiallyPeriodic (s.velocity t) := s.periodic_velocity t
  have hX : IsLabelFlowOn s.velocity s.flow Time(T) := s.deformation.flow.mono hsub
  -- the residual computed within `[0, T]` is the residual of the stage, in both of its forms
  have hRrestrict (t : ℝ) (ht : t ∈ Time(T)) : momentumResidual Time(T) s.velocity s.pressure t = s.residual t :=
    momentumResidual_restrict_Icc hT le_rfl hTold (s.smooth_velocity.of_le (by simp)) ht
  have hProj (t : ℝ) (ht : t ∈ Time(T)) : closedSlabLerayMomentum 0 T s.velocity t = s.residual t :=
    (closedSlabLerayMomentum_restrict_Icc hT le_rfl hTold (s.smooth_velocity.of_le (by simp)) ht).trans
      (s.projected_eq t (hsub ht)).symm
  -- bounds for the gradient of the velocity and of the residual, on the interval of the stage
  obtain ⟨A,Rtor,hA,hRtor,hRnorm,hEvolution,hBand,hGrad⟩ :=
    hBounds hold hNf hnext s.torusVelocity s.residual s.smooth_velocity
      (fun t ht => ⟨s.velocity_bound t ht, s.velocity_band t ht⟩) s.divergence_free
      (fun t ht => (s.projected_eq t ht).symm) s.residual_bound
  -- the gradient of the residual is at most `1/2`
  have hRjet (t : ℝ) (ht : t ∈ Time(T)) (x : Vec3) : ‖fderiv ℝ (s.residual t) x‖ ≤ 1 / 2 :=
    (hGrad t (hsub ht) x).2.2.trans (scheduled_residual_derivative_budget hf hK hKf (hsq n))
  have hRjet' (t : ℝ) (ht : t ∈ Time(T)) (x : Vec3) :
      ‖fderiv ℝ (momentumResidual Time(T) s.velocity s.pressure t) x‖ ≤ 1 / 2 := by
    rw [hRrestrict t ht]
    exact hRjet t ht x
  have hpGrad (t : ℝ) (ht : t ∈ Time(T)) (x : Vec3) : DifferentiableAt ℝ (gradient (s.pressure t)) x := by
    have hSlice : ContDiff ℝ ∞ (s.pressure t) := contDiffOn_univ.mp
      (hp.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun a _ => ⟨ht, mem_univ a⟩)
    have hsp : ContDiff ℝ ∞ (fderiv ℝ (s.pressure t)) := hSlice.fderiv_right (m := ∞) (by simp)
    exact ((InnerProductSpace.toDual ℝ Vec3).symm.contDiff.comp hsp).differentiable (by simp) x
  -- the inequality (5.2): the Hessian of the pressure minus the gradient of the residual is at
  -- most the identity, by the pressure bound (T3)
  have hUpper (t : ℝ) (ht : t ∈ Time(T)) (x w : Vec3) :
      ⟪(fderiv ℝ (gradient (s.pressure t)) x -
        fderiv ℝ (momentumResidual Time(T) s.velocity s.pressure t) x) w, w⟫_ℝ ≤ ‖w‖ ^ 2 :=
    inductionPressure_eulerianCoercivity hbase hgrow (fun v => by
      rw [real_inner_comm]
      exact s.pressure_hessian t (hsub ht) x v) (hRjet' t ht x) w
  -- the coefficients of Section 5, with the bounds `f` and `f ^ 9`
  obtain ⟨d, hdG, hdM⟩ := HierarchyTwistedProfile.exists_parentGeometry_withBounds hT hX hk hu hper hpGrad
    hf (pow_nonneg (zero_le_one.trans hf) _) (fun t ht a => ((s.deformation.bounds t (hsub ht)).2.2 (s.flow 0 t a)).2)
    (fun t ht x => (hGrad t (hsub ht) x).1) hUpper
  -- the residual on `[0, T]` is smooth, periodic and odd, so it has a profile in label
  -- coordinates with the same parity
  have hsR : ContDiffOn ℝ ∞ (Function.uncurry (momentumResidual Time(T) s.velocity s.pressure)) Slab(T) :=
    contDiffOn_closedSlab_momentumResidual hT hu hp
  have hpR (t : ℝ) (ht : t ∈ Time(T)) : SpatiallyPeriodic (momentumResidual Time(T) s.velocity s.pressure t) := by
    intro m x
    rw [hRrestrict t ht, ← hRtor t (hsub ht) (x + latticeVector m), ← hRtor t (hsub ht) x,
      (toUnitTorus_eq_iff _ _).mpr ⟨m, rfl⟩]
  have hoR (t : ℝ) (ht : t ∈ Time(T)) : Function.Odd (momentumResidual Time(T) s.velocity s.pressure t) := by
    rw [hRrestrict t ht]
    exact odd_closedSlab_momentumResidual_of_projectedData (hsub ht) s.torusVelocity s.pressure
      (s.velocity_band t (hsub ht)) s.odd_velocity (A t) (hA t (hsub ht))
      (fun x => by
        have e := hEvolution t (hsub ht) x
        rw [hRtor t (hsub ht) x] at e
        exact e) hold
  obtain ⟨R,hRmean,hRval,hRparity⟩ :=
    HierarchyTwistedProfile.exists_pulledBackParentResidual hT hX hu hper hsR hpR d
  exact ⟨⟨hsub,d,hdG,hdM,hRrestrict,hProj,Rtor,fun t ht => hRtor t (hsub ht),
    fun t ht => (hBand t (hsub ht)).1, fun t ht => hRnorm t (hsub ht),hRjet,R,hRmean,
    fun x hx => (hRval x hx).trans (congrFun (hRrestrict x.1 hx.1) _),
    hRparity (fun t ht => s.odd_velocity t (hsub ht)) hoR⟩⟩

end

end TorusEuler.InductiveEulerStage
