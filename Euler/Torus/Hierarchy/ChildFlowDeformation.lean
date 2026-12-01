/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/ChildFlowDeformation.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.HigherVariations
public import Euler.Torus.Hierarchy.PhaseJetBounds
public import Euler.Torus.Hierarchy.PhaseProfileEstimates
public import Euler.Torus.Phase.WaveCompletion

/-!
# The inputs of the deformation bound of Lemma 5.10

The flow of the new velocity needs four facts: the joint derivative of a label flow, a bound for the
phase velocity `k·c`, scalar estimates, and the flow of a field with small gradient. By
`TorusEuler.exists_scaledFlow_with_deformation_bounds`, a smooth bounded field in finite dimension
with `|∇F| ≤ K` on `[l, r]` and `K (r - l) ≤ 1/2` has a two-time flow `Φ` with `|DΦ(s, t)| ≤ 2`. In
the bound for `k·c` only the phase mean pays the factor `|k|`. `Euler.Torus.Hierarchy.ChildFlow`
assembles the flow from them.

## Motivation

On which facts of calculus does the proof of Lemma 5.10 of the paper rest (Section 5.6, the
bound (5.53) for the flow of the new velocity)? This module proves them: the time–label
derivative of the label flow, the slope divergence that expresses the phase velocity by a label
divergence, the scalar estimates in powers of the parent bound and of the frequency, and the
scaled flow, that is, the flow of a field with small gradient. The flow itself is assembled from
them in `Euler.Torus.Hierarchy.ChildFlow`. Lemma 5.10 gives the next parent its deformation bound
(5.1) in the induction (Theorem 7.1) that builds the solution of Theorem 1.1.

## The idea

The module has four parts, one for each step of the proof in the paper.

The joint derivative. The position `X(s, t) a` of a particle is differentiable in the label and
satisfies the flow equation in time. For a velocity that is continuous and Lipschitz in space
this gives a derivative of `(t, a) ↦ X(s, t) a` in both variables together, on the closed time
slab. It is needed to differentiate `t ↦ X(0, t) (𝒜_t(a))`.

The phase velocity. Let `c(a, s)` be smooth, of period one in `s`, with
`(∇_a + k ∂ₛ)·c = 0`. Taking the phase average shows that the mean of `c` has label divergence
zero, and integrating in the phase gives `k·c_osc = -∂ₛ⁻¹ div_a c_osc` for the oscillatory part.
So `k·c_osc` is bounded by one label derivative of `c_osc`, without the large factor `|k|`. Only
the mean, which is much smaller, pays `|k|`. The Piola identity with a phase shows that the
hypothesis holds for the field of Lemma 5.10: pulling a field back by a map that preserves volume
does not change the sum of its label divergence and its phase derivative along `k`.

The scalar estimates. With `ℓ⁻¹ ≤ D^a`, `h = freq^{-1/2}` and `|k| ≤ D freq`, bounds of size
`freq^{-5/4}` for the profile give `freq^{-3/4}` for the gradient of the lifted field and
`freq^{1/4}` for the deformation.

The scaled flow. A field on a slab `[l, r]` whose gradient is at most `K` with `K (r - l) ≤ 1/2`
has a two-time flow by the theorem of Picard and Lindelöf, and by Gronwall's inequality every
transition, forward or backward, has Lipschitz constant at most `exp(1/2) ≤ 2`. The displacement
of a linear component of the state has a gradient bounded by the gradient of that component of
the field times twice the elapsed time.

## Main results

* **all** `TorusEuler.IsLabelFlowOn.hasFDerivWithinAt_time_label_of_contDiffOn_periodic`: for
  every periodic velocity `U` of class `C²` on `[l, r] × ℝ³`, `l < r`, with two-time flow `X`, the
  map `(t, a) ↦ X(s, t) a` has at each point of the slab the derivative
  `(τ, w) ↦ τ U(t, X(s, t) a) + D_a X(s, t) w` within the slab.
* **lemma** `TorusEuler.divergence_phase_piola`: for a map `X` with symmetric second derivative
  at `a`, Jacobian of determinant one near `a` and a local inverse `Y`, and a field `c(a, s)`
  differentiable at the point: the Eulerian divergence of `(DX c)∘Y` at `X a` plus
  `(DY)ᵀ k · ∂ₛ(DX c)` equals `div_a c + k · ∂ₛc`.
* **lemma** `TorusEuler.phaseOscillation_longitudinal_of_slope_divergence`: for `c(a, s)` smooth
  and of period one in `s` with `div_a c + k · ∂ₛc = 0` at a label `a` for all `s`: the phase mean
  of `c` has label divergence zero at `a`, and `k·c_osc(a, s) = -∂ₛ⁻¹ (div_a c_osc)(a, s)`.
* **lemma** `TorusEuler.phaseJetBound_scaled_longitudinal_of_slope_divergence`: if in addition, in
  the coordinates `(a/ℓ, s/h)`, the derivatives of `c_osc` through order two are at most `M_osc`
  and those of the phase mean through order one are at most `M_mean`, then the derivatives of
  `k·c` through order one are at most `(2 + h) (3 ℓ⁻¹ M_osc) + |k| M_mean`.
* **lemma** `TorusEuler.exists_scaledFlow_with_deformation_bounds`: a field `F(t, z)` on a
  finite-dimensional space that is smooth on `[l, r]`, bounded, with `|∇F| ≤ K`,
  `|∇(π∘F)| ≤ M` for a linear map `π` and `K (r - l) ≤ 1/2` has a two-time flow `Φ` with
  `Φ(t, u) ∘ Φ(s, t) = Φ(s, u)`, each `Φ(s, t)` differentiable, `|DΦ(s, t)| ≤ 2` and
  `|D(π∘Φ(s, t) - π)| ≤ 2 M |t - s|`.
* **lemma** `TorusEuler.child_flow_scaled_gradient_le`: if `D, freq ≥ 1`, `ℓ⁻¹ ≤ D^a`,
  `h = freq^{-1/2}` and `0 ≤ A, B ≤ K D^c freq^{-5/4}`, then
  `ℓ⁻¹ A + h⁻¹ B ≤ 2 K D^{a+c} freq^{-3/4}`.
* **lemma** `TorusEuler.child_flow_deformation_scale_le`: if moreover `k ≤ D freq`,
  `max(a,1) + c + 1 ≤ b` and `1 + 2 K ≤ Γ`, then
  `D (1 + (ℓ⁻¹ + k h⁻¹) B) ≤ Γ D^b freq^{1/4}`.
* **lemma** `TorusEuler.child_flow_pullback_profile_scales_le`: with `osc = K D^p freq^{-5/4}`,
  `avg = K D^p freq^{-5/2}` and `B = 10 K D^{max(a,1)+p} freq^{-5/4}`, both `osc + avg ≤ B` and
  `(2 + h) (3 ℓ⁻¹ osc) + k avg ≤ B` hold.

## Relations

The Piola identity without a phase is `TorusEuler.divergence_piola` (`Euler.Torus.Flow.Piola`).
The differentiability of the transitions of a flow is
`TorusEuler.trajectoryFamily_spatialDerivative` (`Euler.Torus.Flow.HigherVariations`). The phase
primitive and its bounds come from `Euler.Torus.Phase.Calculus`, `Euler.Torus.Phase.WaveCompletion`
and `Euler.Torus.Hierarchy.PhaseProfileEstimates`, and the scaled coordinates and
`TorusEuler.PhaseJetBound` from `Euler.Torus.Hierarchy.PhaseJetBounds`.
`phaseJetBound_scaled_longitudinal_of_slope_divergence` combines
`phaseOscillation_longitudinal_of_slope_divergence` with
`TorusEuler.phaseJetBound_scaled_labelDivergence` and
`TorusEuler.phaseJetBound_scaled_phasePrimitive`. `exists_scaledFlow_with_deformation_bounds`
collects `TorusEuler.exists_scaledFlow_on_Icc`, `TorusEuler.scaledFlow_restart`,
`TorusEuler.scaledFlow_differentiable_transition` and
`TorusEuler.scaledFlow_fderiv_and_displacement_le`.

`Euler.Torus.Hierarchy.ChildFlow` uses the headline results for Lemma 5.10; the identity for the
oscillatory part enters there through the scaled bound. The joint derivative is also used in
`Euler.Torus.Amplification.LocalizedSeedRegularity`, and
`TorusEuler.child_flow_deformation_scale_le_frequency` in `Euler.Torus.Induction.ChildEstimates`.

## What stays open

Nothing here is about a particular parent or expansion. The field `c`, its divergence identity
and its bounds are supplied in `Euler.Torus.Hierarchy.ChildFlow` and by its users. The flow of a
field with small gradient is built on a slab on which `K (r - l) ≤ 1/2`; longer intervals are not
treated, and Lemma 5.10 needs none because `T ≤ 1`.
-/

@[expose] public section

open Asymptotics ContinuousLinearMap Filter Set
open scoped ContDiff InnerProductSpace NNReal Topology

namespace TorusEuler

/-- The actual label flow has its joint time–label derivative on the closed slab. -/
theorem IsLabelFlowOn.hasFDerivWithinAt_time_label
    {U : Velocity} {X : ℝ → Velocity} {l r s t : ℝ} {a : Vec3}
    {F : Vec3 →L[ℝ] Vec3} {K : ℝ≥0}
    (hX : IsLabelFlowOn U X (Icc l r))
    (hU : ContinuousOn (Function.uncurry U) (Icc l r ×ˢ (univ : Set Vec3)))
    (hLip : ∀ u ∈ Icc l r, LipschitzWith K (U u))
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r)
    (hspace : HasFDerivAt (X s t) F a) :
    HasFDerivWithinAt (Function.uncurry (X s))
      ((toSpanSingleton ℝ (U t (X s t a))).coprod F)
      (Icc l r ×ˢ (univ : Set Vec3)) (t, a) := by
  let S : Set (ℝ × Vec3) := Icc l r ×ˢ univ
  let V : ℝ × Vec3 → Vec3 := fun p => U p.1 (X s p.1 p.2)
  let v : Vec3 := V (t, a)
  have hV : ContinuousOn V S :=
    hU.comp (continuous_fst.continuousOn.prodMk (hX.continuousOn_time_label hLip hs))
      (fun p hp => ⟨hp.1, mem_univ _⟩)
  rw [hasFDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hV (t, a) ⟨ht, mem_univ a⟩)
    (ε / 2) (half_pos hε)
  have hsp := (isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hspace)) (half_pos hε)
  have hsp' : ∀ᶠ p in 𝓝[S] (t, a),
      ‖X s t p.2 - X s t a - F (p.2 - a)‖ ≤ ε / 2 * ‖p.2 - a‖ := by
    have h := (continuous_snd.continuousWithinAt (s := S) (x := (t, a))).tendsto
    exact h.eventually hsp
  filter_upwards [self_mem_nhdsWithin (s := S),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (t, a) hδ), hsp'] with p hp hpδ hsp
  have hsub : uIcc t p.1 ⊆ Icc l r := uIcc_subset_Icc ht hp.1
  let Z (u : ℝ) := X s u p.2 - (u - t) • v
  have hZ (u : ℝ) (hu : u ∈ uIcc t p.1) :
      HasDerivWithinAt Z (V (u, p.2) - v) (uIcc t p.1) u := by
    have hlin : HasDerivWithinAt (fun w : ℝ => (w - t) • v) v (uIcc t p.1) u := by
      simpa only [one_smul, id_eq] using ((hasDerivWithinAt_id u _).sub_const t).smul_const v
    exact ((hX.trajectory s hs p.2 u (hsub hu)).mono hsub).sub hlin
  have hZbound (u : ℝ) (hu : u ∈ uIcc t p.1) : ‖V (u, p.2) - v‖ ≤ ε / 2 := by
    have hdist : dist (u, p.2) (t, a) ≤ dist p (t, a) := by
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_le_max (by
        simpa only [dist_comm t u, dist_comm t p.1] using Real.dist_left_le_of_mem_uIcc hu) le_rfl
    exact (by
      simpa only [dist_eq_norm, v] using hclose (show (u, p.2) ∈ S from
        ⟨hsub hu, mem_univ _⟩) (hdist.trans_lt (Metric.mem_ball.mp hpδ)) : _ < ε / 2).le
  have htime : ‖X s p.1 p.2 - X s t p.2 - (p.1 - t) • v‖ ≤ ε / 2 * ‖p.1 - t‖ := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hZ hZbound
      (convex_uIcc t p.1) left_mem_uIcc right_mem_uIcc
    convert h using 1
    dsimp only [Z]
    rw [sub_self, zero_smul, sub_zero, sub_right_comm]
  change ‖X s p.1 p.2 - X s t a - ((p.1 - t) • v + F (p.2 - a))‖ ≤
    ε * ‖p - (t, a)‖
  have hsplit : X s p.1 p.2 - X s t a - ((p.1 - t) • v + F (p.2 - a)) =
      (X s p.1 p.2 - X s t p.2 - (p.1 - t) • v) +
      (X s t p.2 - X s t a - F (p.2 - a)) := by abel
  rw [hsplit]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ ε / 2 * ‖p.1 - t‖ + ε / 2 * ‖p.2 - a‖ := add_le_add htime hsp
    _ ≤ ε / 2 * ‖p - (t, a)‖ + ε / 2 * ‖p - (t, a)‖ := by
      apply add_le_add <;> apply mul_le_mul_of_nonneg_left _ (half_pos hε).le
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = _ := by ring

/-- For a smooth periodic parent, the joint derivative uses the actual spatial
flow derivative and the parent velocity along the trajectory.

Statement: let `U` be of class `C²` on `[l, r] × ℝ³`, `l < r`, and periodic at each time, with
two-time flow `X`. For `s, t ∈ [l, r]` and every `a`, the map `(t, a) ↦ X(s, t) a` has at `(t, a)`,
within `[l, r] × ℝ³`, the derivative `(τ, w) ↦ τ U(t, X(s, t) a) + D_a X(s, t) w`. This is used to
differentiate a parent flow along a moving label, as in `Y = X(t, 𝒜_t)` of Lemma 5.10. It is
`hasFDerivWithinAt_time_label` with the Lipschitz constant and the spatial derivative that a
periodic velocity of class `C²` has. -/
theorem IsLabelFlowOn.hasFDerivWithinAt_time_label_of_contDiffOn_periodic
    {U : Velocity} {X : ℝ → Velocity} {l r s t : ℝ} {a : Vec3}
    (hX : IsLabelFlowOn U X (Icc l r)) (hlr : l < r)
    (hU : ContDiffOn ℝ 2 (Function.uncurry U) (Icc l r ×ˢ (univ : Set Vec3)))
    (hper : ∀ u ∈ Icc l r, SpatiallyPeriodic (U u))
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) :
    HasFDerivWithinAt (Function.uncurry (X s))
      ((toSpanSingleton ℝ (U t (X s t a))).coprod (fderiv ℝ (X s t) a))
      (Icc l r ×ˢ (univ : Set Vec3)) (t, a) := by
  obtain ⟨K, hLip⟩ := exists_lipschitzWith_of_contDiffOn_periodic hlr
    (hU.of_le (by norm_num)) hper
  exact hX.hasFDerivWithinAt_time_label hU.continuousOn hLip hs ht
    (hX.differentiableAt_transition hlr hU hper hs ht a).hasFDerivAt

private noncomputable def labelDivergenceMap : (Vec3 →L[ℝ] Vec3) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj i).comp
    (ContinuousLinearMap.apply ℝ Vec3 (EuclideanSpace.single i 1))

private theorem labelDivergenceMap_fderiv (c : Vec3 → Vec3) (a : Vec3) :
    labelDivergenceMap (fderiv ℝ c a) = divergence c a := by
  simp only [labelDivergenceMap, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, divergence]
  rfl

/-- The oscillatory part of the phase velocity in the pulled-back particle field is
the negative zero-mean primitive of its label divergence. The label divergence of
the phase mean vanishes separately.

Statement: let `c(a, s)` be smooth in both variables and of period one in `s`, and let
`div_a c(·, s)(a) + k · ∂ₛc(a, s) = 0` at a label `a` for all `s`. Then the phase mean of `c` has
label divergence zero at `a`, and for all `s` the oscillatory part satisfies
`k·c_osc(a, s) = -∂ₛ⁻¹ (div_a c_osc)(a, s)`, with `∂ₛ⁻¹` the periodic primitive of mean zero. In
the proof of Lemma 5.10 this is the identity `k·c_osc = -∂ₛ⁻¹ div_a c_osc`, which makes the
gradient of the lifted field small. The proof averages the hypothesis over a period, which gives
the first claim, and then identifies `k·c_osc` as the primitive of mean zero of its own phase
derivative. -/
theorem phaseOscillation_longitudinal_of_slope_divergence
    {c : Vec3 → ℝ → Vec3} (hc : ContDiff ℝ ∞ (Function.uncurry c))
    (hper : ∀ a, Function.Periodic (c a) 1) (k a : Vec3)
    (hdiv : ∀ s, divergence (fun b => c b s) a + ⟪k, deriv (c a) s⟫_ℝ = 0) :
    divergence (fun b => phaseMean (c b)) a = 0 ∧
      ∀ s, ⟪k, phaseOscillation (c a) s⟫_ℝ =
        -phasePrimitive (fun σ => divergence (fun b => phaseOscillation (c b) σ) a) s := by
  let A := (continuousMultilinearCurryFin1 ℝ Vec3 Vec3).toLinearIsometry.toContinuousLinearMap
  let L := labelDivergenceMap.comp A
  have hA (v : Vec3 → Vec3) : A (iteratedFDeriv ℝ 1 v a) = fderiv ℝ v a := by
    apply ContinuousLinearMap.ext
    intro w
    change (iteratedFDeriv ℝ 1 v a) (fun _ : Fin 1 => w) = fderiv ℝ v a w
    exact iteratedFDeriv_one_apply (fun _ : Fin 1 => w)
  have hL (v : Vec3 → Vec3) :
      L (iteratedFDeriv ℝ 1 v a) = divergence v a := by
    simp only [L, ContinuousLinearMap.comp_apply, hA, labelDivergenceMap_fderiv]
  have hJ : Continuous (fun s => iteratedFDeriv ℝ 1 (fun b => c b s) a) := by
    let w : ℝ → Vec3 → Vec3 := fun s b => c b s
    have hw : ContDiff ℝ ∞ (Function.uncurry w) :=
      hc.comp (contDiff_snd.prodMk contDiff_fst)
    have hlin : Continuous (fun s => fderiv ℝ (w s) a) :=
      (hw.fderiv (n := 0) (g := fun _ => a) contDiff_const (by simp)).continuous
    have heq : (fun s => iteratedFDeriv ℝ 1 (fun b => c b s) a) =
        fun s => (continuousMultilinearCurryFin1 ℝ Vec3 Vec3).symm (fderiv ℝ (w s) a) := by
      funext s
      apply (continuousMultilinearCurryFin1 ℝ Vec3 Vec3).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact hA _
    rw [heq]
    exact (continuousMultilinearCurryFin1 ℝ Vec3 Vec3).symm.continuous.comp hlin
  let divc : ℝ → ℝ := fun s => divergence (fun b => c b s) a
  have hdivc : Continuous divc := by
    simpa only [divc, Function.comp_def, hL] using L.continuous.comp hJ
  have hcA : ContDiff ℝ ∞ (c a) := hc.comp (contDiff_const.prodMk contDiff_id)
  -- the hypothesis says that the phase derivative of `k·c` is minus the label divergence
  have hfast (s : ℝ) : HasDerivAt (fun σ => ⟪k, c a σ⟫_ℝ) (-divc s) s := by
    have h := (innerSL ℝ k).hasFDerivAt.comp_hasDerivAt s
      ((hcA.differentiable (by simp) s).hasDerivAt)
    have hs : ⟪k, deriv (c a) s⟫_ℝ = -divc s := eq_neg_of_add_eq_zero_right (hdiv s)
    exact h.congr_deriv hs
  -- so the label divergence has phase mean zero, since `k·c` is periodic
  have hdivcMean : phaseMean divc = 0 := by
    have hneg := phaseMean_deriv hfast hdivc.neg
      (fun s => congrArg (innerSL ℝ k) (hper a s))
    rw [phaseMean, intervalIntegral.integral_neg, ← phaseMean, neg_eq_zero] at hneg
    exact hneg
  -- the label divergence commutes with the phase mean
  have hmean : divergence (fun b => phaseMean (c b)) a = phaseMean divc := by
    rw [← hL, iteratedFDeriv_phaseMean hc]
    exact (by
      simpa only [divc, phaseMean, hL] using
        (L.intervalIntegral_comp_comm (hJ.intervalIntegrable 0 1)).symm)
  -- hence the oscillatory part has the same label divergence as `c`
  have hOsc (s : ℝ) : divergence (fun b => phaseOscillation (c b) s) a = divc s := by
    rw [← hL, iteratedFDeriv_phaseOscillation hc, phaseOscillation, map_sub, hL]
    have hzero : L (phaseMean (fun σ => iteratedFDeriv ℝ 1 (fun b => c b σ) a)) = 0 := by
      rw [← iteratedFDeriv_phaseMean hc, hL, hmean, hdivcMean]
    rw [hzero, sub_zero]
  refine ⟨hmean.trans hdivcMean, fun s => ?_⟩
  simp_rw [hOsc]
  -- `k·c_osc` has mean zero and phase derivative `-div_a c`: it is minus the primitive
  have hoscDeriv (σ : ℝ) :
      HasDerivAt (fun z => ⟪k, phaseOscillation (c a) z⟫_ℝ) (-divc σ) σ := by
    simpa only [phaseOscillation, inner_sub_right] using
      (hfast σ).sub_const ⟪k, phaseMean (c a)⟫_ℝ
  exact waveCorrection_longitudinal_of_mean_zero hoscDeriv hdivc
    (hcA.continuous.sub continuous_const) (phaseMean_phaseOscillation hcA.continuous) s

/-- Pulling the divergence of a label–phase profile back by a volume-preserving
parent preserves its combined label and phase divergence.

Statement: let `X` have the derivative `F(a)` at `a`, for a field `F` of linear maps that is
differentiable at `a` with a symmetric derivative and has `det F = 1` near `a`, and let `Y` be
differentiable at `X a` with `Y ∘ X = id` near `a`. Let `c(·, s)` be differentiable at `a` and
`c(a, ·)` at `s`. Then the
divergence of `x ↦ F(Y x) c(Y x, s)` at `X a` plus `(DY)ᵀ k · ∂ₛ(F(a) c(a, ·))(s)` equals
`div_a c(·, s)(a) + k · ∂ₛc(a, s)`. With `X` the flow of the parent this turns
`d̃·(W + v∘X) = 0` into `(∇_a + k ∂ₛ)·c = 0` (`ChildFlow.slope_divergence_pullbackField`). The
proof adds the phase term to the Piola identity `divergence_piola`, using `DY ∘ DX = id`. -/
theorem divergence_phase_piola
    {X Y : Vec3 → Vec3} {F : Vec3 → Vec3 →L[ℝ] Vec3}
    {DF : Vec3 →L[ℝ] Vec3 →L[ℝ] Vec3} {G Da : Vec3 →L[ℝ] Vec3}
    {c : Vec3 → ℝ → Vec3} {a k Ds : Vec3} {s : ℝ}
    (hX : HasFDerivAt X (F a) a) (hF : HasFDerivAt F DF a)
    (hsym : ∀ w z : Vec3, DF w z = DF z w)
    (hY : HasFDerivAt Y G (X a)) (hYX : Y ∘ X =ᶠ[𝓝 a] id)
    (hdet : ∀ᶠ b in 𝓝 a, LinearMap.det (F b).toLinearMap = 1)
    (hca : HasFDerivAt (fun b => c b s) Da a) (hcs : HasDerivAt (c a) Ds s) :
    divergence (fun x => F (Y x) (c (Y x) s)) (X a) +
        ⟪G.adjoint k, deriv (fun z => F a (c a z)) s⟫_ℝ =
      divergence (fun b => c b s) a + ⟪k, deriv (c a) s⟫_ℝ := by
  have hFs : HasDerivAt (fun z => F a (c a z)) (F a Ds) s :=
    (F a).hasFDerivAt.comp_hasDerivAt s hcs
  rw [divergence_piola hX hF hsym hY hYX hdet hca,
    hFs.deriv, hcs.deriv,
    ContinuousLinearMap.adjoint_inner_left]
  have hGF : G.comp (F a) = ContinuousLinearMap.id ℝ Vec3 :=
    ((hY.comp a hX).congr_of_eventuallyEq hYX.symm).unique (hasFDerivAt_id a)
  change _ + ⟪k, (G.comp (F a)) Ds⟫_ℝ = _
  rw [hGF, ContinuousLinearMap.id_apply]

/-- The scalar weight conversion for the scaled vector field in Lemma 5.10.
The reciprocal label radius has a fixed polynomial bound in the parent
parameter, and only the phase scale depends directly on the frequency.

Statement: if `D, freq ≥ 1`, `ℓ⁻¹ ≤ D^a`, `h = freq^{-1/2}` and `0 ≤ A, B ≤ K D^c freq^{-5/4}`,
then `ℓ⁻¹ A + h⁻¹ B ≤ 2 K D^{a+c} freq^{-3/4}`. Here `A` and `B` stand for the scaled gradients of
`c` and of `k·c`, and the left side bounds the gradient of the lifted field. The proof bounds
both `ℓ⁻¹` and `h⁻¹` by `D^a freq^{1/2}`. -/
theorem child_flow_scaled_gradient_le {D freq ell h K A B : ℝ} {a c : ℕ}
    (hD : 1 ≤ D) (hfreq : 1 ≤ freq)
    (hell : ell⁻¹ ≤ D ^ a) (hh : h = freq ^ (-1 / 2 : ℝ))
    (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B)
    (hA : A ≤ K * D ^ c * freq ^ (-5 / 4 : ℝ))
    (hB : B ≤ K * D ^ c * freq ^ (-5 / 4 : ℝ)) :
    ell⁻¹ * A + h⁻¹ * B ≤ 2 * K * D ^ (a + c) * freq ^ (-3 / 4 : ℝ) := by
  have hf : 0 < freq := zero_lt_one.trans_le hfreq
  have hone : 1 ≤ D ^ a := one_le_pow₀ hD
  have hr : h⁻¹ = freq ^ (1 / 2 : ℝ) := by
    rw [hh, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hf.le, inv_inv]
  have hell' : ell⁻¹ ≤ D ^ a * freq ^ (1 / 2 : ℝ) :=
    hell.trans ((le_mul_iff_one_le_right (by positivity)).2
      (Real.one_le_rpow hfreq (by norm_num)))
  have hh' : h⁻¹ ≤ D ^ a * freq ^ (1 / 2 : ℝ) := by
    rw [hr]
    exact le_mul_of_one_le_left (Real.rpow_nonneg hf.le _) hone
  have hX : 0 ≤ D ^ a * freq ^ (1 / 2 : ℝ) := by positivity
  calc
    ell⁻¹ * A + h⁻¹ * B ≤
        D ^ a * freq ^ (1 / 2 : ℝ) * (K * D ^ c * freq ^ (-5 / 4 : ℝ)) +
        D ^ a * freq ^ (1 / 2 : ℝ) * (K * D ^ c * freq ^ (-5 / 4 : ℝ)) :=
      add_le_add ((mul_le_mul_of_nonneg_right hell' hA₀).trans
        (mul_le_mul_of_nonneg_left hA hX))
        ((mul_le_mul_of_nonneg_right hh' hB₀).trans (mul_le_mul_of_nonneg_left hB hX))
    _ = 2 * K * D ^ (a + c) * freq ^ (-3 / 4 : ℝ) := by
      rw [pow_add,
        show (-3 / 4 : ℝ) = 1 / 2 + (-5 / 4) by norm_num, Real.rpow_add hf]
      ring

/-- The step smallness assumption converts the scaled derivative bound to any
fixed positive budget by choosing the depth-dependent prefactor large enough. -/
theorem child_flow_scaled_gradient_small {D freq C Γ δ G : ℝ} {p b : ℕ}
    (hD : 1 ≤ D) (hfreq : 1 ≤ freq) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hp : p ≤ b) (hΓ : C ≤ δ * Γ)
    (hsmall : Γ * D ^ b * freq ^ (-1 / 12 : ℝ) ≤ 1)
    (hG : G ≤ C * D ^ p * freq ^ (-3 / 4 : ℝ)) :
    G ≤ δ := by
  have hf : 0 ≤ freq := zero_le_one.trans hfreq
  calc
    G ≤ C * D ^ p * freq ^ (-3 / 4 : ℝ) := hG
    _ ≤ C * D ^ b * freq ^ (-1 / 12 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hp) hC)
        (Real.rpow_le_rpow_of_exponent_le hfreq (by norm_num))
        (Real.rpow_nonneg hf _) (by positivity)
    _ ≤ δ * Γ * D ^ b * freq ^ (-1 / 12 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΓ (by positivity)) (by positivity)
    _ = δ * (Γ * D ^ b * freq ^ (-1 / 12 : ℝ)) := by ring
    _ ≤ δ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsmall hδ

/-- The last scalar estimate of Lemma 5.10, including the parent coframe factor.
The same bound applies to the forward and inverse derivatives.

Statement: if `D, freq ≥ 1`, `ℓ⁻¹ ≤ D^a`, `h = freq^{-1/2}`, `k ≤ D freq`,
`0 ≤ B ≤ K D^c freq^{-5/4}`, `max(a,1) + c + 1 ≤ b` and `1 + 2 K ≤ Γ`, then
`D (1 + (ℓ⁻¹ + k h⁻¹) B) ≤ Γ D^b freq^{1/4}`. The left side is the bound for the Jacobian of the
new flow: the factor `D` for the parent, and `1 + (ℓ⁻¹ + |k|/h) B` for the change of label. The
right side is `C_step λ^{1/4}` of (5.53). The proof bounds the slope `ℓ⁻¹ + k h⁻¹` by
`2 D^{max(a,1)} freq^{3/2}`. -/
theorem child_flow_deformation_scale_le {D freq ell h k B K Γ : ℝ} {a c b : ℕ}
    (hD : 1 ≤ D) (hfreq : 1 ≤ freq) (hK : 0 ≤ K) (hB₀ : 0 ≤ B)
    (hell : ell⁻¹ ≤ D ^ a) (hh : h = freq ^ (-1 / 2 : ℝ))
    (hk : k ≤ D * freq) (hB : B ≤ K * D ^ c * freq ^ (-5 / 4 : ℝ))
    (hb : max a 1 + c + 1 ≤ b) (hΓ : 1 + 2 * K ≤ Γ) :
    D * (1 + (ell⁻¹ + k * h⁻¹) * B) ≤ Γ * D ^ b * freq ^ (1 / 4 : ℝ) := by
  have hf : 0 < freq := zero_lt_one.trans_le hfreq
  have hm₁ : a ≤ max a 1 := le_max_left _ _
  have hm₂ : 1 ≤ max a 1 := le_max_right _ _
  have hpow : D ≤ D ^ max a 1 := by
    simpa only [pow_one] using pow_le_pow_right₀ hD hm₂
  have hi : h⁻¹ = freq ^ (1 / 2 : ℝ) := by
    rw [hh, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hf.le, inv_inv]
  have hBase₁ : 1 ≤ freq ^ (3 / 2 : ℝ) := Real.one_le_rpow hfreq (by norm_num)
  have hBase₂ : 1 ≤ freq ^ (1 / 4 : ℝ) := Real.one_le_rpow hfreq (by norm_num)
  -- both parts of the slope are at most `D^{max(a,1)} freq^{3/2}`
  have hlabel : ell⁻¹ ≤ D ^ max a 1 * freq ^ (3 / 2 : ℝ) :=
    (hell.trans (pow_le_pow_right₀ hD hm₁)).trans
      (le_mul_of_one_le_right (by positivity) hBase₁)
  have hphase : k * h⁻¹ ≤ D ^ max a 1 * freq ^ (3 / 2 : ℝ) := by
    rw [hi]
    calc
      k * freq ^ (1 / 2 : ℝ) ≤ (D ^ max a 1 * freq) * freq ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right
          (hk.trans (mul_le_mul_of_nonneg_right hpow hf.le)) (by positivity)
      _ = _ := by
        rw [mul_assoc]
        nth_rw 1 [← Real.rpow_one freq]
        rw [← Real.rpow_add hf]
        norm_num
  have hsum : ell⁻¹ + k * h⁻¹ ≤ 2 * (D ^ max a 1 * freq ^ (3 / 2 : ℝ)) := by
    simpa only [two_mul] using add_le_add hlabel hphase
  -- slope times displacement gradient: `freq^{3/2} freq^{-5/4} = freq^{1/4}`
  have hscaled : (ell⁻¹ + k * h⁻¹) * B ≤
      2 * K * D ^ (max a 1 + c) * freq ^ (1 / 4 : ℝ) := by
    calc
      _ ≤ 2 * (D ^ max a 1 * freq ^ (3 / 2 : ℝ)) *
          (K * D ^ c * freq ^ (-5 / 4 : ℝ)) :=
        (mul_le_mul_of_nonneg_right hsum hB₀).trans
          (mul_le_mul_of_nonneg_left hB (by positivity))
      _ = _ := by
        rw [pow_add,
          show (1 / 4 : ℝ) = 3 / 2 + (-5 / 4) by norm_num, Real.rpow_add hf]
        ring
  have hpow₁ : 1 ≤ D ^ (max a 1 + c) * freq ^ (1 / 4 : ℝ) :=
    (one_le_pow₀ hD).trans (le_mul_of_one_le_right (by positivity) hBase₂)
  calc
    D * (1 + (ell⁻¹ + k * h⁻¹) * B) ≤
        D * ((D ^ (max a 1 + c) * freq ^ (1 / 4 : ℝ)) +
          2 * K * D ^ (max a 1 + c) * freq ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hpow₁ hscaled) (by positivity)
    _ = (1 + 2 * K) * D ^ (max a 1 + c + 1) * freq ^ (1 / 4 : ℝ) := by
      rw [pow_succ]
      ring
    _ ≤ Γ * D ^ b * freq ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hΓ (pow_le_pow_right₀ hD hb) (by positivity)
          ((by positivity : 0 ≤ 1 + 2 * K).trans hΓ)) (by positivity)

/-- The phase primitive costs the inverse label scale on the oscillation.
The factor of the wave number is spent only on the smaller phase mean.

Statement: let `D, freq ≥ 1`, `ℓ > 0`, `K ≥ 0`, `ℓ⁻¹ ≤ D^a`, `h = freq^{-1/2}` and `k ≤ D freq`.
With `osc = K D^p freq^{-5/4}`, `avg = K D^p freq^{-5/2}` and
`B = 10 K D^{max(a,1)+p} freq^{-5/4}`, both `osc + avg ≤ B` and
`(2 + h) (3 ℓ⁻¹ osc) + k avg ≤ B` hold. The first bounds `c` and its scaled gradient, the second
the scaled gradient of `k·c` as given by
`phaseJetBound_scaled_longitudinal_of_slope_divergence`. The proof uses `h ≤ 1` and
`k freq^{-5/2} ≤ D freq^{-3/2} ≤ D freq^{-5/4}`. -/
theorem child_flow_pullback_profile_scales_le
    {D freq ell h k K : ℝ} {a p : ℕ}
    (hD : 1 ≤ D) (hfreq : 1 ≤ freq) (hell : 0 < ell) (hK : 0 ≤ K)
    (hellSize : ell⁻¹ ≤ D ^ a) (hh : h = freq ^ (-1 / 2 : ℝ))
    (hk : k ≤ D * freq) :
    let osc := K * D ^ p * freq ^ (-5 / 4 : ℝ)
    let avg := K * D ^ p * freq ^ (-5 / 2 : ℝ)
    let B := 10 * K * D ^ (max a 1 + p) * freq ^ (-5 / 4 : ℝ)
    osc + avg ≤ B ∧ (2 + h) * (3 * ell⁻¹ * osc) + k * avg ≤ B := by
  dsimp only
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hf := zero_lt_one.trans_le hfreq
  have hhi : h ≤ 1 := by
    rw [hh]
    exact Real.rpow_le_one_of_one_le_of_nonpos hfreq (by norm_num)
  have hOsc : 0 ≤ K * D ^ p * freq ^ (-5 / 4 : ℝ) := by positivity
  have hAvg : 0 ≤ K * D ^ p * freq ^ (-5 / 2 : ℝ) := by positivity
  have hv : K * D ^ p * freq ^ (-5 / 2 : ℝ) ≤ K * D ^ p * freq ^ (-5 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hfreq (by norm_num))
      (by positivity)
  have hpow : D ^ p ≤ D ^ (max a 1 + p) := pow_le_pow_right₀ hD (by omega)
  have hm : K * D ^ p * freq ^ (-5 / 4 : ℝ) ≤
      K * D ^ (max a 1 + p) * freq ^ (-5 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK) (Real.rpow_nonneg hf.le _)
  constructor
  -- the first bound: the mean is smaller than the oscillatory part
  · calc
      _ ≤ 2 * (K * D ^ (max a 1 + p) * freq ^ (-5 / 4 : ℝ)) := by linarith
      _ ≤ _ := by
        have hnonneg : 0 ≤ K * D ^ (max a 1 + p) * freq ^ (-5 / 4 : ℝ) := by positivity
        linarith only [hnonneg]
  -- the second bound: a label derivative on the oscillatory part, the factor `k` on the mean
  · have he : ell⁻¹ ≤ D ^ max a 1 := hellSize.trans
      (pow_le_pow_right₀ hD (le_max_left _ _))
    have hOsc' : (2 + h) * (3 * ell⁻¹ * (K * D ^ p * freq ^ (-5 / 4 : ℝ))) ≤
        9 * (K * D ^ (max a 1 + p) * freq ^ (-5 / 4 : ℝ)) := by
      calc
        _ ≤ 3 * (3 * D ^ max a 1 * (K * D ^ p * freq ^ (-5 / 4 : ℝ))) :=
          mul_le_mul (by linarith)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hOsc)
            (by positivity) (by norm_num)
        _ = _ := by rw [pow_add]; ring
    have hMean : k * (K * D ^ p * freq ^ (-5 / 2 : ℝ)) ≤
        K * D ^ (max a 1 + p) * freq ^ (-5 / 4 : ℝ) := by
      have hd : D ≤ D ^ max a 1 := by
        simpa only [pow_one] using pow_le_pow_right₀ hD (le_max_right a 1)
      calc
        _ ≤ (D ^ max a 1 * freq) * (K * D ^ p * freq ^ (-5 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (hk.trans (mul_le_mul_of_nonneg_right hd hf.le)) hAvg
        _ = K * D ^ (max a 1 + p) * freq ^ (-3 / 2 : ℝ) := by
          rw [pow_add, show (-3 / 2 : ℝ) = 1 + (-5 / 2) by norm_num, Real.rpow_add hf,
            Real.rpow_one]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hfreq (by norm_num)) (by positivity)
    linarith only [hOsc', hMean]

/-- Step smallness also absorbs the loss in the next parent's coframe bound. -/
theorem child_flow_deformation_scale_le_frequency {freq Cstep : ℝ}
    (hfreq : 1 ≤ freq) (hsmall : Cstep * freq ^ (-1 / 12 : ℝ) ≤ 1) :
    Cstep * freq ^ (1 / 4 : ℝ) ≤ freq := by
  have hf : 0 < freq := zero_lt_one.trans_le hfreq
  calc
    Cstep * freq ^ (1 / 4 : ℝ) =
        (Cstep * freq ^ (-1 / 12 : ℝ)) * freq ^ (1 / 3 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hf]
      norm_num
    _ ≤ freq ^ (1 / 3 : ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hsmall
        (Real.rpow_nonneg hf.le (1 / 3 : ℝ))
    _ ≤ freq := by
      nth_rw 2 [← Real.rpow_one freq]
      exact Real.rpow_le_rpow_of_exponent_le hfreq (by norm_num)

private theorem norm_fderiv_prod_le_of_partials
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} {x : E} {s A B : ℝ}
    (hf : DifferentiableAt ℝ f (x, s))
    (hx : ‖fderiv ℝ (fun y => f (y, s)) x‖ ≤ A)
    (hs : ‖deriv (fun u => f (x, u)) s‖ ≤ B) :
    ‖fderiv ℝ f (x, s)‖ ≤ A + B := by
  let D := fderiv ℝ f (x, s)
  have hA : 0 ≤ A := (norm_nonneg _).trans hx
  have hB : 0 ≤ B := (norm_nonneg _).trans hs
  have hleft : HasFDerivAt (fun y => f (y, s)) (D.comp (inl ℝ E ℝ)) x :=
    hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x s)
  have hright : HasDerivAt (fun u => f (x, u)) (D (0, 1)) s :=
    (hf.hasFDerivAt.comp s (hasFDerivAt_prodMk_right x s)).hasDerivAt
  rw [hleft.fderiv] at hx
  rw [hright.deriv] at hs
  apply D.opNorm_le_bound (add_nonneg hA hB)
  intro v
  have hv : v = (v.1, 0) + v.2 • ((0, 1) : E × ℝ) := by
    simp
  calc
    ‖D v‖ ≤ ‖D (v.1, 0)‖ + ‖v.2 • D (0, 1)‖ := by
      conv_lhs => rw [hv, map_add, map_smul]
      exact norm_add_le _ _
    _ ≤ A * ‖v.1‖ + B * ‖v.2‖ := by
      rw [norm_smul, mul_comm B]
      apply add_le_add
      · simpa only [comp_apply, inl_apply] using (D.comp (inl ℝ E ℝ)).le_of_opNorm_le hx v.1
      · exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ ≤ (A + B) * ‖v‖ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hA)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hB)

private theorem norm_fderiv_prod_left_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} {x : E} {s M : ℝ}
    (hf : DifferentiableAt ℝ f (x, s))
    (hD : ‖fderiv ℝ f (x, s)‖ ≤ M) :
    ‖fderiv ℝ (fun y => f (y, s)) x‖ ≤ M := by
  have h : HasFDerivAt (fun y => f (y, s))
      ((fderiv ℝ f (x, s)).comp (inl ℝ E ℝ)) x :=
    hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x s)
  rw [h.fderiv]
  apply opNorm_le_bound _ ((norm_nonneg _).trans hD)
  intro u
  simpa only [comp_apply, inl_apply, Prod.norm_def, norm_zero,
    max_eq_left (norm_nonneg _)] using
    (fderiv ℝ f (x, s)).le_of_opNorm_le hD (inl ℝ E ℝ u)

/-- A periodic phase primitive costs at most twice the bound for the label
derivative. After the phase rescaling, its phase derivative costs the factor
h, because differentiating the primitive recovers its input. -/
theorem phaseJetBound_scaled_phasePrimitive {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : Vec3 → ℝ → E} {ell h M : ℝ} (hh : 0 < h)
    (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hper : ∀ a, Function.Periodic (g a) 1) (hmean : ∀ a, phaseMean (g a) = 0)
    (hprim : Differentiable ℝ (scaledPhaseProfile ell h (fun a => phasePrimitive (g a))))
    (hG : PhaseJetBound 1 M (scaledPhaseProfile ell h g)) :
    PhaseJetBound 1 ((2 + h) * M)
      (scaledPhaseProfile ell h (fun a => phasePrimitive (g a))) := by
  let g₁ (a : Vec3) (s : ℝ) := g (ell • a) s
  let G := scaledPhaseProfile ell h g
  let U := scaledPhaseProfile ell h (fun a => phasePrimitive (g a))
  have hg₁ : ContDiff ℝ ∞ (Function.uncurry g₁) :=
    hg.comp ((contDiff_fst.const_smul ell).prodMk contDiff_snd)
  have hG₀ (p : Vec3 × ℝ) : ‖G p‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_zero] using hG 0 (by decide) p
  have hG₁ (p : Vec3 × ℝ) : ‖fderiv ℝ G p‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_one] using hG 1 le_rfl p
  have hM : 0 ≤ M := (norm_nonneg _).trans (hG₀ (0, 0))
  have hcomp (a : Vec3) (s : ℝ) : G (a, s / h) = g₁ a s := by
    change g (ell • a) (h * (s / h)) = _
    field_simp
    rfl
  have hbase (a : Vec3) (s : ℝ) : ‖g₁ a s‖ ≤ M := hcomp a s ▸ hG₀ (a, s / h)
  have hlabel (a : Vec3) (s : ℝ) : ‖fderiv ℝ (fun b => g₁ b s) a‖ ≤ M := by
    have heq : (fun b => G (b, s / h)) = fun b => g₁ b s := funext fun b => hcomp b s
    rw [← heq]
    exact norm_fderiv_prod_left_le ((hg.comp (labelPhaseScale ell h).contDiff).differentiable
      (by simp) (a, s / h)) (hG₁ (a, s / h))
  have hmean₁ (a : Vec3) : phaseMean (g₁ a) = 0 := hmean (ell • a)
  have hcont (a : Vec3) : Continuous (g₁ a) :=
    hg₁.continuous.comp (continuous_const.prodMk continuous_id)
  intro j hj p
  obtain ⟨a, s⟩ := p
  have hcases : j = 0 ∨ j = 1 := by omega
  rcases hcases with rfl | rfl
  · rw [norm_iteratedFDeriv_zero]
    change ‖phasePrimitive (g₁ a) (h * s)‖ ≤ _
    exact (norm_phasePrimitive_le (hcont a) (hper (ell • a)) (hmean₁ a)
      (fun σ _ => hbase a σ) (h * s)).trans (by nlinarith)
  · rw [norm_iteratedFDeriv_one]
    change ‖fderiv ℝ U (a, s)‖ ≤ _
    have hDx : ‖fderiv ℝ (fun b => U (b, s)) a‖ ≤ 2 * M := by
      let L := ContinuousLinearMap.id ℝ (Vec3 [×1]→L[ℝ] E)
      have hJ (σ : ℝ) : ‖L (mixedPhaseJet g₁ 1 0 a σ)‖ ≤ M := by
        simpa only [L, id_apply, mixedPhaseJet, iteratedDeriv_zero, norm_iteratedFDeriv_one]
          using hlabel a σ
      have hb := (norm_map_mixedPhaseJet_phaseOps_le hg₁ (fun b => hper (ell • b))
        1 0 a (h * s) L hJ).2.2 hmean₁
      simpa only [L, id_apply, mixedPhaseJet, iteratedDeriv_zero, norm_iteratedFDeriv_one,
        U, scaledPhaseProfile, Function.comp_def, Function.uncurry, labelPhaseScale_apply, g₁]
        using hb
    have hDs : ‖deriv (fun u => U (a, u)) s‖ ≤ h * M := by
      have hderiv : HasDerivAt (fun u => U (a, u)) (h • g₁ a (h * s)) s :=
        (hasDerivAt_phasePrimitive (hcont a) (h * s)).scomp s
          (by simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul h)
      rw [hderiv.deriv, norm_smul, Real.norm_of_nonneg hh.le]
      exact mul_le_mul_of_nonneg_left (hbase a (h * s)) hh.le
    exact (norm_fderiv_prod_le_of_partials (hprim (a, s)) hDx hDs).trans_eq (by ring)

private noncomputable def scaledLabelDivergenceMap :
    ((Vec3 × ℝ) →L[ℝ] Vec3) →L[ℝ] ℝ :=
  ∑ i : Fin 3, (EuclideanSpace.proj i).comp
    (ContinuousLinearMap.apply ℝ Vec3 (coordinateDirection i, (0 : ℝ)))

private theorem scaledLabelDivergenceMap_apply (D : (Vec3 × ℝ) →L[ℝ] Vec3) :
    scaledLabelDivergenceMap D = ∑ i : Fin 3, (D (coordinateDirection i, 0)) i := by
  simp only [scaledLabelDivergenceMap, sum_apply, comp_apply, apply_apply]
  rfl

private theorem norm_scaledLabelDivergenceMap_le : ‖scaledLabelDivergenceMap‖ ≤ 3 := by
  apply opNorm_le_bound _ (by norm_num)
  intro D
  rw [scaledLabelDivergenceMap_apply]
  calc
    _ ≤ ∑ i : Fin 3, ‖(D (coordinateDirection i, 0)) i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 3, ‖D‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine (PiLp.norm_apply_le (D (coordinateDirection i, 0)) i).trans ?_
      have hi : ‖(coordinateDirection i, (0 : ℝ))‖ = 1 := by
        simp [coordinateDirection, EuclideanSpace.single, PiLp.norm_single, Prod.norm_def]
      simpa only [hi, mul_one] using D.le_opNorm (coordinateDirection i, 0)
    _ = _ := by simp

/-- A label divergence costs one inverse envelope scale and one derivative of
the scaled profile. The three coordinate traces contribute the factor three. -/
theorem phaseJetBound_scaled_labelDivergence {c : Vec3 → ℝ → Vec3} {ell h M : ℝ}
    (hell : 0 < ell) (hc : ContDiff ℝ ∞ (Function.uncurry c))
    (hC : PhaseJetBound 2 M (scaledPhaseProfile ell h c)) :
    PhaseJetBound 1 (3 * ell⁻¹ * M)
      (scaledPhaseProfile ell h (fun a s => divergence (fun b => c b s) a)) := by
  let C := scaledPhaseProfile ell h c
  let L := ell⁻¹ • scaledLabelDivergenceMap
  have hL : ‖L‖ ≤ 3 * ell⁻¹ := by
    apply opNorm_le_bound _ (by positivity)
    intro D
    change ‖ell⁻¹ • scaledLabelDivergenceMap D‖ ≤ (3 * ell⁻¹) * ‖D‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hell.le), mul_comm 3]
    exact (mul_le_mul_of_nonneg_left
      (scaledLabelDivergenceMap.le_of_opNorm_le norm_scaledLabelDivergenceMap_le D)
      (inv_nonneg.mpr hell.le)).trans_eq (by ring)
  have hCs : ContDiff ℝ ∞ C := hc.comp (labelPhaseScale ell h).contDiff
  have hD (j : ℕ) (hj : j ≤ 1) (p : Vec3 × ℝ) :
      ‖iteratedFDeriv ℝ j (fderiv ℝ C) p‖ ≤ M := by
    rw [norm_iteratedFDeriv_fderiv]
    exact hC (j + 1) (by omega) p
  have heq :
      scaledPhaseProfile ell h (fun a s => divergence (fun b => c b s) a) =
        L ∘ fderiv ℝ C := by
    funext p
    obtain ⟨a, s⟩ := p
    have hCd : HasFDerivAt C (fderiv ℝ C (a, s)) (a, s) :=
      (hCs.differentiable (by simp) (a, s)).hasFDerivAt
    have hleft : HasFDerivAt (fun b => C (b, s))
        ((fderiv ℝ C (a, s)).comp (inl ℝ Vec3 ℝ)) a := by
      have hd := hCd.comp (f := fun b : Vec3 => (b, s)) a (hasFDerivAt_prodMk_left a s)
      exact hd
    have hlabel : ContDiff ℝ ∞ (fun b => c b (h * s)) :=
      hc.comp (contDiff_id.prodMk contDiff_const)
    have hscaled : HasFDerivAt (fun b => C (b, s))
        ((fderiv ℝ (fun b => c b (h * s)) (ell • a)).comp
          (ell • ContinuousLinearMap.id ℝ Vec3)) a :=
      (hlabel.differentiable (by simp) (ell • a)).hasFDerivAt.comp a
        (ell • ContinuousLinearMap.id ℝ Vec3).hasFDerivAt
    have hd := hleft.unique hscaled
    have hei (i : Fin 3) :
        fderiv ℝ C (a, s) (coordinateDirection i, 0) =
          ell • fderiv ℝ (fun b => c b (h * s)) (ell • a) (coordinateDirection i) := by
      simpa only [comp_apply, inl_apply, smul_apply, id_apply, map_smul] using
        congrArg (fun D : Vec3 →L[ℝ] Vec3 => D (coordinateDirection i)) hd
    change (∑ i : Fin 3, (fderiv ℝ (fun b => c b (h * s)) (ell • a)
      (coordinateDirection i)) i) = L (fderiv ℝ C (a, s))
    simp only [L, smul_apply, scaledLabelDivergenceMap_apply, hei, PiLp.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hell.ne', one_mul]
  rw [heq]
  intro j hj p
  have hcases : j = 0 ∨ j = 1 := by omega
  rcases hcases with rfl | rfl
  · rw [norm_iteratedFDeriv_zero]
    refine (L.le_opNorm _).trans (mul_le_mul hL ?_ (norm_nonneg _) (by positivity))
    simpa only [norm_iteratedFDeriv_zero] using hD 0 (by decide) p
  · rw [norm_iteratedFDeriv_one]
    have hdiff := (hCs.fderiv_right (m := 1) (by simp)).differentiable (by simp) p
    rw [(L.hasFDerivAt.comp p hdiff.hasFDerivAt).fderiv]
    refine (L.opNorm_comp_le _).trans (mul_le_mul hL ?_ (norm_nonneg _) (by positivity))
    simpa only [norm_iteratedFDeriv_one] using hD 1 le_rfl p

/-- The combined label–phase divergence removes the large phase covector from
the oscillatory part of the scaled first derivative of the phase velocity.
Only the phase mean pays the full norm of the covector.

Statement: let `ℓ, h > 0`, let `c(a, s)` be smooth and of period one in `s`, and let
`div_a c + k · ∂ₛc = 0` at all `(a, s)`. If in the coordinates `(a/ℓ, s/h)` the derivatives
through order two of the oscillatory part of `c` are at most `M_osc` and the derivatives through
order one of its phase mean are at most `M_mean`, then the derivatives through order one of
`k·c` are at most `(2 + h) (3 ℓ⁻¹ M_osc) + |k| M_mean`. This is the bound for the phase velocity
in Lemma 5.10: the oscillatory part costs one label derivative, and only the mean costs `|k|`.
The proof writes `k·c = k·⟨c⟩ - H` with `H = ∂ₛ⁻¹ div_a c_osc`, bounds the label divergence by
`phaseJetBound_scaled_labelDivergence` and its primitive by
`phaseJetBound_scaled_phasePrimitive`. -/
theorem phaseJetBound_scaled_longitudinal_of_slope_divergence
    {c : Vec3 → ℝ → Vec3} {ell h Mosc Mmean : ℝ} (hell : 0 < ell) (hh : 0 < h)
    (hc : ContDiff ℝ ∞ (Function.uncurry c)) (hper : ∀ a, Function.Periodic (c a) 1)
    (k : Vec3)
    (hdiv : ∀ a s, divergence (fun b => c b s) a + ⟪k, deriv (c a) s⟫_ℝ = 0)
    (hosc : PhaseJetBound 2 Mosc
      (scaledPhaseProfile ell h (fun a => phaseOscillation (c a))))
    (hmean : PhaseJetBound 1 Mmean
      (scaledPhaseProfile ell h (fun a _ => phaseMean (c a)))) :
    PhaseJetBound 1 ((2 + h) * (3 * ell⁻¹ * Mosc) + ‖k‖ * Mmean)
      (scaledPhaseProfile ell h (fun a s => ⟪k, c a s⟫_ℝ)) := by
  let Cosc (a : Vec3) := phaseOscillation (c a)
  let Cm (a : Vec3) (_ : ℝ) := phaseMean (c a)
  let g (a : Vec3) (s : ℝ) := divergence (fun b => Cosc b s) a
  let H (a : Vec3) := phasePrimitive (g a)
  have hCm : ContDiff ℝ ∞ (Function.uncurry Cm) :=
    (contDiff_and_iteratedFDeriv_phaseInterval hc 0 1).1.comp contDiff_fst
  have hCosc : ContDiff ℝ ∞ (Function.uncurry Cosc) := hc.sub hCm
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := by
    let f (p : Vec3 × ℝ) (b : Vec3) := Cosc b p.2
    have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
      hCosc.comp (contDiff_snd.prodMk contDiff_fst.snd)
    have hfD : ContDiff ℝ ∞ (fun p : Vec3 × ℝ => fderiv ℝ (f p) p.1) :=
      hf.fderiv contDiff_fst (by simp)
    change ContDiff ℝ ∞ (fun p : Vec3 × ℝ => divergence (fun b => Cosc b p.2) p.1)
    simpa only [Function.comp_def, f, labelDivergenceMap_fderiv]
      using labelDivergenceMap.contDiff.comp hfD
  have hCper (a : Vec3) : Function.Periodic (Cosc a) 1 :=
    periodic_phaseOscillation (hper a)
  have hgper (a : Vec3) : Function.Periodic (g a) 1 := by
    intro s
    exact congrArg (fun f => divergence f a) (funext fun b => hCper b s)
  -- `H = ∂ₛ⁻¹ div_a c_osc` equals `-k·c_osc`
  have hH (a : Vec3) (s : ℝ) : H a s = -⟪k, Cosc a s⟫_ℝ := by
    have hEq := (phaseOscillation_longitudinal_of_slope_divergence hc hper k a (hdiv a)).2 s
    change ⟪k, Cosc a s⟫_ℝ = -H a s at hEq
    rw [hEq, neg_neg]
  have hgzero (a : Vec3) : phaseMean (g a) = 0 := by
    have hgC : Continuous (g a) := hg.continuous.comp (continuous_const.prodMk continuous_id)
    have hHper : Function.Periodic (H a) 1 := by
      intro s
      simp only [hH, hCper a s]
    exact phaseMean_deriv (hasDerivAt_phasePrimitive hgC) hgC hHper
  have hHs : ContDiff ℝ ∞ (scaledPhaseProfile ell h H) := by
    have hEq : Function.uncurry H = fun p : Vec3 × ℝ => -⟪k, Cosc p.1 p.2⟫_ℝ :=
      funext fun p => hH p.1 p.2
    have hreg : ContDiff ℝ ∞ (Function.uncurry H) := by
      rw [hEq]
      exact ((innerSL ℝ k).contDiff.comp hCosc).neg
    exact hreg.comp (labelPhaseScale ell h).contDiff
  let Mf := scaledPhaseProfile ell h Cm
  let Hf := scaledPhaseProfile ell h H
  let L := innerSL ℝ k
  let G := (2 + h) * (3 * ell⁻¹ * Mosc)
  -- the scaled jets of `H`: a label divergence, then a phase primitive
  have hB : PhaseJetBound 1 G Hf :=
    phaseJetBound_scaled_phasePrimitive hh hg hgper hgzero (hHs.differentiable (by simp))
      (phaseJetBound_scaled_labelDivergence hell hCosc hosc)
  have hMs : ContDiff ℝ ∞ Mf := hCm.comp (labelPhaseScale ell h).contDiff
  have hL : ‖L‖ ≤ ‖k‖ := by rw [show L = innerSL ℝ k from rfl, innerSL_apply_norm]
  -- `k·c = k·⟨c⟩ - H`: the mean pays `|k|`, the oscillatory part does not
  have heq : scaledPhaseProfile ell h (fun a s => ⟪k, c a s⟫_ℝ) =
      fun p => L (Mf p) - Hf p := by
    funext p
    obtain ⟨a, s⟩ := p
    change ⟪k, c (ell • a) (h * s)⟫_ℝ =
      ⟪k, Cm (ell • a) (h * s)⟫_ℝ - H (ell • a) (h * s)
    rw [hH, sub_neg_eq_add]
    simp only [Cm, Cosc, phaseOscillation, inner_sub_right]
    ring
  rw [heq]
  intro j hj p
  have hcases : j = 0 ∨ j = 1 := by omega
  rcases hcases with rfl | rfl
  · rw [norm_iteratedFDeriv_zero]
    have hM := hmean 0 (by decide) p
    have hH := hB 0 (by decide) p
    rw [norm_iteratedFDeriv_zero] at hM hH
    exact (norm_sub_le _ _).trans <| (add_le_add
      ((L.le_opNorm _).trans (mul_le_mul hL hM (norm_nonneg _) (norm_nonneg _))) hH).trans_eq
      (add_comm _ _)
  · rw [norm_iteratedFDeriv_one]
    have hMd : HasFDerivAt Mf (fderiv ℝ Mf p) p :=
      (hMs.differentiable (by simp) p).hasFDerivAt
    have hHd : HasFDerivAt Hf (fderiv ℝ Hf p) p :=
      (hHs.differentiable (by simp) p).hasFDerivAt
    have hderiv : HasFDerivAt (fun p => L (Mf p) - Hf p)
        (L.comp (fderiv ℝ Mf p) - fderiv ℝ Hf p) p :=
      (L.hasFDerivAt.comp p hMd).sub hHd
    rw [hderiv.fderiv]
    have hM := hmean 1 le_rfl p
    have hH := hB 1 le_rfl p
    rw [norm_iteratedFDeriv_one] at hM hH
    exact (norm_sub_le _ _).trans <| (add_le_add
      ((L.opNorm_comp_le _).trans (mul_le_mul hL hM (norm_nonneg _) (norm_nonneg _))) hH).trans_eq
      (add_comm _ _)

section ScaledFlow

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem scaledFlow_pathNorm_le_exp
    {x d : ℝ → E} {l r s t K : ℝ}
    (hx : ∀ u ∈ Icc l r, HasDerivWithinAt x (d u) (Icc l r) u)
    (hd : ∀ u ∈ Icc l r, ‖d u‖ ≤ K * ‖x u‖)
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) :
    ‖x t‖ ≤ ‖x s‖ * Real.exp (K * |t - s|) := by
  rcases le_total s t with hst | hts
  · have hsub : Icc s r ⊆ Icc l r := Icc_subset_Icc_left hs.1
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact norm_le_exp_of_hasDerivWithinAt_Icc_left
      (fun u hu => (hx u (hsub hu)).mono hsub) (fun u hu => hd u (hsub hu)) ⟨hst, ht.2⟩
  · have hmap : MapsTo (fun u : ℝ => -u) (Icc (-s) (-l)) (Icc l r) := by
      intro u hu
      exact ⟨le_neg.mp hu.2, (neg_le.mp hu.1).trans hs.2⟩
    have hrev (u : ℝ) (hu : u ∈ Icc (-s) (-l)) :
        HasDerivWithinAt (fun v => x (-v)) (-d (-u)) (Icc (-s) (-l)) u := by
      simpa only [Function.comp_def, neg_one_smul] using
        (hx (-u) (hmap hu)).scomp u (hasDerivWithinAt_neg u _) hmap
    have hnorm (u : ℝ) (hu : u ∈ Icc (-s) (-l)) :
        ‖-d (-u)‖ ≤ K * ‖x (-u)‖ := by
      simpa only [norm_neg] using hd (-u) (hmap hu)
    rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    have harg : -t - -s = s - t := by ring
    simpa only [neg_neg, harg] using norm_le_exp_of_hasDerivWithinAt_Icc_left hrev hnorm
      (t := -t) ⟨neg_le_neg hts, neg_le_neg ht.1⟩

private theorem scaledFlow_exp_le_two {K w : ℝ}
    (hKw : K * w ≤ 1 / 2) : Real.exp (K * w) ≤ 2 := by
  refine (Real.exp_le_exp.mpr hKw).trans ?_
  exact (Real.exp_le_two_add_div_two_sub (x := 1 / 2) (by norm_num) (by norm_num)).trans
    (by norm_num)

/-- On a slab with small scaled velocity gradient, a two-time flow has
Lipschitz constant at most two for every transition. Its projected
displacement has Lipschitz constant controlled by the Lipschitz bound of the
projected velocity and the elapsed time. The estimates hold backward in time. -/
theorem scaledFlow_lipschitz_and_displacement_le
    {F : ℝ → E → E} {Φ : ℝ → ℝ → E → E} {l r s t : ℝ} {K M : ℝ≥0}
    (π : E →L[ℝ] G)
    (hInit : ∀ u ∈ Icc l r, ∀ z, Φ u u z = z)
    (hTraj : ∀ u ∈ Icc l r, ∀ z v, v ∈ Icc l r →
      HasDerivWithinAt (fun w => Φ u w z) (F v (Φ u v z)) (Icc l r) v)
    (hF : ∀ u ∈ Icc l r, LipschitzWith K (F u))
    (hProj : ∀ u ∈ Icc l r, LipschitzWith M (π ∘ F u))
    (hSmall : (K : ℝ) * (r - l) ≤ 1 / 2)
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) :
    LipschitzWith 2 (Φ s t) ∧
      LipschitzWith (2 * M * Real.toNNReal |t - s|)
        (fun z => π (Φ s t z) - π z) := by
  have hTwo (u : ℝ) (hu : u ∈ Icc l r) (x y : E) :
      ‖Φ s u x - Φ s u y‖ ≤ 2 * ‖x - y‖ := by
    have htime : |u - s| ≤ r - l := abs_le.mpr
      ⟨by linarith [hs.2, hu.1], by linarith [hs.1, hu.2]⟩
    have hExp : Real.exp ((K : ℝ) * |u - s|) ≤ 2 :=
      scaledFlow_exp_le_two ((mul_le_mul_of_nonneg_left htime K.coe_nonneg).trans hSmall)
    have h := scaledFlow_pathNorm_le_exp
      (fun v hv => (hTraj s hs x v hv).sub (hTraj s hs y v hv))
      (fun v hv => by simpa only [dist_eq_norm, Pi.sub_apply] using
        (hF v hv).dist_le_mul (Φ s v x) (Φ s v y)) hs hu
    simpa only [Pi.sub_apply, hInit s hs x, hInit s hs y, mul_comm ‖x - y‖ (2 : ℝ)] using
      h.trans (mul_le_mul_of_nonneg_left hExp (norm_nonneg (Φ s s x - Φ s s y)))
  constructor
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa only [dist_eq_norm, NNReal.coe_ofNat] using hTwo t ht x y
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    let d (v : ℝ) := π (Φ s v x) - π (Φ s v y)
    let d' (v : ℝ) := π (F v (Φ s v x)) - π (F v (Φ s v y))
    have hDeriv (v : ℝ) (hv : v ∈ Icc l r) : HasDerivWithinAt d (d' v) (Icc l r) v :=
      (π.hasFDerivAt.comp_hasDerivWithinAt v (hTraj s hs x v hv)).sub
        (π.hasFDerivAt.comp_hasDerivWithinAt v (hTraj s hs y v hv))
    have hRate (v : ℝ) (hv : v ∈ Icc l r) : ‖d' v‖ ≤ 2 * (M : ℝ) * ‖x - y‖ := by
      have hProjDiff : ‖d' v‖ ≤ (M : ℝ) * ‖Φ s v x - Φ s v y‖ := by
        simpa only [d', Function.comp_apply, dist_eq_norm] using
          (hProj v hv).dist_le_mul (Φ s v x) (Φ s v y)
      exact hProjDiff.trans ((mul_le_mul_of_nonneg_left (hTwo v hv x y) M.coe_nonneg).trans_eq
        (by ring))
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hDeriv hRate
      (convex_Icc l r) hs ht
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat,
      Real.coe_toNNReal _ (abs_nonneg _)]
    have heq : π (Φ s t x) - π x - (π (Φ s t y) - π y) = d t - d s := by
      simp only [d, hInit s hs]
      abel
    rw [heq]
    exact h.trans_eq (by rw [Real.norm_eq_abs]; ring)

/-- Any two-time trajectory family for a uniformly Lipschitz field satisfies
the restart identity. Reversing a transition yields its inverse. -/
theorem scaledFlow_restart
    {F : ℝ → E → E} {Φ : ℝ → ℝ → E → E} {l r s t u : ℝ} {K : ℝ≥0}
    (hInit : ∀ v ∈ Icc l r, ∀ z, Φ v v z = z)
    (hTraj : ∀ v ∈ Icc l r, ∀ z w, w ∈ Icc l r →
      HasDerivWithinAt (fun q => Φ v q z) (F w (Φ v w z)) (Icc l r) w)
    (hF : ∀ v ∈ Icc l r, LipschitzWith K (F v))
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (hu : u ∈ Icc l r) (z : E) :
    Φ t u (Φ s t z) = Φ s u z := by
  have h := scaledFlow_pathNorm_le_exp
    (fun v hv => (hTraj t ht (Φ s t z) v hv).sub (hTraj s hs z v hv))
    (fun v hv => by simpa only [dist_eq_norm, Pi.sub_apply] using
      (hF v hv).dist_le_mul (Φ t v (Φ s t z)) (Φ s v z)) ht hu
  have hzero : ‖Φ t u (Φ s t z) - Φ s u z‖ ≤ 0 := by
    simpa only [Pi.sub_apply, hInit t ht, sub_self, norm_zero, zero_mul] using h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

/-- The scaled derivative and projected displacement estimates follow from
the uniform spatial gradient bounds via the mean value inequality. -/
theorem scaledFlow_fderiv_and_displacement_le
    {F : ℝ → E → E} {Φ : ℝ → ℝ → E → E} {l r s t : ℝ} {K M : ℝ≥0}
    (π : E →L[ℝ] G)
    (hInit : ∀ u ∈ Icc l r, ∀ z, Φ u u z = z)
    (hTraj : ∀ u ∈ Icc l r, ∀ z v, v ∈ Icc l r →
      HasDerivWithinAt (fun w => Φ u w z) (F v (Φ u v z)) (Icc l r) v)
    (hF : ∀ u ∈ Icc l r, Differentiable ℝ (F u))
    (hGrad : ∀ u ∈ Icc l r, ∀ z, ‖fderiv ℝ (F u) z‖ ≤ K)
    (hProj : ∀ u ∈ Icc l r, ∀ z, ‖fderiv ℝ (π ∘ F u) z‖ ≤ M)
    (hSmall : (K : ℝ) * (r - l) ≤ 1 / 2)
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (z : E) :
    ‖fderiv ℝ (Φ s t) z‖ ≤ 2 ∧
      ‖fderiv ℝ (fun y => π (Φ s t y) - π y) z‖ ≤ 2 * M * |t - s| := by
  have hFLip (u : ℝ) (hu : u ∈ Icc l r) : LipschitzWith K (F u) :=
    lipschitzWith_of_nnNorm_fderiv_le (hF u hu) (fun y => by exact_mod_cast hGrad u hu y)
  have hProjLip (u : ℝ) (hu : u ∈ Icc l r) : LipschitzWith M (π ∘ F u) :=
    lipschitzWith_of_nnNorm_fderiv_le (π.differentiable.comp (hF u hu))
      (fun y => by exact_mod_cast hProj u hu y)
  obtain ⟨hL, hD⟩ := scaledFlow_lipschitz_and_displacement_le π hInit hTraj hFLip hProjLip
    hSmall hs ht
  exact ⟨by simpa only [NNReal.coe_ofNat] using norm_fderiv_le_of_lipschitz ℝ hL (x₀ := z),
    by simpa only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (abs_nonneg _)]
      using norm_fderiv_le_of_lipschitz ℝ hD (x₀ := z)⟩

/-- A bounded field that is continuous in time and space and uniformly
Lipschitz in space has a two-time flow on the full slab. -/
theorem exists_scaledFlow_on_Icc [CompleteSpace E]
    {F : ℝ → E → E} {l r : ℝ} {C K : ℝ≥0}
    (hF : ContinuousOn (Function.uncurry F) (Icc l r ×ˢ (univ : Set E)))
    (hBound : ∀ t ∈ Icc l r, ∀ z, ‖F t z‖ ≤ C)
    (hLip : ∀ t ∈ Icc l r, LipschitzWith K (F t)) :
    ∃ Φ : ℝ → ℝ → E → E, (∀ s ∈ Icc l r, ∀ z, Φ s s z = z) ∧
      (∀ s ∈ Icc l r, ∀ z t, t ∈ Icc l r →
        HasDerivWithinAt (fun u => Φ s u z) (F t (Φ s t z)) (Icc l r) t) := by
  classical
  have hPaths (s : ℝ) (z : E) : ∃ x : ℝ → E, s ∈ Icc l r →
      x s = z ∧ ∀ t ∈ Icc l r, HasDerivWithinAt x (F t (x t)) (Icc l r) t := by
    by_cases hs : s ∈ Icc l r
    · let D : ℝ≥0 := ⟨r - l, sub_nonneg.mpr (hs.1.trans hs.2)⟩
      have hPicard : IsPicardLindelof F (⟨s, hs⟩ : Icc l r) z (C * D) 0 C K := by
        constructor
        · exact fun t ht => (hLip t ht).lipschitzOnWith
        · intro x _
          exact hF.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun t ht => ⟨ht, mem_univ x⟩)
        · exact fun t ht x _ => hBound t ht x
        · change (C : ℝ) * max (r - s) (s - l) ≤ (C : ℝ) * (r - l) - 0
          rw [sub_zero]
          exact mul_le_mul_of_nonneg_left
            (max_le (sub_le_sub_left hs.1 r) (sub_le_sub_right hs.2 l)) C.coe_nonneg
      obtain ⟨x, hx, hxDeriv⟩ := hPicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      exact ⟨x, fun _ => ⟨hx, hxDeriv⟩⟩
    · exact ⟨fun _ => z, fun h => (hs h).elim⟩
  choose x hx using hPaths
  exact ⟨fun s t z => x s z t, fun s hs z => (hx s z hs).1, fun s hs z => (hx s z hs).2⟩

/-- A smooth finite-dimensional scaled field has differentiable transitions
in either time direction. -/
theorem scaledFlow_differentiable_transition [FiniteDimensional ℝ E]
    {F : ℝ → E → E} {Φ : ℝ → ℝ → E → E} {l r s t : ℝ} {K : ℝ≥0}
    (hInit : ∀ v ∈ Icc l r, ∀ z, Φ v v z = z)
    (hTraj : ∀ v ∈ Icc l r, ∀ z u, u ∈ Icc l r →
      HasDerivWithinAt (fun w => Φ v w z) (F u (Φ v u z)) (Icc l r) u)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Icc l r ×ˢ (univ : Set E)))
    (hLip : ∀ v ∈ Icc l r, LipschitzWith K (F v))
    (hSmall : (K : ℝ) * (r - l) ≤ 1 / 2)
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) : Differentiable ℝ (Φ s t) := by
  let θ (v : ℝ) : ℝ := s + (t - s) * v
  have hθ (v : ℝ) : HasDerivAt θ (t - s) v := by
    simpa only [θ, id_eq, mul_one] using ((hasDerivAt_id v).const_mul (t - s)).const_add s
  have hMaps : MapsTo θ (Icc 0 1) (Icc l r) := by
    intro u hu
    rw [show θ u = (1 - u) • s + u • t by dsimp only [θ, smul_eq_mul]; ring]
    exact convex_Icc l r hs ht (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  let f (v : ℝ) (z : E) := (t - s) • F (θ v) z
  have hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 1 ×ˢ (univ : Set E)) := by
    have hθsmooth : ContDiff ℝ ∞ θ := by
      unfold θ
      fun_prop
    have hθpair : ContDiff ℝ ∞ (fun q : ℝ × E => (θ q.1, q.2)) :=
      (hθsmooth.comp contDiff_fst).prodMk contDiff_snd
    exact (hF.comp hθpair.contDiffOn
      (fun q (hq : q ∈ Icc 0 1 ×ˢ (univ : Set E)) => ⟨hMaps hq.1, mem_univ q.2⟩)).const_smul _
  let Y (v : ℝ) := Φ s (θ v)
  have hYt (p : E) (v : ℝ) (hv : v ∈ Icc 0 1) :
      HasDerivWithinAt (fun w => Y w p) (f v (Y v p)) (Icc 0 1) v :=
    (hTraj s hs p (θ v) (hMaps hv)).scomp v (hθ v).hasDerivWithinAt hMaps
  have hYc : ContinuousOn (Function.uncurry Y) (Icc 0 1 ×ˢ (univ : Set E)) := by
    refine continuousOn_prod_of_continuousOn_lipschitzOnWith' _ 2 (fun v hv => ?_)
      (fun p _ => HasDerivWithinAt.continuousOn (hYt p))
    have hLipV := (scaledFlow_lipschitz_and_displacement_le (0 : E →L[ℝ] E)
      hInit hTraj hLip (M := 0) (fun u hu => by simp) hSmall hs (hMaps hv)).1
    exact hLipV.lipschitzOnWith
  have hY₀ : ContDiff ℝ ∞ (Y 0) := by
    have heq : Y 0 = id := by
      funext z
      simp [Y, θ, hInit s hs]
    rw [heq]
    exact contDiff_id
  have hY₁ : Y 1 = Φ s t := by simp [Y, θ]
  rw [← hY₁]
  exact (trajectoryFamily_spatialDerivative (T := 1) (by norm_num) hf hYc hYt hY₀).1 1
    ⟨by norm_num, le_rfl⟩

/-- A bounded smooth scaled field with a small scaled gradient has an actual
two-time flow, and its projected displacement satisfies the derivative bound
for both the forward and reverse transitions.

Statement: let `F(t, z)` be smooth on `[l, r] × E` with `E` of finite dimension, `|F| ≤ C`,
`|∇F| ≤ K`, `|∇(π∘F)| ≤ M` for a continuous linear map `π`, and `K (r - l) ≤ 1/2`. Then there is
`Φ` with `Φ(s, s) = id`, `∂ₜΦ(s, t) z = F(t, Φ(s, t) z)` on `[l, r]`,
`Φ(t, u) ∘ Φ(s, t) = Φ(s, u)`, each `Φ(s, t)` differentiable, `|DΦ(s, t)| ≤ 2` and
`|D(π∘Φ(s, t) - π)| ≤ 2 M |t - s|`, for all `s, t, u ∈ [l, r]` in either order. In Lemma 5.10 `F`
is the lifted field and `π` the label component. The proof collects the existence of the flow,
the restart identity, the differentiability of the transitions and the two bounds, which are
proved separately above. -/
theorem exists_scaledFlow_with_deformation_bounds [FiniteDimensional ℝ E]
    {F : ℝ → E → E} {l r : ℝ} {C K M : ℝ≥0} (π : E →L[ℝ] G)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Icc l r ×ˢ (univ : Set E)))
    (hBound : ∀ t ∈ Icc l r, ∀ z, ‖F t z‖ ≤ C)
    (hGrad : ∀ t ∈ Icc l r, ∀ z, ‖fderiv ℝ (F t) z‖ ≤ K)
    (hProj : ∀ t ∈ Icc l r, ∀ z, ‖fderiv ℝ (π ∘ F t) z‖ ≤ M)
    (hSmall : (K : ℝ) * (r - l) ≤ 1 / 2) :
    ∃ Φ : ℝ → ℝ → E → E, (∀ s ∈ Icc l r, ∀ z, Φ s s z = z) ∧
      (∀ s ∈ Icc l r, ∀ z t, t ∈ Icc l r →
        HasDerivWithinAt (fun u => Φ s u z) (F t (Φ s t z)) (Icc l r) t) ∧
      (∀ s ∈ Icc l r, ∀ t ∈ Icc l r, ∀ u ∈ Icc l r, ∀ z,
        Φ t u (Φ s t z) = Φ s u z) ∧
      (∀ s ∈ Icc l r, ∀ t ∈ Icc l r, Differentiable ℝ (Φ s t)) ∧
      ∀ s ∈ Icc l r, ∀ t ∈ Icc l r, ∀ z,
        ‖fderiv ℝ (Φ s t) z‖ ≤ 2 ∧
          ‖fderiv ℝ (fun y => π (Φ s t y) - π y) z‖ ≤ 2 * M * |t - s| := by
  have hDiff (t : ℝ) (ht : t ∈ Icc l r) : Differentiable ℝ (F t) := by
    have hSlice : ContDiffOn ℝ ∞ (F t) (univ : Set E) :=
      hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => ⟨ht, hz⟩)
    exact differentiableOn_univ.mp (hSlice.differentiableOn (by simp))
  have hLip (t : ℝ) (ht : t ∈ Icc l r) : LipschitzWith K (F t) :=
    lipschitzWith_of_nnNorm_fderiv_le (hDiff t ht) (fun z => by exact_mod_cast hGrad t ht z)
  obtain ⟨Φ, hInit, hTraj⟩ := exists_scaledFlow_on_Icc hF.continuousOn hBound hLip
  exact ⟨Φ, hInit, hTraj,
    fun s hs t ht u hu z => scaledFlow_restart hInit hTraj hLip hs ht hu z,
    fun s hs t ht => scaledFlow_differentiable_transition hInit hTraj hF hLip hSmall hs ht,
    fun s hs t ht z =>
      scaledFlow_fderiv_and_displacement_le π hInit hTraj hDiff hGrad hProj hSmall hs ht z⟩

end ScaledFlow

end TorusEuler
