/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyConcreteCompletion.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Flow.WaveDivergence
public import Euler.Torus.Hierarchy.PeriodicProfiles
public import Euler.Torus.Hierarchy.PhaseProfileEstimates
public import Euler.Torus.Limit.TerminalIntegrals
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The divergence correction `C[V]` on the profiles of the expansion

Each oscillation `V`, perpendicular to the wave vector `κ`, gets a divergence correction
`C[V] = d × Q[V]`, the slow curl of `Q[V] = -∂ₛ⁻¹ (κ × V) / |κ|²`. We define both on smooth
profiles, and `TorusEuler.HierarchySmoothProfile.profileCompletion_slowFastDivergence` shows that
`d·(V + C[V]) + κ · ∂ₛ(V + C[V]) = 0` when the coframe and `κ` come from a chart of class `C²`.
`Euler.Torus.Hierarchy.PhysicalGraph` uses it to show that `V + C[V]` has total divergence zero as a
profile, and `Euler.Torus.Hierarchy.TwistedSourceCancellation` uses the companion identity
`∂ₛ(κ·C[V]) = -d·V`.

## Motivation

How is each oscillation of the expansion made divergence free? For a profile `V` that is
perpendicular to the wave vector `κ` and has zero phase mean, Section 3.1 of the paper sets
`Q[V] = -∂ₛ⁻¹ (κ × V) / |κ|²` and `C[V] = d × Q[V]`, equation (3.5): the normalized phase
potential and its slow curl. This module defines both as maps on the smooth profile spaces of the
finite expansion and proves the two identities (3.6): `V + C[V]` has total divergence zero, and
`∂ₛ(κ·C[V]) = -d·V`. The first gives `d̃·W = 0` in Proposition 5.4, so that the velocity of every
stage of the construction of Theorem 1.1 is divergence free. The second is the input of the
integration by parts (5.42), which removes the fast derivative from the source of the mean
equation.

## The idea

Fix a time, and let `A` be the inverse label map, with Jacobian `G = DA` and with
`κ = (DA)ᵀ k`. Read on the phase graph, `x ↦ Q(A x, φ(x))` with `∇φ = κ` is an ordinary vector
field. By the chain rule its curl has a fast part `κ × ∂ₛQ`, which equals `V` by the choice of
the potential and `V ⟂ κ`, and a slow part, the curl of the label derivative composed with `G`,
which is `C[V]`. The divergence of a curl vanishes. Written with the chain rule again, this is the
label divergence of `V + C[V]` plus `κ · ∂ₛ(V + C[V])`. To have the identity at every phase, and
not only on the graph, the phase function is shifted by a constant so that the graph passes
through the given phase at the given point.

The slow curl alone has label divergence zero, by the same argument at a fixed phase. Subtracting
the two identities and using `κ · ∂ₛV = 0` gives the phase derivative of `κ·C[V]`. The phase mean
of `C[V]` vanishes: the potential has zero mean, and the label derivative commutes with the phase
average when `G` does not depend on the phase. On profiles of period one the completion is made
a total map by subtracting the phase mean of its input first. On inputs of zero mean it is the
completion of the paper.

## Main results

* **definition** `TorusEuler.HierarchySmoothProfile.profileWavePotential`: the potential `Q[V]`
  of (3.5) as a smooth profile, for a wave vector profile that does not vanish at phase zero.
* **definition** `TorusEuler.HierarchySmoothProfile.profileCompletion`: the divergence correction
  `C[V] = d × Q[V]`, the slow curl `TorusEuler.HierarchySmoothProfile.profileSlowCurl` of the
  potential.
* **definition** `TorusEuler.HierarchyPeriodicProfile.complete`: the completion on profiles of
  period one in the phase, applied to the input minus its phase mean.
* **lemma** `TorusEuler.HierarchySmoothProfile.profileCompletion_slowFastDivergence`: at a time of
  the slab, for a chart `A` of class `C²` with `G = DA` and `κ = (DA)ᵀ k` along `A`, and `V ⟂ κ`:
  `d·(V + C[V]) + κ · ∂ₛ(V + C[V]) = 0` at every label `A x` and every phase.
* **lemma** `TorusEuler.HierarchySmoothProfile.profileCompletion_longitudinal_derivative`: under
  the same hypotheses, `∂ₛ(κ·C[V]) = -d·V`.
* **lemma** `TorusEuler.HierarchySmoothProfile.profilePhaseAverage_completion`: if `G` does not
  depend on the phase, the phase mean of `C[V]` is zero, for every smooth profile `V`.
* **lemma** `TorusEuler.HierarchyPeriodicProfile.average_complete`: the same for `complete`, in
  the form that the solvers of the expansion ask for.
* **lemma** `TorusEuler.fderiv_phaseMean_eq_phaseMean_fderiv`: for a smooth `f(a, s)`, the label
  derivative of the phase mean is the phase mean of the label derivative.

## Relations

The potential at fixed time and label, `TorusEuler.wavePotential`, and its fast curl
`TorusEuler.wavePotential_fast_curl` come from `Euler.Torus.Phase.WaveCompletion`;
`TorusEuler.divergence_curl` comes from `Euler.Torus.Flow.WaveDivergence`. The profile spaces
and the phase average are those of `Euler.Torus.Hierarchy.SmoothProfiles`,
`Euler.Torus.Hierarchy.ConcreteOperators` and `Euler.Torus.Hierarchy.PeriodicProfiles`.
`profileCompletion_slowFastDivergence` is `TorusEuler.slowFastDivergence_curlCompletedProfile`
for profiles, and `profileCompletion_longitudinal_derivative` is a corollary of it and of
`TorusEuler.HierarchySmoothProfile.profileSlowCurl_labelDivergence_zero`.

`Euler.Torus.Hierarchy.TwistedCompletion` shows that `complete` preserves the invariance under
the lattice shifts and the parity. `Euler.Torus.Hierarchy.PhysicalSolvers` uses it as the
completion of the solvers. `Euler.Torus.Hierarchy.PhysicalGraph` reads
`profileCompletion_slowFastDivergence` as the solenoidality of the Eulerian velocity, and
`Euler.Torus.Hierarchy.TwistedSourceCancellation` uses
`profileCompletion_longitudinal_derivative` for (5.42).

## What stays open

The identities are stated at a fixed time for a chart `A` with `G = DA` and `κ = (DA)ᵀ k` on its
image. These two relations are hypotheses here; the geometry of the parent supplies them
(`Euler.Torus.Hierarchy.ParentGeometry`). No bound for `C[V]` is proved in this module: the
estimate (5.31) of Lemma 5.5 is in the modules on the relay bounds. The second identity is proved
as a formula for the phase derivative of `κ·C[V]`; the primitive form of (3.6) follows from it
with the zero mean.
-/

@[expose] public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace TorusEuler

section PhaseMeanDerivative

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Label Fréchet differentiation commutes with phase averaging at fixed time.

Statement: for `f(a, s)` smooth in both variables, with `a` in a proper real normed space and
values in a Banach space, the derivative at `a` of `a ↦ ∫₀¹ f(a, s) ds` is `∫₀¹ D_a f(a, s) ds`.
It is used to show that the divergence correction has zero phase mean and, in later modules, to
move label derivatives through the phase average of a source. The proof is the case of order one
of `iteratedFDeriv_phaseMean`. -/
theorem fderiv_phaseMean_eq_phaseMean_fderiv {f : P → ℝ → E}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (a : P) :
    fderiv ℝ (fun y => phaseMean (f y)) a =
      phaseMean (fun s => fderiv ℝ (fun y => f y s) a) := by
  let C := continuousMultilinearCurryFin1 ℝ P E
  have h (g : P → E) : C (iteratedFDeriv ℝ 1 g a) = fderiv ℝ g a := by
    ext v
    simp [C]
  let D (s : ℝ) := iteratedFDeriv ℝ 1 (fun y => f y s) a
  have hcomm := LinearIsometry.intervalIntegral_comp_comm (𝕜 := ℝ) (μ := volume)
    (a := 0) (b := 1) (E := P [×1]→L[ℝ] E) (F := P →L[ℝ] E) C.toLinearIsometry D
  change phaseMean (fun s => C (D s)) = C (phaseMean D) at hcomm
  calc
    _ = C (iteratedFDeriv ℝ 1 (fun y => phaseMean (f y)) a) := (h _).symm
    _ = C (phaseMean D) := congrArg C (iteratedFDeriv_phaseMean hf 1 a)
    _ = phaseMean (fun s => C (D s)) := hcomm.symm
    _ = _ := congrArg phaseMean (funext fun s => h (fun y => f y s))

end PhaseMeanDerivative

private theorem hasFDerivAt_composedLabelPhase {f : Vec3 → ℝ → Vec3}
    {A : Vec3 → Vec3} {φ : Vec3 → ℝ} {x : Vec3} {J : Vec3 →L[ℝ] Vec3} {κ : Vec3}
    (hA : HasFDerivAt A J x) (hφ : HasFDerivAt φ (innerSL ℝ κ) x)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (A x, φ x)) :
    HasFDerivAt (fun y => f (A y) (φ y))
      ((fderiv ℝ (fun a => f a (φ x)) (A x)).comp J +
        (innerSL ℝ κ).smulRight (deriv (f (A x)) (φ x))) x := by
  have h := (hasFDerivAt_profile_partials hf).comp x (hA.prodMk hφ)
  refine h.congr_fderiv ?_
  ext v i
  simp

private theorem divergence_composedLabelPhase {f : Vec3 → ℝ → Vec3}
    {A : Vec3 → Vec3} {φ : Vec3 → ℝ} {x : Vec3} {J : Vec3 →L[ℝ] Vec3} {κ : Vec3}
    (hA : HasFDerivAt A J x) (hφ : HasFDerivAt φ (innerSL ℝ κ) x)
    (hf : DifferentiableAt ℝ (Function.uncurry f) (A x, φ x)) :
    divergence (fun y => f (A y) (φ y)) x =
      (∑ i : Fin 3, (fderiv ℝ (fun a => f a (φ x)) (A x) (J (EuclideanSpace.single i 1))) i) +
        ⟪κ, deriv (f (A x)) (φ x)⟫_ℝ := by
  rw [divergence, (hasFDerivAt_composedLabelPhase hA hφ hf).fderiv]
  simp only [add_apply, PiLp.add_apply, comp_apply, smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, one_mul, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, starRingEnd_apply, star_trivial,
    dotProduct, mul_comm]

/-- A curl completion has zero slow plus fast divergence at every label-phase
point. Shift the Eulerian phase graph to pass through the prescribed phase. -/
theorem slowFastDivergence_curlCompletedProfile {A : Vec3 → Vec3} {ψ : Vec3 → ℝ}
    {κ : Vec3 → Vec3} {Q V W : Vec3 → ℝ → Vec3}
    (hA : ContDiff ℝ 2 A) (hψ : ContDiff ℝ 2 ψ)
    (hκ : ∀ y, HasFDerivAt ψ (innerSL ℝ (κ y)) y)
    (hQ : ContDiff ℝ 2 (Function.uncurry Q))
    (hW : Differentiable ℝ (Function.uncurry W))
    (hV : ∀ y r, cross3 (κ y) (deriv (Q (A y)) r) = V (A y) r)
    (hC : ∀ y r, W (A y) r = V (A y) r + curlOfDerivative
      ((fderiv ℝ (fun a => Q a r) (A y)).comp (fderiv ℝ A y)))
    (x : Vec3) (s : ℝ) :
    (∑ i : Fin 3, (fderiv ℝ (fun a => W a s) (A x) (fderiv ℝ A x (EuclideanSpace.single i 1))) i) +
      ⟪κ x, deriv (W (A x)) s⟫_ℝ = 0 := by
  let φ (y : Vec3) := ψ y - ψ x + s
  have hφ : ContDiff ℝ 2 φ := (hψ.sub contDiff_const).add contDiff_const
  have hφD (y : Vec3) : HasFDerivAt φ (innerSL ℝ (κ y)) y :=
    ((hκ y).sub_const _).add_const _
  have hφx : φ x = s := by simp [φ]
  have hAD (y : Vec3) : HasFDerivAt A (fderiv ℝ A y) y :=
    (hA.differentiable (by simp) y).hasFDerivAt
  have hcurl (y : Vec3) : curl (fun z => Q (A z) (φ z)) y = W (A y) (φ y) := by
    have hrank : curlOfDerivative ((innerSL ℝ (κ y)).smulRight (deriv (Q (A y)) (φ y))) =
        cross3 (κ y) (deriv (Q (A y)) (φ y)) := coordinateCurl_rankOne _ _
    rw [curl, (hasFDerivAt_composedLabelPhase (hAD y) (hφD y)
      (hQ.differentiable (by simp) (A y, φ y))).fderiv,
      curlOfDerivative_add, hrank, hV, add_comm, ← hC]
  have hQeval : ContDiff ℝ 2 (fun y => Q (A y) (φ y)) := hQ.comp (hA.prodMk hφ)
  have hzero := divergence_curl (x := x) hQeval.contDiffAt
  rw [funext hcurl, divergence_composedLabelPhase (hAD x) (hφD x) (hW (A x, φ x)), hφx] at hzero
  exact hzero

namespace HierarchySmoothProfile

noncomputable section

variable {T : ℝ}

local notation "VP" => HierarchySmoothProfile T Vec3
local notation "VPmap" => HierarchySmoothProfile T (Vec3 →L[ℝ] Vec3)

/-- At a time of the slab, a smooth profile is a smooth function of the label and the phase. -/
theorem contDiff_labelPhase_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : HierarchySmoothProfile T E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (fun x : Vec3 × ℝ => V.val (t, x)) :=
  contDiffOn_univ.mp ((smooth V).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ _ => ⟨ht, mem_univ _⟩))

/-- At a time of the slab and a fixed label, a smooth profile is continuous in the phase. -/
theorem continuous_phase_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : HierarchySmoothProfile T E) {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) :
    Continuous (fun s => V.val (t, a, s)) :=
  (contDiff_labelPhase_slice V ht).continuous.comp (continuous_const.prodMk continuous_id)

private theorem contDiffOn_cross3_profile
    {a b : HierarchyProfilePoint → Vec3}
    (ha : ContDiffOn ℝ ∞ a (hierarchyProfileSlab T))
    (hb : ContDiffOn ℝ ∞ b (hierarchyProfileSlab T)) :
    ContDiffOn ℝ ∞ (fun x => cross3 (a x) (b x)) (hierarchyProfileSlab T) := by
  have ha' (i : Fin 3) := (contDiff_piLp_apply (i := i) 2).comp_contDiffOn ha
  have hb' (i : Fin 3) := (contDiff_piLp_apply (i := i) 2).comp_contDiffOn hb
  apply contDiffOn_piLp' 2
  intro i
  fin_cases i
  · change ContDiffOn ℝ ∞ (fun x => a x 1 * b x 2 - a x 2 * b x 1) _
    exact ((ha' 1).mul (hb' 2)).sub ((ha' 2).mul (hb' 1))
  · change ContDiffOn ℝ ∞ (fun x => a x 2 * b x 0 - a x 0 * b x 2) _
    exact ((ha' 2).mul (hb' 0)).sub ((ha' 0).mul (hb' 2))
  · change ContDiffOn ℝ ∞ (fun x => a x 0 * b x 1 - a x 1 * b x 0) _
    exact ((ha' 0).mul (hb' 1)).sub ((ha' 1).mul (hb' 0))

set_option maxHeartbeats 750000 in
/-- The potential `Q[V]`, formed at each time and label from the wave vector at phase zero and the
phase slice of `V`, is smooth on the slab when the wave vector does not vanish. -/
theorem contDiffOn_wavePotential_profile (hT : 0 < T) (κ V : VP)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val (t, a, 0) ≠ 0) :
    ContDiffOn ℝ ∞ (fun x : HierarchyProfilePoint =>
      wavePotential (κ.val (x.1, x.2.1, 0)) (fun s => V.val (x.1, x.2.1, s)) x.2.2)
      (hierarchyProfileSlab T) := by
  let S : Set (ℝ × Vec3) := Icc 0 T ×ˢ univ
  let K (x : HierarchyProfilePoint) := κ.val (x.1, x.2.1, 0)
  let I (x : HierarchyProfilePoint) := (-(‖K x‖ ^ 2)⁻¹) • cross3 (K x) (V.val x)
  have hK : ContDiffOn ℝ ∞ K (hierarchyProfileSlab T) :=
    (smooth κ).comp (contDiffOn_fst.prodMk (contDiffOn_snd.fst.prodMk contDiffOn_const))
      (fun _ hx => ⟨hx.1, mem_univ _⟩)
  have hKsq : ContDiffOn ℝ ∞ (fun x => ‖K x‖ ^ 2) (hierarchyProfileSlab T) :=
    hK.norm_sq ℝ
  have hKn (x : HierarchyProfilePoint) (hx : x ∈ hierarchyProfileSlab T) : ‖K x‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (hκ x.1 hx.1 x.2.1))
  have hi : ContDiffOn ℝ ∞ I (hierarchyProfileSlab T) :=
    (hKsq.inv hKn).neg.smul (contDiffOn_cross3_profile hK (smooth V))
  let F (p : ℝ × Vec3) (s : ℝ) := I (p.1, p.2, s)
  have hF : ContDiffOn ℝ ∞ (Function.uncurry F) (S ×ˢ (univ : Set ℝ)) :=
    hi.comp (contDiffOn_fst.fst.prodMk (contDiffOn_fst.snd.prodMk contDiffOn_snd))
      (fun z hz => ⟨hz.1.1, mem_univ _⟩)
  have hP : ContDiffOn ℝ ∞ (Function.uncurry (fun p => phasePrimitive (F p)))
      (S ×ˢ (univ : Set ℝ)) :=
    contDiffOn_phasePrimitive (S := S) (f := F) ((convex_Icc 0 T).prod convex_univ)
      ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ) hF
  let reindex (x : HierarchyProfilePoint) := ((x.1, x.2.1), x.2.2)
  have hR : ContDiffOn ℝ ∞ reindex (hierarchyProfileSlab T) :=
    (contDiffOn_fst.prodMk contDiffOn_snd.fst).prodMk contDiffOn_snd.snd
  have hMap : MapsTo reindex (hierarchyProfileSlab T) (S ×ˢ (univ : Set ℝ)) :=
    fun x hx => ⟨⟨hx.1, mem_univ _⟩, mem_univ _⟩
  change ContDiffOn ℝ ∞ (Function.uncurry (fun p => phasePrimitive (F p)) ∘ reindex) _
  exact hP.comp hR hMap

/-- The actual phase primitive defining `Q[V]`. The covector is read
at phase zero because the geometric covector is phase independent.

For smooth profiles `κ` and `V` on the slab, with `κ(t, a, 0) ≠ 0` there, this is the smooth
profile `Q[V](t, a, s) = -∂ₛ⁻¹ (κ × V) / |κ|²` of (3.5), where `∂ₛ⁻¹` is the primitive in the phase
with zero mean. Its fast curl `κ × ∂ₛQ[V]` is `V` when `V ⟂ κ`, and its slow curl is the divergence
correction. -/
def profileWavePotential (hT : 0 < T) (κ : VP)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val (t, a, 0) ≠ 0) (V : VP) : VP :=
  ofSmooth _ (contDiffOn_wavePotential_profile hT κ V hκ)

/-- At a time of the slab, the value of `profileWavePotential` is the potential `wavePotential`
of the phase slice of `V`, with the wave vector read at phase zero. -/
theorem profileWavePotential_apply (hT : 0 < T) (κ : VP)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val (t, a, 0) ≠ 0) (V : VP)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    (profileWavePotential hT κ hκ V).val (t, a, s) =
      wavePotential (κ.val (t, a, 0)) (fun σ => V.val (t, a, σ)) s :=
  ofSmooth_apply (contDiffOn_wavePotential_profile hT κ V hκ) ⟨ht, mem_univ _⟩

/-- The potential `Q[V]` has zero phase mean, for every smooth profile `V`. -/
theorem profilePhaseAverage_wavePotential (hT : 0 < T) (κ : VP)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val (t, a, 0) ≠ 0) (V : VP) :
    profilePhaseAverage hT (profileWavePotential hT κ hκ V) = 0 := by
  apply ext
  intro x hx
  rw [profilePhaseAverage_apply _ _ hx]
  simp_rw [profileWavePotential_apply hT κ hκ V hx.1]
  exact phaseMean_wavePotential _ (continuous_phase_slice V hx.1 x.2.1)

/-- The label differential of a smooth profile, with time and phase held fixed. -/
def profileLabelDifferential (hT : 0 < T) : VP →ₗ[ℝ] VPmap :=
  (map ((compL ℝ Vec3 HierarchyProfilePoint Vec3).flip labelInclusion)).comp (derivative hT)

/-- At a time of the slab, `profileLabelDifferential hT Q` is the Fréchet derivative of `Q` in
the label, at fixed time and phase. -/
theorem profileLabelDifferential_apply_eq_fderiv (hT : 0 < T) (Q : VP)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    (profileLabelDifferential hT Q).val (t, a, s) =
      fderiv ℝ (fun b => Q.val (t, b, s)) a := by
  have hx : (t, a, s) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  have hF := ((smooth Q).differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have hI : HasFDerivAt (fun b : Vec3 => (t, b, s)) labelInclusion a := by
    exact (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (a, s)).comp a
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) a s)
  have hmem : ∀ᶠ b : Vec3 in 𝓝 a, (t, b, s) ∈ hierarchyProfileSlab T :=
    Eventually.of_forall fun _ => ⟨ht, mem_univ _⟩
  have h := hF.comp_hasFDerivAt a hI hmem
  simp only [profileLabelDifferential, LinearMap.comp_apply, map_apply _ _ hx,
    derivative_apply _ _ hx]
  exact h.fderiv.symm

/-- The slow Eulerian curl of the potential in the label chart. -/
def profileSlowCurl (hT : 0 < T) (G : VPmap) : VP →ₗ[ℝ] VP :=
  (map curlOfDerivativeCLM).comp (((applyField.flip G).comp
    (map (compL ℝ Vec3 Vec3 Vec3))).comp (profileLabelDifferential hT))

/-- At a time of the slab, the slow curl of `Q` is the curl of the matrix `D_a Q ∘ G`: the label
derivative of `Q` at fixed phase, composed with the coframe `G`. -/
theorem profileSlowCurl_apply (hT : 0 < T) (G : VPmap) (Q : VP)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    (profileSlowCurl hT G Q).val (t, a, s) =
      curlOfDerivative ((fderiv ℝ (fun b => Q.val (t, b, s)) a).comp (G.val (t, a, s))) := by
  have hx : (t, a, s) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  simp only [profileSlowCurl, LinearMap.comp_apply, LinearMap.flip_apply, map_apply _ _ hx,
    applyField_eval _ _ hx, profileLabelDifferential_apply_eq_fderiv hT Q ht]
  rfl

/-- The slow curl commutes with phase averaging when the coframe is
phase independent. In particular it preserves the zero phase mean. -/
theorem profilePhaseAverage_slowCurl_eq_zero (hT : 0 < T) (G : VPmap) (Q : VP)
    (hG : ∀ t ∈ Icc 0 T, ∀ a s, G.val (t, a, s) = G.val (t, a, 0))
    (hQ : profilePhaseAverage hT Q = 0) :
    profilePhaseAverage hT (profileSlowCurl hT G Q) = 0 := by
  apply ext
  rintro ⟨t, a, s⟩ hx
  have ht : t ∈ Icc 0 T := hx.1
  let J (r : ℝ) := fderiv ℝ (fun b => Q.val (t, b, r)) a
  let L := curlOfDerivativeCLM.comp ((compL ℝ Vec3 Vec3 Vec3).flip (G.val (t, a, 0)))
  have hJ : Continuous J := by
    simpa only [profileLabelDifferential_apply_eq_fderiv hT Q ht] using
      continuous_phase_slice (profileLabelDifferential hT Q) ht a
  have hMean (b : Vec3) : phaseMean (fun r => Q.val (t, b, r)) = 0 := by
    have hb : (t, b, (0 : ℝ)) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
    rw [← profilePhaseAverage_apply hT Q hb, hQ]
    rfl
  have hJ₀ : phaseMean J = 0 := by
    rw [← fderiv_phaseMean_eq_phaseMean_fderiv
      (f := fun b r => Q.val (t, b, r)) (contDiff_labelPhase_slice Q ht) a,
      show (fun b => phaseMean (fun r => Q.val (t, b, r))) = fun _ => 0 from funext hMean]
    simp
  rw [profilePhaseAverage_apply _ _ hx]
  simp_rw [profileSlowCurl_apply hT G Q ht, hG t ht]
  change phaseMean (fun r => L (J r)) = 0
  rw [phaseMean, L.intervalIntegral_comp_comm (hJ.intervalIntegrable 0 1),
    ← phaseMean, hJ₀, map_zero]

/-- The smooth divergence correction, before restricting to profiles
of period one.

It is `C[V] = d × Q[V]` of (3.5): the slow curl, with the coframe `G`, of the potential of `V`.
With `G` the Jacobian of the inverse label map this is the curl in Eulerian variables at fixed
phase. Each oscillation `V_p` of the expansion is completed by `C_p = C[V_p]`, so that
`V_p + C_p` has total divergence zero. -/
def profileCompletion (hT : 0 < T) (G : VPmap) (κ : VP)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val (t, a, 0) ≠ 0) (V : VP) : VP :=
  profileSlowCurl hT G (profileWavePotential hT κ hκ V)

/-- The divergence correction has zero phase mean.

Statement: if the coframe `G` does not depend on the phase on the slab and the wave vector does
not vanish at phase zero, then the phase mean of `C[V]` is zero for every smooth profile `V`. The
paper uses this each time it says that the linear terms of a source have zero phase average. It
is `profilePhaseAverage_slowCurl_eq_zero` applied to the potential, whose mean is zero. -/
theorem profilePhaseAverage_completion (hT : 0 < T) (G : VPmap) (κ : VP)
    (hG : ∀ t ∈ Icc 0 T, ∀ a s, G.val (t, a, s) = G.val (t, a, 0))
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val (t, a, 0) ≠ 0) (V : VP) :
    profilePhaseAverage hT (profileCompletion hT G κ hκ V) = 0 :=
  profilePhaseAverage_slowCurl_eq_zero hT G _ hG (profilePhaseAverage_wavePotential hT κ hκ V)

/-- At a time and label where `V` has period one in the phase and zero phase mean, the potential
`Q[V]` has period one in the phase. -/
theorem profileWavePotential_phasePeriodic (hT : 0 < T) (κ : VP)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val (t, a, 0) ≠ 0) (V : VP) {t : ℝ}
    (ht : t ∈ Icc 0 T) (a : Vec3)
    (hV : Function.Periodic (fun s => V.val (t, a, s)) 1)
    (hV₀ : phaseMean (fun s => V.val (t, a, s)) = 0) :
    Function.Periodic (fun s => (profileWavePotential hT κ hκ V).val (t, a, s)) 1 := by
  intro s
  simp only [profileWavePotential_apply hT κ hκ V ht]
  exact periodic_wavePotential _ (continuous_phase_slice V ht a) hV hV₀ s

/-- At a time of the slab, if the coframe `G` and the profile `Q` have period one in the phase
at every label, so has the slow curl of `Q`. -/
theorem profileSlowCurl_phasePeriodic (hT : 0 < T) (G : VPmap) (Q : VP)
    {t : ℝ} (ht : t ∈ Icc 0 T)
    (hG : ∀ a, Function.Periodic (fun s => G.val (t, a, s)) 1)
    (hQ : ∀ a, Function.Periodic (fun s => Q.val (t, a, s)) 1) (a : Vec3) :
    Function.Periodic (fun s => (profileSlowCurl hT G Q).val (t, a, s)) 1 := by
  intro s
  change (profileSlowCurl hT G Q).val (t, a, s + 1) = (profileSlowCurl hT G Q).val (t, a, s)
  simp only [profileSlowCurl_apply hT G Q ht]
  have hshift : (fun b => Q.val (t, b, s + 1)) = fun b => Q.val (t, b, s) :=
    funext fun b => hQ b s
  have hGshift : G.val (t, a, s + 1) = G.val (t, a, s) := hG a s
  rw [hshift, hGshift]

/-- At a fixed time the completed transverse profile has zero total
divergence over every phase at every label in the inverse chart. The
coframe and covector are supplied with their actual flow identities.

Statement: let `t` be a time of the slab and `A` a map of class `C²` with `G(t, A y, s) = DA(y)`
and `κ(t, A y, 0) = DA(y)ᵀ k` for all `y`, and let `V ⟂ κ` at time `t`, with `κ` not vanishing.
Then for `W = V + C[V]`, every `x` and every phase `s`, the label divergence of `W(t, ·, s)` at
`A x`, taken with the coframe `DA(x)`, plus `κ · ∂ₛW(t, A x, s)` is zero. This is the first
identity of (3.6), `V + C[V] = d̃ × Q[V]`, in the form `d̃·(V + C[V]) = 0`; it makes the velocity
of the expansion divergence free (`Euler.Torus.Hierarchy.PhysicalGraph`). The proof applies
`slowFastDivergence_curlCompletedProfile` with the phase function `y ↦ k·A(y)`. -/
theorem profileCompletion_slowFastDivergence (hT : 0 < T) (G : VPmap) (κ V : VP)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val (t, a, 0) ≠ 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) {A : Vec3 → Vec3} (hA : ContDiff ℝ 2 A) (k : Vec3)
    (hG : ∀ y s, G.val (t, A y, s) = fderiv ℝ A y)
    (hκflow : ∀ y, κ.val (t, A y, 0) = (fderiv ℝ A y).adjoint k)
    (htrans : ∀ a s, ⟪κ.val (t, a, 0), V.val (t, a, s)⟫_ℝ = 0)
    (x : Vec3) (s : ℝ) :
    let W := V + profileCompletion hT G κ hκ V
    (∑ i : Fin 3, (fderiv ℝ (fun a => W.val (t, a, s)) (A x)
      (fderiv ℝ A x (EuclideanSpace.single i 1))) i) +
      ⟪κ.val (t, A x, 0), deriv (fun r => W.val (t, A x, r)) s⟫_ℝ = 0 := by
  let Q := profileWavePotential hT κ hκ V
  let W := V + profileCompletion hT G κ hκ V
  let ψ (y : Vec3) : ℝ := ⟪k, A y⟫_ℝ
  have hψ : ContDiff ℝ 2 ψ := (innerSL ℝ k).contDiff.comp hA
  have hψD (y : Vec3) : HasFDerivAt ψ (innerSL ℝ (κ.val (t, A y, 0))) y := by
    have h := (innerSL ℝ k).hasFDerivAt.comp y (hA.differentiable (by simp) y).hasFDerivAt
    refine h.congr_fderiv ?_
    ext v
    rw [hκflow]
    simp only [comp_apply, innerSL_apply_apply, adjoint_inner_left]
  have hQs : ContDiff ℝ 2 (Function.uncurry (fun a r => Q.val (t, a, r))) :=
    (contDiff_labelPhase_slice Q ht).of_le (by simp)
  have hWs : Differentiable ℝ (Function.uncurry (fun a r => W.val (t, a, r))) :=
    (contDiff_labelPhase_slice W ht).differentiable (by simp)
  have hFast (y : Vec3) (r : ℝ) :
      cross3 (κ.val (t, A y, 0)) (deriv (fun s => Q.val (t, A y, s)) r) =
        V.val (t, A y, r) := by
    rw [show (fun s => Q.val (t, A y, s)) =
      wavePotential (κ.val (t, A y, 0)) (fun s => V.val (t, A y, s)) from
        funext (profileWavePotential_apply hT κ hκ V ht (A y))]
    exact wavePotential_fast_curl (hκ t ht (A y)) (continuous_phase_slice V ht (A y))
      (htrans (A y)) r
  have hSlow (y : Vec3) (r : ℝ) :
      W.val (t, A y, r) = V.val (t, A y, r) +
        curlOfDerivative ((fderiv ℝ (fun a => Q.val (t, a, r)) (A y)).comp (fderiv ℝ A y)) := by
    change V.val (t, A y, r) + (profileSlowCurl hT G Q).val (t, A y, r) = _
    rw [profileSlowCurl_apply hT G Q ht, hG]
  exact slowFastDivergence_curlCompletedProfile (A := A) (ψ := ψ)
    (κ := fun y => κ.val (t, A y, 0)) (Q := fun a r => Q.val (t, a, r))
    (V := fun a r => V.val (t, a, r)) (W := fun a r => W.val (t, a, r))
    hA hψ hψD hQs hWs hFast hSlow x s

/-- The slow curl alone has zero slow divergence, since the phase is
fixed throughout this differentiation. -/
theorem profileSlowCurl_labelDivergence_zero (hT : 0 < T) (G : VPmap) (Q : VP)
    {t : ℝ} (ht : t ∈ Icc 0 T) {A : Vec3 → Vec3} (hA : ContDiff ℝ 2 A)
    (hG : ∀ y s, G.val (t, A y, s) = fderiv ℝ A y) (x : Vec3) (s : ℝ) :
    ∑ i : Fin 3,
      (fderiv ℝ (fun a => (profileSlowCurl hT G Q).val (t, a, s)) (A x)
        (fderiv ℝ A x (EuclideanSpace.single i 1))) i = 0 := by
  let C (a : Vec3) := (profileSlowCurl hT G Q).val (t, a, s)
  let P (a : Vec3) := Q.val (t, a, s)
  have hP : ContDiff ℝ 2 P :=
    ((contDiff_labelPhase_slice Q ht).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hC : ContDiff ℝ ∞ C :=
    (contDiff_labelPhase_slice (profileSlowCurl hT G Q) ht).comp
      (contDiff_id.prodMk contDiff_const)
  have heq : C ∘ A = curl (P ∘ A) := by
    funext y
    change (profileSlowCurl hT G Q).val (t, A y, s) = _
    rw [profileSlowCurl_apply hT G Q ht, hG, curl,
      (((hP.differentiable (by simp) (A y)).hasFDerivAt).comp y
        (hA.differentiable (by simp) y).hasFDerivAt).fderiv]
  have hdiv := divergence_curl (x := x) (hP.comp hA).contDiffAt
  rw [← heq, divergence,
    (((hC.differentiable (by simp) (A x)).hasFDerivAt).comp x
      (hA.differentiable (by simp) x).hasFDerivAt).fderiv] at hdiv
  exact hdiv

/-- The longitudinal derivative needed for phase integration by parts
is minus the slow divergence of the transverse oscillation.

Statement: under the hypotheses of `profileCompletion_slowFastDivergence`, for every `x` and
every phase `s`, the function `r ↦ κ·C[V](t, A x, r)` has at `s` the derivative `-(d·V)(t, A x, s)`,
where `d·V` is the label divergence of `V` with the coframe `DA(x)`. This is the second identity
of (3.6), `κ·C[V] = -∂ₛ⁻¹ (d·V)`, differentiated in the phase. The integration by parts (5.42) in
the source of the mean equation uses it (`Euler.Torus.Hierarchy.TwistedSourceCancellation`). The
proof subtracts from the total divergence identity the fact that the slow curl has label
divergence zero, and uses `κ · ∂ₛV = 0`. -/
theorem profileCompletion_longitudinal_derivative (hT : 0 < T) (G : VPmap) (κ V : VP)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val (t, a, 0) ≠ 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) {A : Vec3 → Vec3} (hA : ContDiff ℝ 2 A) (k : Vec3)
    (hG : ∀ y s, G.val (t, A y, s) = fderiv ℝ A y)
    (hκflow : ∀ y, κ.val (t, A y, 0) = (fderiv ℝ A y).adjoint k)
    (htrans : ∀ a s, ⟪κ.val (t, a, 0), V.val (t, a, s)⟫_ℝ = 0)
    (x : Vec3) (s : ℝ) :
    HasDerivAt (fun r => ⟪κ.val (t, A x, 0), (profileCompletion hT G κ hκ V).val (t, A x, r)⟫_ℝ)
      (-(∑ i : Fin 3,
        (fderiv ℝ (fun a => V.val (t, a, s)) (A x)
          (fderiv ℝ A x (EuclideanSpace.single i 1))) i)) s := by
  let C := profileCompletion hT G κ hκ V
  let L := innerSL ℝ (κ.val (t, A x, 0))
  let slow (f : VP) := ∑ i : Fin 3, (fderiv ℝ (fun a => f.val (t, a, s)) (A x)
    (fderiv ℝ A x (EuclideanSpace.single i 1))) i
  have hsp (f : VP) : Differentiable ℝ (fun a => f.val (t, a, s)) :=
    ((contDiff_labelPhase_slice f ht).comp (contDiff_id.prodMk contDiff_const)).differentiable
      (by simp)
  have hs (f : VP) : Differentiable ℝ (fun r => f.val (t, A x, r)) :=
    ((contDiff_labelPhase_slice f ht).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)
  -- the slow curl has label divergence zero
  have hCslow : slow C = 0 :=
    profileSlowCurl_labelDivergence_zero hT G (profileWavePotential hT κ hκ V) ht hA hG x s
  have hVd := (L.hasFDerivAt.comp_hasDerivAt s (hs V s).hasDerivAt)
  change HasDerivAt (fun r => L (V.val (t, A x, r)))
    (L (deriv (fun r => V.val (t, A x, r)) s)) s at hVd
  -- `κ · ∂ₛV = 0`, since `κ·V = 0` at every phase
  have hVfast : L (deriv (fun r => V.val (t, A x, r)) s) = 0 := by
    have hz : (fun r => L (V.val (t, A x, r))) = fun _ => 0 := funext (htrans (A x))
    rw [← hVd.deriv, hz]
    simp
  -- the total divergence of `V + C[V]` is zero; what is left is `d·V + κ · ∂ₛC[V] = 0`
  have hsum := profileCompletion_slowFastDivergence hT G κ V hκ ht hA k hG hκflow htrans x s
  change slow (V + C) + L (deriv (fun r => V.val (t, A x, r) + C.val (t, A x, r)) s) = 0 at hsum
  have hSlow : slow (V + C) = slow V + slow C := by
    simp only [slow, Submodule.coe_add, Pi.add_apply,
      fderiv_fun_add (hsp V _) (hsp C _), add_apply, PiLp.add_apply,
      Finset.sum_add_distrib]
  rw [hSlow, hCslow, add_zero, deriv_fun_add (hs V s) (hs C s), map_add, hVfast, zero_add] at hsum
  have hd := L.hasFDerivAt.comp_hasDerivAt s (hs C s).hasDerivAt
  refine hd.congr_deriv ?_
  exact eq_neg_of_add_eq_zero_right hsum

end

end HierarchySmoothProfile

namespace HierarchyPeriodicProfile

noncomputable section

variable {T : ℝ}

local notation "VP" => HierarchyPeriodicProfile T Vec3
local notation "VPmap" => HierarchyPeriodicProfile T (Vec3 →L[ℝ] Vec3)

/-- The input of the periodic completion: the profile minus its phase mean. -/
def centeredCompletionInput (hT : 0 < T) (V : VP) : HierarchySmoothProfile T Vec3 :=
  V.val - HierarchySmoothProfile.profilePhaseAverage hT V.val

/-- The centered input has zero phase mean. -/
theorem phaseAverage_centeredCompletionInput (hT : 0 < T) (V : VP) :
    HierarchySmoothProfile.profilePhaseAverage hT (centeredCompletionInput hT V) = 0 := by
  have hidem := congrArg Subtype.val (profilePhaseAverage_idempotent hT V)
  change HierarchySmoothProfile.profilePhaseAverage hT
    (HierarchySmoothProfile.profilePhaseAverage hT V.val) =
      HierarchySmoothProfile.profilePhaseAverage hT V.val at hidem
  rw [centeredCompletionInput, map_sub, hidem, sub_self]

/-- At every time of the slab and every label, the centered input has period one in the phase. -/
theorem phasePeriodic_centeredCompletionInput (hT : 0 < T) (V : VP)
    (t : ℝ) (ht : t ∈ Icc 0 T) (a : Vec3) :
    Function.Periodic (fun s => (centeredCompletionInput hT V).val (t, a, s)) 1 := by
  intro s
  have hp : V.val.val (t, a, s + 1) = V.val.val (t, a, s) := phasePeriodic V t a s
  have hs : (t, a, s) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  have hs' : (t, a, s + 1) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  simp only [centeredCompletionInput, Submodule.coe_sub, Pi.sub_apply,
    HierarchySmoothProfile.profilePhaseAverage_apply _ _ hs,
    HierarchySmoothProfile.profilePhaseAverage_apply _ _ hs', hp]

/-- The periodic completion is defined on the entire profile space by
first centering its input. On the admissible transverse subspace it
is the original completion of the frozen hierarchy.

For a profile `V` of period one in the phase, this is `C[V - ⟨V⟩]` as a profile of period one,
where `⟨V⟩` is the phase mean. The solvers of the expansion need a completion that is defined on
every profile; `complete_val_of_phaseMean_zero` says that on profiles of zero mean it is `C[V]`.
The periodicity comes from that of the coframe and of the potential of a centered input. -/
def complete (hT : 0 < T) (G : VPmap) (κ : VP)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val.val (t, a, 0) ≠ 0) (V : VP) : VP := by
  let V₀ := centeredCompletionInput hT V
  let Q := HierarchySmoothProfile.profileWavePotential hT κ.val hκ V₀
  refine ofPeriodicSlices (HierarchySmoothProfile.profileCompletion hT G.val κ.val hκ V₀)
    (fun t ht a => ?_)
  change Function.Periodic (fun s => (HierarchySmoothProfile.profileSlowCurl hT G.val Q).val (t, a, s)) 1
  apply HierarchySmoothProfile.profileSlowCurl_phasePeriodic hT G.val Q ht (phasePeriodic G t) _ a
  intro b
  have hb : (t, b, (0 : ℝ)) ∈ hierarchyProfileSlab T := ⟨ht, mem_univ _⟩
  have hzero : phaseMean (fun s => V₀.val (t, b, s)) = 0 := by
    rw [← HierarchySmoothProfile.profilePhaseAverage_apply hT V₀ hb,
      phaseAverage_centeredCompletionInput hT V]
    rfl
  exact HierarchySmoothProfile.profileWavePotential_phasePeriodic hT κ.val hκ V₀ ht b
    (phasePeriodic_centeredCompletionInput hT V t ht b) hzero

/-- On a periodic profile with zero phase mean, `complete` is the divergence correction
`profileCompletion` of the underlying smooth profile. -/
theorem complete_val_of_phaseMean_zero (hT : 0 < T) (G : VPmap) (κ : VP)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val.val (t, a, 0) ≠ 0) (V : VP)
    (hV : profilePhaseAverage hT V = 0) :
    (complete hT G κ hκ V).val = HierarchySmoothProfile.profileCompletion hT G.val κ.val hκ V.val := by
  have h := congrArg Subtype.val hV
  change HierarchySmoothProfile.profilePhaseAverage hT V.val = 0 at h
  change HierarchySmoothProfile.profileCompletion hT G.val κ.val hκ
    (centeredCompletionInput hT V) = _
  simp only [centeredCompletionInput, h, sub_zero]

/-- A phase-independent inverse coframe gives a zero-mean completion.
This supplies the `average_complete` field of the finite solver.

Statement: if the coframe `G` does not depend on the phase and the wave vector does not vanish at
phase zero, then the phase average of `complete hT G κ hκ V` is zero for every periodic profile
`V`. The recursion of the expansion needs this to know that each `C_p` has zero mean. It is
`HierarchySmoothProfile.profilePhaseAverage_completion` for the centered input. -/
theorem average_complete (hT : 0 < T) (G M : VPmap) (κ : VP)
    (hG : PhaseIndependent G.val)
    (hκ : ∀ t ∈ Icc 0 T, ∀ a, κ.val.val (t, a, 0) ≠ 0) (V : VP) :
    (periodicHierarchyOperators hT G M κ).average (complete hT G κ hκ V) = 0 := by
  apply Subtype.ext
  change HierarchySmoothProfile.profilePhaseAverage hT
    (HierarchySmoothProfile.profileCompletion hT G.val κ.val hκ (centeredCompletionInput hT V)) = 0
  exact HierarchySmoothProfile.profilePhaseAverage_completion hT G.val κ.val
    (fun t ht a s => hG (t, a, 0) ⟨ht, mem_univ _⟩ s) hκ _

end
end HierarchyPeriodicProfile

end TorusEuler
