/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PhaseProfileEstimates.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Phase.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Phase average, oscillating part and primitive: bounds for every mixed derivative

The phase average, the oscillating part and the primitive with mean zero cost at most a factor two
in every mixed derivative. By `TorusEuler.norm_map_mixedPhaseJet_phaseOps_le`, if a mixed derivative
of a smooth `f` of period one is at most `M` at all phases, it is at most `M` for the phase average,
`2 M` for the oscillating part and, when `f` has mean zero, `2 M` for the primitive. The three
operations commute with the derivatives. `Euler.Torus.Hierarchy.LinearRelayBounds` sums the
primitive bound over the words of the norm, through
`TorusEuler.norm_apply_mixedPhaseJet_phaseOps_le`.

## Motivation

The expansion splits each error into its phase average and its oscillating part, and it takes
primitives in the phase for the potential of a divergence correction and for the pressure. Do
these three operations lose anything in the norms of Appendix D of the paper, which contain
all mixed derivatives in label and phase? This module proves the estimates (D.5) of Lemma D.1
for each mixed derivative: the phase average does not increase its supremum, and the
oscillating part and the primitive with mean zero at most double it. They are used for every
source and every pressure in Theorem 5.6.

## The idea

At order zero the three bounds are elementary: an average is at most the supremum, the
oscillating part is a difference of two such terms, and the primitive with mean zero of a
function of period one and mean zero is at most twice its supremum. The module shows that the
three operations commute with all derivatives. A derivative in the label, or in any parameter,
passes under the integral over one period, because the integrand is smooth on a compact
interval. A derivative in the phase commutes with them because the phase average of a
derivative of a periodic function is zero. So a mixed derivative of the average, of the
oscillating part or of the primitive of `f` is the average, the oscillating part or the
primitive of the mixed derivative of `f`, and the bound at order zero applies. A weight that
depends on the time only, such as `1/γ(t)`, changes nothing, because the time is fixed.

## Main results

* **lemma** `TorusEuler.contDiff_and_iteratedFDeriv_phaseInterval`: for `f` smooth in a
  parameter and the phase, the integral of `f` over a fixed phase interval `[a, b]` is smooth in
  the parameter, and its derivatives of every order are the integrals of the derivatives.
* **lemma** `TorusEuler.iteratedFDeriv_phasePrimitive`, with
  `TorusEuler.iteratedFDeriv_phaseMean` and `TorusEuler.iteratedFDeriv_phaseOscillation`:
  derivatives in the parameter commute with the primitive, the average and the oscillating
  part.
* **lemma** `TorusEuler.iteratedDeriv_phasePrimitive_eq`, with
  `TorusEuler.iteratedDeriv_phaseMean_const` and `TorusEuler.iteratedDeriv_phaseOscillation_eq`:
  for a smooth function of period one, derivatives in the phase commute with the three
  operations. For the primitive the function must have mean zero.
* **definition** `TorusEuler.mixedPhaseJet`: the derivative of order `k` in the parameter of
  the derivative of order `j` in the phase of a profile.
* **lemma** `TorusEuler.norm_map_mixedPhaseJet_phaseOps_le`: the estimates (D.5). Let `f` be
  smooth with period one in the phase, and let `L` be a bounded linear map on the mixed
  derivatives of orders `k` and `j`. If `|L (D^k ∂ₛʲ f)| ≤ M` at a parameter `x` and all phases,
  then the same expression is at most `M` for the phase average of `f`, at most `2 M` for the
  oscillating part, and, if `f` has mean zero at every parameter, at most `2 M` for the
  primitive.
* **lemma** `TorusEuler.norm_apply_mixedPhaseJet_phaseOps_le`: the same for the mixed derivative
  evaluated in fixed directions and multiplied by a fixed weight.

## Relations

The average, the oscillating part and the primitive, with their bounds at order zero
(`TorusEuler.norm_phaseMean_le`, `TorusEuler.norm_phaseOscillation_le`,
`TorusEuler.norm_phasePrimitive_le`), are from `Euler.Torus.Phase.Calculus`.
`norm_apply_mixedPhaseJet_phaseOps_le` is `norm_map_mixedPhaseJet_phaseOps_le` for the map that
evaluates in the given directions. `Euler.Torus.Hierarchy.LinearRelayBounds` sums it over the
words of the norm (`TorusEuler.hierarchyFiniteWordNorm_phasePrimitive_le`), which gives the
primitive bound of Lemma D.1 in `Euler.Torus.Paper.AppendixDFields`. The three bounds are also
used for the flow of the new velocity (`Euler.Torus.Hierarchy.ChildFlowDeformation`, Lemma 5.10)
and for the activation term (`Euler.Torus.Launch.ActivationPrimaryJetBounds`).

## What stays open

The statements are for one mixed derivative at a time, at a fixed time. The sums over all
derivatives of order at most `n`, which are the norms of (D.1), and the weight `γ` are added in
the modules named above. The constants are `1`, `2` and `2`. The primitive bound needs mean zero
at every parameter, and nothing is said about a primitive of a profile with nonzero mean.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace TorusEuler

section ParameterIntegration

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiff_parameter_jet {f : P → ℝ → E}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : P × ℝ => iteratedFDeriv ℝ k (fun x => f x p.2) p.1) := by
  let ι := ContinuousLinearMap.inl ℝ P ℝ
  let C := ContinuousMultilinearMap.compContinuousLinearMapL (F := E)
    (fun _ : Fin k => ι)
  have h : (fun p : P × ℝ => iteratedFDeriv ℝ k (fun x => f x p.2) p.1) =
      fun p => C (iteratedFDeriv ℝ k (Function.uncurry f) p) := by
    funext p
    rcases p with ⟨x, s⟩
    have hslice : (fun y => f y s) =
        (fun z : P × ℝ => Function.uncurry f (z + (0, s))) ∘ ι := by
      funext y
      simp [ι, Function.uncurry]
    have hshift : ContDiff ℝ ∞ (fun z : P × ℝ => Function.uncurry f (z + (0, s))) :=
      hf.comp (contDiff_id.add contDiff_const)
    rw [hslice, ι.iteratedFDeriv_comp_right hshift x (by simp), iteratedFDeriv_comp_add_right]
    simp [C, ι]
  rw [h]
  exact C.contDiff.comp (hf.iteratedFDeriv_right (by simp))

variable [ProperSpace P]

private theorem hasFDerivAt_phaseInterval {f : P → ℝ → E} {df : P → ℝ → P →L[ℝ] E}
    (hf : Continuous (Function.uncurry f)) (hdf : Continuous (Function.uncurry df))
    (hderiv : ∀ x s, HasFDerivAt (fun y => f y s) (df x s) x)
    (a b : ℝ) (x : P) :
    HasFDerivAt (fun y => ∫ s in a..b, f y s) (∫ s in a..b, df x s) x := by
  have hcont (y : P) : Continuous (f y) := hf.comp (continuous_const.prodMk continuous_id)
  have hdcont : Continuous (df x) := hdf.comp (continuous_const.prodMk continuous_id)
  have hcompact : IsCompact (Metric.closedBall x 1 ×ˢ Set.uIcc a b) :=
    (isCompact_closedBall x 1).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hdf.norm.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => M)
    (Metric.ball_mem_nhds x zero_lt_one) (Eventually.of_forall fun y => (hcont y).aestronglyMeasurable)
    ((hcont x).intervalIntegrable a b) hdcont.aestronglyMeasurable
    (Eventually.of_forall fun s hs y hy => ?_) intervalIntegrable_const
    (Eventually.of_forall fun s _ y _ => hderiv y s)
  have hp : (y, s) ∈ Metric.closedBall x 1 ×ˢ Set.uIcc a b :=
    ⟨Metric.ball_subset_closedBall hy, uIoc_subset_uIcc hs⟩
  exact hM (mem_image_of_mem (fun p : P × ℝ => ‖df p.1 p.2‖) hp)

variable [CompleteSpace E]

/-- A jointly smooth integrand on a fixed compact phase interval has a smooth
parameter integral, with every parameter derivative obtained inside the integral. Statement:
let `f` be smooth on `P × ℝ`, with `P` a normed space in which closed balls are compact and
with values in a Banach space. Then for all `a` and `b` the function `x ↦ ∫ s in a..b, f x s`
is smooth, and its derivative of order `k` at `x` is the integral over `[a, b]` of the
derivative of order `k` of `x ↦ f x s`. Every commutation of a label derivative with the phase
average or the primitive in this module is a case of it. The proof differentiates under the
integral once, by domination on a compact set, and iterates. -/
theorem contDiff_and_iteratedFDeriv_phaseInterval {f : P → ℝ → E}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (a b : ℝ) :
    ContDiff ℝ ∞ (fun x => ∫ s in a..b, f x s) ∧
    ∀ k (x : P), iteratedFDeriv ℝ k (fun y => ∫ s in a..b, f y s) x =
      ∫ s in a..b, iteratedFDeriv ℝ k (fun y => f y s) x := by
  let D (k : ℕ) (x : P) (s : ℝ) := iteratedFDeriv ℝ k (fun y => f y s) x
  let J (x : P) : FormalMultilinearSeries ℝ P E := fun k => ∫ s in a..b, D k x s
  have hD (k : ℕ) : ContDiff ℝ ∞ (Function.uncurry (D k)) := contDiff_parameter_jet hf k
  have hjoint (k : ℕ) (x : P) :
      HasFDerivAt (fun y => J y k) ((J x (k + 1)).curryLeft) x := by
    let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => P) E
    have hC : Continuous (Function.uncurry (fun y s => C (D (k + 1) y s))) :=
      C.continuous.comp (hD (k + 1)).continuous
    have hderiv (y : P) (s : ℝ) : HasFDerivAt (fun z => D k z s) (C (D (k + 1) y s)) y := by
      have hDs : ContDiff ℝ ∞ (fun z => D k z s) :=
        (hD k).comp (contDiff_id.prodMk contDiff_const)
      have h := (hDs.differentiable (by simp) y).hasFDerivAt
      rwa [show fderiv ℝ (fun z => D k z s) y = C (D (k + 1) y s) from
        congrFun fderiv_iteratedFDeriv y] at h
    have h := hasFDerivAt_phaseInterval (hD k).continuous hC hderiv a b x
    have hcomm := LinearIsometry.intervalIntegral_comp_comm (𝕜 := ℝ) (μ := volume)
      (a := a) (b := b) (E := P [×(k + 1)]→L[ℝ] E) (F := P →L[ℝ] (P [×k]→L[ℝ] E))
      C.toLinearIsometry (fun s => D (k + 1) x s)
    change (∫ s in a..b, C (D (k + 1) x s)) = C (∫ s in a..b, D (k + 1) x s) at hcomm
    rw [hcomm] at h
    exact h
  have hzero (x : P) : (J x 0).curry0 = ∫ s in a..b, f x s := by
    let C := continuousMultilinearCurryFin0 ℝ P E
    change C (∫ s in a..b, D 0 x s) = _
    have hcomm := LinearIsometry.intervalIntegral_comp_comm (𝕜 := ℝ) (μ := volume)
      (a := a) (b := b) (E := P [×0]→L[ℝ] E) (F := E) C.toLinearIsometry (fun s => D 0 x s)
    change (∫ s in a..b, C (D 0 x s)) = C (∫ s in a..b, D 0 x s) at hcomm
    rw [← hcomm]
    simp [C, D, iteratedFDeriv_zero_apply]
  have hJ : HasFTaylorSeriesUpToOn ∞ (fun x => ∫ s in a..b, f x s) J univ :=
    ⟨fun x _ => hzero x, fun k _ x _ => (hjoint k x).hasFDerivWithinAt,
      fun k _ => (continuous_iff_continuousAt.2 fun x => (hjoint k x).continuousAt).continuousOn⟩
  refine ⟨contDiffOn_univ.mp hJ.contDiffOn, fun k x => ?_⟩
  rw [← iteratedFDerivWithin_univ]
  exact (hJ.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp) uniqueDiffOn_univ (mem_univ x)).symm

private theorem contDiff_phaseAnchoredPrimitive {f : P → ℝ → E}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun p : P × ℝ => ∫ σ in (0 : ℝ)..p.2, f p.1 σ) := by
  have hrescale : ContDiff ℝ ∞ (fun p : (P × ℝ) × ℝ => f p.1.1 (p.1.2 * p.2)) :=
    hf.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.mul contDiff_snd))
  have h := contDiff_snd.smul
    (contDiff_and_iteratedFDeriv_phaseInterval (f := fun (p : P × ℝ) σ => f p.1 (p.2 * σ))
      hrescale 0 1).1
  have heq : (fun p : P × ℝ => ∫ σ in (0 : ℝ)..p.2, f p.1 σ) =
      fun p => p.2 • ∫ σ in (0 : ℝ)..1, f p.1 (p.2 * σ) := by
    funext p
    symm
    simpa only [mul_zero, mul_one] using
      intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (f p.1) p.2
  rw [heq]
  exact h

/-- Parameter derivatives commute with the phase average. -/
theorem iteratedFDeriv_phaseMean {f : P → ℝ → E}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (k : ℕ) (x : P) :
    iteratedFDeriv ℝ k (fun y => phaseMean (f y)) x =
      phaseMean (fun s => iteratedFDeriv ℝ k (fun y => f y s) x) :=
  (contDiff_and_iteratedFDeriv_phaseInterval hf 0 1).2 k x

/-- Parameter derivatives commute with subtraction of the phase average. -/
theorem iteratedFDeriv_phaseOscillation {f : P → ℝ → E}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (k : ℕ) (x : P) (s : ℝ) :
    iteratedFDeriv ℝ k (fun y => phaseOscillation (f y) s) x =
      phaseOscillation (fun σ => iteratedFDeriv ℝ k (fun y => f y σ) x) s := by
  have hs : ContDiff ℝ ∞ (fun y => f y s) := hf.comp (contDiff_id.prodMk contDiff_const)
  have hm : ContDiff ℝ ∞ (fun y => phaseMean (f y)) :=
    (contDiff_and_iteratedFDeriv_phaseInterval hf 0 1).1
  unfold phaseOscillation
  change iteratedFDeriv ℝ k ((fun y => f y s) - (fun y => phaseMean (f y))) x = _
  rw [iteratedFDeriv_sub_apply (hs.contDiffAt.of_le (by simp))
    (hm.contDiffAt.of_le (by simp)), iteratedFDeriv_phaseMean hf]

/-- Parameter derivatives commute with the phase primitive, including its
normalization by subtraction of the phase mean: for `f` smooth in the parameter and the phase,
the derivative of order `k` in the parameter of `phasePrimitive (f y) s` is the primitive of
the derivative of order `k` of `f`, at every phase `s`. With `iteratedFDeriv_phaseMean` and
`iteratedFDeriv_phaseOscillation` this is the label half of the commutation behind (D.5). -/
theorem iteratedFDeriv_phasePrimitive {f : P → ℝ → E}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (k : ℕ) (x : P) (s : ℝ) :
    iteratedFDeriv ℝ k (fun y => phasePrimitive (f y) s) x =
      phasePrimitive (fun σ => iteratedFDeriv ℝ k (fun y => f y σ) x) s := by
  let g (y : P) (σ : ℝ) := ∫ z in (0 : ℝ)..σ, f y z
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := contDiff_phaseAnchoredPrimitive hf
  change iteratedFDeriv ℝ k (fun y => phaseOscillation (g y) s) x = _
  rw [iteratedFDeriv_phaseOscillation hg]
  congr 1
  funext σ
  exact (contDiff_and_iteratedFDeriv_phaseInterval hf 0 σ).2 k x

end ParameterIntegration

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every phase derivative of a periodic profile has the same period. -/
theorem periodic_iteratedDeriv_phase {f : ℝ → E} {τ : ℝ}
    (hper : Function.Periodic f τ) (j : ℕ) :
    Function.Periodic (iteratedDeriv j f) τ := by
  have hshift : (fun s => f (s + τ)) = f := funext hper
  intro s
  have h := congrFun (iteratedDeriv_comp_add_const j f τ) s
  rw [hshift] at h
  exact h.symm

variable [CompleteSpace E]

/-- The phase average of a derivative of positive order of a smooth function of period one is
zero. -/
theorem phaseMean_iteratedDeriv_succ {f : ℝ → E}
    (hf : ContDiff ℝ ∞ f) (hper : Function.Periodic f 1) (j : ℕ) :
    phaseMean (iteratedDeriv (j + 1) f) = 0 := by
  apply phaseMean_deriv
    (f := iteratedDeriv j f) (hper := periodic_iteratedDeriv_phase hper j)
  · intro s
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv j (mod_cast ENat.natCast_lt_top j) s).hasDerivAt
  · exact hf.continuous_iteratedDeriv (j + 1) (by simp)

/-- Viewing the phase average as a constant phase field, it commutes with all phase derivatives. -/
theorem iteratedDeriv_phaseMean_const {f : ℝ → E}
    (hf : ContDiff ℝ ∞ f) (hper : Function.Periodic f 1) (j : ℕ) (s : ℝ) :
    iteratedDeriv j (fun _ : ℝ => phaseMean f) s = phaseMean (iteratedDeriv j f) := by
  cases j with
  | zero => simp only [iteratedDeriv_zero]
  | succ j =>
    rw [phaseMean_iteratedDeriv_succ hf hper j]
    simp only [iteratedDeriv_const, Nat.succ_ne_zero, ite_false]

/-- Removing the phase average commutes with all phase derivatives. -/
theorem iteratedDeriv_phaseOscillation_eq {f : ℝ → E}
    (hf : ContDiff ℝ ∞ f) (hper : Function.Periodic f 1) (j : ℕ) :
    iteratedDeriv j (phaseOscillation f) = phaseOscillation (iteratedDeriv j f) := by
  cases j with
  | zero => simp only [iteratedDeriv_zero]
  | succ j =>
    have hd : deriv (phaseOscillation f) = deriv f := by
      funext s
      exact ((hf.differentiable (by simp) s).hasDerivAt.sub_const _).deriv
    rw [iteratedDeriv_succ', hd, ← iteratedDeriv_succ']
    funext s
    rw [phaseOscillation, phaseMean_iteratedDeriv_succ hf hper j, sub_zero]

/-- The normalized periodic primitive commutes with every phase derivative on mean-zero
profiles: for `f` smooth, of period one and of mean zero, the derivative of order `j` of the
primitive with mean zero of `f` is the primitive with mean zero of the derivative of order `j`
of `f`. With `iteratedDeriv_phaseMean_const` and `iteratedDeriv_phaseOscillation_eq` this is
the phase half of the commutation behind (D.5). The proof uses that the derivative of the
primitive is `f` and that a derivative of positive order of a periodic function has mean
zero. -/
theorem iteratedDeriv_phasePrimitive_eq {f : ℝ → E}
    (hf : ContDiff ℝ ∞ f) (hper : Function.Periodic f 1) (hmean : phaseMean f = 0) (j : ℕ) :
    iteratedDeriv j (phasePrimitive f) = phasePrimitive (iteratedDeriv j f) := by
  cases j with
  | zero => simp only [iteratedDeriv_zero]
  | succ j =>
    have hder : deriv (phasePrimitive f) = f :=
      funext fun s => (hasDerivAt_phasePrimitive hf.continuous s).deriv
    have hjder (s : ℝ) : HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f s) s := by
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv j (mod_cast ENat.natCast_lt_top j) s).hasDerivAt
    have hjmean : phaseMean (iteratedDeriv j f) = 0 := by
      cases j with
      | zero => simpa only [iteratedDeriv_zero] using hmean
      | succ k => exact phaseMean_iteratedDeriv_succ hf hper k
    rw [iteratedDeriv_succ', hder, phasePrimitive_deriv hjder
      (hf.continuous_iteratedDeriv (j + 1) (by simp))]
    funext s
    rw [phaseOscillation, hjmean, sub_zero]

end

section MixedJets

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [ProperSpace P] [CompleteSpace E] in
private theorem contDiff_phaseDerivative {f : P → ℝ → E}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiff ℝ ∞ (fun p : P × ℝ => deriv (f p.1) p.2) := by
  have h (p : P × ℝ) : deriv (f p.1) p.2 = fderiv ℝ (Function.uncurry f) p (0, 1) := by
    have hd := (hf.differentiable (by simp) p).hasFDerivAt.comp p.2
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    exact hd.hasDerivAt.deriv
  rw [funext h]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

omit [ProperSpace P] [CompleteSpace E] in
private theorem contDiff_iteratedPhaseDerivative {f : P → ℝ → E}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (j : ℕ) :
    ContDiff ℝ ∞ (fun p : P × ℝ => iteratedDeriv j (f p.1) p.2) := by
  induction j with
  | zero =>
    have h : Function.uncurry f = (fun p : P × ℝ => f p.1 p.2) := by
      funext p
      rcases p with ⟨x, s⟩
      rfl
    simpa only [iteratedDeriv_zero, h] using hf
  | succ j hj =>
    simpa only [iteratedDeriv_succ] using
      contDiff_phaseDerivative (f := fun x => iteratedDeriv j (f x)) hj

/-- Taking the phase derivative first and the parameter derivative second.
The parameter is the label in (D.1), with time held fixed. So `mixedPhaseJet f k j x s` is
`D^k ∂ₛʲ f` at the parameter `x` and the phase `s`, a multilinear map in `k` directions of the
parameter. The terms `ℓᵐ hʲ |∂ₛʲ f|_m` of the norm (D.1) are suprema of its values on
coordinate directions. -/
noncomputable def mixedPhaseJet (f : P → ℝ → E) (k j : ℕ) (x : P) (s : ℝ) :
    P [×k]→L[ℝ] E :=
  iteratedFDeriv ℝ k (fun y => iteratedDeriv j (f y) s) x

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem phaseMean_map (L : E →L[ℝ] F) {g : ℝ → E} (hg : Continuous g) :
    phaseMean (L ∘ g) = L (phaseMean g) :=
  L.intervalIntegral_comp_comm (hg.intervalIntegrable 0 1)

private theorem phaseOscillation_map (L : E →L[ℝ] F) {g : ℝ → E} (hg : Continuous g) (s : ℝ) :
    phaseOscillation (L ∘ g) s = L (phaseOscillation g s) := by
  rw [phaseOscillation, phaseOscillation, L.map_sub, phaseMean_map L hg]
  rfl

private theorem phasePrimitive_map (L : E →L[ℝ] F) {g : ℝ → E} (hg : Continuous g) (s : ℝ) :
    phasePrimitive (L ∘ g) s = L (phasePrimitive g s) := by
  have h : (fun r => ∫ σ in (0 : ℝ)..r, L (g σ)) =
      L ∘ (fun r => ∫ σ in (0 : ℝ)..r, g σ) := by
    funext r
    exact L.intervalIntegral_comp_comm (hg.intervalIntegrable 0 r)
  simpa only [phasePrimitive, Function.comp_def, h] using
    phaseOscillation_map L (intervalIntegral.differentiable_integral_of_continuous hg).continuous s

/-- The constants in (D.5) apply to any fixed linear evaluation of a mixed
jet, including a weighted directional or coordinate derivative. The primitive
estimate requires zero phase mean at every label.
Statement: let `f` be smooth in a parameter and the phase, of period one in the phase, and let
`L` be a bounded linear map on the mixed derivatives of orders `k` in the parameter and `j` in
the phase. Suppose `‖L (D^k ∂ₛʲ f)‖ ≤ M` at the parameter `x` and at every phase. Then at `x` and
every phase `s` the same expression is at most `M` with `f` replaced by its phase average, at
most `2 * M` with `f` replaced by its oscillating part, and, if `f` has mean zero at every
parameter, at most `2 * M` with `f` replaced by its primitive with mean zero. These are the
three estimates of (D.5) for one derivative. Summed over the derivatives of the norm they give
Lemma D.1, which the expansion uses for every source, potential and pressure. The proof
commutes the three operations with the mixed derivative and applies the bounds at order
zero. -/
theorem norm_map_mixedPhaseJet_phaseOps_le {f : P → ℝ → E}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hper : ∀ y, Function.Periodic (f y) 1)
    (k j : ℕ) (x : P) (s : ℝ) (L : (P [×k]→L[ℝ] E) →L[ℝ] F) {M : ℝ}
    (hM : ∀ σ, ‖L (mixedPhaseJet f k j x σ)‖ ≤ M) :
    ‖L (mixedPhaseJet (fun y _ => phaseMean (f y)) k j x s)‖ ≤ M ∧
    ‖L (mixedPhaseJet (fun y => phaseOscillation (f y)) k j x s)‖ ≤ 2 * M ∧
    ((∀ y, phaseMean (f y) = 0) →
      ‖L (mixedPhaseJet (fun y => phasePrimitive (f y)) k j x s)‖ ≤ 2 * M) := by
  let Dj (y : P) := iteratedDeriv j (f y)
  let J := fun σ => mixedPhaseJet f k j x σ
  have hDj : ContDiff ℝ ∞ (Function.uncurry Dj) := contDiff_iteratedPhaseDerivative hf j
  have hfS (y : P) : ContDiff ℝ ∞ (f y) := hf.comp (contDiff_const.prodMk contDiff_id)
  have hJcont : Continuous J :=
    (contDiff_parameter_jet hDj k).continuous.comp (continuous_const.prodMk continuous_id)
  -- the mixed derivative `J`, as a function of the phase, is continuous with period one
  have hJper : Function.Periodic J 1 := by
    intro σ
    have hshift : (fun y => Dj y (σ + 1)) = (fun y => Dj y σ) :=
      funext fun y => periodic_iteratedDeriv_phase (hper y) j σ
    exact congrArg (fun g : P → E => iteratedFDeriv ℝ k g x) hshift
  -- the mixed derivative of the average (of the oscillating part) is that of `J`
  have hmean : mixedPhaseJet (fun y _ => phaseMean (f y)) k j x s = phaseMean J := by
    unfold mixedPhaseJet
    simp_rw [iteratedDeriv_phaseMean_const (hfS _) (hper _)]
    exact iteratedFDeriv_phaseMean hDj k x
  have hosc : mixedPhaseJet (fun y => phaseOscillation (f y)) k j x s = phaseOscillation J s := by
    unfold mixedPhaseJet
    simp_rw [iteratedDeriv_phaseOscillation_eq (hfS _) (hper _)]
    exact iteratedFDeriv_phaseOscillation hDj k x s
  -- the three bounds at order zero, applied to `L ∘ J`
  refine ⟨?_, ?_, fun hzero => ?_⟩
  · rw [hmean, ← phaseMean_map L hJcont]
    exact norm_phaseMean_le (fun σ _ => hM σ)
  · rw [hosc, ← phaseOscillation_map L hJcont]
    exact norm_phaseOscillation_le hM s
  · have hprim : mixedPhaseJet (fun y => phasePrimitive (f y)) k j x s = phasePrimitive J s := by
      unfold mixedPhaseJet
      simp_rw [iteratedDeriv_phasePrimitive_eq (hfS _) (hper _) (hzero _)]
      exact iteratedFDeriv_phasePrimitive hDj k x s
    have hDjZero : (fun y => phaseMean (Dj y)) = (fun _ => (0 : E)) := by
      funext y
      cases j with
      | zero => simpa only [Dj, iteratedDeriv_zero] using hzero y
      | succ n => exact phaseMean_iteratedDeriv_succ (hfS y) (hper y) n
    have hJzero : phaseMean J = 0 := by
      change phaseMean (fun σ => iteratedFDeriv ℝ k (fun y => Dj y σ) x) = 0
      rw [← iteratedFDeriv_phaseMean hDj k x, hDjZero, iteratedFDeriv_fun_zero, Pi.zero_apply]
    have hLJzero : phaseMean (L ∘ J) = 0 := by
      rw [phaseMean_map L hJcont, hJzero, map_zero]
    rw [hprim, ← phasePrimitive_map L hJcont]
    exact norm_phasePrimitive_le (L.continuous.comp hJcont) (fun σ => congrArg L (hJper σ))
      hLJzero (fun σ _ => hM σ) s

/-- Each weighted coordinate term of the finite norm in (D.1) obeys the
phase-operator estimates (D.5). Use fixed label basis directions for `v`.
The weight can include the factor `1 / γ t` since time is held fixed. Statement: under the
hypotheses of `norm_map_mixedPhaseJet_phaseOps_le` on `f`, if the mixed derivative of orders `k`
and `j` of `f`, evaluated in the directions `v` and multiplied by the number `w`, has norm at
most `M` at the parameter `x` and at every phase, then the same quantity is at most `M` for the
phase average of `f`, at most `2 * M` for its oscillating part, and at most `2 * M` for its
primitive with mean zero when `f` has mean zero at every parameter. This is the form that
`hierarchyFiniteWordNorm_phasePrimitive_le` sums over the words of the norm. The proof applies
`norm_map_mixedPhaseJet_phaseOps_le` to the map that evaluates in the directions `v` and
multiplies by `w`. -/
theorem norm_apply_mixedPhaseJet_phaseOps_le {f : P → ℝ → E}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hper : ∀ y, Function.Periodic (f y) 1)
    (k j : ℕ) (x : P) (s w : ℝ) (v : Fin k → P) {M : ℝ}
    (hM : ∀ σ, ‖w • (mixedPhaseJet f k j x σ) v‖ ≤ M) :
    ‖w • (mixedPhaseJet (fun y _ => phaseMean (f y)) k j x s) v‖ ≤ M ∧
    ‖w • (mixedPhaseJet (fun y => phaseOscillation (f y)) k j x s) v‖ ≤ 2 * M ∧
    ((∀ y, phaseMean (f y) = 0) →
      ‖w • (mixedPhaseJet (fun y => phasePrimitive (f y)) k j x s) v‖ ≤ 2 * M) :=
  norm_map_mixedPhaseJet_phaseOps_le hf hper k j x s
    (w • ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => P) E v) hM

end MixedJets

end TorusEuler
