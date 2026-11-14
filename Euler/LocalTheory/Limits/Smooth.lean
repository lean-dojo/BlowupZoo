/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Sobolev.Tower

/-!
# Smooth limits of smooth field paths

A Cauchy sequence of smooth `L²` field paths with uniform bounds in every Sobolev order has a
single smooth limit path. Every tensor jet of the limit is continuous in time and is the
strong limit of the corresponding jets of the sequence. Tensor norms converge, so uniform
bounds pass to the limit. `SmoothLimitData` packages the limit and these facts for the
Euler limit constructions of §5.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open Set Filter MeasureTheory ContinuousLinearMap EulerLpTranslation
  EulerLpTranslation.SmoothL2Field Euler.MeanOrdinaryLift Euler.MeanSmoothRepresentative
  Euler.SmoothFieldSobolevTime Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
open scoped ContDiff Topology

variable {T : ℝ}

/-- The `n`-th jet of a smooth field path, as a continuous `L²` path. -/
@[expose] def jetPath (A : Icc (0 : ℝ) T → SmoothL2Field ℝ^3)
    (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n)) (n : ℕ) :
    C(Icc (0 : ℝ) T, Lp (ℝ^3 [×n]→L[ℝ] ℝ^3) 2 (volume : Measure ℝ^3)) :=
  ⟨fun t ↦ (A t).jetLp n, hA n⟩

/-- A smooth limit of a sequence of field paths, with jet convergence at every order. -/
structure SmoothLimitData (A : ℕ → Icc (0 : ℝ) T → SmoothL2Field ℝ^3)
    (hA : ∀ k n, Continuous (fun t ↦ (A k t).jetLp n)) where
  /-- The limit, with its Sobolev realizations of every order. -/
  tower : SobolevTower T
  /-- The field paths converge to the limit in `C([0,T], L²)`. -/
  value_convergence : Tendsto (fun k ↦ fieldPath (A k) (hA k)) atTop (𝓝 tower.field)
  /-- The Sobolev paths converge to the limit at every order. -/
  sobolev_convergence : ∀ q,
    Tendsto (fun k ↦ sobolevPath (A k) (hA k) q) atTop (𝓝 (tower.realization q))

/-- A Cauchy sequence of field paths with uniform bounds of every order has a smooth limit. -/
theorem nonempty_smoothLimitData (hT : 0 ≤ T)
    (A : ℕ → Icc (0 : ℝ) T → SmoothL2Field ℝ^3)
    (hA : ∀ k n, Continuous (fun t ↦ (A k t).jetLp n))
    (hb : ∀ q, ∃ M : ℝ, ∀ k t, tensorNorm q (A k t) ≤ M)
    (h0 : CauchySeq (fun k ↦ fieldPath (A k) (hA k))) : Nonempty (SmoothLimitData A hA) := by
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete h0
  choose v hv using exists_sobolevPath_limit hT A hA hb h0
  have he (q : ℕ) : (valueOperator 1 q).compLeftContinuous ℝ (Icc (0 : ℝ) T) (v q) =
      ordinaryLift.toContinuousLinearMap.compLeftContinuous ℝ (Icc (0 : ℝ) T) u := by
    let L := (valueOperator 1 q).compLeftContinuous ℝ (Icc (0 : ℝ) T)
    let R := ordinaryLift.toContinuousLinearMap.compLeftContinuous ℝ (Icc (0 : ℝ) T)
    have hleft := (L.continuous.tendsto (v q)).comp (hv q)
    have hright := (R.continuous.tendsto u).comp hu
    have heq : (fun k ↦ L (sobolevPath (A k) (hA k) q)) =
        fun k ↦ R (fieldPath (A k) (hA k)) := by
      funext k
      apply ContinuousMap.ext
      intro t
      exact ordinarySobolev_value q (A k t).toLp (A k t).translation_contDiff
    simp only [Function.comp_def] at hleft
    rw [heq] at hleft
    exact tendsto_nhds_unique hleft hright
  let B : SobolevTower T := {
    field := u
    realization := v
    value_eq := fun q t ↦ congrArg (fun p : C(Icc (0 : ℝ) T, LiftL2 1) ↦ p t) (he q) }
  exact ⟨⟨B, hu, hv⟩⟩

/-- A chosen smooth limit of a Cauchy sequence of uniformly bounded field paths. -/
def smoothLimitData (hT : 0 ≤ T)
    (A : ℕ → Icc (0 : ℝ) T → SmoothL2Field ℝ^3)
    (hA : ∀ k n, Continuous (fun t ↦ (A k t).jetLp n))
    (hb : ∀ q, ∃ M : ℝ, ∀ k t, tensorNorm q (A k t) ≤ M)
    (h0 : CauchySeq (fun k ↦ fieldPath (A k) (hA k))) : SmoothLimitData A hA :=
  Classical.choice (nonempty_smoothLimitData hT A hA hb h0)

namespace SmoothLimitData

variable {A : ℕ → Icc (0 : ℝ) T → SmoothL2Field ℝ^3}
  {hA : ∀ k n, Continuous (fun t ↦ (A k t).jetLp n)} (L : SmoothLimitData A hA)

/-- The limit field at time `t`. -/
abbrev field (t : Icc (0 : ℝ) T) : SmoothL2Field ℝ^3 := L.tower.smoothField t

/-- The jets of the limit field are continuous in time. -/
theorem field_continuous (n : ℕ) : Continuous (fun t ↦ (L.field t).jetLp n) :=
  L.tower.smoothField_jet_continuous n

/-- The field path of the limit is the limit path of the tower. -/
private theorem fieldPath_eq : fieldPath L.field L.field_continuous = L.tower.field := by
  apply ContinuousMap.ext
  exact L.tower.smoothField_toLp

/-- The field paths converge to the limit field path. -/
theorem fieldPath_convergence :
    Tendsto (fun k ↦ fieldPath (A k) (hA k)) atTop (𝓝 (fieldPath L.field L.field_continuous)) := by
  rw [L.fieldPath_eq]
  exact L.value_convergence

/-- The `n`-th jet paths converge to that of the limit. -/
theorem jetPath_convergence (n : ℕ) :
    Tendsto (fun k ↦ jetPath (A k) (hA k) n) atTop (𝓝 (jetPath L.field L.field_continuous n)) := by
  let C := (ordinaryTensorOperator n).compLeftContinuous ℝ (Icc (0 : ℝ) T)
  have h := (C.continuous.tendsto (L.tower.realization n)).comp (L.sobolev_convergence n)
  have ha (k : ℕ) : C (sobolevPath (A k) (hA k) n) = jetPath (A k) (hA k) n := by
    apply ContinuousMap.ext
    intro t
    exact ordinaryTensorOperator_apply (A k t) n
  have hb : C (L.tower.realization n) = jetPath L.field L.field_continuous n := by
    apply ContinuousMap.ext
    exact L.tower.tensorOperator_realization n
  simpa only [Function.comp_def, ha, hb] using h

/-- At each time the `n`-th jets converge to that of the limit. -/
theorem jet_convergence (n : ℕ) (t : Icc (0 : ℝ) T) :
    Tendsto (fun k ↦ (A k t).jetLp n) atTop (𝓝 ((L.field t).jetLp n)) :=
  ((ContinuousMap.evalCLM ℝ t).continuous.tendsto _).comp (L.jetPath_convergence n)

/-- At each time the `L²` classes converge to that of the limit. -/
theorem toLp_convergence (t : Icc (0 : ℝ) T) :
    Tendsto (fun k ↦ (A k t).toLp) atTop (𝓝 ((L.field t).toLp)) :=
  ((ContinuousMap.evalCLM ℝ t).continuous.tendsto _).comp L.fieldPath_convergence

/-- At each time the tensor norms converge to that of the limit. -/
private theorem tensorNorm_convergence (q : ℕ) (t : Icc (0 : ℝ) T) :
    Tendsto (fun k ↦ tensorNorm q (A k t)) atTop (𝓝 (tensorNorm q (L.field t))) :=
  tendsto_finsetSum _ (fun n _ ↦ (L.jet_convergence n t).norm)

/-- A uniform tensor norm bound passes to the limit. -/
theorem tensorNorm_bound (q : ℕ) (M : ℝ)
    (hb : ∀ k t, tensorNorm q (A k t) ≤ M) (t : Icc (0 : ℝ) T) :
    tensorNorm q (L.field t) ≤ M :=
  le_of_tendsto (L.tensorNorm_convergence q t) (Eventually.of_forall (fun k ↦ hb k t))

end SmoothLimitData
end EulerOrdinarySobolev
