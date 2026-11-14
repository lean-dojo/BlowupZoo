/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Correction.Regularized.EnergyFamily
import Euler.Analysis.Time.Weak.ForcingRepresentative

/-!
# Representatives of the limiting word forcing

The limiting forcing of each derivative word is first obtained as an element of `L²` in time. It
agrees almost everywhere with the pointwise forcing built from the mild solution, for each word, for
the whole family, and for the weighted sum entering the energy inequality (3.55).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.RegularizedForcingRepresentative

open MeasureTheory Set Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.MildTopWord
  Euler.RegularizedForcingWord Euler.RegularizedEnergyFamily Euler.TimeFamily Euler.TimeLp
  Euler.VolterraConvolution Euler.WeightedForcingTime Euler.FiniteMetricEnergy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The limiting word forcing has exactly the differentiated-source plus transport plus pressure
representative. -/
private theorem forcingWordTime_ae {q m : ℕ} (hm : m ≤ q + 1) (w : Fin m → Fin 4) (T : ℝ)
    (hT : 0 ≤ T) (A : C(Icc (0 : ℝ) T, SobolevSpace period 1 →L[ℝ] LiftL2 period))
    (G : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (U : TimeLp T (SobolevSpace period (2 + q))) (F P : TimeLp T (SobolevSpace period (q + 1))) :
    (forcingWordTime period hm w T hT A G U F P : ℝ → LiftL2 period) =ᵐ[timeMeasure T]
      fun t ↦ word period (F t) hm w + A (projIcc 0 T hT t)
        (boundedWordBlock period 1 m (by omega : 1 + m ≤ 2 + q) w (U t)) +
        G (projIcc 0 T hT t) (word period (P t) hm w) := by
  exact timeLinearForcing_ae T hT
    (wordOperator period (⟨⟨m, Nat.lt_succ_of_le hm⟩, w⟩ : SobolevWord (q + 1)))
    (boundedWordBlock period 1 m (by omega : 1 + m ≤ 2 + q) w) A G U F P

/-- The limiting finite family has its word forcing at every component almost everywhere. -/
theorem forcingFamilyTime_ae {α β : Type*} [Fintype β] {q : ℕ}
    (d : α → β → ℕ) (w : ∀ i j, Fin (d i j) → Fin 4) (hd : ∀ i j, d i j ≤ q + 1)
    (T : ℝ) (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, SobolevSpace period 1 →L[ℝ] LiftL2 period))
    (G : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (U : TimeLp T (SobolevSpace period (2 + q))) (F P : TimeLp T (SobolevSpace period (q + 1)))
    (i : α) :
    (forcingFamilyTime period d w hd T hT A G U F P i : ℝ → β → LiftL2 period) =ᵐ[timeMeasure T]
      fun t j ↦ word period (F t) (hd i j) (w i j) + A (projIcc 0 T hT t)
        (boundedWordBlock period 1 (d i j) (by have := hd i j; omega : 1 + d i j ≤ 2 + q) (w i j)
            (U t)) +
        G (projIcc 0 T hT t) (word period (P t) (hd i j) (w i j)) := by
  filter_upwards [familyTime_ae T (fun j ↦ forcingWordTime period (hd i j) (w i j) T hT A G U F P),
    ae_all_iff.mpr
        (fun j ↦ forcingWordTime_ae period (hd i j) (w i j) T hT A G U F P)] with t h1 h2
  change familyTime T _ t = _
  rw [h1]
  exact funext h2

/-- The limiting weighted forcing is the finite sum of norms of the differentiated PDE forcing. -/
theorem weighted_forcing_ae {α β : Type*} [Fintype α] [Fintype β] {q : ℕ}
    (d : α → β → ℕ) (w : ∀ i j, Fin (d i j) → Fin 4) (hd : ∀ i j, d i j ≤ q + 1)
    (T : ℝ) (hT : 0 ≤ T) (weights : α → C(Icc (0 : ℝ) T, ℝ))
    (A : C(Icc (0 : ℝ) T, SobolevSpace period 1 →L[ℝ] LiftL2 period))
    (G : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (U : TimeLp T (SobolevSpace period (2 + q))) (F P : TimeLp T (SobolevSpace period (q + 1))) :
    (weightedForcingTime T hT weights (forcingFamilyTime period d w hd T hT A G U F P) : ℝ → ℝ)
      =ᵐ[timeMeasure T]
      fun t ↦ ∑ i, extendPath T hT (weights i) t * familyNorm (fun j ↦
        word period (F t) (hd i j) (w i j) + A (projIcc 0 T hT t)
          (boundedWordBlock period 1 (d i j) (by have := hd i j; omega : 1 + d i j ≤ 2 + q) (w i j)
              (U t)) +
          G (projIcc 0 T hT t) (word period (P t) (hd i j) (w i j))) := by
  filter_upwards [weightedForcingTime_ae T hT weights
      (forcingFamilyTime period d w hd T hT A G U F P),
    ae_all_iff.mpr (fun i ↦ forcingFamilyTime_ae period d w hd T hT A G U F P i)] with t h1 h2
  rw [h1]
  exact Finset.sum_congr rfl (fun i _ ↦ congrArg (fun v : β → LiftL2 period ↦
    extendPath T hT (weights i) t * familyNorm v) (h2 i))

end Euler.RegularizedForcingRepresentative
