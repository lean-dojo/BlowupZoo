/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Volterra.Convolution
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Pasting solution paths on adjacent intervals

A path on `[0, a]` and a restarted path on `[0, b]` with matching endpoint traces paste into a
continuous path on `[0, a + b]`. The pasted path is the old solution before the restart time and the
restarted solution after it. This is the continuation step behind §6.3.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/

public section

noncomputable section

namespace Euler.TimePathGluing

open Set Euler.VolterraConvolution
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- The adjacent-interval pasting of two clamped paths. -/
@[expose] def glueFunction (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, E)) (v : C(Icc (0 : ℝ) b, E)) (t : ℝ) : E :=
  if t ≤ a then extendPath a ha u t else extendPath b hb v (t - a)

/-- Matching endpoint traces are exactly the equality needed by the clamped pasting. -/
private theorem endpoint_match (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, E)) (v : C(Icc (0 : ℝ) b, E))
    (hmatch : u ⟨a, ha, le_rfl⟩ = v ⟨0, le_rfl, hb⟩) :
    extendPath a ha u a = extendPath b hb v 0 := by
  simpa only [extendPath, projIcc_of_mem ha ⟨ha, le_rfl⟩, projIcc_of_mem hb ⟨le_rfl, hb⟩]
      using hmatch

/-- Matching endpoint traces make the pasted path continuous. -/
private theorem glueFunction_continuous (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, E)) (v : C(Icc (0 : ℝ) b, E))
    (hmatch : u ⟨a, ha, le_rfl⟩ = v ⟨0, le_rfl, hb⟩) : Continuous (glueFunction a b ha hb u v) := by
  apply Continuous.if_le (extendPath_continuous a ha u)
    ((extendPath_continuous b hb v).comp (continuous_id.sub continuous_const)) continuous_id
        continuous_const
  intro t ht
  change t = a at ht
  subst t
  change extendPath a ha u a = extendPath b hb v (a - a)
  rw [sub_self]
  exact endpoint_match a b ha hb u v hmatch

/-- The continuous path on the union of the two adjacent time intervals. -/
@[expose] def gluePath (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, E)) (v : C(Icc (0 : ℝ) b, E))
    (hmatch : u ⟨a, ha, le_rfl⟩ = v ⟨0, le_rfl, hb⟩) : C(Icc (0 : ℝ) (a + b), E) :=
  ⟨fun t ↦ glueFunction a b ha hb u v t.val,
      by exact (glueFunction_continuous a b ha hb u v hmatch).comp continuous_subtype_val⟩

/-- The pasted function preserves the original solution before the restart time. -/
theorem glueFunction_left (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, E)) (v : C(Icc (0 : ℝ) b, E)) (t : ℝ) (ht : t ≤ a) :
    glueFunction a b ha hb u v t = extendPath a ha u t := ite_eq_left ht

/-- The pasted function is the restarted solution after its matching endpoint. -/
theorem glueFunction_right (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, E)) (v : C(Icc (0 : ℝ) b, E))
    (hmatch : u ⟨a, ha, le_rfl⟩ = v ⟨0, le_rfl, hb⟩) (t : ℝ) (ht : a ≤ t) :
    glueFunction a b ha hb u v t = extendPath b hb v (t - a) := by
  by_cases hta : t ≤ a
  · have he : t = a := le_antisymm hta ht
    subst t
    rw [glueFunction_left a b ha hb u v a le_rfl, sub_self]
    exact endpoint_match a b ha hb u v hmatch
  · exact ite_eq_right hta

/-- On the old interval the clamped union path is identical to the old clamped path. -/
theorem gluePath_left (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, E)) (v : C(Icc (0 : ℝ) b, E))
    (hmatch : u ⟨a, ha, le_rfl⟩ = v ⟨0, le_rfl, hb⟩) (t : ℝ) (ht : t ∈ Icc 0 a) :
    extendPath (a + b) (add_nonneg ha hb)
      (gluePath a b ha hb u v hmatch) t = extendPath a ha u t := by
  have htu : t ∈ Icc 0 (a + b) := ⟨ht.1, by linarith [ht.2]⟩
  change glueFunction a b ha hb u v (projIcc 0 (a + b) (add_nonneg ha hb) t).val = _
  rw [projIcc_of_mem (add_nonneg ha hb) htu]
  exact glueFunction_left a b ha hb u v t ht.2

/-- On the new interval the clamped union path is identical to the elapsed-time restart path. -/
theorem gluePath_right (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (u : C(Icc (0 : ℝ) a, E)) (v : C(Icc (0 : ℝ) b, E))
    (hmatch : u ⟨a, ha, le_rfl⟩ = v ⟨0, le_rfl, hb⟩) (t : ℝ) (ht : t ∈ Icc 0 b) :
    extendPath (a + b) (add_nonneg ha hb) (gluePath a b ha hb u v hmatch)
      (a + t) = extendPath b hb v t := by
  have htu : a + t ∈ Icc 0 (a + b) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  change glueFunction a b ha hb u v (projIcc 0 (a + b) (add_nonneg ha hb) (a + t)).val = _
  rw [projIcc_of_mem (add_nonneg ha hb) htu,
      glueFunction_right a b ha hb u v hmatch (a + t) (by linarith [ht.1]), add_sub_cancel_left]

end Euler.TimePathGluing
