/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.OrderClosed

/-!
# Extending one-sided derivatives off a closed interval

A function with one-sided derivatives on `[0, T]` extends to all of `ℝ` with ordinary derivatives at
every point of `[0, T]`. The extension continues `f` by affine tails whose slopes are the endpoint
derivatives. This lets the solution paths of the local theory in §5.1, which live on closed time
intervals, be differentiated with the whole-line calculus.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace Euler.ClosedIntervalDerivativeExtension

open Set Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The extension of `f` from `[0, T]` by the affine tails `f 0 + t g₀` for `t ≤ 0` and `f T +
(t - T) gT` for `t ≥ T`. -/
def affineExtension (f : ℝ → E) (g₀ gT : E) (T t : ℝ) : E :=
  if t < 0 then f 0 + t • g₀ else if T < t then f T + (t - T) • gT else f t

/-- The extension agrees with `f` on `[0, T]`. -/
private theorem affineExtension_eq {f : ℝ → E} {g₀ gT : E} {T t : ℝ}
    (ht : t ∈ Icc 0 T) : affineExtension f g₀ gT T t = f t := by
  simp only [affineExtension, not_lt.mpr ht.1, not_lt.mpr ht.2, ite_false]

/-- Left of zero the extension is the affine tail with slope `g₀`. -/
private theorem affineExtension_eq_left {f : ℝ → E} {g₀ gT : E} {T t : ℝ}
    (hT : 0 ≤ T) (ht : t ≤ 0) : affineExtension f g₀ gT T t = f 0 + t • g₀ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [affineExtension, not_lt.mpr hT]
  · simp only [affineExtension, ht, ite_true]

/-- Right of `T` the extension is the affine tail with slope `gT`. -/
private theorem affineExtension_eq_right {f : ℝ → E} {g₀ gT : E} {T t : ℝ}
    (hT : 0 ≤ T) (ht : T ≤ t) : affineExtension f g₀ gT T t = f T + (t - T) • gT := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [affineExtension, not_lt.mpr hT]
  · simp only [affineExtension, not_lt.mpr (hT.trans ht.le), ht, ite_false, ite_true]

/-- No continuity of the derivative is needed: the matching endpoint slopes
and the one-sided derivative suffice. -/
private theorem affineExtension_hasDerivAt {f g : ℝ → E} {T t : ℝ}
    (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (hf : HasDerivWithinAt f (g t) (Icc 0 T) t) :
    HasDerivAt (affineExtension f (g 0) (g T) T) (g t) t := by
  have hwithin : HasDerivWithinAt (affineExtension f (g 0) (g T) T) (g t) (Icc 0 T) t :=
    hf.congr_of_mem (fun _ hs ↦ affineExtension_eq hs) ht
  by_cases ht0 : t = 0
  · subst t
    have hleft : HasDerivAt (fun s : ℝ ↦ f 0 + s • g 0) (g 0) 0 := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const (g 0)).const_add (f 0)
    have hl := hleft.hasDerivWithinAt.congr_of_mem
      (fun s (hs : s ∈ Iic (0:ℝ)) ↦ affineExtension_eq_left (gT := g T) hT.le hs) self_mem_Iic
    have hr := hwithin.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hT)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  · by_cases htT : t = T
    · subst t
      have hright : HasDerivAt (fun s : ℝ ↦ f T + (s - T) • g T) (g T) T := by
        simpa only [one_smul, id_eq]
            using (((hasDerivAt_id T).sub_const T).smul_const (g T)).const_add (f T)
      have hr := hright.hasDerivWithinAt.congr_of_mem
        (fun s (hs : s ∈ Ici T) ↦ affineExtension_eq_right (g₀ := g 0) hT.le hs) self_mem_Ici
      have hl := hwithin.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hT)
      simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
    · exact hwithin.hasDerivAt (Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm ht0))
        (lt_of_le_of_ne ht.2 htT))

/-- One-sided derivatives on a nondegenerate closed interval come from a function with ordinary
derivatives there. -/
theorem exists_extension {f g : ℝ → E} {T : ℝ} (hT : 0 < T)
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (g t) (Icc 0 T) t) :
    ∃ F : ℝ → E, EqOn F f (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivAt F (g t) t := by
  refine ⟨affineExtension f (g 0) (g T) T, fun _ ht ↦ affineExtension_eq ht, ?_⟩
  intro t ht
  exact affineExtension_hasDerivAt hT ht (hf t ht)

end Euler.ClosedIntervalDerivativeExtension
