/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Divergent improper integrals of nonnegative functions

If the partial integrals `∫₀^S f` of a nonnegative locally integrable function are unbounded as `S ↑
T`, then the extended integral of `f` over `[0, T)` is infinite. The statement keeps local
integrability explicit, so no totalized real integral stands in for the improper integral. The
continuation criterion uses this for the time integral of the vorticity norm in §6.3.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/

public section

noncomputable section

namespace Euler.NonnegativeImproperIntegral

open Set MeasureTheory
open scoped ENNReal

/-- A partial integral of a nonnegative function is at most its extended integral over `[0, T)`. -/
private theorem ofReal_partial_le_lintegral (f : ℝ → ℝ) {S T : ℝ}
    (hS : 0 ≤ S) (hST : S < T) (hf : IntervalIntegrable f volume 0 S)
    (hnonneg : ∀ x ∈ Ioc (0 : ℝ) S, 0 ≤ f x) :
    ENNReal.ofReal (∫ x in (0 : ℝ)..S, f x) ≤
      ∫⁻ x in Ico (0 : ℝ) T, ENNReal.ofReal (f x) := by
  rw [intervalIntegral.integral_of_le hS,
    ofReal_integral_eq_lintegral_ofReal hf.1
      (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg)]
  exact lintegral_mono_set (fun _ hx ↦ ⟨hx.1.le, hx.2.trans_lt hST⟩)

/-- Unbounded partial integrals force the extended integral over `[0, T)` to be infinite. -/
theorem lintegral_eq_top_of_unbounded_partials (f : ℝ → ℝ) (T : ℝ)
    (hf : ∀ S : ℝ, 0 < S → S < T → IntervalIntegrable f volume 0 S)
    (hnonneg : ∀ x ∈ Ico (0 : ℝ) T, 0 ≤ f x)
    (hunbounded : ∀ K : ℝ, ∃ S : ℝ, 0 < S ∧ S < T ∧
      K < ∫ x in (0 : ℝ)..S, f x) :
    (∫⁻ x in Ico (0 : ℝ) T, ENNReal.ofReal (f x))=⊤ := by
  by_contra hfinite
  obtain ⟨S, hS, hST, hK⟩ := hunbounded
    (∫⁻ x in Ico (0 : ℝ) T, ENNReal.ofReal (f x)).toReal
  have hb := ofReal_partial_le_lintegral f hS.le hST (hf S hS hST)
    (fun x hx ↦ hnonneg x ⟨hx.1.le, hx.2.trans_lt hST⟩)
  exact (not_lt_of_ge hb) ((ENNReal.lt_ofReal_iff_toReal_lt hfinite).mpr hK)

end Euler.NonnegativeImproperIntegral
