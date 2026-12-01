/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import HouLuo.Uniqueness
import CAS.ExactTactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import PDE.Analysis.Calculus.MeanValue.ClosedInterval
import PDE.Analysis.Calculus.Periodic
import PDE.Analysis.Calculus.Transport.MinimumPrinciple

/-!
# Symmetry and sign of the solutions of the Hou–Luo model

Section 4 of Choi, Hou, Kiselev, Luo, Šverák and Yao takes data with `ω₀` and `θ₀ₓ` odd and
nonnegative on the half period `[0, L / 2]`, and says: "Thanks to transport structure of (1.7),
the evolution preserves the assumptions as long as the solution exists." This file proves that
sentence for the solutions of `HouLuo.IsSolution`.

* `HouLuo.IsAdmissible L f g`: the symmetry and sign conditions of the data, for a vorticity `f`
  and a temperature `g`.
* `HouLuo.IsSolution.reflect`: the reflection `(x, t) ↦ (-ω (-x, t), θ (-x, t))` of a solution is
  a solution.
* `HouLuo.IsSolution.odd_even`: a solution from an odd vorticity and an even temperature keeps
  these symmetries. This is uniqueness (`HouLuo.IsSolution.eq_of_initial_eq`) applied to the
  solution and its reflection.
* `HouLuo.IsSolution.isAdmissible`: a solution from data of the class stays in the class. The
  signs come from LeanPDE's minimum principle `PDE.Analysis.Transport.nonneg_of_transport_ineq`
  on the half period,
  whose ends the velocity of an odd periodic vorticity does not move: first for `θ_x`, which
  solves `z_t + u z_x + u_x z = 0`, then for `ω`, which solves `z_t + u z_x = θ_x ≥ 0`.
* `HouLuo.IsSolution.temperature_zero`: the temperature at `x = 0` does not change in time, so
  the normalization `θ (0) = 0` of the paper is preserved.

The paper's list of preserved properties also has the sign of the velocity, `u ≤ 0` on
`[0, L / 2]`: this is `HouLuo.velocity_nonpos` for the vorticity of every time.
-/

@[expose] public noncomputable section

open Set Real Function
open PDE.Analysis (logSinePotential logSinePotential_neg_comp_neg odd_logSinePotential
  periodic_logSinePotential apply_half_eq_zero_of_odd_of_periodic)
open PDE.Analysis.Transport (nonneg_of_transport_ineq)

namespace HouLuo

variable {L T : ℝ} {f g : ℝ → ℝ} {ω θ : ℝ → ℝ → ℝ}

/-- The symmetry and sign conditions of Section 4 of Choi, Hou, Kiselev, Luo, Šverák and Yao, for
a vorticity `f` and a temperature `g`: `f` is odd, `g` is even (for differentiable `g` this says
that `g'` is odd), and `f ≥ 0`, `g' ≥ 0` on the half period `[0, L / 2]`. The period, the
regularity and `I (0) > 0` are not part of the class: the theorems ask for them separately. -/
structure IsAdmissible (L : ℝ) (f g : ℝ → ℝ) : Prop where
  /-- The vorticity is odd. -/
  odd : f.Odd
  /-- The temperature is even. -/
  even : g.Even
  /-- The vorticity is nonnegative on the half period. -/
  nonneg : ∀ x ∈ Icc 0 (L / 2), 0 ≤ f x
  /-- The derivative of the temperature is nonnegative on the half period. -/
  deriv_nonneg : ∀ x ∈ Icc 0 (L / 2), 0 ≤ deriv g x

namespace IsAdmissible

/-- The velocity of an admissible vorticity of period `L` vanishes at `0`. -/
theorem velocity_zero (ha : IsAdmissible L f g) (hper : f.Periodic L) :
    logSinePotential L f 0 = 0 :=
  (odd_logSinePotential hper ha.odd).map_zero

/-- The velocity of an admissible vorticity of period `L` vanishes at `L / 2`. -/
theorem velocity_half (ha : IsAdmissible L f g) (hper : f.Periodic L) :
    logSinePotential L f (L / 2) = 0 :=
  apply_half_eq_zero_of_odd_of_periodic (odd_logSinePotential hper ha.odd)
    (periodic_logSinePotential L f)

/-- The temperature of an admissible pair is nondecreasing on the half period. -/
theorem monotoneOn (ha : IsAdmissible L f g) (hg : Differentiable ℝ g) :
    MonotoneOn g (Icc 0 (L / 2)) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 (L / 2)) hg.continuous.continuousOn
    hg.differentiableOn fun x hx ↦ ha.deriv_nonneg x (interior_subset hx)

end IsAdmissible

namespace IsSolution

/-- The reflection `(x, t) ↦ (-ω (-x, t), θ (-x, t))` of a solution of the Hou–Luo model is a
solution. -/
theorem reflect (h : IsSolution L T ω θ) :
    IsSolution L T (fun x t ↦ -ω (-x) t) (fun x t ↦ θ (-x) t) where
  contDiffOn_vorticity :=
    (h.contDiffOn_vorticity.comp (contDiff_fst.neg.prodMk contDiff_snd).contDiffOn
      fun _ hp ↦ ⟨mem_univ _, And.right hp⟩).neg
  contDiffOn_temperature :=
    h.contDiffOn_temperature.comp (contDiff_fst.neg.prodMk contDiff_snd).contDiffOn
      fun _ hp ↦ ⟨mem_univ _, hp.2⟩
  periodic_vorticity := fun t ht x ↦ by
    have h1 : ω (-x - L) t = ω (-x) t := (h.periodic_vorticity t ht).sub_eq (-x)
    change -ω (-(x + L)) t = -ω (-x) t
    rw [neg_add, ← sub_eq_add_neg, h1]
  periodic_temperature := fun t ht x ↦ by
    have h1 : θ (-x - L) t = θ (-x) t := (h.periodic_temperature t ht).sub_eq (-x)
    change θ (-(x + L)) t = θ (-x) t
    rw [neg_add, ← sub_eq_add_neg, h1]
  vorticity_eq := fun x t ht ↦ by
    have ht' := Ioo_subset_Icc_self ht
    have h1 : deriv (fun s ↦ -ω (-x) s) t =
        -(deriv (θ · t) (-x) - logSinePotential L (ω · t) (-x) * deriv (ω · t) (-x)) :=
      (h.hasDerivAt_vorticity (-x) ht).neg.deriv
    have h2 : logSinePotential L (fun y ↦ -ω (-y) t) x = -logSinePotential L (ω · t) (-x) :=
      logSinePotential_neg_comp_neg (h.periodic_vorticity t ht') x
    have h3 : deriv (fun y ↦ -ω (-y) t) x = deriv (ω · t) (-x) := by
      have e : (fun y ↦ -ω (-y) t) = -fun y ↦ ω (-y) t := rfl
      rw [e, deriv.neg, deriv_comp_neg (ω · t) x, neg_neg]
    have h4 : deriv (fun y ↦ θ (-y) t) x = -deriv (θ · t) (-x) := deriv_comp_neg (θ · t) x
    rw [h1, h2, h3, h4]
    cas
  temperature_eq := fun x t ht ↦ by
    have ht' := Ioo_subset_Icc_self ht
    have h1 : deriv (fun s ↦ θ (-x) s) t =
        -(logSinePotential L (ω · t) (-x) * deriv (θ · t) (-x)) :=
      (h.hasDerivAt_temperature (-x) ht).deriv
    have h2 : logSinePotential L (fun y ↦ -ω (-y) t) x = -logSinePotential L (ω · t) (-x) :=
      logSinePotential_neg_comp_neg (h.periodic_vorticity t ht') x
    have h4 : deriv (fun y ↦ θ (-y) t) x = -deriv (θ · t) (-x) := deriv_comp_neg (θ · t) x
    rw [h1, h2, h4]
    cas

/-- A solution of the Hou–Luo model from an odd vorticity and an even temperature has an odd
vorticity and an even temperature at every time. -/
theorem odd_even (h : IsSolution L T ω θ) (hL : 0 < L) (hω : (ω · 0).Odd) (hθ : (θ · 0).Even)
    {t : ℝ} (ht : t ∈ Icc 0 T) : (ω · t).Odd ∧ (θ · t).Even := by
  have key := eq_of_initial_eq hL h.reflect h
    (fun x ↦ by
      have h1 : ω (-x) 0 = -ω x 0 := hω x
      change -ω (-x) 0 = ω x 0
      cas)
    (fun x ↦ hθ x)
  refine ⟨fun x ↦ ?_, fun x ↦ (key x t ht).2⟩
  have h1 : -ω (-x) t = ω x t := (key x t ht).1
  change ω (-x) t = -ω x t
  cas

/-- **Preservation of the class of the data.** A solution of the Hou–Luo model from data with
`ω₀` odd, `θ₀` even and `ω₀ ≥ 0`, `θ₀ₓ ≥ 0` on `[0, L / 2]` has these properties at every
time. -/
theorem isAdmissible (h : IsSolution L T ω θ) (hL : 0 < L)
    (h₀ : IsAdmissible L (ω · 0) (θ · 0)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsAdmissible L (ω · t) (θ · t) := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · exact h₀
  have hT : 0 < T := ht0.trans_le ht.2
  have hodd : ∀ s ∈ Icc 0 T, (logSinePotential L (ω · s)).Odd := fun s hs ↦
    odd_logSinePotential (h.periodic_vorticity s hs) (h.odd_even hL h₀.odd h₀.even hs).1
  have hu0 : ∀ s ∈ Ioo 0 T, logSinePotential L (ω · s) 0 = 0 := fun s hs ↦
    (hodd s (Ioo_subset_Icc_self hs)).map_zero
  have huL : ∀ s ∈ Ioo 0 T, logSinePotential L (ω · s) (L / 2) = 0 := fun s hs ↦
    apply_half_eq_zero_of_odd_of_periodic (hodd s (Ioo_subset_Icc_self hs))
      (periodic_logSinePotential L _)
  obtain ⟨M, hM⟩ := h.exists_bound hL hT
  have hsub : Icc (0 : ℝ) (L / 2) ×ˢ Icc 0 T ⊆ univ ×ˢ Icc 0 T :=
    prod_mono (subset_univ _) subset_rfl
  have hA : ∀ x ∈ Icc 0 (L / 2), ∀ s ∈ Icc 0 T, 0 ≤ deriv (θ · s) x := by
    refine nonneg_of_transport_ineq (z := fun x s ↦ deriv (θ · s) x)
      (u := fun x s ↦ logSinePotential L (ω · s) x)
      (c := fun x s ↦ logSinePotential L (deriv (ω · s)) x)
      (M := M) ((h.contDiffOn_deriv_temperature hT).continuousOn.mono hsub) ?_ hu0 huL ?_ ?_
      fun x hx ↦ h₀.deriv_nonneg x hx
    · exact fun x _ s hs ↦ (h.hasDerivAt_deriv_temperature hL x hs).differentiableAt
    · exact fun x _ s hs ↦ (abs_le.mp (hM x s (Ioo_subset_Icc_self hs)).2.2.2.2.2).1
    · intro x _ s hs
      change 0 ≤ deriv (fun r ↦ deriv (θ · r) x) s +
        logSinePotential L (ω · s) x * deriv (fun y ↦ deriv (θ · s) y) x +
        logSinePotential L (deriv (ω · s)) x * deriv (θ · s) x
      rw [(h.hasDerivAt_deriv_temperature hL x hs).deriv]
      exact le_of_eq (by cas)
  have hB : ∀ x ∈ Icc 0 (L / 2), ∀ s ∈ Icc 0 T, 0 ≤ ω x s := by
    refine nonneg_of_transport_ineq (z := ω) (u := fun x s ↦ logSinePotential L (ω · s) x)
      (c := fun _ _ ↦ 0) (M := 0) (h.contDiffOn_vorticity.continuousOn.mono hsub) ?_ hu0 huL
      ?_ ?_ fun x hx ↦ h₀.nonneg x hx
    · exact fun x _ s hs ↦ (h.hasDerivAt_vorticity x hs).differentiableAt
    · exact fun _ _ _ _ ↦ neg_zero.le
    · intro x hx s hs
      change 0 ≤ deriv (ω x) s + logSinePotential L (ω · s) x * deriv (ω · s) x + 0 * ω x s
      rw [(h.hasDerivAt_vorticity x hs).deriv]
      have := hA x hx s (Ioo_subset_Icc_self hs)
      cas
  have hsym := h.odd_even hL h₀.odd h₀.even ht
  exact ⟨hsym.1, hsym.2, fun x hx ↦ hB x hx t ht, fun x hx ↦ hA x hx t ht⟩

/-- The velocity of a solution from admissible data vanishes at `x = 0`. -/
theorem velocity_zero (h : IsSolution L T ω θ) (hL : 0 < L)
    (h₀ : IsAdmissible L (ω · 0) (θ · 0)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    logSinePotential L (ω · t) 0 = 0 :=
  (h.isAdmissible hL h₀ ht).velocity_zero (h.periodic_vorticity t ht)

/-- The temperature of a solution from admissible data keeps its value at `x = 0`. -/
theorem temperature_zero (h : IsSolution L T ω θ) (hL : 0 < L)
    (h₀ : IsAdmissible L (ω · 0) (θ · 0)) {t : ℝ} (ht : t ∈ Icc 0 T) : θ 0 t = θ 0 0 := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · rfl
  refine PDE.constantOn_Icc_of_hasDerivAt_zero (ht0.trans_le ht.2)
    (h.contDiffOn_temperature.continuousOn.uncurry_left 0 (mem_univ 0)) (fun s hs ↦ ?_) t ht
  have hd := h.hasDerivAt_temperature 0 hs
  rwa [h.velocity_zero hL h₀ (Ioo_subset_Icc_self hs), zero_mul, neg_zero] at hd

end IsSolution

end HouLuo
