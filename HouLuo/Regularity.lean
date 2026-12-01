/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import HouLuo.Model
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.TangentCone.Real
import PDE.Analysis.Calculus.Periodic
import PDE.Analysis.Calculus.SliceDerivative
import PDE.Analysis.Calculus.SpaceTimeScalar

/-!
# Regularity of the fields of a solution of the Hou–Luo model

Let `ω` and `θ` solve the Hou–Luo model (1.7) of Choi, Hou, Kiselev, Luo, Šverák and Yao on
`[0, T]`, in the class `HouLuo.IsSolution`, and let `u = logSinePotential L ω` be the velocity
(4.1), LeanPDE's periodic log-sine potential of `ω`. The class asks that `ω` is `C¹` and `θ` is
`C²` on the closed slab `ℝ × [0, T]`. This file states what this gives for the fields `ω`, `ω_x`,
`θ_x`, `θ_xx`, `u` and `u_x`, in the form used by the later files.

* Time slices, for `t ∈ [0, T]`: `ω (·, t)` is `C¹` and `θ (·, t)` is `C²`
  (`IsSolution.contDiff_vorticity`, `IsSolution.contDiff_temperature`), `ω_x` and `θ_x` have period
  `L` (`IsSolution.periodic_deriv_vorticity`, `IsSolution.periodic_deriv_temperature`), and the
  velocity is differentiable in `x` with `u_x = logSinePotential L ω_x`
  (`IsSolution.hasDerivAt_velocity`).
* The closed slab, for `T > 0`: `ω_x`, `θ_xx`, `u` and `u_x` are continuous and `θ_x` is `C¹`
  (`IsSolution.continuousOn_deriv_vorticity`, `IsSolution.continuousOn_deriv_deriv_temperature`,
  `IsSolution.continuousOn_velocity`, `IsSolution.continuousOn_velocity_deriv`,
  `IsSolution.contDiffOn_deriv_temperature`), and the six fields are bounded by one constant
  (`IsSolution.exists_bound`).
* Time derivatives, for `0 < t < T`: `ω_t = θ_x - u ω_x` and `θ_t = -u θ_x`, which are (1.7a) and
  (1.7b), and `(θ_x)_t = -(u_x θ_x + u θ_xx)`, the `x`-derivative of (1.7b)
  (`IsSolution.hasDerivAt_vorticity`, `IsSolution.hasDerivAt_temperature`,
  `IsSolution.hasDerivAt_deriv_temperature`).

## References

* K. Choi, T. Y. Hou, A. Kiselev, G. Luo, V. Šverák, and Y. Yao, "On the finite-time blowup of a
  one-dimensional model for the three-dimensional axisymmetric Euler equations", *Comm. Pure
  Appl. Math.* 70 (2017), no. 11, 2218-2243; numbering of arXiv:1407.4776v2, (1.7) and (4.1).
  <https://doi.org/10.1002/cpa.21697> <https://arxiv.org/abs/1407.4776v2>
-/

@[expose] public noncomputable section

open Set Real Function
open PDE.Analysis (logSinePotential continuousOn_logSinePotential hasDerivAt_logSinePotential
  periodic_logSinePotential contDiff_slice contDiffOn_deriv_slice
  contDiffAt_of_contDiffOn_of_mem_nhds exists_norm_le_of_periodic)

namespace HouLuo

namespace IsSolution

variable {L T : ℝ} {ω θ : ℝ → ℝ → ℝ}

/-- Every time slice of the vorticity of a solution is `C¹`. -/
theorem contDiff_vorticity (h : IsSolution L T ω θ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ 1 (ω · t) :=
  contDiff_slice h.contDiffOn_vorticity ht

/-- Every time slice of the temperature of a solution is `C²`. -/
theorem contDiff_temperature (h : IsSolution L T ω θ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ 2 (θ · t) :=
  contDiff_slice h.contDiffOn_temperature ht

/-- The spatial derivative `ω_x` of the vorticity is continuous on the closed slab. -/
theorem continuousOn_deriv_vorticity (h : IsSolution L T ω θ) (hT : 0 < T) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (ω · p.2) p.1) (univ ×ˢ Icc 0 T) :=
  (contDiffOn_deriv_slice h.contDiffOn_vorticity (uniqueDiffOn_Icc hT)
    (zero_add 1).le).continuousOn

/-- The spatial derivative `θ_x` of the temperature is `C¹` on the closed slab. -/
theorem contDiffOn_deriv_temperature (h : IsSolution L T ω θ) (hT : 0 < T) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ deriv (θ · p.2) p.1) (univ ×ˢ Icc 0 T) :=
  contDiffOn_deriv_slice h.contDiffOn_temperature (uniqueDiffOn_Icc hT) one_add_one_eq_two.le

/-- The second spatial derivative `θ_xx` of the temperature is continuous on the closed slab. -/
theorem continuousOn_deriv_deriv_temperature (h : IsSolution L T ω θ) (hT : 0 < T) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ deriv (θ · p.2) y) p.1) (univ ×ˢ Icc 0 T) :=
  (contDiffOn_deriv_slice (h.contDiffOn_deriv_temperature hT) (uniqueDiffOn_Icc hT)
    (zero_add 1).le).continuousOn

/-- The spatial derivative `ω_x` of the vorticity has period `L`. -/
theorem periodic_deriv_vorticity (h : IsSolution L T ω θ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (deriv (ω · t)).Periodic L :=
  (h.periodic_vorticity t ht).deriv

/-- The spatial derivative `θ_x` of the temperature has period `L`. -/
theorem periodic_deriv_temperature (h : IsSolution L T ω θ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (deriv (θ · t)).Periodic L :=
  (h.periodic_temperature t ht).deriv

/-- The velocity `u` is continuous on the closed slab. -/
theorem continuousOn_velocity (h : IsSolution L T ω θ) (hL : 0 < L) :
    ContinuousOn (fun p : ℝ × ℝ ↦ logSinePotential L (ω · p.2) p.1) (univ ×ˢ Icc 0 T) :=
  continuousOn_logSinePotential hL isCompact_Icc h.contDiffOn_vorticity.continuousOn
    h.periodic_vorticity

/-- The velocity `logSinePotential L ω_x` of the spatial derivative of the vorticity, which is
`u_x`, is continuous on the closed slab. -/
theorem continuousOn_velocity_deriv (h : IsSolution L T ω θ) (hL : 0 < L) (hT : 0 < T) :
    ContinuousOn (fun p : ℝ × ℝ ↦ logSinePotential L (deriv (ω · p.2)) p.1) (univ ×ˢ Icc 0 T) :=
  continuousOn_logSinePotential (F := fun x t ↦ deriv (ω · t) x) hL isCompact_Icc
    (h.continuousOn_deriv_vorticity hT) fun _ ht ↦ h.periodic_deriv_vorticity ht

/-- The velocity is differentiable in space, with derivative `u_x = logSinePotential L ω_x`. -/
theorem hasDerivAt_velocity (h : IsSolution L T ω θ) (hL : 0 < L) {t : ℝ} (ht : t ∈ Icc 0 T)
    (x : ℝ) : HasDerivAt (logSinePotential L (ω · t)) (logSinePotential L (deriv (ω · t)) x) x :=
  hasDerivAt_logSinePotential hL (h.contDiff_vorticity ht) (h.periodic_vorticity t ht) x

/-- The vorticity equation (1.7a): for `0 < t < T` the vorticity is differentiable in time, with
`ω_t = θ_x - u ω_x`. -/
theorem hasDerivAt_vorticity (h : IsSolution L T ω θ) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (ω x) (deriv (θ · t) x - logSinePotential L (ω · t) x * deriv (ω · t) x) t := by
  have hd := ((contDiffAt_of_contDiffOn_of_mem_nhds h.contDiffOn_vorticity x
    (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero).comp t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)).differentiableAt
  exact hd.hasDerivAt.congr_deriv (eq_sub_of_add_eq (h.vorticity_eq x t ht))

/-- The temperature equation (1.7b): for `0 < t < T` the temperature is differentiable in time,
with `θ_t = -u θ_x`. -/
theorem hasDerivAt_temperature (h : IsSolution L T ω θ) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (θ x) (-(logSinePotential L (ω · t) x * deriv (θ · t) x)) t := by
  have hd := ((contDiffAt_of_contDiffOn_of_mem_nhds h.contDiffOn_temperature x
    (Icc_mem_nhds ht.1 ht.2)).differentiableAt two_ne_zero).comp t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)).differentiableAt
  exact hd.hasDerivAt.congr_deriv (eq_neg_of_add_eq_zero_left (h.temperature_eq x t ht))

/-- The `x`-derivative of the temperature equation (1.7b): for `0 < t < T` the derivative `θ_x`
is differentiable in time, with `(θ_x)_t = -(u_x θ_x + u θ_xx)`. -/
theorem hasDerivAt_deriv_temperature (h : IsSolution L T ω θ) (hL : 0 < L) (x : ℝ) {t : ℝ}
    (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s ↦ deriv (θ · s) x)
      (-(logSinePotential L (deriv (ω · t)) x * deriv (θ · t) x +
        logSinePotential L (ω · t) x * deriv (fun y ↦ deriv (θ · t) y) x)) t := by
  have ht' : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hθt : (fun y ↦ deriv (θ y) t) = fun y ↦ -(logSinePotential L (ω · t) y * deriv (θ · t) y) :=
    funext fun y ↦ (h.hasDerivAt_temperature y ht).deriv
  have hprod := ((h.hasDerivAt_velocity hL ht' x).fun_mul
    ((h.contDiff_temperature ht').differentiable_deriv_two x).hasDerivAt).fun_neg
  have hmixed := PDE.Analysis.Calculus.hasDerivAt_spatial_deriv
    (contDiffAt_of_contDiffOn_of_mem_nhds h.contDiffOn_temperature x (Icc_mem_nhds ht.1 ht.2))
  rw [hθt] at hmixed
  exact hmixed.congr_deriv hprod.deriv

/-- The fields `ω`, `ω_x`, `θ_x`, `θ_xx`, `u` and `u_x` of a solution are bounded on the closed
slab by one constant. -/
theorem exists_bound (h : IsSolution L T ω θ) (hL : 0 < L) (hT : 0 < T) :
    ∃ M, ∀ x, ∀ t ∈ Icc 0 T, |ω x t| ≤ M ∧ |deriv (ω · t) x| ≤ M ∧ |deriv (θ · t) x| ≤ M ∧
      |deriv (fun y ↦ deriv (θ · t) y) x| ≤ M ∧ |logSinePotential L (ω · t) x| ≤ M ∧
      |logSinePotential L (deriv (ω · t)) x| ≤ M := by
  obtain ⟨M₁, h₁⟩ := exists_norm_le_of_periodic hL.ne' isCompact_Icc
    h.contDiffOn_vorticity.continuousOn h.periodic_vorticity
  obtain ⟨M₂, h₂⟩ := exists_norm_le_of_periodic (f := fun x t ↦ deriv (ω · t) x) hL.ne'
    isCompact_Icc (h.continuousOn_deriv_vorticity hT) fun _ ht ↦ h.periodic_deriv_vorticity ht
  obtain ⟨M₃, h₃⟩ := exists_norm_le_of_periodic (f := fun x t ↦ deriv (θ · t) x) hL.ne'
    isCompact_Icc (h.contDiffOn_deriv_temperature hT).continuousOn
    fun _ ht ↦ h.periodic_deriv_temperature ht
  obtain ⟨M₄, h₄⟩ := exists_norm_le_of_periodic
    (f := fun x t ↦ deriv (fun y ↦ deriv (θ · t) y) x) hL.ne' isCompact_Icc
    (h.continuousOn_deriv_deriv_temperature hT)
    fun _ ht ↦ (h.periodic_deriv_temperature ht).deriv
  obtain ⟨M₅, h₅⟩ := exists_norm_le_of_periodic (f := fun x t ↦ logSinePotential L (ω · t) x)
    hL.ne' isCompact_Icc (h.continuousOn_velocity hL) fun t _ ↦ periodic_logSinePotential L (ω · t)
  obtain ⟨M₆, h₆⟩ := exists_norm_le_of_periodic
    (f := fun x t ↦ logSinePotential L (deriv (ω · t)) x) hL.ne' isCompact_Icc
    (h.continuousOn_velocity_deriv hL hT) fun t _ ↦ periodic_logSinePotential L (deriv (ω · t))
  refine ⟨max M₁ (max M₂ (max M₃ (max M₄ (max M₅ M₆)))), fun x t ht ↦ ?_⟩
  simp only [le_max_iff]
  exact ⟨.inl (h₁ x t ht), .inr (.inl (h₂ x t ht)), .inr (.inr (.inl (h₃ x t ht))),
    .inr (.inr (.inr (.inl (h₄ x t ht)))), .inr (.inr (.inr (.inr (.inl (h₅ x t ht))))),
    .inr (.inr (.inr (.inr (.inr (h₆ x t ht)))))⟩

end IsSolution

end HouLuo
