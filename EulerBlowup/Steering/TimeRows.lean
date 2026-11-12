/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.ParamLinearOp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import PDE.Analysis.Calculus.SpaceTime.TimeFirst

public import EulerBlowup.Steering.TimeRows.Expansion
import BoussinesqBlowup.Layer.Iteration.ErrorRows.EnvelopeScale
import BoussinesqBlowup.Layer.Velocity
import BoussinesqBlowup.Layer.Velocity.Expansion
public import EulerBlowup.Geometry.Ledger

/-!
# Time rows of the steering flow

Under `SteerTimeDataKin`, every time derivative of the steering velocity `vSt` and vorticity `omSt`
has `C^k` norm at most a constant times `Ψb (1 + Ψb) (1 + Xb) ^ (j + 1) (1 + G)`
(`steer_timeRows_kin`). The same holds for the steering force `fPhiSt` and for the vorticity
residual `Tower.rSteer`, which also carries the torque term `C (1 + G) ^ 2`
(`steer_timeRows_kinRes`). The helpers commute time and space derivatives of jointly smooth fields
(the `_s_pot_9_aux` family). The expansion of the time derivatives and the rows of `vSt` and `omSt`
are in `EulerBlowup.Steering.TimeRows.Expansion`.

## The step: the stirring flow on the ring

The second step builds the steering flow of the ring tower, the ring version of the planar steering
flow, and bounds its time derivatives.

### Main definitions of the step

* `EulerBlowup.Ring.ReducedSystem.SteerCutoff`: the cutoff of the steering stream function.
* `EulerBlowup.Ring.ReducedSystem.vSt`: the steering velocity `-r⁻¹ ∇^⊥ PsiSt`, where the stream
  function `PsiSt` is `-ψ' r_c` times the planar steering profile centred at the node.
* `EulerBlowup.Ring.ReducedSystem.fPhiSt`: the azimuthal force `vSt · ∇Γ̄ / r` that keeps the
  background swirl steady under the stir.
* `EulerBlowup.Ring.ReducedSystem.SteerTimeDataKin`: a smooth steering angle and node path with
  bounded derivatives.

### Main results of the step

* `EulerBlowup.Ring.ReducedSystem.vSt_localized_divFree`: the steering velocity is smooth, vanishes
  outside the disc of radius `R₀` about the node and is incompressible in the ring sense; its lift
  to `R3` is axisymmetric, smooth, divergence free and compactly supported.
* `EulerBlowup.Ring.ReducedSystem.vSt_eq_rotation_near_node`: near the node the steering velocity is
  the planar rotation `ψ' J x` weighted by `r_c / r`.
* `EulerBlowup.Ring.ReducedSystem.steer_timeRows_kin`: under `SteerTimeDataKin`, the `j`-th time
  derivatives of the steering velocity and of the steering vorticity have `C^k` norm at most a
  constant times `Ψb (1 + Ψb) (1 + Xb) ^ (j + 1) (1 + G)`.
* `EulerBlowup.Ring.ReducedSystem.steer_timeRows_kinRes`: the same bound for the steering force
  `fPhiSt` and for the vorticity residual `EulerBlowup.Ring.Tower.rSteer`, which also carries the
  torque term `C (1 + G) ^ 2`.

### How the step works

`EulerBlowup.Steering.Flow` defines the flow and proves its support, incompressibility and rotation
near the node, expanding `r_c / r` as a geometric series. `EulerBlowup.Steering.TimeRows.Expansion`
writes the `n`-th time derivative of `a(σ) G(y - c(σ))` as a sum of at most `3 ^ n` terms
`p.1(τ) ∂^{p.2} G(y - c τ)`, which bounds the time derivatives of the velocity and the vorticity;
`EulerBlowup.Steering.TimeRows` commutes time and space derivatives and adds the force and the
residual.

### Earlier and later steps

Steering takes the ring, the half-plane operators and `rSteer` from `EulerBlowup/Geometry/` and the
planar steering profile from `BoussinesqBlowup`. `EulerBlowup/TowerData/` stores the flow in the
tower data, `EulerBlowup/Evolution/` and `EulerBlowup/Tower/` use its smoothness and support, and
`EulerBlowup/Layer/` and `EulerBlowup/SolutionConstruction/` use its time rows.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace ReducedSystem

open PDE

/-- A partial derivative of `Γ` has `C^k` norm at most the `C^{k + 1}` norm of `Γ`, when that norm
is finite. -/
private theorem steer_timeRows_s_rd_1_aux_pd_cn {k : ℕ} {Γ : R2 → ℝ}
    (hfin : Analysis.cnorm (k + 1) Γ ≠ ⊤) (i : Fin 2) :
    Analysis.cnorm k (pd i Γ) ≤ ENNReal.ofReal (Analysis.cn (k + 1) Γ) := by
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  have : iteratedPartialDeriv w (pd i Γ) x = iteratedPartialDeriv (w ++ [i]) Γ x := by
    rw [Analysis.iterPartial_append]; rfl
  rw [this]
  exact Analysis.abs_iterPartial_le_cn hfin _ (by simp; omega) _

/-- Leibniz bound on an open set: if all derivatives of order at most `j` of `f` and `g` are bounded
by `A` and `B` on `S`, then `‖f g‖_{C^j(S)} ≤ 2 ^ j A B`. -/
private theorem steer_timeRows_s_rd_1_aux_LcnormOn_mul {S : Set R2} (hS : IsOpen S) {f g : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S) {j : ℕ} {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ v : List (Fin 2), v.length ≤ j → ∀ x ∈ S, |iteratedPartialDeriv v f x| ≤ A)
    (hB : ∀ v : List (Fin 2), v.length ≤ j → ∀ x ∈ S, |iteratedPartialDeriv v g x| ≤ B) :
    Analysis.cnormOn S j (fun y ↦ f y * g y) ≤ ENNReal.ofReal (2 ^ j * A * B) := by
  refine BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
  have h := BoussinesqBlowup.Evolution.cnormOn_mul_le_aux_leibniz hS w f g A B hf hg
      (fun v hv ↦ hA v (hv.trans hw))
    (fun v hv ↦ hB v (hv.trans hw)) x hx
  refine h.trans ?_
  have : (2 : ℝ) ^ w.length ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hw
  nlinarith [mul_nonneg hA0 hB0]

/-- Global Leibniz bound for `f g` with `f` smooth on an open set `S` containing the support of `g`:
smooth, supported in the support of `g`, with `C^j` norm at most `2 ^ j A B`. -/
theorem steer_timeRows_s_rd_1_aux_Lcnorm_mul {S : Set R2} (hS : IsOpen S) {f g : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiff ℝ ∞ g) (hsupp : tsupport g ⊆ S) {j : ℕ} {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : ∀ v : List (Fin 2), v.length ≤ j → ∀ x ∈ S, |iteratedPartialDeriv v f x| ≤ A)
    (hB : Analysis.cnorm j g ≤ ENNReal.ofReal B) :
    ContDiff ℝ ∞ (fun y ↦ f y * g y) ∧ tsupport (fun y ↦ f y * g y) ⊆ tsupport g ∧
    Analysis.cnorm j (fun y ↦ f y * g y) ≤ ENNReal.ofReal (2 ^ j * A * B) := by
  have hsm := contDiff_mul_of_tsupport_subset hS hf hg hsupp
  have hts : tsupport (fun y ↦ f y * g y) ⊆ tsupport g := tsupport_mul_subset_right
  refine ⟨hsm, hts, ?_⟩
  rw [← Analysis.cnormOn_eq_cnorm_of_tsupport_subset (hts.trans hsupp)]
  exact steer_timeRows_s_rd_1_aux_LcnormOn_mul hS hf hg.contDiffOn hA0 hB0 hA
    (fun v hv x _ ↦ Analysis.abs_iterPartial_le_of_cnorm_le hB0 hB v hv x)

/-- The power `(a + x 1)⁻¹ ^ (n + 1)` of the inverse radius is smooth where `a + x 1 > 0`. -/
theorem steer_timeRows_s_rd_1_aux_Lqpow_smooth (a : ℝ) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun x : R2 ↦ (a + x 1)⁻¹ ^ (n + 1)) {x : R2 | 0 < a + x 1} := by cas

/-- Partial derivatives of `(a + x 1)⁻¹ ^ (n + 1)`: zero in slot 0 and
`-(n + 1) (a + x 1)⁻¹ ^ (n + 2)` in slot 1. -/
theorem steer_timeRows_s_rd_1_aux_Lqpow_pd (a : ℝ) (n : ℕ) (i : Fin 2) (x : R2) (hx : 0 < a + x 1) :
    ∂[i] (fun y : R2 ↦ (a + y 1)⁻¹ ^ (n + 1)) x
      = if i = 1 then -((n : ℝ) + 1) * (a + x 1)⁻¹ ^ (n + 2) else 0 := by
  have hs : a + x 1 ≠ 0 := ne_of_gt hx
  have hproj : HasFDerivAt (fun y : R2 ↦ a + y 1)
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) x :=
    ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt).const_add a
  have hφ : HasDerivAt (fun s : ℝ ↦ s⁻¹ ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * (a + x 1)⁻¹ ^ (n + 1 - 1) * (-((a + x 1) ^ 2)⁻¹)) (a + x 1) :=
    (hasDerivAt_inv hs).pow (n + 1)
  have hcomp := hφ.comp_hasFDerivAt x hproj
  unfold PDE.partialDeriv
  rw [show (fun y : R2 ↦ (a + y 1)⁻¹ ^ (n + 1)) =
      (fun s : ℝ ↦ s⁻¹ ^ (n + 1)) ∘ (fun y : R2 ↦ a + y 1)
    from rfl, hcomp.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one]
  have he : (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)) =
      if i = 1 then 1 else 0 := by
    fin_cases i <;> simp
  rw [he]
  split_ifs
  · rw [mul_one, ← inv_pow]; ring
  · rw [mul_zero]

/-- Every iterated partial derivative of `r⁻³ = (a + x 1)⁻³` along a word `w` is `c r ^ -(|w| + 3)`
with `|c| ≤ (|w| + 2)!`. -/
private theorem steer_timeRows_s_rd_1_aux_Lqiter3 (a : ℝ) : ∀ w : List (Fin 2), ∃ c : ℝ, |c| ≤
    ((w.length + 2).factorial : ℝ) ∧
    ∀ x : R2, 0 < a + x 1 →
      iteratedPartialDeriv w (fun y : R2 ↦ (a + y 1)⁻¹ ^ (2 + 1)) x =
        c * (a + x 1)⁻¹ ^ (w.length + 3)
  | [] => ⟨1, by simp, fun x _ ↦ by simp [iteratedPartialDeriv_word]⟩
  | i :: w => by
      obtain ⟨c, hc, hcw⟩ := steer_timeRows_s_rd_1_aux_Lqiter3 a w
      have hS : IsOpen {x : R2 | 0 < a + x 1} := by
        have : Continuous fun x : R2 ↦ a + x 1 := by fun_prop
        exact isOpen_lt continuous_const this
      refine ⟨if i = 1 then c * (-((w.length : ℝ) + 3)) else 0, ?_, fun x hx ↦ ?_⟩
      · split_ifs
        · rw [abs_mul, abs_neg, List.length_cons, show w.length + 1 + 2 =
              (w.length + 2) + 1 by ring, Nat.factorial_succ,
            Nat.cast_mul]
          have : |((w.length : ℝ) + 3)| = ((w.length + 2 + 1 : ℕ) : ℝ) := by grind
          rw [this, mul_comm]
          gcongr
        · simp
      · change ∂[i] (iteratedPartialDeriv w (fun y : R2 ↦ (a + y 1)⁻¹ ^ (2 + 1))) x = _
        have hcg := BoussinesqBlowup.Layer.iteratedPartialDeriv_congr_of_eqOn hS
          (fun y hy ↦ hcw y hy) [i] x hx
        simp only [iteratedPartialDeriv_word] at hcg
        rw [hcg, Analysis.partialDeriv_const_mul]
        dsimp only
        rw [show w.length + 3 = (w.length + 2) + 1 by ring,
            steer_timeRows_s_rd_1_aux_Lqpow_pd a _ i x hx]
        simp only [List.length_cons]
        split_ifs
        · rw [show w.length + 2 + 2 = w.length + 1 + 3 by ring]; push_cast; ring
        · simp

/-- For a smooth background swirl vanishing where `r < r₀ / 4` with `C^{k + 1}` norm at most `G`,
the torque `r⁻³ ∂_z (Γ̄²)` is smooth with `C^k` norm at most `C (1 + G) ^ 2`. -/
private theorem steer_timeRows_s_rd_1_aux_torque (g : RingGeom) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Γbar : R2 → ℝ) (G : ℝ),
    ContDiff ℝ ∞ Γbar → 0 ≤ G → Analysis.cnorm (k + 1) Γbar ≤ ENNReal.ofReal G →
    (∀ y : R2, g.rad y < g.r₀ / 4 → Γbar y = 0) →
    ContDiff ℝ ∞ (torque g Γbar) ∧ Analysis.cnorm k (torque g Γbar) ≤
      ENNReal.ofReal (C * (1 + G) ^ 2) := by
  have hr₀ := g.r₀_pos
  set MW : ℝ := ((k + 2).factorial : ℝ) * (8 / g.r₀ + 1) ^ (k + 3) with hMW
  have hMW0 : 0 ≤ MW := by positivity
  refine ⟨2 ^ k * MW * 2 ^ (k + 1), by positivity, ?_⟩
  intro Γbar G hΓs hG0 hΓG hΓz
  set S : Set R2 := {x : R2 | g.r₀ / 8 < g.rad x} with hSdef
  have hradc : Continuous fun x : R2 ↦ g.rad x := by
    change Continuous fun x : R2 ↦ g.r₀ + x 1; fun_prop
  have hSopen : IsOpen S := isOpen_lt continuous_const hradc
  have hSpos : S ⊆ {x : R2 | 0 < g.r₀ + x 1} := fun x hx ↦ by
    simp only [hSdef, mem_ofPred_eq] at hx; simp only [mem_ofPred_eq]
    have : g.rad x = g.r₀ + x 1 := rfl
    linarith
  set D : R2 → ℝ := pd 0 (fun y ↦ Γbar y ^ 2) with hDdef
  have hΓ2s : ContDiff ℝ ∞ (fun y ↦ Γbar y ^ 2) := hΓs.pow 2
  have hDs : ContDiff ℝ ∞ D := contDiff_top_iteratedPartialDeriv hΓ2s [0]
  have hDzero : ∀ x : R2, g.rad x < g.r₀ / 4 → D x = 0 := by
    intro x hx
    have hopen : IsOpen {y : R2 | g.rad y < g.r₀ / 4} := isOpen_lt hradc continuous_const
    have hev : (fun y ↦ Γbar y ^ 2) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) fun y hy ↦ by simp [hΓz y hy]
    change fderiv ℝ (fun y ↦ Γbar y ^ 2) x (e 0) = 0
    rw [hev.fderiv_eq]; simp
  have hDsupp : tsupport D ⊆ S := by
    have hcl : IsClosed {x : R2 | g.r₀ / 4 ≤ g.rad x} := isClosed_le continuous_const hradc
    refine (closure_minimal (fun x hx ↦ ?_) hcl).trans fun x hx ↦ ?_
    · by_contra h
      simp only [mem_ofPred_eq, not_le] at h
      exact hx (hDzero x h)
    · simp only [mem_ofPred_eq] at hx; simp only [hSdef, mem_ofPred_eq]; linarith
  have hWs : ContDiffOn ℝ ∞ (fun x : R2 ↦ (g.r₀ + x 1)⁻¹ ^ (2 + 1)) S :=
    (steer_timeRows_s_rd_1_aux_Lqpow_smooth g.r₀ 2).mono hSpos
  have hWb : ∀ v : List (Fin 2), v.length ≤ k →
      ∀ x ∈ S, |iteratedPartialDeriv v (fun x : R2 ↦ (g.r₀ + x 1)⁻¹ ^ (2 + 1)) x| ≤ MW := by
    intro v hv x hx
    obtain ⟨c, hc, hcx⟩ := steer_timeRows_s_rd_1_aux_Lqiter3 g.r₀ v
    have hpos : 0 < g.r₀ + x 1 := hSpos hx
    have hx8 : g.r₀ / 8 < g.r₀ + x 1 := by simp only [hSdef, mem_ofPred_eq] at hx; exact hx
    rw [hcx x hpos, abs_mul]
    have hinv0 : 0 ≤ (g.r₀ + x 1)⁻¹ := inv_nonneg.2 hpos.le
    have hinv : (g.r₀ + x 1)⁻¹ ≤ 8 / g.r₀ := by
      rw [inv_le_comm₀ hpos (by positivity), inv_div]; linarith
    have hq : |(g.r₀ + x 1)⁻¹ ^ (v.length + 3)| ≤ (8 / g.r₀ + 1) ^ (k + 3) := by
      rw [abs_of_nonneg (pow_nonneg hinv0 _)]
      calc (g.r₀ + x 1)⁻¹ ^ (v.length + 3) ≤
            (8 / g.r₀ + 1) ^ (v.length + 3) := pow_le_pow_left₀ hinv0 (by linarith) _
        _ ≤ (8 / g.r₀ + 1) ^ (k + 3) := by
            apply pow_le_pow_right₀
            · have : 0 ≤ 8 / g.r₀ := by positivity
              linarith
            · omega
    have hfac : |c| ≤ ((k + 2).factorial : ℝ) :=
      hc.trans (by exact_mod_cast Nat.factorial_le (by omega))
    rw [hMW]
    exact mul_le_mul hfac hq (abs_nonneg _) (by positivity)
  have hΓfin : Analysis.cnorm (k + 1) Γbar ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΓG
  have hΓcn : Analysis.cn (k + 1) Γbar ≤ G := (Analysis.cnorm_le_ofReal_iff hΓfin hG0).1 hΓG
  have hΓ2b : Analysis.cnorm (k + 1) (fun y ↦ Γbar y ^ 2) ≤
      ENNReal.ofReal (2 ^ (k + 1) * G * G) := by
    have hfun : (fun y ↦ Γbar y ^ 2) = fun y ↦ Γbar y * Γbar y := by funext y; ring
    rw [hfun, ← Analysis.cnormOn_univ]
    refine BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw x _ ↦ ?_
    have hb : ∀ v : List (Fin 2), v.length ≤ w.length → ∀ x ∈ (univ : Set R2),
        |iteratedPartialDeriv v Γbar x| ≤ G :=
      fun v hv x _ ↦ (Analysis.abs_iterPartial_le_cn hΓfin v (by omega) x).trans hΓcn
    have h := BoussinesqBlowup.Evolution.cnormOn_mul_le_aux_leibniz isOpen_univ w Γbar Γbar G G
        hΓs.contDiffOn hΓs.contDiffOn hb hb x (mem_univ _)
    refine h.trans ?_
    have : (2 : ℝ) ^ w.length ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) hw
    have hG2 : 0 ≤ G * G := mul_nonneg hG0 hG0
    nlinarith
  have hΓ2fin : Analysis.cnorm (k + 1) (fun y ↦ Γbar y ^ 2) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΓ2b
  have hDb : Analysis.cnorm k D ≤ ENNReal.ofReal (2 ^ (k + 1) * G * G) := by
    refine (steer_timeRows_s_rd_1_aux_pd_cn hΓ2fin 0).trans (ENNReal.ofReal_le_ofReal ?_)
    exact (Analysis.cnorm_le_ofReal_iff hΓ2fin (by positivity)).1 hΓ2b
  obtain ⟨hsm, -, hbd⟩ := steer_timeRows_s_rd_1_aux_Lcnorm_mul hSopen hWs hDs hDsupp hMW0
      (by positivity : (0 : ℝ) ≤ 2 ^ (k + 1) * G * G) hWb hDb
  have htor : torque g Γbar = fun x ↦ (g.r₀ + x 1)⁻¹ ^ (2 + 1) * D x := by funext x; rfl
  rw [htor]
  refine ⟨hsm, hbd.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hG1 : G * G ≤ (1 + G) ^ 2 := by nlinarith
  have h0 : 0 ≤ 2 ^ k * MW * 2 ^ (k + 1) := by positivity
  calc 2 ^ k * MW * (2 ^ (k + 1) * G * G) = (2 ^ k * MW * 2 ^ (k + 1)) * (G * G) := by ring
    _ ≤ (2 ^ k * MW * 2 ^ (k + 1)) * (1 + G) ^ 2 := mul_le_mul_of_nonneg_left hG1 h0

/-- A partial derivative in space of a jointly smooth field on `s × R2` is jointly smooth. -/
theorem steer_timeRows_s_pot_9_aux_pd {s : Set ℝ} (F : ℝ × R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ F (s ×ˢ (univ : Set R2))) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd i (fun y ↦ F (z.1, y)) z.2) (s ×ˢ (univ : Set R2)) :=
  (hF.fderiv_snd isOpen_univ (by simp)).clm_apply contDiffOn_const

/-- The time derivative of a jointly smooth field on `[0, T) × R2` is jointly smooth. -/
theorem steer_timeRows_s_pot_9_aux_pdt (T : ℝ) (F : ℝ → R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Ico 0 T ×ˢ (univ : Set R2))) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pdt F z.1 z.2) (Ico 0 T ×ˢ (univ : Set R2)) := by
  set S : Set (ℝ × R2) := Ico 0 T ×ˢ (univ : Set R2)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
  have hD : ContDiffOn ℝ ∞ (fun z ↦ fderivWithin ℝ (fun z : ℝ × R2 ↦ F z.1 z.2) S z) S :=
    hF.fderivWithin hS (by simp)
  have hA : ContDiffOn ℝ ∞ (fun z ↦
      fderivWithin ℝ (fun z : ℝ × R2 ↦ F z.1 z.2) S z ((1 : ℝ), (0 : R2))) S :=
    hD.clm_apply contDiffOn_const
  refine hA.congr ?_
  intro z hz
  obtain ⟨ht, -⟩ := Set.mem_prod.mp hz
  have hdz : HasFDerivWithinAt (fun z : ℝ × R2 ↦ F z.1 z.2)
      (fderivWithin ℝ (fun z : ℝ × R2 ↦ F z.1 z.2) S z) S z :=
    ((hF z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hι : HasDerivWithinAt (fun τ : ℝ ↦ (τ, z.2)) ((1 : ℝ), (0 : R2)) (Ico 0 T) z.1 :=
    ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)).hasDerivWithinAt
  have hmaps : Set.MapsTo (fun τ : ℝ ↦ (τ, z.2)) (Ico 0 T) S := fun τ hτ ↦ ⟨hτ, Set.mem_univ _⟩
  have hz' : ((fun τ : ℝ ↦ (τ, z.2)) z.1) = z := rfl
  have hcomp : HasDerivWithinAt (fun τ ↦ F τ z.2)
      (fderivWithin ℝ (fun z : ℝ × R2 ↦ F z.1 z.2) S z ((1 : ℝ), (0 : R2))) (Ico 0 T) z.1 := by
    have h := (hz' ▸ hdz).comp_hasDerivWithinAt z.1 hι hmaps
    simpa [Function.comp_def] using h
  have hset : Ico 0 T =ᶠ[𝓝 z.1] Ici (0 : ℝ) := by
    have hIio : Iio T ∈ 𝓝 z.1 := Iio_mem_nhds ht.2
    filter_upwards [hIio] with τ hτ
    simp only [eq_iff_iff, Set.mem_Ico, Set.mem_Ici, Set.mem_Iio] at hτ ⊢
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hτ⟩⟩
  change derivWithin (fun τ ↦ F τ z.2) (Ici 0) z.1 = _
  rw [← derivWithin_congr_set hset]
  exact hcomp.derivWithin ((uniqueDiffOn_Ico 0 T) z.1 ht)

/-- Derivative in space of a field differentiable on `J × O`, as the restriction of its derivative
to the space directions. -/
private theorem steer_timeRows_s_pot_9_aux_sliceY {J : Set ℝ} {O : Set R2} (hO : IsOpen O)
    (V : ℝ × R2 → ℝ) {z : ℝ × R2}
    (hz : z ∈ J ×ˢ O) (hV : DifferentiableWithinAt ℝ V (J ×ˢ O) z) :
    HasFDerivAt (fun w ↦ V (z.1, w))
      ((fderivWithin ℝ V (J ×ˢ O) z).comp (ContinuousLinearMap.inr ℝ ℝ R2)) z.2 :=
  DifferentiableWithinAt.hasFDerivAt_prodMk_right hV hO hz

/-- Right derivative in time of a field differentiable on `J × O`, as its derivative in the time
direction. -/
private theorem steer_timeRows_s_pot_9_aux_sliceT {J : Set ℝ} {O : Set R2} (V : ℝ × R2 → ℝ)
    {t : ℝ} {y : R2}
    (hJ : J =ᶠ[𝓝 t] Ici (0 : ℝ)) (hy : y ∈ O) (hV : DifferentiableWithinAt ℝ V (J ×ˢ O) (t, y)) :
    HasDerivWithinAt (fun τ ↦ V (τ, y)) (fderivWithin ℝ V (J ×ˢ O) (t, y) ((1 : ℝ), (0 : R2)))
      (Ici 0) t := by
  have hdz : HasFDerivWithinAt V (fderivWithin ℝ V (J ×ˢ O) (t, y)) (J ×ˢ O) (t, y) :=
    hV.hasFDerivWithinAt
  have hι : HasDerivWithinAt (fun τ : ℝ ↦ (τ, y)) ((1 : ℝ), (0 : R2)) J t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)).hasDerivWithinAt
  have hmaps : Set.MapsTo (fun τ : ℝ ↦ (τ, y)) J (J ×ˢ O) := fun τ hτ ↦ ⟨hτ, hy⟩
  have h : HasDerivWithinAt (fun τ ↦ V (τ, y))
      (fderivWithin ℝ V (J ×ˢ O) (t, y) ((1 : ℝ), (0 : R2))) J t := by
    have h0 := hdz.comp_hasDerivWithinAt t hι hmaps
    simpa [Function.comp_def] using h0
  exact (hasDerivWithinAt_congr_set hJ).mp h

/-- For a jointly `C^2` field the space derivative of its time derivative is the time derivative of
its space derivative, with the differentiability facts that go with it. -/
private theorem steer_timeRows_s_pot_9_aux_mixed {J : Set ℝ} {O : Set R2} (hJu : UniqueDiffOn ℝ J)
    (hO : IsOpen O) (V : ℝ × R2 → ℝ)
    (hV : ContDiffOn ℝ 2 V (J ×ˢ O)) {t : ℝ} {y : R2} (hJ : J =ᶠ[𝓝 t] Ici (0 : ℝ)) (htJ : t ∈ J)
    (hcl : t ∈ closure (interior J)) (hy : y ∈ O) (k : Fin 2) :
    pd k (fun w ↦ pdt (fun τ z ↦ V (τ, z)) t w) y = pdt (fun τ z ↦ pd k (fun w ↦ V (τ, w)) z) t y ∧
    DifferentiableAt ℝ (fun w ↦ pdt (fun τ z ↦ V (τ, z)) t w) y ∧
    HasDerivWithinAt (fun τ ↦ pd k (fun w ↦ V (τ, w)) y)
      (pdt (fun τ z ↦ pd k (fun w ↦ V (τ, w)) z) t y) (Ici 0) t := by
  set S : Set (ℝ × R2) := J ×ˢ O with hSdef
  have hS : UniqueDiffOn ℝ S := hJu.prod hO.uniqueDiffOn
  have hty : (t, y) ∈ S := ⟨htJ, hy⟩
  set D : ℝ × R2 → (ℝ × R2 →L[ℝ] ℝ) := fun z ↦ fderivWithin ℝ V S z
  have hD : ContDiffOn ℝ 1 D S := hV.fderivWithin hS (by norm_num)
  have hDd : DifferentiableWithinAt ℝ D S (t, y) := (hD (t, y) hty).differentiableWithinAt (by simp)
  have hVd : ∀ z ∈ S, DifferentiableWithinAt ℝ V S z :=
    fun z hz ↦ (hV z hz).differentiableWithinAt (by norm_num)
  have h1 : ∀ z ∈ S, pd k (fun w ↦ V (z.1, w)) z.2 = D z ((0 : ℝ), e k) := by
    intro z hz
    change fderiv ℝ (fun w ↦ V (z.1, w)) z.2 (e k) = _
    rw [(steer_timeRows_s_pot_9_aux_sliceY hO V hz (hVd z hz)).fderiv]
    rfl
  have h2 : ∀ w ∈ O, pdt (fun τ z ↦ V (τ, z)) t w = D (t, w) ((1 : ℝ), (0 : R2)) := by
    intro w hw
    exact (steer_timeRows_s_pot_9_aux_sliceT V hJ hw (hVd (t, w) ⟨htJ, hw⟩)).derivWithin
        (uniqueDiffOn_Ici 0 t (by
      have : t ∈ Ici (0 : ℝ) := by
        have := hJ.self_of_nhds
        simp only [eq_iff_iff] at this
        exact this.mp htJ
      exact this))
  set D' : ℝ × R2 →L[ℝ] (ℝ × R2 →L[ℝ] ℝ) := fderivWithin ℝ D S (t, y)
  have hcl2 : (t, y) ∈ closure (interior S) := by
    rw [hSdef, interior_prod_eq, closure_prod_eq, hO.interior_eq]
    exact ⟨hcl, subset_closure hy⟩
  have hsymm : D' ((0 : ℝ), e k) ((1 : ℝ), (0 : R2)) = D' ((1 : ℝ), (0 : R2)) ((0 : ℝ), e k) := by
    have h := (hV (t, y) hty).isSymmSndFDerivWithinAt (by simp) hS hcl2 hty
    exact h _ _
  have h4 : HasFDerivAt (fun w ↦ D (t, w) ((1 : ℝ), (0 : R2)))
      (((D'.comp (ContinuousLinearMap.inr ℝ ℝ R2))).flip ((1 : ℝ), (0 : R2))) y := by
    have hDz : HasFDerivWithinAt D D' S (t, y) := hDd.hasFDerivWithinAt
    have hι : HasFDerivWithinAt (fun w : R2 ↦ (t, w)) (ContinuousLinearMap.inr ℝ ℝ R2) O y :=
      ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)).hasFDerivWithinAt
    have hmaps : Set.MapsTo (fun w : R2 ↦ (t, w)) O S := fun w hw ↦ ⟨htJ, hw⟩
    have hc : HasFDerivWithinAt (fun w ↦ D (t, w)) (D'.comp (ContinuousLinearMap.inr ℝ ℝ R2)) O y :=
      hDz.comp y hι hmaps
    have hc' := hc.hasFDerivAt (hO.mem_nhds hy)
    exact hc'.clm_apply (hasFDerivAt_const _ y) |>.congr_fderiv (by ext v; simp)
  have h5 : HasDerivWithinAt (fun τ ↦ D (τ, y) ((0 : ℝ), e k))
      (D' ((1 : ℝ), (0 : R2)) ((0 : ℝ), e k))
      (Ici 0) t := by
    have hDz : HasFDerivWithinAt D D' S (t, y) := hDd.hasFDerivWithinAt
    have hι : HasDerivWithinAt (fun τ : ℝ ↦ (τ, y)) ((1 : ℝ), (0 : R2)) J t :=
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)).hasDerivWithinAt
    have hmaps : Set.MapsTo (fun τ : ℝ ↦ (τ, y)) J S := fun τ hτ ↦ ⟨hτ, hy⟩
    have hc : HasDerivWithinAt (fun τ ↦ D (τ, y)) (D' ((1 : ℝ), (0 : R2))) J t := by
      have h0 := hDz.comp_hasDerivWithinAt t hι hmaps
      simpa [Function.comp_def] using h0
    have hc' : HasDerivWithinAt (fun τ ↦ D (τ, y) ((0 : ℝ), e k))
        (D' ((1 : ℝ), (0 : R2)) ((0 : ℝ), e k)) J t := by
      have := hc.clm_apply (hasDerivWithinAt_const t J ((0 : ℝ), e k))
      simpa using this
    exact (hasDerivWithinAt_congr_set hJ).mp hc'
  have ht0 : t ∈ Ici (0 : ℝ) := by
    have := hJ.self_of_nhds
    simp only [eq_iff_iff] at this
    exact this.mp htJ
  have hJn : J ∈ 𝓝[Ici 0] t := by
    have h1 : ∀ᶠ τ in 𝓝[Ici 0] t, (τ ∈ J ↔ τ ∈ Ici (0 : ℝ)) :=
      (hJ.filter_mono nhdsWithin_le_nhds).mono fun τ h ↦ by grind
    have h2 : ∀ᶠ τ in 𝓝[Ici 0] t, τ ∈ Ici (0 : ℝ) := self_mem_nhdsWithin
    exact (h1.and h2).mono fun τ h ↦ h.1.mpr h.2
  have hO𝓝 : O ∈ 𝓝 y := hO.mem_nhds hy
  have hL_ev : (fun w ↦ pdt (fun τ z ↦ V (τ, z)) t w) =ᶠ[𝓝 y] fun w ↦
      D (t, w) ((1 : ℝ), (0 : R2)) :=
    Filter.eventually_of_mem hO𝓝 fun w hw ↦ h2 w hw
  have hL : pd k (fun w ↦ pdt (fun τ z ↦ V (τ, z)) t w) y =
      D' ((0 : ℝ), e k) ((1 : ℝ), (0 : R2)) := by
    change fderiv ℝ (fun w ↦ pdt (fun τ z ↦ V (τ, z)) t w) y (e k) = _
    rw [hL_ev.fderiv_eq, h4.fderiv]
    rfl
  have hR_ev : (fun τ ↦ pd k (fun w ↦ V (τ, w)) y) =ᶠ[𝓝[Ici 0] t] fun τ ↦ D (τ, y) ((0 : ℝ), e k) :=
    Filter.eventually_of_mem hJn fun τ hτ ↦ h1 (τ, y) ⟨hτ, hy⟩
  have hR_pt : pd k (fun w ↦ V (t, w)) y = D (t, y) ((0 : ℝ), e k) := h1 (t, y) hty
  have hR' : HasDerivWithinAt (fun τ ↦ pd k (fun w ↦ V (τ, w)) y)
      (D' ((1 : ℝ), (0 : R2)) ((0 : ℝ), e k)) (Ici 0) t :=
    h5.congr_of_eventuallyEq hR_ev hR_pt
  have hR : pdt (fun τ z ↦ pd k (fun w ↦ V (τ, w)) z) t y =
      D' ((1 : ℝ), (0 : R2)) ((0 : ℝ), e k) := by
    change derivWithin (fun τ ↦ pd k (fun w ↦ V (τ, w)) y) (Ici 0) t = _
    exact hR'.derivWithin (uniqueDiffOn_Ici 0 t ht0)
  refine ⟨by rw [hL, hR, hsymm], ?_, by rw [hR]; exact hR'⟩
  exact h4.differentiableAt.congr_of_eventuallyEq hL_ev

/-- Iterated right time derivatives of a jointly smooth field on `[0, T) × R2` are jointly smooth.
-/
private theorem steer_timeRows_s_pot_9_aux_idw_joint (T : ℝ) (F : ℝ → R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Ico 0 T ×ˢ (univ : Set R2))) :
    ∀ n : ℕ, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ iteratedDerivWithin n (fun σ ↦ F σ z.2) (Ici 0) z.1)
      (Ico 0 T ×ˢ (univ : Set R2))
  | 0 => by simpa only [iteratedDerivWithin_zero] using hF
  | n + 1 => by
    have ih := steer_timeRows_s_pot_9_aux_idw_joint T F hF n
    have h := steer_timeRows_s_pot_9_aux_pdt T (fun τ y ↦
        iteratedDerivWithin n (fun σ ↦ F σ y) (Ici 0) τ) ih
    refine h.congr fun z _ ↦ ?_
    rw [iteratedDerivWithin_succ]
    rfl

/-- Space derivatives commute with iterated time derivatives for a jointly smooth field on
`[0, T) × R2`. -/
private theorem steer_timeRows_s_pot_9_aux_idw_comm (T : ℝ) (F : ℝ → R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Ico 0 T ×ˢ (univ : Set R2))) (m : Fin 2) :
    ∀ n : ℕ, ∀ τ ∈ Ico 0 T, ∀ y : R2,
      pd m (fun w ↦ iteratedDerivWithin n (fun σ ↦ F σ w) (Ici 0) τ) y =
        iteratedDerivWithin n (fun σ ↦ pd m (F σ) y) (Ici 0) τ
  | 0 => by intro τ _ y; simp only [iteratedDerivWithin_zero]
  | n + 1 => by
    intro τ hτ y
    have ih := steer_timeRows_s_pot_9_aux_idw_comm T F hF m n
    set W : ℝ × R2 → ℝ := fun z ↦ iteratedDerivWithin n (fun σ ↦ F σ z.2) (Ici 0) z.1
    have hWs : ContDiffOn ℝ 2 W (Ico 0 T ×ˢ (univ : Set R2)) :=
      (steer_timeRows_s_pot_9_aux_idw_joint T F hF n).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
    have hJ : Ico 0 T =ᶠ[𝓝 τ] Ici (0 : ℝ) := by
      have hIio : Iio T ∈ 𝓝 τ := Iio_mem_nhds hτ.2
      filter_upwards [hIio] with σ hσ
      simp only [eq_iff_iff, Set.mem_Ico, Set.mem_Ici, Set.mem_Iio] at hσ ⊢
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hσ⟩⟩
    have hcl : τ ∈ closure (interior (Ico (0 : ℝ) T)) := by
      rw [interior_Ico, closure_Ioo (ne_of_lt (lt_of_le_of_lt hτ.1 hτ.2))]
      exact ⟨hτ.1, hτ.2.le⟩
    obtain ⟨Me, -, -⟩ := steer_timeRows_s_pot_9_aux_mixed (uniqueDiffOn_Ico 0 T) isOpen_univ W hWs
        hJ hτ hcl (Set.mem_univ y) m
    have hL : (fun w ↦ iteratedDerivWithin (n + 1) (fun σ ↦ F σ w) (Ici 0) τ) =
        fun w ↦ pdt (fun σ z ↦ iteratedDerivWithin n (fun σ' ↦ F σ' z) (Ici 0) σ) τ w := by
      funext w; rw [iteratedDerivWithin_succ]; rfl
    rw [hL, Me]
    have hnhds : Ico 0 T ∈ 𝓝[Ici 0] τ := by
      have h1 : Ici (0 : ℝ) ∩ Iio T ∈ 𝓝[Ici 0] τ :=
        Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hτ.2))
      rwa [Ici_inter_Iio] at h1
    have hev :
        (fun σ ↦ pd m (fun w ↦ iteratedDerivWithin n (fun σ' ↦ F σ' w) (Ici 0) σ) y) =ᶠ[𝓝[Ici 0] τ]
        fun σ ↦ iteratedDerivWithin n (fun σ' ↦ pd m (F σ') y) (Ici 0) σ :=
      Filter.eventually_of_mem hnhds fun σ hσ ↦ ih σ hσ y
    change derivWithin (fun σ ↦
        pd m (fun w ↦ iteratedDerivWithin n (fun σ' ↦ F σ' w) (Ici 0) σ) y) (Ici 0) τ = _
    rw [hev.derivWithin_eq (ih τ hτ y), iteratedDerivWithin_succ]

/-- The `C^k` norm of a difference is at most the sum of the bounds. -/
private theorem steer_timeRows_s_pot_9_aux_sub_row (k : ℕ) {f g : R2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hfA : Analysis.cnorm k f ≤ ENNReal.ofReal A)
    (hgB : Analysis.cnorm k g ≤ ENNReal.ofReal B) :
    Analysis.cnorm k (fun y ↦ f y - g y) ≤ ENNReal.ofReal (A + B) := by
  have h := BoussinesqBlowup.Layer.cnorm_const_mul_le_of_le hB hgB (-1)
  rw [abs_neg, abs_one, one_mul] at h
  have h2 := BoussinesqBlowup.Layer.cnorm_add_le_ofReal hf (contDiff_const.mul hg) hA hB hfA h
  simpa [sub_eq_add_neg] using h2

/-- Leibniz bound `‖B S‖_{C^k} ≤ 2 ^ k A b` from bounds `A` on `B` and `b` on `S`. -/
private theorem steer_timeRows_s_pot_9_aux_mulc_row (k : ℕ) {B S : R2 → ℝ} (hB : ContDiff ℝ ∞ B)
    (hBc : HasCompactSupport B)
    (hS : ContDiff ℝ ∞ S) {A b : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hBA : Analysis.cnorm k B ≤ ENNReal.ofReal A)
    (hSb : Analysis.cnorm k S ≤ ENNReal.ofReal b) :
    Analysis.cnorm k (fun y ↦ B y * S y) ≤ ENNReal.ofReal (2 ^ k * A * b) := by
  have h := steer_timeRows_s_rd_1_aux_mul_bound k hB hBc hS hb hSb
  have hBn : Analysis.cnorm k B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBA
  have hBA' : Analysis.cn k B ≤ A := (Analysis.cnorm_le_ofReal_iff hBn hA).1 hBA
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have : 0 ≤ (2 : ℝ) ^ k * b := by positivity
  nlinarith

/-- A finite sum of smooth functions is smooth with `C^k` norm at most the sum of the bounds. -/
private theorem steer_timeRows_s_pot_9_aux_sum_row (k : ℕ) {ι : Type*} (s : Finset ι)
    (F : ι → R2 → ℝ) (b : ι → ℝ)
    (hF : ∀ i ∈ s, ContDiff ℝ ∞ (F i) ∧ Analysis.cnorm k (F i) ≤ ENNReal.ofReal (b i))
    (hb : ∀ i ∈ s, 0 ≤ b i) :
    ContDiff ℝ ∞ (fun y ↦ ∑ i ∈ s, F i y) ∧ Analysis.cnorm k (fun y ↦ ∑ i ∈ s, F i y) ≤
      ENNReal.ofReal (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨by simpa using contDiff_const, ?_⟩
      simp only [Finset.sum_empty]
      refine Analysis.cnorm_le_of_forall_le fun w _ x ↦ ?_
      have : iteratedPartialDeriv w (fun _ : R2 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
        have h := Analysis.iterPartial_const_mul 0 (fun _ : R2 ↦ (1 : ℝ)) w
        simpa using h
      simp [this]
  | insert a s ha ih =>
      obtain ⟨hc, hbnd⟩ := ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)) (fun i hi ↦
          hb i (Finset.mem_insert_of_mem hi))
      obtain ⟨hca, hba⟩ := hF a (Finset.mem_insert_self a s)
      have hba0 := hb a (Finset.mem_insert_self a s)
      have hbs0 : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg fun i hi ↦
          hb i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      exact ⟨hca.add hc, BoussinesqBlowup.Layer.cnorm_add_le_ofReal hca hc hba0 hbs0 hba hbnd⟩

/-- At a time `t ∈ [0, T)` each time slice `σ ↦ F σ y` of a jointly smooth field is `C^n` within
`[0, ∞)`. -/
private theorem steer_timeRows_s_pot_9_aux_slice_cdw (T : ℝ) (F : ℝ → R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Ico 0 T ×ˢ (univ : Set R2))) {t : ℝ}
    (ht : t ∈ Ico 0 T)
    (y : R2) (n : ℕ) : ContDiffWithinAt ℝ n (fun σ ↦ F σ y) (Ici 0) t := by
  have hmaps : Set.MapsTo (fun σ : ℝ ↦ (σ, y)) (Ico 0 T) (Ico 0 T ×ˢ (univ : Set R2)) :=
    fun σ hσ ↦ ⟨hσ, Set.mem_univ _⟩
  have h : ContDiffOn ℝ ∞ (fun σ ↦ F σ y) (Ico 0 T) :=
    hF.comp ((contDiff_id.prodMk contDiff_const).contDiffOn) hmaps
  have hJ : Ico 0 T =ᶠ[𝓝 t] Ici (0 : ℝ) := by
    have hIio : Iio T ∈ 𝓝 t := Iio_mem_nhds ht.2
    filter_upwards [hIio] with σ hσ
    simp only [eq_iff_iff, Set.mem_Ico, Set.mem_Ici, Set.mem_Iio] at hσ ⊢
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hσ⟩⟩
  exact (((h t ht).of_le (by exact_mod_cast le_top)).congr_set hJ)

/-- Each iterated time derivative of a jointly smooth field is smooth in space. -/
private theorem steer_timeRows_s_pot_9_aux_row_smooth (T : ℝ) (F : ℝ → R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Ico 0 T ×ˢ (univ : Set R2))) {t : ℝ}
    (ht : t ∈ Ico 0 T)
    (n : ℕ) : ContDiff ℝ ∞ (fun y ↦ iteratedDerivWithin n (fun σ ↦ F σ y) (Ici 0) t) := by
  have h := steer_timeRows_s_pot_9_aux_idw_joint T F hF n
  have hmaps : Set.MapsTo (fun w : R2 ↦ (t, w)) univ (Ico 0 T ×ˢ (univ : Set R2)) :=
    fun w _ ↦ ⟨ht, Set.mem_univ _⟩
  exact contDiffOn_univ.mp (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmaps)

/-- Time rows of a product `a b` of jointly smooth fields: if the `i`-th time derivatives of `a` and
`b` have `C^k` norms at most `A X ^ i` and `B X ^ i`, then the `n`-th time derivative of `a b` has
`C^k` norm at most `2 ^ k 2 ^ n A B X ^ n`. -/
private theorem steer_timeRows_s_pot_9_aux_prod_row (T : ℝ) {t : ℝ} (ht : t ∈ Ico 0 T) (k n : ℕ)
    (a b : ℝ → R2 → ℝ)
    (ha : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ a z.1 z.2) (Ico 0 T ×ˢ (univ : Set R2)))
    (hb : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ b z.1 z.2) (Ico 0 T ×ˢ (univ : Set R2)))
    (hac : ∀ i ≤ n, HasCompactSupport (fun y ↦ iteratedDerivWithin i (fun σ ↦ a σ y) (Ici 0) t))
    {A B X : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hX : 0 ≤ X)
    (haR : ∀ i ≤ n, Analysis.cnorm k (fun y ↦ iteratedDerivWithin i (fun σ ↦ a σ y) (Ici 0) t) ≤
      ENNReal.ofReal (A * X ^ i))
    (hbR : ∀ i ≤ n, Analysis.cnorm k (fun y ↦ iteratedDerivWithin i (fun σ ↦ b σ y) (Ici 0) t) ≤
      ENNReal.ofReal (B * X ^ i)) :
    ContDiff ℝ ∞ (fun y ↦ iteratedDerivWithin n (fun σ ↦ a σ y * b σ y) (Ici 0) t) ∧
    Analysis.cnorm k (fun y ↦ iteratedDerivWithin n (fun σ ↦ a σ y * b σ y) (Ici 0) t) ≤
      ENNReal.ofReal (2 ^ k * 2 ^ n * A * B * X ^ n) := by
  have ht0 : t ∈ Ici (0 : ℝ) := ht.1
  have hfun : (fun y ↦ iteratedDerivWithin n (fun σ ↦ a σ y * b σ y) (Ici 0) t) =
      fun y ↦ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        (iteratedDerivWithin i (fun σ ↦ a σ y) (Ici 0) t * iteratedDerivWithin (n - i)
          (fun σ ↦ b σ y) (Ici 0) t) := by
    funext y
    have h := iteratedDerivWithin_mul ht0 (uniqueDiffOn_Ici 0)
        (steer_timeRows_s_pot_9_aux_slice_cdw T a ha ht y n)
        (steer_timeRows_s_pot_9_aux_slice_cdw T b hb ht y n)
    rw [show (fun σ ↦ a σ y * b σ y) = (fun σ ↦ a σ y) * (fun σ ↦ b σ y) from rfl, h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfun]
  have hWa := fun i ↦ steer_timeRows_s_pot_9_aux_row_smooth T a ha ht i
  have hWb := fun i ↦ steer_timeRows_s_pot_9_aux_row_smooth T b hb ht i
  have hterm : ∀ i ∈ Finset.range (n + 1),
      ContDiff ℝ ∞ (fun y ↦ (n.choose i : ℝ) * (iteratedDerivWithin i (fun σ ↦ a σ y) (Ici 0) t *
        iteratedDerivWithin (n - i) (fun σ ↦ b σ y) (Ici 0) t)) ∧
      Analysis.cnorm k (fun y ↦
        (n.choose i : ℝ) * (iteratedDerivWithin i (fun σ ↦ a σ y) (Ici 0) t *
        iteratedDerivWithin (n - i) (fun σ ↦ b σ y) (Ici 0) t)) ≤
        ENNReal.ofReal ((n.choose i : ℝ) * (2 ^ k * (A * X ^ i) * (B * X ^ (n - i)))) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine ⟨contDiff_const.mul ((hWa i).mul (hWb (n - i))), ?_⟩
    have hm := steer_timeRows_s_pot_9_aux_mulc_row k (hWa i) (hac i hi') (hWb (n - i))
        (by positivity) (by positivity) (haR i hi') (hbR (n - i) (by omega))
    have hs := BoussinesqBlowup.Layer.cnorm_const_mul_le_of_le (by positivity) hm (n.choose i : ℝ)
    rwa [Nat.abs_cast] at hs
  obtain ⟨hsm, hbd⟩ := steer_timeRows_s_pot_9_aux_sum_row k (Finset.range (n + 1)) _ _ hterm
      (fun i _ ↦ by positivity)
  refine ⟨hsm, hbd.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))⟩
  have hpow : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * (2 ^ k * (A * X ^ i) * (B * X ^ (n - i))) =
      (2 ^ k * A * B * X ^ n) * (n.choose i : ℝ) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have : X ^ i * X ^ (n - i) = X ^ n := by rw [← pow_add, Nat.add_sub_cancel' hi']
    calc (n.choose i : ℝ) * (2 ^ k * (A * X ^ i) * (B * X ^ (n - i)))
        = (2 ^ k * A * B * (X ^ i * X ^ (n - i))) * (n.choose i : ℝ) := by ring
      _ = _ := by rw [this]
  rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum]
  have hch : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hch]; ring

/-- Time rows of the steering kinematics. There is `C` such that, under `SteerTimeDataKin` and for a
background swirl vanishing where `r < r₀ / 4` with `C^{k + j + 2}` norm at most `G`, every time
derivative of order `j' ≤ j` of the steering velocity and vorticity has `C^k` norm at most
`C Ψb (1 + Ψb) (1 + Xb) ^ (j' + 1) (1 + G)`. -/
theorem steer_timeRows_kin (g : RingGeom) (η : ℝ → ℝ) (hη : SteerCutoff η) (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (ψ : ℝ → ℝ) (xc : ℝ → R2) (Ψb Xb : ℝ),
      SteerTimeDataKin g ψ xc T j Ψb Xb →
      ∀ (Γbar : R2 → ℝ) (G : ℝ), ContDiff ℝ ∞ Γbar → 0 ≤ G →
        cnorm (k + j + 2) Γbar ≤ ENNReal.ofReal G → (∀ y : R2, g.rad y < g.r₀ / 4 → Γbar y = 0) →
      ∀ j' ≤ j, ∀ t ∈ Ico 0 T,
        (∀ i : Fin 2,
          cnorm k (fun y ↦ iteratedDerivWithin j' (fun τ ↦ (vSt g η xc ψ τ y) i) (Ici 0) t) ≤
            ENNReal.ofReal (C * Ψb * (1 + Ψb) * (1 + Xb) ^ (j' + 1) * (1 + G))) ∧
        cnorm k (fun y ↦ iteratedDerivWithin j' (fun τ ↦ omSt g η xc ψ τ y) (Ici 0) t) ≤
            ENNReal.ofReal (C * Ψb * (1 + Ψb) * (1 + Xb) ^ (j' + 1) * (1 + G)) := by
  obtain ⟨C1, hC1, h1⟩ := steer_timeRows_s_rd_1_aux_v g η hη j k
  obtain ⟨C2, hC2, h2⟩ := steer_timeRows_s_rd_1_aux_om g η hη j k
  refine ⟨C1 + C2, by positivity, ?_⟩
  intro T ψ xc Ψb Xb hD Γbar G _ hG0 _ _ j' hj' t ht
  have hΨ0 := hD.Ψb_nonneg
  have hX0 := hD.Xb_nonneg
  simp only [cnorm_eq_cm24]
  have hmono' : ∀ C' : ℝ, 0 ≤ C' → C' ≤ C1 + C2 →
      C' * Ψb * (1 + Xb) ^ j' ≤ (C1 + C2) * Ψb * (1 + Ψb) * (1 + Xb) ^ (j' + 1) * (1 + G) := by
    intro C' _ hle
    have a1 : Ψb ≤ Ψb * (1 + Ψb) := by nlinarith
    have a2 : (1 + Xb) ^ j' ≤ (1 + Xb) ^ (j' + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have h3 : C' * Ψb * (1 + Xb) ^ j' ≤ (C1 + C2) * (Ψb * (1 + Ψb)) * (1 + Xb) ^ (j' + 1) :=
      mul_le_mul (mul_le_mul hle a1 hΨ0 (by positivity)) a2 (by positivity) (by positivity)
    have h4 : 0 ≤ (C1 + C2) * (Ψb * (1 + Ψb)) * (1 + Xb) ^ (j' + 1) := by positivity
    nlinarith
  refine ⟨fun i ↦ ?_, ?_⟩
  · exact (h1 T ψ xc Ψb Xb hD j' hj' t ht i).trans
        (ENNReal.ofReal_le_ofReal (hmono' C1 hC1 (by linarith)))
  · exact (h2 T ψ xc Ψb Xb hD j' hj' t ht).trans
        (ENNReal.ofReal_le_ofReal (hmono' C2 hC2 (by linarith)))

/-- Every time derivative of a component of the steering velocity is compactly supported in space.
-/
private theorem steer_timeRows_kinRes_aux_vrow_compact (g : RingGeom) (η : ℝ → ℝ)
    (hη : SteerCutoff η)
    {T : ℝ} {ψ : ℝ → ℝ} {xc : ℝ → R2}
    {j : ℕ} {Ψb Xb : ℝ} (hd : SteerTimeDataKin g ψ xc T j Ψb Xb) {t : ℝ} (ht : t ∈ Ico 0 T)
    (i : ℕ) (m : Fin 2) :
    HasCompactSupport (fun y ↦ iteratedDerivWithin i (fun σ ↦ (vSt g η xc ψ σ y) m) (Ici 0) t) := by
  refine HasCompactSupport.intro (isCompact_closedBall (xc t) g.R₀) fun y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
  have h2' : Ico 0 T ∈ 𝓝[Ici 0] t := by
    have h1 : Ici (0 : ℝ) ∩ Iio T ∈ 𝓝[Ici 0] t :=
      Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2))
    rwa [Ici_inter_Iio] at h1
  have hcont : ContinuousWithinAt xc (Ici 0) t :=
    (hd.xc_smooth.continuousOn t ht).mono_of_mem_nhdsWithin h2'
  have hopen : IsOpen {c : R2 | g.R₀ < ‖y - c‖} :=
    isOpen_lt continuous_const (continuous_const.sub continuous_id).norm
  have h1 : ∀ᶠ σ in 𝓝[Ici 0] t, g.R₀ < ‖y - xc σ‖ := hcont (hopen.mem_nhds hy)
  have h2 : Ico 0 T ∈ 𝓝[Ici 0] t := by omega
  have hzero : ∀ σ ∈ Ico 0 T, g.R₀ < ‖y - xc σ‖ → (vSt g η xc ψ σ y) m = 0 := fun σ hσ hyσ ↦ by
    rw [(vSt_coord_support_smooth g η hη xc ψ σ (hd.xc_near σ hσ)).2.1 y hyσ]; rfl
  have hev : (fun σ ↦ (vSt g η xc ψ σ y) m) =ᶠ[𝓝[Ici 0] t] fun _ ↦ (0 : ℝ) :=
    (h1.and (Filter.eventually_of_mem h2 fun σ hσ ↦ hσ)).mono fun σ hσ ↦ hzero σ hσ.2 hσ.1
  rw [hev.iteratedDerivWithin_eq (hzero t ht hy), iteratedDerivWithin_const]
  simp

/-- Each component of the steering velocity is jointly smooth on `[0, T) × R2`. -/
private theorem steer_timeRows_kinRes_aux_jv (g : RingGeom) (η : ℝ → ℝ) (hη : SteerCutoff η) (T : ℝ)
    (ψ : ℝ → ℝ) (xc : ℝ → R2)
    (j : ℕ) (Ψb Xb : ℝ) (hd : SteerTimeDataKin g ψ xc T j Ψb Xb) (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (vSt g η xc ψ z.1 z.2) i) (Ico 0 T ×ˢ (univ : Set R2)) := by
  obtain ⟨Hs, Hc, Hz0⟩ := steerH_contDiff_compact η hη g.R₀ g.R₀_pos
  obtain ⟨hpdH, hq⟩ := pd_perpGrad_contDiff_compact (ReducedSystem.steerH η g.R₀) Hs Hc g.R₀ Hz0
  have Hz : ∀ (j : Fin 2) (x : R2), g.R₀ < ‖x‖ → pd j (ReducedSystem.steerH η g.R₀) x = 0 :=
    fun j ↦ (hpdH j).2.2
  obtain ⟨Φ, hΦs, -, hΦ⟩ := exists_smooth_inv_rad g
  have hrep : ∀ z ∈ Ico 0 T ×ˢ (univ : Set R2), (vSt g η xc ψ z.1 z.2) i =
      (derivWithin ψ (Ici 0) z.1 * (g.r₀ + (xc z.1) 1) * Φ z.2) *
        (perpGrad (ReducedSystem.steerH η g.R₀) (z.2 - xc z.1)) i := by
    intro z hz
    obtain ⟨ht, -⟩ := Set.mem_prod.mp hz
    have h := vSt_eq_smul_perpGrad g η Hs Hz Φ hΦ xc ψ z.1 (hd.xc_near z.1 ht) z.2
    rw [h, PiLp.smul_apply, smul_eq_mul, hd.psi_deriv z.1 ht]
    rfl
  refine ContDiffOn.congr ?_ hrep
  have hmaps : Set.MapsTo (fun z : ℝ × R2 ↦ z.1) (Ico 0 T ×ˢ (univ : Set R2)) (Ico 0 T) :=
    fun z hz ↦ (Set.mem_prod.mp hz).1
  have hψ' : ContDiffOn ℝ ∞ (derivWithin ψ (Ici 0)) (Ico 0 T) :=
    (hd.psi_smooth.derivWithin (uniqueDiffOn_Ico 0 T) (by simp)).congr fun τ hτ ↦
      (derivWithin_congr_set (steer_timeRows_s_rd_1_aux_Ico_Ici hτ)).symm
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ derivWithin ψ (Ici 0) z.1)
      (Ico 0 T ×ˢ (univ : Set R2)) :=
    hψ'.comp contDiffOn_fst hmaps
  have hxc : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ xc z.1) (Ico 0 T ×ˢ (univ : Set R2)) :=
    hd.xc_smooth.comp contDiffOn_fst hmaps
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g.r₀ + (xc z.1) 1) (Ico 0 T ×ˢ (univ : Set R2)) :=
    contDiffOn_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hxc)
  have h3 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Φ z.2) (Ico 0 T ×ˢ (univ : Set R2)) :=
    hΦs.comp_contDiffOn contDiffOn_snd
  have h4 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      (perpGrad (ReducedSystem.steerH η g.R₀) (z.2 - xc z.1)) i)
      (Ico 0 T ×ˢ (univ : Set R2)) :=
    (hq i).1.comp_contDiffOn (contDiffOn_snd.sub hxc)
  exact ((h1.mul h2).mul h3).mul h4

/-- Time rows of the steering force: under data of order `j + 1`, every time derivative of order
`j' ≤ j` of `fPhiSt` has `C^k` norm at most `C Ψb (1 + Xb) ^ {j'} (1 + G)`. -/
private theorem steer_timeRows_kinRes_aux_f (g : RingGeom) (η : ℝ → ℝ)
    (hη : SteerCutoff η) (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (ψ : ℝ → ℝ) (xc : ℝ → R2) (Ψb Xb : ℝ),
      SteerTimeDataKin g ψ xc T (j + 1) Ψb Xb →
      ∀ (Γbar : R2 → ℝ) (G : ℝ), ContDiff ℝ ∞ Γbar → 0 ≤ G → Analysis.cnorm (k + j + 2) Γbar ≤
        ENNReal.ofReal G →
        (∀ y : R2, g.rad y < g.r₀ / 4 → Γbar y = 0) →
      ∀ j' ≤ j, ∀ t ∈ Ico 0 T,
        Analysis.cnorm k (fun y ↦
          iteratedDerivWithin j' (fun τ ↦ fPhiSt g η xc ψ Γbar τ y) (Ici 0) t) ≤
          ENNReal.ofReal (C * Ψb * (1 + Xb) ^ j' * (1 + G)) := by
  obtain ⟨Hs, Hc, Hz0⟩ := steerH_contDiff_compact η hη g.R₀ g.R₀_pos
  obtain ⟨hpd, hq⟩ := pd_perpGrad_contDiff_compact (ReducedSystem.steerH η g.R₀) Hs Hc g.R₀ Hz0
  have Hz : ∀ (j : Fin 2) (x : R2), g.R₀ < ‖x‖ → pd j (ReducedSystem.steerH η g.R₀) x = 0 :=
    fun j x hx ↦ (hpd j).2.2 x hx
  obtain ⟨Φ, hΦs, hΦc, hΦ⟩ := exists_smooth_inv_rad g
  obtain ⟨Q, hQdef⟩ : ∃ Q : Fin 2 → R2 → ℝ, Q = fun i x ↦
      perpGrad (ReducedSystem.steerH η g.R₀) x i := ⟨_, rfl⟩
  obtain ⟨G2, hG2def⟩ : ∃ G2 : Fin 2 → R2 → ℝ, G2 = fun i x ↦ x 1 * Q i x := ⟨_, rfl⟩
  have hQs : ∀ i, ContDiff ℝ ∞ (Q i) := fun i ↦ by rw [hQdef]; exact (hq i).1
  have hQc : ∀ i, HasCompactSupport (Q i) := fun i ↦ by rw [hQdef]; exact (hq i).2.1
  have hG2s : ∀ i, ContDiff ℝ ∞ (G2 i) := fun i ↦ by
    rw [hG2def]; exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).mul (hQs i)
  have hG2c : ∀ i, HasCompactSupport (G2 i) := fun i ↦ by rw [hG2def]; exact (hQc i).mul_left
  have hrads : ContDiff ℝ ∞ (fun y : R2 ↦ g.rad y) := by
    change ContDiff ℝ ∞ (fun y : R2 ↦ g.r₀ + y 1); fun_prop
  obtain ⟨P1, hP1def⟩ : ∃ P1 : R2 → ℝ, P1 = fun y ↦ Φ y * Φ y * g.rad y := ⟨_, rfl⟩
  obtain ⟨P2, hP2def⟩ : ∃ P2 : R2 → ℝ, P2 = fun y ↦ -(Φ y * Φ y) := ⟨_, rfl⟩
  have hP1s : ContDiff ℝ ∞ P1 := by rw [hP1def]; exact (hΦs.mul hΦs).mul hrads
  have hP1c : HasCompactSupport P1 := by rw [hP1def]; exact (hΦc.mul_right).mul_right
  have hP2s : ContDiff ℝ ∞ P2 := by rw [hP2def]; exact (hΦs.mul hΦs).neg
  have hP2c : HasCompactSupport P2 := by rw [hP2def]; exact (hΦc.mul_right).neg
  set CC : ℝ := 2 ^ k * 2 ^ k * 3 ^ j * 2 ^ (j * j) *
    ∑ i : Fin 2, (Analysis.cn k P1 * Analysis.cn (k + j) (Q i) +
      Analysis.cn k P2 * Analysis.cn (k + j) (G2 i)) with hCC
  have hcn0 : ∀ (n : ℕ) (f : R2 → ℝ), 0 ≤ Analysis.cn n f := fun n f ↦ Analysis.cn_nonneg n f
  have hS0 : 0 ≤ ∑ i : Fin 2,
      (Analysis.cn k P1 * Analysis.cn (k + j) (Q i) +
        Analysis.cn k P2 * Analysis.cn (k + j) (G2 i)) :=
    Finset.sum_nonneg fun i _ ↦ by
      have := hcn0 k P1; have := hcn0 k P2; have := hcn0 (k + j) (Q i); have :=
        hcn0 (k + j) (G2 i); positivity
  have hCC0 : 0 ≤ CC := by rw [hCC]; positivity
  refine ⟨CC, hCC0, ?_⟩
  intro T ψ xc Ψb Xb hD Γbar G hΓs hG0 hΓG _ j' hj' t ht
  have hΨ0 := hD.Ψb_nonneg
  have hX0 := hD.Xb_nonneg
  have hR4 := g.R₀_le
  have hI : UniqueDiffOn ℝ (Ico (0 : ℝ) T) := uniqueDiffOn_Ico 0 T
  have htI : t ∈ Ico (0 : ℝ) T := ht
  have hxcI : ContDiffOn ℝ ∞ xc (Ico 0 T) := hD.xc_smooth
  set a : ℝ → ℝ := derivWithin ψ (Ici 0) with hadef
  have haI : ContDiffOn ℝ ∞ a (Ico 0 T) :=
    (hD.psi_smooth.derivWithin hI (by norm_cast)).congr fun τ hτ ↦ by
      rw [hadef]; exact (derivWithin_congr_set (steer_timeRows_s_rd_1_aux_Ico_Ici hτ)).symm
  have hset : ∀ τ ∈ Ico (0 : ℝ) T, (Ico 0 T : Set ℝ) =ᶠ[𝓝 τ] Ici 0 :=
    fun τ hτ ↦ steer_timeRows_s_rd_1_aux_Ico_Ici hτ
  have haB : ∀ r ≤ j', |iteratedDerivWithin r a (Ico 0 T) t| ≤ Ψb := by
    intro r hr
    rw [iteratedDerivWithin_congr_set (f := a) (hset t htI) r, hadef, ← iteratedDerivWithin_succ']
    exact hD.psi_bound t ht (r + 1) (by omega) (by omega)
  have hcB : ∀ s, 1 ≤ s → s ≤ j' →
      ∀ m : Fin 2, |iteratedDerivWithin s (fun σ ↦ xc σ m) (Ico 0 T) t| ≤ Xb := by
    intro s hs1 hs2 m
    rw [steer_timeRows_s_rd_1_aux_icomp hI hxcI m s t htI,
        iteratedDerivWithin_congr_set (f := xc) (hset t htI) s]
    have h1 : |(iteratedDerivWithin s xc (Ici 0) t) m| ≤ ‖iteratedDerivWithin s xc (Ici 0) t‖ := by
      have := PiLp.norm_apply_le (iteratedDerivWithin s xc (Ici 0) t) m;
          rwa [Real.norm_eq_abs] at this
    exact h1.trans (hD.xc_bound t ht s hs1 (by omega))
  have hΓfin : Analysis.cnorm (k + 1) Γbar ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Kit.integral_iteratedDerivWithin_comm_aux_mono (by omega) Γbar).trans hΓG)
  have hΓ1 : Analysis.cn (k + 1) Γbar ≤ G := by
    have h :=
      (Kit.integral_iteratedDerivWithin_comm_aux_mono (by omega : k + 1 ≤ k + j + 2) Γbar).trans hΓG
    exact (Analysis.cnorm_le_ofReal_iff hΓfin hG0).1 h
  have hpds : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i Γbar) :=
    fun i ↦ contDiff_top_iteratedPartialDeriv hΓs [i]
  have hpdb : ∀ i : Fin 2, Analysis.cnorm k (pd i Γbar) ≤ ENNReal.ofReal G := fun i ↦
    (steer_timeRows_s_rd_1_aux_pd_cn hΓfin i).trans (ENNReal.ofReal_le_ofReal hΓ1)
  have hpdfin : ∀ i : Fin 2, Analysis.cnorm k (pd i Γbar) ≠ ⊤ :=
    fun i ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hpdb i)
  have hF1s : ∀ i, ContDiff ℝ ∞ (fun y ↦ P1 y * pd i Γbar y) := fun i ↦ hP1s.mul (hpds i)
  have hF1c : ∀ i, HasCompactSupport (fun y ↦ P1 y * pd i Γbar y) := fun i ↦ hP1c.mul_right
  have hF2s : ∀ i, ContDiff ℝ ∞ (fun y ↦ P2 y * pd i Γbar y) := fun i ↦ hP2s.mul (hpds i)
  have hF2c : ∀ i, HasCompactSupport (fun y ↦ P2 y * pd i Γbar y) := fun i ↦ hP2c.mul_right
  have hP1fin : Analysis.cnorm k P1 ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hP1s.of_le (by exact_mod_cast le_top)) hP1c).ne
  have hP2fin : Analysis.cnorm k P2 ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hP2s.of_le (by exact_mod_cast le_top)) hP2c).ne
  have hF1b : ∀ i, Analysis.cn k (fun y ↦ P1 y * pd i Γbar y) ≤ 2 ^ k * Analysis.cn k P1 * G :=
    fun i ↦ by
    refine (Analysis.cn_mul_le (hP1s.of_le (by exact_mod_cast le_top))
        ((hpds i).of_le (by exact_mod_cast le_top)) hP1fin (hpdfin i)).trans ?_
    exact mul_le_mul_of_nonneg_left ((Analysis.cnorm_le_ofReal_iff (hpdfin i) hG0).1 (hpdb i))
        (by have := hcn0 k P1; positivity)
  have hF2b : ∀ i, Analysis.cn k (fun y ↦ P2 y * pd i Γbar y) ≤ 2 ^ k * Analysis.cn k P2 * G :=
    fun i ↦ by
    refine (Analysis.cn_mul_le (hP2s.of_le (by exact_mod_cast le_top))
        ((hpds i).of_le (by exact_mod_cast le_top)) hP2fin (hpdfin i)).trans ?_
    exact mul_le_mul_of_nonneg_left ((Analysis.cnorm_le_ofReal_iff (hpdfin i) hG0).1 (hpdb i))
        (by have := hcn0 k P2; positivity)
  have hf : ∀ y : R2, Set.EqOn (fun τ ↦ fPhiSt g η xc ψ Γbar τ y)
      (fun τ ↦ ([fun τ ↦ (P1 y * pd 0 Γbar y) * (a τ * Q 0 (y - xc τ)), fun τ ↦
        (P2 y * pd 0 Γbar y) * (a τ * G2 0 (y - xc τ)),
                 fun τ ↦ (P1 y * pd 1 Γbar y) * (a τ * Q 1 (y - xc τ)), fun τ ↦
                   (P2 y * pd 1 Γbar y) * (a τ * G2 1 (y - xc τ))].map
          (fun f : ℝ → ℝ ↦ f τ)).sum) (Ico 0 T) := by
    intro y τ hτ
    have hxτ : ‖xc τ‖ ≤ g.r₀ / 2 := hD.xc_near τ hτ
    have hvv := vSt_eq_smul_perpGrad g η Hs Hz Φ hΦ xc ψ τ hxτ y
    have hψ' : deriv ψ τ = a τ := by rw [hadef]; exact hD.psi_deriv τ hτ
    change advect (vSt g η xc ψ τ) Γbar y / g.rad y = _
    simp only [advect, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hvv, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hψ', hP1def,
        hP2def, hG2def, hQdef]
    simp only []
    by_cases hy : g.R₀ < ‖y - xc τ‖
    · have h0 : ∀ i : Fin 2, perpGrad (ReducedSystem.steerH η g.R₀) (y - xc τ) i = 0 :=
        fun i ↦ (hq i).2.2 _ hy
      rw [h0 0, h0 1]; ring
    · push Not at hy
      have hyn : ‖y‖ ≤ 3 / 4 * g.r₀ := by
        have := norm_sub_norm_le y (xc τ); linarith
      have hΦy := hΦ y hyn
      have hrad : g.rad y = g.r₀ + y 1 := rfl
      have hinv : (g.rad y)⁻¹ = Φ y := by rw [hΦy, hrad]
      rw [div_eq_mul_inv, hinv]
      simp only [RingGeom.rc, RingGeom.rad, Ring3D.rr, PiLp.sub_apply] at *
      ring
  have hrow :=
    fun {B : R2 → ℝ} (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) {Gf : R2 → ℝ}
        (hG : ContDiff ℝ ∞ Gf) (hGc : HasCompactSupport Gf) ↦
    steer_timeRows_s_rd_1_aux_rowBG hI hxcI hG hGc hB hBc haI htI j' k hΨ0 hX0 haB hcB
  have r1 := hrow (hF1s 0) (hF1c 0) (hQs 0) (hQc 0)
  have r2 := hrow (hF2s 0) (hF2c 0) (hG2s 0) (hG2c 0)
  have r3 := hrow (hF1s 1) (hF1c 1) (hQs 1) (hQc 1)
  have r4 := hrow (hF2s 1) (hF2c 1) (hG2s 1) (hG2c 1)
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hcw : ∀ (y : R2) (s : ℝ) (Gf : R2 → ℝ), ContDiff ℝ ∞ Gf →
      ContDiffWithinAt ℝ j' (fun τ ↦ s * (a τ * Gf (y - xc τ))) (Ico 0 T) t := fun y s Gf hG ↦
    ((contDiffOn_const.mul (haI.mul (hG.comp_contDiffOn (contDiffOn_const.sub hxcI)))) t htI).of_le
      (hle j')
  have hfun :
      (fun y ↦ iteratedDerivWithin j' (fun τ ↦ fPhiSt g η xc ψ Γbar τ y) (Ici 0) t) = fun y ↦
      ([((fun y ↦ (P1 y * pd 0 Γbar y) * iteratedDerivWithin j' (fun τ ↦
        a τ * Q 0 (y - xc τ)) (Ico 0 T) t),
          2 ^ k * Analysis.cn k (fun y ↦ P1 y * pd 0 Γbar y) *
            (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (Q 0))),
        ((fun y ↦ (P2 y * pd 0 Γbar y) * iteratedDerivWithin j' (fun τ ↦
          a τ * G2 0 (y - xc τ)) (Ico 0 T) t),
          2 ^ k * Analysis.cn k (fun y ↦ P2 y * pd 0 Γbar y) *
            (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (G2 0))),
        ((fun y ↦ (P1 y * pd 1 Γbar y) * iteratedDerivWithin j' (fun τ ↦
          a τ * Q 1 (y - xc τ)) (Ico 0 T) t),
          2 ^ k * Analysis.cn k (fun y ↦ P1 y * pd 1 Γbar y) *
            (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (Q 1))),
        ((fun y ↦ (P2 y * pd 1 Γbar y) * iteratedDerivWithin j' (fun τ ↦
          a τ * G2 1 (y - xc τ)) (Ico 0 T) t),
          2 ^ k * Analysis.cn k (fun y ↦ P2 y * pd 1 Γbar y) *
            (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') (G2 1)))].map
        (fun p : (R2 → ℝ) × ℝ ↦ p.1 y)).sum := by
    funext y
    rw [← iteratedDerivWithin_congr_set (hset t htI) j', iteratedDerivWithin_congr (hf y) htI]
    rw [(steer_timeRows_s_rd_1_aux_idw_sum hI htI j' _ ?_).2]
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [iteratedDerivWithin_const_mul htI hI _ (hcw y 1 _ (hQs 0) |> fun h ↦ by simpa using h),
        iteratedDerivWithin_const_mul htI hI _ (hcw y 1 _ (hG2s 0) |> fun h ↦ by simpa using h),
        iteratedDerivWithin_const_mul htI hI _ (hcw y 1 _ (hQs 1) |> fun h ↦ by simpa using h),
        iteratedDerivWithin_const_mul htI hI _ (hcw y 1 _ (hG2s 1) |> fun h ↦ by simpa using h)]
    · intro f hf
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl
      all_goals exact hcw y _ _ (by first | exact hQs _ | exact hG2s _)
  rw [hfun]
  have hb0 : ∀ (f : R2 → ℝ) (Gf : R2 → ℝ), 0 ≤
      2 ^ k * Analysis.cn k f *
        (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') Gf) :=
    fun f Gf ↦ by have := hcn0 k f; have := hcn0 (k + j') Gf; positivity
  refine (steer_timeRows_s_rd_1_aux_cn_list k _ ?_).2.2.1.trans (ENNReal.ofReal_le_ofReal ?_)
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨r1.1, r1.2.1, r1.2.2, hb0 _ _⟩
    · exact ⟨r2.1, r2.2.1, r2.2.2, hb0 _ _⟩
    · exact ⟨r3.1, r3.2.1, r3.2.2, hb0 _ _⟩
    · exact ⟨r4.1, r4.2.1, r4.2.2, hb0 _ _⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h3 : (3 : ℝ) ^ j' ≤ 3 ^ j := pow_le_pow_right₀ (by norm_num) hj'
  have h22 : ((2 : ℝ) ^ j' * (1 + Xb)) ^ j' ≤ 2 ^ (j * j) * (1 + Xb) ^ j' := by
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hj' hj'))
        (by positivity)
  have hone : ∀ (f : R2 → ℝ) (cf : ℝ), 0 ≤ cf → Analysis.cn k f ≤ 2 ^ k * cf * G →
      ∀ (Gf : R2 → ℝ), ContDiff ℝ ∞ Gf → HasCompactSupport Gf →
      2 ^ k * Analysis.cn k f * (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) * Analysis.cn (k + j') Gf)
        ≤ (2 ^ k * 2 ^ k * 3 ^ j * 2 ^ (j * j) * (cf * Analysis.cn (k + j) Gf)) *
          (Ψb * (1 + Xb) ^ j' * G) := by
    intro f cf hcf hfb Gf hG hGc
    have hfin : Analysis.cnorm (k + j) Gf ≠ ⊤ :=
      (Analysis.cnorm_lt_top (hG.of_le (by exact_mod_cast le_top)) hGc).ne
    have hm : Analysis.cn (k + j') Gf ≤ Analysis.cn (k + j) Gf := Analysis.cn_mono (by omega) hfin
    have hG0' := hcn0 (k + j') Gf
    calc 2 ^ k * Analysis.cn k f * (3 ^ j' * ((2 ^ j' * (1 + Xb)) ^ j' * Ψb) *
        Analysis.cn (k + j') Gf)
        ≤ 2 ^ k * (2 ^ k * cf * G) *
          (3 ^ j * (2 ^ (j * j) * (1 + Xb) ^ j' * Ψb) * Analysis.cn (k + j) Gf) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hfb (by positivity)) ?_ (by positivity)
              (by positivity)
          exact mul_le_mul (mul_le_mul h3 (mul_le_mul_of_nonneg_right h22 hΨ0)
              (by positivity) (by positivity)) hm hG0' (by positivity)
      _ = (2 ^ k * 2 ^ k * 3 ^ j * 2 ^ (j * j) * (cf * Analysis.cn (k + j) Gf)) *
          (Ψb * (1 + Xb) ^ j' * G) := by ring
  have e1 := hone _ _ (hcn0 k P1) (hF1b 0) (Q 0) (hQs 0) (hQc 0)
  have e2 := hone _ _ (hcn0 k P2) (hF2b 0) (G2 0) (hG2s 0) (hG2c 0)
  have e3 := hone _ _ (hcn0 k P1) (hF1b 1) (Q 1) (hQs 1) (hQc 1)
  have e4 := hone _ _ (hcn0 k P2) (hF2b 1) (G2 1) (hG2s 1) (hG2c 1)
  have hsum := add_le_add (add_le_add (add_le_add e1 e2) e3) e4
  refine le_trans (le_of_eq (by ring)) (hsum.trans ?_)
  have hG1 : G ≤ 1 + G := by linarith
  have hfin :
      (2 ^ k * 2 ^ k * 3 ^ j * 2 ^ (j * j) * (Analysis.cn k P1 * Analysis.cn (k + j) (Q 0))) *
      (Ψb * (1 + Xb) ^ j' * G)
      + (2 ^ k * 2 ^ k * 3 ^ j * 2 ^ (j * j) * (Analysis.cn k P2 * Analysis.cn (k + j) (G2 0))) *
        (Ψb * (1 + Xb) ^ j' * G)
      + (2 ^ k * 2 ^ k * 3 ^ j * 2 ^ (j * j) * (Analysis.cn k P1 * Analysis.cn (k + j) (Q 1))) *
        (Ψb * (1 + Xb) ^ j' * G)
      + (2 ^ k * 2 ^ k * 3 ^ j * 2 ^ (j * j) * (Analysis.cn k P2 * Analysis.cn (k + j) (G2 1))) *
        (Ψb * (1 + Xb) ^ j' * G)
      = CC * (Ψb * (1 + Xb) ^ j' * G) := by rw [hCC, Fin.sum_univ_two]; ring
  rw [hfin]
  have : CC * (Ψb * (1 + Xb) ^ j' * G) ≤ CC * (Ψb * (1 + Xb) ^ j' * (1 + G)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG1 (by positivity)) hCC0
  linarith [this]

/-- Time rows of the steering vorticity residual `Tower.rSteer`: every time derivative of order
`j' ≤ j` has `C^k` norm at most `C Ψb (1 + Ψb) (1 + Xb) ^ (j' + 1) (1 + G) + C (1 + G) ^ 2`, the
last term from the torque of the background. -/
private theorem steer_timeRows_kinRes_aux_R (g : RingGeom) (η : ℝ → ℝ)
    (hη : SteerCutoff η) (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (ψ : ℝ → ℝ) (xc : ℝ → R2) (Ψb Xb : ℝ),
      SteerTimeDataKin g ψ xc T (j + 1) Ψb Xb →
      ∀ (Γbar : R2 → ℝ) (G : ℝ), ContDiff ℝ ∞ Γbar → 0 ≤ G → Analysis.cnorm (k + j + 2) Γbar ≤
        ENNReal.ofReal G →
        (∀ y : R2, g.rad y < g.r₀ / 4 → Γbar y = 0) →
      ∀ j' ≤ j, ∀ t ∈ Ico 0 T,
        Analysis.cnorm k (fun y ↦ iteratedDerivWithin j'
            (fun τ ↦ Tower.rSteer g Γbar (vSt g η xc ψ) (omSt g η xc ψ) τ y) (Ici 0) t) ≤
          ENNReal.ofReal (C * Ψb * (1 + Ψb) * (1 + Xb) ^ (j' + 1) * (1 + G) + C * (1 + G) ^ 2) := by
  obtain ⟨Cv, hCv0, hv⟩ := steer_timeRows_s_rd_1_aux_v g η hη (j + 1) k
  obtain ⟨Cω, hCω0, hω⟩ := steer_timeRows_s_rd_1_aux_om g η hη (j + 1) k
  obtain ⟨Cω', hCω'0, hω'⟩ := steer_timeRows_s_rd_1_aux_om g η hη (j + 1) (k + 1)
  obtain ⟨Ct, hCt0, htor⟩ := steer_timeRows_s_rd_1_aux_torque g k
  obtain ⟨Φ, hΦs, hΦc, hΦ⟩ := exists_smooth_inv_rad g
  set cΦ : ℝ := Analysis.cn k Φ
  have hcΦ0 : 0 ≤ cΦ := Analysis.cn_nonneg k Φ
  have hΦfin : Analysis.cnorm k Φ ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hΦs.of_le (by exact_mod_cast le_top)) hΦc).ne
  have hΦb : Analysis.cnorm k Φ ≤ ENNReal.ofReal cΦ :=
    (Analysis.cnorm_le_ofReal_iff hΦfin hcΦ0).2 le_rfl
  set C : ℝ := Cω + 2 * (2 ^ k * 2 ^ j * Cv * Cω') +
      2 ^ k * cΦ * (2 ^ k * 2 ^ j * Cv * Cω) + Ct with hC
  refine ⟨C, by positivity, ?_⟩
  intro T ψ xc Ψb Xb hd Γbar G hΓ hG hΓG hΓoff j' hj' t ht
  have ht0 : t ∈ Ici (0 : ℝ) := ht.1
  have hΨ := hd.Ψb_nonneg
  have hX := hd.Xb_nonneg
  set X : ℝ := 1 + Xb with hXdef
  have hX1 : 1 ≤ X := by rw [hXdef]; linarith
  have hX0 : 0 ≤ X := by linarith
  have hvj : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (vSt g η xc ψ z.1 z.2) i)
      (Ico 0 T ×ˢ (univ : Set R2)) :=
    fun i ↦ steer_timeRows_kinRes_aux_jv g η hη T ψ xc (j + 1) Ψb Xb hd i
  have hωj : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ omSt g η xc ψ z.1 z.2)
      (Ico 0 T ×ˢ (univ : Set R2)) := by
    have h0 := steer_timeRows_s_pot_9_aux_pd (fun z : ℝ × R2 ↦ (vSt g η xc ψ z.1 z.2) 1) (hvj 1) 0
    have h1 := steer_timeRows_s_pot_9_aux_pd (fun z : ℝ × R2 ↦ (vSt g η xc ψ z.1 z.2) 0) (hvj 0) 1
    exact (h0.sub h1).congr fun z _ ↦ rfl
  have hdωj : ∀ m : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd m (omSt g η xc ψ z.1) z.2)
      (Ico 0 T ×ˢ (univ : Set R2)) :=
    fun m ↦ steer_timeRows_s_pot_9_aux_pd (fun z : ℝ × R2 ↦ omSt g η xc ψ z.1 z.2) hωj m
  have hPj : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pdt (omSt g η xc ψ) z.1 z.2)
      (Ico 0 T ×ˢ (univ : Set R2)) :=
    steer_timeRows_s_pot_9_aux_pdt T (omSt g η xc ψ) hωj
  have Rv : ∀ i ≤ j' + 1, ∀ m : Fin 2,
      Analysis.cnorm k (fun y ↦ iteratedDerivWithin i (fun σ ↦ (vSt g η xc ψ σ y) m) (Ici 0) t) ≤
      ENNReal.ofReal (Cv * Ψb * X ^ i) := fun i hi m ↦ hv T ψ xc Ψb Xb hd i (by omega) t ht m
  have Rω : ∀ i ≤ j' + 1, Analysis.cnorm k (fun y ↦
      iteratedDerivWithin i (fun σ ↦ omSt g η xc ψ σ y) (Ici 0) t) ≤
      ENNReal.ofReal (Cω * Ψb * X ^ i) := fun i hi ↦ hω T ψ xc Ψb Xb hd i (by omega) t ht
  have Rdω : ∀ i ≤ j' + 1, ∀ m : Fin 2,
      Analysis.cnorm k (fun y ↦
        iteratedDerivWithin i (fun σ ↦ pd m (omSt g η xc ψ σ) y) (Ici 0) t) ≤
      ENNReal.ofReal (Cω' * Ψb * X ^ i) := by
    intro i hi m
    have hcomm : (fun y ↦ iteratedDerivWithin i (fun σ ↦ pd m (omSt g η xc ψ σ) y) (Ici 0) t) =
        pd m (fun w ↦ iteratedDerivWithin i (fun σ ↦ omSt g η xc ψ σ w) (Ici 0) t) := by
      funext y; exact (steer_timeRows_s_pot_9_aux_idw_comm T (omSt g η xc ψ) hωj m i t ht y).symm
    rw [hcomm]
    exact (cm24_cnorm_pd_le k _ m).trans (hω' T ψ xc Ψb Xb hd i (by omega) t ht)
  have hP_fun : (fun y ↦ iteratedDerivWithin j' (fun τ ↦ pdt (omSt g η xc ψ) τ y) (Ici 0) t) =
      fun y ↦ iteratedDerivWithin (j' + 1) (fun σ ↦ omSt g η xc ψ σ y) (Ici 0) t := by
    funext y; rw [iteratedDerivWithin_succ']; rfl
  have hP_sm : ContDiff ℝ ∞ (fun y ↦
      iteratedDerivWithin j' (fun τ ↦ pdt (omSt g η xc ψ) τ y) (Ici 0) t) := by
    rw [hP_fun]; exact steer_timeRows_s_pot_9_aux_row_smooth T _ hωj ht (j' + 1)
  have hP_bd : Analysis.cnorm k (fun y ↦
      iteratedDerivWithin j' (fun τ ↦ pdt (omSt g η xc ψ) τ y) (Ici 0) t) ≤
      ENNReal.ofReal (Cω * Ψb * X ^ (j' + 1)) := by rw [hP_fun]; exact Rω (j' + 1) le_rfl
  have hA_m : ∀ m : Fin 2,
      ContDiff ℝ ∞ (fun y ↦ iteratedDerivWithin j' (fun σ ↦
        (vSt g η xc ψ σ y) m * pd m (omSt g η xc ψ σ) y) (Ici 0) t) ∧
      Analysis.cnorm k (fun y ↦ iteratedDerivWithin j' (fun σ ↦
        (vSt g η xc ψ σ y) m * pd m (omSt g η xc ψ σ) y) (Ici 0) t) ≤
        ENNReal.ofReal (2 ^ k * 2 ^ j' * (Cv * Ψb) * (Cω' * Ψb) * X ^ j') := by
    intro m
    exact steer_timeRows_s_pot_9_aux_prod_row T ht k j' (fun σ y ↦ (vSt g η xc ψ σ y) m) (fun σ y ↦
        pd m (omSt g η xc ψ σ) y)
      (hvj m) (hdωj m) (fun i _ ↦ steer_timeRows_kinRes_aux_vrow_compact g η hη hd ht i m)
        (by positivity) (by positivity) hX0
      (fun i hi ↦ Rv i (by omega) m) (fun i hi ↦ Rdω i (by omega) m)
  have hA_fun :
      (fun y ↦ iteratedDerivWithin j' (fun τ ↦
        advect (vSt g η xc ψ τ) (omSt g η xc ψ τ) y) (Ici 0) t) =
      fun y ↦ iteratedDerivWithin j' (fun σ ↦
        (vSt g η xc ψ σ y) 0 * pd 0 (omSt g η xc ψ σ) y) (Ici 0) t +
        iteratedDerivWithin j' (fun σ ↦ (vSt g η xc ψ σ y) 1 * pd 1 (omSt g η xc ψ σ) y)
          (Ici 0) t := by
    funext y
    have hprod : ∀ m : Fin 2,
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (vSt g η xc ψ z.1 z.2) m * pd m (omSt g η xc ψ z.1) z.2)
        (Ico 0 T ×ˢ (univ : Set R2)) := fun m ↦ (hvj m).mul (hdωj m)
    have h := iteratedDerivWithin_fun_add ht0 (uniqueDiffOn_Ici 0)
      (steer_timeRows_s_pot_9_aux_slice_cdw T (fun σ y ↦
        (vSt g η xc ψ σ y) 0 * pd 0 (omSt g η xc ψ σ) y) (hprod 0) ht y j')
      (steer_timeRows_s_pot_9_aux_slice_cdw T (fun σ y ↦
        (vSt g η xc ψ σ y) 1 * pd 1 (omSt g η xc ψ σ) y) (hprod 1) ht y j')
    exact h
  have hA_bd : Analysis.cnorm k (fun y ↦
      iteratedDerivWithin j' (fun τ ↦ advect (vSt g η xc ψ τ) (omSt g η xc ψ τ) y) (Ici 0) t) ≤
      ENNReal.ofReal (2 * (2 ^ k * 2 ^ j' * (Cv * Ψb) * (Cω' * Ψb) * X ^ j')) := by
    rw [hA_fun, two_mul]
    exact BoussinesqBlowup.Layer.cnorm_add_le_ofReal (hA_m 0).1 (hA_m 1).1 (by positivity)
        (by positivity) (hA_m 0).2 (hA_m 1).2
  have hA_sm : ContDiff ℝ ∞ (fun y ↦
      iteratedDerivWithin j' (fun τ ↦ advect (vSt g η xc ψ τ) (omSt g η xc ψ τ) y) (Ici 0) t) := by
    rw [hA_fun]; exact (hA_m 0).1.add (hA_m 1).1
  have hS_pt : ∀ τ ∈ Ico 0 T, ∀ y : R2, (vSt g η xc ψ τ y) 1 / g.rad y * omSt g η xc ψ τ y =
      Φ y * ((vSt g η xc ψ τ y) 1 * omSt g η xc ψ τ y) := by
    intro τ hτ y
    by_cases hy : g.R₀ < ‖y - xc τ‖
    · have h0 : vSt g η xc ψ τ y =
          0 := (vSt_coord_support_smooth g η hη xc ψ τ (hd.xc_near τ hτ)).2.1 y hy
      simp [h0]
    · push Not at hy
      have hyn : ‖y‖ ≤ 3 / 4 * g.r₀ := by
        have h1 := norm_add_le (y - xc τ) (xc τ); simp only [sub_add_cancel] at h1
        have h2 := hd.xc_near τ hτ; have h3 := g.R₀_le; linarith
      rw [hΦ y hyn, div_eq_mul_inv]
      change _ * (g.r₀ + y 1)⁻¹ * _ = _
      ring
  have hVO := steer_timeRows_s_pot_9_aux_prod_row T ht k j' (fun σ y ↦ (vSt g η xc ψ σ y) 1)
      (fun σ y ↦ omSt g η xc ψ σ y)
      (hvj 1) hωj (fun i _ ↦ steer_timeRows_kinRes_aux_vrow_compact g η hη hd ht i 1)
        (by positivity) (by positivity) hX0
      (fun i hi ↦ Rv i (by omega) 1) (fun i hi ↦ Rω i (by omega))
  have hS_fun :
      (fun y ↦ iteratedDerivWithin j' (fun τ ↦
        (vSt g η xc ψ τ y) 1 / g.rad y * omSt g η xc ψ τ y) (Ici 0) t) =
      fun y ↦ Φ y * iteratedDerivWithin j' (fun σ ↦ (vSt g η xc ψ σ y) 1 * omSt g η xc ψ σ y)
        (Ici 0) t := by
    funext y
    have hnhds : Ico 0 T ∈ 𝓝[Ici 0] t := by
      have h1 : Ici (0 : ℝ) ∩ Iio T ∈ 𝓝[Ici 0] t :=
        Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2))
      rwa [Ici_inter_Iio] at h1
    have hev : (fun τ ↦ (vSt g η xc ψ τ y) 1 / g.rad y * omSt g η xc ψ τ y) =ᶠ[𝓝[Ici 0] t]
        fun τ ↦ Φ y * ((vSt g η xc ψ τ y) 1 * omSt g η xc ψ τ y) :=
      Filter.eventually_of_mem hnhds fun τ hτ ↦ hS_pt τ hτ y
    rw [hev.iteratedDerivWithin_eq (hS_pt t ht y)]
    exact iteratedDerivWithin_const_mul ht0 (uniqueDiffOn_Ici 0) (Φ y)
      (steer_timeRows_s_pot_9_aux_slice_cdw T (fun σ y ↦ (vSt g η xc ψ σ y) 1 * omSt g η xc ψ σ y)
        ((hvj 1).mul hωj) ht y j')
  have hS_sm : ContDiff ℝ ∞ (fun y ↦
      iteratedDerivWithin j' (fun τ ↦
        (vSt g η xc ψ τ y) 1 / g.rad y * omSt g η xc ψ τ y) (Ici 0) t) := by
    rw [hS_fun]; exact hΦs.mul hVO.1
  have hS_bd : Analysis.cnorm k (fun y ↦
      iteratedDerivWithin j' (fun τ ↦
        (vSt g η xc ψ τ y) 1 / g.rad y * omSt g η xc ψ τ y) (Ici 0) t) ≤
      ENNReal.ofReal (2 ^ k * cΦ * (2 ^ k * 2 ^ j' * (Cv * Ψb) * (Cω * Ψb) * X ^ j')) := by
    rw [hS_fun]
    exact steer_timeRows_s_pot_9_aux_mulc_row k hΦs hΦc hVO.1 hcΦ0 (by positivity) hΦb hVO.2
  have hΓk : Analysis.cnorm (k + 1) Γbar ≤ ENNReal.ofReal G :=
    (Kit.integral_iteratedDerivWithin_comm_aux_mono (by omega) Γbar).trans hΓG
  obtain ⟨hQs, hQb⟩ := htor Γbar G hΓ hG hΓk hΓoff
  have hQ_sm : ContDiff ℝ ∞ (fun y ↦
      iteratedDerivWithin j' (fun _ : ℝ ↦ torque g Γbar y) (Ici 0) t) := by
    simp only [iteratedDerivWithin_const]
    split_ifs
    · exact hQs
    · exact contDiff_const
  have hQ_bd : Analysis.cnorm k (fun y ↦
      iteratedDerivWithin j' (fun _ : ℝ ↦ torque g Γbar y) (Ici 0) t) ≤
      ENNReal.ofReal (Ct * (1 + G) ^ 2) := by
    simp only [iteratedDerivWithin_const]
    split_ifs
    · exact hQb
    · refine Analysis.cnorm_le_of_forall_le fun w _ x ↦ ?_
      have : iteratedPartialDeriv w (fun _ : R2 ↦ (0 : ℝ)) = fun _ ↦ 0 := by
        have h := Analysis.iterPartial_const_mul 0 (fun _ : R2 ↦ (1 : ℝ)) w
        simpa using h
      simp only [this, abs_zero]; positivity
  have hR_fun :
      (fun y ↦ iteratedDerivWithin j' (fun τ ↦
        Tower.rSteer g Γbar (vSt g η xc ψ) (omSt g η xc ψ) τ y) (Ici 0) t) =
      fun y ↦ ((iteratedDerivWithin j' (fun τ ↦ pdt (omSt g η xc ψ) τ y) (Ici 0) t +
        iteratedDerivWithin j' (fun τ ↦ advect (vSt g η xc ψ τ) (omSt g η xc ψ τ) y) (Ici 0) t) -
        iteratedDerivWithin j' (fun τ ↦
          (vSt g η xc ψ τ y) 1 / g.rad y * omSt g η xc ψ τ y) (Ici 0) t) -
        iteratedDerivWithin j' (fun _ : ℝ ↦ torque g Γbar y) (Ici 0) t := by
    funext y
    have c1 := steer_timeRows_s_pot_9_aux_slice_cdw T (fun τ y ↦
        pdt (omSt g η xc ψ) τ y) hPj ht y j'
    have hadvj : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ advect (vSt g η xc ψ z.1) (omSt g η xc ψ z.1) z.2)
        (Ico 0 T ×ˢ (univ : Set R2)) := by
      change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
          (vSt g η xc ψ z.1 z.2) 0 * pd 0 (omSt g η xc ψ z.1) z.2 +
        (vSt g η xc ψ z.1 z.2) 1 * pd 1 (omSt g η xc ψ z.1) z.2) (Ico 0 T ×ˢ (univ : Set R2))
      exact ((hvj 0).mul (hdωj 0)).add ((hvj 1).mul (hdωj 1))
    have c2 := steer_timeRows_s_pot_9_aux_slice_cdw T (fun τ y ↦
        advect (vSt g η xc ψ τ) (omSt g η xc ψ τ) y) hadvj ht y j'
    have hnhds : Ico 0 T ∈ 𝓝[Ici 0] t := by
      have h1 : Ici (0 : ℝ) ∩ Iio T ∈ 𝓝[Ici 0] t :=
        Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2))
      rwa [Ici_inter_Iio] at h1
    have c3' :=
      (steer_timeRows_s_pot_9_aux_slice_cdw T (fun σ y ↦ (vSt g η xc ψ σ y) 1 * omSt g η xc ψ σ y)
          ((hvj 1).mul hωj) ht y j')
    have c3 : ContDiffWithinAt ℝ j' (fun τ ↦ (vSt g η xc ψ τ y) 1 / g.rad y * omSt g η xc ψ τ y)
        (Ici 0) t := by
      have h := (contDiffWithinAt_const (c := Φ y)).mul c3'
      exact h.congr_of_eventuallyEq
          (Filter.eventually_of_mem hnhds fun τ hτ ↦ hS_pt τ hτ y) (hS_pt t ht y)
    have c4 : ContDiffWithinAt ℝ j' (fun _ : ℝ ↦ torque g Γbar y) (Ici 0) t :=
      contDiffWithinAt_const
    have e : (fun τ ↦ Tower.rSteer g Γbar (vSt g η xc ψ) (omSt g η xc ψ) τ y) =
        ((fun τ ↦ pdt (omSt g η xc ψ) τ y + advect (vSt g η xc ψ τ) (omSt g η xc ψ τ) y) -
          (fun τ ↦ (vSt g η xc ψ τ y) 1 / g.rad y * omSt g η xc ψ τ y)) - (fun _ : ℝ ↦
            torque g Γbar y) := by
      rfl
    have d2 : ContDiffWithinAt ℝ j' (fun τ ↦
        pdt (omSt g η xc ψ) τ y + advect (vSt g η xc ψ τ) (omSt g η xc ψ τ) y) (Ici 0) t :=
      c1.add c2
    have d1 : ContDiffWithinAt ℝ j'
        ((fun τ ↦ pdt (omSt g η xc ψ) τ y + advect (vSt g η xc ψ τ) (omSt g η xc ψ τ) y) -
        (fun τ ↦ (vSt g η xc ψ τ y) 1 / g.rad y * omSt g η xc ψ τ y)) (Ici 0) t := d2.sub c3
    rw [e, iteratedDerivWithin_sub
        (f := (fun τ ↦ pdt (omSt g η xc ψ) τ y + advect (vSt g η xc ψ τ) (omSt g η xc ψ τ) y) -
        (fun τ ↦ (vSt g η xc ψ τ y) 1 / g.rad y * omSt g η xc ψ τ y)) (g :=
          fun _ : ℝ ↦ torque g Γbar y)
        ht0 (uniqueDiffOn_Ici 0) d1 c4,
      iteratedDerivWithin_sub (f := fun τ ↦
        pdt (omSt g η xc ψ) τ y + advect (vSt g η xc ψ τ) (omSt g η xc ψ τ) y)
        (g := fun τ ↦ (vSt g η xc ψ τ y) 1 / g.rad y * omSt g η xc ψ τ y) ht0
          (uniqueDiffOn_Ici 0) d2 c3,
      iteratedDerivWithin_fun_add (f := fun τ ↦ pdt (omSt g η xc ψ) τ y)
        (g := fun τ ↦ advect (vSt g η xc ψ τ) (omSt g η xc ψ τ) y) ht0 (uniqueDiffOn_Ici 0) c1 c2]
  rw [hR_fun]
  have b1 := BoussinesqBlowup.Layer.cnorm_add_le_ofReal hP_sm hA_sm (by positivity)
      (by positivity) hP_bd hA_bd
  have b2 := steer_timeRows_s_pot_9_aux_sub_row k (hP_sm.add hA_sm) hS_sm (by positivity)
      (by positivity) b1 hS_bd
  have b3 := steer_timeRows_s_pot_9_aux_sub_row k ((hP_sm.add hA_sm).sub hS_sm) hQ_sm
      (by positivity) (by positivity) b2 hQ_bd
  refine b3.trans (ENNReal.ofReal_le_ofReal ?_)
  have hj2 : (2 : ℝ) ^ j' ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj'
  have hXj : X ^ j' ≤ X ^ (j' + 1) := pow_le_pow_right₀ hX1 (by omega)
  have hΨΨ : Ψb * Ψb ≤ Ψb * (1 + Ψb) := by nlinarith
  have e1 : Cω * Ψb * X ^ (j' + 1) ≤ Cω * (Ψb * (1 + Ψb) * X ^ (j' + 1) * (1 + G)) := by
    have : Ψb * X ^ (j' + 1) ≤ Ψb * (1 + Ψb) * X ^ (j' + 1) * (1 + G) := by
      have h1 : Ψb * X ^ (j' + 1) ≤ Ψb * (1 + Ψb) * X ^ (j' + 1) := by
        have := pow_nonneg hX0 (j' + 1); nlinarith
      have h2 : 0 ≤ Ψb * (1 + Ψb) * X ^ (j' + 1) := by positivity
      nlinarith
    nlinarith
  have core : Ψb * Ψb * X ^ j' ≤ Ψb * (1 + Ψb) * X ^ (j' + 1) * (1 + G) := by
    have h1 : Ψb * Ψb * X ^ j' ≤ Ψb * (1 + Ψb) * X ^ (j' + 1) :=
      mul_le_mul hΨΨ hXj (pow_nonneg hX0 _) (by positivity)
    have h2 : 0 ≤ Ψb * (1 + Ψb) * X ^ (j' + 1) := by positivity
    nlinarith
  have e2 : 2 * (2 ^ k * 2 ^ j' * (Cv * Ψb) * (Cω' * Ψb) * X ^ j') ≤
      2 * (2 ^ k * 2 ^ j * Cv * Cω') * (Ψb * (1 + Ψb) * X ^ (j' + 1) * (1 + G)) := by
    calc 2 * (2 ^ k * 2 ^ j' * (Cv * Ψb) * (Cω' * Ψb) * X ^ j')
        = 2 * (2 ^ k * Cv * Cω') * 2 ^ j' * (Ψb * Ψb * X ^ j') := by ring
      _ ≤ 2 * (2 ^ k * Cv * Cω') * 2 ^ j * (Ψb * (1 + Ψb) * X ^ (j' + 1) * (1 + G)) := by
          gcongr
      _ = _ := by ring
  have e3 : 2 ^ k * cΦ * (2 ^ k * 2 ^ j' * (Cv * Ψb) * (Cω * Ψb) * X ^ j') ≤
      2 ^ k * cΦ * (2 ^ k * 2 ^ j * Cv * Cω) * (Ψb * (1 + Ψb) * X ^ (j' + 1) * (1 + G)) := by
    calc 2 ^ k * cΦ * (2 ^ k * 2 ^ j' * (Cv * Ψb) * (Cω * Ψb) * X ^ j')
        = 2 ^ k * cΦ * (2 ^ k * Cv * Cω) * 2 ^ j' * (Ψb * Ψb * X ^ j') := by ring
      _ ≤ 2 ^ k * cΦ * (2 ^ k * Cv * Cω) * 2 ^ j * (Ψb * (1 + Ψb) * X ^ (j' + 1) * (1 + G)) := by
          gcongr
      _ = _ := by ring
  have e4 : Ct * (1 + G) ^ 2 ≤ C * (1 + G) ^ 2 := by
    have : Ct ≤ C := by cas
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hsum : Cω * (Ψb * (1 + Ψb) * X ^ (j' + 1) * (1 + G)) +
      2 * (2 ^ k * 2 ^ j * Cv * Cω') * (Ψb * (1 + Ψb) * X ^ (j' + 1) * (1 + G)) +
      2 ^ k * cΦ * (2 ^ k * 2 ^ j * Cv * Cω) * (Ψb * (1 + Ψb) * X ^ (j' + 1) * (1 + G)) ≤
      C * Ψb * (1 + Ψb) * X ^ (j' + 1) * (1 + G) := by
    have hM : 0 ≤ Ψb * (1 + Ψb) * X ^ (j' + 1) * (1 + G) := by positivity
    have : (Cω + 2 * (2 ^ k * 2 ^ j * Cv * Cω') + 2 ^ k * cΦ * (2 ^ k * 2 ^ j * Cv * Cω)) ≤ C := by
      rw [hC]; linarith
    nlinarith
  rw [hXdef] at e1 e2 e3 hsum
  linarith

/-- Time rows of the steering flow and its residuals. Under data of order `j + 1`, the time
derivatives of order `j' ≤ j` of the steering velocity, vorticity and force have `C^k` norms at most
`C Ψb (1 + Ψb) (1 + Xb) ^ (j' + 1) (1 + G)`, and those of the vorticity residual `Tower.rSteer` at
most that plus `C (1 + G) ^ 2`. -/
theorem steer_timeRows_kinRes (g : RingGeom) (η : ℝ → ℝ) (hη : SteerCutoff η) (j k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : ℝ) (ψ : ℝ → ℝ) (xc : ℝ → R2) (Ψb Xb : ℝ),
      SteerTimeDataKin g ψ xc T (j + 1) Ψb Xb →
      ∀ (Γbar : R2 → ℝ) (G : ℝ), ContDiff ℝ ∞ Γbar → 0 ≤ G →
        cnorm (k + j + 2) Γbar ≤ ENNReal.ofReal G → (∀ y : R2, g.rad y < g.r₀ / 4 → Γbar y = 0) →
      ∀ j' ≤ j, ∀ t ∈ Ico 0 T,
        (∀ i : Fin 2,
          cnorm k (fun y ↦ iteratedDerivWithin j' (fun τ ↦ (vSt g η xc ψ τ y) i) (Ici 0) t) ≤
            ENNReal.ofReal (C * Ψb * (1 + Ψb) * (1 + Xb) ^ (j' + 1) * (1 + G))) ∧
        cnorm k (fun y ↦ iteratedDerivWithin j' (fun τ ↦ omSt g η xc ψ τ y) (Ici 0) t) ≤
            ENNReal.ofReal (C * Ψb * (1 + Ψb) * (1 + Xb) ^ (j' + 1) * (1 + G)) ∧
        cnorm k (fun y ↦ iteratedDerivWithin j' (fun τ ↦ fPhiSt g η xc ψ Γbar τ y) (Ici 0) t) ≤
            ENNReal.ofReal (C * Ψb * (1 + Ψb) * (1 + Xb) ^ (j' + 1) * (1 + G)) ∧
        cnorm k (fun y ↦ iteratedDerivWithin j'
            (fun τ ↦ Tower.rSteer g Γbar (vSt g η xc ψ) (omSt g η xc ψ) τ y) (Ici 0) t) ≤
            ENNReal.ofReal (C * Ψb * (1 + Ψb) * (1 + Xb) ^ (j' + 1) *
              (1 + G) + C * (1 + G) ^ 2) := by
  obtain ⟨C1, hC1, h1⟩ := steer_timeRows_s_rd_1_aux_v g η hη (j + 1) k
  obtain ⟨C2, hC2, h2⟩ := steer_timeRows_s_rd_1_aux_om g η hη (j + 1) k
  obtain ⟨C3, hC3, h3⟩ := steer_timeRows_kinRes_aux_f g η hη j k
  obtain ⟨C4, hC4, h4⟩ := steer_timeRows_kinRes_aux_R g η hη j k
  refine ⟨C1 + C2 + C3 + C4, by positivity, ?_⟩
  intro T ψ xc Ψb Xb hD Γbar G hΓs hG0 hΓG hΓz j' hj' t ht
  have hΨ0 := hD.Ψb_nonneg
  have hX0 := hD.Xb_nonneg
  have hΓG' : Analysis.cnorm (k + j + 2) Γbar ≤ ENNReal.ofReal G := by rwa [← cnorm_eq_cm24]
  simp only [cnorm_eq_cm24]
  have hmono : ∀ C' : ℝ, 0 ≤ C' → C' ≤ C1 + C2 + C3 + C4 →
      C' * Ψb * (1 + Xb) ^ j' * (1 + G) ≤ (C1 + C2 + C3 + C4) * Ψb * (1 + Ψb) * (1 + Xb) ^
        (j' + 1) * (1 + G) := by
    intro C' _ hle
    have a1 : Ψb ≤ Ψb * (1 + Ψb) := by nlinarith
    have a2 : (1 + Xb) ^ j' ≤ (1 + Xb) ^ (j' + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have :=
      mul_le_mul (mul_le_mul (mul_le_mul hle a1 hΨ0 (by positivity)) a2
          (by positivity) (by positivity))
      (le_refl (1 + G)) (by positivity) (by positivity)
    linarith [this]
  have hmono' : ∀ C' : ℝ, 0 ≤ C' → C' ≤ C1 + C2 + C3 + C4 →
      C' * Ψb * (1 + Xb) ^ j' ≤ (C1 + C2 + C3 + C4) * Ψb * (1 + Ψb) * (1 + Xb) ^
        (j' + 1) * (1 + G) := by
    intro C' hC' hle
    refine le_trans ?_ (hmono C' hC' hle)
    have : 0 ≤ C' * Ψb * (1 + Xb) ^ j' := by positivity
    nlinarith
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_⟩
  · exact (h1 T ψ xc Ψb Xb hD j' (by omega) t ht i).trans
        (ENNReal.ofReal_le_ofReal (hmono' C1 hC1 (by linarith)))
  · exact (h2 T ψ xc Ψb Xb hD j' (by omega) t ht).trans
        (ENNReal.ofReal_le_ofReal (hmono' C2 hC2 (by linarith)))
  · exact (h3 T ψ xc Ψb Xb hD Γbar G hΓs hG0 hΓG' hΓz j' hj' t ht).trans
        (ENNReal.ofReal_le_ofReal (hmono C3 hC3 (by linarith)))
  · refine (h4 T ψ xc Ψb Xb hD Γbar G hΓs hG0 hΓG' hΓz j' hj' t ht).trans
        (ENNReal.ofReal_le_ofReal ?_)
    have b1 : C4 * Ψb * (1 + Ψb) * (1 + Xb) ^ (j' + 1) * (1 + G) ≤
        (C1 + C2 + C3 + C4) * Ψb * (1 + Ψb) * (1 + Xb) ^ (j' + 1) * (1 + G) := by
      have : 0 ≤ Ψb * (1 + Ψb) * (1 + Xb) ^ (j' + 1) * (1 + G) := by positivity
      nlinarith
    have b2 : C4 * (1 + G) ^ 2 ≤ (C1 + C2 + C3 + C4) * (1 + G) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

end ReducedSystem
end EulerBlowup.Ring
