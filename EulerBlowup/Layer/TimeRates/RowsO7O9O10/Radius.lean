/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import Mathlib.Analysis.Calculus.FDeriv.WithLp

public import EulerBlowup.Layer.TimeRates.JointSmooth
import CAS.CEGA
import BoussinesqBlowup.Layer.TimeRates.NodesA.Amplitudes

/-!
# Node time rows of the radius

The radial coordinate has node time rows `1` for one space derivative and no time derivative, and
`0` otherwise (`trow_O7_aux_d_coordRows`), and the node path `xc` and the node radius `r_c` have
time rows on the stage interval (`trow_O7_aux_d_xcRows`, `trow_O7_aux_d_rcRows`). From these the
distance `r` to the axis has node time rows, also in the uniform shape `(ar + 1) rowG c j Rr ^ j`
(`trow_O7_aux_d_radRows`, `trow_O7_aux_d_radRows_shp`), and so does `1 / r` while the node stays in
the admissible region (`trow_O7_aux_d_radInvRows`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

variable {g : RingGeom}

/-- The radial coordinate `x ↦ x 1` has node time rows `1` for one space derivative and no time
derivative, and `0` otherwise. -/
private theorem trow_O7_aux_d_coordRows {a b : ℝ} (jm mt : ℕ) :
    Layer.NodeTimeRows (Icc a b) (fun (_ : ℝ) (x : R2) ↦ x 1) jm mt (fun j m _ ↦
      if m = 1 ∧ j = 0 then 1 else 0) := by
  refine ⟨⟨1, one_pos, ?_⟩, fun w hw j' hj' t _ ↦ ?_⟩
  · have : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ z.2 1) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp contDiff_snd
    exact this.contDiffOn
  · have hjet : ∀ w : List (Fin 2), iteratedPartialDeriv w (fun x : R2 ↦ x 1) 0 =
        if w = [1] then 1 else 0 := by
      intro w
      have h1 : ∀ i : Fin 2, iteratedPartialDeriv [i] (fun x : R2 ↦ x 1) = fun _ ↦
          if i = 1 then 1 else 0 := by
        intro i; funext y
        change fderiv ℝ (fun x : R2 ↦ x 1) y (e i) = _
        rw [(PiLp.hasFDerivAt_apply 2 y 1).fderiv]
        fin_cases i <;> simp [e]
      match w with
      | [] => simp [iteratedPartialDeriv_word]
      | [i] => rw [h1 i]; fin_cases i <;> simp
      | i :: k :: w' =>
        have hlen : ∀ (v : List (Fin 2)) (i0 : Fin 2), iteratedPartialDeriv (v ++ [i0])
            (fun x : R2 ↦ x 1) =
            iteratedPartialDeriv v (fun _ ↦ if i0 = 1 then (1 : ℝ) else 0) := by
          intro v i0
          induction v with
          | nil => simpa [iteratedPartialDeriv_word] using h1 i0
          | cons a v ih => simp [iteratedPartialDeriv_word, ih]
        obtain ⟨v, i0, hv⟩ : ∃ v i0, i :: k :: w' = v ++ [i0] := by
          refine ⟨(i :: k :: w').dropLast, (i :: k :: w').getLast (by simp), ?_⟩
          exact (List.dropLast_append_getLast (by simp)).symm
        rw [hv, hlen]
        have hne : v ≠ [] := by grind
        obtain ⟨a', v', rfl⟩ := List.exists_cons_of_ne_nil hne
        have : iteratedPartialDeriv (a' :: v') (fun _ : R2 ↦ if i0 = 1 then (1 : ℝ) else 0) =
            fun _ ↦ 0 := by
          rw [BoussinesqBlowup.Evolution.cnormOn_const_le_aux]
        rw [this]
        simp
    simp only [hjet]
    rw [iteratedDerivWithin_const]
    by_cases hw1 : w = [1]
    · subst hw1
      by_cases hj : j' = 0
      · subst hj; simp
      · simp [hj]
    · by_cases hj : j' = 0
      · subst hj; simp [hw1]; split_ifs <;> norm_num
      · simp [hj]

/-- Time rows of the node path `xc` on the stage interval: `R₀ / 2` at order zero and
`P L ^ (n - 1)` for the `n`-th derivative. -/
private theorem trow_O7_aux_d_xcRows {κ : ℝ} {g : RingGeom} {p : Layer.LayerParams}
    {B : NodeBackground g}
    {K : Layer.S4Const} {i : ℕ} {L : ℝ} (hBT : BgTimeDataRing κ p B K i L) (hW : B.WellFormed) :
    Layer.FunTimeRows (Icc B.tIn B.τ) B.xc (i + 1) (fun n ↦
      if n = 0 then g.R₀ / 2 else K.P * L ^ (n - 1)) := by
  refine ⟨hBT.smoothXc, fun n hn t ht ↦ ?_⟩
  change ‖iteratedDerivWithin n B.xc (Icc B.tIn B.τ) t‖ ≤
      (if n = 0 then g.R₀ / 2 else K.P * L ^ (n - 1))
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp only [iteratedDerivWithin_zero, ite_true]
    exact hW.node_ok t ht
  · obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
    rw [ite_eq_right (by omega)]
    simpa using hBT.dtXc a (by omega) t ht

/-- Time rows of the node radius `r_c` on the stage interval: `r₀ + R₀ / 2` at order zero and
`P L ^ (n - 1)` for the `n`-th derivative. -/
theorem trow_O7_aux_d_rcRows {κ : ℝ} {g : RingGeom} {p : Layer.LayerParams}
    {B : NodeBackground g}
    {K : Layer.S4Const} {i : ℕ} {L : ℝ} (hBT : BgTimeDataRing κ p B K i L) (hW : B.WellFormed) :
    Layer.FunTimeRows (Icc B.tIn B.τ) B.rc (i + 1) (fun n ↦
      if n = 0 then g.r₀ + g.R₀ / 2 else K.P * L ^ (n - 1)) := by
  have hab : B.tIn < B.τ := hW.tIn_lt
  have hxc := trow_O7_aux_d_xcRows hBT hW
  have h1 := Layer.funTimeRows_clm hab (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1)
      B.xc (i + 1) _ hxc
  have hconst : Layer.FunTimeRows (Icc B.tIn B.τ)
      (fun _ : ℝ ↦ g.r₀) (i + 1) (fun n ↦ if n = 0 then g.r₀ else 0) := by
    refine ⟨contDiffOn_const, fun n _ t _ ↦ ?_⟩
    change ‖iteratedDerivWithin n (fun _ : ℝ ↦ g.r₀) (Icc B.tIn B.τ) t‖ ≤
        (if n = 0 then g.r₀ else 0)
    rw [iteratedDerivWithin_const]
    have := g.r₀_pos
    split_ifs <;> simp [abs_of_pos this]
  have hsum := (Layer.funTimeRows_add_smul hab _ _ (i + 1) _ _ hconst h1 0).1
  have hfun : (fun t ↦ g.r₀ + (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1) (B.xc t)) = B.rc := by
    rfl
  rw [hfun] at hsum
  have hnorm : ‖PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]; exact PiLp.norm_apply_le x 1
  refine ⟨hsum.1, fun n hn t ht ↦ (hsum.2 n hn t ht).trans ?_⟩
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hL0 : 0 ≤ L := hP0.trans hBT.planar.P_le
  by_cases h0 : n = 0
  · subst h0; simp only [ite_true]
    have : ‖PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1‖ * (g.R₀ / 2) ≤ 1 * (g.R₀ / 2) :=
      mul_le_mul_of_nonneg_right hnorm (by have := g.R₀_pos; positivity)
    linarith
  · simp only [h0, ite_false, zero_add]
    calc ‖PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1‖ * (K.P * L ^ (n - 1)) ≤
          1 * (K.P * L ^ (n - 1)) :=
          mul_le_mul_of_nonneg_right hnorm (by positivity)
      _ = K.P * L ^ (n - 1) := one_mul _

/-- Node time rows of the distance `r` to the axis, read from the time rows `γ` of `r_c`: `γ j` with
no space derivative, `1` for one radial derivative at time order zero. -/
private theorem trow_O7_aux_d_radRows {g : RingGeom} {B : NodeBackground g} {a b : ℝ}
    (hab : a < b) {jm : ℕ}
    {γ : ℕ → ℝ} (hrc : Layer.FunTimeRows (Icc a b) B.rc jm γ) (mt : ℕ) :
    Layer.NodeTimeRows (Icc a b) (fun t x ↦ B.rad t x) jm mt
      (fun j m _ ↦ (if m = 0 then γ j else 0) + (if m = 1 ∧ j = 0 then 1 else 0)) := by
  have hfun : (fun t x ↦ B.rad t x) = fun t (x : R2) ↦ B.rc t + x 1 := by
    funext t x
    simp only [NodeBackground.rad, NodeBackground.rc, RingGeom.radN, RingGeom.rc]
    change Ring3D.rr g.r₀ (B.xc t + x) = Ring3D.rr g.r₀ (B.xc t) + x 1
    simp [Ring3D.rr]
    ring
  rw [hfun]
  exact Layer.nodeRows_add hab (Layer.nodeRows_time hrc mt) (trow_O7_aux_d_coordRows jm mt)

/-- The node time rows of `r` in the uniform shape `(ar + 1) rowG c j Rr ^ j`, when the time rows of
`r_c` are at most `ar rowG c j Rr ^ j`. -/
private theorem trow_O7_aux_d_radRows_shp {g : RingGeom} {B : NodeBackground g}
    {a b : ℝ} (hab : a < b)
    {jm : ℕ} {γ : ℕ → ℝ} (hrc : Layer.FunTimeRows (Icc a b) B.rc jm γ) (mt : ℕ)
    {c ar Rr : ℝ} (hc : 1 ≤ c)
    (har0 : 0 ≤ ar) (hRr : 1 ≤ Rr) (har : ∀ j ≤ jm, γ j ≤ ar * (Layer.rowG c j * Rr ^ j)) :
    Layer.NodeTimeRows (Icc a b) (fun t x ↦ B.rad t x) jm mt (fun j m _ ↦
      (ar + 1) * 1 ^ m * (Layer.rowG c j * Rr ^ j)) := by
  refine Layer.nodeRows_mono (trow_O7_aux_d_radRows hab hrc mt) le_rfl le_rfl
    fun j hj m _ t _ ↦ ?_
  have hG1 : 1 ≤ Layer.rowG c j * Rr ^ j := by
    have h1 : 1 ≤ Layer.rowG c j := by unfold Layer.rowG; exact one_le_pow₀ hc
    have h2 : 1 ≤ Rr ^ j := one_le_pow₀ hRr
    nlinarith
  rw [one_pow, mul_one]
  have h := har j hj
  split_ifs <;> nlinarith

/-- Time rows at the node of `1 / r` while the node stays in the admissible region: `(7 r₀ / 8)⁻¹`
times a geometric factor in the space order `m` and `rowG c j` times a geometric factor in the time
order `j`. -/
theorem trow_O7_aux_d_radInvRows {g : RingGeom} {B : NodeBackground g}
    {a b : ℝ} (hab : a < b)
    {jm : ℕ} {γ : ℕ → ℝ} (hrc : Layer.FunTimeRows (Icc a b) B.rc jm γ) (mt : ℕ)
    {c ar Rr : ℝ} (hc : 2 ≤ c)
    (hRr : 1 ≤ Rr) (har : ∀ j ≤ jm, γ j ≤ ar * (Layer.rowG c j * Rr ^ j))
    (hnode : ∀ t ∈ Icc a b, g.NodeOK (B.xc t)) :
    Layer.NodeTimeRows (Icc a b) (fun t x ↦ (B.rad t x)⁻¹) jm mt
      (fun j m _ ↦ (7 * g.r₀ / 8)⁻¹ *
        (36 * c ^ 12 * (max 1 ((ar + 1) * (7 * g.r₀ / 8)⁻¹)) * 4 ^ mt * 1) ^ m *
        (Layer.rowG c j * (3 * c ^ 6 * (max 1 ((ar + 1) * (7 * g.r₀ / 8)⁻¹)) * Rr) ^ j)) := by
  -- At `t = a` the zeroth row gives `0 ≤ γ 0 ≤ ar c⁴`, so `0 ≤ ar`.
  have har0 : 0 ≤ ar := by
    have h0 := ((norm_nonneg _).trans (hrc.2 0 (Nat.zero_le _) a ⟨le_rfl, hab.le⟩)).trans
      (har 0 (Nat.zero_le _))
    exact nonneg_of_mul_nonneg_left h0 (by
      rw [pow_zero, mul_one]; exact pow_pos (by linarith) _)
  have hr0 := g.r₀_pos
  have hδ0 : 0 < 7 * g.r₀ / 8 := by positivity
  set κ' : ℝ := max 1 ((ar + 1) * (7 * g.r₀ / 8)⁻¹)
  have hκ1 : 1 ≤ κ' := le_max_left _ _
  have hD := trow_O7_aux_d_radRows_shp hab hrc mt (by linarith : (1 : ℝ) ≤ c) har0 hRr har
  have hrc_lb : ∀ t ∈ Icc a b, 7 * g.r₀ / 8 ≤ B.rc t := by
    intro t ht
    have hn := hnode t ht
    have h1 : |(B.xc t) 1| ≤ ‖B.xc t‖ := by have := PiLp.norm_apply_le (B.xc t) 1; simpa using this
    have h2 : ‖B.xc t‖ ≤ g.R₀ / 2 := hn
    have := g.R₀_le; have := (abs_le.mp h1).1
    change 7 * g.r₀ / 8 ≤ g.r₀ + (B.xc t) 1
    linarith
  have hradeq : ∀ t (x : R2), B.rad t x = B.rc t + x 1 := by
    intro t x
    simp only [NodeBackground.rad, NodeBackground.rc, RingGeom.radN, RingGeom.rc]
    change Ring3D.rr g.r₀ (B.xc t + x) = Ring3D.rr g.r₀ (B.xc t) + x 1
    simp [Ring3D.rr]; ring
  have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.rad z.1 z.2)
      (Icc a b ×ˢ Metric.ball 0 (g.r₀ / 2)) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.rc z.1) (Icc a b ×ˢ Metric.ball 0 (g.r₀ / 2)) :=
      hrc.1.comp contDiffOn_fst fun z hz ↦ hz.1
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ z.2 1) (Icc a b ×ˢ Metric.ball 0 (g.r₀ / 2)) :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp contDiff_snd).contDiffOn
    have := h1.add h2
    refine this.congr fun z _ ↦ ?_
    exact hradeq z.1 z.2
  have hne : ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) (g.r₀ / 2), B.rad t x ≠ 0 := by
    intro t ht x hx
    rw [hradeq]
    have h1 : |x 1| ≤ ‖x‖ := by have := PiLp.norm_apply_le x 1; simpa using this
    have h2 : ‖x‖ < g.r₀ / 2 := by simpa using hx
    have := hrc_lb t ht; have := (abs_le.mp h1).1
    intro h0; linarith
  have hδ : ∀ t ∈ Icc a b, 0 < 7 * g.r₀ / 8 ∧ 7 * g.r₀ / 8 ≤ |B.rad t 0| := by
    intro t ht
    refine ⟨hδ0, ?_⟩
    rw [hradeq]
    have := hrc_lb t ht
    rw [abs_of_pos (by simp; linarith)]
    simp; linarith
  have hd : ∀ t ∈ Icc a b, ar + 1 ≤ κ' * (7 * g.r₀ / 8) := by
    intro t _
    have : (ar + 1) * (7 * g.r₀ / 8)⁻¹ * (7 * g.r₀ / 8) = ar + 1 := by field_simp
    calc ar + 1 = (ar + 1) * (7 * g.r₀ / 8)⁻¹ * (7 * g.r₀ / 8) := this.symm
      _ ≤ κ' * (7 * g.r₀ / 8) := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ0.le
  exact Layer.nodeRows_inv_shp hab hc (d := fun _ ↦ ar + 1) (δ := fun _ ↦ 7 * g.r₀ / 8) le_rfl
    (zero_le_one.trans hRr) hκ1 hD (by positivity) hsm hne hδ hd (fun _ ↦ by positivity)
      (fun _ ↦ hδ0.le)

end Layer
end Ring
end EulerBlowup
