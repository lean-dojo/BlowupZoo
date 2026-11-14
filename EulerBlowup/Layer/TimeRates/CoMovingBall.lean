/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Layer.Recipe.Tables.SourceBound
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows
import EulerBlowup.Layer.TimeRates.MovingNode

public import EulerBlowup.Layer.TimeRates.Fields
import BoussinesqBlowup.Layer.TimeRates.NodesA
import CAS.CEGA
import EulerBlowup.Layer.TimeRates.NodeColumnB.Jets
import EulerBlowup.Layer.TimeRates.Transport.Smoothness

/-!
# Rows on a ball that moves with the node

On a small ball around the node the swirl of the layer is at most `65 * thetaPark` and its jets have
time rows (`coMovingBallRows_ring`, `nodeTh_thr_ring`).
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

/-- Order budget: with `m0 = ⌊1 / (8 β)⌋ - 10` and `M = ⌈1 / β²⌉`, every `jt ≤ m0` has
`8 jt + 40 ≤ 2 M + 3`. -/
private theorem coMovingBallRows_ring_s_asm_5_aux_budget {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 80) {m0β Mβ : ℕ}
    (hm0β : m0β = Nat.floor (1 / (8 * β)) - 10) (hMβ : Mβ = Nat.ceil (1 / β ^ 2)) {jt : ℕ}
    (hjt : jt ≤ m0β) :
    8 * jt + 40 ≤ 2 * Mβ + 3 := by
  have hi' : (jt : ℝ) ≤ 1 / (8 * β) := by
    have h1 : (m0β : ℝ) ≤ Nat.floor (1 / (8 * β)) := by rw [hm0β]; exact_mod_cast Nat.sub_le _ _
    have h2 : ((Nat.floor (1 / (8 * β)) : ℕ) : ℝ) ≤ 1 / (8 * β) := Nat.floor_le (by positivity)
    exact (show (jt : ℝ) ≤ m0β by exact_mod_cast hjt).trans (h1.trans h2)
  have hMβ' : 1 / β ^ 2 ≤ (Mβ : ℝ) := by rw [hMβ]; exact Nat.le_ceil _
  have hβinv : 80 ≤ 1 / β := by rw [le_div_iff₀ hβ0]; linarith
  have h3 : 1 / (8 * β) = (1 / β) / 8 := by field_simp
  have h4 : 1 / β ^ 2 = (1 / β) * (1 / β) := by field_simp
  have h5 : 80 * (1 / β) ≤ (1 / β) * (1 / β) := mul_le_mul_of_nonneg_right hβinv (by linarith)
  rw [h3] at hi'
  rw [h4] at hMβ'
  have key : (8 * jt + 40 : ℝ) ≤ 2 * Mβ + 3 := by nlinarith
  exact_mod_cast key

/-- Node time rows of `cos Φ` and `sin Φ` from node time rows of the phase `Φ`. -/
private theorem coMovingBallRows_ring_s_unq_4_aux_nodeRows_trig_shp {a b : ℝ} (hab : a < b) {c : ℝ}
    (hc : 2 ≤ c) {Φ : ℝ → R2 → ℝ} {jm mt : ℕ}
    {aφ : ℝ → ℝ} {Λ Rr κ : ℝ} (hΛ : 0 ≤ Λ) (hRr : 0 ≤ Rr) (hκ : 1 ≤ κ) (haφ0 : ∀ t, 0 ≤ aφ t)
    (haφ : ∀ t ∈ Icc a b, aφ t ≤ κ)
    (hΦ : Layer.NodeTimeRows (Icc a b) Φ jm mt (fun j m t ↦
      aφ t * Λ ^ m * (Layer.rowG c j * Rr ^ j)))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Φ z.1 z.2) (Icc a b ×ˢ Metric.ball 0 ρ))
    (h0 : ∀ j ≤ jm, ∀ t ∈ Icc a b, |iteratedDerivWithin j (fun s ↦ Real.cos (Φ s 0)) (Icc a b) t| ≤
      Layer.rowG c j * Rr ^ j ∧
      |iteratedDerivWithin j (fun s ↦ Real.sin (Φ s 0)) (Icc a b) t| ≤ Layer.rowG c j * Rr ^ j) :
    Layer.NodeTimeRows (Icc a b) (fun t x ↦ Real.cos (Φ t x)) jm mt
        (fun j m _ ↦ (3 * c ^ 6 * 2 ^ mt * κ * max Λ 1) ^ m * (Layer.rowG c j * Rr ^ j)) ∧
      Layer.NodeTimeRows (Icc a b) (fun t x ↦ Real.sin (Φ t x)) jm mt
        (fun j m _ ↦ (3 * c ^ 6 * 2 ^ mt * κ * max Λ 1) ^ m * (Layer.rowG c j * Rr ^ j)) := by
  have hc1 : 1 ≤ c := by linarith
  set Κ : ℝ := 3 * c ^ 6 * 2 ^ mt * κ * max Λ 1 with hΚ
  have h36 : (1 : ℝ) ≤ 3 * c ^ 6 := by have : (1 : ℝ) ≤ c ^ 6 := one_le_pow₀ hc1; nlinarith
  have hpre : (1 : ℝ) ≤ 3 * c ^ 6 * 2 ^ mt * κ :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h36 (one_le_pow₀ (by norm_num))) hκ
  have hΛΚ : Λ ≤ Κ := by
    rw [hΚ]
    calc Λ ≤ max Λ 1 := le_max_left _ _
      _ = 1 * max Λ 1 := (one_mul _).symm
      _ ≤ 3 * c ^ 6 * 2 ^ mt * κ * max Λ 1 :=
        mul_le_mul_of_nonneg_right hpre (hΛ.trans (le_max_left _ _))
  have hΚ0 : 0 ≤ Κ := hΛ.trans hΛΚ
  refine timeRows_nodeColumn_ring_s_unq_4_aux_nodeRows_trig hab hρ hsm ?_ mt ?_ hΦ
  · intro j hj t ht
    simp only [pow_zero, one_mul]
    exact h0 j hj t ht
  · intro m hm j _ t ht
    have e1 : (fun (j m : ℕ) (_ : ℝ) ↦ Κ ^ m * (Layer.rowG c j * Rr ^ j)) =
        fun j k t ↦ (fun _ : ℝ ↦ (1 : ℝ)) t * Κ ^ k * (Layer.rowG c j * Rr ^ j) := by norm_num
    have e2 : (fun j' k ↦ (fun j m t ↦ aφ t * Λ ^ m * (Layer.rowG c j * Rr ^ j)) j' (k + 1)) =
        fun j k t ↦ (aφ t * Λ) * Λ ^ k * (Layer.rowG c j * Rr ^ j) := by grind
    rw [e1, e2]
    have h := Layer.nodeConv_shp hc m hΚ0 le_rfl hΛ hΛΚ hRr le_rfl hRr le_rfl (fun _ : ℝ ↦ (1 : ℝ))
        (fun t ↦ aφ t * Λ)
      (fun _ ↦ zero_le_one) (fun t ↦ mul_nonneg (haφ0 t) hΛ) j t
    refine h.trans ?_
    have hrow : 0 ≤ Layer.rowG c j * Rr ^ j := by unfold Layer.rowG; positivity
    have h2m : (2 : ℝ) ^ m ≤ 2 ^ mt := pow_le_pow_right₀ (by norm_num) hm.le
    have haΛ : aφ t * Λ ≤ κ * max Λ 1 :=
      mul_le_mul (haφ t ht) (le_max_left _ _) hΛ (zero_le_one.trans hκ)
    have hstep : 3 * c ^ 6 * 2 ^ m * (1 * (aφ t * Λ)) ≤ Κ := by
      rw [one_mul, hΚ]
      calc 3 * c ^ 6 * 2 ^ m * (aφ t * Λ) ≤ 3 * c ^ 6 * 2 ^ mt * (κ * max Λ 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2m (by positivity)) haΛ (mul_nonneg (haφ0 t) hΛ)
              (by positivity)
        _ = 3 * c ^ 6 * 2 ^ mt * κ * max Λ 1 := by ring
    calc 3 * c ^ 6 * 2 ^ m * (1 * (aφ t * Λ)) * Κ ^ m * (Layer.rowG c j * Rr ^ j)
        ≤ Κ * Κ ^ m * (Layer.rowG c j * Rr ^ j) := by gcongr
      _ = (fun (j m : ℕ) (_ : ℝ) ↦ Κ ^ m * (Layer.rowG c j * Rr ^ j)) j (m + 1) t := by
        simp only [pow_succ]; ring

/-- Node time rows of `G` follow from bounds on its time derivatives at the node and node time rows
of its partial derivatives. -/
private theorem coMovingBallRows_ring_s_asm_6_aux_nodeRows_of_pd {a b : ℝ}
    {G : ℝ → R2 → ℝ} {jm mt : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ} {A0 : ℕ → ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (Icc a b ×ˢ Metric.ball 0 ρ))
    (h0 : ∀ j ≤ jm, ∀ t ∈ Icc a b, |iteratedDerivWithin j (fun s ↦ G s 0) (Icc a b) t| ≤ A0 j t)
    (hpd : ∀ d : Fin 2, Layer.NodeTimeRows (Icc a b) (fun s x ↦ pd d (G s) x) jm mt A) :
    Layer.NodeTimeRows (Icc a b) G jm (mt + 1) (fun j m t ↦
      if m = 0 then A0 j t else A j (m - 1) t) := by
  refine ⟨⟨ρ, hρ, hsm⟩, fun w hw j' hj' t ht ↦ ?_⟩
  rcases List.eq_nil_or_concat w with rfl | ⟨u, d, rfl⟩
  · simpa [iteratedPartialDeriv_word] using h0 j' hj' t ht
  · simp only [List.concat_eq_append] at hw ⊢
    have hEq : (fun s ↦ iteratedPartialDeriv (u ++ [d]) (G s) 0) = fun s ↦
        iteratedPartialDeriv u (fun x ↦ pd d (G s) x) 0 := by
      funext s; rw [Analysis.iterPartial_append]; rfl
    rw [hEq]
    have hu : u.length ≤ mt := by simpa using hw
    have h := (hpd d).2 u hu j' hj' t ht
    have hlen : (u ++ [d]).length = u.length + 1 := by simp
    simpa [hlen] using h

/-- Node time rows of the trigonometric factors of a mode phase `N l X + ϑ`, from node time rows of
`∇X` and `X(0) = 0`. -/
theorem coMovingBallRows_ring_s_asm_6_aux_trigNodeRows {a b : ℝ} (hab : a < b) {c : ℝ} (hc : 2 ≤ c)
    {X : ℝ → R2 → ℝ} {jm mt : ℕ} (N l ϑ : ℝ) {ξn : ℝ → ℝ} {ΛX Rr Mξ : ℝ}
    (hΛX : 0 ≤ ΛX) (hRr : 0 ≤ Rr) (hMξ : 0 ≤ Mξ) (hξ0 : ∀ t, 0 ≤ ξn t)
    (hξ : ∀ t ∈ Icc a b, ξn t ≤ Mξ)
    (hXs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ X z.1 z.2) (Icc a b ×ˢ univ))
    (hX0 : ∀ s ∈ Icc a b, X s 0 = 0)
    (hX : ∀ d : Fin 2, Layer.NodeTimeRows (Icc a b) (fun t x ↦ pd d (X t) x) jm mt
      (fun j m t ↦ ξn t * ΛX ^ m * (Layer.rowG c j * Rr ^ j))) :
    let κ : ℝ := 1 + |ϑ| + |N * l| * Mξ
    let Κ : ℝ := 3 * c ^ 6 * 2 ^ (mt + 1) * κ * max (max ΛX 1) 1
    Layer.NodeTimeRows (Icc a b) (fun s x ↦ Real.cos (N * (l * X s x) + ϑ)) jm (mt + 1)
        (fun j m _ ↦ Κ ^ m * (Layer.rowG c j * Rr ^ j)) ∧
      Layer.NodeTimeRows (Icc a b) (fun s x ↦ Real.sin (N * (l * X s x) + ϑ)) jm (mt + 1)
        (fun j m _ ↦ Κ ^ m * (Layer.rowG c j * Rr ^ j)) := by
  intro κ _
  set Φ : ℝ → R2 → ℝ := fun s x ↦ N * (l * X s x) + ϑ with hΦdef
  have hc1 : (1 : ℝ) ≤ c := by linarith
  have hrow0 : (1 : ℝ) ≤ Layer.rowG c 0 := by unfold Layer.rowG; exact one_le_pow₀ hc1
  have hrowpos : ∀ j, 0 ≤ Layer.rowG c j := fun j ↦ by unfold Layer.rowG; positivity
  have hΦs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Φ z.1 z.2) (Icc a b ×ˢ Metric.ball 0 1) :=
    ((contDiffOn_const.mul (contDiffOn_const.mul hXs)).add contDiffOn_const).mono
      (Set.prod_mono le_rfl (Set.subset_univ _))
  have hpdΦ : ∀ d : Fin 2, ∀ s ∈ Icc a b, ∀ x, pd d (Φ s) x = (N * l) * pd d (X s) x := by
    intro d s _ x
    change fderiv ℝ (fun x ↦ N * (l * X s x) + ϑ) x (e d) = (N * l) * fderiv ℝ (X s) x (e d)
    rw [fderiv_add_const, show (fun x ↦ N * (l * X s x)) =
        (N * l) • X s by funext y; simp [smul_eq_mul]; ring,
      fderiv_const_smul_field]
    simp [smul_eq_mul]
  have hpdΦrows : ∀ d : Fin 2, Layer.NodeTimeRows (Icc a b) (fun s x ↦ pd d (Φ s) x) jm mt
      (fun j m t ↦ |N * l| * (ξn t * ΛX ^ m * (Layer.rowG c j * Rr ^ j))) := fun d ↦
    Layer.nodeRows_congr (Layer.nodeRows_const_mul hab (hX d) (N * l)) one_pos fun t ht x _ ↦
      (hpdΦ d t ht x).symm
  have hΦ0 : ∀ s ∈ Icc a b, Φ s 0 = ϑ := fun s hs ↦ by simp [hΦdef, hX0 s hs]
  have hconst : ∀ (f : ℝ → ℝ) (v : ℝ), (∀ s ∈ Icc a b, f s = v) → ∀ j t, t ∈ Icc a b →
      |iteratedDerivWithin j f (Icc a b) t| ≤ (if j = 0 then |v| else 0) := by
    intro f v hf j t ht
    rw [iteratedDerivWithin_congr (f := f) (g := fun _ ↦ v) hf ht]
    rcases j with _ | j
    · simp
    · simp [iteratedDerivWithin_const]
  have hΦrows : Layer.NodeTimeRows (Icc a b) Φ jm (mt + 1)
      (fun j m t ↦ (1 + |ϑ| + |N * l| * ξn t) * (max ΛX 1) ^ m * (Layer.rowG c j * Rr ^ j)) := by
    have h := coMovingBallRows_ring_s_asm_6_aux_nodeRows_of_pd one_pos hΦs
      (fun j _ t ht ↦ hconst (fun s ↦ Φ s 0) ϑ hΦ0 j t ht) hpdΦrows
    refine Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    have hξt := hξ0 t
    have hR : 0 ≤ Layer.rowG c j * Rr ^ j := mul_nonneg (hrowpos j) (pow_nonneg hRr j)
    have hmax1 : (1 : ℝ) ≤ max ΛX 1 := le_max_right _ _
    have hA0 : 0 ≤ 1 + |ϑ| + |N * l| * ξn t := by nlinarith [hξt, abs_nonneg ϑ, abs_nonneg (N * l)]
    rcases m with _ | m
    · rw [ite_eq_left rfl]
      by_cases hj : j = 0
      · rw [ite_eq_left hj]; subst hj
        have hAϑ : |ϑ| ≤ 1 + |ϑ| + |N * l| * ξn t := by nlinarith [abs_nonneg (N * l), hξt]
        have h1 : (1 : ℝ) ≤ max ΛX 1 ^ 0 * (Layer.rowG c 0 * Rr ^ 0) := by linarith
        calc |ϑ| = |ϑ| * 1 := (mul_one _).symm
          _ ≤ (1 + |ϑ| + |N * l| * ξn t) * (max ΛX 1 ^ 0 * (Layer.rowG c 0 * Rr ^ 0)) :=
            mul_le_mul hAϑ h1 zero_le_one hA0
          _ = (1 + |ϑ| + |N * l| * ξn t) * max ΛX 1 ^ 0 * (Layer.rowG c 0 * Rr ^ 0) := by ring
      · rw [ite_eq_right hj]
        exact mul_nonneg (mul_nonneg hA0 (by positivity)) hR
    · simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
      have h1 : ΛX ^ m ≤ (max ΛX 1) ^ (m + 1) := by
        calc ΛX ^ m ≤ (max ΛX 1) ^ m := pow_le_pow_left₀ hΛX (le_max_left _ _) m
          _ ≤ (max ΛX 1) ^ (m + 1) := pow_le_pow_right₀ hmax1 (by omega)
      have h2 : |N * l| * ξn t ≤ 1 + |ϑ| + |N * l| * ξn t := by linarith [abs_nonneg ϑ]
      calc |N * l| * (ξn t * ΛX ^ m * (Layer.rowG c j * Rr ^ j)) =
            (|N * l| * ξn t) * ΛX ^ m * (Layer.rowG c j * Rr ^ j) := by ring
        _ ≤ (1 + |ϑ| + |N * l| * ξn t) * (max ΛX 1) ^ (m + 1) * (Layer.rowG c j * Rr ^ j) := by
            apply mul_le_mul (mul_le_mul h2 h1 (pow_nonneg hΛX m) hA0) le_rfl hR
                (mul_nonneg hA0 (by positivity))
  have h0 : ∀ j ≤ jm, ∀ t ∈ Icc a b,
      |iteratedDerivWithin j (fun s ↦ Real.cos (Φ s 0)) (Icc a b) t| ≤ Layer.rowG c j * Rr ^ j ∧
      |iteratedDerivWithin j (fun s ↦ Real.sin (Φ s 0)) (Icc a b) t| ≤ Layer.rowG c j * Rr ^ j := by
    intro j _ t ht
    have hR : 0 ≤ Layer.rowG c j * Rr ^ j := mul_nonneg (hrowpos j) (pow_nonneg hRr j)
    have hcos := hconst (fun s ↦ Real.cos (Φ s 0)) (Real.cos ϑ) (fun s hs ↦ by rw [hΦ0 s hs]) j t ht
    have hsin := hconst (fun s ↦ Real.sin (Φ s 0)) (Real.sin ϑ) (fun s hs ↦ by rw [hΦ0 s hs]) j t ht
    rcases j with _ | j
    · simp only [ite_true] at hcos hsin
      rw [pow_zero, mul_one]
      exact ⟨hcos.trans ((Real.abs_cos_le_one _).trans hrow0),
          hsin.trans ((Real.abs_sin_le_one _).trans hrow0)⟩
    · simp only [Nat.succ_ne_zero, ite_false] at hcos hsin
      exact ⟨hcos.trans hR, hsin.trans hR⟩
  have hκ : 1 ≤ κ := by
    change 1 ≤ 1 + |ϑ| + |N * l| * Mξ
    nlinarith [abs_nonneg ϑ, abs_nonneg (N * l)]
  have := coMovingBallRows_ring_s_unq_4_aux_nodeRows_trig_shp hab hc (aφ := fun t ↦
      1 + |ϑ| + |N * l| * ξn t)
    (Λ := max ΛX 1) (Rr := Rr) (κ := κ) (le_trans zero_le_one (le_max_right _ _)) hRr hκ
    (fun t ↦ by nlinarith [hξ0 t, abs_nonneg ϑ, abs_nonneg (N * l)]) (fun t ht ↦ by
      change 1 + |ϑ| + |N * l| * ξn t ≤ 1 + |ϑ| + |N * l| * Mξ
      nlinarith [hξ t ht, abs_nonneg (N * l)]) hΦrows one_pos hΦs h0
  exact this

/-- `0 ≤ c (log N) ^ c envScale n ≤ c (log N) ^ c 64 θ_park` under the amplitude bound. -/
theorem coMovingBallRows_ring_s_asm_5_aux_ag_le {κ : ℝ} {g : RingGeom} {B : Layer.NodeBackground g}
    (p : Layer.LayerParams) (R : Layer.NodeRecipeKin κ p.M B)
    (hA : Layer.AmpBound p R) (hN1 : 1 ≤ p.N) (c : ℝ) (hc : 0 ≤ c) (n : ℕ) (hn : 1 ≤ n) (t : ℝ)
    (ht : t ∈ Icc B.tIn B.τ) :
    0 ≤ c * Real.log p.N ^ c * Layer.envScale p R n t ∧
      c * Real.log p.N ^ c * Layer.envScale p R n t ≤
        c * Real.log p.N ^ c * (64 * p.thetaPark) := by
  obtain ⟨hg0, hgle2⟩ := hA t ht
  have hpark0 : 0 ≤ p.thetaPark := by
    unfold Layer.LayerParams.thetaPark; exact Real.rpow_nonneg (by linarith) _
  have hgle : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by linarith
  have hlog : 0 ≤ Real.log p.N := Real.log_nonneg hN1
  have hpre : 0 ≤ c * Real.log p.N ^ c := mul_nonneg hc (Real.rpow_nonneg hlog _)
  have hΘ : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : p.N ^ (-(p.β * ((n : ℝ) - 1))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by nlinarith [p.β_pos])
  have hpow0 : 0 ≤ p.N ^ (-(p.β * ((n : ℝ) - 1))) := Real.rpow_nonneg (by linarith) _
  have he0 : 0 ≤ Layer.envScale p R n t := by
    unfold Layer.envScale; exact mul_nonneg (mul_nonneg hg0 hΘ) hpow0
  have he : Layer.envScale p R n t ≤ 64 * p.thetaPark := by
    unfold Layer.envScale
    calc R.growth t * p.thetaSeed * p.N ^ (-(p.β * ((n : ℝ) - 1))) ≤ R.growth t * p.thetaSeed * 1 :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hg0 hΘ)
      _ ≤ 64 * p.thetaPark := by rw [mul_one]; exact hgle
  exact ⟨mul_nonneg hpre he0, mul_le_mul_of_nonneg_left he hpre⟩

/-- Node time rows of the packet factors of the layer swirl, with an explicit rate and time-row
base. -/
theorem coMovingBallRows_ring_s_asm_5_aux_packetFactors (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ → 0 ≤ bbar →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (mt : ℕ), mt + 1 ≤ 2 * p.M + 3 →
      ∀ (cX MX Mξ : ℝ), 2 ≤ cX → 1 ≤ MX → 0 ≤ Mξ →
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ R.X z.1 z.2) (Icc t₁ B.τ ×ˢ univ) →
        (∀ s ∈ Icc t₁ B.τ, R.X s 0 = 0) →
        (∀ t ∈ Icc t₁ B.τ, ‖R.xiN t‖ ≤ Mξ) →
        (∀ (mt' : ℕ) (d : Fin 2),
          Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (R.X t) x) (i + 1) mt'
          (fun j m t ↦ ‖R.xiN t‖ * (2 * MX * K.P) ^ m * (Layer.rowG cX j * (L + K.P ^ 2) ^ j))) →
      ∀ n ∈ Finset.range p.M, ∀ l ∈ Finset.range ((Layer.piece Pr p R Nprev (n + 1)).th.L + 1),
        ∀ q : Fin 2,
        Layer.NodeTimeRows (Icc t₁ B.τ) ((Layer.piece Pr p R Nprev (n + 1)).th.g l q)
          (i + 1) (mt + 1)
          (fun j m t ↦ (c * Real.log p.N ^ c * Layer.envScale p R (n + 1) t) *
            (max (c * Real.log p.N ^ c * Layer.lamPow p 1)
              (3 * cX ^ 6 * 2 ^ (mt + 1) * (3 + p.N * 2 ^ p.M * Mξ) *
                max (max (2 * MX * K.P) 1) 1)) ^ m *
            (Layer.rowG (max c cX) j * (max (c * (L + bbar * B.sigma κ)) (L + K.P ^ 2)) ^ j)) ∧
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun s x ↦ Real.sin (Layer.Pres2.phase R.X p.N l q s x))
          (i + 1) (mt + 1)
          (fun j m _ ↦ 1 *
            (max (c * Real.log p.N ^ c * Layer.lamPow p 1)
              (3 * cX ^ 6 * 2 ^ (mt + 1) * (3 + p.N * 2 ^ p.M * Mξ) *
                max (max (2 * MX * K.P) 1) 1)) ^ m *
            (Layer.rowG (max c cX) j * (max (c * (L + bbar * B.sigma κ)) (L + K.P ^ 2)) ^ j)) := by
  obtain ⟨c, hc2, Nthr, _, hP⟩ := Layer.nodeRows_piece_ring g Pr β Cg hCg
  refine ⟨c, hc2, Nthr, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hbbar hamp mt hmt cX MX Mξ hcX
      hMX hMξ hXs hX0 hξ hXr
    n hn l hl q
  have hnM : n + 1 ≤ p.M := by have := Finset.mem_range.1 hn; omega
  have hab : t₁ < B.τ := ht₁τ
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N :=
    le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith only [this]) hG.N_ge
  have hlog0 : 0 ≤ Real.log p.N := Real.log_nonneg hN1
  have hc0 : 0 ≤ c := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hNprev : 0 ≤ Nprev⁻¹ := inv_nonneg.2 (zero_le_one.trans hG.Nprev.1)
  have hera : ∀ t ∈ Icc t₁ B.τ, t ∈ Icc B.tIn B.τ := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  set Λ : ℝ := max (c * Real.log p.N ^ c * Layer.lamPow p 1)
      (3 * cX ^ 6 * 2 ^ (mt + 1) * (3 + p.N * 2 ^ p.M * Mξ) * max (max (2 * MX * K.P) 1) 1)
  set RR : ℝ := max (c * (L + bbar * B.sigma κ)) (L + K.P ^ 2)
  have hlam0 : 0 ≤ Layer.lamPow p 1 := (Layer.lamPow_pos p 1).le
  have hΛ1 : 0 ≤ c * Real.log p.N ^ c * Layer.lamPow p 1 := by positivity
  have hΛ0 : 0 ≤ Λ := hΛ1.trans (le_max_left _ _)
  have hR1 : 0 ≤ c * (L + bbar * B.sigma κ) := by positivity
  have hrowG : ∀ (c' : ℝ) (j : ℕ), 1 ≤ c' → c' ≤ max c cX →
      Layer.rowG c' j ≤ Layer.rowG (max c cX) j := by
    intro c' j h1 h2; unfold Layer.rowG; exact pow_le_pow_left₀ (by linarith) h2 _
  have hmt' : mt + 1 ≤ 2 * p.M + 3 + (p.M - (n + 1)) * (2 * p.M + 2) :=
    le_trans hmt (Nat.le_add_right _ _)
  have hG1 :=
    (hP p hpβ hpN R K Nprev hH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hamp (n + 1) (by omega)
        hnM l q (mt + 1) hmt').1.1
  refine ⟨Layer.nodeRows_mono hG1 le_rfl le_rfl (fun j _ m _ t ht ↦ ?_), ?_⟩
  · obtain ⟨hag0, -⟩ := coMovingBallRows_ring_s_asm_5_aux_ag_le p R hA hN1 c hc0 (n + 1)
        (by omega) t (hera t ht)
    have h1 : (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m ≤ Λ ^ m :=
      pow_le_pow_left₀ hΛ1 (le_max_left _ _) m
    have h2 : Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j ≤
        Layer.rowG (max c cX) j * RR ^ j :=
      mul_le_mul (hrowG c j (by linarith) (le_max_left _ _))
        (pow_le_pow_left₀ hR1 (le_max_left _ _) j)
        (by positivity) (by unfold Layer.rowG; positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hag0) h2 (by unfold Layer.rowG; positivity)
        (mul_nonneg hag0 (pow_nonneg hΛ0 _))
  have hΛX : 0 ≤ 2 * MX * K.P := by positivity
  have hRr : 0 ≤ L + K.P ^ 2 := by positivity
  obtain ⟨-, hT0⟩ := coMovingBallRows_ring_s_asm_6_aux_trigNodeRows hab hcX (X := R.X) (jm := i + 1)
      (mt := mt) p.N (l : ℝ) (Analysis.slotPhase q)
    (ξn := fun t ↦ ‖R.xiN t‖) (ΛX := 2 * MX * K.P) (Rr := L + K.P ^ 2)
      (Mξ := Mξ) hΛX hRr hMξ (fun t ↦ norm_nonneg _)
    hξ hXs hX0 (fun d ↦ hXr mt d)
  have hsp : |Analysis.slotPhase q| ≤ 2 := by
    unfold Analysis.slotPhase
    have hq : ((q : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp q.isLt
    rw [abs_of_nonneg (by positivity)]
    nlinarith [Real.pi_le_four, Real.pi_pos]
  have hlL : l ≤ 2 ^ p.M := by
    have h1 := (Layer.piece_bands_ring Pr p R Nprev (n + 1) (by omega)).1
    have h2 : l ≤ (Layer.piece Pr p R Nprev (n + 1)).th.L :=
      Nat.lt_succ_iff.mp (Finset.mem_range.1 hl)
    exact h2.trans (h1.trans (Nat.pow_le_pow_right (by norm_num) hnM))
  have hNl : |p.N * (l : ℝ)| ≤ p.N * 2 ^ p.M := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlL) hNpos.le
  have hκ : 1 + |Analysis.slotPhase q| + |p.N * (l : ℝ)| * Mξ ≤ 3 + p.N * 2 ^ p.M * Mξ := by
    have := mul_le_mul_of_nonneg_right hNl hMξ
    linarith
  have hΚΛ : 3 * cX ^ 6 * 2 ^ (mt + 1) * (1 + |Analysis.slotPhase q| + |p.N * (l : ℝ)| * Mξ) *
      max (max (2 * MX * K.P) 1) 1 ≤ Λ := by
    refine le_trans ?_ (le_max_right _ _)
    have : 0 ≤ max (max (2 * MX * K.P) 1) 1 := le_trans zero_le_one (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ (by positivity)) this
  have hΚ0 : 0 ≤ 3 * cX ^ 6 * 2 ^ (mt + 1) * (1 + |Analysis.slotPhase q| + |p.N * (l : ℝ)| * Mξ) *
      max (max (2 * MX * K.P) 1) 1 := by
    positivity
  have hT1 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun s x ↦
      Real.sin (p.N * ((l : ℝ) * R.X s x) + Analysis.slotPhase q)) (i + 1) (mt + 1)
      (fun j m t ↦ 1 * Λ ^ m * (Layer.rowG (max c cX) j * RR ^ j)) := by
    refine Layer.nodeRows_mono hT0 le_rfl le_rfl (fun j _ m _ t _ ↦ ?_)
    rw [one_mul]
    exact mul_le_mul (pow_le_pow_left₀ hΚ0 hΚΛ m)
      (mul_le_mul (hrowG cX j (by linarith) (le_max_right _ _))
        (pow_le_pow_left₀ hRr (le_max_right _ _) j)
        (by positivity) (by unfold Layer.rowG; positivity))
      (by unfold Layer.rowG; positivity) (pow_nonneg hΛ0 _)
  exact Layer.nodeRows_congr hT1 one_pos (fun t _ x _ ↦ by simp only [Layer.Pres2.phase, mul_assoc])

/-- The rate of those node time rows is at most `(cP + 24 cX⁶ 2 ^ (k + Mβ)) lg ^ max cP (4 Cg) N`.
-/
theorem coMovingBallRows_ring_s_asm_5_aux_Lam_le {cP cX lg N lam P Mξ G Cg : ℝ} {k Mβ : ℕ}
    (hcP : 2 ≤ cP) (hcX : 2 ≤ cX) (hlg : 1 ≤ lg)
    (hG : G = lg ^ Cg) (hN : 1 ≤ N) (hlam0 : 0 ≤ lam) (hlam : lam ≤ N) (hP1 : 1 ≤ P) (hPG : P ≤ G)
    (hMξ : Mξ ≤ G) :
    max (cP * lg ^ cP * lam) (3 * cX ^ 6 * 2 ^ k * (3 + N * 2 ^ Mβ * Mξ) *
      max (max (2 * (G ^ 2) * P) 1) 1) ≤
      (cP + 24 * cX ^ 6 * 2 ^ (k + Mβ)) * lg ^ max cP (4 * Cg) * N := by
  have hG1 : 1 ≤ G := hP1.trans hPG
  have hG0 : 0 ≤ G := by linarith
  have hlg0 : 0 ≤ lg := by linarith
  have hq : lg ^ cP ≤ lg ^ max cP (4 * Cg) := Real.rpow_le_rpow_of_exponent_le hlg (le_max_left _ _)
  have hq' : G ^ 4 ≤ lg ^ max cP (4 * Cg) := by
    rw [hG, ← Real.rpow_natCast, ← Real.rpow_mul hlg0]
    exact Real.rpow_le_rpow_of_exponent_le hlg (by push_cast; linarith [le_max_right cP (4 * Cg)])
  refine max_le ?_ ?_
  · calc cP * lg ^ cP * lam ≤ cP * lg ^ max cP (4 * Cg) * N := by gcongr
      _ ≤ (cP + 24 * cX ^ 6 * 2 ^ (k + Mβ)) * lg ^ max cP (4 * Cg) * N := by
          have : 0 ≤ 24 * cX ^ 6 * 2 ^ (k + Mβ) * (lg ^ max cP (4 * Cg) * N) := by positivity
          nlinarith
  · have h3 : 3 + N * 2 ^ Mβ * Mξ ≤ 4 * (N * 2 ^ Mβ * G) := by
      have h1 : (1 : ℝ) ≤ N * 2 ^ Mβ * G :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ (by norm_num))) hG1
      have h2 : N * 2 ^ Mβ * Mξ ≤ N * 2 ^ Mβ * G := mul_le_mul_of_nonneg_left hMξ (by positivity)
      linarith
    have hm : max (max (2 * (G ^ 2) * P) 1) 1 ≤ 2 * G ^ 3 := by
      have h1 : 2 * G ^ 2 * P ≤ 2 * G ^ 3 := by nlinarith [pow_nonneg hG0 2]
      have h2 : (1 : ℝ) ≤ 2 * G ^ 3 := by nlinarith [one_le_pow₀ (n := 3) hG1]
      exact max_le (max_le h1 h2) h2
    calc 3 * cX ^ 6 * 2 ^ k * (3 + N * 2 ^ Mβ * Mξ) * max (max (2 * (G ^ 2) * P) 1) 1
        ≤ 3 * cX ^ 6 * 2 ^ k * (4 * (N * 2 ^ Mβ * G)) * (2 * G ^ 3) := by
          have : 0 ≤ max (max (2 * (G ^ 2) * P) 1) 1 := le_trans zero_le_one (le_max_right _ _)
          gcongr
      _ = 24 * cX ^ 6 * 2 ^ (k + Mβ) * G ^ 4 * N := by rw [pow_add]; ring
      _ ≤ 24 * cX ^ 6 * 2 ^ (k + Mβ) * lg ^ max cP (4 * Cg) * N := by gcongr
      _ ≤ (cP + 24 * cX ^ 6 * 2 ^ (k + Mβ)) * lg ^ max cP (4 * Cg) * N := by
          have : 0 ≤ cP * (lg ^ max cP (4 * Cg) * N) := by positivity
          nlinarith

/-- The amplitude factor of those node time rows is at most a constant times
`lg ^ (cP + qΛ) θ_park N`. -/
theorem coMovingBallRows_ring_s_asm_5_aux_A_le {M : ℕ} {Mβ : ℕ} (hM : M ≤ Mβ) (Lb : ℕ → ℕ)
    (hLb : ∀ n < M, Lb n ≤ 2 ^ Mβ) (ag : ℕ → ℝ → ℝ)
    {c cP lg θp Λ CΛ qΛ N : ℝ} (hcP : 0 ≤ cP) (hlg : 1 ≤ lg) (hθp : 0 ≤ θp)
    (hN : 0 ≤ N) (hCΛ : 0 ≤ CΛ)
    (t : ℝ) (hag0 : ∀ n, 0 ≤ ag n t) (hag : ∀ n < M, ag n t ≤ cP * lg ^ cP * (64 * θp))
    (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ CΛ * lg ^ qΛ * N) :
    (∑ n ∈ Finset.range M, (((Lb n : ℕ) : ℝ) + 1) * (2 * (3 * c ^ 6 * ag n t))) * (2 * Λ) ≤
      (768 * Mβ * (2 ^ Mβ + 1) * c ^ 6 * cP * CΛ) * lg ^ (cP + qΛ) * (θp * N) := by
  have hterm : ∀ n ∈ Finset.range M, (((Lb n : ℕ) : ℝ) + 1) * (2 * (3 * c ^ 6 * ag n t)) ≤
      ((2 : ℝ) ^ Mβ + 1) * (2 * (3 * c ^ 6 * (cP * lg ^ cP * (64 * θp)))) := by
    intro n hn
    have hnM := Finset.mem_range.1 hn
    have h1 : ((Lb n : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ Mβ + 1 := by
      have := hLb n hnM; exact_mod_cast Nat.succ_le_succ this
    have h2 : 2 * (3 * c ^ 6 * ag n t) ≤ 2 * (3 * c ^ 6 * (cP * lg ^ cP * (64 * θp))) := by
      have := hag n hnM; gcongr
    exact mul_le_mul h1 h2 (by have := hag0 n; positivity) (by positivity)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hMr : (M : ℝ) ≤ Mβ := by exact_mod_cast hM
  calc (∑ n ∈ Finset.range M, (((Lb n : ℕ) : ℝ) + 1) * (2 * (3 * c ^ 6 * ag n t))) * (2 * Λ)
      ≤ ((M : ℝ) * (((2 : ℝ) ^ Mβ + 1) * (2 * (3 * c ^ 6 * (cP * lg ^ cP * (64 * θp)))))) *
        (2 * (CΛ * lg ^ qΛ * N)) :=
        mul_le_mul hsum (by linarith) (by positivity) (by positivity)
    _ ≤ ((Mβ : ℝ) * (((2 : ℝ) ^ Mβ + 1) * (2 * (3 * c ^ 6 * (cP * lg ^ cP * (64 * θp)))))) *
        (2 * (CΛ * lg ^ qΛ * N)) := by
        gcongr
    _ = (768 * Mβ * (2 ^ Mβ + 1) * c ^ 6 * cP * CΛ) * (lg ^ cP * lg ^ qΛ) * (θp * N) := by ring
    _ = (768 * Mβ * (2 ^ Mβ + 1) * c ^ 6 * cP * CΛ) * lg ^ (cP + qΛ) * (θp * N) := by cas

/-- Node time rows of a finite sum of envelope-times-trigonometric products, from those of the
factors. -/
private theorem coMovingBallRows_ring_s_pot_12_aux_sumPackets0 {a b : ℝ} (hab : a < b) {c : ℝ}
    (hc : 2 ≤ c) {jm mt : ℕ}
    (M : ℕ) (Lb : ℕ → ℕ) (G : ℕ → ℕ → Fin 2 → ℝ → R2 → ℝ) (T : ℕ → Fin 2 → ℝ → R2 → ℝ)
    (ag : ℕ → ℝ → ℝ) (hag : ∀ n t, 0 ≤ ag n t) {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R)
    (hG : ∀ n ∈ Finset.range M, ∀ l ∈ Finset.range (Lb n + 1), ∀ q : Fin 2,
      Layer.NodeTimeRows (Icc a b) (G n l q) jm mt (fun j m t ↦
        ag n t * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (hT : ∀ n ∈ Finset.range M, ∀ l ∈ Finset.range (Lb n + 1), ∀ q : Fin 2,
      Layer.NodeTimeRows (Icc a b) (T l q) jm mt (fun j m _ ↦ 1 * Λ ^ m * (Layer.rowG c j * R ^ j)))
    (F : ℝ → R2 → ℝ)
    (hF : ∀ s ∈ Icc a b, ∀ x : R2, F s x = ∑ n ∈ Finset.range M, ∑ l ∈ Finset.range (Lb n + 1),
      ∑ q : Fin 2, G n l q s x * T l q s x) :
    Layer.NodeTimeRows (Icc a b) F jm mt
      (fun j m t ↦ (∑ n ∈ Finset.range M, ((Lb n : ℝ) + 1) * (2 * (3 * c ^ 6 * ag n t))) *
        (2 * Λ) ^ m *
        (Layer.rowG c j * R ^ j)) := by
  have hP : ∀ n ∈ Finset.range M, ∀ l ∈ Finset.range (Lb n + 1), ∀ q : Fin 2,
      Layer.NodeTimeRows (Icc a b) (fun s x ↦ G n l q s x * T l q s x) jm mt
        (fun j m t ↦ (3 * c ^ 6 * (ag n t * 1)) * (2 * Λ) ^ m * (Layer.rowG c j * R ^ j)) :=
    fun n hn l hl q ↦ Layer.nodeRows_shp_mul hab hc (hag n) (fun _ ↦ zero_le_one) hΛ
      le_rfl hΛ le_rfl
      hR le_rfl hR le_rfl
      (hG n hn l hl q) (hT n hn l hl q)
  have hQ : ∀ n ∈ Finset.range M, ∀ l ∈ Finset.range (Lb n + 1),
      Layer.NodeTimeRows (Icc a b) (fun s x ↦ ∑ q : Fin 2, G n l q s x * T l q s x) jm mt
        (fun j m t ↦ ∑ q : Fin 2, (3 * c ^ 6 * (ag n t * 1)) * (2 * Λ) ^ m *
          (Layer.rowG c j * R ^ j)) :=
    fun n hn l hl ↦ Layer.nodeRows_sum hab (Finset.univ : Finset (Fin 2)) (fun q _ ↦ hP n hn l hl q)
  have hL : ∀ n ∈ Finset.range M,
      Layer.NodeTimeRows (Icc a b) (fun s x ↦ ∑ l ∈ Finset.range (Lb n + 1), ∑ q : Fin 2,
        G n l q s x * T l q s x) jm mt
        (fun j m t ↦ ∑ l ∈ Finset.range (Lb n + 1), ∑ q : Fin 2,
          (3 * c ^ 6 * (ag n t * 1)) * (2 * Λ) ^ m * (Layer.rowG c j * R ^ j)) :=
    fun n hn ↦ Layer.nodeRows_sum hab (Finset.range (Lb n + 1)) (fun l hl ↦ hQ n hn l hl)
  have hS : Layer.NodeTimeRows (Icc a b)
      (fun s x ↦ ∑ n ∈ Finset.range M, ∑ l ∈ Finset.range (Lb n + 1), ∑ q : Fin 2,
        G n l q s x * T l q s x) jm mt
      (fun j m t ↦ ∑ n ∈ Finset.range M, ∑ l ∈ Finset.range (Lb n + 1), ∑ q : Fin 2,
        (3 * c ^ 6 * (ag n t * 1)) * (2 * Λ) ^ m * (Layer.rowG c j * R ^ j)) :=
    Layer.nodeRows_sum hab (Finset.range M) (fun n hn ↦ hL n hn)
  have hF' : Layer.NodeTimeRows (Icc a b) F jm mt
      (fun j m t ↦ ∑ n ∈ Finset.range M, ∑ l ∈ Finset.range (Lb n + 1), ∑ q : Fin 2,
        (3 * c ^ 6 * (ag n t * 1)) * (2 * Λ) ^ m * (Layer.rowG c j * R ^ j)) :=
    Layer.nodeRows_congr hS zero_lt_one (fun t ht x _ ↦ (hF t ht x).symm)
  refine Layer.nodeRows_mono hF' le_rfl le_rfl (fun j _ m _ t _ ↦ le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
      nsmul_eq_mul, mul_one]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  push_cast
  ring

/-- Node time rows of the layer swirl. -/
private theorem coMovingBallRows_ring_s_pot_12_aux_gamLayerNodeRows0 (Pr : Layer.Profiles) {a b : ℝ}
    (hab : a < b) {c : ℝ} (hc : 2 ≤ c)
    {jm mt : ℕ} (p : Layer.LayerParams) {κ : ℝ} {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (Nprev : ℝ)
    (ag : ℕ → ℝ → ℝ) (hag : ∀ n t, 0 ≤ ag n t) {Λ Rr : ℝ} (hΛ : 0 ≤ Λ) (hRr : 0 ≤ Rr)
    (hG : ∀ n ∈ Finset.range p.M, ∀ l ∈ Finset.range ((Layer.piece Pr p R Nprev (n + 1)).th.L + 1),
      ∀ q : Fin 2,
      Layer.NodeTimeRows (Icc a b) ((Layer.piece Pr p R Nprev (n + 1)).th.g l q) jm mt
        (fun j m t ↦ ag n t * Λ ^ m * (Layer.rowG c j * Rr ^ j)))
    (hT : ∀ n ∈ Finset.range p.M, ∀ l ∈ Finset.range ((Layer.piece Pr p R Nprev (n + 1)).th.L + 1),
      ∀ q : Fin 2,
      Layer.NodeTimeRows (Icc a b) (fun s x ↦ Real.sin (Layer.Pres2.phase R.X p.N l q s x)) jm mt
        (fun j m _ ↦ 1 * Λ ^ m * (Layer.rowG c j * Rr ^ j))) :
    Layer.NodeTimeRows (Icc a b) (Layer.gamLayer Pr p R Nprev) jm mt
      (fun j m t ↦ (∑ n ∈ Finset.range p.M, (((Layer.piece Pr p R Nprev (n + 1)).th.L : ℝ) + 1) *
        (2 * (3 * c ^ 6 * ag n t))) *
        (2 * Λ) ^ m * (Layer.rowG c j * Rr ^ j)) :=
  coMovingBallRows_ring_s_pot_12_aux_sumPackets0 hab hc p.M (fun n ↦
    (Layer.piece Pr p R Nprev (n + 1)).th.L)
    (fun n l q ↦ (Layer.piece Pr p R Nprev (n + 1)).th.g l q) (fun l q s x ↦
      Real.sin (Layer.Pres2.phase R.X p.N l q s x))
    ag hag hΛ hRr hG hT (Layer.gamLayer Pr p R Nprev)
    (fun s _ x ↦ by simp only [Layer.gamLayer, Layer.gamUpTo, Layer.Pres2.realTh])

/-- The node jets of the time derivatives of the layer swirl are bounded by its node time rows. -/
private theorem coMovingBallRows_ring_s_pot_12_aux_gamLayerJets (Pr : Layer.Profiles)
    {a b : ℝ} (hab : a < b)
    {c : ℝ} (hc : 2 ≤ c)
    {jm mt : ℕ} (p : Layer.LayerParams) {κ : ℝ} {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (Nprev : ℝ)
    (hΓ : Layer.EnvSmooth (Icc a b) (Layer.gamLayer Pr p R Nprev))
    (ag : ℕ → ℝ → ℝ) (hag : ∀ n t, 0 ≤ ag n t) {Λ Rr : ℝ} (hΛ : 0 ≤ Λ) (hRr : 0 ≤ Rr)
    (hG : ∀ n ∈ Finset.range p.M, ∀ l ∈ Finset.range ((Layer.piece Pr p R Nprev (n + 1)).th.L + 1),
      ∀ q : Fin 2,
      Layer.NodeTimeRows (Icc a b) ((Layer.piece Pr p R Nprev (n + 1)).th.g l q) jm mt
        (fun j m t ↦ ag n t * Λ ^ m * (Layer.rowG c j * Rr ^ j)))
    (hT : ∀ n ∈ Finset.range p.M, ∀ l ∈ Finset.range ((Layer.piece Pr p R Nprev (n + 1)).th.L + 1),
      ∀ q : Fin 2,
      Layer.NodeTimeRows (Icc a b) (fun s x ↦ Real.sin (Layer.Pres2.phase R.X p.N l q s x)) jm mt
        (fun j m _ ↦ 1 * Λ ^ m * (Layer.rowG c j * Rr ^ j))) :
    (∀ j' (t : ℝ), t ∈ Icc a b →
      ContDiff ℝ ∞ (fun y ↦ iteratedDerivWithin j' (fun s ↦
        Layer.gamLayer Pr p R Nprev s y) (Icc a b) t)) ∧
    ∀ (w : List (Fin 2)), w.length ≤ mt → ∀ j' ≤ jm, ∀ t ∈ Icc a b,
      |iteratedPartialDeriv w (fun y ↦
          iteratedDerivWithin j' (fun s ↦ Layer.gamLayer Pr p R Nprev s y) (Icc a b) t) 0| ≤
        (∑ n ∈ Finset.range p.M, (((Layer.piece Pr p R Nprev (n + 1)).th.L : ℝ) + 1) *
          (2 * (3 * c ^ 6 * ag n t))) *
          (2 * Λ) ^ w.length * (Layer.rowG c j' * Rr ^ j') := by
  have hN := coMovingBallRows_ring_s_pot_12_aux_gamLayerNodeRows0 Pr hab hc p R Nprev ag
      hag hΛ hRr hG hT
  refine ⟨fun j' t ht ↦ Layer.timeRows_mul_fun_aux_xsmooth hab _ hΓ j' t ht, ?_⟩
  intro w hw j' hj' t ht
  rw [KN_movingNode_jets_rows_aux_commW hab _ hΓ w j' t ht 0]
  exact hN.2 w hw j' hj' t ht

/-- A derivative of order `|v|` of `G` has `C^k` norm on `S` at most the `C^{k + |v|}` norm of `G`.
-/
private theorem coMovingBallRows_ring_s_asm_7_aux_cnormOn_iterPartial (S : Set R2) (k : ℕ)
    (v : List (Fin 2)) (G : R2 → ℝ) :
    Analysis.cnormOn S k (iteratedPartialDeriv v G) ≤ Analysis.cnormOn S (k + v.length) G := by
  unfold Analysis.cnormOn
  refine iSup₂_le fun w hw ↦ iSup₂_le fun x hx ↦ ?_
  rw [← Analysis.iterPartial_append]
  exact le_iSup₂_of_le (w ++ v) (by rw [List.length_append]; omega) (le_iSup₂_of_le x hx le_rfl)

/-- A Taylor polynomial whose jets are at most `J Λ ^ (p + q)` is at most `(M + 1)² J` where
`Λ |y| ≤ 1`. -/
private theorem coMovingBallRows_ring_s_asm_7_aux_taylorTrunc_le (M : ℕ) (h : R2 → ℝ) (J Λ : ℝ)
    (hJ : 0 ≤ J) (hΛ : 1 ≤ Λ)
    (hjet : ∀ p q : ℕ, p + q ≤ M → |Analysis.mixedPartial p q h 0| ≤ J * Λ ^ (p + q)) (y : R2)
    (hy : Λ * ‖y‖ ≤ 1) :
    |Analysis.taylorTrunc M h y| ≤ ((M : ℝ) + 1) ^ 2 * J := by
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hy0 : ∀ c : Fin 2, |y c| ≤ ‖y‖ := fun c ↦ by
    have := PiLp.norm_apply_le y c; rwa [Real.norm_eq_abs] at this
  have hny : 0 ≤ ‖y‖ := norm_nonneg _
  have hΛy1 : Λ * ‖y‖ ≤ 1 := hy
  have hterm : ∀ i ∈ Finset.range (M + 1), ∀ j ∈ Finset.range (i + 1),
      |(y 0) ^ j * (y 1) ^ (i - j) / ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) *
          Analysis.mixedPartial j (i - j) h 0| ≤ J := by
    intro i hi j hj
    have hi' : i ≤ M := by have := Finset.mem_range.1 hi; omega
    have hj' : j ≤ i := by have := Finset.mem_range.1 hj; omega
    have hfac : (1 : ℝ) ≤ (Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ) := by
      have h1 : (1 : ℝ) ≤ Nat.factorial j := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos j)
      have h2 : (1 : ℝ) ≤ Nat.factorial (i - j) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (i - j))
      nlinarith
    have hmon : |(y 0) ^ j * (y 1) ^ (i - j)| ≤ ‖y‖ ^ i := by
      rw [abs_mul, abs_pow, abs_pow]
      calc |y 0| ^ j * |y 1| ^ (i - j) ≤ ‖y‖ ^ j * ‖y‖ ^ (i - j) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hy0 0) _)
              (pow_le_pow_left₀ (abs_nonneg _) (hy0 1) _)
              (pow_nonneg (abs_nonneg _) _) (pow_nonneg hny _)
        _ = ‖y‖ ^ i := by rw [← pow_add]; congr 1; omega
    have hjet' := hjet j (i - j) (by omega)
    have hpq : j + (i - j) = i := by omega
    rw [hpq] at hjet'
    rw [abs_mul, abs_div]
    have hden : |((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ))| =
        (Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ) :=
      abs_of_pos (by positivity)
    rw [hden]
    have h1 : |(y 0) ^ j * (y 1) ^ (i - j)| /
        ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) ≤ ‖y‖ ^ i :=
      (div_le_self (abs_nonneg _) hfac).trans hmon
    calc |(y 0) ^ j * (y 1) ^ (i - j)| / ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) *
          |Analysis.mixedPartial j (i - j) h 0|
        ≤ ‖y‖ ^ i * (J * Λ ^ i) := mul_le_mul h1 hjet' (abs_nonneg _) (pow_nonneg hny _)
      _ = J * (Λ * ‖y‖) ^ i := by rw [mul_pow]; ring
      _ ≤ J * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (mul_nonneg hΛ0 hny) hΛy1) hJ
      _ = J := mul_one _
  unfold Analysis.taylorTrunc
  calc |∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (i + 1),
        (y 0) ^ j * (y 1) ^ (i - j) / ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) *
          Analysis.mixedPartial j (i - j) h 0|
      ≤ ∑ i ∈ Finset.range (M + 1), ∑ j ∈ Finset.range (i + 1),
        |(y 0) ^ j * (y 1) ^ (i - j) / ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) *
            Analysis.mixedPartial j (i - j) h 0| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
              Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ Finset.range (M + 1), ∑ _ ∈ Finset.range (i + 1), J := Finset.sum_le_sum fun i hi ↦
        Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
    _ = ∑ i ∈ Finset.range (M + 1), ((i : ℝ) + 1) * J := by norm_num
    _ ≤ ∑ i ∈ Finset.range (M + 1), ((M : ℝ) + 1) * J := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right ?_ hJ
          have := Finset.mem_range.1 hi
          exact_mod_cast (by omega : i + 1 ≤ M + 1)
    _ = ((M : ℝ) + 1) ^ 2 * J := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- On a small ball of radius `ρ` with `Λ ρ ≤ 1`, the `C^b` norm of `G` is at most
`C (A Λ ^ b + Bc ρ₁^-(K+1) ρ ^ (K + 1))`, from node jet bounds `A Λ ^ k` and a `C^{K + b + 1}` bound
`Bc` on a larger ball. -/
private theorem coMovingBallRows_ring_s_asm_7_aux_ballJets (K b : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : R2 → ℝ), ContDiff ℝ ∞ G →
    ∀ (A Λ : ℝ), 0 ≤ A → 1 ≤ Λ →
      (∀ u : List (Fin 2), u.length ≤ K + b → |iteratedPartialDeriv u G 0| ≤ A * Λ ^ u.length) →
    ∀ (Bc ρ₁ : ℝ), 0 ≤ Bc → 0 < ρ₁ → ρ₁ ≤ 1 →
      (∀ k ≤ K + b + 1, Analysis.cnormOn (Metric.ball (0 : R2) (2 * ρ₁)) k G ≤ ENNReal.ofReal Bc) →
    ∀ (ρ : ℝ), 0 ≤ ρ → ρ ≤ ρ₁ → Λ * ρ ≤ 1 →
      Analysis.cnormOn (Metric.closedBall (0 : R2) ρ) b G ≤
        ENNReal.ofReal (C * (A * Λ ^ b + Bc * (ρ₁⁻¹) ^ (K + 1) * ρ ^ (K + 1))) := by
  classical
  obtain ⟨C₀, hC₀0, hTB⟩ := time_rates_force_good_transport_ring_s_asm_1_aux_taylorBall K
  refine ⟨((K : ℝ) + 1) ^ 2 + C₀, by positivity, ?_⟩
  intro G hG A Λ hA hΛ hjet Bc ρ₁ hBc hρ₁ hρ₁1 hcrude ρ hρ0 hρ1 hΛρ
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  apply BoussinesqBlowup.Analysis.cnormOn_le_of_forall
  intro v hv y hy
  have hyρ : ‖y‖ ≤ ρ := mem_closedBall_zero_iff.1 hy
  set H : R2 → ℝ := iteratedPartialDeriv v G with hH
  have hHs : ContDiff ℝ ∞ H := contDiff_top_iteratedPartialDeriv hG v
  have hjetH : ∀ p q : ℕ, p + q ≤ K → |Analysis.mixedPartial p q H 0| ≤
      (A * Λ ^ v.length) * Λ ^ (p + q) := by
    intro p q hpq
    have h1 : Analysis.mixedPartial p q H =
        iteratedPartialDeriv (List.replicate p (0 : Fin 2) ++
          List.replicate q (1 : Fin 2) ++ v) G := by
      rw [hH]; unfold Analysis.mixedPartial; rw [← Analysis.iterPartial_append]
    rw [h1]
    have hlen : (List.replicate p (0 : Fin 2) ++ List.replicate q (1 : Fin 2) ++ v).length =
        p + q + v.length := by
      grind
    refine (hjet _ (by rw [hlen]; omega)).trans (le_of_eq ?_)
    rw [hlen]; ring
  have hcrH : ∀ k ≤ K + 1, Analysis.cnormOn (Metric.ball (0 : R2) (2 * ρ₁)) k H ≤
      ENNReal.ofReal Bc := by
    intro k hk
    exact (coMovingBallRows_ring_s_asm_7_aux_cnormOn_iterPartial _ k v G).trans
        (hcrude _ (by omega))
  have hΛy : Λ * ‖y‖ ≤ 1 := (mul_le_mul_of_nonneg_left hyρ hΛ0).trans hΛρ
  have hP := coMovingBallRows_ring_s_asm_7_aux_taylorTrunc_le K H (A * Λ ^ v.length) Λ
      (mul_nonneg hA (pow_nonneg hΛ0 _)) hΛ hjetH y hΛy
  have hR := hTB ρ₁ hρ₁ hρ₁1 H Bc hBc hHs hcrH [] (by simp) y (hyρ.trans hρ1)
  simp only [List.length_nil, Nat.sub_zero, iteratedPartialDeriv_word] at hR
  have hsplit : H y = Analysis.taylorTrunc K H y + (H y - Analysis.taylorTrunc K H y) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have hvb : Λ ^ v.length ≤ Λ ^ b := pow_le_pow_right₀ hΛ hv
  have h1 : |Analysis.taylorTrunc K H y| ≤ ((K : ℝ) + 1) ^ 2 * (A * Λ ^ b) :=
    hP.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvb hA) (by positivity))
  have h2 : |H y - Analysis.taylorTrunc K H y| ≤ C₀ * (Bc * (ρ₁⁻¹) ^ (K + 1) * ρ ^ (K + 1)) := by
    refine hR.trans ?_
    have hyK : ‖y‖ ^ (K + 1) ≤ ρ ^ (K + 1) := pow_le_pow_left₀ (norm_nonneg _) hyρ _
    have : C₀ * Bc * (ρ₁⁻¹) ^ (K + 1) * ‖y‖ ^ (K + 1) ≤ C₀ * Bc * (ρ₁⁻¹) ^ (K + 1) * ρ ^ (K + 1) :=
      mul_le_mul_of_nonneg_left hyK
        (mul_nonneg (mul_nonneg hC₀0 hBc) (pow_nonneg (inv_nonneg.2 hρ₁.le) _))
    linarith
  have hA' : 0 ≤ A * Λ ^ b := mul_nonneg hA (pow_nonneg hΛ0 _)
  have hB' : 0 ≤ Bc * (ρ₁⁻¹) ^ (K + 1) * ρ ^ (K + 1) :=
    mul_nonneg (mul_nonneg hBc (pow_nonneg (inv_nonneg.2 hρ₁.le) _)) (pow_nonneg hρ0 _)
  calc |Analysis.taylorTrunc K H y| + |H y - Analysis.taylorTrunc K H y|
      ≤ ((K : ℝ) + 1) ^ 2 * (A * Λ ^ b) + C₀ * (Bc * (ρ₁⁻¹) ^ (K + 1) * ρ ^ (K + 1)) :=
        add_le_add h1 h2
    _ ≤ (((K : ℝ) + 1) ^ 2 + C₀) * (A * Λ ^ b + Bc * (ρ₁⁻¹) ^ (K + 1) * ρ ^ (K + 1)) := by nlinarith

/-- On the ball of radius `2 N ^ (-2 + 2β) gauge` around the node the layer swirl is at most
`65 θ_park`. -/
private theorem coMovingBallRows_ring_s_unq_2_aux_order0 (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ s ∈ Icc B.tIn B.τ, ∀ y ∈ Metric.closedBall (0 : R2) (2 * p.N ^ (-2 + 2 * p.β) * p.gauge Cg),
        |gamLayer Pr p R Nprev s y| ≤ 65 * p.thetaPark := by
  obtain ⟨Nthr, h⟩ := gamLayer_sup_le g Pr β Cg hCg
  exact ⟨Nthr, fun p hpβ hN κ B R K Nprev hRH hA s hs y _ ↦ h p hpβ hN R K Nprev hRH hA s hs y⟩

/-- Past a threshold in `N`, the radius `2 N ^ (-2 + 2β) gauge` is nonnegative, at most `1 / (2 N)`
and at most `R₀ / 16`. -/
private theorem coMovingBallRows_ring_s_unq_2_aux_rho (g : RingGeom) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      0 ≤ 2 * p.N ^ (-2 + 2 * p.β) * p.gauge Cg ∧
      p.N * (2 * p.N ^ (-2 + 2 * p.β) * p.gauge Cg) ≤ 1 / 2 ∧
      2 * p.N ^ (-2 + 2 * p.β) * p.gauge Cg ≤ g.R₀ / 16 := by
  obtain ⟨N₁, hN₁⟩ := Layer.polylog_absorb 4 Cg (1 / 2) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := Layer.polylog_absorb (32 / g.R₀) Cg (1 / 2) (by norm_num)
  refine ⟨max (max N₁ N₂) (Real.exp 1), fun p hpβ hN ↦ ?_⟩
  have hβ : 0 < β := hpβ ▸ p.β_pos
  have hβ1 : β ≤ 1 / 80 := hpβ ▸ p.β_le
  have hNe : Real.exp 1 ≤ p.N := (le_max_right _ _).trans hN
  have hN1 : (1 : ℝ) ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNpos : 0 < p.N := by linarith
  have hlog0 : 0 ≤ Real.log p.N := Real.log_nonneg hN1
  have hG0 : 0 ≤ p.gauge Cg := by unfold Layer.LayerParams.gauge; exact Real.rpow_nonneg hlog0 _
  have hR₀ := g.R₀_pos
  have h1 := hN₁ p.N (((le_max_left _ _).trans (le_max_left _ _)).trans hN)
  have h2 := hN₂ p.N (((le_max_right _ _).trans (le_max_left _ _)).trans hN)
  refine ⟨by positivity, ?_, ?_⟩
  · have hpow : p.N * p.N ^ (-2 + 2 * p.β) = p.N ^ (-1 + 2 * p.β) := by
      rw [← Real.rpow_one_add' hNpos.le (by rw [hpβ]; linarith)]; ring_nf
    have hsmall : p.N ^ (-1 + 2 * p.β) * p.N ^ (1 / 2 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by rw [hpβ]; linarith)
    have hG : p.gauge Cg ≤ p.N ^ (1 / 2 : ℝ) / 4 := by
      unfold Layer.LayerParams.gauge; linarith
    calc p.N * (2 * p.N ^ (-2 + 2 * p.β) * p.gauge Cg) =
          2 * (p.N * p.N ^ (-2 + 2 * p.β)) * p.gauge Cg := by ring
      _ ≤ 2 * p.N ^ (-1 + 2 * p.β) * (p.N ^ (1 / 2 : ℝ) / 4) := by
          rw [hpow]; exact mul_le_mul_of_nonneg_left hG (by positivity)
      _ = (p.N ^ (-1 + 2 * p.β) * p.N ^ (1 / 2 : ℝ)) / 2 := by ring
      _ ≤ 1 / 2 := by linarith
  · have hG : p.gauge Cg ≤ p.N ^ (1 / 2 : ℝ) * (g.R₀ / 32) := by
      unfold Layer.LayerParams.gauge
      have : 32 / g.R₀ * Real.log p.N ^ Cg ≤ p.N ^ (1 / 2 : ℝ) := h2
      rw [div_mul_eq_mul_div, div_le_iff₀ hR₀] at this
      linarith
    have hsmall : p.N ^ (-2 + 2 * p.β) * p.N ^ (1 / 2 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by rw [hpβ]; linarith)
    calc 2 * p.N ^ (-2 + 2 * p.β) * p.gauge Cg ≤
          2 * p.N ^ (-2 + 2 * p.β) * (p.N ^ (1 / 2 : ℝ) * (g.R₀ / 32)) :=
          mul_le_mul_of_nonneg_left hG (by positivity)
      _ = (p.N ^ (-2 + 2 * p.β) * p.N ^ (1 / 2 : ℝ)) * (g.R₀ / 16) := by ring
      _ ≤ 1 * (g.R₀ / 16) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = g.R₀ / 16 := one_mul _

/-- The amplitude sum over at most `Mβ` pieces with bands at most `2 ^ Mβ` is at most
`6 Mβ (2 ^ Mβ + 1) c⁶ X`. -/
private theorem coMovingBallRows_ring_s_asm_7_aux_Asum_le {M Mβ : ℕ} (hM : M ≤ Mβ) (Lb : ℕ → ℕ)
    (hLb : ∀ n < M, Lb n ≤ 2 ^ Mβ)
    (ag : ℕ → ℝ → ℝ) {c X : ℝ} (hc : 0 ≤ c) (hX : 0 ≤ X) (t : ℝ) (hag0 : ∀ n, 0 ≤ ag n t)
    (hag : ∀ n < M, ag n t ≤ X) :
    (∑ n ∈ Finset.range M, (((Lb n : ℕ) : ℝ) + 1) * (2 * (3 * c ^ 6 * ag n t))) ≤
      (6 * Mβ * (2 ^ Mβ + 1) * c ^ 6) * X := by
  have hterm : ∀ n ∈ Finset.range M, (((Lb n : ℕ) : ℝ) + 1) * (2 * (3 * c ^ 6 * ag n t)) ≤
      ((2 : ℝ) ^ Mβ + 1) * (6 * c ^ 6 * X) := by
    intro n hn
    have hn' := Finset.mem_range.1 hn
    have h1 : (((Lb n : ℕ) : ℝ) + 1) ≤ (2 : ℝ) ^ Mβ + 1 := by
      exact_mod_cast Nat.add_le_add_right (hLb n hn') 1
    have h2 : 2 * (3 * c ^ 6 * ag n t) ≤ 6 * c ^ 6 * X := by
      nlinarith [hag n hn', hag0 n, pow_nonneg hc 6]
    exact mul_le_mul h1 h2 (by nlinarith [hag0 n, pow_nonneg hc 6]) (by positivity)
  calc (∑ n ∈ Finset.range M, (((Lb n : ℕ) : ℝ) + 1) * (2 * (3 * c ^ 6 * ag n t)))
      ≤ ∑ n ∈ Finset.range M, ((2 : ℝ) ^ Mβ + 1) * (6 * c ^ 6 * X) := Finset.sum_le_sum hterm
    _ = M * (((2 : ℝ) ^ Mβ + 1) * (6 * c ^ 6 * X)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ Mβ * (((2 : ℝ) ^ Mβ + 1) * (6 * c ^ 6 * X)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (by positivity)
    _ = (6 * Mβ * (2 ^ Mβ + 1) * c ^ 6) * X := by ring

/-- The layer swirl is jointly smooth on the stage. -/
theorem coMovingBallRows_ring_s_asm_7_aux_gamEnv (Pr : Layer.Profiles) (β Cg : ℝ)
    {p : Layer.LayerParams}
    (hpβ : p.β = β)
    {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) :
    Layer.EnvSmooth (Icc B.tIn B.τ) (gamLayer Pr p R Nprev) := by
  unfold Layer.EnvSmooth
  have h : (fun z : ℝ × R2 ↦ gamLayer Pr p R Nprev z.1 z.2) =
      fun z : ℝ × R2 ↦ ∑ j ∈ Finset.range p.M,
        Layer.Pres2.realTh R.X p.N (piece Pr p R Nprev (j + 1)) z.1 z.2 := by
    rfl
  rw [h]
  exact ContDiffOn.sum fun j _ ↦
      (layer_jointSmooth_ring_auxReal Pr β Cg hpβ R K Nprev hH (j + 1) (by omega)).1

/-- Iterated time derivatives within a subwindow `[t₁, τ]` agree with those within `[t₀, τ]` at its
points. -/
private theorem coMovingBallRows_ring_s_asm_7_aux_sliceWin {F : ℝ → R2 → ℝ} {t₀ t₁ τ : ℝ}
    (hF : Layer.EnvSmooth (Icc t₀ τ) F)
    (h01 : t₀ ≤ t₁) (h1τ : t₁ < τ) (a : ℕ) (s : ℝ) (hs : s ∈ Icc t₁ τ) (y : R2) :
    iteratedDerivWithin a (fun σ ↦ F σ y) (Icc t₁ τ) s =
      iteratedDerivWithin a (fun σ ↦ F σ y) (Icc t₀ τ) s := by
  have hslice : ContDiffOn ℝ ∞ (fun σ ↦ F σ y) (Icc t₀ τ) := by
    have hφ : ContDiffOn ℝ ∞ (fun σ : ℝ ↦ ((σ, y) : ℝ × R2)) (Icc t₀ τ) :=
      (contDiffOn_id.prodMk contDiffOn_const)
    exact hF.comp hφ fun σ hσ ↦ mk_mem_prod hσ (mem_univ _)
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset (Icc_subset_Icc_left h01) (uniqueDiffOn_Icc h1τ)
      (uniqueDiffOn_Icc (lt_of_le_of_lt h01 h1τ))
      (hslice.of_le (by exact_mod_cast le_top)) hs]

set_option maxHeartbeats 400000 in
-- 236378 heartbeats: 31 `positivity`, 22 `linarith`, 12 `simp`; 418-line proof, 16-line statement
/-- Rows on the co-moving ball: past a threshold in `N`, on the ball of radius
`2 N ^ (-2 + 2β) gauge` around the node, the `C^b` norm of the `a`-th time derivative of the layer
swirl is at most `Cf (log N) ^ Cf θ_park (L + b σ) ^ a N ^ b`. -/
private theorem coMovingBallRows_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∃ Cf : ℕ → ℝ, (∀ n, 0 ≤ Cf n) ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → jt ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      (∀ s ∈ Icc t₁ B.τ, ∀ y ∈ Metric.closedBall (0 : R2) (2 * p.N ^ (-2 + 2 * p.β) * p.gauge Cg),
          |gamLayer Pr p R Nprev s y| ≤ 65 * p.thetaPark) ∧
      ∀ a ≤ jt + 1, ∀ b ≤ jt + 2, ∀ s ∈ Icc t₁ B.τ,
        Analysis.cnormOn (Metric.closedBall (0 : R2) (2 * p.N ^ (-2 + 2 * p.β) * p.gauge Cg)) b
            (fun y ↦ iteratedDerivWithin a (fun s' ↦ gamLayer Pr p R Nprev s' y) (Icc t₁ B.τ) s) ≤
          ENNReal.ofReal (Cf (a + b) * Real.log p.N ^ Cf (a + b) * p.thetaPark *
            (L + bbar * B.sigma κ) ^ a * p.N ^ (b : ℝ)) := by
  classical
  obtain ⟨χ₀, hχ⟩ := correctorBumpN_exists g
  obtain ⟨NthrF, CfF, hCfF0, hTF⟩ := time_rates_fields_ring g Pr β Cg hCg χ₀ hχ
  obtain ⟨Nthr0, h0⟩ := coMovingBallRows_ring_s_unq_2_aux_order0 g Pr β Cg hCg
  obtain ⟨Nthrρ, hρ⟩ := coMovingBallRows_ring_s_unq_2_aux_rho g β Cg
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨NthrF, fun _ ↦ 0, fun _ ↦ le_rfl, fun p hpβ _ ↦ ?_⟩
    exact absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨m0β, hm0β⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ m : ℕ, m = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨cP, hcP2, NthrP, hPF⟩ := coMovingBallRows_ring_s_asm_5_aux_packetFactors g Pr β Cg hCg
  obtain ⟨cX, hcX2, NthrX, hXR⟩ := nodeRows_dX_recipe_split_ring g β Cg
  obtain ⟨cφ, _, Nthrφ, hφ⟩ := timeRows_phaseFactors_ring g β Cg
  obtain ⟨c, hc⟩ : ∃ x : ℝ, x = max cP cX := ⟨_, rfl⟩
  have hc2 : 2 ≤ c := by rw [hc]; exact hcP2.trans (le_max_left _ _)
  have hc0 : 0 ≤ c := by linarith
  have hcP0 : 0 ≤ cP := by linarith
  choose Ce hCe0 hBJ using fun a' b' : ℕ ↦
      coMovingBallRows_ring_s_asm_7_aux_ballJets (a' + b' + 2) b'
  obtain ⟨qΛ, hqΛ⟩ : ∃ x : ℝ, x = max cP (4 * Cg) := ⟨_, rfl⟩
  obtain ⟨CΛ, hCΛ⟩ : ∃ f : ℕ → ℕ → ℝ, f = fun a b ↦
      2 * (cP + 24 * cX ^ 6 * 2 ^ (a + 2 * b + 2 + Mβ)) := ⟨_, rfl⟩
  obtain ⟨CA, hCA⟩ : ∃ x : ℝ, x = (6 * Mβ * (2 ^ Mβ + 1) * c ^ 6) * (cP * 64) := ⟨_, rfl⟩
  obtain ⟨CbS, hCbS⟩ : ∃ f : ℕ → ℕ → ℝ, f = fun a b ↦ ∑ m ∈ Finset.range (2 * a + 2 * b + 4),
      CfF m := ⟨_, rfl⟩
  have hqΛ0 : 0 ≤ qΛ := by rw [hqΛ]; exact hcP0.trans (le_max_left _ _)
  have hCΛ0 : ∀ a b, 0 ≤ CΛ a b := fun a b ↦ by rw [hCΛ]; positivity
  have hCA0 : 0 ≤ CA := by rw [hCA]; positivity
  have hCbS0 : ∀ a b, 0 ≤ CbS a b := fun a b ↦ by
    rw [hCbS]; exact Finset.sum_nonneg fun m _ ↦ hCfF0 m
  obtain ⟨F, hF⟩ : ∃ f : ℕ → ℕ → ℝ, f = fun a b ↦
      Ce a b * (CA * Layer.rowG c a * (cP + 2) ^ a * CΛ a b ^ b + CbS a b * 16 ^ (a + b + 3)) +
        (cP + qΛ * b + CbS a b + Cg * (a + b + 3)) := ⟨_, rfl⟩
  have hF0 : ∀ a b, 0 ≤ F a b := fun a b ↦ by
    rw [hF]; have := hCe0 a b; have := hCΛ0 a b; have := hCbS0 a b
    have : 0 ≤ Layer.rowG c a := by unfold Layer.rowG; positivity
    positivity
  obtain ⟨Cf, hCf⟩ : ∃ f : ℕ → ℝ, f = fun n ↦ ∑ a ∈ Finset.range (n + 1),
      ∑ b ∈ Finset.range (n + 1), F a b := ⟨_, rfl⟩
  have hCf0 : ∀ n, 0 ≤ Cf n := fun n ↦ by
    rw [hCf]; exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hF0 a b
  have hFle : ∀ a b, F a b ≤ Cf (a + b) := by
    intro a b
    rw [hCf]
    have h1 : F a b ≤ ∑ b' ∈ Finset.range (a + b + 1), F a b' :=
      Finset.single_le_sum (f := fun b' ↦ F a b') (fun b' _ ↦ hF0 a b')
        (Finset.mem_range.2 (by omega))
    exact h1.trans (Finset.single_le_sum (f := fun a' ↦ ∑ b' ∈ Finset.range (a + b + 1), F a' b')
      (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hF0 a' b') (Finset.mem_range.2 (by omega)))
  obtain ⟨NΛ, hNΛ⟩ := Layer.polylog_absorb (2 * CΛ (m0β + 1) (m0β + 2)) (qΛ + Cg)
      (1 / 2) (by norm_num)
  refine ⟨max (max (max (max NthrF Nthr0) (max Nthrρ NthrP)) (max (max NthrX Nthrφ) NΛ))
      (max (Real.exp 1) 4), Cf, hCf0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA jt L hBT hjt hNL t₁ ht₁ ht₁τ bbar hbbar hamp
  have hNF : NthrF ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or]) hpN
  have hN0 : Nthr0 ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hNρ : Nthrρ ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hNP : NthrP ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hNX : NthrX ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hNφ : Nthrφ ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hNΛ' : NΛ ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hN4 : (4 : ℝ) ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, or_true]) hpN
  have hG := hH.gauge
  have hwf := hH.wf
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N :=
    le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith only [this]) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := le_trans zero_le_one hlog1
  have hm0 : p.m0 = m0β := by simp [Layer.LayerParams.m0, hm0β, hpβ]
  have hM : p.M = Mβ := by simp [Layer.LayerParams.M, hMβ, hpβ]
  have hjm : jt ≤ m0β := hm0 ▸ hjt
  have hP1 : 1 ≤ K.P := K.P_one
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hP2L : K.P ^ 2 ≤ L := hBT.planar.P2_le
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hΘ0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hLΘ : L ≤ L + bbar * B.sigma κ := le_add_of_nonneg_right (mul_nonneg hbbar hσ0)
  have hNprev0 : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (le_add_of_nonneg_right (inv_pos.2 hNprev0).le) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hθp0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hgauge : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hgauge1 : 1 ≤ p.gauge Cg := Real.one_le_rpow hlog1 hCg
  obtain ⟨hρ0, hNρ0, -⟩ := hρ p hpβ hNρ
  set ρ₀ : ℝ := 2 * p.N ^ (-2 + 2 * p.β) * p.gauge Cg with hρ₀
  have hρ8 : ρ₀ ≤ 1 / 8 := by
    have h1 : p.N * ρ₀ ≤ 1 / 2 := hNρ0
    nlinarith
  have h18 : (0 : ℝ) < 1 / 8 := by norm_num
  have h181 : (1 / 8 : ℝ) ≤ 1 := by norm_num
  have hΓera := coMovingBallRows_ring_s_asm_7_aux_gamEnv Pr β Cg hpβ R K Nprev hH
  have hΓwin : Layer.EnvSmooth (Icc t₁ B.τ) (gamLayer Pr p R Nprev) :=
    hΓera.mono (prod_mono hera le_rfl)
  refine ⟨fun s hs y hy ↦ h0 p hpβ hN0 R K Nprev hH hA s (hera hs) y hy, ?_⟩
  intro a ha b hb s hs
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 := Xt_le_gauge_ring g Cg p R K Nprev hH
  have hMX1 : 1 ≤ p.gauge Cg ^ 2 := one_le_pow₀ hgauge1
  obtain ⟨-, -, -, -, hXrows⟩ :=
    hXR p hpβ hNX R K Nprev hH hA jt L hBT hPL t₁ bbar ht₁ ht₁τ hamp (p.gauge Cg ^ 2) hMX hMX1
  have hXs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ R.X z.1 z.2) (Icc t₁ B.τ ×ˢ univ) :=
    ((hφ p hpβ hNφ R K Nprev hH hA jt L hBT _ hMX hL1).1).mono (prod_mono hera le_rfl)
  have hX0 : ∀ s ∈ Icc t₁ B.τ, R.X s 0 = 0 := fun s hs ↦ X_apply_zero R hwf s (hera hs)
  have hψpos : 0 < p.psi0 := hG.psi0_pos
  obtain ⟨Mξ, hMξ⟩ : ∃ x : ℝ, x = 6.5 / p.psi0 := ⟨_, rfl⟩
  have hMξ0 : 0 ≤ Mξ := by rw [hMξ]; positivity
  have hMξG : Mξ ≤ p.gauge Cg := by
    have h1 : Mξ ≤ p.gammaStar := by
      rw [hMξ]; unfold Layer.LayerParams.gammaStar; exact div_le_div_of_nonneg_right
          (by norm_num) hψpos.le
    exact h1.trans hG.gammaStar
  have hξ : ∀ t ∈ Icc t₁ B.τ, ‖R.xiN t‖ ≤ Mξ := fun t ht ↦ by
    rw [hMξ]; exact (hH.stretch t (hera ht)).2
  have hbud := coMovingBallRows_ring_s_asm_5_aux_budget hβ0 hβ1 hm0β hMβ hjm
  have hmt : (a + 2 * b + 1) + 1 ≤ 2 * p.M + 3 := by rw [hM]; omega
  have hPFp := hPF p hpβ hNP R K Nprev hH hA jt L hBT hPL t₁ bbar ht₁ ht₁τ hbbar hamp
      (a + 2 * b + 1) hmt cX (p.gauge Cg ^ 2) Mξ
    hcX2 hMX1 hMξ0 hXs hX0 hξ hXrows
  obtain ⟨Λp, hΛp⟩ : ∃ x : ℝ, x = max (cP * Real.log p.N ^ cP * Layer.lamPow p 1)
      (3 * cX ^ 6 * 2 ^ (a + 2 * b + 1 + 1) * (3 + p.N * 2 ^ p.M * Mξ) *
        max (max (2 * (p.gauge Cg ^ 2) * K.P) 1) 1) := ⟨_, rfl⟩
  obtain ⟨Rr, hRr⟩ : ∃ x : ℝ, x = max (cP * (L + bbar * B.sigma κ)) (L + K.P ^ 2) := ⟨_, rfl⟩
  have hlam0 : 0 ≤ Layer.lamPow p 1 := (Layer.lamPow_pos p 1).le
  have hlam1 : 1 ≤ Layer.lamPow p 1 := by
    unfold Layer.lamPow; exact Real.one_le_rpow hN1 (by have := p.β_pos; positivity)
  have hlamN : Layer.lamPow p 1 ≤ p.N := by
    unfold Layer.lamPow
    calc p.N ^ (2 * p.β * (1 : ℕ)) ≤ p.N ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith [p.β_le])
      _ = p.N := Real.rpow_one _
  have hΛp0 : 0 ≤ Λp := by rw [hΛp]; exact le_trans (by positivity) (le_max_left _ _)
  have hΛp1 : 1 ≤ Λp := by
    rw [hΛp]; refine le_trans ?_ (le_max_left _ _)
    have h1 : 1 ≤ cP * Real.log p.N ^ cP :=
      one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow hlog1 hcP0)
    exact one_le_mul_of_one_le_of_one_le h1 hlam1
  have hRr0 : 0 ≤ Rr := by rw [hRr]; exact le_trans (by positivity) (le_max_left _ _)
  obtain ⟨ag, hag⟩ : ∃ f : ℕ → ℝ → ℝ, f = fun n t ↦
      cP * Real.log p.N ^ cP * max (envScale p R (n + 1) t) 0 := ⟨_, rfl⟩
  have hag0 : ∀ n t, 0 ≤ ag n t := fun n t ↦ by rw [hag]; positivity
  have hagE : ∀ n, ∀ t ∈ Icc t₁ B.τ, cP * Real.log p.N ^ cP * envScale p R (n + 1) t = ag n t ∧
      ag n t ≤ cP * Real.log p.N ^ cP * (64 * p.thetaPark) := by
    intro n t ht
    obtain ⟨h0', h1'⟩ := coMovingBallRows_ring_s_asm_5_aux_ag_le p R hA hN1 cP hcP0 (n + 1)
        (by omega) t (hera ht)
    have he0 : 0 ≤ envScale p R (n + 1) t := by
      rcases (mul_nonneg_iff_of_pos_left (show 0 < cP * Real.log p.N ^ cP by positivity)).1
          h0' with h
      exact h
    have hmax : max (envScale p R (n + 1) t) 0 = envScale p R (n + 1) t := max_eq_left he0
    refine ⟨by rw [hag]; simp only [hmax], by rw [hag]; simp only [hmax]; exact h1'⟩
  have hGn : ∀ n ∈ Finset.range p.M, ∀ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).th.L + 1),
      ∀ q : Fin 2,
      Layer.NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev (n + 1)).th.g l q) (jt + 1)
        (a + 2 * b + 1 + 1)
        (fun j m t ↦ ag n t * Λp ^ m * (Layer.rowG c j * Rr ^ j)) := by
    intro n hn l hl q
    have h := (hPFp n hn l hl q).1
    rw [← hΛp, ← hRr, ← hc] at h
    refine Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t ht ↦ ?_
    rw [(hagE n t ht).1]
  have hTn : ∀ n ∈ Finset.range p.M, ∀ l ∈ Finset.range ((piece Pr p R Nprev (n + 1)).th.L + 1),
      ∀ q : Fin 2,
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun s x ↦
        Real.sin (Layer.Pres2.phase R.X p.N l q s x)) (jt + 1)
        (a + 2 * b + 1 + 1)
        (fun j m t ↦ 1 * Λp ^ m * (Layer.rowG c j * Rr ^ j)) := by
    intro n hn l hl q
    have h := (hPFp n hn l hl q).2
    rw [← hΛp, ← hRr, ← hc] at h
    exact h
  obtain ⟨hslice, hjets⟩ :=
    coMovingBallRows_ring_s_pot_12_aux_gamLayerJets (Pr := Pr) ht₁τ hc2 (jm := jt + 1)
    (mt := a + 2 * b + 1 + 1) p R Nprev hΓwin ag hag0 hΛp0 hRr0 hGn hTn
  have hΛle : 2 * Λp ≤ CΛ a b * Real.log p.N ^ qΛ * p.N := by
    have h := coMovingBallRows_ring_s_asm_5_aux_Lam_le (k := a + 2 * b + 1 + 1)
        (Mβ := Mβ) hcP2 hcX2 hlog1 hgauge hN1 hlam0 hlamN hP1 hG.P hMξG
    rw [hΛp, hCΛ, hqΛ, hM]
    have e1 : a + 2 * b + 1 + 1 + Mβ = a + 2 * b + 2 + Mβ := by ring
    rw [e1] at h
    linarith
  have hAle : ∀ t ∈ Icc t₁ B.τ,
      (∑ n ∈ Finset.range p.M, ((((piece Pr p R Nprev (n + 1)).th.L : ℕ) : ℝ) + 1) *
      (2 * (3 * c ^ 6 * ag n t))) ≤ CA * Real.log p.N ^ cP * p.thetaPark := by
    intro t ht
    have h := coMovingBallRows_ring_s_asm_7_aux_Asum_le (M := p.M) (Mβ := Mβ) (le_of_eq hM)
      (fun n ↦ (piece Pr p R Nprev (n + 1)).th.L)
      (fun n hn ↦
        ((piece_bands_ring Pr p R Nprev (n + 1) (by omega)).1.trans
          (Nat.pow_le_pow_right (by norm_num) (by rw [← hM]; omega))))
      ag hc0 (show 0 ≤ cP * Real.log p.N ^ cP * (64 * p.thetaPark) by positivity) t
        (fun n ↦ hag0 n t) (fun n _ ↦ (hagE n t ht).2)
    rw [hCA]
    refine h.trans (le_of_eq ?_)
    ring
  have hRrle : Rr ≤ (cP + 2) * (L + bbar * B.sigma κ) := by
    rw [hRr]
    refine max_le ?_ ?_
    · exact mul_le_mul_of_nonneg_right (by linarith only [hcP0]) hΘ0
    · calc L + K.P ^ 2 ≤ L + L := add_le_add le_rfl hP2L
        _ = 2 * L := by ring
        _ ≤ (cP + 2) * L := mul_le_mul_of_nonneg_right (by linarith only [hcP0]) hL0
        _ ≤ (cP + 2) * (L + bbar * B.sigma κ) :=
          mul_le_mul_of_nonneg_left hLΘ (by linarith only [hcP0])
  set G : R2 → ℝ := fun y ↦
      iteratedDerivWithin a (fun s' ↦ gamLayer Pr p R Nprev s' y) (Icc t₁ B.τ) s
  have hGs : ContDiff ℝ ∞ G := hslice a s hs
  set AΓ : ℝ :=
    (∑ n ∈ Finset.range p.M, ((((piece Pr p R Nprev (n + 1)).th.L : ℕ) : ℝ) + 1) *
        (2 * (3 * c ^ 6 * ag n s))) *
      (Layer.rowG c a * Rr ^ a) with hAΓ
  have hAΓ0 : 0 ≤ AΓ := by
    rw [hAΓ]
    refine mul_nonneg (Finset.sum_nonneg fun n _ ↦ by have := hag0 n s; positivity) ?_
    exact mul_nonneg (by unfold Layer.rowG; positivity) (pow_nonneg hRr0 _)
  have hΛ1 : 1 ≤ 2 * Λp := by linarith
  have hjetG : ∀ u : List (Fin 2), u.length ≤ (a + b + 2) + b → |iteratedPartialDeriv u G 0| ≤
      AΓ * (2 * Λp) ^ u.length := by
    intro u hu
    have h := hjets u (by omega) a ha s hs
    rw [hAΓ]
    refine h.trans (le_of_eq ?_)
    ring
  have hGera : G = fun y ↦ iteratedDerivWithin a (fun s' ↦ gamLayer Pr p R Nprev s' y)
      (Icc B.tIn B.τ) s := by
    funext y
    exact coMovingBallRows_ring_s_asm_7_aux_sliceWin hΓera ht₁' ht₁τ a s hs y
  set Bc : ℝ := CbS a b * Real.log p.N ^ CbS a b * L ^ a * p.thetaPark * p.N ^
      (((a + (a + b + 2) + b + 1 : ℕ) : ℝ)) with hBc
  have hBc0 : 0 ≤ Bc := by rw [hBc]; have := hCbS0 a b; positivity
  have hcrude : ∀ k ≤ (a + b + 2) + b + 1,
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * (1 / 8))) k G ≤
      ENNReal.ofReal Bc := by
    intro k hk
    have h := (hTF p hpβ hNF R K Nprev hH hA jt L hBT hNL a ha k s (hera hs)).1
    rw [← hGera] at h
    refine ((Analysis.cnormOn_mono_set (subset_univ _) k G).trans ?_).trans
        (h.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [Analysis.cnormOn_univ]
    · rw [hBc]
      have hCf1 : CfF (a + k) ≤ CbS a b := by
        rw [hCbS]; exact Finset.single_le_sum (f := CfF) (fun m _ ↦ hCfF0 m)
            (Finset.mem_range.2 (by omega))
      have hlg1 : Real.log p.N ^ CfF (a + k) ≤ Real.log p.N ^ CbS a b :=
        Real.rpow_le_rpow_of_exponent_le hlog1 hCf1
      have hNk : p.N ^ (((a + k : ℕ) : ℝ)) ≤ p.N ^ (((a + (a + b + 2) + b + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hN1
          (by exact_mod_cast (show a + k ≤ a + (a + b + 2) + b + 1 by omega))
      have h2 : 0 ≤ Real.log p.N ^ CfF (a + k) := Real.rpow_nonneg hlog0 _
      have s1 : CfF (a + k) * Real.log p.N ^ CfF (a + k) ≤ CbS a b * Real.log p.N ^ CbS a b :=
        mul_le_mul hCf1 hlg1 h2 (hCbS0 a b)
      have s2 : CfF (a + k) * Real.log p.N ^ CfF (a + k) * L ^ a ≤
          CbS a b * Real.log p.N ^ CbS a b * L ^ a :=
        mul_le_mul_of_nonneg_right s1 (pow_nonneg hL0 _)
      have s3 : CfF (a + k) * Real.log p.N ^ CfF (a + k) * L ^ a * p.thetaPark ≤
          CbS a b * Real.log p.N ^ CbS a b * L ^ a * p.thetaPark :=
        mul_le_mul_of_nonneg_right s2 hθp0
      have s4 : 0 ≤ CbS a b * Real.log p.N ^ CbS a b * L ^ a * p.thetaPark := by
        have := hCbS0 a b; positivity
      exact mul_le_mul s3 hNk (Real.rpow_nonneg hNpos.le _) s4
  have hΛρ : 2 * Λp * ρ₀ ≤ 1 := by
    have hCΛle : CΛ a b ≤ CΛ (m0β + 1) (m0β + 2) := by
      have e1 : CΛ a b = 2 * (cP + 24 * cX ^ 6 * 2 ^ (a + 2 * b + 2 + Mβ)) := by rw [hCΛ]
      have e2 : CΛ (m0β + 1) (m0β + 2) =
          2 * (cP + 24 * cX ^ 6 * 2 ^ ((m0β + 1) + 2 * (m0β + 2) + 2 + Mβ)) := by rw [hCΛ]
      rw [e1, e2]
      have h2 : (2 : ℝ) ^ (a + 2 * b + 2 + Mβ) ≤ 2 ^ ((m0β + 1) + 2 * (m0β + 2) + 2 + Mβ) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hx : (0 : ℝ) ≤ 24 * cX ^ 6 := by positivity
      linarith [mul_le_mul_of_nonneg_left h2 hx]
    have h1 : 2 * Λp ≤ CΛ (m0β + 1) (m0β + 2) * Real.log p.N ^ qΛ * p.N :=
      hΛle.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCΛle (Real.rpow_nonneg hlog0 _)) hNpos.le)
    have h2 := hNΛ p.N hNΛ'
    have hρ₀' : ρ₀ = 2 * p.N ^ (-2 + 2 * p.β) * Real.log p.N ^ Cg := by rw [hρ₀, hgauge]
    have hNpw : p.N * p.N ^ (-2 + 2 * p.β) = p.N ^ (-1 + 2 * p.β) := by
      have h := Real.rpow_add hNpos (1 : ℝ) (-2 + 2 * p.β)
      rw [Real.rpow_one] at h
      rw [show (-1 + 2 * p.β) = 1 + (-2 + 2 * p.β) by ring, h]
    have hlgadd : Real.log p.N ^ qΛ * Real.log p.N ^ Cg = Real.log p.N ^ (qΛ + Cg) := by cas
    have hA1 : 2 * Λp * ρ₀ ≤ (CΛ (m0β + 1) (m0β + 2) * Real.log p.N ^ qΛ * p.N) * ρ₀ :=
      mul_le_mul_of_nonneg_right h1 hρ0
    have hA2 : (CΛ (m0β + 1) (m0β + 2) * Real.log p.N ^ qΛ * p.N) * ρ₀ =
        (2 * CΛ (m0β + 1) (m0β + 2) * Real.log p.N ^ (qΛ + Cg)) * p.N ^ (-1 + 2 * p.β) := by
      rw [hρ₀', ← hNpw, ← hlgadd]; ring
    have hA3 : (2 * CΛ (m0β + 1) (m0β + 2) * Real.log p.N ^ (qΛ + Cg)) * p.N ^ (-1 + 2 * p.β) ≤
        p.N ^ (1 / 2 : ℝ) * p.N ^ (-1 + 2 * p.β) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hNpos.le _)
    have hA4 : p.N ^ (1 / 2 : ℝ) * p.N ^ (-1 + 2 * p.β) ≤ 1 := by
      rw [← Real.rpow_add hNpos]
      have h5 := Real.rpow_le_rpow_of_exponent_le hN1 (show 1 / 2 + (-1 + 2 * p.β) ≤
          (0 : ℝ) by linarith [p.β_le])
      rwa [Real.rpow_zero] at h5
    linarith [hA1, hA2, hA3, hA4]
  refine (hBJ a b G hGs AΓ (2 * Λp) hAΓ0 hΛ1 hjetG Bc (1 / 8) hBc0 h18 h181
      hcrude ρ₀ hρ0 hρ8 hΛρ).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hT1 : AΓ * (2 * Λp) ^ b ≤ (CA * Layer.rowG c a * (cP + 2) ^ a * CΛ a b ^ b) * Real.log p.N ^
      (cP + qΛ * b) *
      (p.thetaPark * (L + bbar * B.sigma κ) ^ a * p.N ^ (b : ℝ)) := by
    have h1 := hAle s hs
    have hRa : Rr ^ a ≤ (cP + 2) ^ a * (L + bbar * B.sigma κ) ^ a := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hRr0 hRrle _
    have hΛb : (2 * Λp) ^ b ≤ CΛ a b ^ b * Real.log p.N ^ (qΛ * b) * p.N ^ (b : ℝ) := by
      calc (2 * Λp) ^ b ≤ (CΛ a b * Real.log p.N ^ qΛ * p.N) ^ b := pow_le_pow_left₀
            (by linarith) hΛle _
        _ = CΛ a b ^ b * Real.log p.N ^ (qΛ * b) * p.N ^ (b : ℝ) := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast (Real.log p.N ^ qΛ) b,
                ← Real.rpow_mul hlog0, Real.rpow_natCast]
    have hrow0 : 0 ≤ Layer.rowG c a := by unfold Layer.rowG; positivity
    have hlgq : Real.log p.N ^ (cP + qΛ * b) = Real.log p.N ^ cP * Real.log p.N ^ (qΛ * b) :=
      Real.rpow_add (by linarith) _ _
    calc AΓ * (2 * Λp) ^ b
        = (∑ n ∈ Finset.range p.M, ((((piece Pr p R Nprev (n + 1)).th.L : ℕ) : ℝ) + 1) *
          (2 * (3 * c ^ 6 * ag n s))) *
            Layer.rowG c a * Rr ^ a * (2 * Λp) ^ b := by rw [hAΓ]; ring
      _ ≤ (CA * Real.log p.N ^ cP * p.thetaPark) * Layer.rowG c a *
          ((cP + 2) ^ a * (L + bbar * B.sigma κ) ^ a) *
            (CΛ a b ^ b * Real.log p.N ^ (qΛ * b) * p.N ^ (b : ℝ)) := by
          apply mul_le_mul _ hΛb (pow_nonneg (by linarith) _) (by positivity)
          apply mul_le_mul _ hRa (pow_nonneg hRr0 _) (by positivity)
          exact mul_le_mul_of_nonneg_right h1 hrow0
      _ = _ := by rw [hlgq]; ring
  have hT2 : Bc * ((1 / 8 : ℝ)⁻¹) ^ (a + b + 2 + 1) * ρ₀ ^ (a + b + 2 + 1) ≤
      (CbS a b * 16 ^ (a + b + 3)) * Real.log p.N ^ (CbS a b + Cg * (a + b + 3)) *
      (p.thetaPark * (L + bbar * B.sigma κ) ^ a * p.N ^ (b : ℝ)) := by
    have hK3 : a + b + 2 + 1 = a + b + 3 := by ring
    rw [hK3]
    have h8 : ((1 / 8 : ℝ)⁻¹) ^ (a + b + 3) = 8 ^ (a + b + 3) := by norm_num
    rw [h8]
    have hρpow : ρ₀ ^ (a + b + 3) = 2 ^ (a + b + 3) * p.N ^ ((-2 + 2 * p.β) * (a + b + 3)) *
        Real.log p.N ^ (Cg * (a + b + 3)) := by
      rw [hρ₀, hgauge, mul_pow, mul_pow, ← Real.rpow_natCast (p.N ^ (-2 + 2 * p.β)),
          ← Real.rpow_mul hNpos.le,
        ← Real.rpow_natCast (Real.log p.N ^ Cg), ← Real.rpow_mul hlog0]
      push_cast; ring
    have hexp : p.N ^ (((a + (a + b + 2) + b + 1 : ℕ) : ℝ)) * p.N ^ ((-2 + 2 * p.β) * (a + b + 3)) ≤
        p.N ^ (b : ℝ) := by
      rw [← Real.rpow_add hNpos]
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have hm0r : (m0β : ℝ) ≤ 1 / (8 * β) := by
        have h1 : (m0β : ℝ) ≤ Nat.floor (1 / (8 * β)) := by rw [hm0β]; exact_mod_cast Nat.sub_le _ _
        exact h1.trans (Nat.floor_le (by positivity))
      have hβm0 : β * (m0β : ℝ) ≤ 1 / 8 := by
        have h := mul_le_mul_of_nonneg_left hm0r hβ0.le
        have e : β * (1 / (8 * β)) = 1 / 8 := by field_simp
        linarith
      have hab3 : ((a : ℝ) + b + 3) ≤ 2 * m0β + 6 := by
        exact_mod_cast (show a + b + 3 ≤ 2 * m0β + 6 by omega)
      have hβab : β * ((a : ℝ) + b + 3) ≤ β * (2 * m0β + 6) := mul_le_mul_of_nonneg_left hab3 hβ0.le
      have hβp : p.β = β := hpβ
      have hE : (((a + (a + b + 2) + b + 1 : ℕ) : ℝ)) + (-2 + 2 * p.β) * ((a : ℝ) + b + 3) =
          -3 + 2 * (β * ((a : ℝ) + b + 3)) := by
        cas
      rw [hE]
      linarith
    have hLa : L ^ a ≤ (L + bbar * B.sigma κ) ^ a := pow_le_pow_left₀ hL0 hLΘ _
    have hlgS : Real.log p.N ^ CbS a b * Real.log p.N ^ (Cg * (a + b + 3)) =
        Real.log p.N ^ (CbS a b + Cg * (a + b + 3)) :=
      (Real.rpow_add (by linarith) _ _).symm
    calc Bc * 8 ^ (a + b + 3) * ρ₀ ^ (a + b + 3)
        = (CbS a b * (8 ^ (a + b + 3) * 2 ^ (a + b + 3))) *
          (Real.log p.N ^ CbS a b * Real.log p.N ^ (Cg * (a + b + 3))) *
            (p.thetaPark * L ^ a * (p.N ^ (((a + (a + b + 2) + b + 1 : ℕ) : ℝ)) * p.N ^
              ((-2 + 2 * p.β) * (a + b + 3)))) := by
          rw [hBc, hρpow]; ring
      _ ≤ (CbS a b * 16 ^ (a + b + 3)) * Real.log p.N ^ (CbS a b + Cg * (a + b + 3)) *
            (p.thetaPark * (L + bbar * B.sigma κ) ^ a * p.N ^ (b : ℝ)) := by
          rw [hlgS, show (8 : ℝ) ^ (a + b + 3) * 2 ^ (a + b + 3) =
              16 ^ (a + b + 3) by rw [← mul_pow]; norm_num]
          apply mul_le_mul_of_nonneg_left _ (by have := hCbS0 a b; positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hLa hθp0) hexp (by positivity) (by positivity)
  have hFab := hFle a b
  have eF : F a b = Ce a b * (CA * Layer.rowG c a * (cP + 2) ^ a * CΛ a b ^ b +
      CbS a b * 16 ^ (a + b + 3)) +
      (cP + qΛ * b + CbS a b + Cg * (a + b + 3)) := by rw [hF]
  have hrow0 : 0 ≤ Layer.rowG c a := by unfold Layer.rowG; positivity
  have hP0 : 0 ≤ Ce a b * (CA * Layer.rowG c a * (cP + 2) ^ a * CΛ a b ^ b +
      CbS a b * 16 ^ (a + b + 3)) := by
    have := hCe0 a b; have := hCbS0 a b; have := hCΛ0 a b; positivity
  have hCg3 : (0 : ℝ) ≤ Cg * (a + b + 3) := by positivity
  have hqb : (0 : ℝ) ≤ qΛ * b := by positivity
  have hCbS0' := hCbS0 a b
  have hq1 : cP + qΛ * b ≤ Cf (a + b) := by linarith
  have hq2 : CbS a b + Cg * (a + b + 3) ≤ Cf (a + b) := by linarith
  have hC12 : Ce a b * (CA * Layer.rowG c a * (cP + 2) ^ a * CΛ a b ^ b +
      CbS a b * 16 ^ (a + b + 3)) ≤
      Cf (a + b) := by linarith
  have hlgF1 : Real.log p.N ^ (cP + qΛ * b) ≤ Real.log p.N ^ Cf (a + b) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 hq1
  have hlgF2 : Real.log p.N ^ (CbS a b + Cg * (a + b + 3)) ≤ Real.log p.N ^ Cf (a + b) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 hq2
  have hX0 : 0 ≤ p.thetaPark * (L + bbar * B.sigma κ) ^ a * p.N ^ (b : ℝ) := by positivity
  have hlgF0 : 0 ≤ Real.log p.N ^ Cf (a + b) := Real.rpow_nonneg hlog0 _
  calc Ce a b * (AΓ * (2 * Λp) ^ b + Bc * ((1 / 8 : ℝ)⁻¹) ^ (a + b + 2 + 1) * ρ₀ ^ (a + b + 2 + 1))
      ≤ Ce a b * ((CA * Layer.rowG c a * (cP + 2) ^ a * CΛ a b ^ b) * Real.log p.N ^ Cf (a + b) *
          (p.thetaPark * (L + bbar * B.sigma κ) ^ a * p.N ^ (b : ℝ)) +
        (CbS a b * 16 ^ (a + b + 3)) * Real.log p.N ^ Cf (a + b) *
          (p.thetaPark * (L + bbar * B.sigma κ) ^ a * p.N ^ (b : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (hCe0 a b)
        refine add_le_add (hT1.trans ?_) (hT2.trans ?_)
        · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlgF1 (by have := hCΛ0 a b; positivity)) hX0
        · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlgF2 (by have := hCbS0 a b; positivity)) hX0
    _ = (Ce a b * (CA * Layer.rowG c a * (cP + 2) ^ a * CΛ a b ^ b + CbS a b * 16 ^ (a + b + 3))) *
          Real.log p.N ^ Cf (a + b) *
            (p.thetaPark * (L + bbar * B.sigma κ) ^ a * p.N ^ (b : ℝ)) := by ring
    _ ≤ Cf (a + b) * Real.log p.N ^ Cf (a + b) *
        (p.thetaPark * (L + bbar * B.sigma κ) ^ a * p.N ^ (b : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC12 hlgF0) hX0
    _ = Cf (a + b) * Real.log p.N ^ Cf (a + b) * p.thetaPark * (L + bbar * B.sigma κ) ^ a * p.N ^
        (b : ℝ) := by ring

/-- Past a threshold in `N`, the same co-moving rows hold with the cleaner bound
`θ_park L ^ a N ^ (b + β/8)` for `a ≤ jt + 1` and `b ≤ jt + 2`. -/
theorem nodeTh_thr_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → jt ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ s ∈ Icc t₁ B.τ, ∀ y ∈ Metric.closedBall (0 : R2) (2 * p.N ^ (-2 + 2 * p.β) * p.gauge Cg),
          |gamLayer Pr p R Nprev s y| ≤ 65 * p.thetaPark) ∧
      ∀ a ≤ jt + 1, ∀ b ≤ jt + 2, ∀ s ∈ Icc t₁ B.τ,
        Analysis.cnormOn (Metric.closedBall (0 : R2) (2 * p.N ^ (-2 + 2 * p.β) * p.gauge Cg)) b
            (fun y ↦ iteratedDerivWithin a (fun s' ↦ gamLayer Pr p R Nprev s' y) (Icc t₁ B.τ) s) ≤
          ENNReal.ofReal (p.thetaPark * L ^ a * p.N ^ ((b : ℝ) + p.β / 8)) := by
  classical
  obtain ⟨NthrC, Cf, hCf0, hC⟩ := coMovingBallRows_ring g Pr β Cg hCg
  obtain ⟨Cx, Cb, hC1, hCbm, Nk, hk⟩ := timeRows_kin_ring g β Cg hCg
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨NthrC, fun p hpβ _ ↦ ?_⟩
    exact absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨m0β, hm0β⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ x : ℝ, x = ∑ n ∈ Finset.range (2 * m0β + 4), Cf n := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ x : ℝ, x = 1 + Cb m0β := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ x : ℝ, x = Cb m0β + Cg := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact Finset.sum_nonneg fun n _ ↦ hCf0 n
  have hD1 : 1 ≤ D := by rw [hD]; linarith [(hC1 m0β).2]
  have hq0 : 0 ≤ q := by rw [hq]; linarith [(hC1 m0β).2]
  obtain ⟨NA, hNA⟩ := Layer.polylog_absorb (E * D ^ (m0β + 2)) (E + q * (m0β + 2)) (β / 8)
      (by positivity)
  refine ⟨max (max NthrC Nk) (max NA (Real.exp 1)), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA jt L hBT hjt hNL t₁ ht₁ ht₁τ
  have hNC : NthrC ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or]) hpN
  have hNk : Nk ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hNA' : NA ≤ p.N := le_trans (by simp only [le_max_iff, le_refl, true_or, or_true]) hpN
  have hG := hH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N :=
    le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith only [this]) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := le_trans zero_le_one hlog1
  have hm0 : p.m0 = m0β := by simp [Layer.LayerParams.m0, hm0β, hpβ]
  have hjm : jt ≤ m0β := hm0 ▸ hjt
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hBT.planar.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hθp0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  obtain ⟨hσ0, hσ⟩ := sigma_le_gauge p R K Nprev Cg hCg hH
  have hgauge : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hNprev0 : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (le_add_of_nonneg_right (inv_pos.2 hNprev0).le) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  obtain ⟨-, hampS, hampR⟩ := hk p hpβ hNk R K Nprev hH hA jt L hBT
  set bbar : ℝ := Cb jt * Real.log p.N ^ Cb jt * L with hbbar
  have hCbjt : 1 ≤ Cb jt := (hC1 jt).2
  have hbbar0 : 0 ≤ bbar := by rw [hbbar]; positivity
  have hamp : ∀ a ≤ jt, ∀ s ∈ Icc t₁ B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    have hwin : iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s =
        iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_subset hera (uniqueDiffOn_Icc ht₁τ)
          (uniqueDiffOn_Icc (lt_of_le_of_lt ht₁' ht₁τ))
          (hampS.of_le (by exact_mod_cast le_top)) hs]
    rw [hwin]
    refine (hampR a ha s (hera hs)).trans ?_
    have h1 : Cb a ≤ Cb jt := hCbm a jt ha
    have h2 : Real.log p.N ^ Cb a ≤ Real.log p.N ^ Cb jt :=
      Real.rpow_le_rpow_of_exponent_le hlog1 h1
    have h3 : 0 ≤ Real.log p.N ^ Cb a := Real.rpow_nonneg hlog0 _
    calc Cb a * Real.log p.N ^ Cb a * L ^ (a + 1) ≤ Cb jt * Real.log p.N ^ Cb jt * L ^ (a + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 h3 (by linarith)) (pow_nonneg hL0 _)
      _ = bbar * L ^ a := by rw [hbbar]; ring
  have hCM := hC p hpβ hNC R K Nprev hH hA jt L hBT hjt hNL t₁ ht₁ ht₁τ bbar hbbar0 hamp
  refine ⟨hCM.1, fun a ha b hb s hs ↦ (hCM.2 a ha b hb s hs).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hab : a + b < 2 * m0β + 4 := by omega
  have hCfE : Cf (a + b) ≤ E := by
    rw [hE]; exact Finset.single_le_sum (f := Cf) (fun n _ ↦ hCf0 n) (Finset.mem_range.2 hab)
  have hlgE : Real.log p.N ^ Cf (a + b) ≤ Real.log p.N ^ E :=
    Real.rpow_le_rpow_of_exponent_le hlog1 hCfE
  have hrate : L + bbar * B.sigma κ ≤ L * (D * Real.log p.N ^ q) := by
    have h1 : bbar * B.sigma κ ≤ (Cb jt * Real.log p.N ^ Cb jt * L) * Real.log p.N ^ Cg := by
      rw [hbbar]; exact mul_le_mul_of_nonneg_left (hgauge ▸ hσ) (by positivity)
    have h2 : Cb jt * Real.log p.N ^ Cb jt ≤ Cb m0β * Real.log p.N ^ Cb m0β :=
      mul_le_mul (hCbm jt m0β hjm) (Real.rpow_le_rpow_of_exponent_le hlog1 (hCbm jt m0β hjm))
        (Real.rpow_nonneg hlog0 _)
        (by linarith [(hC1 m0β).2])
    have hlgq : Real.log p.N ^ q = Real.log p.N ^ Cb m0β * Real.log p.N ^ Cg := by
      rw [hq, Real.rpow_add (by linarith)]
    have hlgq1 : 1 ≤ Real.log p.N ^ q := Real.one_le_rpow hlog1 hq0
    have h3 : bbar * B.sigma κ ≤ L * (Cb m0β * Real.log p.N ^ q) := by
      calc bbar * B.sigma κ ≤ (Cb jt * Real.log p.N ^ Cb jt * L) * Real.log p.N ^ Cg := h1
        _ = L * ((Cb jt * Real.log p.N ^ Cb jt) * Real.log p.N ^ Cg) := by ring
        _ ≤ L * ((Cb m0β * Real.log p.N ^ Cb m0β) * Real.log p.N ^ Cg) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hlog0 _)) hL0
        _ = L * (Cb m0β * Real.log p.N ^ q) := by rw [hlgq]; ring
    calc L + bbar * B.sigma κ ≤ L * Real.log p.N ^ q + L * (Cb m0β * Real.log p.N ^ q) := by
          have : L ≤ L * Real.log p.N ^ q := le_mul_of_one_le_right hL0 hlgq1
          linarith
      _ = L * (D * Real.log p.N ^ q) := by rw [hD]; ring
  have hΘ0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hDq1 : 1 ≤ D * Real.log p.N ^ q :=
    one_le_mul_of_one_le_of_one_le hD1 (Real.one_le_rpow hlog1 hq0)
  have hrate_a : (L + bbar * B.sigma κ) ^ a ≤
      L ^ a * (D ^ (m0β + 2) * Real.log p.N ^ (q * (m0β + 2))) := by
    calc (L + bbar * B.sigma κ) ^ a ≤
          (L * (D * Real.log p.N ^ q)) ^ a := pow_le_pow_left₀ hΘ0 hrate _
      _ = L ^ a * (D * Real.log p.N ^ q) ^ a := mul_pow _ _ _
      _ ≤ L ^ a * (D * Real.log p.N ^ q) ^ (m0β + 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hDq1 (by omega)) (pow_nonneg hL0 _)
      _ = L ^ a * (D ^ (m0β + 2) * Real.log p.N ^ (q * (m0β + 2))) := by
          rw [mul_pow, ← Real.rpow_natCast (Real.log p.N ^ q), ← Real.rpow_mul hlog0];
              push_cast; ring
  have habs := hNA p.N hNA'
  have hβp : p.β = β := hpβ
  have hlgsum : Real.log p.N ^ E * Real.log p.N ^ (q * (m0β + 2)) =
      Real.log p.N ^ (E + q * (m0β + 2)) :=
    (Real.rpow_add (by linarith) _ _).symm
  have hNsum : p.N ^ (b : ℝ) * p.N ^ (β / 8) = p.N ^ ((b : ℝ) + p.β / 8) := by
    rw [hβp, ← Real.rpow_add hNpos]
  have hpos : 0 ≤ p.thetaPark * L ^ a * p.N ^ (b : ℝ) := by positivity
  calc Cf (a + b) * Real.log p.N ^ Cf (a + b) * p.thetaPark * (L + bbar * B.sigma κ) ^
        a * p.N ^ (b : ℝ)
      ≤ E * Real.log p.N ^ E * p.thetaPark *
        (L ^ a * (D ^ (m0β + 2) * Real.log p.N ^ (q * (m0β + 2)))) * p.N ^ (b : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hNpos.le _)
        apply mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul hCfE hlgE (Real.rpow_nonneg hlog0 _) hE0) hθp0) hrate_a
          (pow_nonneg hΘ0 _) (by positivity)
    _ = (E * D ^ (m0β + 2) * (Real.log p.N ^ E * Real.log p.N ^ (q * (m0β + 2)))) *
        (p.thetaPark * L ^ a * p.N ^ (b : ℝ)) := by ring
    _ ≤ p.N ^ (β / 8) * (p.thetaPark * L ^ a * p.N ^ (b : ℝ)) := by
        rw [hlgsum]; exact mul_le_mul_of_nonneg_right habs hpos
    _ = p.thetaPark * L ^ a * p.N ^ ((b : ℝ) + p.β / 8) := by rw [← hNsum]; ring

/-- The threshold in `N` chosen by `nodeTh_thr_ring`. -/
@[expose] def NthrNodeThRing (g : RingGeom) (Pr : Layer.Profiles) (Cg : ℝ → ℝ) (β : ℝ) : ℝ :=
  Classical.choose (nodeTh_thr_ring g Pr β (max (Cg β) 0) (le_max_right _ _))

end Layer
end Ring
end EulerBlowup
