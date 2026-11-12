/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Layer.TimeRates.NodePieces

public import EulerBlowup.Layer.TimeRates.NodeColumnA.VelocityParts

/-!
# Node time rows of the beyond-frozen velocity

The closed packages of the packet velocity parts at the node: the vorticity envelopes of the first
piece and of every later piece have node time rows relative to their envelope scales, and the
constants fold into one factor. Past a threshold in `N`, the beyond-frozen velocity coefficients of
every piece at the node have `a`-th time derivatives at most a polylog multiple of
`env1 N ^ β / N²` (`timeRows_nodeColumn_ring_s_asm_3_aux_wSCclosed`,
`timeRows_nodeColumn_ring_s_asm_3_aux_wSCclosed'`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer
variable {g : RingGeom}

/-- `envScale n ≤ envScale 1 ≤ envScale 1 N ^ β`, and `envScale n λ ≤ envScale 1 N ^ β` for `n ≥ 2`.
-/
private theorem timeRows_nodeColumn_ring_s_asm_3_aux_envLe (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (hN : 1 ≤ p.N) (t : ℝ) (hG : 0 ≤ R.growth t * p.thetaSeed)
    (n : ℕ) (hn : 1 ≤ n) :
    envScale p R n t ≤ envScale p R 1 t ∧ envScale p R 1 t ≤ envScale p R 1 t * p.N ^ p.β ∧
    (2 ≤ n → envScale p R n t * Layer.lamPow p 1 ≤ envScale p R 1 t * p.N ^ p.β) := by
  have hβ := p.β_pos
  have hN0 : 0 < p.N := by linarith
  have e1 : envScale p R 1 t = R.growth t * p.thetaSeed := by unfold envScale; norm_num
  have en : envScale p R n t = R.growth t * p.thetaSeed * p.N ^ (-(p.β * ((n : ℝ) - 1))) := by
    unfold envScale; rfl
  refine ⟨?_, ?_, fun hn2 ↦ ?_⟩
  · rw [en, e1]
    have : p.N ^ (-(p.β * ((n : ℝ) - 1))) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hN
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    exact mul_le_of_le_one_right hG this
  · rw [e1]; exact le_mul_of_one_le_right hG (Real.one_le_rpow hN hβ.le)
  · rw [en, e1]; unfold Layer.lamPow
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    rw [mul_assoc, ← Real.rpow_add hN0]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN ?_) hG
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 hβ.le]

set_option maxHeartbeats 800000 in
-- 371054 heartbeats: 42 `positivity`, 9 `norm_num`, 9 `linarith`; 327-line proof, 86-line statement
/-- Folding the constants of the beyond-frozen velocity package into a single factor. -/
private theorem timeRows_nodeColumn_ring_s_unq_4_aux_wPkgFold (g : RingGeom) (p : Layer.LayerParams)
    (K' : Layer.S4Const) (Cg c : ℝ) (hCg : 0 ≤ Cg) (hc : 2 ≤ c)
    (hlg : 1 ≤ Real.log p.N) (hP : K'.P ≤ p.gauge Cg) {κ : ℝ} {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B)
    (Kd l : ℕ) (hl : 1 ≤ l) (Cnt Q : ℝ) (hCnt : 0 ≤ Cnt) (hQ1 : 1 ≤ Q) (E ER : ℝ → ℝ)
    (Λc Λc0 Rc : ℝ) (hΛc : Λc =
      ((c * Real.log p.N ^ c * Q) *
        (432 * c ^ 18 * 4 ^ (1 + 2 * Kd) * (2 * (p.gauge Cg ^ 2) * K'.P)) *
          (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * Kd) * 1)))
    (hΛc0def : Λc0 =
      ((c * Real.log p.N ^ c) * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * (2 * (p.gauge Cg ^ 2) * K'.P)) *
          (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1)))
    (ag agR aφ ρr ρw ρrad A₀ A₀R Θ : ℝ → ℝ)
    (hag : ag = (fun t ↦ Cnt * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * max 0 (E t)))))
    (hagR : agR = (fun t ↦ Cnt * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * max 0 (ER t)))))
    (haφ : aφ = (fun t ↦ (l : ℝ) * ‖R.xiN t‖))
    (hρr : ρr = (fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹))
    (hρw : ρw = (fun _ ↦ (g.r₀ / 2)⁻¹)) (hρrad : ρrad = (fun _ ↦ 9 * g.r₀ / 8 + 1))
    (hA₀ : A₀ = (fun t ↦ 3 * c ^ 6 * (3 * c ^ 6 * (ρrad t * ag t) * ρr t)))
    (hA₀R : A₀R = (fun t ↦ 3 * c ^ 6 * (3 * c ^ 6 * (ρrad t * agR t) * ρr t)))
    (hΘdef : Θ = (fun t ↦ ρr t * (4 * 8 ^ Kd * Λc + 9 * c ^ 6 * p.N * aφ t) *
      (6 * c ^ 6 * (4 * 8 ^ Kd * Λc) + 9 * c ^ 12 * ρw t)))
    (Λ : ℝ)
    (j : ℕ) (t : ℝ) (hξ : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖) (hE1 : 0 ≤ E t) (hER1 : 0 ≤ ER t)
    (hΘhalf : Θ t ≤ 1 / 2) (hRc0 : 0 ≤ Rc) (CΘ eΘ : ℝ) (hCΘ : 0 ≤ CΘ) (heΘ : 0 ≤ eΘ)
    (hΘb : Θ t ≤ CΘ * Real.log p.N ^ eΘ * Q * p.N⁻¹ * (l : ℝ)⁻¹)
    (hΘΛ : Θ t * (4 * 8 ^ Kd * Λc) ≤ CΘ * Real.log p.N ^ eΘ * Q) :
    (9 * c ^ 12 * |p.N * l| *
      ((g.r₀ / 2)⁻¹ * (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * ‖R.xiN t‖) +
        3 * c ^ 6 * ((g.r₀ / 2)⁻¹ *
          (A₀R t * (4 * Λc0) + (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') *
            (4 * 8 ^ Kd * Λc)))) *
        (Layer.rowG c j * Rc ^ j) ≤
      (max (9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ +
          3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 *
            (c * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * 2) *
              (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1)) +
          3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ) (2 * c +
            3 * Cg + eΘ)) *
        Real.log p.N ^
          (max (9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ +
          3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 *
            (c * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * 2) *
              (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1)) +
          3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ) (2 * c +
            3 * Cg + eΘ)) *
        |B.nu κ p.N| * (Cnt * (E t * Q + ER t)) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) *
            (Layer.rowG c j * Rc ^ j) ∧
    (9 * c ^ 12 * |p.N * l| *
            ((g.r₀ / 2)⁻¹ * (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * ‖R.xiN t‖)) *
            (4 * Λ) ^ 0 *
        (Layer.rowG c j * Rc ^ j) ≤
      (max (9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ +
          3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 *
            (c * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * 2) *
              (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1)) +
          3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ) (2 * c +
            3 * Cg + eΘ)) *
        Real.log p.N ^
            (max (9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ +
          3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 *
            (c * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * 2) *
              (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1)) +
          3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ) (2 * c +
            3 * Cg + eΘ)) *
        |B.nu κ p.N| * (Cnt * (E t * Q + ER t)) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) *
            (Layer.rowG c j * Rc ^ j) ∧
    (3 * c ^ 6 * ((g.r₀ / 2)⁻¹ *
            (A₀R t * (4 * Λc0) + (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') *
              (4 * 8 ^ Kd * Λc)))) *
        (2 * Λ) ^ 0 * (Layer.rowG c j * Rc ^ j) ≤
      (max (9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ +
          3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 *
            (c * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * 2) *
              (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1)) +
          3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ) (2 * c +
            3 * Cg + eΘ)) *
        Real.log p.N ^
            (max (9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ +
          3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 *
            (c * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * 2) *
              (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1)) +
          3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ) (2 * c +
            3 * Cg + eΘ)) *
        |B.nu κ p.N| * (Cnt * (E t * Q + ER t)) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) *
            (Layer.rowG c j * Rc ^ j) := by
  set lg : ℝ := Real.log p.N with hlgdef
  have hr₀ := g.r₀_pos
  have hNpos : 0 < p.N := p.N_pos
  have hc0 : 0 < c := by linarith
  have hlg0 : 0 ≤ lg := by linarith
  have hlgpos : 0 < lg := by linarith
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hlne : (l : ℝ) ≠ 0 := hl0.ne'
  have hξhalf : 0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hξpos : 0 < ‖R.xiN t‖ := lt_of_lt_of_le hξhalf hξ
  have hG : p.gauge Cg = lg ^ Cg := by unfold Layer.LayerParams.gauge; rw [hlgdef]
  have hG1 : 1 ≤ p.gauge Cg := by rw [hG]; exact Real.one_le_rpow hlg hCg
  have hG0 : 0 ≤ p.gauge Cg := zero_le_one.trans hG1
  have hP1 : 1 ≤ K'.P := K'.P_one
  have hP0 : 0 ≤ K'.P := zero_le_one.trans hP1
  have hQnn : 0 ≤ Q := zero_le_one.trans hQ1
  have hΛc0 : 0 ≤ Λc := by rw [hΛc]; positivity
  have hE : 0 ≤ Cnt * E t := mul_nonneg hCnt hE1
  have hER : 0 ≤ Cnt * ER t := mul_nonneg hCnt hER1
  have hmaxE : max 0 (E t) = E t := max_eq_right hE1
  have hmaxER : max 0 (ER t) = ER t := max_eq_right hER1
  have hρrt : ρr t = (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ := by rw [hρr]
  have hρr0 : 0 ≤ ρr t := by rw [hρrt]; positivity
  have haφt : aφ t = (l : ℝ) * ‖R.xiN t‖ := by rw [haφ]
  have hρwt : ρw t = (g.r₀ / 2)⁻¹ := by rw [hρw]
  have hΘ0 : 0 ≤ Θ t := by
    have e : Θ t = ρr t * (4 * 8 ^ Kd * Λc + 9 * c ^ 6 * p.N * aφ t) *
        (6 * c ^ 6 * (4 * 8 ^ Kd * Λc) + 9 * c ^ 12 * ρw t) := by rw [hΘdef]
    rw [e, haφt, hρwt]
    have h1 : 0 ≤ 4 * 8 ^ Kd * Λc + 9 * c ^ 6 * p.N * ((l : ℝ) * ‖R.xiN t‖) :=
      add_nonneg (mul_nonneg (by positivity) hΛc0) (by positivity)
    have h2 : 0 ≤ 6 * c ^ 6 * (4 * 8 ^ Kd * Λc) + 9 * c ^ 12 * (g.r₀ / 2)⁻¹ :=
      add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) hΛc0)) (by positivity)
    exact mul_nonneg (mul_nonneg hρr0 h1) h2
  have hA₀t : A₀ t = 9 * c ^ 13 * (9 * g.r₀ / 8 + 1) * (|B.nu κ p.N| * l) * lg ^ c *
      (Cnt * E t) * ρr t := by
    have e : A₀ t = 3 * c ^ 6 * (3 * c ^ 6 * (ρrad t * ag t) * ρr t) := by rw [hA₀]
    have e2 : ρrad t = 9 * g.r₀ / 8 + 1 := by rw [hρrad]
    have e3 : ag t = Cnt * (|B.nu κ p.N * l| * (c * lg ^ c * max 0 (E t))) := by rw [hag]
    rw [e, e2, e3, hmaxE, abs_mul, show |(l : ℝ)| = l from abs_of_pos hl0]; ring
  have hA₀0 : 0 ≤ A₀ t := by rw [hA₀t]; positivity
  have hgeo : ∑ k' ∈ Finset.range (Kd + 1), Θ t ^ k' ≤ 2 := by
    have hgs : ∀ K : ℕ, ∑ k' ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ k' =
        2 - 2 * (1 / 2 : ℝ) ^ (K + 1) := by
      intro K
      induction K with
      | zero => norm_num
      | succ K ih => rw [Finset.sum_range_succ, ih]; ring
    have hhalf : ∀ K : ℕ, ∑ k' ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ k' ≤ 2 := fun K ↦ by
      rw [hgs]; have : 0 ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
      linarith
    calc ∑ k' ∈ Finset.range (Kd + 1), Θ t ^ k' ≤ ∑ k' ∈ Finset.range (Kd + 1), (1 / 2 : ℝ) ^ k' :=
          Finset.sum_le_sum fun k' _ ↦ pow_le_pow_left₀ hΘ0 hΘhalf k'
      _ ≤ 2 := hhalf Kd
  have hsum : ∑ k' ∈ Finset.range (Kd + 1), A₀ t * Θ t ^ k' ≤ 2 * A₀ t := by
    rw [← Finset.mul_sum]; nlinarith [hgeo, hA₀0]
  have hRR0 : 0 ≤ Layer.rowG c j * Rc ^ j := by unfold Layer.rowG; positivity
  have hlgc1 : 1 ≤ lg ^ c := Real.one_le_rpow hlg hc0.le
  have hA₀Rt : A₀R t = 9 * c ^ 13 * (9 * g.r₀ / 8 + 1) * (|B.nu κ p.N| * l) * lg ^ c *
      (Cnt * ER t) * ρr t := by
    have e : A₀R t = 3 * c ^ 6 * (3 * c ^ 6 * (ρrad t * agR t) * ρr t) := by rw [hA₀R]
    have e2 : ρrad t = 9 * g.r₀ / 8 + 1 := by rw [hρrad]
    have e3 : agR t = Cnt * (|B.nu κ p.N * l| * (c * lg ^ c * max 0 (ER t))) := by rw [hagR]
    rw [e, e2, e3, hmaxER, abs_mul, show |(l : ℝ)| = l from abs_of_pos hl0]; ring
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 =
      9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 := ⟨_, rfl⟩
  obtain ⟨KH, hKH⟩ : ∃ KH : ℝ, KH =
      3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 := ⟨_, rfl⟩
  obtain ⟨KT, hKT⟩ : ∃ KT : ℝ, KT =
      3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 := ⟨_, rfl⟩
  obtain ⟨cΛ0, hcΛ0⟩ : ∃ cΛ0 : ℝ, cΛ0 = c * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * 2) *
      (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1) := ⟨_, rfl⟩
  have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
  have hKH0 : 0 ≤ KH := by rw [hKH]; positivity
  have hKT0 : 0 ≤ KT := by rw [hKT]; positivity
  have hcΛ00 : 0 ≤ cΛ0 := by rw [hcΛ0]; positivity
  rw [show (9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ +
      3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 *
      (c * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * 2) *
        (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1)) +
      3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ :
        ℝ) = K1 * CΘ + KH * cΛ0 + KT * CΘ by rw [hK1, hKH, hKT, hcΛ0]]
  have hNl : |p.N * (l : ℝ)| = p.N * l := abs_of_pos (mul_pos hNpos hl0)
  have hpar_id : p.N * l * ((|B.nu κ p.N| * l) * ρr t * ‖R.xiN t‖) =
      |B.nu κ p.N| * (p.N * ‖R.xiN t‖)⁻¹ := by
    rw [hρrt]; field_simp
  have hξinv : (p.N * ‖R.xiN t‖)⁻¹ ≤ 2 * p.N⁻¹ := by
    rw [mul_inv, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 hNpos.le)
    rw [inv_le_comm₀ hξpos (by norm_num)]
    refine le_trans ?_ hξ
    rw [show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-(1 : ℝ)) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hperp_id : (|B.nu κ p.N| * l) * ρr t = |B.nu κ p.N| * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) *
      (‖R.xiN t‖ ^ 2)⁻¹ := by
    rw [hρrt, mul_inv, mul_inv, ← inv_pow, ← inv_pow]
    have hll : (l : ℝ) * (l : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hlne
    calc |B.nu κ p.N| * (l : ℝ) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹ ^ 2 * (‖R.xiN t‖ ^ 2)⁻¹)
        = |B.nu κ p.N| * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) * (‖R.xiN t‖ ^ 2)⁻¹ *
          ((l : ℝ) * (l : ℝ)⁻¹) := by ring
      _ = _ := by rw [hll, mul_one]
  have hξ2 : (‖R.xiN t‖ ^ 2)⁻¹ ≤ 2 := by
    have h12 : (1 / 2 : ℝ) ≤ ‖R.xiN t‖ ^ 2 := by
      calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cas
        _ ≤ ‖R.xiN t‖ * ‖R.xiN t‖ := mul_le_mul hξ hξ hξhalf.le hξpos.le
        _ = ‖R.xiN t‖ ^ 2 := (sq _).symm
    have hsq0 : 0 < ‖R.xiN t‖ ^ 2 := by positivity
    rw [inv_le_comm₀ hsq0 (by norm_num : (0 : ℝ) < 2)]
    calc (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
      _ ≤ _ := h12
  have hlρ : (|B.nu κ p.N| * l) * ρr t ≤ |B.nu κ p.N| * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) * 2 := by
    rw [hperp_id]; exact mul_le_mul_of_nonneg_left hξ2 (by positivity)
  have hQ0 : 0 ≤ p.N⁻¹ ^ 2 * (l : ℝ)⁻¹ :=
    mul_nonneg (pow_nonneg (inv_nonneg.2 hNpos.le) _) (inv_nonneg.2 hl0.le)
  have hG3 : p.gauge Cg ^ 2 * K'.P ≤ lg ^ (3 * Cg) := by
    have h1 : p.gauge Cg ^ 2 * K'.P ≤ p.gauge Cg ^ 2 * p.gauge Cg :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    have h2 : p.gauge Cg ^ 2 * p.gauge Cg = lg ^ (3 * Cg) := by
      rw [hG, ← Real.rpow_natCast, ← Real.rpow_mul hlg0, ← Real.rpow_add hlgpos]; ring_nf
    linarith
  have hΛc0le : Λc0 ≤ cΛ0 * lg ^ (c + 3 * Cg) := by
    rw [hΛc0def]
    calc (c * lg ^ c) * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * (2 * (p.gauge Cg ^ 2) * K'.P)) *
          (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1)
        = cΛ0 * (lg ^ c * (p.gauge Cg ^ 2 * K'.P)) := by rw [hcΛ0]; ring
      _ ≤ cΛ0 * (lg ^ c * lg ^ (3 * Cg)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG3 (by positivity)) hcΛ00
      _ = cΛ0 * lg ^ (c + 3 * Cg) := by rw [← Real.rpow_add hlgpos]
  have hhead : 3 * c ^ 6 * ((g.r₀ / 2)⁻¹ * (A₀R t * (4 * Λc0))) ≤
      (KH * cΛ0) * lg ^ (2 * c + 3 * Cg) * |B.nu κ p.N| * (Cnt * ER t) *
      (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) := by
    have hA₀R0 : 0 ≤ A₀R t := by rw [hA₀Rt]; positivity
    have e2c : lg ^ c * lg ^ (c + 3 * Cg) = lg ^ (2 * c + 3 * Cg) := by
      rw [← Real.rpow_add hlgpos]; ring_nf
    calc 3 * c ^ 6 * ((g.r₀ / 2)⁻¹ * (A₀R t * (4 * Λc0)))
        ≤ 3 * c ^ 6 * ((g.r₀ / 2)⁻¹ * (A₀R t * (4 * (cΛ0 * lg ^ (c + 3 * Cg))))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΛc0le (by norm_num)) hA₀R0)
              (by positivity)
      _ = (3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1))) * cΛ0 *
          (lg ^ c * lg ^ (c + 3 * Cg)) * (Cnt * ER t) *
            ((|B.nu κ p.N| * l) * ρr t) := by rw [hA₀Rt]; ring
      _ = (3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1))) * cΛ0 * lg ^
          (2 * c + 3 * Cg) * (Cnt * ER t) *
            ((|B.nu κ p.N| * l) * ρr t) := by rw [e2c]
      _ ≤ (3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1))) * cΛ0 * lg ^
          (2 * c + 3 * Cg) * (Cnt * ER t) *
            (|B.nu κ p.N| * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) * 2) :=
          mul_le_mul_of_nonneg_left hlρ
            (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hcΛ00)
              (Real.rpow_nonneg hlg0 _)) hER)
      _ = (KH * cΛ0) * lg ^ (2 * c + 3 * Cg) * |B.nu κ p.N| * (Cnt * ER t) *
          (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) := by rw [hKH]; ring
  have hsum1 : ∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k' ≤ Θ t * (2 * A₀ t) := by
    have e : ∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k' = Θ t * ∑ k' ∈ Finset.range (Kd + 1 - 1),
        A₀ t * Θ t ^ k' := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show 1 + k = k + 1 by omega, pow_succ]; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hΘ0
    have hK : ∑ k' ∈ Finset.range (Kd + 1 - 1), A₀ t * Θ t ^ k' ≤ ∑ k' ∈ Finset.range (Kd + 1),
        A₀ t * Θ t ^ k' :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) fun k _ _ ↦
        mul_nonneg hA₀0 (pow_nonneg hΘ0 _)
    exact hK.trans hsum
  have htail :
      3 * c ^ 6 * ((g.r₀ / 2)⁻¹ *
        ((∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * (4 * 8 ^ Kd * Λc))) ≤
      (KT * CΘ) * lg ^ (c + eΘ) * |B.nu κ p.N| * (Cnt * E t) * Q * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) := by
    have hΛcK0 : 0 ≤ 4 * 8 ^ Kd * Λc := by positivity
    calc 3 * c ^ 6 * ((g.r₀ / 2)⁻¹ *
        ((∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * (4 * 8 ^ Kd * Λc)))
        ≤ 3 * c ^ 6 * ((g.r₀ / 2)⁻¹ * ((Θ t * (2 * A₀ t)) * (4 * 8 ^ Kd * Λc))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum1 hΛcK0) (by positivity)
      _ = 3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * A₀ t * (Θ t * (4 * 8 ^ Kd * Λc)) := by ring
      _ ≤ 3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * A₀ t * (CΘ * lg ^ eΘ * Q) :=
        mul_le_mul_of_nonneg_left hΘΛ (by positivity)
      _ = (3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1))) * CΘ *
          (lg ^ c * lg ^ eΘ) * (Cnt * E t) * Q *
            ((|B.nu κ p.N| * l) * ρr t) := by rw [hA₀t]; ring
      _ ≤ (3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1))) * CΘ *
          (lg ^ c * lg ^ eΘ) * (Cnt * E t) * Q *
            (|B.nu κ p.N| * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) * 2) :=
          mul_le_mul_of_nonneg_left hlρ
            (mul_nonneg
              (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCΘ) (by positivity)) hE) hQnn)
      _ = (KT * CΘ) * (lg ^ c * lg ^ eΘ) * |B.nu κ p.N| * (Cnt * E t) * Q *
          (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) := by rw [hKT]; ring
      _ = _ := by rw [← Real.rpow_add hlgpos]
  have hparB : 9 * c ^ 12 * |p.N * l| *
      ((g.r₀ / 2)⁻¹ * (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * ‖R.xiN t‖) ≤
      (K1 * CΘ) * lg ^ (c + eΘ) * |B.nu κ p.N| * (Cnt * E t) * Q * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) := by
    rw [hNl]
    have h1 : 9 * c ^ 12 * (p.N * l) *
        ((g.r₀ / 2)⁻¹ * (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * ‖R.xiN t‖) ≤
        K1 * lg ^ c * |B.nu κ p.N| * (Cnt * E t) * p.N⁻¹ * Θ t := by
      calc 9 * c ^ 12 * (p.N * l) * ((g.r₀ / 2)⁻¹ *
          (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * ‖R.xiN t‖)
          ≤ 9 * c ^ 12 * (p.N * l) * ((g.r₀ / 2)⁻¹ * (Θ t * (2 * A₀ t)) * ‖R.xiN t‖) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsum1 (by positivity)) hξpos.le
        _ = (9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1))) * lg ^
            c * (Cnt * E t) *
              (p.N * l * ((|B.nu κ p.N| * l) * ρr t * ‖R.xiN t‖)) * Θ t := by rw [hA₀t]; ring
        _ = (9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1))) * lg ^
            c * (Cnt * E t) *
              (|B.nu κ p.N| * (p.N * ‖R.xiN t‖)⁻¹) * Θ t := by rw [hpar_id]
        _ ≤ (9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1))) * lg ^
            c * (Cnt * E t) *
              (|B.nu κ p.N| * (2 * p.N⁻¹)) * Θ t :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hξinv (abs_nonneg _)) (by positivity)) hΘ0
        _ = K1 * lg ^ c * |B.nu κ p.N| * (Cnt * E t) * p.N⁻¹ * Θ t := by rw [hK1]; ring
    have hpre : 0 ≤ K1 * lg ^ c * |B.nu κ p.N| * (Cnt * E t) * p.N⁻¹ :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK10 (zero_le_one.trans hlgc1)) (abs_nonneg _))
        hE) (inv_nonneg.2 hNpos.le)
    have h2 := mul_le_mul_of_nonneg_left hΘb hpre
    have e : K1 * lg ^ c * |B.nu κ p.N| * (Cnt * E t) * p.N⁻¹ *
        (CΘ * lg ^ eΘ * Q * p.N⁻¹ * (l : ℝ)⁻¹) =
        (K1 * CΘ) * (lg ^ c * lg ^ eΘ) * |B.nu κ p.N| * (Cnt * E t) * Q *
          (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) := by ring
    rw [e, ← Real.rpow_add hlgpos] at h2
    exact h1.trans h2
  set Cw : ℝ := max (K1 * CΘ + KH * cΛ0 + KT * CΘ) (2 * c + 3 * Cg + eΘ)
  have hKHc : 0 ≤ KH * cΛ0 := mul_nonneg hKH0 hcΛ00
  have hKTC : 0 ≤ KT * CΘ := mul_nonneg hKT0 hCΘ
  have hK1C : 0 ≤ K1 * CΘ := mul_nonneg hK10 hCΘ
  have hlgCw : 0 ≤ lg ^ Cw := Real.rpow_nonneg hlg0 _
  set Y : ℝ := |B.nu κ p.N| * (Cnt * (E t * Q + ER t)) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hYE : |B.nu κ p.N| * (Cnt * E t) * Q * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) ≤ Y := by
    rw [hY]
    have : Cnt * E t * Q ≤ Cnt * (E t * Q + ER t) := by linarith
    calc |B.nu κ p.N| * (Cnt * E t) * Q * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) =
          |B.nu κ p.N| * (Cnt * E t * Q) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (abs_nonneg _)) hQ0
  have hYR : |B.nu κ p.N| * (Cnt * ER t) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) ≤ Y := by
    rw [hY]
    have : Cnt * ER t ≤ Cnt * (E t * Q + ER t) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hE1 hQnn)) hCnt
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (abs_nonneg _)) hQ0
  have hexpP : lg ^ (c + eΘ) ≤ lg ^ Cw :=
    Real.rpow_le_rpow_of_exponent_le hlg
        ((by linarith : c + eΘ ≤ 2 * c + 3 * Cg + eΘ).trans (le_max_right _ _))
  have hexpH : lg ^ (2 * c + 3 * Cg) ≤ lg ^ Cw :=
    Real.rpow_le_rpow_of_exponent_le hlg
        ((by linarith : 2 * c + 3 * Cg ≤ 2 * c + 3 * Cg + eΘ).trans (le_max_right _ _))
  have hP' : 9 * c ^ 12 * |p.N * l| *
      ((g.r₀ / 2)⁻¹ * (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * ‖R.xiN t‖) ≤
      (K1 * CΘ) * lg ^ Cw * Y := by
    refine hparB.trans ?_
    calc (K1 * CΘ) * lg ^ (c + eΘ) * |B.nu κ p.N| * (Cnt * E t) * Q * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹)
        = ((K1 * CΘ) * lg ^ (c + eΘ)) *
          (|B.nu κ p.N| * (Cnt * E t) * Q * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹)) := by ring
      _ ≤ ((K1 * CΘ) * lg ^ Cw) * Y :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexpP hK1C) hYE (by positivity) (by positivity)
      _ = _ := by ring
  have hH' : 3 * c ^ 6 * ((g.r₀ / 2)⁻¹ * (A₀R t * (4 * Λc0))) ≤ (KH * cΛ0) * lg ^ Cw * Y := by
    refine hhead.trans ?_
    calc (KH * cΛ0) * lg ^ (2 * c + 3 * Cg) * |B.nu κ p.N| * (Cnt * ER t) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹)
        = ((KH * cΛ0) * lg ^ (2 * c + 3 * Cg)) *
          (|B.nu κ p.N| * (Cnt * ER t) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹)) := by ring
      _ ≤ ((KH * cΛ0) * lg ^ Cw) * Y :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexpH hKHc) hYR (by positivity) (by positivity)
      _ = _ := by ring
  have hT' :
      3 * c ^ 6 * ((g.r₀ / 2)⁻¹ *
        ((∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * (4 * 8 ^ Kd * Λc))) ≤
      (KT * CΘ) * lg ^ Cw * Y := by
    refine htail.trans ?_
    calc (KT * CΘ) * lg ^ (c + eΘ) * |B.nu κ p.N| * (Cnt * E t) * Q * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹)
        = ((KT * CΘ) * lg ^ (c + eΘ)) *
          (|B.nu κ p.N| * (Cnt * E t) * Q * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹)) := by ring
      _ ≤ ((KT * CΘ) * lg ^ Cw) * Y :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexpP hKTC) hYE (by positivity) (by positivity)
      _ = _ := by ring
  have hsplit : 3 * c ^ 6 *
      ((g.r₀ / 2)⁻¹ * (A₀R t * (4 * Λc0) +
        (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * (4 * 8 ^ Kd * Λc))) =
      3 * c ^ 6 * ((g.r₀ / 2)⁻¹ * (A₀R t * (4 * Λc0))) +
      3 * c ^ 6 * ((g.r₀ / 2)⁻¹ *
        ((∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * (4 * 8 ^ Kd * Λc))) := by ring
  have hfin : ∀ Z : ℝ, 0 ≤ Z → Z ≤ (K1 * CΘ + KH * cΛ0 + KT * CΘ) * lg ^ Cw * Y →
      Z * (Layer.rowG c j * Rc ^ j) ≤ Cw * lg ^ Cw * Y * (Layer.rowG c j * Rc ^ j) := by
    intro Z _ hZ
    have h3 : (K1 * CΘ + KH * cΛ0 + KT * CΘ) * lg ^ Cw * Y ≤ Cw * lg ^ Cw * Y :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlgCw) hY0
    exact mul_le_mul_of_nonneg_right (hZ.trans h3) hRR0
  have hP0 : 0 ≤ 9 * c ^ 12 * |p.N * l| *
      ((g.r₀ / 2)⁻¹ * (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * ‖R.xiN t‖) := by
    positivity
  have hA₀R0 : 0 ≤ A₀R t := by rw [hA₀Rt]; positivity
  have hG0 : 0 ≤ 3 * c ^ 6 *
      ((g.r₀ / 2)⁻¹ * (A₀R t * (4 * Λc0) +
        (∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k') * (4 * 8 ^ Kd * Λc))) := by
    have : 0 ≤ ∑ k' ∈ Finset.Ico 1 (Kd + 1), A₀ t * Θ t ^ k' := Finset.sum_nonneg fun k _ ↦
        mul_nonneg hA₀0 (pow_nonneg hΘ0 _)
    have hΛc00' : 0 ≤ Λc0 := by rw [hΛc0def]; positivity
    positivity
  have eY : Cw * lg ^ Cw * Y * (Layer.rowG c j * Rc ^ j) =
      Cw * lg ^ Cw * |B.nu κ p.N| * (Cnt * (E t * Q + ER t)) * (p.N⁻¹ ^ 2 * (l : ℝ)⁻¹) *
      (Layer.rowG c j * Rc ^ j) := by
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← eY]
    refine hfin _ (add_nonneg hP0 hG0) ?_
    rw [hsplit]
    calc _ ≤ (K1 * CΘ) * lg ^ Cw * Y +
          ((KH * cΛ0) * lg ^ Cw * Y + (KT * CΘ) * lg ^ Cw * Y) := add_le_add hP'
          (add_le_add hH' hT')
      _ = _ := by ring
  · rw [← eY, pow_zero, mul_one]
    refine hfin _ hP0 (hP'.trans ?_)
    have e : (K1 * CΘ + KH * cΛ0 + KT * CΘ) * lg ^ Cw * Y = (K1 * CΘ) * lg ^ Cw * Y +
        (KH * cΛ0 + KT * CΘ) * lg ^ Cw * Y := by ring
    rw [e]; linarith
  · rw [← eY, pow_zero, mul_one]
    refine hfin _ hG0 ?_
    rw [hsplit]
    calc _ ≤ (KH * cΛ0) * lg ^ Cw * Y + (KT * CΘ) * lg ^ Cw * Y := add_le_add hH' hT'
      _ ≤ _ := by grind

/-- Node time rows of the vorticity envelopes of piece `n ≥ 2` relative to `envScale (n - 1)`, and
their order-1 package. -/
private theorem timeRows_nodeColumn_ring_s_asm_3_aux_wSCpkgPass (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) {t₁ : ℝ} (n l i Mβ : ℕ) (c₅ c L bbar : ℝ) (hc₅ : 2 ≤ c₅)
    (hc5c : c₅ ≤ c)
    (hlog : 1 ≤ Real.log p.N) (hNpos : 0 < p.N) (hLb : 0 ≤ L + bbar * B.sigma κ)
    (henvW : ∀ (n' : ℕ), ∀ t ∈ Icc t₁ B.τ, 0 ≤ envScale p R n' t) (f : ℝ → R2 → ℝ)
    (hGENraw : Layer.NodeTimeRows (Icc t₁ B.τ) f (i + 1) (1 + 2 * Mβ)
      (fun j m t ↦ |B.nu κ p.N * l| * ((c₅ * Real.log p.N ^ c₅ * envScale p R n t) *
        (c₅ * Real.log p.N ^ c₅ * Layer.lamPow p 1) ^ m *
          (Layer.rowG c₅ j * (c₅ * (L + bbar * B.sigma κ)) ^ j))))
    (hREFraw : Layer.NodeTimeRows (Icc t₁ B.τ) f (i + 1) 1
      (fun j m t ↦ |B.nu κ p.N * l| *
        ((c₅ * Real.log p.N ^ c₅ * (envScale p R (n - 1) t * p.N ^ (-(2 * p.β)))) *
        (c₅ * Real.log p.N ^ c₅ * Layer.lamPow p 1) ^ m *
          (Layer.rowG c₅ j * (c₅ * (L + bbar * B.sigma κ)) ^ j)))) :
    Layer.NodeTimeRows (Icc t₁ B.τ) f (i + 1) (1 + 2 * Mβ)
        (fun j m t ↦ (1 * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * max 0 (envScale p R n t)))) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
            (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) f (i + 1) 1
        (fun j m t ↦
          (1 * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * max 0 (envScale p R (n - 1) t)))) *
          (c * Real.log p.N ^ c) ^ m *
          (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) := by
  have hN1' : 1 ≤ p.N := by
    by_contra h; push Not at h
    have := Real.log_nonpos hNpos.le h.le; linarith
  have hlam0 : 0 ≤ Layer.lamPow p 1 := (Layer.lamPow_pos p 1).le
  have hc0 : 0 ≤ c := by linarith
  have hl5 : c₅ * Real.log p.N ^ c₅ ≤ c * Real.log p.N ^ c :=
    mul_le_mul hc5c (Real.rpow_le_rpow_of_exponent_le hlog hc5c)
      (Real.rpow_nonneg (by linarith) _) (by linarith)
  have h5 : 0 ≤ c₅ * Real.log p.N ^ c₅ := by
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Real.log p.N) c₅; positivity
  have hr : ∀ j, Layer.rowG c₅ j ≤ Layer.rowG c j := fun j ↦ by
    unfold Layer.rowG; exact pow_le_pow_left₀ (by linarith) hc5c _
  have i3 : ∀ j, Layer.rowG c₅ j * (c₅ * (L + bbar * B.sigma κ)) ^ j ≤
      Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j := fun j ↦
    mul_le_mul (hr j) (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hc5c hLb) j)
      (by positivity)
      (by unfold Layer.rowG; positivity)
  refine ⟨?_, ?_⟩
  · refine Layer.nodeRows_mono hGENraw le_rfl le_rfl fun j _ m _ t ht ↦ ?_
    have e1 : envScale p R n t ≤ max 0 (envScale p R n t) := le_max_right _ _
    have i1 : c₅ * Real.log p.N ^ c₅ * envScale p R n t ≤
        c * Real.log p.N ^ c * max 0 (envScale p R n t) :=
      (mul_le_mul_of_nonneg_left e1 h5).trans (mul_le_mul_of_nonneg_right hl5 (le_max_left _ _))
    have i2 : (c₅ * Real.log p.N ^ c₅ * Layer.lamPow p 1) ^ m ≤
        (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hl5 hlam0) m
    have := henvW n t ht
    calc |B.nu κ p.N * ↑l| * ((c₅ * Real.log p.N ^ c₅ * envScale p R n t) *
        (c₅ * Real.log p.N ^ c₅ * Layer.lamPow p 1) ^ m *
          (Layer.rowG c₅ j * (c₅ * (L + bbar * B.sigma κ)) ^ j))
        ≤ |B.nu κ p.N * ↑l| * ((c * Real.log p.N ^ c * max 0 (envScale p R n t)) *
          (c * Real.log p.N ^ c * Layer.lamPow p 1) ^ m *
          (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact mul_le_mul (mul_le_mul i1 i2 (by positivity)
              (by have := le_max_left 0 (envScale p R n t); positivity)) (i3 j)
            (by unfold Layer.rowG; positivity)
              (by have := le_max_left 0 (envScale p R n t); positivity)
      _ = _ := by ring
  · refine Layer.nodeRows_mono hREFraw le_rfl le_rfl fun j _ m hm t _ ↦ ?_
    have e1 : envScale p R (n - 1) t ≤ max 0 (envScale p R (n - 1) t) := le_max_right _ _
    have hgr : (c₅ * Real.log p.N ^ c₅ * Layer.lamPow p 1) ^ m * p.N ^ (-(2 * p.β)) ≤
        (c * Real.log p.N ^ c) ^ m := by
      interval_cases m
      · simp only [pow_zero, one_mul]
        exact Real.rpow_le_one_of_one_le_of_nonpos hN1' (by have := p.β_pos; linarith)
      · simp only [pow_one]
        have hcancel : Layer.lamPow p 1 * p.N ^ (-(2 * p.β)) = 1 := by
          unfold Layer.lamPow; rw [← Real.rpow_add hNpos]; norm_num
        calc c₅ * Real.log p.N ^ c₅ * Layer.lamPow p 1 * p.N ^ (-(2 * p.β))
            = c₅ * Real.log p.N ^ c₅ * (Layer.lamPow p 1 * p.N ^ (-(2 * p.β))) := by ring
          _ = c₅ * Real.log p.N ^ c₅ := by rw [hcancel, mul_one]
          _ ≤ c * Real.log p.N ^ c := hl5
    calc |B.nu κ p.N * ↑l| * ((c₅ * Real.log p.N ^ c₅ *
        (envScale p R (n - 1) t * p.N ^ (-(2 * p.β)))) *
          (c₅ * Real.log p.N ^ c₅ * Layer.lamPow p 1) ^ m *
            (Layer.rowG c₅ j * (c₅ * (L + bbar * B.sigma κ)) ^ j))
        = |B.nu κ p.N * ↑l| * ((c₅ * Real.log p.N ^ c₅ * envScale p R (n - 1) t) *
          ((c₅ * Real.log p.N ^ c₅ * Layer.lamPow p 1) ^ m * p.N ^ (-(2 * p.β))) *
            (Layer.rowG c₅ j * (c₅ * (L + bbar * B.sigma κ)) ^ j)) := by ring
      _ ≤ |B.nu κ p.N * ↑l| * ((c * Real.log p.N ^ c * max 0 (envScale p R (n - 1) t)) *
          (c * Real.log p.N ^ c) ^ m * (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have i1 : c₅ * Real.log p.N ^ c₅ * envScale p R (n - 1) t ≤
              c * Real.log p.N ^ c * max 0 (envScale p R (n - 1) t) :=
            (mul_le_mul_of_nonneg_left e1 h5).trans
              (mul_le_mul_of_nonneg_right hl5 (le_max_left _ _))
          exact mul_le_mul (mul_le_mul i1 hgr (by positivity)
              (by have := le_max_left 0 (envScale p R (n-1) t); positivity)) (i3 j)
            (by unfold Layer.rowG; positivity)
              (by have := le_max_left 0 (envScale p R (n-1) t); positivity)
      _ = _ := by ring

/-- The same package for the first piece, relative to `envScale 1`. -/
private theorem timeRows_nodeColumn_ring_s_asm_3_aux_wSCpkgMain (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) {t₁ : ℝ} (l i Mβ : ℕ) (c₅ c L bbar : ℝ) (hc₅ : 2 ≤ c₅)
    (hc5c : c₅ ≤ c)
    (hlog : 1 ≤ Real.log p.N) (hLb : 0 ≤ L + bbar * B.sigma κ)
    (f : ℝ → R2 → ℝ)
    (hflat : Layer.NodeTimeRows (Icc t₁ B.τ) f (i + 1) (1 + 2 * Mβ)
      (fun j m t ↦ |B.nu κ p.N * l| * ((c₅ * Real.log p.N ^ c₅ * envScale p R 1 t) *
        (c₅ * Real.log p.N ^ c₅ * Layer.lamPow p 1) ^ 0 *
          (Layer.rowG c₅ j * (c₅ * (L + bbar * B.sigma κ)) ^ j)) * (1 : ℝ) ^ m)) :
    Layer.NodeTimeRows (Icc t₁ B.τ) f (i + 1) (1 + 2 * Mβ)
        (fun j m t ↦ (1 * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * max 0 (envScale p R 1 t)))) *
          (c * Real.log p.N ^ c * 1) ^ m *
          (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
    Layer.NodeTimeRows (Icc t₁ B.τ) f (i + 1) 1
        (fun j m t ↦ (1 * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * max 0 (envScale p R 1 t)))) *
          (c * Real.log p.N ^ c) ^ m *
          (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) := by
  have hl5 : c₅ * Real.log p.N ^ c₅ ≤ c * Real.log p.N ^ c :=
    mul_le_mul hc5c (Real.rpow_le_rpow_of_exponent_le hlog hc5c)
      (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hc0 : 0 ≤ c := by linarith
  have hlg0 : 0 ≤ Real.log p.N := by linarith
  have hlogc : 0 ≤ Real.log p.N ^ c := Real.rpow_nonneg hlg0 _
  have h5 : 0 ≤ c₅ * Real.log p.N ^ c₅ := by positivity
  have hlgc1 : 1 ≤ Real.log p.N ^ c := Real.one_le_rpow hlog hc0
  have hGEN : Layer.NodeTimeRows (Icc t₁ B.τ) f (i + 1) (1 + 2 * Mβ)
      (fun j m t ↦ (1 * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * max 0 (envScale p R 1 t)))) *
        (c * Real.log p.N ^ c * 1) ^ m *
        (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) := by
    refine Layer.nodeRows_mono hflat le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    simp only [pow_zero, one_pow, mul_one]
    have hr : Layer.rowG c₅ j ≤ Layer.rowG c j := by
      unfold Layer.rowG; exact pow_le_pow_left₀ (by linarith) hc5c _
    have e1 : envScale p R 1 t ≤ max 0 (envScale p R 1 t) := le_max_right _ _
    have i1 : c₅ * Real.log p.N ^ c₅ * envScale p R 1 t ≤
        c * Real.log p.N ^ c * max 0 (envScale p R 1 t) :=
      (mul_le_mul_of_nonneg_left e1 h5).trans (mul_le_mul_of_nonneg_right hl5 (le_max_left _ _))
    have i3 : Layer.rowG c₅ j * (c₅ * (L + bbar * B.sigma κ)) ^ j ≤
        Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j :=
      mul_le_mul hr (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hc5c hLb) j)
        (by positivity)
        (by unfold Layer.rowG; positivity)
    have i4 : (1 : ℝ) ≤ (c * Real.log p.N ^ c) ^ m := one_le_pow₀ (by nlinarith)
    have key : (c₅ * Real.log p.N ^ c₅ * envScale p R 1 t) *
        (Layer.rowG c₅ j * (c₅ * (L + bbar * B.sigma κ)) ^ j) ≤
        (c * Real.log p.N ^ c * max 0 (envScale p R 1 t)) *
          (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j) :=
      mul_le_mul i1 i3 (by unfold Layer.rowG; positivity)
        (by have := le_max_left 0 (envScale p R 1 t); positivity)
    calc |B.nu κ p.N * ↑l| * ((c₅ * Real.log p.N ^ c₅ * envScale p R 1 t) *
        (Layer.rowG c₅ j * (c₅ * (L + bbar * B.sigma κ)) ^ j))
        ≤ |B.nu κ p.N * ↑l| * ((c * Real.log p.N ^ c * max 0 (envScale p R 1 t)) *
          (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) * 1 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left key (abs_nonneg _)
      _ ≤ |B.nu κ p.N * ↑l| * ((c * Real.log p.N ^ c * max 0 (envScale p R 1 t)) *
          (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) *
          (c * Real.log p.N ^ c) ^ m := by
          refine mul_le_mul_of_nonneg_left i4 ?_
          have := le_max_left 0 (envScale p R 1 t); unfold Layer.rowG; positivity
      _ = _ := by ring
  refine ⟨hGEN, Layer.nodeRows_mono hGEN le_rfl (by omega) fun j _ m _ t _ ↦
      le_of_eq (by rw [mul_one])⟩

/-- Arithmetic of the beyond-frozen velocity bound, ending in
`|ν| Cw lg ^ Cw rate ^ a env1 N ^ β / N²`. -/
private theorem timeRows_nodeColumn_ring_s_asm_3_aux_wSCarith
    (C0 Cf Cw cpow κpow lg ν E Q ER env1 Nβ N rG Rca rate linv x : ℝ) (a : ℕ)
    (hC0 : 0 ≤ C0) (hK : C0 * cpow * κpow * 2 ≤ Cw) (he : Cf ≤ Cw) (hlg : 1 ≤ lg)
    (hEβ : 0 ≤ env1 * Nβ) (hN : 0 < N) (hrate : 0 ≤ rate) (hcpow : 0 ≤ cpow)
    (hrG : 0 ≤ rG) (hrG' : rG ≤ cpow) (hRca : 0 ≤ Rca) (hRca' : Rca ≤ κpow * rate ^ a)
    (hl0 : 0 ≤ linv) (hl1 : linv ≤ 1)
    (hEQ : E * Q + ER ≤ 2 * (env1 * Nβ))
    (hx : x ≤ C0 * lg ^ Cf * |ν| * (1 * (E * Q + ER)) * (N⁻¹ ^ 2 * linv) * (rG * Rca)) :
    x ≤ |ν| * (Cw * lg ^ Cw * rate ^ a * env1) * Nβ / N ^ 2 := by
  have hstep : C0 * lg ^ Cf * |ν| * (1 * (E * Q + ER)) * (N⁻¹ ^ 2 * linv) * (rG * Rca) ≤
      C0 * lg ^ Cf * |ν| * (2 * (env1 * Nβ)) * ((N⁻¹) ^ 2 * linv) * (rG * Rca) := by
    have h0 : 0 ≤ C0 * lg ^ Cf * |ν| := by positivity
    have h1 : 1 * (E * Q + ER) ≤ 2 * (env1 * Nβ) := by rw [one_mul]; exact hEQ
    have h2 : 0 ≤ (N⁻¹ ^ 2 * linv) * (rG * Rca) := by positivity
    calc C0 * lg ^ Cf * |ν| * (1 * (E * Q + ER)) * (N⁻¹ ^ 2 * linv) * (rG * Rca)
        = (C0 * lg ^ Cf * |ν|) * (1 * (E * Q + ER)) * ((N⁻¹ ^ 2 * linv) * (rG * Rca)) := by ring
      _ ≤ (C0 * lg ^ Cf * |ν|) * (2 * (env1 * Nβ)) * ((N⁻¹ ^ 2 * linv) * (rG * Rca)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h0) h2
      _ = _ := by ring
  have close := timeRows_nodeColumn_ring_s_asm_3_aux_closeArith C0 Cf Cw cpow κpow 2 2 lg ν
      (env1 * Nβ) N rate rG Rca linv 2 a
    hC0 hK he hlg hEβ hN hrate hcpow hrG hrG' hRca hRca' (by norm_num) le_rfl hl0 hl1
  have hfin : |ν| * (Cw * lg ^ Cw * rate ^ a * (env1 * Nβ)) / N ^ 2 =
      |ν| * (Cw * lg ^ Cw * rate ^ a * env1) * Nβ / N ^ 2 := by ring
  rw [← hfin]
  exact hx.trans (hstep.trans close)

set_option maxHeartbeats 800000 in
-- 515860 heartbeats: 19 `positivity`, 3 `nlinarith`; 176-line proof, 36-line statement
/-- Closed bound for the beyond-frozen velocity coefficients of an envelope family at the node:
their `a`-th time derivatives are at most `|ν| Cw (log N) ^ Cw (L + b σ) ^ a envScale 1 N ^ β / N²`.
-/
private theorem timeRows_nodeColumn_ring_s_asm_3_aux_wSCclosedPkg (g : RingGeom)
    (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∀ (c : ℝ), c₀ ≤ c → ∃ Cw : ℝ, 1 ≤ Cw ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams),
      p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (gE : ℝ → R2 → ℝ), (∀ t ∈ Icc t₁ B.τ, ContDiff ℝ ∞ (gE t)) →
      ∀ (l : ℕ), 1 ≤ l → ∀ (k : Fin 2),
      ∀ (E ER : ℝ → ℝ) (Q : ℝ), (∀ t ∈ Icc t₁ B.τ, 0 ≤ E t) → (∀ t ∈ Icc t₁ B.τ, 0 ≤ ER t) → 1 ≤ Q →
      Q ≤ p.N ^ (2 * p.β) →
      (∀ t ∈ Icc t₁ B.τ, E t * Q + ER t ≤ 2 * (envScale p R 1 t * p.N ^ p.β)) →
      Layer.NodeTimeRows (Icc t₁ B.τ) gE (i + 1) (1 + 2 * p.M)
        (fun j m t ↦ (1 * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * max 0 (E t)))) *
          (c * Real.log p.N ^ c * Q) ^ m *
          (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) →
      Layer.NodeTimeRows (Icc t₁ B.τ) gE (i + 1) 1
        (fun j m t ↦ (1 * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * max 0 (ER t)))) *
          (c * Real.log p.N ^ c) ^ m *
          (Layer.rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) →
      ContDiffOn ℝ ∞ (fun s ↦ wSRing g (B.xc s) p.N l (R.X s) (gE s) p.M 0 k) (Icc t₁ B.τ) ∧
      ContDiffOn ℝ ∞ (fun s ↦ wCRing g (B.xc s) p.N l (R.X s) (gE s) p.M 0 k) (Icc t₁ B.τ) ∧
      ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin a (fun s ↦ wSRing g (B.xc s) p.N l (R.X s) (gE s) p.M 0 k)
            (Icc t₁ B.τ) t| ≤
            |B.nu κ p.N| * (Cw * Real.log p.N ^ Cw * (L + bbar * B.sigma κ) ^
                a * envScale p R 1 t) * p.N ^ p.β / p.N ^ 2 ∧
        |iteratedDerivWithin a (fun s ↦ wCRing g (B.xc s) p.N l (R.X s) (gE s) p.M 0 k)
            (Icc t₁ B.τ) t| ≤
            |B.nu κ p.N| * (Cw * Real.log p.N ^ Cw * (L + bbar * B.sigma κ) ^
                a * envScale p R 1 t) * p.N ^ p.β / p.N ^ 2 := by
  classical
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  by_cases hβr : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨2, le_rfl, fun c _ ↦ ⟨1, le_rfl, 0, ?_⟩⟩
    intro p hpβ; intros
    exact absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβr
  obtain ⟨hβ0, hβ1⟩ := hβr
  obtain ⟨c₀, hc₀, hEnv⟩ := timeRows_nodeColumn_ring_s_asm_3_aux_F12envW g Pr β Cg hCg Mβ
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  have hc2 : 2 ≤ c := hc₀.trans hc
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨NthrE, hE⟩ := hEnv c hc
  obtain ⟨CΛ, hCΛ⟩ : ∃ CΛ : ℝ, CΛ = c * (432 * c ^ 18 * 4 ^ (1 + 2 * Mβ) * 2) *
      (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * Mβ) * 1) :=
    ⟨_, rfl⟩
  have hr0 := g.r₀_pos
  have hCΛ0 : 0 ≤ CΛ := by rw [hCΛ]; positivity
  obtain ⟨CΘ, hCΘ0, NthrΘ, hΘ⟩ :=
    timeRows_nodeColumn_ring_s_unq_4_aux_ThetaGen g c CΛ (c + 3 * Cg) β hc2 hCΛ0
        (by positivity) hβ0 hβ1 Mβ
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf =
      max (9 * c ^ 12 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ +
          3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 4 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 *
            (c * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * 2) *
              (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1)) +
          3 * c ^ 6 * (g.r₀ / 2)⁻¹ * 2 * (9 * c ^ 13 * (9 * g.r₀ / 8 + 1)) * 2 * CΘ) (2 * c +
            3 * Cg + 3 * (c + 3 * Cg)) := ⟨_, rfl⟩
  obtain ⟨cpow, hcpow⟩ : ∃ cpow : ℝ, cpow = c ^ ((m0β + 3) ^ 2) := ⟨_, rfl⟩
  obtain ⟨κpow, hκpow⟩ : ∃ κpow : ℝ, κpow =
      (max 1 (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)))) ^ (m0β + 1) := ⟨_, rfl⟩
  obtain ⟨Cw, hCw⟩ : ∃ Cw : ℝ, Cw = max (max (Cf * cpow * κpow * 2) (2 * Cf * cpow * κpow * 2))
      (max Cf 1) := ⟨_, rfl⟩
  have hCw1 : 1 ≤ Cw := by rw [hCw]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨Cw, hCw1, max NthrE NthrΘ, ?_⟩
  intro p hpβ hN κ B R K' Nprev hH hA i L hbg hi _ t₁ bbar ht₁ ht₁τ hamp gE hgE l hl k E ER Q hE0
      hER0 hQ1 hQN hEQ hGEN0 hREF0
  have hNE : NthrE ≤ p.N := (le_max_left _ _).trans hN
  have hNΘ : NthrΘ ≤ p.N := (le_max_right _ _).trans hN
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hm0 : p.m0 = m0β := by rw [hm0β, Layer.LayerParams.m0, hpβ]
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hPg : K'.P ≤ p.gauge Cg := hG.P
  have hP1 : 1 ≤ K'.P := K'.P_one
  have hPL : K'.P ≤ L := hbg.planar.P_le
  have hL1 : 1 ≤ L := hP1.trans hPL
  have htIn : B.tIn ≤ t₁ :=
    le_trans (le_add_of_nonneg_right (inv_nonneg.2 (by linarith [hG.Nprev.1]))) ht₁
  have hJsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc htIn le_rfl
  have hbbar : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hLb : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hlogc : 0 ≤ Real.log p.N ^ c := Real.rpow_nonneg (by linarith) _
  have hlgc1 : 1 ≤ Real.log p.N ^ c := Real.one_le_rpow hlog hc0
  have henvW : ∀ (n' : ℕ), ∀ t ∈ Icc t₁ B.τ, 0 ≤ envScale p R n' t := by
    intro n' t ht
    have h1 : 0 ≤ R.growth t := (hA t (hJsub ht)).1
    have h2 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    unfold envScale
    exact mul_nonneg (mul_nonneg h1 h2) (Real.rpow_nonneg hNpos.le _)
  obtain ⟨Λr, hΛr⟩ : ∃ Λr : ℝ, Λr = c * Real.log p.N ^ c := ⟨_, rfl⟩
  obtain ⟨Rg, hRg⟩ : ∃ Rg : ℝ, Rg = c * (L + bbar * B.sigma κ) := ⟨_, rfl⟩
  have hΛr1 : 1 ≤ Λr := by rw [hΛr]; nlinarith
  have hRg0 : 0 ≤ Rg := by rw [hRg]; positivity
  have hi1 : i + 1 ≤ m0β + 1 := by rw [← hm0]; omega
  have hK : 1 + 2 * Mβ ≤ 2 * p.M + 3 := by rw [hM]; omega
  have hGEN : Layer.NodeTimeRows (Icc t₁ B.τ) gE (i + 1) (1 + 2 * Mβ)
      (fun j m t ↦ (1 * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * max 0 (E t)))) *
        (c * Real.log p.N ^ c * Q) ^ m *
        (Layer.rowG c j * Rg ^ j)) := by rw [hRg, ← hM]; exact hGEN0
  have hREF : Layer.NodeTimeRows (Icc t₁ B.τ) gE (i + 1) 1
      (fun j m t ↦ (1 * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * max 0 (ER t)))) * Λr ^ m *
        (Layer.rowG c j * Rg ^ j)) := by
    rw [hΛr, hRg]; exact hREF0
  simp only [hM]
  have hag0 : ∀ t, 0 ≤ 1 * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * max 0 (E t))) := fun t ↦ by
    positivity
  have hagR0 : ∀ t, 0 ≤ 1 * (|B.nu κ p.N * l| * (c * Real.log p.N ^ c * max 0 (ER t))) := fun t ↦ by
    positivity
  have hΛg1 : 1 ≤ c * Real.log p.N ^ c * Q := by nlinarith
  obtain ⟨-, -, -, h4, ⟨hwSsm, hwSr⟩, hf⟩ :=
    hE p hpβ hNE R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp hK _ hgE l hl k
    _ _ (c * Real.log p.N ^ c * Q) Λr Rg hag0 hagR0 hΛg1 hΛr1 hRg0 (by rw [hRg]) hGEN hREF _
    (((c * Real.log p.N ^ c) * (432 * c ^ 18 * 4 ^ (1 + 2 * 0) * (2 * (p.gauge Cg ^ 2) * K'.P))) *
      (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * 0) * 1))
    _ rfl (by rw [hΛr]) rfl _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl _ rfl
  have hΛc0 :
      0 ≤
      ((c * Real.log p.N ^ c * Q) *
        (432 * c ^ 18 * 4 ^ (1 + 2 * Mβ) * (2 * (p.gauge Cg ^ 2) * K'.P)) *
      (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * Mβ) * 1)) := by positivity
  have hΛcb :
      ((c * Real.log p.N ^ c * Q) *
        (432 * c ^ 18 * 4 ^ (1 + 2 * Mβ) * (2 * (p.gauge Cg ^ 2) * K'.P)) *
      (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (1 + 2 * Mβ) * 1)) ≤
        CΛ * Real.log p.N ^ (c + 3 * Cg) * Q := by
    rw [hCΛ]; exact timeRows_nodeColumn_ring_s_asm_3_aux_LamcBoundQ g c Cg hc2 Mβ p hlog K'.P Q
        hPg (by linarith)
  have hwC := Layer.nodeRows_congr (g := fun s x ↦ wCRing g (B.xc s) p.N l (R.X s) (gE s) Mβ x k)
    (Layer.nodeRows_add ht₁τ hf h4) one_pos (fun s _ x _ ↦ by
      simp only [wCRing, vCRing, PiLp.add_apply])
  obtain ⟨hwCsm, hwCr⟩ := timeRows_nodeColumn_ring_s_asm_3_aux_readNode hwC
  refine ⟨hwSsm, hwCsm, fun a ha t ht ↦ ?_⟩
  have ha1 : a ≤ i + 1 := ha
  have hξ := (hH.stretch t (hJsub ht)).1
  obtain ⟨hΘhalf, hΘb, hΘΛ⟩ :=
    hΘ p hpβ hNΘ hlog R l hl Q hQ1 hQN _ hΛc0 hΛcb _ _ _ _ rfl rfl rfl rfl t hξ
  have hlg3 : Real.log p.N ^ (2 * (c + 3 * Cg)) ≤ Real.log p.N ^ (3 * (c + 3 * Cg)) :=
    Real.rpow_le_rpow_of_exponent_le hlog (by nlinarith)
  have hup : CΘ * Real.log p.N ^ (2 * (c + 3 * Cg)) * Q * p.N⁻¹ * (l : ℝ)⁻¹ ≤
      CΘ * Real.log p.N ^ (3 * (c + 3 * Cg)) * Q * p.N⁻¹ * (l : ℝ)⁻¹ := by
    have : 0 ≤ Q * p.N⁻¹ * (l : ℝ)⁻¹ := by positivity
    calc CΘ * Real.log p.N ^ (2 * (c + 3 * Cg)) * Q * p.N⁻¹ * (l : ℝ)⁻¹
        = CΘ * Real.log p.N ^ (2 * (c + 3 * Cg)) * (Q * p.N⁻¹ * (l : ℝ)⁻¹) := by ring
      _ ≤ CΘ * Real.log p.N ^ (3 * (c + 3 * Cg)) * (Q * p.N⁻¹ * (l : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlg3 hCΘ0) this
      _ = _ := by ring
  have hΘb' := hΘb.trans hup
  have hup2 : CΘ * Real.log p.N ^ (3 * (c + 3 * Cg)) ≤ CΘ * Real.log p.N ^ (3 * (c + 3 * Cg)) * Q :=
    le_mul_of_one_le_right
      (by have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Real.log p.N)
           (3 * (c + 3 * Cg)); positivity) hQ1
  have hΘΛ' := hΘΛ.trans hup2
  obtain ⟨hfe, hff, hfg⟩ :=
    timeRows_nodeColumn_ring_s_unq_4_aux_wPkgFold g p K' Cg c hCg hc2 hlog hPg R Mβ l hl 1 Q
        zero_le_one hQ1
    E ER _ _ (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bbar * B.sigma κ)) rfl rfl
    _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl _ a t hξ (hE0 t ht) (hER0 t ht) hΘhalf
        (by positivity)
    CΘ (3 * (c + 3 * Cg)) hCΘ0 (by positivity) hΘb' hΘΛ'
  have hrowG : Layer.rowG c a ≤ cpow := by
    rw [hcpow]; unfold Layer.rowG; exact pow_le_pow_right₀ (by linarith)
        (Nat.pow_le_pow_left (by omega) 2)
  have hrowG0 : 0 ≤ Layer.rowG c a := by unfold Layer.rowG; positivity
  have hRcPow : (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bbar * B.sigma κ)) ^ a ≤
      κpow * (L + bbar * B.sigma κ) ^ a := by
    rw [hκpow]; exact timeRows_nodeColumn_ring_s_unq_4_aux_RcPow g c L (bbar * B.sigma κ) _ hc0 hLb
        rfl m0β a (ha1.trans hi1)
  have hRc0 : 0 ≤ (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bbar * B.sigma κ)) := by
    positivity
  have hcpow0 : 0 ≤ cpow := by rw [hcpow]; positivity
  have hκpow0 : 0 ≤ κpow := by rw [hκpow]; positivity
  have hCf0 : 0 ≤ Cf := by rw [hCf]; exact le_trans (by positivity) (le_max_right _ _)
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlinv : (l : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl1
  have henv1t := henvW 1 t ht
  have hEβ : 0 ≤ envScale p R 1 t * p.N ^ p.β := mul_nonneg henv1t (Real.rpow_nonneg hNpos.le _)
  have hKw1 : Cf * cpow * κpow * 2 ≤ Cw := by
    rw [hCw]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hKw2 : 2 * Cf * cpow * κpow * 2 ≤ Cw := by
    rw [hCw]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have heCw : Cf ≤ Cw := by rw [hCw]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  rw [← hCf] at hfe hff hfg
  refine ⟨timeRows_nodeColumn_ring_s_asm_3_aux_wSCarith Cf Cf Cw cpow κpow (Real.log p.N)
      (B.nu κ p.N) (E t) Q (ER t)
      (envScale p R 1 t) (p.N ^ p.β) p.N (Layer.rowG c a) _ (L + bbar * B.sigma κ)
        ((l : ℝ)⁻¹) _ a hCf0
        hKw1 heCw hlog hEβ hNpos hLb
      hcpow0 hrowG0 hrowG (pow_nonneg hRc0 a) hRcPow (by positivity) hlinv (hEQ t ht)
        ((hwSr a ha1 t ht).trans hfe),
    timeRows_nodeColumn_ring_s_asm_3_aux_wSCarith (2 * Cf) Cf Cw cpow κpow (Real.log p.N)
      (B.nu κ p.N) (E t) Q (ER t)
      (envScale p R 1 t) (p.N ^ p.β) p.N (Layer.rowG c a) _ (L + bbar * B.sigma κ) ((l : ℝ)⁻¹) _ a
        (by positivity) hKw2 heCw hlog
      hEβ hNpos hLb hcpow0 hrowG0 hrowG (pow_nonneg hRc0 a) hRcPow (by positivity)
        hlinv (hEQ t ht) ?_⟩
  refine (hwCr a ha1 t ht).trans ((add_le_add hff hfg).trans (le_of_eq ?_))
  ring

/-- The closed bound for the vorticity envelopes of piece `n`, under explicit hypotheses. -/
theorem timeRows_nodeColumn_ring_s_asm_3_aux_wSCclosed' (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Cw : ℝ, 1 ≤ Cw ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ (q k : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ wSRing g (B.xc s) p.N l (R.X s)
          ((piece Pr p R Nprev n).om.g l q s) p.M 0 k) (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ wCRing g (B.xc s) p.N l (R.X s)
          ((piece Pr p R Nprev n).om.g l q s) p.M 0 k) (Icc t₁ B.τ) ∧
        ∀ a ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦
              wSRing g (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev n).om.g l q s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cw * Real.log p.N ^ Cw * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) * p.N ^ p.β / p.N ^ 2 ∧
          |iteratedDerivWithin a (fun s ↦
              wCRing g (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev n).om.g l q s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cw * Real.log p.N ^ Cw * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) * p.N ^ p.β / p.N ^ 2 := by
  classical
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβr : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨1, le_rfl, 0, ?_⟩
    intro p hpβ; intros
    exact absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβr
  obtain ⟨c₀, _, hPkg⟩ := timeRows_nodeColumn_ring_s_asm_3_aux_wSCclosedPkg g Pr β Cg hCg
  obtain ⟨c₅, hc₅, N₅, -, hnp⟩ := nodeRows_piece_ring g Pr β Cg hCg
  set c : ℝ := max c₀ c₅
  have hc5c : c₅ ≤ c := le_max_right _ _
  obtain ⟨Cw, hCw1, NthrP, hP⟩ := hPkg c (le_max_left _ _)
  refine ⟨Cw, hCw1, max NthrP N₅, ?_⟩
  intro p hpβ hN κ B R K' Nprev hH hA i L hbg hi hNL t₁ bbar ht₁ ht₁τ hamp n hn hnM l hl q k
  have hNP : NthrP ≤ p.N := (le_max_left _ _).trans hN
  have hN5 : N₅ ≤ p.N := (le_max_right _ _).trans hN
  have hM : p.M = Mβ := by rw [hMβ, Layer.LayerParams.M, hpβ]
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hPL : K'.P ≤ L := hbg.planar.P_le
  have hP1 : 1 ≤ K'.P := K'.P_one
  have htIn : B.tIn ≤ t₁ :=
    le_trans (le_add_of_nonneg_right (inv_nonneg.2 (by linarith [hG.Nprev.1]))) ht₁
  have hJsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc htIn le_rfl
  have hbbar : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hLb : 0 ≤ L + bbar * B.sigma κ := by have := hP1.trans hPL; positivity
  have hlam1 : 1 ≤ Layer.lamPow p 1 := by
    unfold Layer.lamPow; exact Real.one_le_rpow hN1' (by have := p.β_pos; positivity)
  have hlamN : Layer.lamPow p 1 ≤ p.N ^ (2 * p.β) := by unfold Layer.lamPow; norm_num
  have henvW : ∀ (n' : ℕ), ∀ t ∈ Icc t₁ B.τ, 0 ≤ envScale p R n' t := by
    intro n' t ht
    have h1 : 0 ≤ R.growth t := (hA t (hJsub ht)).1
    have h2 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    unfold envScale
    exact mul_nonneg (mul_nonneg h1 h2) (Real.rpow_nonneg hNpos.le _)
  have hG1 : ∀ t ∈ Icc t₁ B.τ, 0 ≤ R.growth t * p.thetaSeed := fun t ht ↦ by
    have := henvW 1 t ht; unfold envScale at this; simpa using this
  have hgE : ∀ t ∈ Icc t₁ B.τ, ContDiff ℝ ∞ ((piece Pr p R Nprev n).om.g l q t) := fun t ht ↦
    ((shearDecomp_node_rows_ring_s_pot_3_aux_bridgeXi Pr β Cg p hpβ R K'
      Nprev hH t (hJsub ht)).2.2.2.2.2.2 n hn l q).1
  have hK : 1 + 2 * Mβ ≤ 2 * p.M + 3 := by rw [hM]; omega
  have hbud : ∀ mt ≤ 2 * p.M + 3, mt ≤ 2 * p.M + 3 + (p.M - n) * (2 * p.M + 2) :=
    fun mt h ↦ h.trans (Nat.le_add_right _ _)
  have hpr := hnp p hpβ hN5 R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp n hn hnM l q
  have happ := hP p hpβ hNP R K' Nprev hH hA i L hbg hi hNL t₁ bbar ht₁ ht₁τ hamp _ hgE l hl k
  by_cases hn1 : n = 1
  · subst hn1
    have hcr := (hpr (1 + 2 * Mβ) (hbud _ hK)).1.2
    have hflat0 := timeRows_nodeColumn_ring_s_asm_3_aux_pass1Rows Pr p R Nprev (fun j m t ht ↦ by
        have := henvW 1 t ht; have : (0 : ℝ) ≤ c₅ := by linarith
        have : 0 ≤ Real.log p.N ^ c₅ := Real.rpow_nonneg (by linarith) _
        have : 0 ≤ Layer.lamPow p 1 := zero_le_one.trans hlam1
        unfold Layer.rowG; positivity) l q hcr
    obtain ⟨hGEN, hREF⟩ := timeRows_nodeColumn_ring_s_asm_3_aux_wSCpkgMain p R l i Mβ c₅ c L bbar
        hc₅ hc5c hlog hLb _ hflat0
    rw [← hM] at hGEN
    exact happ (fun t ↦ envScale p R 1 t) (fun t ↦ envScale p R 1 t) 1 (henvW 1) (henvW 1) le_rfl
      (Real.one_le_rpow hN1' (by have := p.β_pos; positivity))
      (fun t ht ↦ by
        obtain ⟨-, h2, -⟩ := timeRows_nodeColumn_ring_s_asm_3_aux_envLe p R hN1' t
            (hG1 t ht) 1 le_rfl
        linarith) hGEN hREF
  · have hn2 : 2 ≤ n := by omega
    have hRef0 := ((hpr 1 (hbud 1 (by omega))).2 hn2).2
    rw [min_self] at hRef0
    obtain ⟨hGEN, hREF⟩ := timeRows_nodeColumn_ring_s_asm_3_aux_wSCpkgPass p R n l i Mβ c₅ c L bbar
        hc₅ hc5c hlog hNpos hLb henvW _
      ((hpr (1 + 2 * Mβ) (hbud _ hK)).1.2) hRef0
    rw [← hM] at hGEN
    exact happ (fun t ↦ envScale p R n t) (fun t ↦ envScale p R (n - 1) t)
        (Layer.lamPow p 1) (henvW n)
        (henvW (n - 1)) hlam1 hlamN
      (fun t ht ↦ by
        obtain ⟨-, -, h3⟩ := timeRows_nodeColumn_ring_s_asm_3_aux_envLe p R hN1' t (hG1 t ht) n hn
        obtain ⟨h1', h2', -⟩ := timeRows_nodeColumn_ring_s_asm_3_aux_envLe p R hN1' t (hG1 t ht)
            (n - 1) (by omega)
        have := h3 hn2
        linarith) hGEN hREF

/-- Past a threshold in `N`, the beyond-frozen velocity coefficients of every piece at the node have
`a`-th time derivatives at most `|ν| Cw (log N) ^ Cw (L + b σ) ^ a envScale 1 N ^ β / N²`. -/
theorem timeRows_nodeColumn_ring_s_asm_3_aux_wSCclosed (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Cw : ℝ, 1 ≤ Cw ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ (q k : Fin 2),
        ContDiffOn ℝ ∞ (fun s ↦ wSRing g (B.xc s) p.N l (R.X s)
          ((piece Pr p R Nprev n).om.g l q s) p.M 0 k) (Icc t₁ B.τ) ∧
        ContDiffOn ℝ ∞ (fun s ↦ wCRing g (B.xc s) p.N l (R.X s)
          ((piece Pr p R Nprev n).om.g l q s) p.M 0 k) (Icc t₁ B.τ) ∧
        ∀ a ≤ i, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin a (fun s ↦
              wSRing g (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev n).om.g l q s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cw * Real.log p.N ^ Cw * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) * p.N ^ p.β / p.N ^ 2 ∧
          |iteratedDerivWithin a (fun s ↦
              wCRing g (B.xc s) p.N l (R.X s) ((piece Pr p R Nprev n).om.g l q s) p.M 0 k)
              (Icc t₁ B.τ) t| ≤
              |B.nu κ p.N| * (Cw * Real.log p.N ^ Cw * (L + bbar * B.sigma κ) ^
                  a * envScale p R 1 t) * p.N ^ p.β / p.N ^ 2 := by
  obtain ⟨Cw, hCw, Nthr, h⟩ := timeRows_nodeColumn_ring_s_asm_3_aux_wSCclosed' g Pr β Cg hCg
  refine ⟨Cw, hCw, Nthr, ?_⟩
  intro p hpβ hN κ B R K Nprev hH hA i L hbg hi hNL t₁ bbar ht₁ ht₁τ hamp n hn hnM l hl q k
  obtain ⟨h1, h2, h3⟩ := h p hpβ hN R K Nprev hH hA i L hbg hi hNL t₁ bbar ht₁ ht₁τ hamp n
      hn hnM l hl q k
  exact ⟨h1, h2, fun a ha t ht ↦ h3 a (Nat.le_succ_of_le ha) t ht⟩

end Layer
end Ring
end EulerBlowup
