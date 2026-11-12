/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Kit.ParamLinearOp

public import BoussinesqBlowup.Original.Layer.TimeRates.Pieces.Fields.Packets

/-!
# Time rates of the layer's fields

Bounds the time derivatives of the temperature and vorticity of the layer in every `C^k` norm
(`time_rates_fields`). The rows of the real packets of the pieces, the rows of finite sums of
jointly smooth fields (`time_rates_fields_aux_sumRows`) and those of the correction term `(-∫ W) χ`
of the vorticity are combined with the coefficient and amplitude rows of the pieces. The time rows
of the real packets, `timeRows_realPacket`, are in
`BoussinesqBlowup.Layer.TimeRates.Pieces.Fields.Packets`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

/-- The background time data are monotone: data of order `j` with rate `L` are data of every lower
order `j'` with every larger rate `L'`. -/
private theorem time_rates_fields_aux_bgMono {κ : ℝ} {p : LayerParams}
    {B : Background} {K : S4Const}
    {j j' : ℕ} {L L' : ℝ}
    (h : BgTimeData κ p B K j L) (hj : j' ≤ j) (hL : L ≤ L') : BgTimeData κ p B K j' L' := by
  have hL1 : 1 ≤ L := K.P_one.trans h.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hpow : ∀ n : ℕ, L ^ n ≤ L' ^ n := fun n ↦ pow_le_pow_left₀ hL0 hL n
  refine ⟨h.P_le.trans hL, h.P2_le.trans hL, ?_, ?_, ?_, ?_, ?_, ?_, h.smoothD, ?_,
      ?_, h.smoothG, ?_, ?_⟩
  · intro i hi t ht c k hk
    exact (h.dtU i (hi.trans hj) t ht c k hk).trans (ENNReal.ofReal_le_ofReal (hpow _))
  · intro i hi t ht k hk
    exact (h.dtTh i (hi.trans hj) t ht k hk).trans (ENNReal.ofReal_le_ofReal (hpow _))
  · intro i hi t ht c k hk
    exact (h.dtU' i (hi.trans hj) t ht c k hk).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hpow _) (pow_nonneg hP0 _)))
  · intro i hi t ht k hk
    exact (h.dtTh' i (hi.trans hj) t ht k hk).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hpow _) (pow_nonneg hP0 _)))
  · intro i hi t ht c k hk
    exact (h.dtUG i (hi.trans hj) t ht c k hk).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hpow _) (pow_nonneg hP0 _)))
  · intro i hi t ht k hk
    exact (h.dtThG i (hi.trans hj) t ht k hk).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hpow _) (pow_nonneg hP0 _)))
  · intro i hi t ht; exact (h.dtD i (hi.trans hj) t ht).trans (hpow _)
  · intro i hi t ht
    exact (h.dtD' i (hi.trans hj) t ht).trans (mul_le_mul_of_nonneg_left (hpow _) (by positivity))
  · intro i hi t ht; exact (h.dtG i (hi.trans hj) t ht).trans (hpow _)
  · intro i hi t ht
    exact (h.dtG' i (hi.trans hj) t ht).trans (mul_le_mul_of_nonneg_left (hpow _) (by positivity))

/-- A finite sum of jointly smooth fields is jointly smooth, and if each summand has `n` time
derivatives of `C^k` norm at most `A i n k t`, the sum has them at most `∑ A i n k t`. -/
theorem time_rates_fields_aux_sumRows {a b : ℝ} (hab : a < b) (s : Finset ℕ) (F : ℕ → ℝ → R2 → ℝ)
    (hF : ∀ i ∈ s, EnvSmooth (Icc a b) (F i)) (jm : ℕ) (A : ℕ → ℕ → ℕ → ℝ → ℝ)
    (hA : ∀ i n k t, 0 ≤ A i n k t)
    (hrows : ∀ i ∈ s, ∀ n ≤ jm, ∀ (k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ F i s' x) (Icc a b) t) ≤
        ENNReal.ofReal (A i n k t)) :
    EnvSmooth (Icc a b) (fun t x ↦ ∑ i ∈ s, F i t x) ∧
    ∀ n ≤ jm, ∀ (k : ℕ), ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ ∑ i ∈ s, F i s' x) (Icc a b) t) ≤
        ENNReal.ofReal (∑ i ∈ s, A i n k t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_empty]; exact contDiffOn_const
    · intro n _ k t _
      simp only [Finset.sum_empty]
      exact timeRows_neg_Ppos_aux_zero (Icc a b) n k t 0
  | insert i s hi ih =>
    obtain ⟨hsm, hr⟩ := ih (fun i' hi' ↦ hF i' (Finset.mem_insert_of_mem hi'))
      (fun i' hi' ↦ hrows i' (Finset.mem_insert_of_mem hi'))
    have hFi := hF i (Finset.mem_insert_self i s)
    have h2 := timeRows_add_aux_sum2 hab (F i) (fun t x ↦ ∑ i' ∈ s, F i' t x) hFi hsm jm (A i)
      (fun n k t ↦ ∑ i' ∈ s, A i' n k t) (hA i) (fun n k t ↦
        Finset.sum_nonneg fun i' _ ↦ hA i' n k t)
      (hrows i (Finset.mem_insert_self i s)) hr
    refine ⟨?_, ?_⟩
    · have := h2.1; simp only [Finset.sum_insert hi]; exact this
    · intro n hn k t ht
      simp only [Finset.sum_insert hi]
      exact h2.2 n hn k t ht

/-- The realised temperature and vorticity of a presentation are jointly smooth in time and space
when the phase and all coefficients are. -/
theorem time_rates_fields_aux_realSmooth {a b : ℝ} (X : ℝ → R2 → ℝ) (hX : EnvSmooth (Icc a b) X)
    (N : ℝ) (P : Pres2)
    (hP : ∀ (l : ℕ) (q : Fin 2), EnvSmooth (Icc a b) (P.th.g l q) ∧
      EnvSmooth (Icc a b) (P.om.g l q)) :
    EnvSmooth (Icc a b) (fun s x ↦ Pres2.realTh X N P s x) ∧
    EnvSmooth (Icc a b) (fun s x ↦ Pres2.realOm X N P s x) := by
  have hph : ∀ (l : ℕ) (q : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Pres2.phase X N l q z.1 z.2) (Icc a b ×ˢ univ) := by
    intro l q
    unfold Pres2.phase
    exact (contDiffOn_const.mul hX).add contDiffOn_const
  refine ⟨?_, ?_⟩
  · unfold EnvSmooth Pres2.realTh
    refine ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun q _ ↦ ?_
    exact (hP l q).1.mul (Real.contDiff_sin.comp_contDiffOn (hph l q))
  · unfold EnvSmooth Pres2.realOm
    refine ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun q _ ↦ ?_
    exact (hP l q).2.mul (Real.contDiff_cos.comp_contDiffOn (hph l q))

/-- The `C^k` norm of `d χ` is at most `|d|` times that of `χ`, for a smooth bump `χ` with compact
support. -/
private theorem time_rates_fields_aux_smulBump (χ : R2 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (k : ℕ) (d : ℝ) :
    Analysis.cnorm k (fun x ↦ d * χ x) ≤ ENNReal.ofReal (|d| * (Analysis.cnorm k χ).toReal) := by
  have hfin : Analysis.cnorm k χ ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hχ.of_le (by exact_mod_cast le_top)) hχc).ne
  have hK0 : 0 ≤ (Analysis.cnorm k χ).toReal := ENNReal.toReal_nonneg
  have hK : Analysis.cnorm k χ ≤ ENNReal.ofReal (Analysis.cnorm k χ).toReal := by
    rw [ENNReal.ofReal_toReal hfin]
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  rw [Analysis.iterPartial_const_mul d χ w, abs_mul]
  exact mul_le_mul_of_nonneg_left
      (Analysis.abs_iterPartial_le_of_cnorm_le hK0 hK w hw x) (abs_nonneg d)

/-- Time rows of the correction term `(-∫ W) χ` of the vorticity, for a jointly smooth `W` that
vanishes outside the unit ball and a smooth bump `χ`. The term is jointly smooth, and when the
`n`-th time derivative of `W` is at most `A` in sup norm at time `t`, that of the term has `C^k`
norm at most `|B_2| A ‖χ‖_(C^k)`, where `|B_2|` is the area of the disc of radius 2. -/
private theorem time_rates_fields_aux_corr {a b : ℝ} (hab : a < b) (W : ℝ → R2 → ℝ)
    (hW : EnvSmooth (Icc a b) W)
    (hsupp : ∀ s ∈ Icc a b, ∀ x : R2, (1 : ℝ) ≤ ‖x‖ → W s x = 0) (χ : R2 → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) :
    EnvSmooth (Icc a b) (fun s x ↦ (-∫ y, W s y) * χ x) ∧
    ∀ (n k : ℕ), ∀ t ∈ Icc a b, ∀ (A : ℝ), 0 ≤ A →
      Analysis.cnorm 0 (fun x ↦ iteratedDerivWithin n (fun s ↦ W s x) (Icc a b) t) ≤
        ENNReal.ofReal A →
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦ (-∫ y, W s y) * χ x) (Icc a b) t) ≤
        ENNReal.ofReal ((volume (Metric.closedBall (0 : R2) 2)).toReal * A *
          (Analysis.cnorm k χ).toReal) := by
  obtain ⟨hIs, hId⟩ := Kit.integral_iteratedDerivWithin_comm a b 1 hab W hW hsupp
  refine ⟨?_, ?_⟩
  · unfold EnvSmooth
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ -∫ y, W z.1 y) (Icc a b ×ˢ univ) :=
      (hIs.comp contDiffOn_fst (fun z hz ↦ (mem_prod.1 hz).1)).neg
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ χ z.2) (Icc a b ×ˢ univ) :=
      hχ.comp_contDiffOn contDiffOn_snd
    exact h1.mul h2
  · intro n k t ht A hA hrow
    have hfun : (fun x ↦ iteratedDerivWithin n (fun s ↦ (-∫ y, W s y) * χ x) (Icc a b) t) =
        fun x ↦ (-(∫ y, iteratedDerivWithin n (fun s ↦ W s y) (Icc a b) t)) * χ x := by
      funext x
      have e1 : (fun s ↦ (-∫ y, W s y) * χ x) = fun s ↦ χ x * (-∫ y, W s y) := by funext s; ring
      rw [e1, iteratedDerivWithin_const_mul_field, iteratedDerivWithin_fun_neg, hId n t ht]
      ring
    rw [hfun]
    refine (time_rates_fields_aux_smulBump χ hχ hχc k _).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    rw [abs_neg]
    have hvan : ∀ y : R2, (1 : ℝ) ≤ ‖y‖ →
        iteratedDerivWithin n (fun s ↦ W s y) (Icc a b) t = 0 := by
      intro y hy
      have heq : (fun s ↦ W s y) =ᶠ[nhdsWithin t (Icc a b)] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hsupp s hs y hy
      rw [heq.iteratedDerivWithin_eq (hsupp t ht y hy), iteratedDerivWithin_const]
      split_ifs <;> rfl
    have hint := Kit.integral_iteratedDerivWithin_comm_aux_int 1 (fun y ↦
        iteratedDerivWithin n (fun s ↦ W s y) (Icc a b) t) hvan 0
    have hvol : volume (Metric.closedBall (0 : R2) 2) ≠ ⊤ :=
      (isCompact_closedBall _ _).measure_lt_top.ne
    have h12 : (|(1 : ℝ)| + 1) = 2 := by norm_num
    rw [h12] at hint
    have hc0 : Analysis.cnorm 0 (fun _ : R2 ↦
        ∫ y, iteratedDerivWithin n (fun s ↦ W s y) (Icc a b) t) ≤
        ENNReal.ofReal ((volume (Metric.closedBall (0 : R2) 2)).toReal * A) := by
      refine hint.trans ?_
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hvol]
      exact mul_le_mul' le_rfl hrow
    have := Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) hc0 [] le_rfl 0
    simpa [iteratedPartialDeriv_word] using this

/-- Graded cnorm bounds on a packet pair `P` from envelope time bounds whose constants `Cp` are
capped by `H`. -/
theorem time_rates_fields_aux_graded (p : LayerParams) {a b : ℝ} (P : Pres2) (env : ℝ → ℝ) (ν : ℝ)
    (Cp : ℕ → ℝ) (hCp0 : ∀ n, 0 ≤ Cp n) (Rr : ℝ) (jtop kmax : ℕ) (H : ℝ)
    (hH : ∀ n ≤ jtop + kmax, Cp n ≤ H) (hH0 : 0 ≤ H) (hlog : 1 ≤ Real.log p.N) (hN : 0 < p.N)
    (hRr : 0 ≤ Rr) (henv : ∀ t ∈ Icc a b, 0 ≤ env t) (hLi : P.om.L ≤ 2 ^ p.M) (hν : 0 ≤ ν)
    (h : ∀ j' ≤ jtop, ∀ k ≤ kmax, ∀ t ∈ Icc a b, ∀ (l : ℕ) (q : Fin 2),
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦ P.th.g l q s x) (Icc a b) t) ≤
        ENNReal.ofReal (Cp (j' + k) * Real.log p.N ^ Cp (j' + k) * Rr ^ j' *
          env t * lamPow p (k + j')) ∧
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦ P.om.g l q s x) (Icc a b) t) ≤
        ENNReal.ofReal (ν * l * (Cp (j' + k) * Real.log p.N ^ Cp (j' + k) * Rr ^ j' *
          env t * lamPow p (k + j')))) :
    ∀ j' ≤ jtop, ∀ m ≤ kmax, ∀ t ∈ Icc a b, ∀ (l : ℕ) (q : Fin 2),
      (l ≤ P.th.L →
        Analysis.cnorm m (fun x ↦ iteratedDerivWithin j' (fun s ↦ P.th.g l q s x) (Icc a b) t) ≤
          ENNReal.ofReal (H * Real.log p.N ^ H * Rr ^ j' * max (env t) 0 * p.N ^ (2 * p.β * j') *
            (p.N ^ (2 * p.β)) ^ m)) ∧
      (l ≤ P.om.L →
        Analysis.cnorm m (fun x ↦ iteratedDerivWithin j' (fun s ↦ P.om.g l q s x) (Icc a b) t) ≤
          ENNReal.ofReal (ν * 2 ^ p.M * (H * Real.log p.N ^ H * Rr ^ j' * max (env t) 0 *
            p.N ^ (2 * p.β * j')) * (p.N ^ (2 * p.β)) ^ m)) := by
  intro j' hj' m hm t ht l q
  obtain ⟨hθ, hω⟩ := h j' hj' m hm t ht l q
  have hCp : Cp (j' + m) ≤ H := hH _ (by omega)
  have h1 : Cp (j' + m) * Real.log p.N ^ Cp (j' + m) ≤ H * Real.log p.N ^ H :=
    mul_le_mul hCp (Real.rpow_le_rpow_of_exponent_le hlog hCp) (by positivity) hH0
  have hlam : lamPow p (m + j') = p.N ^ (2 * p.β * (j' : ℝ)) * (p.N ^ (2 * p.β)) ^ m := by
    unfold lamPow
    rw [Nat.cast_add, mul_add, Real.rpow_add hN, Real.rpow_mul_natCast hN.le, mul_comm]
  have hE := henv t ht
  set E := env t
  have hEm : E ≤ max E 0 := le_max_left _ _
  have hrest : 0 ≤ Rr ^ j' * E * (p.N ^ (2 * p.β * (j' : ℝ)) * (p.N ^ (2 * p.β)) ^ m) :=
    mul_nonneg (mul_nonneg (pow_nonneg hRr _) hE) (by positivity)
  have key : Cp (j' + m) * Real.log p.N ^ Cp (j' + m) * Rr ^ j' * E * lamPow p (m + j') ≤
      H * Real.log p.N ^ H * Rr ^ j' * max E 0 * p.N ^ (2 * p.β * (j' : ℝ)) *
        (p.N ^ (2 * p.β)) ^ m := by
    cas
  refine ⟨fun _ ↦ hθ.trans (ENNReal.ofReal_le_ofReal key), fun hl ↦
      hω.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hl' : (l : ℝ) ≤ 2 ^ p.M := by exact_mod_cast hl.trans hLi
  have h0 : 0 ≤ Cp (j' + m) * Real.log p.N ^ Cp (j' + m) * Rr ^ j' * E * lamPow p (m + j') := by
    have : 0 ≤ lamPow p (m + j') := by unfold lamPow; positivity
    exact mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (hCp0 _) (by positivity)) (pow_nonneg hRr _)) hE) this
  calc ν * l * (Cp (j' + m) * Real.log p.N ^ Cp (j' + m) * Rr ^ j' * E * lamPow p (m + j'))
      ≤ ν * 2 ^ p.M *
          (H * Real.log p.N ^ H * Rr ^ j' * max E 0 * p.N ^ (2 * p.β * (j' : ℝ)) *
            (p.N ^ (2 * p.β)) ^ m) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hl' hν) key h0 (by positivity)
    _ = ν * 2 ^ p.M * (H * Real.log p.N ^ H * Rr ^ j' * max E 0 *
          p.N ^ (2 * p.β * (j' : ℝ))) * (p.N ^ (2 * p.β)) ^ m := by ring

/-- The arithmetic that turns the bound of `timeRows_realPacket` for one piece, with the coefficient
rows of `timeRows_pieces` and the amplitude rows inserted, into the final shape
`const (log N)^const Θ L^j' N^(j' + m)` of `time_rates_fields`, for `j' + m ≤ n`. Here `Λ` stands
for `log N`, so the powers of `Λ` are the polylogarithmic factors. -/
theorem time_rates_fields_aux_arith (N β Λ G L P γ cM Cb H₀ H C5m C5n LP Rr E Θ cg : ℝ) (j' m n : ℕ)
    (hN : 1 ≤ N) (hβ0 : 0 < β) (hβ : β ≤ 1 / 4) (hΛ : 1 ≤ Λ) (hG : 1 ≤ G) (hcg : 0 ≤ cg)
    (hGcg : G ≤ Λ ^ cg)
    (hL : 1 ≤ L) (hP : 0 ≤ P) (hPG : P ≤ G) (hγ0 : 0 ≤ γ) (hγG : γ ≤ G)
    (hLP0 : 0 ≤ LP) (hLP : LP + 1 ≤ cM) (hCb : 1 ≤ Cb) (hH₀ : 1 ≤ H₀) (hHle : H₀ ≤ H)
    (hC5 : 1 ≤ C5m) (hC5le : C5m ≤ C5n)
    (hRr0 : 0 ≤ Rr) (hRr : Rr ≤ L * (2 * Cb * Λ ^ Cb * G)) (hE0 : 0 ≤ E) (hE : E ≤ 2 * Θ)
    (hjn : j' + m ≤ n) :
    C5m * (LP + 1) * (N * (LP + 1) * (G ^ 2 + 1)) ^ m *
        ∑ a ∈ Finset.range (j' + 1),
          (N ^ (1 - 2 * β) * (LP + 1) * γ * (G ^ 2 + 1) * (L + P ^ 2)) ^ a *
          (H₀ * Λ ^ H₀ * Rr ^ (j' - a) * E * N ^ (2 * β * ((j' - a : ℕ) : ℝ))) ≤
      2 * cM * ((2 * cM) ^ n * ((n : ℝ) + 1) * C5n * H * (8 * cM * Cb) ^ n) *
        Λ ^ (H + (Cb + 5 * cg) * (n : ℝ)) * Θ * L ^ j' * N ^ (((j' + m : ℕ) : ℝ)) := by
  have hcM : 1 ≤ cM := by linarith
  have hN0 : 0 < N := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hcM0 : 0 ≤ cM := by linarith
  have hCb0 : 0 ≤ Cb := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hC5n0 : 0 ≤ C5n := by linarith
  have hHΛ : H₀ * Λ ^ H₀ ≤ H * Λ ^ H :=
    mul_le_mul hHle (Real.rpow_le_rpow_of_exponent_le hΛ hHle) (by positivity) hH0
  have hΘ0 : 0 ≤ Θ := by linarith
  have hΛCb : 1 ≤ Λ ^ Cb := Real.one_le_rpow hΛ hCb0
  have hj'n : j' ≤ n := by omega
  have hmn : m ≤ n := by omega
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 8 * cM * Cb * Λ ^ Cb * G ^ 5 := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hCbΛ : 1 ≤ Cb * Λ ^ Cb := one_le_mul_of_one_le_of_one_le hCb hΛCb
  have hW1 : 4 * cM * G ^ 5 ≤ W := by
    have hx : 0 ≤ cM * G ^ 5 := by positivity
    have f := mul_le_mul_of_nonneg_left hCbΛ hx
    rw [hW]; linarith
  have hW2 : 2 * Cb * Λ ^ Cb * G ≤ W := by
    have hG15 : G ≤ G ^ 5 := by
      calc G = G ^ 1 := (pow_one G).symm
        _ ≤ G ^ 5 := pow_le_pow_right₀ hG (by norm_num)
    have hy : 0 ≤ Cb * Λ ^ Cb := by positivity
    have f1 : Cb * Λ ^ Cb * G ≤ Cb * Λ ^ Cb * G ^ 5 := mul_le_mul_of_nonneg_left hG15 hy
    have hz : 0 ≤ Cb * Λ ^ Cb * G ^ 5 := by positivity
    have f2 : Cb * Λ ^ Cb * G ^ 5 ≤ cM * (Cb * Λ ^ Cb * G ^ 5) := le_mul_of_one_le_left hz hcM
    rw [hW]; linarith
  have hG21 : (1 : ℝ) ≤ G ^ 2 := one_le_pow₀ hG
  have hG2 : G ^ 2 + 1 ≤ 2 * G ^ 2 := by linarith
  have hS : N * (LP + 1) * (G ^ 2 + 1) ≤ N * ((2 * cM) * G ^ 2) := by
    have : (LP + 1) * (G ^ 2 + 1) ≤ cM * (2 * G ^ 2) := mul_le_mul hLP hG2 (by positivity) hcM0
    calc N * (LP + 1) * (G ^ 2 + 1) = N * ((LP + 1) * (G ^ 2 + 1)) := by ring
      _ ≤ N * (cM * (2 * G ^ 2)) := mul_le_mul_of_nonneg_left this hN0.le
      _ = N * ((2 * cM) * G ^ 2) := by ring
  have hSm : (N * (LP + 1) * (G ^ 2 + 1)) ^ m ≤ N ^ m * ((2 * cM) ^ m * G ^ (2 * m)) := by
    calc (N * (LP + 1) * (G ^ 2 + 1)) ^ m ≤ (N * ((2 * cM) * G ^ 2)) ^ m :=
          pow_le_pow_left₀ (by positivity) hS m
      _ = N ^ m * ((2 * cM) ^ m * G ^ (2 * m)) := by rw [mul_pow, mul_pow, ← pow_mul]
  have hT : N ^ (1 - 2 * β) * (LP + 1) * γ * (G ^ 2 + 1) * (L + P ^ 2) ≤
      N ^ (1 - 2 * β) * (L * W) := by
    have hLP2 : L + P ^ 2 ≤ 2 * L * G ^ 2 := by
      have hG21 : 1 ≤ G ^ 2 := one_le_pow₀ hG
      have h1 : P ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hP hPG 2
      have h2 : G ^ 2 ≤ L * G ^ 2 := le_mul_of_one_le_left (by positivity) hL
      have h3 : L ≤ L * G ^ 2 := le_mul_of_one_le_right hL0 hG21
      linarith
    have h1 : (LP + 1) * γ * (G ^ 2 + 1) * (L + P ^ 2) ≤ cM * G * (2 * G ^ 2) * (2 * L * G ^ 2) :=
      mul_le_mul (mul_le_mul (mul_le_mul hLP hγG hγ0 hcM0) hG2 (by positivity) (by positivity)) hLP2
        (by positivity) (by positivity)
    have h2 : cM * G * (2 * G ^ 2) * (2 * L * G ^ 2) = L * (4 * cM * G ^ 5) := by ring
    calc N ^ (1 - 2 * β) * (LP + 1) * γ * (G ^ 2 + 1) * (L + P ^ 2)
        = N ^ (1 - 2 * β) * ((LP + 1) * γ * (G ^ 2 + 1) * (L + P ^ 2)) := by ring
      _ ≤ N ^ (1 - 2 * β) * (L * (4 * cM * G ^ 5)) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hN0.le _)
      _ ≤ N ^ (1 - 2 * β) * (L * W) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW1 hL0) (Real.rpow_nonneg hN0.le _)
  have hR : Rr ≤ L * W := hRr.trans (mul_le_mul_of_nonneg_left hW2 hL0)
  have hterm : ∀ a ∈ Finset.range (j' + 1),
      (N ^ (1 - 2 * β) * (LP + 1) * γ * (G ^ 2 + 1) * (L + P ^ 2)) ^ a *
          (H₀ * Λ ^ H₀ * Rr ^ (j' - a) * E * N ^ (2 * β * ((j' - a : ℕ) : ℝ))) ≤
        2 * H * Λ ^ H * Θ * (L * W) ^ j' * N ^ (j' : ℝ) := by
    intro a ha
    have haj : a ≤ j' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hT0 : 0 ≤ N ^ (1 - 2 * β) * (LP + 1) * γ * (G ^ 2 + 1) * (L + P ^ 2) := by positivity
    have h1 : (N ^ (1 - 2 * β) * (LP + 1) * γ * (G ^ 2 + 1) * (L + P ^ 2)) ^ a ≤
        (N ^ (1 - 2 * β) * (L * W)) ^ a :=
      pow_le_pow_left₀ hT0 hT a
    have h2 : Rr ^ (j' - a) ≤ (L * W) ^ (j' - a) := pow_le_pow_left₀ hRr0 hR _
    have h3 : H₀ * Λ ^ H₀ * Rr ^ (j' - a) * E * N ^ (2 * β * ((j' - a : ℕ) : ℝ)) ≤
        H * Λ ^ H * (L * W) ^ (j' - a) * (2 * Θ) * N ^ (2 * β * ((j' - a : ℕ) : ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hN0.le _)
      exact mul_le_mul (mul_le_mul hHΛ h2 (by positivity) (by positivity)) hE hE0 (by positivity)
    have hexp : (N ^ (1 - 2 * β)) ^ a * N ^ (2 * β * ((j' - a : ℕ) : ℝ)) ≤ N ^ (j' : ℝ) := by
      rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_add hN0]
      apply Real.rpow_le_rpow_of_exponent_le hN
      have ha' : ((j' - a : ℕ) : ℝ) = (j' : ℝ) - (a : ℝ) := by rw [Nat.cast_sub haj]
      rw [ha']
      have haj' : (a : ℝ) ≤ (j' : ℝ) := by exact_mod_cast haj
      have hp : (a : ℝ) * (1 - 4 * β) ≤ (j' : ℝ) * (1 - 4 * β) :=
        mul_le_mul_of_nonneg_right haj' (by linarith)
      have hq : 0 ≤ β * (j' : ℝ) := mul_nonneg hβ0.le (Nat.cast_nonneg _)
      linarith
    calc (N ^ (1 - 2 * β) * (LP + 1) * γ * (G ^ 2 + 1) * (L + P ^ 2)) ^ a *
          (H₀ * Λ ^ H₀ * Rr ^ (j' - a) * E * N ^ (2 * β * ((j' - a : ℕ) : ℝ)))
        ≤ (N ^ (1 - 2 * β) * (L * W)) ^ a *
          (H * Λ ^ H * (L * W) ^ (j' - a) * (2 * Θ) * N ^ (2 * β * ((j' - a : ℕ) : ℝ))) :=
          mul_le_mul h1 h3 (by positivity) (by positivity)
      _ = 2 * H * Λ ^ H * Θ * ((L * W) ^ a * (L * W) ^ (j' - a)) *
          ((N ^ (1 - 2 * β)) ^ a * N ^ (2 * β * ((j' - a : ℕ) : ℝ))) := by rw [mul_pow]; ring
      _ = 2 * H * Λ ^ H * Θ * (L * W) ^ j' *
          ((N ^ (1 - 2 * β)) ^ a * N ^ (2 * β * ((j' - a : ℕ) : ℝ))) := by
          rw [← pow_add, Nat.add_sub_cancel' haj]
      _ ≤ 2 * H * Λ ^ H * Θ * (L * W) ^ j' * N ^ (j' : ℝ) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  have hsum : ∑ a ∈ Finset.range (j' + 1),
      (N ^ (1 - 2 * β) * (LP + 1) * γ * (G ^ 2 + 1) * (L + P ^ 2)) ^ a *
        (H₀ * Λ ^ H₀ * Rr ^ (j' - a) * E * N ^ (2 * β * ((j' - a : ℕ) : ℝ))) ≤
      ((n : ℝ) + 1) * (2 * H * Λ ^ H * Θ * (L * W) ^ j' * N ^ (j' : ℝ)) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : (j' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj'n
    push_cast; linarith
  have hWpow : W ^ j' * G ^ (2 * m) ≤ (8 * cM * Cb) ^ n * Λ ^ ((Cb + 5 * cg) * (n : ℝ)) := by
    have hW' : W = (8 * cM * Cb) * (Λ ^ Cb * G ^ 5) := by rw [hW]; ring
    rw [hW', mul_pow]
    have h81 : 1 ≤ 8 * cM * Cb := by have := one_le_mul_of_one_le_of_one_le hcM hCb; linarith
    have h1 : (8 * cM * Cb) ^ j' ≤ (8 * cM * Cb) ^ n := pow_le_pow_right₀ h81 hj'n
    have h2 : (Λ ^ Cb * G ^ 5) ^ j' * G ^ (2 * m) ≤ Λ ^ ((Cb + 5 * cg) * (n : ℝ)) := by
      rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
      have hΛG : G ^ (5 * j' + 2 * m) ≤ (Λ ^ cg) ^ (5 * j' + 2 * m) := pow_le_pow_left₀ hG0 hGcg _
      have h5n : 5 * j' + 2 * m ≤ 5 * n := by omega
      calc (Λ ^ Cb) ^ j' * G ^ (5 * j' + 2 * m) ≤ (Λ ^ Cb) ^ n * (Λ ^ cg) ^ (5 * n) := by
            apply mul_le_mul (pow_le_pow_right₀ hΛCb hj'n)
              (hΛG.trans (pow_le_pow_right₀ (Real.one_le_rpow hΛ hcg) h5n)) (by positivity)
                (by positivity)
        _ = Λ ^ ((Cb + 5 * cg) * (n : ℝ)) := by
            rw [← Real.rpow_mul_natCast hΛ0.le, ← Real.rpow_mul_natCast hΛ0.le, ← Real.rpow_add hΛ0]
            congr 1; push_cast; ring
    calc (8 * cM * Cb) ^ j' * (Λ ^ Cb * G ^ 5) ^ j' * G ^ (2 * m)
        = (8 * cM * Cb) ^ j' * ((Λ ^ Cb * G ^ 5) ^ j' * G ^ (2 * m)) := by ring
      _ ≤ (8 * cM * Cb) ^ n * Λ ^ ((Cb + 5 * cg) * (n : ℝ)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
  have h2cM : (2 * cM) ^ m ≤ (2 * cM) ^ n := pow_le_pow_right₀ (by linarith) hmn
  have hNpow : (N : ℝ) ^ m * N ^ (j' : ℝ) = N ^ (((j' + m : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hN0]; congr 1; push_cast; ring
  have hΛpow : Λ ^ H * Λ ^ ((Cb + 5 * cg) * (n : ℝ)) = Λ ^ (H + (Cb + 5 * cg) * (n : ℝ)) := by cas
  calc C5m * (LP + 1) * (N * (LP + 1) * (G ^ 2 + 1)) ^ m *
        ∑ a ∈ Finset.range (j' + 1),
          (N ^ (1 - 2 * β) * (LP + 1) * γ * (G ^ 2 + 1) * (L + P ^ 2)) ^ a *
          (H₀ * Λ ^ H₀ * Rr ^ (j' - a) * E * N ^ (2 * β * ((j' - a : ℕ) : ℝ)))
      ≤ C5n * cM * (N ^ m * ((2 * cM) ^ m * G ^ (2 * m))) *
          (((n : ℝ) + 1) * (2 * H * Λ ^ H * Θ * (L * W) ^ j' * N ^ (j' : ℝ))) := by
        apply mul_le_mul (mul_le_mul (mul_le_mul hC5le hLP (by linarith) hC5n0) hSm
          (by positivity) (by positivity)) hsum (Finset.sum_nonneg fun a _ ↦ by
            positivity) (by positivity)
    _ = (2 * cM * ((2 * cM) ^ m * ((n : ℝ) + 1) * C5n * H) * Λ ^ H * Θ * L ^ j') *
          (W ^ j' * G ^ (2 * m)) * (N ^ m * N ^ (j' : ℝ)) := by rw [mul_pow]; ring
    _ ≤ (2 * cM * ((2 * cM) ^ n * ((n : ℝ) + 1) * C5n * H) * Λ ^ H * Θ * L ^ j') *
          ((8 * cM * Cb) ^ n * Λ ^ ((Cb + 5 * cg) * (n : ℝ))) * (N ^ m * N ^ (j' : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul _ hWpow (by positivity) (by positivity)
        have : 0 ≤ 2 * cM * ((n : ℝ) + 1) * C5n * H * Λ ^ H * Θ * L ^ j' := by positivity
        calc 2 * cM * ((2 * cM) ^ m * ((n : ℝ) + 1) * C5n * H) * Λ ^ H * Θ * L ^ j'
            = (2 * cM) ^ m * (2 * cM * ((n : ℝ) + 1) * C5n * H * Λ ^ H * Θ * L ^ j') := by ring
          _ ≤ (2 * cM) ^ n * (2 * cM * ((n : ℝ) + 1) * C5n * H * Λ ^ H * Θ * L ^ j') :=
              mul_le_mul_of_nonneg_right h2cM this
          _ = 2 * cM * ((2 * cM) ^ n * ((n : ℝ) + 1) * C5n * H) * Λ ^ H * Θ * L ^ j' := by ring
    _ = 2 * cM * ((2 * cM) ^ n * ((n : ℝ) + 1) * C5n * H * (8 * cM * Cb) ^ n) *
          (Λ ^ H * Λ ^ ((Cb + 5 * cg) * (n : ℝ))) * Θ * L ^ j' * (N ^ m * N ^ (j' : ℝ)) := by ring
    _ = 2 * cM * ((2 * cM) ^ n * ((n : ℝ) + 1) * C5n * H * (8 * cM * Cb) ^ n) *
          Λ ^ (H + (Cb + 5 * cg) * (n : ℝ)) * Θ * L ^ j' * N ^ (((j' + m : ℕ) : ℝ)) := by
            rw [hΛpow, hNpow]

set_option maxHeartbeats 400000 in
-- 212048 heartbeats: 33 `positivity`, 19 `simp`, 19 `linarith`; 514-line proof, 15-line statement
/-- Time rates of the fields of a layer. For each `β` and gauge exponent `Cg` there are a threshold
and constants `Cf n` such that, for every layer with this `β` and `N` above the threshold, under the
gauge, recipe and amplitude hypotheses and background time data of order `j` with a rate
`L ≥ Nprev`, every `j' ≤ j + 1`, every `k` and every time of the stage,

`‖∂_t^j' θ_layer(t)‖_(C^k) ≤ Cf (j' + k) (log N)^Cf(j' + k) L^j' θ_park N^(j' + k)`,

and the vorticity of the layer obeys the same bound times `ν`. Each time derivative costs `L N` and
each space derivative `N`, up to powers of `log N`. The temperature is the sum of the realised
temperatures of the pieces, and the vorticity adds the correction `c(t) χ_c`. -/
theorem time_rates_fields (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∃ Cf : ℕ → ℝ, (∀ n, 0 ≤ Cf n) ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → ∀ j' ≤ j + 1, ∀ k : ℕ,
        ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
          thetaLayer Pr p R Nprev s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (Cf (j' + k) * Real.log p.N ^ Cf (j' + k) * L ^ j' * p.thetaPark *
            p.N ^ ((j' + k : ℕ) : ℝ)) ∧
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
          omegaLayer Pr p R Nprev s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (Cf (j' + k) * Real.log p.N ^ Cf (j' + k) * L ^ j' *
            B.nu κ p.N * p.thetaPark *
            p.N ^ ((j' + k : ℕ) : ℝ)) := by
  classical
  by_cases hβ : 0 < β
  swap
  · refine ⟨0, fun _ ↦ 0, fun _ ↦ le_rfl, ?_⟩
    intro p hpβ; exact absurd (hpβ ▸ p.β_pos) hβ
  obtain ⟨Cp, hCp0, N4, h4⟩ := timeRows_pieces Pr β Cg
  obtain ⟨C5, hC51, hC5m, N5, h5⟩ := timeRows_realPacket β Cg
  obtain ⟨Cb, hCb1, hCbm, N6, h6⟩ := timeRows_ampGen β Cg
  obtain ⟨N7, h7⟩ := piece_jointSmooth Pr β Cg
  obtain ⟨Nγ, hNγ⟩ := polylog_absorb 1 Cg (2 * β) (by positivity)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨cM, hcM⟩ : ∃ c : ℝ, c = 2 ^ M₀ + 1 := ⟨_, rfl⟩
  obtain ⟨cg, hcg⟩ : ∃ c : ℝ, c = max Cg 0 := ⟨_, rfl⟩
  obtain ⟨CpH, hCpH⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ ↦ 1 + ∑ m ∈ Finset.range (n + 1), Cp m := ⟨_, rfl⟩
  obtain ⟨Cχ, hCχ⟩ : ∃ f : ℕ → ℝ, f = fun k : ℕ ↦ (Analysis.cnorm k Pr.χc).toReal := ⟨_, rfl⟩
  obtain ⟨CχH, hCχH⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), Cχ k := ⟨_, rfl⟩
  obtain ⟨V2, hV2⟩ : ∃ c : ℝ, c = (volume (Metric.closedBall (0 : R2) 2)).toReal := ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ ↦
      4 * cM ^ 3 * (2 * cM) ^ n * ((n : ℝ) + 1) * C5 n * CpH (n + 1) *
    (8 * cM * Cb (n + 1)) ^ n := ⟨_, rfl⟩
  obtain ⟨Ke, hKe⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ ↦ CpH (n + 1) + (Cb (n + 1) + 5 * cg) * (n : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨Cf, hCf⟩ : ∃ f : ℕ → ℝ, f = fun n : ℕ ↦ (1 + V2 * CχH n) * max (Kc n) (Ke n) := ⟨_, rfl⟩
  have hcM1 : 1 ≤ cM := by cas
  have hcg0 : 0 ≤ cg := by rw [hcg]; exact le_max_right _ _
  have hCpH1 : ∀ n, 1 ≤ CpH n := fun n ↦ by
    have : 0 ≤ ∑ m ∈ Finset.range (n + 1), Cp m := Finset.sum_nonneg fun m _ ↦ hCp0 m
    rw [hCpH]; linarith
  have hCpHle : ∀ n m, m ≤ n → Cp m ≤ CpH n := fun n m hm ↦ by
    have := Finset.single_le_sum (f := Cp) (fun m _ ↦ hCp0 m)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
    rw [hCpH]; dsimp only; linarith
  have hCχ0 : ∀ k, 0 ≤ Cχ k := fun k ↦ by rw [hCχ]; exact ENNReal.toReal_nonneg
  have hCχHle : ∀ n k, k ≤ n → Cχ k ≤ CχH n := fun n k hk ↦ by
    rw [hCχH]; exact Finset.single_le_sum (f := Cχ) (fun k _ ↦ hCχ0 k)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have hCχH0 : ∀ n, 0 ≤ CχH n := fun n ↦ by rw [hCχH]; exact Finset.sum_nonneg fun k _ ↦ hCχ0 k
  have hV20 : 0 ≤ V2 := by rw [hV2]; exact ENNReal.toReal_nonneg
  have hKc0 : ∀ n, 0 ≤ Kc n := fun n ↦ by
    have := hC51 n; have := hCpH1 (n+1); have := hCb1 (n+1); have := hcM1
    rw [hKc]; dsimp only; positivity
  have hCf0 : ∀ n, 0 ≤ Cf n := fun n ↦ by
    rw [hCf]; dsimp only
    exact mul_nonneg (by have := hCχH0 n; have := hV20; positivity)
        ((hKc0 n).trans (le_max_left _ _))
  refine ⟨max (max N4 N5) (max (max N6 N7) Nγ), Cf, hCf0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hS hA j L hBT hNL j' hj' k t ht
  have hN4 : N4 ≤ p.N := ((le_max_left N4 N5).trans (le_max_left _ _)).trans hpN
  have hN5 : N5 ≤ p.N := ((le_max_right N4 N5).trans (le_max_left _ _)).trans hpN
  have hN6 : N6 ≤ p.N :=
    (((le_max_left N6 N7).trans (le_max_left _ Nγ)).trans (le_max_right _ _)).trans hpN
  have hN7 : N7 ≤ p.N :=
    (((le_max_right N6 N7).trans (le_max_left _ Nγ)).trans (le_max_right _ _)).trans hpN
  have hNγ' : Nγ ≤ p.N := ((le_max_right (max N6 N7) Nγ).trans (le_max_right _ _)).trans hpN
  have hβle : β ≤ 1 / 80 := hpβ ▸ p.β_le
  have hMp : p.M = M₀ := by rw [hM₀]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hpβ]
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hN0 : 0 < p.N := Real.exp_pos _
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hΛ1 : 1 ≤ Real.log p.N := by
    have := Real.log_le_log (Real.exp_pos 1) hNe; rwa [Real.log_exp] at this
  have hΛ0 : 0 ≤ Real.log p.N := zero_le_one.trans hΛ1
  set Λ : ℝ := Real.log p.N
  set G : ℝ := p.gauge Cg with hGdef
  have hG1 : 1 ≤ G := K.P_one.trans hG.P
  have hG0 : 0 ≤ G := zero_le_one.trans hG1
  have hGcg : G ≤ Λ ^ cg := by
    rw [hGdef, hcg]; unfold LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hΛ1
        (le_max_left _ _)
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hPG : K.P ≤ G := hG.P
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hγG : p.gammaStar ≤ G := hG.gammaStar
  have hγ0 : 0 ≤ p.gammaStar := by unfold LayerParams.gammaStar; have := hG.psi0_pos; positivity
  have hσG : B.sigma κ ≤ G := by
    unfold Background.sigma
    have h1 : κ * B.Aflat ≤ G * G :=
      mul_le_mul hG.kappa.2.1 hG.Aflat.2 (zero_le_one.trans hG.Aflat.1) hG0
    calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (G * G) := Real.sqrt_le_sqrt h1
      _ = G := Real.sqrt_mul_self hG0
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Background.nu; exact mul_nonneg hN0.le (Real.sqrt_nonneg _)
  have hMX : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ G ^ 2 := Xt_le_gauge p R K hS hG
  have hΘ0 : 0 < p.thetaPark := p.thetaPark_pos
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, j₀ = j' - 1 := ⟨_, rfl⟩
  have hj₀j : j₀ ≤ j := by omega
  have hj'le : j' ≤ j₀ + 1 := by omega
  have hj₀le : j₀ + 1 ≤ j' + 1 := by omega
  have hBT₀ : BgTimeData κ p B K j₀ L := time_rates_fields_aux_bgMono hBT hj₀j le_rfl
  obtain ⟨-, hamp⟩ := h6 p hpβ hN6 R K Nprev hG hS hA j₀ L hBT₀
  set bbar : ℝ := Cb j₀ * Λ ^ Cb j₀ * L with hbbar
  have hbbar0 : 0 ≤ bbar := by
    have := hCb1 j₀; rw [hbbar]; positivity
  have hbrows : ∀ a ≤ j₀, ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    refine (hamp a ha s hs).trans ?_
    have h1 : Cb a ≤ Cb j₀ := hCbm a j₀ ha
    have h2 : Λ ^ Cb a ≤ Λ ^ Cb j₀ := Real.rpow_le_rpow_of_exponent_le hΛ1 h1
    have h3 : (0 : ℝ) ≤ Cb a := zero_le_one.trans (hCb1 a)
    calc Cb a * Λ ^ Cb a * L ^ (a + 1) = (Cb a * Λ ^ Cb a) * (L * L ^ a) := by ring
      _ ≤ (Cb j₀ * Λ ^ Cb j₀) * (L * L ^ a) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (h3.trans h1))
            (by positivity)
      _ = bbar * L ^ a := by rw [hbbar]; ring
  have hT4 := h4 p hpβ hN4 R K Nprev hG hS hA j₀ L hBT₀ hNL bbar hbbar0 hbrows
  set Rr : ℝ := L + bbar * B.sigma κ with hRr
  have hRr0 : 0 ≤ Rr := by rw [hRr]; positivity
  have hγℓ : p.gammaStar * p.ell ≤ 1 := by
    have h1 := hNγ p.N hNγ'
    rw [one_mul] at h1
    have h2 : p.gammaStar ≤ p.N ^ (2 * β) := (hγG.trans (le_of_eq (by rw [hGdef]; rfl))).trans h1
    unfold LayerParams.ell
    rw [hpβ]
    calc p.gammaStar * p.N ^ (-(2 * β)) ≤ p.N ^ (2 * β) * p.N ^ (-(2 * β)) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hN0.le _)
      _ = 1 := by rw [← Real.rpow_add hN0]; simp
  have hXs : EnvSmooth (Icc B.tIn B.τ) R.X := piece_jointSmooth_auxX R hS.wf
  have hsupp := layer_tsupport_subset_seedSupp Pr p R K Nprev hS
  have hz0θ : ∀ s x, Pres2.realTh R.X p.N (piece Pr p R Nprev 0) s x = 0 := fun s x ↦ by
    simp [piece, pieceFam, Pres2.realTh, Pres2.zero, Analysis.Pres.zero]
  have hz0ω : ∀ s x, Pres2.realOm R.X p.N (piece Pr p R Nprev 0) s x = 0 := fun s x ↦ by
    simp [piece, pieceFam, Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
  have hθL : ∀ s x, thetaLayer Pr p R Nprev s x =
      ∑ i ∈ Finset.range p.M, Pres2.realTh R.X p.N (piece Pr p R Nprev (i + 1)) s x := by
    intro s x; unfold thetaLayer; rw [Finset.sum_range_succ', hz0θ, add_zero]
  have hωP : ∀ s x, omegaPieces Pr p R Nprev s x =
      ∑ i ∈ Finset.range p.M, Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) s x := by
    intro s x; unfold omegaPieces; rw [Finset.sum_range_succ', hz0ω, add_zero]
  obtain ⟨Hk, hHk⟩ : ∃ f : ℕ → ℝ, f = fun k'' : ℕ ↦ CpH (j₀ + 1 + k'') := ⟨_, rfl⟩
  obtain ⟨aθf, haθf⟩ : ∃ f : ℕ → ℕ → ℕ → ℝ → ℝ, f = fun (i k'' m : ℕ) (s : ℝ) ↦
    Hk k'' * Λ ^ Hk k'' * Rr ^ m * max (envScale p R (i + 1) s) 0 * p.N ^ (2 * p.β * (m : ℝ)) :=
      ⟨_, rfl⟩
  obtain ⟨aωf, haωf⟩ : ∃ f : ℕ → ℕ → ℕ → ℝ → ℝ, f = fun (i k'' m : ℕ) (s : ℝ) ↦
    B.nu κ p.N * 2 ^ p.M * (Hk k'' * Λ ^ Hk k'' * Rr ^ m * max (envScale p R (i + 1) s) 0 *
      p.N ^ (2 * p.β * (m : ℝ))) := ⟨_, rfl⟩
  obtain ⟨Tf, hTf⟩ : ∃ f : ℕ → ℝ → ℝ, f = fun (i : ℕ) (LP : ℝ) ↦
    p.N ^ (1 - 2 * p.β) * (LP + 1) * p.gammaStar * (G ^ 2 + 1) * (L + K.P ^ 2) := ⟨_, rfl⟩
  obtain ⟨Aθ, hAθ⟩ : ∃ f : ℕ → ℕ → ℕ → ℝ → ℝ, f = fun (i n'' k'' : ℕ) (s : ℝ) ↦
    C5 (n'' + k'') * (((piece Pr p R Nprev (i + 1)).th.L : ℝ) + 1) *
      (p.N * (((piece Pr p R Nprev (i + 1)).th.L : ℝ) + 1) * (G ^ 2 + 1)) ^ k'' *
      ∑ a ∈ Finset.range (n'' + 1), Tf i ((piece Pr p R Nprev (i + 1)).th.L) ^ a *
        aθf i k'' (n'' - a) s := ⟨_, rfl⟩
  obtain ⟨Aω, hAω⟩ : ∃ f : ℕ → ℕ → ℕ → ℝ → ℝ, f = fun (i n'' k'' : ℕ) (s : ℝ) ↦
    C5 (n'' + k'') * (((piece Pr p R Nprev (i + 1)).om.L : ℝ) + 1) *
      (p.N * (((piece Pr p R Nprev (i + 1)).om.L : ℝ) + 1) * (G ^ 2 + 1)) ^ k'' *
      ∑ a ∈ Finset.range (n'' + 1), Tf i ((piece Pr p R Nprev (i + 1)).om.L) ^ a *
        aωf i k'' (n'' - a) s := ⟨_, rfl⟩
  have haθ0 : ∀ i k'' m s, 0 ≤ aθf i k'' m s := fun i k'' m s ↦ by
    have := hCpH1 (j₀ + 1 + k''); simp only [haθf, hHk]; positivity
  have haω0 : ∀ i k'' m s, 0 ≤ aωf i k'' m s := fun i k'' m s ↦ by
    have := haθ0 i k'' m s; simp only [haωf]; simp only [haθf] at this
    exact mul_nonneg (mul_nonneg hν0 (by positivity)) this
  have hTf0 : ∀ i LP, 0 ≤ LP → 0 ≤ Tf i LP := fun i LP hLP ↦ by
    simp only [hTf]
    exact mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hN0.le _) (by linarith)) hγ0)
      (by positivity)) (by positivity)
  have hAθ0 : ∀ i n'' k'' s, 0 ≤ Aθ i n'' k'' s := fun i n'' k'' s ↦ by
    have h1 : 0 < C5 (n'' + k'') := zero_lt_one.trans_le (hC51 _)
    have h2 : (0 : ℝ) ≤ ((piece Pr p R Nprev (i + 1)).th.L : ℝ) := Nat.cast_nonneg _
    have h3 := hTf0 i (((piece Pr p R Nprev (i + 1)).th.L : ℝ)) h2
    simp only [hAθ]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦
        mul_nonneg (pow_nonneg h3 _) (haθ0 _ _ _ _))
  have hAω0 : ∀ i n'' k'' s, 0 ≤ Aω i n'' k'' s := fun i n'' k'' s ↦ by
    have h1 : 0 < C5 (n'' + k'') := zero_lt_one.trans_le (hC51 _)
    have h2 : (0 : ℝ) ≤ ((piece Pr p R Nprev (i + 1)).om.L : ℝ) := Nat.cast_nonneg _
    have h3 := hTf0 i (((piece Pr p R Nprev (i + 1)).om.L : ℝ)) h2
    simp only [hAω]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦
        mul_nonneg (pow_nonneg h3 _) (haω0 _ _ _ _))
  have hpc : ∀ i ∈ Finset.range p.M,
      (EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ Pres2.realTh R.X p.N (piece Pr p R Nprev (i + 1)) s x) ∧
        EnvSmooth (Icc B.tIn B.τ) (fun s x ↦
          Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) s x)) ∧
      (∀ s ∈ Icc B.tIn B.τ, ∀ x : R2, (1 : ℝ) ≤ ‖x‖ →
        Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) s x = 0) ∧
      ∀ n'' ≤ j₀ + 1, ∀ (k'' : ℕ), ∀ s ∈ Icc B.tIn B.τ,
        Analysis.cnorm k'' (fun x ↦ iteratedDerivWithin n''
            (fun s' ↦ Pres2.realTh R.X p.N (piece Pr p R Nprev (i + 1)) s' x) (Icc B.tIn B.τ) s) ≤
          ENNReal.ofReal (Aθ i n'' k'' s) ∧
        Analysis.cnorm k'' (fun x ↦ iteratedDerivWithin n''
            (fun s' ↦ Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) s' x) (Icc B.tIn B.τ) s) ≤
          ENNReal.ofReal (Aω i n'' k'' s) := by
    intro i hi
    have hi1 : 1 ≤ i + 1 := Nat.succ_pos i
    have hiM : i + 1 ≤ p.M := Finset.mem_range.1 hi
    set P := piece Pr p R Nprev (i + 1) with hPdef
    have hsm : ∀ (l : ℕ) (q : Fin 2), EnvSmooth (Icc B.tIn B.τ) (P.th.g l q) ∧
        EnvSmooth (Icc B.tIn B.τ) (P.om.g l q) :=
      fun l q ↦ ⟨(h7 p hpβ hN7 R K Nprev hG hS (i + 1) hi1 l q).1,
        (h7 p hpβ hN7 R K Nprev hG hS (i + 1) hi1 l q).2.1⟩
    have hsp : ∀ (l : ℕ) (q : Fin 2), ∀ s ∈ Icc B.tIn B.τ,
        tsupport (P.th.g l q s) ⊆ Metric.ball 0 (p.gammaStar * p.ell) ∧
        tsupport (P.om.g l q s) ⊆ Metric.ball 0 (p.gammaStar * p.ell) := by
      intro l q s hs
      obtain ⟨hpieces, hseed⟩ := hsupp s hs
      obtain ⟨h1, h2, -, -⟩ := hpieces (i + 1) hi1 l q
      exact ⟨h1.trans hseed, h2.trans hseed⟩
    refine ⟨time_rates_fields_aux_realSmooth R.X hXs p.N P hsm, ?_, ?_⟩
    · intro s hs x hx
      have hx' : x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
        rw [Metric.mem_ball, dist_zero_right, not_lt]; exact hγℓ.trans hx
      unfold Pres2.realOm
      refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx' ((hsp l q s hs).2 h)), zero_mul]
    · intro n'' hn'' k'' s hs
      have hbd := piece_bands Pr p R Nprev (i + 1) hi1
      have hLth : P.th.L ≤ 2 ^ p.M := hbd.1.trans (Nat.pow_le_pow_right (by norm_num) hiM)
      have hLom : P.om.L ≤ 2 ^ p.M := hbd.2.1.trans (Nat.pow_le_pow_right (by norm_num) hiM)
      have henv : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R (i + 1) t := fun t ht ↦ by
        unfold envScale
        exact mul_nonneg (mul_nonneg (hA t ht).1 (by unfold LayerParams.thetaSeed; positivity))
            (Real.rpow_nonneg hN0.le _)
      have hHk' : ∀ m ≤ (j₀ + 1) + k'', Cp m ≤ Hk k'' := fun m hm ↦ by
        simp only [hHk]; exact hCpHle _ _ (by omega)
      have hgr := time_rates_fields_aux_graded p (piece Pr p R Nprev (i + 1)) (envScale p R (i + 1))
          (B.nu κ p.N) Cp hCp0 Rr
        (j₀ + 1) k'' (Hk k'') hHk'
        (by rw [hHk]; exact zero_le_one.trans (hCpH1 _)) hΛ1 hN0 hRr0 henv hLom hν0
        (fun j'' hj'' k₃ _ t ht ↦ ((hT4 (i + 1) hi1 hiM k₃ t ht).1 j'' hj''))
      have hΛN : p.N ^ (2 * p.β) ≤ p.N := by
        conv_rhs => rw [← Real.rpow_one p.N]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hpβ]; linarith)
      have h1Λ : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by rw [hpβ]; linarith)
      have hrp := h5 p hpβ hN5 R K Nprev hG hS hA j₀ L hBT₀ (G ^ 2) hMX P k'' (p.N ^ (2 * p.β))
        (aθf i k'') (aωf i k'') h1Λ hΛN (haθ0 i k'') (haω0 i k'') hsm ?_ hsp n'' hn''
          k'' le_rfl s hs
      · simpa only [hAθ, hAω, hTf, hPdef] using hrp
      · intro i' hi' m hm t ht l q
        obtain ⟨gθ, gω⟩ := hgr i' hi' m hm t ht l q
        exact ⟨fun hl ↦ by simpa only [haθf] using gθ hl, fun hl ↦ by simpa only [haωf] using gω hl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = j' + k := ⟨_, rfl⟩
  have hτ := hS.wf.tIn_lt
  obtain ⟨hθsm, hθrows⟩ := time_rates_fields_aux_sumRows hτ (Finset.range p.M)
    (fun i s x ↦ Pres2.realTh R.X p.N (piece Pr p R Nprev (i + 1)) s x)
      (fun i hi ↦ (hpc i hi).1.1) (j₀ + 1)
    (fun i n'' k'' s ↦ Aθ i n'' k'' s) hAθ0 (fun i hi n'' hn'' k'' s hs ↦
      ((hpc i hi).2.2 n'' hn'' k'' s hs).1)
  obtain ⟨hωsm, hωrows⟩ := time_rates_fields_aux_sumRows hτ (Finset.range p.M)
    (fun i s x ↦ Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) s x)
      (fun i hi ↦ (hpc i hi).1.2) (j₀ + 1)
    (fun i n'' k'' s ↦ Aω i n'' k'' s) hAω0 (fun i hi n'' hn'' k'' s hs ↦
      ((hpc i hi).2.2 n'' hn'' k'' s hs).2)
  have hωPf : (fun s x ↦ omegaPieces Pr p R Nprev s x) =
      fun s x ↦ ∑ i ∈ Finset.range p.M, Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) s x := by
    funext s x; exact hωP s x
  have hωsm' : EnvSmooth (Icc B.tIn B.τ) (fun s x ↦ omegaPieces Pr p R Nprev s x) := by
    rw [hωPf]; exact hωsm
  have hωvan : ∀ s ∈ Icc B.tIn B.τ, ∀ x : R2, (1 : ℝ) ≤ ‖x‖ → omegaPieces Pr p R Nprev s x = 0 := by
    intro s hs x hx
    rw [hωP]; exact Finset.sum_eq_zero fun i hi ↦ (hpc i hi).2.1 s hs x hx
  obtain ⟨hcsm, hcrows⟩ := time_rates_fields_aux_corr hτ (fun s x ↦
      omegaPieces Pr p R Nprev s x) hωsm' hωvan
    Pr.χc Pr.hχc.smooth Pr.hχc.compact
  have core : ∀ m ≤ k, ∀ i ∈ Finset.range p.M,
      Aθ i j' m t ≤ 2 * cM * ((2 * cM) ^ n * ((n : ℝ) + 1) * C5 n * CpH (n + 1) *
        (8 * cM * Cb (n + 1)) ^ n) *
        Λ ^ Ke n * p.thetaPark * L ^ j' * p.N ^ (((j' + m : ℕ) : ℝ)) ∧
      Aω i j' m t ≤ B.nu κ p.N * cM *
        (2 * cM * ((2 * cM) ^ n * ((n : ℝ) + 1) * C5 n * CpH (n + 1) * (8 * cM * Cb (n + 1)) ^ n) *
          Λ ^ Ke n * p.thetaPark * L ^ j' * p.N ^ (((j' + m : ℕ) : ℝ))) := by
    have hCb' := hCb1 (n + 1)
    have hCpHmono : ∀ a b, a ≤ b → CpH a ≤ CpH b := fun a b hab ↦ by
      rw [hCpH]; dsimp only
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hab))
        (fun m _ _ ↦ hCp0 m) (f := Cp)
      linarith
    have hβ4 : p.β ≤ 1 / 4 := by rw [hpβ]; linarith
    have hβp : 0 < p.β := p.β_pos
    have hRrle : Rr ≤ L * (2 * Cb (n + 1) * Λ ^ Cb (n + 1) * G) := by
      have hj₀n : j₀ ≤ n + 1 := by omega
      have h1 : Cb j₀ ≤ Cb (n + 1) := hCbm _ _ hj₀n
      have h2 : Λ ^ Cb j₀ ≤ Λ ^ Cb (n + 1) := Real.rpow_le_rpow_of_exponent_le hΛ1 h1
      have h3 : (0 : ℝ) ≤ Cb j₀ := zero_le_one.trans (hCb1 _)
      have h4 : bbar * B.sigma κ ≤ (Cb (n + 1) * Λ ^ Cb (n + 1) * L) * G := by
        rw [hbbar]
        exact mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (by positivity) (h3.trans h1)) hL0) hσG hσ0
          (by positivity)
      have h5 : 1 ≤ Cb (n + 1) * Λ ^ Cb (n + 1) * G :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hCb' (Real.one_le_rpow hΛ1 (by linarith))) hG1
      rw [hRr]
      nlinarith [h4, h5, hL0, mul_nonneg hL0 (zero_le_one.trans h5)]
    intro m hm i hi
    have hi1 : 1 ≤ i + 1 := Nat.succ_pos i
    have hiM : i + 1 ≤ p.M := Finset.mem_range.1 hi
    have hbd := piece_bands Pr p R Nprev (i + 1) hi1
    have h2M : ((2 : ℕ) ^ (i + 1) : ℝ) ≤ (2 : ℝ) ^ M₀ := by
      rw [← hMp]; exact_mod_cast Nat.pow_le_pow_right (by norm_num) hiM
    have hLth : (((piece Pr p R Nprev (i + 1)).th.L : ℕ) : ℝ) + 1 ≤ cM := by
      have : (((piece Pr p R Nprev (i + 1)).th.L : ℕ) : ℝ) ≤ ((2 : ℕ) ^ (i + 1) : ℝ) := by
        exact_mod_cast hbd.1
      rw [hcM]; push_cast at this h2M ⊢; linarith
    have hLom : (((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) + 1 ≤ cM := by
      have : (((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) ≤ ((2 : ℕ) ^ (i + 1) : ℝ) := by
        exact_mod_cast hbd.2.1
      rw [hcM]; push_cast at this h2M ⊢; linarith
    have hEi : max (envScale p R (i + 1) t) 0 ≤ 2 * p.thetaPark := by
      refine max_le ?_ (by positivity)
      unfold envScale
      have hneg : -(2 * p.β * (((i + 1 : ℕ) : ℝ) - 1)) ≤ 0 := by
        have : 0 ≤ 2 * p.β * (i : ℝ) := by positivity
        push_cast; linarith
      have hx : p.N ^ (-(2 * p.β * (((i + 1 : ℕ) : ℝ) - 1))) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN1 hneg
      calc R.growth t * p.thetaSeed * p.N ^ (-(2 * p.β * (((i + 1 : ℕ) : ℝ) - 1)))
          ≤ (2 * p.thetaPark) * 1 :=
            mul_le_mul (hA t ht).2 hx (Real.rpow_nonneg hN0.le _) (by positivity)
        _ = 2 * p.thetaPark := mul_one _
    have hE0 : 0 ≤ max (envScale p R (i + 1) t) 0 := le_max_right _ _
    have hjmn : j' + m ≤ n := by omega
    have hHk1 : 1 ≤ Hk m := by simp only [hHk]; exact hCpH1 _
    have hHkle : Hk m ≤ CpH (n + 1) := by simp only [hHk]; exact hCpHmono _ _ (by omega)
    have hC5le : C5 (j' + m) ≤ C5 n := hC5m _ _ hjmn
    have Aθle := time_rates_fields_aux_arith p.N p.β Λ G L K.P p.gammaStar cM (Cb (n + 1))
        (Hk m) (CpH (n + 1))
      (C5 (j' + m)) (C5 n) (((piece Pr p R Nprev (i + 1)).th.L : ℕ) : ℝ) Rr
        (max (envScale p R (i + 1) t) 0)
      p.thetaPark cg j' m n hN1 hβp hβ4 hΛ1 hG1 hcg0 hGcg hL1 hP0 hPG hγ0 hγG
        (Nat.cast_nonneg _) hLth hCb'
      hHk1 hHkle (hC51 _) hC5le hRr0 hRrle hE0 hEi hjmn
    have Aωle := time_rates_fields_aux_arith p.N p.β Λ G L K.P p.gammaStar cM (Cb (n + 1))
        (Hk m) (CpH (n + 1))
      (C5 (j' + m)) (C5 n) (((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) Rr
        (max (envScale p R (i + 1) t) 0)
      p.thetaPark cg j' m n hN1 hβp hβ4 hΛ1 hG1 hcg0 hGcg hL1 hP0 hPG hγ0 hγG
        (Nat.cast_nonneg _) hLom hCb'
      hHk1 hHkle (hC51 _) hC5le hRr0 hRrle hE0 hEi hjmn
    refine ⟨?_, ?_⟩
    · simpa only [hAθ, hTf, haθf, hKe] using Aθle
    · have h2McM : (2 : ℝ) ^ p.M ≤ cM := by rw [hMp, hcM]; linarith
      have hsumω : ∑ a ∈ Finset.range (j' + 1), Tf i ((piece Pr p R Nprev (i + 1)).om.L) ^ a *
          aωf i m (j' - a) t =
          B.nu κ p.N * 2 ^ p.M *
            ∑ a ∈ Finset.range (j' + 1), Tf i ((piece Pr p R Nprev (i + 1)).om.L) ^ a *
              aθf i m (j' - a) t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [haωf, haθf]; ring
      have hX0 : 0 ≤ C5 (j' + m) * ((((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) + 1) *
          (p.N * ((((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) + 1) * (G ^ 2 + 1)) ^ m := by
        have := hC51 (j' + m); positivity
      simp only [hAω]
      rw [hsumω]
      have key : C5 (j' + m) * ((((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) + 1) *
            (p.N * ((((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) + 1) * (G ^ 2 + 1)) ^ m *
            (B.nu κ p.N * 2 ^ p.M *
              ∑ a ∈ Finset.range (j' + 1), Tf i ((piece Pr p R Nprev (i + 1)).om.L) ^ a *
                aθf i m (j' - a) t) =
          B.nu κ p.N * 2 ^ p.M * (C5 (j' + m) *
            ((((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) + 1) *
            (p.N * ((((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) + 1) * (G ^ 2 + 1)) ^ m *
              ∑ a ∈ Finset.range (j' + 1), Tf i ((piece Pr p R Nprev (i + 1)).om.L) ^ a *
                aθf i m (j' - a) t) := by
        linarith
      rw [key]
      have Aωle' : C5 (j' + m) * ((((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) + 1) *
            (p.N * ((((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ) + 1) * (G ^ 2 + 1)) ^ m *
              ∑ a ∈ Finset.range (j' + 1), Tf i ((piece Pr p R Nprev (i + 1)).om.L) ^ a *
                aθf i m (j' - a) t ≤
          2 * cM * ((2 * cM) ^ n * ((n : ℝ) + 1) * C5 n * CpH (n + 1) * (8 * cM * Cb (n + 1)) ^ n) *
            Λ ^ Ke n * p.thetaPark * L ^ j' * p.N ^ (((j' + m : ℕ) : ℝ)) := by
        simpa only [hTf, haθf, hKe] using Aωle
      have hT0' := hTf0 i ((((piece Pr p R Nprev (i + 1)).om.L : ℕ) : ℝ)) (Nat.cast_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left h2McM hν0) Aωle'
        (mul_nonneg hX0 (Finset.sum_nonneg fun a _ ↦
          mul_nonneg (pow_nonneg hT0' _) (haθ0 _ _ _ _))) (by positivity)
  subst hn
  clear h4 h5 h6 h7 hT4 hpc hbrows hXs hsupp hz0θ hz0ω hωPf hωvan hθsm hωsm hBT₀ hNγ'
  have hcore0 : 0 ≤ (2 * cM) ^ (j' + k) * (((j' + k : ℕ) : ℝ) + 1) * C5 (j' + k) *
      CpH (j' + k + 1) * (8 * cM * Cb (j' + k + 1)) ^ (j' + k) := by
    have := hC51 (j' + k); have := hCpH1 (j' + k + 1); have := hCb1 (j' + k + 1); positivity
  obtain ⟨Kcore, hcoredef⟩ : ∃ K : ℝ, K = (2 * cM) ^ (j' + k) * (((j' + k : ℕ) : ℝ) + 1) *
      C5 (j' + k) * CpH (j' + k + 1) * (8 * cM * Cb (j' + k + 1)) ^ (j' + k) := ⟨_, rfl⟩
  rw [← hcoredef] at core hcore0
  have hKcn : Kc (j' + k) = 4 * cM ^ 3 * Kcore := by rw [hKc]; dsimp only; rw [hcoredef]; ring
  have hKcKe : max (Kc (j' + k)) (Ke (j' + k)) ≤ Cf (j' + k) := by
    rw [hCf]; dsimp only
    have h1 : 1 ≤ 1 + V2 * CχH (j' + k) := le_add_of_nonneg_right (mul_nonneg hV20 (hCχH0 _))
    have h0 : 0 ≤ max (Kc (j' + k)) (Ke (j' + k)) := (hKc0 (j' + k)).trans (le_max_left _ _)
    exact le_mul_of_one_le_left h0 h1
  have hKeCf : Ke (j' + k) ≤ Cf (j' + k) := (le_max_right _ _).trans hKcKe
  have hΛpow : Λ ^ Ke (j' + k) ≤ Λ ^ Cf (j' + k) := Real.rpow_le_rpow_of_exponent_le hΛ1 hKeCf
  have hΛKe0 : 0 ≤ Λ ^ Ke (j' + k) := Real.rpow_nonneg hΛ0 _
  have hMcM : (p.M : ℝ) ≤ cM := by
    rw [hMp, hcM]
    have : (M₀ : ℝ) ≤ 2 ^ M₀ := by exact_mod_cast (Nat.lt_two_pow_self).le
    linarith
  have hθfun :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦ thetaLayer Pr p R Nprev s x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin j' (fun s ↦ ∑ i ∈ Finset.range p.M,
        Pres2.realTh R.X p.N (piece Pr p R Nprev (i + 1)) s x) (Icc B.tIn B.τ) t := by
    funext x; congr 1; funext s; exact hθL s x
  have hθsum : ∑ i ∈ Finset.range p.M, Aθ i j' k t ≤
      cM * (2 * cM * Kcore * Λ ^ Ke (j' + k) * p.thetaPark * L ^ j' *
      p.N ^ ((j' + k : ℕ) : ℝ)) := by
    refine (Finset.sum_le_sum fun i hi ↦ (core k le_rfl i hi).1).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hMcM (by positivity)
  have hθfin : cM * (2 * cM * Kcore * Λ ^ Ke (j' + k) * p.thetaPark * L ^ j' *
      p.N ^ ((j' + k : ℕ) : ℝ)) ≤
      Cf (j' + k) * Λ ^ Cf (j' + k) * L ^ j' * p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ) := by
    have h1 : cM * (2 * cM * Kcore) ≤ Cf (j' + k) := by
      have e : 4 * cM ^ 3 * Kcore - cM * (2 * cM * Kcore) =
          2 * (cM ^ 2 * Kcore) * (2 * cM - 1) := by ring
      have hp : 0 ≤ 2 * (cM ^ 2 * Kcore) * (2 * cM - 1) := by
        have : 0 ≤ cM ^ 2 * Kcore := by positivity
        have : 0 ≤ 2 * cM - 1 := by linarith
        positivity
      have : cM * (2 * cM * Kcore) ≤ Kc (j' + k) := by rw [hKcn]; linarith
      exact this.trans ((le_max_left _ _).trans hKcKe)
    calc cM * (2 * cM * Kcore * Λ ^ Ke (j' + k) * p.thetaPark * L ^ j' * p.N ^ ((j' + k : ℕ) : ℝ))
        = (cM * (2 * cM * Kcore)) * Λ ^ Ke (j' + k) *
          (p.thetaPark * L ^ j' * p.N ^ ((j' + k : ℕ) : ℝ)) := by ring
      _ ≤ Cf (j' + k) * Λ ^ Cf (j' + k) * (p.thetaPark * L ^ j' * p.N ^ ((j' + k : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 hΛpow hΛKe0 (hCf0 (j' + k))) (by positivity)
      _ = Cf (j' + k) * Λ ^ Cf (j' + k) * L ^ j' * p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ) := by ring
  refine ⟨?_, ?_⟩
  · rw [hθfun]
    exact (hθrows j' hj'le k t ht).trans (ENNReal.ofReal_le_ofReal (hθsum.trans hθfin))
  have hωfun :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦ omegaLayer Pr p R Nprev s x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin j' (fun s ↦ omegaPieces Pr p R Nprev s x +
        (-∫ y, omegaPieces Pr p R Nprev s y) * Pr.χc x) (Icc B.tIn B.τ) t := by rfl
  have hωrows' : ∀ n'' ≤ j₀ + 1, ∀ (k'' : ℕ), ∀ s ∈ Icc B.tIn B.τ,
      Analysis.cnorm k'' (fun x ↦ iteratedDerivWithin n'' (fun s' ↦
        omegaPieces Pr p R Nprev s' x) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal (∑ i ∈ Finset.range p.M, Aω i n'' k'' s) := by
    intro n'' hn'' k'' s hs
    have e :
        (fun x ↦ iteratedDerivWithin n'' (fun s' ↦
          omegaPieces Pr p R Nprev s' x) (Icc B.tIn B.τ) s) =
        fun x ↦ iteratedDerivWithin n'' (fun s' ↦ ∑ i ∈ Finset.range p.M,
          Pres2.realOm R.X p.N (piece Pr p R Nprev (i + 1)) s' x) (Icc B.tIn B.τ) s := by
      funext x; congr 1; funext s'; exact hωP s' x
    rw [e]; exact hωrows n'' hn'' k'' s hs
  have hAsum0 : ∀ n'' k'' s, 0 ≤ ∑ i ∈ Finset.range p.M, Aω i n'' k'' s := fun n'' k'' s ↦
    Finset.sum_nonneg fun i _ ↦ hAω0 i n'' k'' s
  have hadd := timeRows_add_aux_sum2 hτ (fun s x ↦ omegaPieces Pr p R Nprev s x)
    (fun s x ↦ (-∫ y, omegaPieces Pr p R Nprev s y) * Pr.χc x) hωsm' hcsm (j₀ + 1)
    (fun n'' k'' s ↦ ∑ i ∈ Finset.range p.M, Aω i n'' k'' s)
    (fun n'' k'' s ↦ (volume (Metric.closedBall (0 : R2) 2)).toReal *
      (∑ i ∈ Finset.range p.M, Aω i n'' 0 s) *
      (Analysis.cnorm k'' Pr.χc).toReal)
    hAsum0 (fun n'' k'' s ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hAsum0 n'' 0 s))
      ENNReal.toReal_nonneg)
    hωrows' (fun n'' hn'' k'' s hs ↦
      hcrows n'' k'' s hs _ (hAsum0 n'' 0 s) (hωrows' n'' hn'' 0 s hs))
  have hωbd := hadd.2 j' hj'le k t ht
  have hX0 : 0 ≤ 2 * cM * Kcore * Λ ^ Ke (j' + k) * p.thetaPark * L ^ j' := by positivity
  have hωsum : ∀ m ≤ k, ∑ i ∈ Finset.range p.M, Aω i j' m t ≤
      B.nu κ p.N * cM ^ 2 * (2 * cM * Kcore * Λ ^ Ke (j' + k) * p.thetaPark * L ^ j' * p.N ^
        (((j' + m : ℕ) : ℝ))) := by
    intro m hm
    refine (Finset.sum_le_sum fun i hi ↦ (core m hm i hi).2).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have :
        (p.M : ℝ) * (B.nu κ p.N * cM *
          (2 * cM * Kcore * Λ ^ Ke (j' + k) * p.thetaPark * L ^ j' * p.N ^ (((j' + m : ℕ) : ℝ)))) ≤
        cM * (B.nu κ p.N * cM * (2 * cM * Kcore * Λ ^ Ke (j' + k) * p.thetaPark * L ^ j' * p.N ^
          (((j' + m : ℕ) : ℝ)))) :=
      mul_le_mul_of_nonneg_right hMcM (by positivity)
    refine this.trans (le_of_eq (by ring))
  have hNjn : p.N ^ (((j' + 0 : ℕ) : ℝ)) ≤ p.N ^ ((j' + k : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1
      (by push_cast; have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith)
  have hCχk : Cχ k ≤ CχH (j' + k) := hCχHle (j' + k) k (by omega)
  have hωfin : ∑ i ∈ Finset.range p.M,
      Aω i j' k t + V2 * (∑ i ∈ Finset.range p.M, Aω i j' 0 t) * Cχ k ≤
      Cf (j' + k) * Λ ^ Cf (j' + k) * L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^
        ((j' + k : ℕ) : ℝ) := by
    have h1 := hωsum k le_rfl
    have h2 := hωsum 0 (Nat.zero_le _)
    obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 2 * cM * Kcore * Λ ^ Ke (j' + k) * p.thetaPark * L ^ j' :=
      ⟨_, rfl⟩
    rw [← hXdef] at h1 h2 hX0
    have h2' : ∑ i ∈ Finset.range p.M, Aω i j' 0 t ≤
        B.nu κ p.N * cM ^ 2 * (X * p.N ^ ((j' + k : ℕ) : ℝ)) :=
      h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hNjn hX0) (by positivity))
    have h3 : V2 * (∑ i ∈ Finset.range p.M, Aω i j' 0 t) * Cχ k ≤
        V2 * (B.nu κ p.N * cM ^ 2 * (X * p.N ^ ((j' + k : ℕ) : ℝ))) * CχH (j' + k) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2' hV20) hCχk (hCχ0 k) (by positivity)
    have h4 : ∑ i ∈ Finset.range p.M,
        Aω i j' k t + V2 * (∑ i ∈ Finset.range p.M, Aω i j' 0 t) * Cχ k ≤
        (1 + V2 * CχH (j' + k)) * (cM ^ 2 * (2 * cM * Kcore)) * Λ ^ Ke (j' + k) *
          (L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ)) := by
      have := add_le_add h1 h3; refine this.trans (le_of_eq ?_); rw [hXdef]; ring
    have hA5 : cM ^ 2 * (2 * cM * Kcore) ≤ Kc (j' + k) := by
      have : 0 ≤ cM ^ 3 * Kcore := by positivity
      rw [hKcn]; linarith
    have hB5 : Kc (j' + k) ≤ max (Kc (j' + k)) (Ke (j' + k)) := le_max_left _ _
    have hP5 : 0 ≤ 1 + V2 * CχH (j' + k) := add_nonneg zero_le_one (mul_nonneg hV20 (hCχH0 _))
    have h5 : (1 + V2 * CχH (j' + k)) * (cM ^ 2 * (2 * cM * Kcore)) ≤ Cf (j' + k) := by
      calc (1 + V2 * CχH (j' + k)) * (cM ^ 2 * (2 * cM * Kcore))
          ≤ (1 + V2 * CχH (j' + k)) * max (Kc (j' + k)) (Ke (j' + k)) :=
            mul_le_mul_of_nonneg_left (hA5.trans hB5) hP5
        _ = Cf (j' + k) := by rw [hCf]
    calc ∑ i ∈ Finset.range p.M, Aω i j' k t + V2 * (∑ i ∈ Finset.range p.M, Aω i j' 0 t) * Cχ k
        ≤ (1 + V2 * CχH (j' + k)) * (cM ^ 2 * (2 * cM * Kcore)) * Λ ^ Ke (j' + k) *
          (L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ)) := h4
      _ ≤ Cf (j' + k) * Λ ^ Cf (j' + k) *
          (L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h5 hΛpow hΛKe0 (hCf0 (j' + k))) (by positivity)
      _ = Cf (j' + k) * Λ ^ Cf (j' + k) * L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^
          ((j' + k : ℕ) : ℝ) := by ring
  rw [hωfun]
  rw [hV2, hCχ] at hωfin
  exact hωbd.trans (ENNReal.ofReal_le_ofReal hωfin)

end Layer
end BoussinesqBlowup
