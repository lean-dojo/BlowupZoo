/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Original.Layer.Stage.StageProposition.Force
import BoussinesqBlowup.Original.Layer.TimeRates.Core.Propagator
import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import BoussinesqBlowup.Original.Layer.TimeRates.NodesB.PieceRows.DuhamelRows

/-!
# Node rows of the pieces

Proves node rows for every piece of a layer after the ramp by induction from the main piece and
the step `nodeRows_piece_aux_step` (`nodeRows_piece`), and their plain form `timeRows_nodeJets`.
It ends with the time rows of the site gradient of the layer and its correction
(`timeRows_siteGrad_corr`). The node jets through the propagator and the Duhamel integral, with
the rows of the main and the next piece, are in
`BoussinesqBlowup.Layer.TimeRates.NodesB.PieceRows.DuhamelRows`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- The envelope scale of the first piece is `growth(t) θ_seed`. -/
private theorem nodeRows_piece_aux_env1 {κ : ℝ} {M : ℕ} {B : Background} (p : LayerParams)
    (R : RecipeKin κ M B) (t : ℝ) :
    envScale p R 1 t = R.growth t * p.thetaSeed := by
  unfold envScale; simp

/-- The node row shape `(c (log N)^c E) (c (log N)^c λ)^m rowG c j (c Θ)^j` increases with the
constant `c ≥ 1`. -/
theorem nodeRows_piece_aux_mono {c c' LN E lam Θ : ℝ} (hc : 1 ≤ c) (hcc : c ≤ c')
    (hLN : 1 ≤ LN) (hE : 0 ≤ E)
    (hlam : 0 ≤ lam) (hΘ : 0 ≤ Θ) (j m : ℕ) :
    (c * LN ^ c * E) * (c * LN ^ c * lam) ^ m * (rowG c j * (c * Θ) ^ j) ≤
      (c' * LN ^ c' * E) * (c' * LN ^ c' * lam) ^ m * (rowG c' j * (c' * Θ) ^ j) := by
  have hc0 : 0 ≤ c := by linarith
  have hc'0 : 0 ≤ c' := by linarith
  have h1 : LN ^ c ≤ LN ^ c' := Real.rpow_le_rpow_of_exponent_le hLN hcc
  have h0 : 0 ≤ LN ^ c := Real.rpow_nonneg (by linarith) _
  have hr : rowG c j ≤ rowG c' j := pow_le_pow_left₀ hc0 hcc _
  have hr0 : 0 ≤ rowG c j := by unfold rowG; positivity
  have hA : c * LN ^ c * E ≤ c' * LN ^ c' * E := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul hcc h1 h0 hc'0) hE
  have hB : (c * LN ^ c * lam) ^ m ≤ (c' * LN ^ c' * lam) ^ m :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (mul_le_mul hcc h1 h0 hc'0) hlam) m
  have hC : rowG c j * (c * Θ) ^ j ≤ rowG c' j * (c' * Θ) ^ j :=
    mul_le_mul hr (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hcc hΘ) j)
      (by positivity)
      (hr0.trans hr)
  exact mul_le_mul (mul_le_mul hA hB (by positivity)
      ((by positivity : 0 ≤ c * LN ^ c * E).trans hA)) hC
    (by positivity) ((mul_nonneg (by positivity) (by positivity)).trans
      (mul_le_mul hA hB (by positivity)
      ((by positivity : 0 ≤ c * LN ^ c * E).trans hA)))

/-- Absorbs constants into the node row shape:
`K q^m LN^(a + b m) E λ^m ≤ (d / 2) d^m LN^(d + d m) E λ^m` when `2K`, `q`, `a` and `b` are at most
`d`. -/
private theorem nodeRows_piece_aux_absorb {LN E lam K q a b d : ℝ} (m : ℕ)
    (hLN : 1 ≤ LN) (hE : 0 ≤ E)
    (hlam : 0 ≤ lam)
    (hK : 0 ≤ K) (hq : 0 ≤ q) (h2K : 2 * K ≤ d) (hqd : q ≤ d) (had : a ≤ d) (hbd : b ≤ d) :
    K * q ^ m * LN ^ (a + b * m) * E * lam ^ m ≤
      d / 2 * d ^ m * LN ^ (d + d * m) * E * lam ^ m := by
  have hd0 : 0 ≤ d := by linarith
  have h1 : K ≤ d / 2 := by linarith
  have h2 : q ^ m ≤ d ^ m := pow_le_pow_left₀ hq hqd m
  have h3 : LN ^ (a + b * m) ≤ LN ^ (d + d * m) :=
    Real.rpow_le_rpow_of_exponent_le hLN (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
  have h0 : 0 ≤ LN ^ (a + b * m) := Real.rpow_nonneg (by linarith) _
  have h4 : K * q ^ m * LN ^ (a + b * m) ≤ d / 2 * d ^ m * LN ^ (d + d * m) :=
    mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 h0 (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hE) (by positivity)

/-- Rewrites `d d^m LN^(d + d m) E λ^m` as `(d LN^d E) (d LN^d λ)^m`. -/
private theorem nodeRows_piece_aux_split {LN E lam d : ℝ} (m : ℕ) (hLN : 0 < LN) :
    d * d ^ m * LN ^ (d + d * m) * E * lam ^ m = (d * LN ^ d * E) * (d * LN ^ d * lam) ^ m := by
  rw [Real.rpow_add hLN, Real.rpow_mul_natCast hLN.le, mul_pow, mul_pow]; ring

/-- `C LN^C ≤ C' LN^C'` when `|C| ≤ C'` and `LN ≥ 1`. -/
theorem nodeRows_piece_aux_CLC {LN C C' : ℝ} (hLN : 1 ≤ LN) (hC : |C| ≤ C') :
    C * LN ^ C ≤ C' * LN ^ C' := by
  have h1 : LN ^ C ≤ LN ^ C' := Real.rpow_le_rpow_of_exponent_le hLN ((le_abs_self C).trans hC)
  have h0 : 0 ≤ LN ^ C := Real.rpow_nonneg (by linarith) _
  calc C * LN ^ C ≤ |C| * LN ^ C := mul_le_mul_of_nonneg_right (le_abs_self C) h0
    _ ≤ C' * LN ^ C' := mul_le_mul hC h1 h0 ((abs_nonneg C).trans hC)

/-- The arithmetic of the induction step for node rows: the bound of `nodeRows_nextPiece` with the
source sizes from `nodeRowsFt_all` and `exists_srcBoundAt` inserted is at most the node row shape
with the next constant `cnext`, once `cnext ≥ 6c' + 4Cst + 4Cg' + 8` and
`cnext ≥ (4 mtop + 5) c'`. -/
theorem nodeRows_piece_aux_final {LN Cg G Tera CR γs gr E En N3 Nν Sm c' Cst Cg' cnext Θ lam νl : ℝ}
    {m mt mtop j : ℕ} (hlog : 1 ≤ LN) (hGdef : G = LN ^ Cg) (hG1 : 1 ≤ G) (hTera : Tera ≤ G)
    (hCR : |CR| ≤ G) (hγ0 : 0 ≤ γs) (hγG : γs ≤ G) (hgr : 0 ≤ gr) (hE : 0 ≤ E) (hN3 : En * N3 ≤ E)
    (hSm : gr * Sm = Cst * LN ^ Cst * (En * N3) * lam ^ m) (hSm0 : 0 ≤ Sm) (hlam : 0 ≤ lam)
    (hν : νl ≠ 0 → Nν ≤ G * |νl|) (hc'1 : 1 ≤ c') (hCst1 : 1 ≤ Cst) (hCg' : Cg ≤ Cg')
    (hCg'0 : 0 ≤ Cg')
    (hcnext : 6 * c' + 4 * Cst + 4 * Cg' + 8 ≤ cnext) (hrate : (4 * (mtop : ℝ) + 5) * c' ≤ cnext)
    (hmt : mt ≤ mtop)
    (hΘ : 0 ≤ Θ) :
    (Tera * (|CR| * gr * (2 * γs) ^ m * (Sm + |νl|⁻¹ * (|νl| * Sm))) +
        (c' * LN ^ c' * E + |νl|⁻¹ * ((|νl| + Nν) * (c' * LN ^ c' * E))) *
          (c' * LN ^ c' * lam) ^ m) *
      rowG c' j * ((4 * ((mt : ℝ) + 1) + 1) * (c' * Θ)) ^ j ≤
    (cnext * LN ^ cnext * E) * (cnext * LN ^ cnext * lam) ^ m *
      (rowG cnext j * (cnext * Θ) ^ j) := by
  have hlog0 : 0 < LN := by linarith
  have hG0 : 0 ≤ G := by linarith
  have hc'0 : 0 ≤ c' := by linarith
  have hcn1 : 1 ≤ cnext := by linarith
  have ha : Sm + |νl|⁻¹ * (|νl| * Sm) ≤ 2 * Sm := by
    by_cases hν0 : νl = 0
    · rw [hν0, abs_zero, inv_zero, zero_mul]; linarith
    · rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hν0), one_mul]; linarith
  have hT1 : Tera * (|CR| * gr * (2 * γs) ^ m * (Sm + |νl|⁻¹ * (|νl| * Sm))) ≤
      (2 * Cst) * 2 ^ m * LN ^ ((Cst + 2 * Cg) + Cg * m) * E * lam ^ m := by
    have h1 : Tera * (|CR| * gr * (2 * γs) ^ m * (Sm + |νl|⁻¹ * (|νl| * Sm))) ≤
        G * (G * gr * (2 * G) ^ m * (2 * Sm)) := by
      have hx : 0 ≤ |CR| * gr * (2 * γs) ^ m * (Sm + |νl|⁻¹ * (|νl| * Sm)) := by positivity
      refine mul_le_mul hTera ?_ hx hG0
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hCR hgr)
          (pow_le_pow_left₀ (by positivity) (by linarith) m)
        (by positivity) (by positivity)) ha (by positivity) (by positivity)
    refine h1.trans ?_
    have hGpow : G * G * (2 * G) ^ m = 2 ^ m * LN ^ (2 * Cg + Cg * m) := by
      rw [hGdef, mul_pow, ← Real.rpow_mul_natCast hlog0.le,
        show LN ^ Cg * LN ^ Cg * (2 ^ m * LN ^ (Cg * (m : ℝ))) =
          2 ^ m * (LN ^ Cg * LN ^ Cg * LN ^ (Cg * (m : ℝ))) by ring,
        ← Real.rpow_add hlog0, ← Real.rpow_add hlog0, show Cg + Cg + Cg * (m : ℝ) =
          2 * Cg + Cg * m by ring]
    have hexp : LN ^ (2 * Cg + Cg * m) * LN ^ Cst = LN ^ ((Cst + 2 * Cg) + Cg * m) := by
      rw [← Real.rpow_add hlog0]; ring_nf
    have hmid : G * (G * gr * (2 * G) ^ m * (2 * Sm)) =
        (2 * Cst) * 2 ^ m * LN ^ ((Cst + 2 * Cg) + Cg * m) * (En * N3) * lam ^ m := by grind
    rw [hmid]
    have h0 : 0 ≤ (2 * Cst) * 2 ^ m * LN ^ ((Cst + 2 * Cg) + Cg * m) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN3 h0) (pow_nonneg hlam m)
  have hT2 : (c' * LN ^ c' * E + |νl|⁻¹ * ((|νl| + Nν) * (c' * LN ^ c' * E))) *
      (c' * LN ^ c' * lam) ^ m ≤
      (3 * c') * c' ^ m * LN ^ ((Cg + c') + c' * m) * E * lam ^ m := by
    have haHt : 0 ≤ c' * LN ^ c' * E := by positivity
    have hfac : c' * LN ^ c' * E + |νl|⁻¹ * ((|νl| + Nν) * (c' * LN ^ c' * E)) ≤
        (2 + G) * (c' * LN ^ c' * E) := by
      have hq : |νl|⁻¹ * (|νl| + Nν) ≤ 1 + G := by
        by_cases hν0 : νl = 0
        · rw [hν0, abs_zero, inv_zero, zero_mul]; linarith
        · rw [mul_add, inv_mul_cancel₀ (abs_ne_zero.2 hν0)]
          have hpos : 0 < |νl| := abs_pos.2 hν0
          have h := hν hν0
          have : |νl|⁻¹ * Nν ≤ G := by
            rw [inv_mul_le_iff₀ hpos]; linarith
          linarith
      calc c' * LN ^ c' * E + |νl|⁻¹ * ((|νl| + Nν) * (c' * LN ^ c' * E))
          = (1 + |νl|⁻¹ * (|νl| + Nν)) * (c' * LN ^ c' * E) := by ring
        _ ≤ (1 + (1 + G)) * (c' * LN ^ c' * E) := mul_le_mul_of_nonneg_right (by linarith) haHt
        _ = (2 + G) * (c' * LN ^ c' * E) := by ring
    have h3G : 2 + G ≤ 3 * G := by linarith
    have hpm : (c' * LN ^ c' * lam) ^ m = c' ^ m * LN ^ (c' * m) * lam ^ m := by
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hlog0.le]
    have hexp : LN ^ Cg * LN ^ c' * LN ^ (c' * m) = LN ^ ((Cg + c') + c' * m) := by cas
    have hp0 : 0 ≤ (c' * LN ^ c' * lam) ^ m := by positivity
    calc (c' * LN ^ c' * E + |νl|⁻¹ * ((|νl| + Nν) * (c' * LN ^ c' * E))) * (c' * LN ^ c' * lam) ^ m
        ≤ ((3 * G) * (c' * LN ^ c' * E)) * (c' * LN ^ c' * lam) ^ m :=
          mul_le_mul_of_nonneg_right (hfac.trans (mul_le_mul_of_nonneg_right h3G haHt)) hp0
      _ = (3 * c') * c' ^ m * (LN ^ Cg * LN ^ c' * LN ^ (c' * m)) * E * lam ^ m := by
        rw [hpm, hGdef]; ring
      _ = _ := by rw [hexp]
  have hA1 := nodeRows_piece_aux_absorb (K := 2 * Cst) (q := 2) (a := Cst + 2 * Cg) (b := Cg)
      (d := cnext) (E := E)
    (lam := lam) m hlog hE hlam (by positivity) (by norm_num) (by linarith) (by linarith)
      (by linarith) (by linarith)
  have hA2 := nodeRows_piece_aux_absorb (K := 3 * c') (q := c') (a := Cg + c') (b := c')
      (d := cnext) (E := E)
    (lam := lam) m hlog hE hlam (by positivity) hc'0 (by linarith) (by linarith)
      (by linarith) (by linarith)
  have hsum : Tera * (|CR| * gr * (2 * γs) ^ m * (Sm + |νl|⁻¹ * (|νl| * Sm))) +
      (c' * LN ^ c' * E + |νl|⁻¹ * ((|νl| + Nν) * (c' * LN ^ c' * E))) * (c' * LN ^ c' * lam) ^ m ≤
      (cnext * LN ^ cnext * E) * (cnext * LN ^ cnext * lam) ^ m := by
    rw [← nodeRows_piece_aux_split m hlog0]
    linarith
  have hrow : rowG c' j ≤ rowG cnext j := pow_le_pow_left₀ hc'0 (by linarith) _
  have hmtR : (4 * ((mt : ℝ) + 1) + 1) * c' ≤ cnext := by
    have hmm : (mt : ℝ) ≤ mtop := by exact_mod_cast hmt
    have h1 : (4 * ((mt : ℝ) + 1) + 1) * c' ≤ (4 * (mtop : ℝ) + 5) * c' :=
      mul_le_mul_of_nonneg_right (by linarith) hc'0
    linarith
  have hrt : ((4 * ((mt : ℝ) + 1) + 1) * (c' * Θ)) ^ j ≤ (cnext * Θ) ^ j := by
    refine pow_le_pow_left₀ (by positivity) ?_ j
    calc (4 * ((mt : ℝ) + 1) + 1) * (c' * Θ) = ((4 * ((mt : ℝ) + 1) + 1) * c') * Θ := by ring
      _ ≤ cnext * Θ := mul_le_mul_of_nonneg_right hmtR hΘ
  have hrow0 : 0 ≤ rowG c' j := by unfold rowG; positivity
  have hR0 : 0 ≤ (cnext * LN ^ cnext * E) * (cnext * LN ^ cnext * lam) ^ m := by positivity
  have hrowc0 : 0 ≤ rowG cnext j := by unfold rowG; positivity
  calc _ ≤ ((cnext * LN ^ cnext * E) * (cnext * LN ^ cnext * lam) ^ m) * rowG cnext j *
        (cnext * Θ) ^ j :=
        mul_le_mul (mul_le_mul hsum hrow hrow0 hR0) hrt (by positivity) (by positivity)
    _ = _ := by ring

/-- For `c ≥ 1` and `0 < β ≤ 1/80`, `c (log N)^c N^(2β) ≤ N` for all large `N`. -/
theorem nodeRows_piece_aux_polylog (c β : ℝ) (hc : 1 ≤ c) (hβ : 0 < β) (hβ1 : β ≤ 1 / 80) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → c * Real.log N ^ c * N ^ (2 * β) ≤ N := by
  have h := (isLittleO_log_rpow_rpow_atTop c (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 h
  refine ⟨max (max N₁ 1) (c ^ (4 : ℝ)), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN0 : 0 ≤ N := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hNc : c ^ (4 : ℝ) ≤ N := (le_max_right _ _).trans hN
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hlg : Real.log N ^ c ≤ N ^ (1 / 2 : ℝ) := by
    have := hN₁ N (((le_max_left _ _).trans (le_max_left _ _)).trans hN)
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hlogN _), one_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hN0 _)] at this
  have hc4 : c ≤ N ^ (1 / 4 : ℝ) := by
    have h1 : (c ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ N ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hc0 _) hNc (by norm_num)
    rwa [← Real.rpow_mul hc0, show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h1
  have hexp : N ^ (1 / 4 : ℝ) * N ^ (1 / 2 : ℝ) * N ^ (2 * β) ≤ N := by
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
    calc N ^ (1 / 4 + 1 / 2 + 2 * β) ≤
          N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ = N := Real.rpow_one N
  calc c * Real.log N ^ c * N ^ (2 * β) ≤ N ^ (1 / 4 : ℝ) * N ^ (1 / 2 : ℝ) * N ^ (2 * β) := by
        have h2β : 0 ≤ N ^ (2 * β) := Real.rpow_nonneg hN0 _
        have h14 : 0 ≤ N ^ (1 / 4 : ℝ) := Real.rpow_nonneg hN0 _
        exact mul_le_mul_of_nonneg_right (mul_le_mul hc4 hlg (Real.rpow_nonneg hlogN _) h14) h2β
    _ ≤ N := hexp

/-- The induction step for node rows of the pieces. If pieces `1` to `n` have node rows after the
ramp with constant `cn`, of order `i + 1` in time and every order `mt ≤ 2M + 3 + (M - n')(2M + 2)`
in space for piece `n'`, then for some constant `c ≥ 2` and threshold the same holds for pieces `1`
to `n + 1`. The next piece is the Duhamel term of the error of piece `n`, bounded by
`nodeRowsFt_all`, and each step spends `2M + 2` space derivatives. -/
private theorem nodeRows_piece_aux_step (Pr : Profiles) (β Cg : ℝ) (n : ℕ) (hn : 1 ≤ n) (cn : ℝ)
    (hcn2 : 2 ≤ cn) (Nn : ℝ)
    (hIH : ∀ (p : LayerParams), p.β = β → Nn ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K i L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      n ≤ p.M → ∀ n', 1 ≤ n' → n' ≤ n → ∀ (l : ℕ) (q : Fin 2) (mt : ℕ), mt ≤
        2 * p.M + 3 + (p.M - n') * (2 * p.M + 2) →
        NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').th.g l q) (i + 1) mt
            (fun j m t ↦ (cn * Real.log p.N ^ cn * envScale p R n' t) *
              (cn * Real.log p.N ^ cn * lamPow p 1) ^ m *
              (rowG cn j * (cn * (L + bbar * B.sigma κ)) ^ j)) ∧
          NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').om.g l q) (i + 1) mt
            (fun j m t ↦ |B.nu κ p.N * l| * ((cn * Real.log p.N ^ cn * envScale p R n' t) *
              (cn * Real.log p.N ^ cn * lamPow p 1) ^ m *
                (rowG cn j * (cn * (L + bbar * B.sigma κ)) ^ j)))) :
    ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K i L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      n + 1 ≤ p.M → ∀ n', 1 ≤ n' → n' ≤ n + 1 → ∀ (l : ℕ) (q : Fin 2) (mt : ℕ), mt ≤
        2 * p.M + 3 + (p.M - n') * (2 * p.M + 2) →
        NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').th.g l q) (i + 1) mt
            (fun j m t ↦ (c * Real.log p.N ^ c * envScale p R n' t) *
              (c * Real.log p.N ^ c * lamPow p 1) ^ m *
              (rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
          NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').om.g l q) (i + 1) mt
            (fun j m t ↦ |B.nu κ p.N * l| * ((c * Real.log p.N ^ c * envScale p R n' t) *
              (c * Real.log p.N ^ c * lamPow p 1) ^ m *
                (rowG c j * (c * (L + bbar * B.sigma κ)) ^ j))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨2, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  by_cases hβ80 : β ≤ 1 / 80
  swap
  · exact ⟨2, le_rfl, 0, fun p hp _ ↦ absurd (hp ▸ p.β_le) hβ80⟩
  obtain ⟨k₀, hk₀, c₀, _, N₀, hFt⟩ := nodeRowsFt_all Pr β Cg
  obtain ⟨Njs, hJS⟩ := piece_jointSmooth Pr β Cg
  obtain ⟨Cb, -, -, Nab, hABr⟩ := timeRows_ampGen β Cg
  obtain ⟨Ns, hsrc⟩ := exists_srcBoundAt Pr β Cg
  have hsrcC : ∀ m : ℕ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Ns ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, SrcBoundAt Pr p R Nprev C n m t := fun m ↦ hsrc m n hn
  choose Cs hCs using hsrcC
  set M₀ : ℕ := Nat.ceil (1 / β ^ 2)
  set mtop : ℕ := 2 * M₀ + 3 + M₀ * (2 * M₀ + 2) with hmtop
  set Cst : ℝ := (∑ m ∈ Finset.range (mtop + 1), |Cs m|) + 1 with hCst
  have hsum0 : 0 ≤ ∑ m ∈ Finset.range (mtop + 1), |Cs m| := Finset.sum_nonneg fun m _ ↦
      abs_nonneg (Cs m)
  have hCst1 : 1 ≤ Cst := by rw [hCst]; linarith
  have hCsle : ∀ m ≤ mtop, |Cs m| ≤ Cst := by
    intro m hm
    have h := Finset.single_le_sum (f := fun m ↦ |Cs m|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
    rw [hCst]; linarith
  set c : ℝ := max cn c₀
  have hcnc : cn ≤ c := le_max_left _ _
  have hc0c : c₀ ≤ c := le_max_right _ _
  have hc1 : 1 ≤ c := by linarith
  set c' : ℝ := c ^ k₀ with hc'
  have hc'1 : 1 ≤ c' := one_le_pow₀ hc1
  have hcc' : c ≤ c' := by rw [hc']; exact le_self_pow₀ hc1 (by omega)
  have hc'2 : 2 ≤ c' := le_trans (hcn2.trans hcnc) hcc'
  set Cg' : ℝ := max Cg 0
  have hCg'0 : 0 ≤ Cg' := le_max_right _ _
  have hCgCg' : Cg ≤ Cg' := le_max_left _ _
  set cnext : ℝ := (4 * (mtop : ℝ) + 5) * (6 * c' + 4 * Cst + 4 * Cg' + 8 + cn) with hcnext
  have hinner : 6 * c' + 4 * Cst + 4 * Cg' + 8 + cn ≤ cnext := by nlinarith
  have hcn_next : cn ≤ cnext := by linarith
  have hcnext2 : 2 ≤ cnext := by linarith
  obtain ⟨Nc, hNc⟩ := nodeRows_piece_aux_polylog c β hc1 hβ hβ80
  refine ⟨cnext, hcnext2, max (max (max Nn N₀) (max (max Njs Nab) Ns)) Nc, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB hnM n' hn1' hn'' l q mt hmt
  have hpN' : max (max Nn N₀) (max (max Njs Nab) Ns) ≤ p.N := (le_max_left _ _).trans hpN
  have hNcN : Nc ≤ p.N := (le_max_right _ _).trans hpN
  have hNn : Nn ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN'
  have hN0 : N₀ ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN'
  have hNjs : Njs ≤ p.N :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hpN'
  have hNab : Nab ≤ p.N :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hpN'
  have hNs : Ns ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hpN'
  have hwf := hH.wf
  have hab := hwf.tIn_lt
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ), hG.N_ge]
  have hlog : 1 ≤ Real.log p.N := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hG.N_ge
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hB 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  have hΘ0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have hlam : 0 ≤ lamPow p 1 := by unfold lamPow; exact Real.rpow_nonneg hNpos.le _
  have henv0 : ∀ k t, t ∈ Icc t₁ B.τ → 0 ≤ envScale p R k t :=
    fun k t ht ↦ (env_basic_pos p R hG hA k t (hera ht)).2.2.2
  have hM : p.M = M₀ := by
    change Nat.ceil (1 / p.β ^ 2) = M₀
    rw [hpβ]
  by_cases hle : n' ≤ n
  · have h := hIH p hpβ hNn R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB (by omega) n'
        hn1' hle l q mt hmt
    refine ⟨nodeRows_mono h.1 le_rfl le_rfl fun j _ m _ t ht ↦
        ?_, nodeRows_mono h.2 le_rfl le_rfl fun j _ m _ t ht ↦ ?_⟩
    · exact nodeRows_piece_aux_mono (by linarith) hcn_next hlog (henv0 n' t ht) hlam hΘ0 j m
    · exact mul_le_mul_of_nonneg_left
          (nodeRows_piece_aux_mono (by linarith) hcn_next hlog (henv0 n' t ht) hlam hΘ0 j m)
        (abs_nonneg _)
  have hn'eq : n' = n + 1 := by omega
  subst hn'eq
  have hmt' : mt ≤ mtop := by
    refine hmt.trans ?_
    rw [hM, hmtop]
    have : (M₀ - (n + 1)) * (2 * M₀ + 2) ≤ M₀ * (2 * M₀ + 2) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    omega
  have hbud : ∀ n'', n'' ≤ n → mt + 2 * p.M + 2 ≤ 2 * p.M + 3 + (p.M - n'') * (2 * p.M + 2) := by
    intro n'' hn''
    have h1 : p.M - (n + 1) + 1 = p.M - n := by omega
    have h3 : (p.M - n) * (2 * p.M + 2) ≤ (p.M - n'') * (2 * p.M + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : (p.M - (n + 1)) * (2 * p.M + 2) + (2 * p.M + 2) = (p.M - n) * (2 * p.M + 2) := by
      rw [← h1, add_mul, one_mul]
    omega
  have hZ : ∀ n'', 1 ≤ n'' → n'' ≤ n → ∀ (l' : ℕ) (q' : Fin 2),
      NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n'').th.g l' q') i (mt + 2 * p.M + 2)
          (fun j m t ↦ (c * Real.log p.N ^ c * envScale p R n'' t) *
            (c * Real.log p.N ^ c * lamPow p 1) ^ m *
            (rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
        NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n'').om.g l' q') i (mt + 2 * p.M + 2)
          (fun j m t ↦ |B.nu κ p.N * l'| * ((c * Real.log p.N ^ c * envScale p R n'' t) *
            (c * Real.log p.N ^ c * lamPow p 1) ^ m *
              (rowG c j * (c * (L + bbar * B.sigma κ)) ^ j))) := by
    intro n'' h1 h2 l' q'
    have h := hIH p hpβ hNn R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB (by omega) n'' h1 h2 l'
        q' (mt + 2 * p.M + 2) (hbud n'' h2)
    refine ⟨nodeRows_mono h.1 (Nat.le_succ i) le_rfl fun j _ m _ t ht ↦ ?_,
      nodeRows_mono h.2 (Nat.le_succ i) le_rfl fun j _ m _ t ht ↦ ?_⟩
    · exact nodeRows_piece_aux_mono (by linarith) hcnc hlog (henv0 n'' t ht) hlam hΘ0 j m
    · exact mul_le_mul_of_nonneg_left
          (nodeRows_piece_aux_mono (by linarith) hcnc hlog (henv0 n'' t ht) hlam hΘ0 j m)
        (abs_nonneg _)
  have hΛN : c * Real.log p.N ^ c * lamPow p 1 ≤ p.N := by
    have h := hNc p.N hNcN
    unfold lamPow; rwa [hpβ, show 2 * β * ((1 : ℕ) : ℝ) = 2 * β by simp]
  have hmtM : mt ≤ 2 * p.M + 3 + p.M * (2 * p.M + 2) := by rw [hM]; exact hmt'
  have hsrcRows := hFt p hpβ hN0 R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB c hc0c hΛN n hn
      (by omega) mt hmtM hZ l q
  have hpiece : piece Pr p R Nprev (n + 1) = duhamel R p.N (Pres2.neg (Ftilde Pr p R Nprev n)) :=
    (piece_succ Pr p R Nprev).2.2 n hn
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = c' * Real.log p.N ^ c' * lamPow p 1 := ⟨_, rfl⟩
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℝ, A₀ = c' * Real.log p.N ^ c' := ⟨_, rfl⟩
  have hA₀0 : 0 ≤ A₀ := by rw [hA₀]; positivity
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have haHeq : ∀ t ∈ Icc t₁ B.τ, A₀ * max (envScale p R (n + 1) t) 0 =
      A₀ * envScale p R (n + 1) t :=
    fun t ht ↦ by rw [max_eq_left (henv0 (n + 1) t ht)]
  have hHθ : NodeTimeRows (Icc t₁ B.τ) ((Pres2.neg (Ftilde Pr p R Nprev n)).th.g l q) i mt
      (fun j m t ↦ (A₀ * max (envScale p R (n + 1) t) 0) * Λ ^ m *
        (rowG c' j * (c' * (L + bbar * B.sigma κ)) ^ j)) := by
    have h := nodeRows_presNeg ht₁τ (Ftilde Pr p R Nprev n).th l q hsrcRows.1
    refine nodeRows_mono h le_rfl le_rfl fun j _ m _ t ht ↦ le_of_eq ?_
    rw [haHeq t ht, hA₀, hΛ]
  have hHω : NodeTimeRows (Icc t₁ B.τ) ((Pres2.neg (Ftilde Pr p R Nprev n)).om.g l q) i mt
      (fun j m t ↦ ((|B.nu κ p.N * l| + p.N) * (A₀ * max (envScale p R (n + 1) t) 0)) * Λ ^ m *
        (rowG c' j * (c' * (L + bbar * B.sigma κ)) ^ j)) := by
    have h := nodeRows_presNeg ht₁τ (Ftilde Pr p R Nprev n).om l q hsrcRows.2
    refine nodeRows_mono h le_rfl le_rfl fun j _ m _ t ht ↦ le_of_eq ?_
    rw [haHeq t ht, hA₀, hΛ]; ring
  have hJ := fun l' q' ↦ hJS p hpβ hNjs R K Nprev hG hH n hn l' q'
  have hthH : ∀ (l' : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (Pres2.neg (Ftilde Pr p R Nprev n)).th.g l' sl z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) := fun l' sl ↦ (hJ l' sl).2.2.1.neg
  have homH : ∀ (l' : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (Pres2.neg (Ftilde Pr p R Nprev n)).om.g l' sl z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) := fun l' sl ↦ (hJ l' sl).2.2.2.neg
  have hABs := (hABr p hpβ hNab R K Nprev hG hH hA i L hBT).1
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ → ℝ, S = fun m ↦ Cst * Real.log p.N ^ Cst * p.thetaSeed *
      p.N ^ (-(2 * p.β * ((n : ℝ) - 1))) * lamPow p m * p.N ^ (-(3 * p.β)) := ⟨_, rfl⟩
  have hlamm0 : ∀ m, 0 ≤ lamPow p m := fun m ↦ by unfold lamPow; exact Real.rpow_nonneg hNpos.le _
  have hS0 : ∀ m, 0 ≤ S m := fun m ↦ by rw [hSdef]; have := hlamm0 m; positivity
  have hsrcPt : ∀ s ∈ Icc B.tIn B.τ, ∀ m ≤ mt,
      Cs m * Real.log p.N ^ Cs m * envScale p R n s * lamPow p m * p.N ^ (-(3 * p.β)) ≤
        R.growth s * S m := by
    intro s hs m hm
    have hgr : 0 ≤ R.growth s := (hA s hs).1
    have hkey := nodeRows_piece_aux_CLC hlog (hCsle m (hm.trans hmt'))
    have h0 : 0 ≤ R.growth s * p.thetaSeed * p.N ^ (-(2 * p.β * ((n : ℝ) - 1))) * lamPow p m * p.N ^
        (-(3 * p.β)) := by
      have := hlamm0 m; positivity
    unfold envScale
    rw [hSdef]
    calc Cs m * Real.log p.N ^ Cs m *
          (R.growth s * p.thetaSeed * p.N ^ (-(2 * p.β * ((n : ℝ) - 1)))) * lamPow p m *
          p.N ^ (-(3 * p.β))
        = (Cs m * Real.log p.N ^ Cs m) *
          (R.growth s * p.thetaSeed * p.N ^ (-(2 * p.β * ((n : ℝ) - 1))) * lamPow p m *
          p.N ^ (-(3 * p.β))) := by ring
      _ ≤ (Cst * Real.log p.N ^ Cst) *
          (R.growth s * p.thetaSeed * p.N ^ (-(2 * p.β * ((n : ℝ) - 1))) * lamPow p m *
          p.N ^ (-(3 * p.β))) := mul_le_mul_of_nonneg_right hkey h0
      _ = _ := by ring
  have hSθ : ∀ s ∈ Icc B.tIn B.τ, ∀ v : List (Fin 2), v.length ≤ mt →
      |iteratedPartialDeriv v ((Pres2.neg (Ftilde Pr p R Nprev n)).th.coef l q s) 0| ≤
          R.growth s * S v.length := by
    intro s hs v hv
    have hsb := (hCs v.length p hpβ hNs R K Nprev hG hH hA s hs l q).1
    have h := abs_deriv_neg_coef_le (Ftilde Pr p R Nprev n).th l q s v.length hsb v le_rfl 0
    exact h.trans (max_le (hsrcPt s hs v.length hv) (mul_nonneg (hA s hs).1 (hS0 _)))
  have hSω : ∀ s ∈ Icc B.tIn B.τ, ∀ v : List (Fin 2), v.length ≤ mt →
      |iteratedPartialDeriv v ((Pres2.neg (Ftilde Pr p R Nprev n)).om.coef l q s) 0| ≤
          R.growth s * (|B.nu κ p.N * l| * S v.length) := by
    intro s hs v hv
    have hsb := (hCs v.length p hpβ hNs R K Nprev hG hH hA s hs l q).2
    have h := abs_deriv_neg_coef_le (Ftilde Pr p R Nprev n).om l q s v.length hsb v le_rfl 0
    refine h.trans (max_le ?_ (by have := (hA s hs).1; have := hS0 v.length; positivity))
    have h1 := hsrcPt s hs v.length hv
    have hν : B.nu κ p.N * l ≤ |B.nu κ p.N * l| := le_abs_self _
    have hν0 : 0 ≤ B.nu κ p.N * l := by
      have : 0 ≤ B.nu κ p.N := (env_basic_pos p R hG hA n s hs).2.2.1
      positivity
    have hgS : 0 ≤ R.growth s * S v.length := mul_nonneg (hA s hs).1 (hS0 v.length)
    calc B.nu κ p.N * l * (Cs v.length * Real.log p.N ^ Cs v.length * envScale p R n s *
        lamPow p v.length * p.N ^ (-(3 * p.β)))
        ≤ B.nu κ p.N * l * (R.growth s * S v.length) := mul_le_mul_of_nonneg_left h1 hν0
      _ ≤ |B.nu κ p.N * l| * (R.growth s * S v.length) := mul_le_mul_of_nonneg_right hν hgS
      _ = _ := by ring
  have hσabs : |B.sigma κ| = B.sigma κ := abs_of_nonneg hσ
  have hΘle : L + bbar * |B.sigma κ| ≤ c' * (L + bbar * B.sigma κ) := by
    rw [hσabs]; exact le_mul_of_one_le_left hΘ0 hc'1
  have hΘ1' : 1 ≤ L + bbar * B.sigma κ :=
    le_trans hL1 (le_add_of_nonneg_right (mul_nonneg hbbar hσ))
  have hΘ1 : 1 ≤ c' * (L + bbar * B.sigma κ) := one_le_mul_of_one_le_of_one_le hc'1 hΘ1'
  have haH'0 : ∀ t, 0 ≤ A₀ * max (envScale p R (n + 1) t) 0 := fun t ↦ by positivity
  have haHω0 : ∀ t, 0 ≤ (|B.nu κ p.N * l| + p.N) * (A₀ * max (envScale p R (n + 1) t) 0) :=
    fun t ↦ by positivity
  have hSω0 : ∀ m, 0 ≤ |B.nu κ p.N * l| * S m := fun m ↦ by have := hS0 m; positivity
  have hNP := nodeRows_nextPiece p R K hG hH hA hBT hABs ht₁' ht₁τ hbbar hB p.N
      (Pres2.neg (Ftilde Pr p R Nprev n))
    hthH homH l q mt hc'2 hΛ0 hΘle hΘ1 haH'0 haHω0 hHθ hHω hS0 hSω0 hSθ hSω
  rw [hpiece]
  have hG1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hG0 : 0 ≤ p.gauge Cg := zero_le_one.trans hG1
  have htIn : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hab.le⟩
  have hg1 : R.growth B.tIn = 1 := by
    change (R.Rhat B.tIn B.tIn (e 0)) 0 = 1
    rw [R.prop.init B.tIn htIn]; simp [e]
  have hCR1 : 1 ≤ K.CR' := by
    have h := hH.propagator B.tIn htIn B.tIn htIn le_rfl
    rw [hg1, mul_one, mul_one, R.prop.init B.tIn htIn, ContinuousLinearMap.norm_id] at h
    exact h
  have hCRabs : |K.CR'| ≤ p.gauge Cg := by rw [abs_of_pos (by linarith)]; exact hG.CR'
  have hγ0' : 0 ≤ p.gammaStar := by
    unfold LayerParams.gammaStar; exact div_nonneg (by norm_num) hG.psi0_pos.le
  have hνG : B.nu κ p.N * l ≠ 0 → p.N ≤ p.gauge Cg * |B.nu κ p.N * l| := by
    intro hl
    have hl1 : (1 : ℝ) ≤ l := by
      have : l ≠ 0 := by rintro rfl; simp at hl
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    have hA1 := hG.Aflat.1
    have hAG := hG.Aflat.2
    have hκG := hG.kappa.2.2
    have hκ0 := hG.kappa.1
    have hsq : (p.gauge Cg)⁻¹ ≤ Real.sqrt (κ / B.Aflat) := by
      have h1 : ((p.gauge Cg) ^ 2)⁻¹ ≤ κ / B.Aflat := by
        rw [le_div_iff₀ (by linarith)]
        calc (p.gauge Cg ^ 2)⁻¹ * B.Aflat ≤
              (p.gauge Cg ^ 2)⁻¹ * p.gauge Cg := mul_le_mul_of_nonneg_left hAG (by positivity)
          _ = (p.gauge Cg)⁻¹ := by field_simp
          _ ≤ κ := hκG
      calc (p.gauge Cg)⁻¹ = Real.sqrt (((p.gauge Cg) ^ 2)⁻¹) := by rw [Real.sqrt_inv,
          Real.sqrt_sq hG0]
        _ ≤ Real.sqrt (κ / B.Aflat) := Real.sqrt_le_sqrt h1
    have hν : p.N * (p.gauge Cg)⁻¹ ≤ B.nu κ p.N := by
      change p.N * (p.gauge Cg)⁻¹ ≤ p.N * Real.sqrt (κ / B.Aflat)
      exact mul_le_mul_of_nonneg_left hsq hNpos.le
    have hν0 : 0 ≤ B.nu κ p.N := by change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
    rw [abs_of_nonneg (by positivity)]
    calc p.N = (p.N * (p.gauge Cg)⁻¹) * p.gauge Cg * 1 := by field_simp
      _ ≤ B.nu κ p.N * p.gauge Cg * l := by gcongr
      _ = p.gauge Cg * (B.nu κ p.N * l) := by ring
  have henvS : ∀ t ∈ Icc t₁ B.τ, envScale p R n t * p.N ^ (-(3 * p.β)) ≤
      envScale p R (n + 1) t := by
    intro t ht
    rw [nodeRowsFt_all_aux_envSucc p R t hNpos n]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [p.β_pos]))
        (henv0 n t ht)
  have hSm : ∀ (m : ℕ) (t : ℝ), R.growth t * S m =
      Cst * Real.log p.N ^ Cst * (envScale p R n t * p.N ^ (-(3 * p.β))) *
      lamPow p 1 ^ m := by
    intro m t
    have hlm : lamPow p m = lamPow p 1 ^ m := by
      unfold lamPow; rw [← Real.rpow_mul_natCast hNpos.le]; ring_nf
    rw [hSdef]; unfold envScale; simp only; rw [hlm]; ring
  have hfinal : ∀ (j m : ℕ), m ≤ mt → ∀ t ∈ Icc t₁ B.τ,
      (K.Tera * (|K.CR'| * R.growth t * (2 * p.gammaStar) ^ m *
        (S m + |B.nu κ p.N * l|⁻¹ * (|B.nu κ p.N * l| * S m))) +
          (A₀ * max (envScale p R (n + 1) t) 0 + |B.nu κ p.N * l|⁻¹ * ((|B.nu κ p.N * l| + p.N) *
            (A₀ * max (envScale p R (n + 1) t) 0))) * Λ ^ m) *
        rowG c' j * ((4 * ((mt : ℝ) + 1) + 1) * (c' * (L + bbar * B.sigma κ))) ^ j ≤
      (cnext * Real.log p.N ^ cnext * envScale p R (n + 1) t) *
        (cnext * Real.log p.N ^ cnext * lamPow p 1) ^ m *
        (rowG cnext j * (cnext * (L + bbar * B.sigma κ)) ^ j) := by
    intro j m _ t ht
    rw [haHeq t ht, hA₀, hΛ]
    exact nodeRows_piece_aux_final (Cg := Cg)
        (mtop := mtop) hlog rfl hG1 hG.Tera hCRabs hγ0' hG.gammaStar (hA t (hera ht)).1
      (henv0 (n + 1) t ht) (henvS t ht) (hSm m t) (hS0 m) hlam hνG hc'1 hCst1 hCgCg' hCg'0
      (by linarith) (by rw [hcnext]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith))
        hmt' hΘ0
  refine ⟨nodeRows_mono hNP.1 le_rfl le_rfl fun j _ m hm t ht ↦ hfinal j m hm t ht,
    nodeRows_mono hNP.2 le_rfl le_rfl fun j _ m hm t ht ↦ ?_⟩
  exact mul_le_mul_of_nonneg_left (hfinal j m hm t ht) (abs_nonneg _)

/-- Node rows of pieces `1` to `n` for each `n ≥ 1`, by induction with `nodeRows_piece_aux_step`,
with a constant `c ≥ 2` and a threshold that depend on `n`. -/
private theorem nodeRows_piece_aux (Pr : Profiles) (β Cg : ℝ) :
    ∀ n : ℕ, 1 ≤ n → ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K i L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      n ≤ p.M → ∀ n', 1 ≤ n' → n' ≤ n → ∀ (l : ℕ) (q : Fin 2) (mt : ℕ), mt ≤
        2 * p.M + 3 + (p.M - n') * (2 * p.M + 2) →
        NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').th.g l q) (i + 1) mt
            (fun j m t ↦ (c * Real.log p.N ^ c * envScale p R n' t) *
              (c * Real.log p.N ^ c * lamPow p 1) ^ m *
              (rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
          NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n').om.g l q) (i + 1) mt
            (fun j m t ↦ |B.nu κ p.N * l| * ((c * Real.log p.N ^ c * envScale p R n' t) *
              (c * Real.log p.N ^ c * lamPow p 1) ^ m *
                (rowG c j * (c * (L + bbar * B.sigma κ)) ^ j))) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨c₁, hc₁, hS⟩ := timeRows_siteAmps Pr
    obtain ⟨N₁, hS1⟩ := hS β Cg
    refine ⟨max (max c₁ Cg) 2, le_max_right _ _, N₁, ?_⟩
    intro p hpβ hpN κ B R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB _ n' hn1 hn' l q mt hmt
    have hn'1 : n' = 1 := le_antisymm hn' hn1
    subst hn'1
    set c := max (max c₁ Cg) 2
    have hc1c : c₁ ≤ c := (le_max_left _ _).trans (le_max_left _ _)
    have hCgc : Cg ≤ c := (le_max_right _ _).trans (le_max_left _ _)
    have hc2 : (2 : ℝ) ≤ c := le_max_right _ _
    have hc1 : (1 : ℝ) ≤ c := by linarith
    obtain ⟨⟨-, -⟩, hSrows⟩ := hS1 p hpβ hpN R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB
    have hwf := hH.wf
    have hab := hwf.tIn_lt
    have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
    have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
    have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
    have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge
    have hlog : 1 ≤ Real.log p.N := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hG.N_ge
    have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
    have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
    have hbbar : 0 ≤ bbar := by
      have h := hB 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
      rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
    have hΘ0 : 0 ≤ L + bbar * B.sigma κ := by positivity
    have hth : 0 < p.thetaSeed := by
      unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos hNpos _
    have hlam : 0 ≤ lamPow p 1 := by unfold lamPow; exact Real.rpow_nonneg hNpos.le _
    have hLc : 0 ≤ Real.log p.N ^ c := Real.rpow_nonneg (by linarith) _
    obtain ⟨hΦc, hRc⟩ := piece_jointSmooth_auxProps R hwf hG.Aflat.1
        (fun t ht ↦ (hH.stretch t ht).1)
    have htIn : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hab.le⟩
    have hg1 : R.growth B.tIn = 1 := by
      change (R.Rhat B.tIn B.tIn (e 0)) 0 = 1
      rw [R.prop.init B.tIn htIn]; simp [e]
    have hRe : ∀ t ∈ Icc t₁ B.τ, ‖R.Rhat t B.tIn (e 0)‖ ≤ K.CR' * R.growth t := by
      intro t ht
      have h := hH.propagator B.tIn htIn t (hera ht) (hera ht).1
      rw [hg1, mul_one] at h
      calc ‖R.Rhat t B.tIn (e 0)‖ ≤
            ‖R.Rhat t B.tIn‖ * ‖(e 0 : R2)‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖R.Rhat t B.tIn‖ := by simp [e]
        _ ≤ K.CR' * R.growth t := h
    set ρR : ℕ → ℝ → ℝ := fun j t ↦
        rowG c₁ j * (L + bbar * B.sigma κ) ^ j * ‖R.Rhat t B.tIn (e 0)‖ with hρR
    have hρ : ∀ j ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc t₁ B.τ) t‖ ≤ ρR j t :=
      fun j hj t ht ↦ (hSrows j hj t ht).2.1
    have hmain := nodeRows_mainPiece Pr p R hab Nprev hNp hΦc hRc ht₁ ht₁τ le_rfl
        (i + 1) mt ρR hρ l q
    have hp1 : piece Pr p R Nprev 1 = mainPiece Pr p R Nprev := (piece_succ Pr p R Nprev).2.1
    rw [hp1]
    have hshape0 : ∀ (j m : ℕ) (t : ℝ), t ∈ Icc t₁ B.τ →
        0 ≤ (c * Real.log p.N ^ c * envScale p R 1 t) *
        (c * Real.log p.N ^ c * lamPow p 1) ^ m *
          (rowG c j * (c * (L + bbar * B.sigma κ)) ^ j) := by
      intro j m t ht
      have henv : 0 ≤ envScale p R 1 t := (env_basic_pos p R hG hA 1 t (hera ht)).2.2.2
      have : 0 ≤ rowG c j := by unfold rowG; positivity
      positivity
    have hkey : ∀ (j : ℕ), ∀ t ∈ Icc t₁ B.τ, |p.thetaSeed| * ρR j t ≤
        (c * Real.log p.N ^ c * envScale p R 1 t) * (c * Real.log p.N ^ c * lamPow p 1) ^ 0 *
          (rowG c j * (c * (L + bbar * B.sigma κ)) ^ j) := by
      intro j t ht
      rw [pow_zero, mul_one, abs_of_pos hth, hρR, nodeRows_piece_aux_env1 p R t]
      have hgr : 0 ≤ R.growth t := (hA t (hera ht)).1
      have hCR : K.CR' ≤ c * Real.log p.N ^ c := by
        refine hG.CR'.trans ?_
        change Real.log p.N ^ Cg ≤ c * Real.log p.N ^ c
        have h1 : Real.log p.N ^ Cg ≤ Real.log p.N ^ c := Real.rpow_le_rpow_of_exponent_le hlog hCgc
        nlinarith
      have hr : rowG c₁ j ≤ rowG c j := pow_le_pow_left₀ (by linarith) hc1c _
      have hr0 : 0 ≤ rowG c j := by unfold rowG; positivity
      have hΘj : (L + bbar * B.sigma κ) ^ j ≤ (c * (L + bbar * B.sigma κ)) ^ j :=
        pow_le_pow_left₀ hΘ0 (le_mul_of_one_le_left hΘ0 hc1) j
      have h1 : rowG c₁ j * (L + bbar * B.sigma κ) ^ j ≤
          rowG c j * (c * (L + bbar * B.sigma κ)) ^ j :=
        mul_le_mul hr hΘj (by positivity) hr0
      have h2 : ‖R.Rhat t B.tIn (e 0)‖ ≤ (c * Real.log p.N ^ c) * R.growth t :=
        (hRe t ht).trans (mul_le_mul_of_nonneg_right hCR hgr)
      calc p.thetaSeed * (rowG c₁ j * (L + bbar * B.sigma κ) ^ j * ‖R.Rhat t B.tIn (e 0)‖)
          ≤ p.thetaSeed * ((rowG c j * (c * (L + bbar * B.sigma κ)) ^ j) *
            ((c * Real.log p.N ^ c) * R.growth t)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) hth.le
        _ = _ := by ring
    constructor
    · refine nodeRows_mono hmain.1 le_rfl le_rfl fun j _ m _ t ht ↦ ?_
      split_ifs with hcond
      · obtain ⟨hm0, -, -⟩ := hcond
        subst hm0
        exact hkey j t ht
      · exact hshape0 j m t ht
    · refine nodeRows_mono hmain.2 le_rfl le_rfl fun j _ m _ t ht ↦ ?_
      split_ifs with hcond
      · obtain ⟨hm0, -, -⟩ := hcond
        subst hm0
        exact mul_le_mul_of_nonneg_left (hkey j t ht) (abs_nonneg _)
      · exact mul_nonneg (abs_nonneg _) (hshape0 j m t ht)
  | succ n hn ih =>
    obtain ⟨cn, hcn2, Nn, hIH⟩ := ih
    exact nodeRows_piece_aux_step Pr β Cg n hn cn hcn2 Nn hIH

/-- Node rows of every piece of a layer after the ramp. For each `β` and `Cg` there are `c ≥ 2` and
a threshold `Nthr` with `c ≤ log Nthr` such that, for every layer above the threshold with
background time data of order `i` with rate `L` and amplitude generator rows `bbar L^a` on
`[t₁, τ]`, `t₁ ≥ t_in + 1/Nprev`, every piece `1 ≤ n ≤ M` and every `mt ≤ 2M + 3 + (M - n)(2M + 2)`,
the coefficients of piece `n` have node rows of order `i + 1` in time and `mt` in space, with size
`c (log N)^c envScale_n(t)`, inverse length `c (log N)^c N^(2β)` and rate `c (L + bbar σ)`, the
vorticity with the factor `|ν l|`. -/
theorem nodeRows_piece (Pr : Profiles) (β Cg : ℝ) :
    ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, c ≤ Real.log Nthr ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K i L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ) (q : Fin 2) (mt : ℕ), mt ≤
        2 * p.M + 3 + (p.M - n) * (2 * p.M + 2) →
        NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).th.g l q) (i + 1) mt
            (fun j m t ↦ (c * Real.log p.N ^ c * envScale p R n t) *
              (c * Real.log p.N ^ c * lamPow p 1) ^ m *
              (rowG c j * (c * (L + bbar * B.sigma κ)) ^ j)) ∧
          NodeTimeRows (Icc t₁ B.τ) ((piece Pr p R Nprev n).om.g l q) (i + 1) mt
            (fun j m t ↦ |B.nu κ p.N * l| * ((c * Real.log p.N ^ c * envScale p R n t) *
              (c * Real.log p.N ^ c * lamPow p 1) ^ m *
                (rowG c j * (c * (L + bbar * B.sigma κ)) ^ j))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨2, le_rfl, Real.exp 2, by rw [Real.log_exp], fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  set M₀ : ℕ := Nat.ceil (1 / β ^ 2)
  have hM₀1 : 1 ≤ M₀ := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  obtain ⟨c, hc2, Nthr, h⟩ := nodeRows_piece_aux Pr β Cg M₀ hM₀1
  refine ⟨c, hc2, max Nthr (Real.exp c), ?_, ?_⟩
  · have : Real.exp c ≤ max Nthr (Real.exp c) := le_max_right _ _
    calc c = Real.log (Real.exp c) := (Real.log_exp c).symm
      _ ≤ Real.log (max Nthr (Real.exp c)) := Real.log_le_log (Real.exp_pos c) this
  intro p hpβ hpN κ B R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB n hn1 hnM l q mt hmt
  have hM : p.M = M₀ := by
    change Nat.ceil (1 / p.β ^ 2) = M₀
    rw [hpβ]
  exact h p hpβ ((le_max_left _ _).trans hpN) R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB
      (hM ▸ le_rfl) n hn1
    (hM ▸ hnM) l q mt hmt

/-- Time rows of the jets of the pieces at the node, in plain form. Under the hypotheses of
`nodeRows_piece`, for every piece `1 ≤ n ≤ M`, every word `w` of length at most `2M + 3` and
`j' ≤ i + 1`, the `j'`-th time derivative of `∂^w` at the origin of a temperature coefficient of
piece `n` is at most `rowG c j' (log N)^c (L + bbar σ)^j' envScale_n(t) N^(2β|w|)`, and that of a
vorticity coefficient of harmonic `l` at most `ν l` times that. -/
theorem timeRows_nodeJets (Pr : Profiles) (β Cg : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ Nthr : ℝ, c ≤ Real.log Nthr ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K i L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ) (q : Fin 2) (w : List (Fin 2)),
        w.length ≤ 2 * p.M + 3 →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (fun s ↦
            iteratedPartialDeriv w ((piece Pr p R Nprev n).th.g l q s) 0) (Icc t₁ B.τ) t| ≤
          rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
            (envScale p R n t * lamPow p w.length) ∧
        |iteratedDerivWithin j' (fun s ↦
            iteratedPartialDeriv w ((piece Pr p R Nprev n).om.g l q s) 0) (Icc t₁ B.τ) t| ≤
          B.nu κ p.N * l * (rowG c j' * Real.log p.N ^ c * (L + bbar * B.sigma κ) ^ j' *
            (envScale p R n t * lamPow p w.length)) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, Real.exp 1, by rw [Real.log_exp], fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  set M₀ : ℕ := Nat.ceil (1 / β ^ 2)
  obtain ⟨c, hc2, Nthr, _, hP⟩ := nodeRows_piece Pr β Cg
  set k : ℕ := 2 * M₀ + 6 with hk
  set cs : ℝ := c ^ k with hcs
  have hc1 : 1 ≤ c := by linarith
  have hcs1 : 1 ≤ cs := one_le_pow₀ hc1
  refine ⟨cs, hcs1, max Nthr (Real.exp cs), ?_, ?_⟩
  · calc cs = Real.log (Real.exp cs) := (Real.log_exp cs).symm
      _ ≤ Real.log (max Nthr (Real.exp cs)) := Real.log_le_log (Real.exp_pos cs) (le_max_right _ _)
  intro p hpβ hpN κ B R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB n hn1 hnM l q w hw j' hj' t ht
  have hpN' : Nthr ≤ p.N := (le_max_left _ _).trans hpN
  have hM : p.M = M₀ := by
    change Nat.ceil (1 / p.β ^ 2) = M₀
    rw [hpβ]
  have hmt : 2 * p.M + 3 ≤ 2 * p.M + 3 + (p.M - n) * (2 * p.M + 2) := Nat.le_add_right _ _
  obtain ⟨hθ, hω⟩ := hP p hpβ hpN' R K Nprev hG hH hA i L hBT t₁ bbar ht₁ ht₁τ hB n hn1 hnM l q
      (2 * p.M + 3) hmt
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hG.N_ge
  have hlog : 1 ≤ Real.log p.N := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hG.N_ge
  have hlog0 : 0 < Real.log p.N := by linarith
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have henv : 0 ≤ envScale p R n t := (env_basic_pos p R hG hA n t (hera ht)).2.2.2
  have hν0 : 0 ≤ B.nu κ p.N := (env_basic_pos p R hG hA n t (hera ht)).2.2.1
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hB 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  have hΘ0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hlamm : lamPow p 1 ^ w.length = lamPow p w.length := by
    unfold lamPow; rw [← Real.rpow_mul_natCast hNpos.le]; ring_nf
  have hlam0 : 0 ≤ lamPow p 1 := by unfold lamPow; exact Real.rpow_nonneg hNpos.le _
  have hm : w.length ≤ 2 * M₀ + 3 := by rw [← hM]; exact hw
  have hkey : (c * Real.log p.N ^ c * envScale p R n t) *
      (c * Real.log p.N ^ c * lamPow p 1) ^ w.length *
      (rowG c j' * (c * (L + bbar * B.sigma κ)) ^ j') ≤
      rowG cs j' * Real.log p.N ^ cs * (L + bbar * B.sigma κ) ^ j' *
        (envScale p R n t * lamPow p w.length) := by
    rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast hlog0.le, ← hlamm]
    have hrow : c * c ^ w.length * c ^ j' * rowG c j' ≤ rowG cs j' := by
      unfold rowG
      rw [hcs, ← pow_mul, ← pow_succ', ← pow_add, ← pow_add]
      refine pow_le_pow_right₀ hc1 ?_
      have h4 : 4 ≤ (j' + 2) ^ 2 := by nlinarith
      have hj : j' ≤ (j' + 2) ^ 2 := by nlinarith
      nlinarith
    have hexp : Real.log p.N ^ c * Real.log p.N ^ (c * (w.length : ℕ)) ≤ Real.log p.N ^ cs := by
      rw [← Real.rpow_add hlog0]
      refine Real.rpow_le_rpow_of_exponent_le hlog ?_
      have hm' : (w.length : ℝ) ≤ 2 * M₀ + 3 := by exact_mod_cast hm
      have hc0 : 0 ≤ c := by linarith
      calc c + c * (w.length : ℝ) = c * (1 + w.length) := by ring
        _ ≤ c * (2 * M₀ + 4) := mul_le_mul_of_nonneg_left (by linarith) hc0
        _ ≤ c ^ k := by
            rw [hk, show 2 * M₀ + 6 = (2 * M₀ + 5) + 1 by omega, pow_succ]
            have h2 : (2 : ℝ) * M₀ + 4 ≤ 2 ^ (2 * M₀ + 5) := by
              have : ((2 * M₀ + 5 : ℕ) : ℝ) ≤ 2 ^ (2 * M₀ + 5) := by
                exact_mod_cast (Nat.lt_two_pow_self).le
              push_cast at this; linarith
            have h3 : (2 : ℝ) ^ (2 * M₀ + 5) ≤ c ^ (2 * M₀ + 5) :=
              pow_le_pow_left₀ (by norm_num) hc2 _
            nlinarith [pow_nonneg hc0 (2 * M₀ + 5)]
        _ = cs := by rw [hcs]
    have h0e : 0 ≤ envScale p R n t * lamPow p 1 ^ w.length := by positivity
    have hL0 : 0 ≤ Real.log p.N ^ c := Real.rpow_nonneg hlog0.le _
    have hLm : 0 ≤ Real.log p.N ^ (c * (w.length : ℕ)) := Real.rpow_nonneg hlog0.le _
    calc c * Real.log p.N ^ c * envScale p R n t *
          (c ^ w.length * Real.log p.N ^ (c * (w.length : ℕ)) * lamPow p 1 ^ w.length) *
          (rowG c j' * (c ^ j' * (L + bbar * B.sigma κ) ^ j'))
        = (c * c ^ w.length * c ^ j' * rowG c j') *
          (Real.log p.N ^ c * Real.log p.N ^ (c * (w.length : ℕ))) *
          (L + bbar * B.sigma κ) ^ j' * (envScale p R n t * lamPow p 1 ^ w.length) := by ring
      _ ≤ rowG cs j' * Real.log p.N ^ cs * (L + bbar * B.sigma κ) ^ j' *
          (envScale p R n t * lamPow p 1 ^ w.length) := by
          have hrs0 : 0 ≤ rowG cs j' := by unfold rowG; positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul hrow hexp (mul_nonneg hL0 hLm) hrs0) (pow_nonneg hΘ0 _)) h0e
  refine ⟨(hθ.2 w hw j' hj' t ht).trans hkey, (hω.2 w hw j' hj' t ht).trans ?_⟩
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hkey (by positivity)

/-- Leibniz bound for the `n`-th time derivative of a product of two smooth functions:
`|∂^n (f g)| ≤ ∑_i C(n, i) |∂^i f| |∂^(n - i) g|`. -/
theorem timeRows_siteGrad_corr_aux_prod {a b : ℝ} (hab : a < b) (f g : ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ f (Icc a b))
    (hg : ContDiffOn ℝ ∞ g (Icc a b)) (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    |iteratedDerivWithin n (fun s ↦ f s * g s) (Icc a b) t| ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * |iteratedDerivWithin i f (Icc a b) t| *
        |iteratedDerivWithin (n - i) g (Icc a b) t| := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have h := norm_iteratedFDerivWithin_mul_le (N := ((n : ℕ) : ℕ∞ω))
      (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top)) hU ht (n := n) le_rfl
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    Real.norm_eq_abs, Real.norm_eq_abs]

/-- Time rows of the correction of the site gradient. After the ramp, on `[t₁, τ]` with
`t₁ ≥ t_in + 1/Nprev`, the `j'`-th time derivative of `siteGrad θ_layer + Θ ξ`, the gradient of the
temperature of the layer at the site minus its main part `-Θ ξ`, is at most
`rowG c j' (L + bbar σ)^j' N^(-7β/4) growth(t) θ_seed |ξ|` for `j' ≤ i + 1`. Here `Θ` is the
temperature amplitude and `ξ` the wave vector of the layer. -/
theorem timeRows_siteGrad_corr (Pr : Profiles) (β Cg : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ Nthr : ℝ, c ≤ Real.log Nthr ∧ ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K i L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ siteGrad (thetaLayer Pr p R Nprev s) +
            R.Theta (ramp Pr B Nprev) p.thetaSeed s • R.xi p.N s) (Icc t₁ B.τ) t‖ ≤
          rowG c j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
            (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by
  classical
  by_cases hβ : 0 < β
  swap
  · exact ⟨1, le_rfl, Real.exp 1, by rw [Real.log_exp], fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩
  obtain ⟨c₁, hc₁, N₁, _, hNJ⟩ := timeRows_nodeJets Pr β Cg
  obtain ⟨c₂, hc₂, hSA⟩ := timeRows_siteAmps Pr
  obtain ⟨N₂, hSA'⟩ := hSA β Cg
  obtain ⟨N0, hsm0⟩ := piece_smooth Pr β Cg
  obtain ⟨Nj, hjs⟩ := piece_jointSmooth Pr β Cg
  obtain ⟨Mβ, hMβ⟩ : ∃ Mβ : ℕ, Mβ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = max (max c₁ c₂) 3 := ⟨_, rfl⟩
  have hc₀3 : 3 ≤ c₀ := by rw [hc₀]; exact le_max_right _ _
  have hc₀1 : 1 ≤ c₀ := by linarith
  have hc₁c₀ : c₁ ≤ c₀ := by rw [hc₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hc₂c₀ : c₂ ≤ c₀ := by rw [hc₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = c₀ ^ 3 := ⟨_, rfl⟩
  have hc₀c : c₀ ≤ c := by
    rw [hc]; calc c₀ = c₀ ^ 1 := (pow_one _).symm
      _ ≤ c₀ ^ 3 := pow_le_pow_right₀ hc₀1 (by norm_num)
  have hc1 : 1 ≤ c := hc₀1.trans hc₀c
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 2 * ((2 : ℝ) ^ Mβ + 1) * 2 * ((Mβ : ℝ) + 1) *
      (2 + 2 ^ Mβ * (3 * c₀ ^ 6)) := ⟨_, rfl⟩
  obtain ⟨Na, habs⟩ := polylog_absorb Kc c₁ (β / 4) (by positivity)
  refine ⟨c, hc1, max (max (max N₁ N₂) (max N0 Nj)) (max Na (Real.exp c)), ?_, ?_⟩
  · have hpos : 0 < Real.exp c := Real.exp_pos c
    calc c = Real.log (Real.exp c) := (Real.log_exp c).symm
      _ ≤ Real.log (max (max (max N₁ N₂) (max N0 Nj)) (max Na (Real.exp c))) :=
          Real.log_le_log hpos ((le_max_right _ _).trans (le_max_right _ _))
  intro p hpβ hpN κ B R K Nprev hG hS hA i L hBT t₁ bbar ht₁ ht₁τ hB j' hj' t ht
  have hN₁' : N₁ ≤ p.N :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hpN
  have hN₂' : N₂ ≤ p.N :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hpN
  have hN0' : N0 ≤ p.N :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hpN
  have hNj' : Nj ≤ p.N :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hpN
  have hNa' : Na ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hpN
  have hNpos : 0 < p.N := Real.exp_pos _
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := by
    have := Real.log_le_log (Real.exp_pos 1) hG.N_ge
    rwa [Real.log_exp] at this
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hM : p.M = Mβ := by rw [hMβ, LayerParams.M, hpβ]
  have hM1 : 1 ≤ p.M := by rw [hM, hMβ]; exact Nat.one_le_ceil_iff.2 (by positivity)
  have hNp : 0 < Nprev := zero_lt_one.trans_le hG.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hU : UniqueDiffOn ℝ (Icc t₁ B.τ) := uniqueDiffOn_Icc ht₁τ
  have htera : t ∈ Icc B.tIn B.τ := hera ht
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hB 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hLr0 : 0 ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar hσ; linarith
  have hLLr : L ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar hσ; linarith
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨GT, hGT⟩ : ∃ GT : ℝ, GT = R.growth t * p.thetaSeed := ⟨_, rfl⟩
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have hGT0 : 0 ≤ GT := by rw [hGT]; exact mul_nonneg (hA t htera).1 hth.le
  have hxi_eq : ∀ s, R.xi p.N s = p.N • R.xiN s := fun s ↦ rfl
  have hξn : 1 ≤ 2 * ‖R.xi p.N t‖ / p.N := by
    have h1 := (hS.stretch t htera).1
    have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
    have hx : ‖R.xi p.N t‖ = p.N * ‖R.xiN t‖ := by
      rw [hxi_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
    rw [hx, show 2 * (p.N * ‖R.xiN t‖) / p.N = 2 * ‖R.xiN t‖ by field_simp]
    linarith [h2.trans h1]
  have hNJ' := hNJ p hpβ hN₁' R K Nprev hG hS hA i L hBT t₁ bbar ht₁ ht₁τ hB
  obtain ⟨⟨hξC, -⟩, hξrows⟩ := hSA' p hpβ hN₂' R K Nprev hG hS hA i L hBT t₁ bbar ht₁ ht₁τ hB
  have hjs' := hjs p hpβ hNj' R K Nprev hG hS
  have hes : ∀ jj, envScale p R (jj + 2) t ≤ GT * p.N ^ (-(2 * p.β)) := fun jj ↦ by
    rw [hGT]; unfold envScale
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hA t htera).1 hth.le)
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have : (1 : ℝ) ≤ (((jj + 2 : ℕ) : ℝ) - 1) := by push_cast; linarith
    have h2 : 2 * p.β * 1 ≤ 2 * p.β * (((jj + 2 : ℕ) : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left this (by have := p.β_pos; positivity)
    linarith
  have hes0 : ∀ jj, 0 ≤ envScale p R (jj + 2) t := fun jj ↦ by
    unfold envScale; exact mul_nonneg (mul_nonneg (hA t htera).1 hth.le)
        (Real.rpow_nonneg hNpos.le _)
  have hNN : p.N ^ (-(2 * p.β)) * p.N ^ (2 * p.β) = 1 := by rw [← Real.rpow_add hNpos]; simp
  have hNinv : GT ≤ GT * p.N ^ (-(2 * p.β)) * (2 * ‖R.xi p.N t‖) := by
    have h1 : p.N⁻¹ ≤ p.N ^ (-(2 * p.β)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [p.β_le])
    have h2 : 1 ≤ p.N ^ (-(2 * p.β)) * (2 * ‖R.xi p.N t‖) := by
      calc (1 : ℝ) ≤ 2 * ‖R.xi p.N t‖ / p.N := hξn
        _ = p.N⁻¹ * (2 * ‖R.xi p.N t‖) := by ring
        _ ≤ p.N ^ (-(2 * p.β)) * (2 * ‖R.xi p.N t‖) := mul_le_mul_of_nonneg_right h1 (by positivity)
    calc GT = GT * 1 := (mul_one _).symm
      _ ≤ GT * (p.N ^ (-(2 * p.β)) * (2 * ‖R.xi p.N t‖)) := mul_le_mul_of_nonneg_left h2 hGT0
      _ = GT * p.N ^ (-(2 * p.β)) * (2 * ‖R.xi p.N t‖) := by ring
  obtain ⟨cf, hcf⟩ : ∃ cf : ℕ → ℕ → Fin 2 → Fin 2 → ℝ → ℝ, cf = fun jj l q ii s ↦
      iteratedPartialDeriv [ii] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0 *
        Real.sin (Analysis.slotPhase q) +
      (Real.cos (Analysis.slotPhase q) * l) *
        (iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0 * R.xi p.N s ii) :=
          ⟨_, rfl⟩
  obtain ⟨Tb, hTb⟩ : ∃ Tb : ℝ, Tb = (2 + 2 ^ Mβ * (3 * c₀ ^ 6)) * (rowG c j' * Real.log p.N ^ c₁ *
      (L + bbar * B.sigma κ) ^ j' * (GT * p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖)) := ⟨_, rfl⟩
  have hTb0 : 0 ≤ Tb := by
    rw [hTb]; have : 0 ≤ rowG c j' := by unfold rowG; positivity
    positivity
  have hmode : ∀ jj, jj + 2 ≤ p.M → ∀ (l : ℕ) (q : Fin 2), l ≤ 2 ^ Mβ → ∀ ii : Fin 2,
      ContDiffOn ℝ ∞ (cf jj l q ii) (Icc t₁ B.τ) ∧
      |iteratedDerivWithin j' (cf jj l q ii) (Icc t₁ B.τ) t| ≤ Tb := by
    intro jj hjj l q hl ii
    have hpos : 1 ≤ jj + 2 := by omega
    obtain ⟨hgs, -, -, -⟩ := hjs' (jj + 2) hpos l q
    have hA : ContDiffOn ℝ ∞ (fun s ↦
        iteratedPartialDeriv [ii] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0) (Icc t₁ B.τ) := by
      have h := (Kit.iterPartial_slice_contDiffOn _ B.tIn B.τ hgs [ii]).1
      have hmap : ContDiff ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) :=
        contDiff_id.prodMk contDiff_const
      exact (h.comp hmap.contDiffOn (fun s hs ↦ ⟨hs, mem_univ _⟩)).mono hera
    have hBf : ContDiffOn ℝ ∞ (fun s ↦
        iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0) (Icc t₁ B.τ) := by
      have h := (Kit.iterPartial_slice_contDiffOn _ B.tIn B.τ hgs []).1
      have hmap : ContDiff ℝ ∞ (fun s : ℝ ↦ ((s, (0 : R2)) : ℝ × R2)) :=
        contDiff_id.prodMk contDiff_const
      exact (h.comp hmap.contDiffOn (fun s hs ↦ ⟨hs, mem_univ _⟩)).mono hera
    have hΞ : ContDiffOn ℝ ∞ (fun s ↦ R.xi p.N s ii) (Icc t₁ B.τ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) ii).contDiff.comp_contDiffOn hξC
    have hBΞ : ContDiffOn ℝ ∞ (fun s ↦
        iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0 * R.xi p.N s ii)
        (Icc t₁ B.τ) := hBf.mul hΞ
    have hsmooth : ContDiffOn ℝ ∞ (cf jj l q ii) (Icc t₁ B.τ) := by
      rw [hcf]; exact (hA.mul contDiffOn_const).add (contDiffOn_const.mul hBΞ)
    refine ⟨hsmooth, ?_⟩
    have hArow := (hNJ' (jj + 2) hpos hjj l q [ii] (by simp) j' hj' t ht).1
    have hBrow : ∀ a ≤ j', |iteratedDerivWithin a (fun s ↦
        iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0)
        (Icc t₁ B.τ) t| ≤ rowG c₁ a * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ a *
          envScale p R (jj + 2) t := by
      intro a ha
      have h := (hNJ' (jj + 2) hpos hjj l q [] (by simp) a (ha.trans hj') t ht).1
      have hl0 : lamPow p ([] : List (Fin 2)).length = 1 := by unfold lamPow; simp
      rw [hl0, mul_one] at h
      exact h
    have hΞrow : ∀ a ≤ j', |iteratedDerivWithin a (fun s ↦ R.xi p.N s ii) (Icc t₁ B.τ) t| ≤
        rowG c₂ a * L ^ a * ‖R.xi p.N t‖ := by
      intro a ha
      rw [duhamelNodeVec_rows_aux_coord ht₁τ _ hξC ii a ht]
      exact (abs_apply_le_norm _ ii).trans ((hξrows a (ha.trans hj') t ht).1)
    have hsplit : iteratedDerivWithin j' (cf jj l q ii) (Icc t₁ B.τ) t =
        iteratedDerivWithin j' (fun s ↦
          iteratedPartialDeriv [ii] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0) (Icc t₁ B.τ) t *
          Real.sin (Analysis.slotPhase q) +
        (Real.cos (Analysis.slotPhase q) * l) * iteratedDerivWithin j'
          (fun s ↦ iteratedPartialDeriv []
            ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0 * R.xi p.N s ii) (Icc t₁ B.τ) t := by
      rw [hcf]
      have h1 : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦
          iteratedPartialDeriv [ii] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0 *
          Real.sin (Analysis.slotPhase q)) (Icc t₁ B.τ) t := ((hA.mul contDiffOn_const) t ht).of_le
            (by exact_mod_cast le_top)
      have h2 : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ (Real.cos (Analysis.slotPhase q) * l) *
          (iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0 * R.xi p.N s ii))
            (Icc t₁ B.τ) t :=
        ((contDiffOn_const.mul hBΞ) t ht).of_le (by exact_mod_cast le_top)
      rw [iteratedDerivWithin_fun_add ht hU h1 h2,
        iteratedDerivWithin_mul_const ht hU ((hA t ht).of_le (by exact_mod_cast le_top)),
        iteratedDerivWithin_const_mul ht hU _ ((hBΞ t ht).of_le (by exact_mod_cast le_top))]
    have hprod := timeRows_siteGrad_corr_aux_prod ht₁τ _ _ hBf hΞ j' ht
    have hE := hes jj
    have hE0 := hes0 jj
    have hconv : ∑ a ∈ Finset.range (j' + 1), (j'.choose a : ℝ) *
        |iteratedDerivWithin a (fun s ↦
            iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0) (Icc t₁ B.τ) t| *
        |iteratedDerivWithin (j' - a) (fun s ↦ R.xi p.N s ii) (Icc t₁ B.τ) t| ≤
        (Real.log p.N ^ c₁ * envScale p R (jj + 2) t * ‖R.xi p.N t‖) *
          (3 * c₀ ^ 6 * (rowG c₀ j' * (L + bbar * B.sigma κ) ^ j')) := by
      have hterm : ∀ a ∈ Finset.range (j' + 1), (j'.choose a : ℝ) *
          |iteratedDerivWithin a (fun s ↦
              iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0)
              (Icc t₁ B.τ) t| *
          |iteratedDerivWithin (j' - a) (fun s ↦ R.xi p.N s ii) (Icc t₁ B.τ) t| ≤
          (Real.log p.N ^ c₁ * envScale p R (jj + 2) t * ‖R.xi p.N t‖) *
            ((j'.choose a : ℝ) * (rowG c₀ a * (L + bbar * B.sigma κ) ^ a) *
              (rowG c₀ (j' - a) * (L + bbar * B.sigma κ) ^ (j' - a))) := by
        intro a ha
        have ha' : a ≤ j' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have h1 := hBrow a ha'
        have h2 := hΞrow (j' - a) (by omega)
        have h1' : |iteratedDerivWithin a (fun s ↦
            iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0) (Icc t₁ B.τ) t| ≤
            rowG c₀ a * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ a * envScale p R (jj + 2) t :=
          h1.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (timeRows_solOp_aux_rowG_mono hc₁ hc₁c₀ a) (Real.rpow_nonneg hlog0 _))
              (pow_nonneg hLr0 _)) hE0)
        have h2' : |iteratedDerivWithin (j' - a) (fun s ↦ R.xi p.N s ii) (Icc t₁ B.τ) t| ≤
            rowG c₀ (j' - a) * (L + bbar * B.sigma κ) ^ (j' - a) * ‖R.xi p.N t‖ :=
          h2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul (timeRows_solOp_aux_rowG_mono hc₂ hc₂c₀ _)
            (pow_le_pow_left₀ hL0 hLLr _) (pow_nonneg hL0 _) (by unfold rowG; positivity))
              (norm_nonneg _))
        have h0 : 0 ≤ (j'.choose a : ℝ) := Nat.cast_nonneg _
        have hr0a : 0 ≤ rowG c₀ a := by unfold rowG; positivity
        calc (j'.choose a : ℝ) *
              |iteratedDerivWithin a (fun s ↦
                  iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0)
                  (Icc t₁ B.τ) t| *
              |iteratedDerivWithin (j' - a) (fun s ↦ R.xi p.N s ii) (Icc t₁ B.τ) t|
            ≤ (j'.choose a : ℝ) * (rowG c₀ a * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ a *
                  envScale p R (jj + 2) t) *
                (rowG c₀ (j' - a) * (L + bbar * B.sigma κ) ^ (j' - a) * ‖R.xi p.N t‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1' h0) h2' (abs_nonneg _) (by positivity)
          _ = _ := by ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact rowG_conv (by linarith) hLr0 le_rfl hLr0 le_rfl j'
    have hsin : |Real.sin (Analysis.slotPhase q)| ≤ 1 := Real.abs_sin_le_one _
    have hcos : |Real.cos (Analysis.slotPhase q)| ≤ 1 := Real.abs_cos_le_one _
    have hl' : (l : ℝ) ≤ 2 ^ Mβ := by exact_mod_cast hl
    have hrow0 : 0 ≤ rowG c j' := by unfold rowG; positivity
    have hrow1 : rowG c₁ j' ≤ rowG c j' := timeRows_solOp_aux_rowG_mono hc₁ (hc₁c₀.trans hc₀c) j'
    have hrow2 : 3 * c₀ ^ 6 * rowG c₀ j' ≤ 3 * c₀ ^ 6 * rowG c j' :=
      mul_le_mul_of_nonneg_left (timeRows_solOp_aux_rowG_mono hc₀1 hc₀c j') (by positivity)
    have hlam1 : lamPow p ([ii] : List (Fin 2)).length = p.N ^ (2 * p.β) := by unfold lamPow; simp
    have hTA : |iteratedDerivWithin j' (fun s ↦
        iteratedPartialDeriv [ii] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0) (Icc t₁ B.τ) t *
          Real.sin (Analysis.slotPhase q)| ≤
        2 * (rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
          (GT * p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖)) := by
      rw [abs_mul]
      rw [hlam1] at hArow
      have hElam : envScale p R (jj + 2) t * p.N ^ (2 * p.β) ≤ GT := by
        calc envScale p R (jj + 2) t * p.N ^ (2 * p.β) ≤
              GT * p.N ^ (-(2 * p.β)) * p.N ^ (2 * p.β) :=
            mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg hNpos.le _)
          _ = GT := by rw [mul_assoc, hNN, mul_one]
      have h1 : |iteratedDerivWithin j' (fun s ↦
          iteratedPartialDeriv [ii] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0) (Icc t₁ B.τ) t| ≤
          rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' * GT := by
        refine hArow.trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hrow1 (Real.rpow_nonneg hlog0 _))
          (pow_nonneg hLr0 _)) hElam (by positivity) (by positivity)
      calc |iteratedDerivWithin j' (fun s ↦
            iteratedPartialDeriv [ii] ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0)
            (Icc t₁ B.τ) t| *
            |Real.sin (Analysis.slotPhase q)|
          ≤ (rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' * GT) * 1 :=
              mul_le_mul h1 hsin (abs_nonneg _) (by positivity)
        _ ≤ (rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j') *
            (GT * p.N ^ (-(2 * p.β)) * (2 * ‖R.xi p.N t‖)) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hNinv (by positivity)
        _ = 2 * (rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
            (GT * p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖)) := by
            linarith
    have hTB : |(Real.cos (Analysis.slotPhase q) * l) * iteratedDerivWithin j'
          (fun s ↦ iteratedPartialDeriv []
            ((piece Pr p R Nprev (jj + 2)).th.g l q s) 0 * R.xi p.N s ii) (Icc t₁ B.τ) t| ≤
        (2 ^ Mβ * (3 * c₀ ^ 6)) *
          (rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
            (GT * p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖)) := by
      rw [abs_mul, abs_mul, Nat.abs_cast]
      have h1 := hprod.trans hconv
      have h2 : Real.log p.N ^ c₁ * envScale p R (jj + 2) t * ‖R.xi p.N t‖ *
          (3 * c₀ ^ 6 * (rowG c₀ j' * (L + bbar * B.sigma κ) ^ j')) ≤
          (3 * c₀ ^ 6) * (rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
            (GT * p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖)) := by
        have := Real.rpow_nonneg hlog0 c₁
        have hr : rowG c₀ j' ≤ rowG c j' := timeRows_solOp_aux_rowG_mono hc₀1 hc₀c j'
        have : 0 ≤ rowG c₀ j' := by unfold rowG; positivity
        calc Real.log p.N ^ c₁ * envScale p R (jj + 2) t * ‖R.xi p.N t‖ * (3 * c₀ ^ 6 *
            (rowG c₀ j' * (L + bbar * B.sigma κ) ^ j'))
            = (3 * c₀ ^ 6) * (rowG c₀ j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
              (envScale p R (jj + 2) t * ‖R.xi p.N t‖)) := by
              linarith
          _ ≤ (3 * c₀ ^ 6) * (rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
              (GT * p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hlog0 _))
                (pow_nonneg hLr0 _)) (mul_le_mul_of_nonneg_right hE (norm_nonneg _)) (by positivity)
                  (by positivity)
      calc |Real.cos (Analysis.slotPhase q)| * (l : ℝ) *
            |iteratedDerivWithin j' (fun s ↦
                iteratedPartialDeriv [] ((piece Pr p R Nprev (jj + 2)).th.g l q s)
                0 * R.xi p.N s ii)
              (Icc t₁ B.τ) t|
          ≤ 1 * 2 ^ Mβ * ((3 * c₀ ^ 6) *
              (rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
                (GT * p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖))) :=
            mul_le_mul (mul_le_mul hcos hl' (Nat.cast_nonneg _) zero_le_one) (h1.trans h2)
                (abs_nonneg _) (by positivity)
        _ = _ := by ring
    rw [hsplit, hTb]
    refine (abs_add_le _ _).trans ?_
    calc _ ≤ 2 * (rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
          (GT * p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖)) +
        (2 ^ Mβ * (3 * c₀ ^ 6)) * (rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
          (GT * p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖)) :=
          add_le_add hTA hTB
      _ = _ := by ring
  obtain ⟨sset, hsset⟩ : ∃ sset : ℕ → Finset (ℕ × Fin 2),
      sset = fun jj ↦ Finset.range ((piece Pr p R Nprev (jj + 2)).th.L + 1) ×ˢ Finset.univ :=
        ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → R2, Φ = fun s ↦ ∑ jj ∈ Finset.range (p.M - 1), ∑ lq ∈ sset jj,
      (cf jj lq.1 lq.2 0 s • e 0 + cf jj lq.1 lq.2 1 s • e 1) := ⟨_, rfl⟩
  have hident : Set.EqOn (fun s ↦
      siteGrad (thetaLayer Pr p R Nprev s) + R.Theta (ramp Pr B Nprev) p.thetaSeed s • R.xi p.N s)
      Φ (Icc t₁ B.τ) := by
    intro s hs
    have hsera : s ∈ Icc B.tIn B.τ := hera hs
    have hodd : ∀ x, R.X s (-x) = -R.X s x := (hS.phaseHX s hsera).odd
    have hsm := hsm0 p hpβ hN0' R K Nprev hG hS
    have hXd : Differentiable ℝ (R.X s) := (uLayer_decay_X_aux R s).differentiable (by simp)
    obtain ⟨hmain_d, hmain⟩ := siteGrad_main_piece Pr p R Nprev s hodd
    have hmodeS : ∀ jj, jj + 2 ≤ p.M → ∀ (lq : ℕ × Fin 2),
        Differentiable ℝ (fun y ↦
          (piece Pr p R Nprev (jj + 2)).th.g lq.1 lq.2 s y *
          Real.sin (Pres2.phase R.X p.N lq.1 lq.2 s y)) ∧
        siteGrad (fun y ↦ (piece Pr p R Nprev (jj + 2)).th.g lq.1 lq.2 s y *
          Real.sin (Pres2.phase R.X p.N lq.1 lq.2 s y)) =
          cf jj lq.1 lq.2 0 s • e 0 + cf jj lq.1 lq.2 1 s • e 1 := by
      intro jj _ lq
      have hpos : 1 ≤ jj + 2 := by omega
      obtain ⟨⟨hgs, -⟩, -, -⟩ := hsm (jj + 2) hpos s hsera lq.1 lq.2
      have hgd : Differentiable ℝ ((piece Pr p R Nprev (jj + 2)).th.g lq.1 lq.2 s) :=
        hgs.differentiable (by simp)
      have hsd : Differentiable ℝ (fun y ↦ Real.sin (Pres2.phase R.X p.N lq.1 lq.2 s y)) := by
        unfold Pres2.phase; exact ((hXd.const_mul _).add_const _).sin
      refine ⟨hgd.mul hsd, ?_⟩
      have hc : ∀ ii : Fin 2, pd ii (fun y ↦ (piece Pr p R Nprev (jj + 2)).th.g lq.1 lq.2 s y *
          Real.sin (Pres2.phase R.X p.N lq.1 lq.2 s y)) 0 = cf jj lq.1 lq.2 ii s := by
        intro ii
        rw [pd_mul_sin_phase_zero R p.N s hodd lq.1 lq.2 (hgd 0) ii, hcf]
        have hx : p.N * R.xiN s ii = R.xi p.N s ii := by rw [hxi_eq]; simp
        change _ = ∂[ii] ((piece Pr p R Nprev (jj + 2)).th.g lq.1 lq.2 s) 0 *
            Real.sin (Analysis.slotPhase lq.2) +
          Real.cos (Analysis.slotPhase lq.2) * lq.1 *
            ((piece Pr p R Nprev (jj + 2)).th.g lq.1 lq.2 s 0 * R.xi p.N s ii)
        rw [← hx]
        unfold pd PDE.partialDeriv
        change _ = fderiv ℝ ((piece Pr p R Nprev (jj + 2)).th.g lq.1 lq.2 s) 0 (e ii) * _ + _
        ring
      unfold siteGrad
      rw [hc 0, hc 1]
    have hlayer : thetaLayer Pr p R Nprev s =
        fun y ↦ Pres2.realTh R.X p.N (piece Pr p R Nprev 1) s y + ∑ jj ∈ Finset.range (p.M - 1),
          Pres2.realTh R.X p.N (piece Pr p R Nprev (jj + 2)) s y := by
      funext y
      unfold thetaLayer
      rw [Finset.sum_range_succ']
      have hz : Pres2.realTh R.X p.N (piece Pr p R Nprev 0) s y = 0 := by
        simp [piece, pieceFam, Pres2.realTh, Pres2.zero, Analysis.Pres.zero]
      rw [hz, add_zero]
      have hrange : Finset.range p.M = Finset.range (p.M - 1 + 1) := by rw [Nat.sub_add_cancel hM1]
      rw [hrange, Finset.sum_range_succ']
      simp only [add_assoc, Nat.reduceAdd, zero_add]
      ring
    have hF : ∀ jj ∈ Finset.range (p.M - 1),
        Differentiable ℝ (Pres2.realTh R.X p.N (piece Pr p R Nprev (jj + 2)) s) ∧
        siteGrad (Pres2.realTh R.X p.N (piece Pr p R Nprev (jj + 2)) s) =
          ∑ lq ∈ sset jj, (cf jj lq.1 lq.2 0 s • e 0 + cf jj lq.1 lq.2 1 s • e 1) := by
      intro jj hjj
      have hjj2 : jj + 2 ≤ p.M := by have := Finset.mem_range.1 hjj; omega
      have hFeq : Pres2.realTh R.X p.N (piece Pr p R Nprev (jj + 2)) s = fun y ↦ ∑ lq ∈ sset jj,
          (piece Pr p R Nprev (jj + 2)).th.g lq.1 lq.2 s y *
            Real.sin (Pres2.phase R.X p.N lq.1 lq.2 s y) := by
        funext y; simp only [Pres2.realTh, hsset, Finset.sum_product]
      rw [hFeq]
      obtain ⟨hdiff, hsg⟩ := siteGrad_finset_sum (sset jj) _ (fun lq _ ↦
          (hmodeS jj hjj2 lq).1)
      exact ⟨hdiff, hsg.trans (Finset.sum_congr rfl fun lq _ ↦ (hmodeS jj hjj2 lq).2)⟩
    obtain ⟨hdS, hsgS⟩ := siteGrad_finset_sum (Finset.range (p.M - 1))
      (fun jj ↦ Pres2.realTh R.X p.N (piece Pr p R Nprev (jj + 2)) s) (fun jj hjj ↦ (hF jj hjj).1)
    change siteGrad (thetaLayer Pr p R Nprev s) + R.Theta (ramp Pr B Nprev) p.thetaSeed s •
        R.xi p.N s = Φ s
    rw [hlayer, siteGrad_add (hmain_d 0) (hdS 0), hmain, hsgS, hΦ]
    simp only [neg_smul, neg_add_cancel_comm]
    exact Finset.sum_congr rfl fun jj hjj ↦ (hF jj hjj).2
  rw [iteratedDerivWithin_congr hident ht, hΦ]
  have hcfW : ∀ jj ∈ Finset.range (p.M - 1), ∀ lq ∈ sset jj, ∀ ii : Fin 2,
      ContDiffOn ℝ ∞ (cf jj lq.1 lq.2 ii) (Icc t₁ B.τ) ∧
      |iteratedDerivWithin j' (cf jj lq.1 lq.2 ii) (Icc t₁ B.τ) t| ≤ Tb := by
    intro jj hjj lq hlq ii
    have hjj2 : jj + 2 ≤ p.M := by have := Finset.mem_range.1 hjj; omega
    have hl : lq.1 ≤ 2 ^ Mβ := by
      have h1 := Finset.mem_range.1 (Finset.mem_product.1 (by rw [hsset] at hlq; exact hlq)).1
      obtain ⟨hLth, -⟩ := piece_bands Pr p R Nprev (jj + 2) (by omega)
      have : (piece Pr p R Nprev (jj + 2)).th.L ≤ 2 ^ Mβ :=
        hLth.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    exact hmode jj hjj2 lq.1 lq.2 hl ii
  have hmodeW : ∀ jj ∈ Finset.range (p.M - 1), ∀ lq ∈ sset jj,
      ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ cf jj lq.1 lq.2 0 s • e 0 + cf jj lq.1 lq.2 1 s • e 1)
        (Icc t₁ B.τ) t ∧
      ‖iteratedDerivWithin j' (fun s ↦ cf jj lq.1 lq.2 0 s • e 0 + cf jj lq.1 lq.2 1 s • e 1)
        (Icc t₁ B.τ) t‖ ≤ 2 * Tb := by
    intro jj hjj lq hlq
    obtain ⟨h0s, h0b⟩ := hcfW jj hjj lq hlq 0
    obtain ⟨h1s, h1b⟩ := hcfW jj hjj lq hlq 1
    have h0w : ContDiffWithinAt ℝ (j' : ℕ) (cf jj lq.1 lq.2 0) (Icc t₁ B.τ) t :=
      (h0s t ht).of_le (by exact_mod_cast le_top)
    have h1w : ContDiffWithinAt ℝ (j' : ℕ) (cf jj lq.1 lq.2 1) (Icc t₁ B.τ) t :=
      (h1s t ht).of_le (by exact_mod_cast le_top)
    have hs0 : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ cf jj lq.1 lq.2 0 s • (e 0 : R2))
        (Icc t₁ B.τ) t :=
      h0w.smul contDiffWithinAt_const
    have hs1 : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ cf jj lq.1 lq.2 1 s • (e 1 : R2))
        (Icc t₁ B.τ) t :=
      h1w.smul contDiffWithinAt_const
    refine ⟨hs0.add hs1, ?_⟩
    rw [iteratedDerivWithin_fun_add ht hU hs0 hs1,
      iteratedDerivWithin_smul_const ht hU h0w, iteratedDerivWithin_smul_const ht hU h1w]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have he0 : ‖(e 0 : R2)‖ = 1 := by simp [e]
    have he1 : ‖(e 1 : R2)‖ = 1 := by simp [e]
    rw [he0, he1, mul_one, mul_one]
    linarith
  rw [iteratedDerivWithin_fun_sum ht hU (fun jj hjj ↦ ContDiffWithinAt.sum fun lq hlq ↦
      (hmodeW jj hjj lq hlq).1)]
  refine (norm_sum_le _ _).trans ?_
  have hinner : ∀ jj ∈ Finset.range (p.M - 1),
      ‖iteratedDerivWithin j' (fun s ↦
        ∑ lq ∈ sset jj, (cf jj lq.1 lq.2 0 s • e 0 + cf jj lq.1 lq.2 1 s • e 1)) (Icc t₁ B.τ) t‖ ≤
        ((2 : ℝ) ^ Mβ + 1) * 2 * (2 * Tb) := by
    intro jj hjj
    have hjj2 : jj + 2 ≤ p.M := by have := Finset.mem_range.1 hjj; omega
    rw [iteratedDerivWithin_fun_sum ht hU (fun lq hlq ↦ (hmodeW jj hjj lq hlq).1)]
    refine (norm_sum_le _ _).trans ?_
    have hcard : ((sset jj).card : ℝ) ≤ (2 ^ Mβ + 1) * 2 := by
      rw [hsset]
      simp only [Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
      obtain ⟨hLth, -⟩ := piece_bands Pr p R Nprev (jj + 2) (by omega)
      have : (piece Pr p R Nprev (jj + 2)).th.L + 1 ≤ 2 ^ Mβ + 1 :=
        Nat.succ_le_succ (hLth.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      exact_mod_cast Nat.mul_le_mul_right 2 this
    calc ∑ lq ∈ sset jj, ‖iteratedDerivWithin j' (fun s ↦
          cf jj lq.1 lq.2 0 s • e 0 + cf jj lq.1 lq.2 1 s • e 1) (Icc t₁ B.τ) t‖
        ≤ ∑ lq ∈ sset jj, 2 * Tb := Finset.sum_le_sum fun lq hlq ↦ (hmodeW jj hjj lq hlq).2
      _ = (sset jj).card * (2 * Tb) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ Mβ + 1) * 2 * (2 * Tb) := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hcount : ((Finset.range (p.M - 1)).card : ℝ) ≤ Mβ + 1 := by
    rw [Finset.card_range]
    have : p.M - 1 ≤ Mβ + 1 := by omega
    exact_mod_cast this
  have htot : ∑ jj ∈ Finset.range (p.M - 1),
      ‖iteratedDerivWithin j' (fun s ↦
        ∑ lq ∈ sset jj, (cf jj lq.1 lq.2 0 s • e 0 + cf jj lq.1 lq.2 1 s • e 1)) (Icc t₁ B.τ) t‖ ≤
      Kc * (rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
        (GT * p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖)) := by
    calc _ ≤ ∑ jj ∈ Finset.range (p.M - 1),
          ((2 : ℝ) ^ Mβ + 1) * 2 * (2 * Tb) := Finset.sum_le_sum hinner
      _ = (Finset.range (p.M - 1)).card * (((2 : ℝ) ^ Mβ + 1) * 2 * (2 * Tb)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Mβ + 1) * (((2 : ℝ) ^ Mβ + 1) * 2 * (2 * Tb)) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = Kc * (rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
          (GT * p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖)) := by
          rw [hKc, hTb]; ring
  refine htot.trans ?_
  have habs' := habs p.N hNa'
  rw [← hpβ] at habs'
  have hexp : p.N ^ (p.β / 4) * p.N ^ (-(2 * p.β)) = p.N ^ (-(7 / 4 * p.β)) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  have hrow0 : 0 ≤ rowG c j' := by unfold rowG; positivity
  calc Kc * (rowG c j' * Real.log p.N ^ c₁ * (L + bbar * B.sigma κ) ^ j' *
      (GT * p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖))
      = (Kc * Real.log p.N ^ c₁) *
        (rowG c j' * (L + bbar * B.sigma κ) ^ j' * (GT * p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖)) := by
        ring
    _ ≤ p.N ^ (p.β / 4) * (rowG c j' * (L + bbar * B.sigma κ) ^ j' *
        (GT * p.N ^ (-(2 * p.β)) * ‖R.xi p.N t‖)) :=
        mul_le_mul_of_nonneg_right habs' (by positivity)
    _ = rowG c j' * (L + bbar * B.sigma κ) ^ j' * (p.N ^ (p.β / 4) * p.N ^ (-(2 * p.β))) *
        (GT * ‖R.xi p.N t‖) := by ring
    _ = rowG c j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
        (R.growth t * p.thetaSeed * ‖R.xi p.N t‖) := by
        rw [hexp, hGT]

end Layer
end BoussinesqBlowup
