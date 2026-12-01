/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Leaves.R06
import AffineCore.Gauge.Proofs.AngleGapHighStage
import AffineCore.Gauge.Proofs.CovectorLogHighStage
import AffineCore.Skeleton.Framework.StageAux.RecoverSCompactFrameCapOfLetters
import CAS.CEGA

/-!
# Proposition 4.11, row E1: the integrated weights on the diagonal

At `j = q`, the source size `SV q` plus the integrated weights `∑_{j ≤ q} ampV l q j`, divided by
`X_q`, is at most `ρ` times the E1 weight `ampE1 q q = s_q` (`AngleGapLowStageStatement.proof`).
Every size is bounded by a power of the letter gauge `G` (`V18GB`), and the numerator by
`G^8 s_q X_q`.
-/

public section

noncomputable section

namespace AffineCore

namespace AngleGapLowStageStatement

open MasterRun TimeRegularity

/-- Two quantities at most `G^a E` add up to at most `G^b E` when `b ≥ a + 1` and `G ≥ 2`. -/
private theorem v18_add_le_powE {G E x y : ℝ} {a b : ℕ} (hG : 2 ≤ G) (hE : 0 ≤ E)
    (hx : x ≤ G ^ a * E) (hy : y ≤ G ^ a * E) (hab : a + 1 ≤ b) : x + y ≤ G ^ b * E := by
  have h0 : 0 ≤ G ^ a * E := mul_nonneg (pow_nonneg (zero_le_two.trans hG) a) hE
  calc x + y ≤ G ^ a * E + G ^ a * E := add_le_add hx hy
    _ = 2 * (G ^ a * E) := by ring
    _ ≤ G * (G ^ a * E) := mul_le_mul_of_nonneg_right hG h0
    _ = G ^ (a + 1) * E := by ring
    _ ≤ G ^ b * E := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans hG) hab) hE

/-- `G^a E ≤ G^b E` for `a ≤ b` and `G ≥ 1`. -/
private theorem v18_le_powE_mono {G E x : ℝ} {a b : ℕ} (hG : 1 ≤ G) (hE : 0 ≤ E)
    (hx : x ≤ G ^ a * E) (hab : a ≤ b) : x ≤ G ^ b * E :=
  hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG hab) hE)

/-- The gauge bounds of a run: `G ≥ 2`, `G` dominates `C_W`, `C_ϑ`, `cSharpTheta` and `1 + 4ε`, and
`ε G^8 ≤ 1` with `ε ≥ 0`. -/
def V18GB (run : MasterRun) (G : ℝ) : Prop :=
  2 ≤ G ∧ run.W.CW ≤ G ∧ run.W.Cvth ≤ G ∧ TimeRegularity.cSharpTheta run.W ≤ G ∧ 1 +
      4 * run.eps ≤ G ∧
    run.eps * G ^ 8 ≤ 1 ∧ 0 ≤ run.eps

/-- `G ≥ 2`. -/
private theorem V18GB.v18_two_le {run : MasterRun} {G : ℝ} (hG : V18GB run G) : 2 ≤ G := hG.1

/-- `C_W ≤ G`. -/
private theorem V18GB.v18_CW_le {run : MasterRun} {G : ℝ} (hG : V18GB run G) :
    run.W.CW ≤ G := hG.2.1

/-- `C_ϑ ≤ G`. -/
private theorem V18GB.v18_Cvth_le {run : MasterRun} {G : ℝ} (hG : V18GB run G) :
    run.W.Cvth ≤ G := hG.2.2.1

/-- `cSharpTheta ≤ G`. -/
private theorem V18GB.v18_cSharp_le {run : MasterRun} {G : ℝ} (hG : V18GB run G) :
    TimeRegularity.cSharpTheta run.W ≤ G :=
  hG.2.2.2.1

/-- `1 + 4ε ≤ G`. -/
private theorem V18GB.v18_onePlusFourEps_le {run : MasterRun} {G : ℝ} (hG : V18GB run G) :
    1 + 4 * run.eps ≤ G :=
  hG.2.2.2.2.1

/-- `ε G^8 ≤ 1`. -/
private theorem V18GB.v18_eps_pow_le {run : MasterRun} {G : ℝ} (hG : V18GB run G) :
    run.eps * G ^ 8 ≤ 1 :=
  hG.2.2.2.2.2.1

/-- `1 + 2ε ≤ G`. -/
private theorem V18GB.v18_onePlusTwoEps_le {run : MasterRun} {G : ℝ} (hG : V18GB run G) :
    1 + 2 * run.eps ≤ G := by
  cas

/-- `1 + ε ≤ G`. -/
private theorem V18GB.v18_onePlusEps_le {run : MasterRun} {G : ℝ} (hG : V18GB run G) :
    1 + run.eps ≤ G := by
  cas

/-- `1 ≤ G`. -/
private theorem V18GB.v18_one_le {run : MasterRun} {G : ℝ} (hG : V18GB run G) : 1 ≤ G :=
  one_le_two.trans hG.v18_two_le

/-- `0 ≤ G`. -/
private theorem V18GB.v18_nonneg {run : MasterRun} {G : ℝ} (hG : V18GB run G) : 0 ≤ G :=
  zero_le_one.trans hG.v18_one_le

/-- The gauge of the run satisfies `V18GB`. -/
private theorem v18_gaugeBounds (run : MasterRun) (H : run.Facts) :
    V18GB run (MasterPhi.gauge run.phiEnv) :=
  ⟨MasterPhi.two_le_gauge _,
    (AffineCore.CovectorLogHighStageStatement.letters_le_gauge run.phiEnv).1,
    (AffineCore.CovectorLogHighStageStatement.letters_le_gauge run.phiEnv).2.1,
    (AffineCore.CovectorLogHighStageStatement.letters_le_gauge run.phiEnv).2.2,
    by linarith [MasterRun.Facts.eps_le_inv run H, MasterPhi.two_le_gauge run.phiEnv],
    H.eps_gauge, H.eps_nonneg⟩

/-- The clock quotient `σ_{q-1}/σ_{q-1}` is `1`. -/
private theorem v18_clockQuot_pred_self {run : MasterRun} (H : run.Facts) (q : ℕ) :
    clockQuot run.sig (q - 1) q = 1 := by
  unfold clockQuot
  exact div_self (H.sig_pos _).ne'

/-- On the diagonal the E1 weight is `s_q`. -/
private theorem v18_ampE1_self {run : MasterRun} (H : run.Facts) (q : ℕ) :
    run.ampE1 q q = run.s q := by
  unfold ampE1
  rw [ite_eq_left le_rfl, v18_clockQuot_pred_self H, mul_one]

/-- The weights `ampF3 p q` sum to at most twice `cSharpTheta (1 + 4ε) s_{p+1}`. -/
private theorem v18_sum_ampF3_le {run : MasterRun} (H : run.Facts) {p q : ℕ} (hp : 1 ≤ p)
    (hpq : p + 2 ≤ q) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), run.ampF3 p q j ≤
      TimeRegularity.cSharpTheta run.W * ((1 + 4 * run.eps) * run.s (p + 1)) +
        TimeRegularity.cSharpTheta run.W * ((1 + 4 * run.eps) * run.s (p + 1)) := by
  unfold ampF3
  rw [Finset.sum_add_distrib]
  exact add_le_add (run.sum_ampE7theta_le H (l := m) hp (by omega))
    (run.sum_ampE7theta_le H (l := m) hp (by omega))

/-- `T1 l q ≤ G s_q`. -/
private theorem v18_T1_le {run : MasterRun} (H : run.Facts) {G : ℝ} (hG : V18GB run G) (l : ℕ)
    {q : ℕ} (hq : 1 ≤ q) : run.T1 l q ≤ G * run.s q := by
  unfold T1 hatS
  rw [Ladder.ampSum_ofFn]
  exact max_le (mul_le_mul_of_nonneg_right hG.v18_Cvth_le (H.s_nonneg q))
    (((run.sum_ampE1_le H hq l).trans_eq (mul_comm _ _)).trans
      (mul_le_mul_of_nonneg_right hG.v18_onePlusTwoEps_le (H.s_nonneg q)))

/-- `T_Ω l p ≤ G σ_p`. -/
private theorem v18_TOm_le {run : MasterRun} (H : run.Facts) {G : ℝ} (hG : V18GB run G) (l p : ℕ) :
    run.TOm l p ≤ G * run.sig p := by
  unfold TOm hatS
  rw [Ladder.ampSum_ofFn]
  exact max_le (mul_le_mul_of_nonneg_right hG.v18_CW_le (H.sig_pos p).le)
    ((CovectorLogHighStageStatement.sum_ampE4_le run H p l).trans
      (mul_le_mul_of_nonneg_right hG.v18_onePlusTwoEps_le (H.sig_pos p).le))

/-- `x y w + x y w ≤ G³ w` for `x, y ≤ G`. -/
private theorem v18_two_mul_two_le_cube {run : MasterRun} {G : ℝ} (hG : V18GB run G) {x y w : ℝ}
    (hy0 : 0 ≤ y) (hw : 0 ≤ w) (hx : x ≤ G) (hy : y ≤ G) :
    x * y * w + x * y * w ≤ G ^ 3 * w := by
  have hxy : x * y ≤ G ^ 2 := by nlinarith
  have h1 : x * y * w ≤ G ^ 2 * w := mul_le_mul_of_nonneg_right hxy hw
  exact v18_add_le_powE hG.v18_two_le hw h1 h1 le_rfl

/-- `T3 l p q ≤ G³ s_{p+1}`. -/
private theorem v18_T3_le {run : MasterRun} (H : run.Facts) {G : ℝ} (hG : V18GB run G) (l : ℕ)
    {p q : ℕ} (hp : 1 ≤ p) (hpq : p + 2 ≤ q) : run.T3 l p q ≤ G ^ 3 * run.s (p + 1) := by
  have hu4 : 0 ≤ 1 + 4 * run.eps := by linarith [H.eps_nonneg]
  unfold T3 hatS
  rw [Ladder.ampSum_ofFn]
  refine max_le ?_ ((v18_sum_ampF3_le H hp hpq l).trans ?_)
  · exact v18_two_mul_two_le_cube hG (run.Cvth_nonneg H) (H.s_nonneg _)
        hG.v18_onePlusEps_le hG.v18_Cvth_le
  · have h := v18_two_mul_two_le_cube hG hu4 (H.s_nonneg (p + 1)) hG.v18_cSharp_le
      hG.v18_onePlusFourEps_le
    simpa [mul_assoc] using h

/-- `s_q σ_{q-1} ≤ G ε X_q`. -/
private theorem v18_s_sig_le {run : MasterRun} (H : run.Facts) {G : ℝ} (hG : V18GB run G) {q : ℕ}
    (hq : 2 ≤ q) : run.s q * run.sig (q - 1) ≤ G * (run.eps * run.X q) := by
  have hu0 : 0 ≤ 1 + 2 * run.eps := add_nonneg zero_le_one (mul_nonneg zero_le_two H.eps_nonneg)
  calc run.s q * run.sig (q - 1) ≤ (1 + 2 * run.eps) * run.Gam q := H.s_sig_le_Gam q hq
    _ ≤ (1 + 2 * run.eps) * (run.eps * run.X q) :=
      mul_le_mul_of_nonneg_left (H.Gam_le_eps_X q hq) hu0
    _ ≤ G * (run.eps * run.X q) :=
        mul_le_mul_of_nonneg_right hG.v18_onePlusTwoEps_le (mul_nonneg H.eps_nonneg (H.X_pos q).le)

/-- `∑_{1 ≤ p ≤ q-2} σ_p s_{p+1} ≤ G ε X_q`. -/
private theorem v18_sig_s_sum_le {run : MasterRun} (H : run.Facts) {G : ℝ} (hG : V18GB run G)
    {q : ℕ} (hq : 2 ≤ q) :
    ∑ p ∈ Finset.Icc 1 (q - 2), run.sig p * run.s (p + 1) ≤ G * (run.eps * run.X q) := by
  have hu0 : 0 ≤ 1 + 2 * run.eps := add_nonneg zero_le_one (mul_nonneg zero_le_two H.eps_nonneg)
  have hεX : 0 ≤ run.eps * run.X q := mul_nonneg H.eps_nonneg (H.X_pos q).le
  rcases Nat.lt_or_ge q 3 with h3 | h3
  · have hq2 : q - 2 = 0 := by omega
    rw [hq2, Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.sum_empty]
    exact mul_nonneg hG.v18_nonneg hεX
  · calc ∑ p ∈ Finset.Icc 1 (q - 2), run.sig p * run.s (p + 1)
        ≤ (1 + 2 * run.eps) * (run.s (q - 1) * run.sig (q - 2)) := H.sig_s_sum_le q h3
      _ ≤ (1 + 2 * run.eps) * (run.eps * run.Gam q) :=
        mul_le_mul_of_nonneg_left (H.frak_s_le q h3) hu0
      _ ≤ (1 + 2 * run.eps) * (run.eps * (run.eps * run.X q)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (H.Gam_le_eps_X q hq) H.eps_nonneg) hu0
      _ ≤ (1 + 2 * run.eps) * (run.eps * run.X q) := by
          refine mul_le_mul_of_nonneg_left ?_ hu0
          have : run.eps * (run.eps * run.X q) ≤ 1 * (run.eps * run.X q) :=
            mul_le_mul_of_nonneg_right H.eps_le_one hεX
          simpa using this
      _ ≤ G * (run.eps * run.X q) := mul_le_mul_of_nonneg_right hG.v18_onePlusTwoEps_le hεX

/-- The top weight as the sum of its three products. -/
private theorem v18_ampTop_eq (run : MasterRun) (l q j : ℕ) :
    run.ampTop l q j = run.T1 l q * run.T1 l q * run.ampE4 (q - 1) j +
      run.TOm l (q - 1) * run.T1 l q * run.ampE1 q j + run.TOm l (q - 1) * run.T1 l q *
        run.ampE1 q j := by
  unfold ampTop
  exact AffineCore.AngleGapHighStageStatement.V1_7_sum3_erase _ _ _ _ _ _ _

/-- The weight of an older layer as the sum of its three products. -/
private theorem v18_ampOld_eq (run : MasterRun) (l p q j : ℕ) :
    run.ampOld l p q j = run.T1 l q * run.T3 l p q * run.ampE4 p j +
      run.TOm l p * run.T3 l p q * run.ampE1 q j + run.TOm l p * run.T1 l q * run.ampF3 p q j := by
  unfold ampOld
  exact AffineCore.AngleGapHighStageStatement.V1_7_sum3_erase _ _ _ _ _ _ _

/-- The top weights up to `q` sum to at most `G^6 ε s_q X_q`. -/
private theorem v18_sum_ampTop_le {run : MasterRun} (H : run.Facts) {G : ℝ} (hG : V18GB run G)
    {l q : ℕ} (hq : 2 ≤ q) :
    ∑ j ∈ Finset.range (q + 1), run.ampTop l q j ≤ G ^ 6 * (run.eps * (run.s q * run.X q)) := by
  have hE : 0 ≤ run.eps * (run.s q * run.X q) :=
    mul_nonneg H.eps_nonneg (mul_nonneg (H.s_nonneg q) (H.X_pos q).le)
  have hq1 : 1 ≤ q := by omega
  have hT1 := v18_T1_le H hG l hq1
  have hTOm := v18_TOm_le H hG l (q - 1)
  have hu0 : 0 ≤ 1 + 2 * run.eps := add_nonneg zero_le_one (mul_nonneg zero_le_two H.eps_nonneg)
  have hkey : G * G * (1 + 2 * run.eps) * run.s q * (run.s q * run.sig (q - 1)) ≤
      G ^ 4 * (run.eps * (run.s q * run.X q)) := by
    have hc : G * G * (1 + 2 * run.eps) ≤ G ^ 3 := by cas
    have hc0 : 0 ≤ G * G * (1 + 2 * run.eps) :=
      mul_nonneg (mul_nonneg hG.v18_nonneg hG.v18_nonneg) hu0
    calc G * G * (1 + 2 * run.eps) * run.s q * (run.s q * run.sig (q - 1))
        ≤ G * G * (1 + 2 * run.eps) * run.s q * (G * (run.eps * run.X q)) :=
          mul_le_mul_of_nonneg_left (v18_s_sig_le H hG hq) (mul_nonneg hc0 (H.s_nonneg q))
      _ = G * G * (1 + 2 * run.eps) * G * (run.eps * (run.s q * run.X q)) := by ring
      _ ≤ G ^ 3 * G * (run.eps * (run.s q * run.X q)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hG.v18_nonneg) hE
      _ = G ^ 4 * (run.eps * (run.s q * run.X q)) := by ring
  have h1 : run.T1 l q * run.T1 l q * ∑ j ∈ Finset.range (q + 1), run.ampE4 (q - 1) j ≤
      G ^ 4 * (run.eps * (run.s q * run.X q)) := by
    have := Skeleton.StageAux.RecoverSCompactFrameCapOfLetters.prod3_le (run.T1_nonneg H l q)
        (run.T1_nonneg H l q)
      (Finset.sum_nonneg fun j _ ↦ run.ampE4_nonneg H (q - 1) j) hT1 hT1
        (CovectorLogHighStageStatement.sum_ampE4_le run H (q - 1) q)
    refine this.trans (le_of_eq_of_le (by ring) hkey)
  have h2 : run.TOm l (q - 1) * run.T1 l q * ∑ j ∈ Finset.range (q + 1), run.ampE1 q j ≤
      G ^ 4 * (run.eps * (run.s q * run.X q)) := by
    have := Skeleton.StageAux.RecoverSCompactFrameCapOfLetters.prod3_le (run.TOm_nonneg H l (q - 1))
        (run.T1_nonneg H l q)
      (Finset.sum_nonneg fun j _ ↦ run.ampE1_nonneg H q j) hTOm hT1
        ((run.sum_ampE1_le H hq1 q).trans_eq (mul_comm _ _))
    refine this.trans (le_of_eq_of_le (by ring) hkey)
  have hsum : ∑ j ∈ Finset.range (q + 1), run.ampTop l q j =
      run.T1 l q * run.T1 l q * ∑ j ∈ Finset.range (q + 1), run.ampE4 (q - 1) j +
        run.TOm l (q - 1) * run.T1 l q * ∑ j ∈ Finset.range (q + 1), run.ampE1 q j +
        run.TOm l (q - 1) * run.T1 l q * ∑ j ∈ Finset.range (q + 1), run.ampE1 q j := by
    simp only [v18_ampTop_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  have h12 : _ ≤ G ^ 5 * (run.eps * (run.s q * run.X q)) :=
    v18_add_le_powE hG.v18_two_le hE h1 h2 le_rfl
  exact v18_add_le_powE hG.v18_two_le hE h12
      (v18_le_powE_mono hG.v18_one_le hE h2 (by omega)) le_rfl

/-- The weights of layer `p` up to `q` sum to at most `G^7 s_q σ_p s_{p+1}`. -/
private theorem v18_sum_ampOld_le {run : MasterRun} (H : run.Facts) {G : ℝ}
    (hG : V18GB run G) {l p q : ℕ}
    (hq : 2 ≤ q) (hp : 1 ≤ p) (hpq : p + 2 ≤ q) :
    ∑ j ∈ Finset.range (q + 1), run.ampOld l p q j ≤
      G ^ 7 * (run.s q * (run.sig p * run.s (p + 1))) := by
  have hF : 0 ≤ run.s q * (run.sig p * run.s (p + 1)) :=
    mul_nonneg (H.s_nonneg q) (mul_nonneg (H.sig_pos p).le (H.s_nonneg _))
  have hq1 : 1 ≤ q := by omega
  have hu0 : 0 ≤ 1 + 2 * run.eps := add_nonneg zero_le_one (mul_nonneg zero_le_two H.eps_nonneg)
  have hT1 := v18_T1_le H hG l hq1
  have hTOm := v18_TOm_le H hG l p
  have hT3 := v18_T3_le H hG l hp hpq
  have hc : G * G ^ 3 * (1 + 2 * run.eps) ≤ G ^ 5 := by
    have := Skeleton.StageAux.RecoverSCompactFrameCapOfLetters.prod3_le hG.v18_nonneg
        (pow_nonneg hG.v18_nonneg 3) hu0 le_rfl le_rfl hG.v18_onePlusTwoEps_le
    calc G * G ^ 3 * (1 + 2 * run.eps) ≤ G * G ^ 3 * G := this
      _ = G ^ 5 := by ring
  have h1 : run.T1 l q * run.T3 l p q * ∑ j ∈ Finset.range (q + 1), run.ampE4 p j ≤
      G ^ 5 * (run.s q * (run.sig p * run.s (p + 1))) := by
    have := Skeleton.StageAux.RecoverSCompactFrameCapOfLetters.prod3_le (run.T1_nonneg H l q)
        (run.T3_nonneg H l p q)
      (Finset.sum_nonneg fun j _ ↦ run.ampE4_nonneg H p j) hT1 hT3
      (CovectorLogHighStageStatement.sum_ampE4_le run H p q)
    refine this.trans ?_
    calc G * run.s q * (G ^ 3 * run.s (p + 1)) * ((1 + 2 * run.eps) * run.sig p)
        = G * G ^ 3 * (1 + 2 * run.eps) * (run.s q * (run.sig p * run.s (p + 1))) := by ring
      _ ≤ G ^ 5 * (run.s q * (run.sig p * run.s (p + 1))) := mul_le_mul_of_nonneg_right hc hF
  have h2 : run.TOm l p * run.T3 l p q * ∑ j ∈ Finset.range (q + 1), run.ampE1 q j ≤
      G ^ 5 * (run.s q * (run.sig p * run.s (p + 1))) := by
    have := Skeleton.StageAux.RecoverSCompactFrameCapOfLetters.prod3_le (run.TOm_nonneg H l p)
        (run.T3_nonneg H l p q)
      (Finset.sum_nonneg fun j _ ↦ run.ampE1_nonneg H q j) hTOm hT3
        ((run.sum_ampE1_le H hq1 q).trans_eq (mul_comm _ _))
    refine this.trans ?_
    calc G * run.sig p * (G ^ 3 * run.s (p + 1)) * ((1 + 2 * run.eps) * run.s q)
        = G * G ^ 3 * (1 + 2 * run.eps) * (run.s q * (run.sig p * run.s (p + 1))) := by ring
      _ ≤ G ^ 5 * (run.s q * (run.sig p * run.s (p + 1))) := mul_le_mul_of_nonneg_right hc hF
  have h3 : run.TOm l p * run.T1 l q * ∑ j ∈ Finset.range (q + 1), run.ampF3 p q j ≤
      G ^ 5 * (run.s q * (run.sig p * run.s (p + 1))) := by
    have hF3 : ∑ j ∈ Finset.range (q + 1), run.ampF3 p q j ≤ G ^ 3 * run.s (p + 1) := by
      have hu4 : 0 ≤ 1 + 4 * run.eps := by linarith [H.eps_nonneg]
      have h := v18_two_mul_two_le_cube hG hu4 (H.s_nonneg (p + 1)) hG.v18_cSharp_le
        hG.v18_onePlusFourEps_le
      exact (v18_sum_ampF3_le H hp hpq q).trans (by simpa [mul_assoc] using h)
    have := Skeleton.StageAux.RecoverSCompactFrameCapOfLetters.prod3_le (run.TOm_nonneg H l p)
        (run.T1_nonneg H l q)
      (Finset.sum_nonneg fun j _ ↦ run.ampF3_nonneg H p q j) hTOm hT1 hF3
    refine this.trans ?_
    calc G * run.sig p * (G * run.s q) * (G ^ 3 * run.s (p + 1))
        = G * G ^ 3 * G * (run.s q * (run.sig p * run.s (p + 1))) := by ring
      _ ≤ G ^ 5 * (run.s q * (run.sig p * run.s (p + 1))) :=
          mul_le_mul_of_nonneg_right (le_of_eq (by ring)) hF
  have hsum : ∑ j ∈ Finset.range (q + 1), run.ampOld l p q j =
      run.T1 l q * run.T3 l p q * ∑ j ∈ Finset.range (q + 1), run.ampE4 p j +
        run.TOm l p * run.T3 l p q * ∑ j ∈ Finset.range (q + 1), run.ampE1 q j +
        run.TOm l p * run.T1 l q * ∑ j ∈ Finset.range (q + 1), run.ampF3 p q j := by
    simp only [v18_ampOld_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  have h12 : _ ≤ G ^ 6 * (run.s q * (run.sig p * run.s (p + 1))) :=
    v18_add_le_powE hG.v18_two_le hF h1 h2 le_rfl
  exact v18_add_le_powE hG.v18_two_le hF h12
      (v18_le_powE_mono hG.v18_one_le hF h3 (by omega)) le_rfl

/-- All the older weights up to `q` sum to at most `G^8 ε s_q X_q`. -/
private theorem v18_sum_sum_ampOld_le {run : MasterRun} (H : run.Facts) {G : ℝ}
    (hG : V18GB run G) {l q : ℕ}
    (hq : 2 ≤ q) :
    ∑ j ∈ Finset.range (q + 1), ∑ p ∈ Finset.Icc 1 (q - 2), run.ampOld l p q j ≤
      G ^ 8 * (run.eps * (run.s q * run.X q)) := by
  rw [Finset.sum_comm]
  calc ∑ p ∈ Finset.Icc 1 (q - 2), ∑ j ∈ Finset.range (q + 1), run.ampOld l p q j
      ≤ ∑ p ∈ Finset.Icc 1 (q - 2), G ^ 7 * (run.s q * (run.sig p * run.s (p + 1))) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hp1 : 1 ≤ p := (Finset.mem_Icc.1 hp).1
        have hp2 : p + 2 ≤ q := by have := (Finset.mem_Icc.1 hp).2; omega
        exact v18_sum_ampOld_le H hG hq hp1 hp2
    _ = G ^ 7 * run.s q * ∑ p ∈ Finset.Icc 1 (q - 2), run.sig p * run.s (p + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
    _ ≤ G ^ 7 * run.s q * (G * (run.eps * run.X q)) :=
        mul_le_mul_of_nonneg_left (v18_sig_s_sum_le H hG hq)
          (mul_nonneg (pow_nonneg hG.v18_nonneg 7) (H.s_nonneg q))
    _ = G ^ 8 * (run.eps * (run.s q * run.X q)) := by ring

/-- The source size satisfies `SV q ≤ G^7 ε s_q X_q`. -/
private theorem v18_SV_le {run : MasterRun} (H : run.Facts) {G : ℝ} (hG : V18GB run G)
    {q : ℕ} (hq : 2 ≤ q) :
    run.SV q ≤ G ^ 7 * (run.eps * (run.s q * run.X q)) := by
  have hE : 0 ≤ run.eps * (run.s q * run.X q) :=
    mul_nonneg H.eps_nonneg (mul_nonneg (H.s_nonneg q) (H.X_pos q).le)
  have hu0 : 0 ≤ 1 + run.eps := add_nonneg zero_le_one H.eps_nonneg
  have hCW := run.CW_nonneg H
  have hCv := run.Cvth_nonneg H
  have hc3 : run.W.CW * run.W.Cvth * run.W.Cvth ≤ G ^ 3 := by
    have := Skeleton.StageAux.RecoverSCompactFrameCapOfLetters.prod3_le hCW hCv hCv hG.v18_CW_le
        hG.v18_Cvth_le hG.v18_Cvth_le
    calc run.W.CW * run.W.Cvth * run.W.Cvth ≤ G * G * G := this
      _ = G ^ 3 := by ring
  have hc30 : 0 ≤ run.W.CW * run.W.Cvth * run.W.Cvth := mul_nonneg (mul_nonneg hCW hCv) hCv
  have h1 : run.W.CW * run.sig (q - 1) * (run.W.Cvth * run.s q) * (run.W.Cvth * run.s q) ≤
      G ^ 4 * (run.eps * (run.s q * run.X q)) := by
    calc run.W.CW * run.sig (q - 1) * (run.W.Cvth * run.s q) * (run.W.Cvth * run.s q)
        = run.W.CW * run.W.Cvth * run.W.Cvth * run.s q * (run.s q * run.sig (q - 1)) := by ring
      _ ≤ run.W.CW * run.W.Cvth * run.W.Cvth * run.s q * (G * (run.eps * run.X q)) :=
          mul_le_mul_of_nonneg_left (v18_s_sig_le H hG hq) (mul_nonneg hc30 (H.s_nonneg q))
      _ = run.W.CW * run.W.Cvth * run.W.Cvth * G * (run.eps * (run.s q * run.X q)) := by ring
      _ ≤ G ^ 3 * G * (run.eps * (run.s q * run.X q)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc3 hG.v18_nonneg) hE
      _ = G ^ 4 * (run.eps * (run.s q * run.X q)) := by ring
  have hc5 : run.W.CW * run.W.Cvth *
      ((1 + run.eps) * run.W.Cvth + (1 + run.eps) * run.W.Cvth) ≤ G ^ 5 := by
    have h2 : (1 + run.eps) * run.W.Cvth + (1 + run.eps) * run.W.Cvth ≤ G ^ 3 := by
      have h := v18_two_mul_two_le_cube hG hCv zero_le_one hG.v18_onePlusEps_le hG.v18_Cvth_le
      simpa using h
    have h20 : 0 ≤ (1 + run.eps) * run.W.Cvth + (1 + run.eps) * run.W.Cvth :=
      add_nonneg (mul_nonneg hu0 hCv) (mul_nonneg hu0 hCv)
    have := Skeleton.StageAux.RecoverSCompactFrameCapOfLetters.prod3_le hCW hCv h20 hG.v18_CW_le
        hG.v18_Cvth_le h2
    calc _ ≤ G * G * G ^ 3 := this
      _ = G ^ 5 := by ring
  have hc50 : 0 ≤ run.W.CW * run.W.Cvth *
      ((1 + run.eps) * run.W.Cvth + (1 + run.eps) * run.W.Cvth) :=
    mul_nonneg (mul_nonneg hCW hCv) (add_nonneg (mul_nonneg hu0 hCv) (mul_nonneg hu0 hCv))
  have h2 : ∑ p ∈ Finset.Icc 1 (q - 2), run.W.CW * run.sig p * (run.W.Cvth * run.s q) *
      ((1 + run.eps) * run.W.Cvth * run.s (p + 1) + (1 + run.eps) * run.W.Cvth * run.s (p + 1)) ≤
      G ^ 6 * (run.eps * (run.s q * run.X q)) := by
    have hsum : ∑ p ∈ Finset.Icc 1 (q - 2), run.W.CW * run.sig p * (run.W.Cvth * run.s q) *
        ((1 + run.eps) * run.W.Cvth * run.s (p + 1) + (1 + run.eps) * run.W.Cvth * run.s (p + 1)) =
        run.W.CW * run.W.Cvth * ((1 + run.eps) * run.W.Cvth + (1 + run.eps) * run.W.Cvth) *
          run.s q *
          ∑ p ∈ Finset.Icc 1 (q - 2), run.sig p * run.s (p + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsum]
    calc _ ≤ run.W.CW * run.W.Cvth * ((1 + run.eps) * run.W.Cvth + (1 + run.eps) * run.W.Cvth) *
          run.s q * (G * (run.eps * run.X q)) :=
          mul_le_mul_of_nonneg_left (v18_sig_s_sum_le H hG hq) (mul_nonneg hc50 (H.s_nonneg q))
      _ = run.W.CW * run.W.Cvth * ((1 + run.eps) * run.W.Cvth + (1 + run.eps) * run.W.Cvth) * G *
          (run.eps * (run.s q * run.X q)) := by ring
      _ ≤ G ^ 5 * G * (run.eps * (run.s q * run.X q)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc5 hG.v18_nonneg) hE
      _ = G ^ 6 * (run.eps * (run.s q * run.X q)) := by ring
  unfold SV
  exact v18_add_le_powE hG.v18_two_le hE (v18_le_powE_mono hG.v18_one_le hE h1 (by omega)) h2 le_rfl

/-- The numerator `SV q + ∑_{j ≤ q} ampV l q j` is at most `G^8 s_q X_q`. -/
private theorem v18_numerator_le {run : MasterRun} (H : run.Facts) {G : ℝ} (hG : V18GB run G)
    {l q : ℕ} (hq : 2 ≤ q) :
    run.SV q + ∑ j ∈ Finset.range (q + 1), run.ampV l q j ≤ G ^ 8 * (run.s q * run.X q) := by
  have hY : 0 ≤ run.s q * run.X q := mul_nonneg (H.s_nonneg q) (H.X_pos q).le
  have hE : 0 ≤ run.eps * (run.s q * run.X q) := mul_nonneg H.eps_nonneg hY
  have hV : ∑ j ∈ Finset.range (q + 1), run.ampV l q j ≤
      G ^ 9 * (run.eps * (run.s q * run.X q)) := by
    unfold ampV
    rw [Finset.sum_add_distrib]
    exact v18_add_le_powE hG.v18_two_le hE
        (v18_le_powE_mono hG.v18_one_le hE (v18_sum_ampTop_le H hG hq) (by omega))
      (v18_sum_sum_ampOld_le H hG hq) le_rfl
  have hN : _ ≤ G ^ 10 * (run.eps * (run.s q * run.X q)) :=
    v18_add_le_powE hG.v18_two_le hE
      (v18_le_powE_mono hG.v18_one_le hE (v18_SV_le H hG hq) (by omega)) hV le_rfl
  refine hN.trans ?_
  calc G ^ 10 * (run.eps * (run.s q * run.X q)) =
        (run.eps * G ^ 8) * G ^ 2 * (run.s q * run.X q) := by
        linarith
    _ ≤ 1 * G ^ 2 * (run.s q * run.X q) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hG.v18_eps_pow_le (pow_nonneg hG.v18_nonneg 2)) hY
    _ = G ^ 2 * (run.s q * run.X q) := by ring
    _ ≤ G ^ 8 * (run.s q * run.X q) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hG.v18_one_le (by omega)) hY

/-- `V1_8_stmt l q ρ` for `q ≥ 2`. -/
private theorem v18_main (run : MasterRun) (H : run.Facts) (l q : ℕ) (hq : 2 ≤ q) :
    run.V1_8_stmt l q (MasterPhi.rho run.phiEnv) := by
  have hG := v18_gaugeBounds run H
  unfold V1_8_stmt MasterPhi.rho
  rw [v18_ampE1_self H, div_le_iff₀ (H.X_pos q), mul_assoc]
  exact v18_numerator_le H hG hq

end AngleGapLowStageStatement

/-- The leaf `V1_8` of Proposition 4.11 for every readout run. -/
theorem AngleGapLowStageStatement.proof : AngleGapLowStageStatement :=
  fun run H l q _ hq _ ↦ AffineCore.AngleGapLowStageStatement.v18_main run H l q hq

end AffineCore

end
