/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Kit.SmoothODE
import EulerBlowup.Layer.Recipe.RowsO3O11
import EulerBlowup.Layer.TimeRates.RowsO7O9O10.Radius
import PDE.FDeriv.PartialDeriv.Support.Iterated
import PDE.FDeriv.PartialDeriv.WithinExtension

public import EulerBlowup.Layer.TimeRates.RowsO7O9O10.RowO7

/-!
# Time rows O9 and O10

The time versions of rows O9 and O10 of the source table (`trow_O9`, `trow_O10`), with the time
rows of the polynomial models of the buoyancy and the pumping that they need. The `M`-jet at the
node of the effective buoyancy and pumping fields is smooth in time
(`trow_O9_s_unq_4_aux_c2_PMkappaJet`), and the Taylor polynomials of `1 / r ^ 3`, the effective
buoyancy field and the pumping field have node time rows (`trow_O11_s_cyl_2_aux_n_PMfamRows`). The
node time rows of the radius are in `EulerBlowup.Layer.TimeRates.RowsO7O9O10.Radius`, and row
O7 with the node time rows of the background is in
`EulerBlowup.Layer.TimeRates.RowsO7O9O10.RowO7`.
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

/-- From node time rows of `h` bounded by `Abar`: the `M`-jet of `h t` at the node is smooth in
time, the Taylor polynomial is the evaluation of that jet, and each coefficient of its `a`-th time
derivative is at most `Abar a t`. -/
private theorem trow_O9_s_unq_4_aux_c2_jetPath {a₀ b₀ : ℝ} (hab : a₀ < b₀) {h : ℝ → R2 → ℝ}
    (M : ℕ) {jm : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ} (hh : Layer.NodeTimeRows (Icc a₀ b₀) h jm M A) {Abar : ℕ → ℝ → ℝ}
    (hAA : ∀ a ≤ jm, ∀ m ≤ M, ∀ t ∈ Icc a₀ b₀, A a m t ≤ Abar a t) :
    ContDiffOn ℝ ∞ (fun t ↦ Analysis.jet M (h t)) (Icc a₀ b₀) ∧
    (∀ t x, Analysis.taylorTrunc M (h t) x = Analysis.Poly.eval (Analysis.jet M (h t)) x) ∧
    ∀ a ≤ jm, ∀ t ∈ Icc a₀ b₀, ∀ ij : Analysis.Idx M,
      |iteratedDerivWithin a (fun s ↦ Analysis.jet M (h s)) (Icc a₀ b₀) t ij| ≤ Abar a t := by
  have hU := uniqueDiffOn_Icc hab
  obtain ⟨ρ, hρ, hj⟩ := hh.1
  have hcoord : ∀ ij : Analysis.Idx M,
      ContDiffOn ℝ ∞ (fun t ↦ Analysis.jet M (h t) ij) (Icc a₀ b₀) := by
    intro ij
    change ContDiffOn ℝ ∞ (fun t ↦
        iteratedPartialDeriv (List.replicate ij.val.1 (0 : Fin 2) ++
          List.replicate ij.val.2 (1 : Fin 2)) (h t) 0) (Icc a₀ b₀)
    exact Layer.nodeRows_smooth_aux_node hab hρ hj _
  have hXt : ContDiffOn ℝ ∞ (fun t ↦ Analysis.jet M (h t)) (Icc a₀ b₀) := contDiffOn_pi.2 hcoord
  refine ⟨hXt, fun t x ↦ by rw [Analysis.D3_1_eval_jet], fun a ha t ht ij ↦ ?_⟩
  set w₀ : List (Fin 2) := List.replicate ij.val.1 (0 : Fin 2) ++
      List.replicate ij.val.2 (1 : Fin 2) with hw₀
  have hlen : w₀.length = (ij.val.1 : ℕ) + (ij.val.2 : ℕ) := by simp [hw₀]
  have hproj : iteratedDerivWithin a (fun s ↦ Analysis.jet M (h s)) (Icc a₀ b₀) t ij =
      iteratedDerivWithin a (fun s ↦ iteratedPartialDeriv w₀ (h s) 0) (Icc a₀ b₀) t := by
    have h1 := Layer.timeRows_Xt_aux_clm (ContinuousLinearMap.proj ij : Analysis.Poly M →L[ℝ] ℝ)
      ((hXt t ht).of_le (by exact_mod_cast le_top)) hU ht (n := a)
    rw [ContinuousLinearMap.proj_apply] at h1
    rw [← h1]
    rfl
  rw [hproj]
  have hdeg : w₀.length ≤ M := by rw [hlen]; exact ij.property
  exact (hh.2 w₀ hdeg a ha t ht).trans (hAA a ha _ hdeg t ht)

/-- The jet facts of `trow_O9_s_unq_4_aux_c2_jetPath` for the effective buoyancy field and the
pumping field, with coefficient bounds `Ak` and `Az`, together with their node values `κ_C` and
`g_z`. -/
private theorem trow_O9_s_unq_4_aux_c2_PMkappaJet {κ : ℝ} {g : RingGeom} {p : Layer.LayerParams}
    {B : NodeBackground g}
    {K : Layer.S4Const} {i : ℕ} {L : ℝ} (hBT : BgTimeDataRing κ p B K i L) (hW : B.WellFormed) :
    let κ' : ℝ := max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹)
    let L1 : ℝ := max L 1
    let Λb : ℝ := 36 * (2 : ℝ) ^ 12 * κ' * 4 ^ p.M * K.P
    let Rb : ℝ := 3 * (2 : ℝ) ^ 6 * κ' * L1
    let δi : ℝ := (7 * g.r₀ / 8)⁻¹
    let Ak : ℕ → ℝ := fun a ↦
      (54 * (2 : ℝ) ^ 18 * K.P * δi ^ 3) * (8 * Λb) ^ p.M * (Layer.rowG 2 a * Rb ^ a)
    let Az : ℕ → ℝ := fun a ↦
      (54 * (2 : ℝ) ^ 18 * K.P ^ 2 * δi ^ 3) * (8 * Λb) ^ p.M * (Layer.rowG 2 a * Rb ^ a)
    (ContDiffOn ℝ ∞ (fun t ↦ Analysis.jet p.M (B.kappaEffN t)) (Icc B.tIn B.τ) ∧
      (∀ t x, B.PMkappa p.M t x = Analysis.Poly.eval (Analysis.jet p.M (B.kappaEffN t)) x) ∧
      (∀ t, B.kappaEffN t 0 = B.kappaC t) ∧
      ∀ a ≤ i, ∀ t ∈ Icc B.tIn B.τ, ∀ ij : Analysis.Idx p.M,
        |iteratedDerivWithin a (fun s ↦ Analysis.jet p.M (B.kappaEffN s)) (Icc B.tIn B.τ)
            t ij| ≤ Ak a) ∧
    (ContDiffOn ℝ ∞ (fun t ↦ Analysis.jet p.M (B.gzField t)) (Icc B.tIn B.τ) ∧
      (∀ t x, B.PMgz p.M t x = Analysis.Poly.eval (Analysis.jet p.M (B.gzField t)) x) ∧
      (∀ t, B.gzField t 0 = B.gz t) ∧
      ∀ a ≤ i, ∀ t ∈ Icc B.tIn B.τ, ∀ ij : Analysis.Idx p.M,
        |iteratedDerivWithin a (fun s ↦ Analysis.jet p.M (B.gzField s)) (Icc B.tIn B.τ) t ij| ≤
            Az a) := by
  intro κ' L1 Λb Rb δi Ak Az
  have hab := hW.tIn_lt
  have hP1 : 1 ≤ K.P := K.P_one
  have hr0 := g.r₀_pos; have hR0 := g.R₀_pos
  have hκ1 : 1 ≤ κ' := le_max_left _ _
  have hΛb1 : 1 ≤ 8 * Λb := by
    have : (1 : ℝ) ≤ Λb := by
      change 1 ≤ 36 * (2 : ℝ) ^ 12 * κ' * 4 ^ p.M * K.P
      have h4 : (1 : ℝ) ≤ 4 ^ p.M := one_le_pow₀ (by norm_num)
      have := mul_le_mul hκ1 h4 zero_le_one (zero_le_one.trans hκ1)
      nlinarith
    linarith
  obtain ⟨hk, hz⟩ := trow_O7_aux_d_kappaEffRows hBT hW (c := 2) le_rfl
  have hmono : ∀ (Kf : ℝ), 0 ≤ Kf → ∀ a ≤ i, ∀ m ≤ p.M, ∀ t ∈ Icc B.tIn B.τ,
      Kf * (8 * Λb) ^ m * (Layer.rowG 2 a * Rb ^ a) ≤
        Kf * (8 * Λb) ^ p.M * (Layer.rowG 2 a * Rb ^ a) := by
    intro Kf hKf a _ m hm t _
    have hG : 0 ≤ Layer.rowG 2 a * Rb ^ a := by unfold Layer.rowG; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛb1 hm) hKf) hG
  have hrad0 : ∀ t, B.rad t 0 = B.rc t := fun t ↦ by
    simp [NodeBackground.rad, NodeBackground.rc, RingGeom.radN, RingGeom.rc]
  refine ⟨?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := trow_O9_s_unq_4_aux_c2_jetPath hab p.M hk (Abar := fun a _ ↦ Ak a)
      (hmono _ (by positivity))
    refine ⟨h1, fun t x ↦ h2 t x, fun t ↦ ?_, h3⟩
    unfold NodeBackground.kappaEffN NodeBackground.kappaC NodeBackground.GamC
    rw [hrad0]
  · obtain ⟨h1, h2, h3⟩ := trow_O9_s_unq_4_aux_c2_jetPath hab p.M hz (Abar := fun a _ ↦ Az a)
      (hmono _ (by positivity))
    exact ⟨h1, fun t x ↦ h2 t x, fun t ↦ (trow_O9_s_unq_4_aux_c2_gz_node B t).symm, h3⟩

/-- Time derivatives commute with evaluation for a smooth path of polynomials. -/
private theorem trow_O9_s_unq_4_aux_evalComm {M : ℕ} {a b : ℝ} (hab : a < b)
    (J : ℝ → Analysis.Poly M)
    (hJ : ContDiffOn ℝ ∞ J (Icc a b)) (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (y : R2) :
    iteratedDerivWithin n (fun s ↦ Analysis.Poly.eval (J s) y) (Icc a b) t =
      Analysis.Poly.eval (iteratedDerivWithin n J (Icc a b) t) y := by
  let Λ : Analysis.Poly M →L[ℝ] ℝ := ∑ ij : Analysis.Idx M,
    ((y 0) ^ (ij.val.1 : ℕ) * (y 1) ^ (ij.val.2 : ℕ) /
      ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))) •
      (ContinuousLinearMap.proj ij : Analysis.Poly M →L[ℝ] ℝ)
  have hΛ : ∀ G : Analysis.Poly M, Λ G = Analysis.Poly.eval G y := by
    intro G
    simp only [Λ, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Analysis.Poly.eval]
    exact Finset.sum_congr rfl fun ij _ ↦ by ring
  have h1 : (fun s ↦ Analysis.Poly.eval (J s) y) = fun s ↦ Λ (J s) := funext fun s ↦ (hΛ _).symm
  rw [h1, Layer.timeRows_Xt_aux_clm Λ ((hJ t ht).of_le (by exact_mod_cast le_top))
      (uniqueDiffOn_Icc hab) ht, hΛ]

/-- Partial derivatives of order above `M` of a polynomial of degree `M` vanish. -/
private theorem trow_O9_s_unq_4_aux_polyVan {M : ℕ} (G : Analysis.Poly M) :
    ∀ w : List (Fin 2), M < w.length →
    ∀ x, iteratedPartialDeriv w (Analysis.Poly.eval G) x = 0 := by
  set c : Analysis.Idx M → ℝ :=
    fun ij ↦ G ij / ((Nat.factorial ij.val.1 : ℝ) * (Nat.factorial ij.val.2 : ℝ))
  have hRf : Analysis.Poly.eval G = fun y ↦ ∑ ij : Analysis.Idx M,
      c ij * Analysis.monom ij.val.1 ij.val.2 y :=
    Analysis.D3_2_equiv_aux1 G
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦
      ∑ ij : Analysis.Idx M, c ij * Analysis.monom ij.val.1 ij.val.2 y) :=
    ContDiff.sum fun ij _ ↦ Analysis.const_mul_monom_contDiff _ _ _
  rw [hRf]
  intro w hw x
  rw [Analysis.iterPartial_eq_mixedPartial (hsmooth.of_le (by exact_mod_cast le_top)) w le_rfl,
    Layer.mixedPartial_sum_monom c (fun ij ↦ (ij.val.1 : ℕ)) (fun ij ↦ (ij.val.2 : ℕ))]
  refine Finset.sum_eq_zero fun ij _ ↦ ?_
  have hcnt := PDE.count_zero_add_count_one w
  rcases Nat.lt_or_ge (ij.val.1 : ℕ) (w.count 0) with h1 | h1
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h1]; simp
  · have h2 : (ij.val.2 : ℕ) < w.count 1 := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr h2]; simp

/-- The constant bookkeeping of `trow_O9`: with `C = X0 + |C₀| + (2 M₀ + n + 2) |Cg| + 1`, the bound
collected from the effective buoyancy rows is at most `l C Lg ^ C κ Es`. -/
private theorem trow_O9_s_unq_4_aux_gauge {κ Lg Cg C₀ K1 δ3 κp κ0 Pb X0 C Es : ℝ} {n k M₀ : ℕ}
    (l : ℕ) (hl : 1 ≤ l)
    (hΓ : 0 < Lg) (hlog : 1 ≤ Lg) (hk0 : 0 < κ) (hk2 : (Lg ^ Cg)⁻¹ ≤ κ) (hP1 : 1 ≤ Pb)
    (hPg : Pb ≤ Lg ^ Cg)
    (hK1 : 0 ≤ K1) (hδ3 : 0 ≤ δ3) (hκ0 : 1 ≤ κ0) (hκp0 : 0 ≤ κp) (hκp : κp ≤ κ0 * Pb) (hEs : 0 ≤ Es)
    (hX0 : X0 = 2 ^ (n + k) * |C₀| * K1 * Layer.rowG 2 n *
      (54 * 2 ^ 18 * δ3 * (8 * (36 * 2 ^ 12 * κ0 * 4 ^ M₀)) ^ M₀) *
      (192 * κ0) ^ n)
    (hC : C = X0 + |C₀| + ((2 * M₀ + n + 2 : ℕ) : ℝ) * |Cg| + 1) :
    2 ^ n * (2 ^ k * (|C₀| * Lg ^ C₀ * Es *
      (K1 * ((54 * 2 ^ 18 * Pb * δ3) *
        (8 * (36 * 2 ^ 12 * κp * 4 ^ M₀ * Pb)) ^ M₀ * Layer.rowG 2 n) *
        (192 * κp) ^ n))) ≤
      l * (C * Lg ^ C * κ * Es) := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hPg0 : 0 < Lg ^ Cg := Real.rpow_pos_of_pos hΓ _
  have hP0 : 0 ≤ Pb := zero_le_one.trans hP1
  have hrow : 0 ≤ Layer.rowG 2 n := by unfold Layer.rowG; positivity
  have hX00 : 0 ≤ X0 := by rw [hX0]; positivity
  have h1 : (54 * 2 ^ 18 * Pb * δ3) * (8 * (36 * 2 ^ 12 * κp * 4 ^ M₀ * Pb)) ^ M₀ ≤
      (54 * 2 ^ 18 * δ3 * (8 * (36 * 2 ^ 12 * κ0 * 4 ^ M₀)) ^ M₀) * Pb ^ (2 * M₀ + 1) := by
    have hin : 8 * (36 * 2 ^ 12 * κp * 4 ^ M₀ * Pb) ≤
        (8 * (36 * 2 ^ 12 * κ0 * 4 ^ M₀)) * Pb ^ 2 := by
      have : κp * Pb ≤ κ0 * Pb * Pb := mul_le_mul_of_nonneg_right hκp hP0
      nlinarith only [this, pow_nonneg (show (0 : ℝ) ≤ 4 by norm_num) M₀]
    have hin0 : 0 ≤ 8 * (36 * 2 ^ 12 * κp * 4 ^ M₀ * Pb) := by positivity
    calc (54 * 2 ^ 18 * Pb * δ3) * (8 * (36 * 2 ^ 12 * κp * 4 ^ M₀ * Pb)) ^ M₀
        ≤ (54 * 2 ^ 18 * Pb * δ3) * ((8 * (36 * 2 ^ 12 * κ0 * 4 ^ M₀)) * Pb ^ 2) ^ M₀ :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hin0 hin M₀) (by positivity)
      _ = (54 * 2 ^ 18 * δ3 * (8 * (36 * 2 ^ 12 * κ0 * 4 ^ M₀)) ^ M₀) * Pb ^ (2 * M₀ + 1) := by ring
  have h2 : (192 * κp) ^ n ≤ (192 * κ0) ^ n * Pb ^ n := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith only [hκp]) n
  have hLHS : 2 ^ n * (2 ^ k * (|C₀| * Lg ^ C₀ * Es *
      (K1 * ((54 * 2 ^ 18 * Pb * δ3) *
        (8 * (36 * 2 ^ 12 * κp * 4 ^ M₀ * Pb)) ^ M₀ * Layer.rowG 2 n) *
        (192 * κp) ^ n))) ≤
      X0 * Lg ^ C₀ * Pb ^ (2 * M₀ + 1 + n) * Es := by
    have hc :
        K1 * ((54 * 2 ^ 18 * Pb * δ3) *
          (8 * (36 * 2 ^ 12 * κp * 4 ^ M₀ * Pb)) ^ M₀ * Layer.rowG 2 n) *
        (192 * κp) ^ n ≤
        K1 * ((54 * 2 ^ 18 * δ3 * (8 * (36 * 2 ^ 12 * κ0 * 4 ^ M₀)) ^ M₀) * Pb ^
          (2 * M₀ + 1) * Layer.rowG 2 n) *
          ((192 * κ0) ^ n * Pb ^ n) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hrow) hK1) h2
        (by positivity) (by positivity)
    have h0 : 0 ≤ 2 ^ n * (2 ^ k * (|C₀| * Lg ^ C₀ * Es)) := by positivity
    calc 2 ^ n * (2 ^ k * (|C₀| * Lg ^ C₀ * Es *
          (K1 * ((54 * 2 ^ 18 * Pb * δ3) *
            (8 * (36 * 2 ^ 12 * κp * 4 ^ M₀ * Pb)) ^ M₀ * Layer.rowG 2 n) * (192 * κp) ^ n)))
        = (2 ^ n * (2 ^ k * (|C₀| * Lg ^ C₀ * Es))) *
          (K1 * ((54 * 2 ^ 18 * Pb * δ3) *
            (8 * (36 * 2 ^ 12 * κp * 4 ^ M₀ * Pb)) ^ M₀ * Layer.rowG 2 n) * (192 * κp) ^ n) := by
          linarith
      _ ≤ (2 ^ n * (2 ^ k * (|C₀| * Lg ^ C₀ * Es))) *
          (K1 * ((54 * 2 ^ 18 * δ3 * (8 * (36 * 2 ^ 12 * κ0 * 4 ^ M₀)) ^ M₀) * Pb ^
            (2 * M₀ + 1) * Layer.rowG 2 n) *
            ((192 * κ0) ^ n * Pb ^ n)) := mul_le_mul_of_nonneg_left hc h0
      _ = X0 * Lg ^ C₀ * Pb ^ (2 * M₀ + 1 + n) * Es := by rw [hX0, pow_add, pow_add]; ring
  refine hLHS.trans ?_
  have hPpow : Pb ^ (2 * M₀ + 1 + n) ≤ κ * Lg ^ (|Cg| * ((2 * M₀ + n + 2 : ℕ) : ℝ)) := by
    have h3 : Pb ^ (2 * M₀ + 1 + n) ≤ (Lg ^ Cg) ^ (2 * M₀ + 1 + n) := pow_le_pow_left₀ hP0 hPg _
    have h4 : (Lg ^ Cg) ^ (2 * M₀ + 1 + n) = Lg ^ (Cg * ((2 * M₀ + 1 + n : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hΓ.le]
    have h5 : (1 : ℝ) ≤ κ * Lg ^ Cg := by
      have := mul_le_mul_of_nonneg_right hk2 hPg0.le
      rwa [inv_mul_cancel₀ hPg0.ne'] at this
    have h6 : Lg ^ (Cg * ((2 * M₀ + 1 + n : ℕ) : ℝ)) * (κ * Lg ^ Cg) =
        κ * Lg ^ (Cg * ((2 * M₀ + 1 + n : ℕ) : ℝ) + Cg) := by
      rw [Real.rpow_add hΓ]; ring
    have h7 : Cg * ((2 * M₀ + 1 + n : ℕ) : ℝ) + Cg ≤ |Cg| * ((2 * M₀ + n + 2 : ℕ) : ℝ) := by
      have e : Cg * ((2 * M₀ + 1 + n : ℕ) : ℝ) + Cg = Cg * ((2 * M₀ + n + 2 : ℕ) : ℝ) := by
        push_cast; ring
      rw [e]; exact mul_le_mul_of_nonneg_right (le_abs_self Cg) (by positivity)
    calc Pb ^ (2 * M₀ + 1 + n) ≤ Lg ^ (Cg * ((2 * M₀ + 1 + n : ℕ) : ℝ)) := h3.trans (le_of_eq h4)
      _ = Lg ^ (Cg * ((2 * M₀ + 1 + n : ℕ) : ℝ)) * 1 := (mul_one _).symm
      _ ≤ Lg ^ (Cg * ((2 * M₀ + 1 + n : ℕ) : ℝ)) * (κ * Lg ^ Cg) :=
          mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hΓ.le _)
      _ = κ * Lg ^ (Cg * ((2 * M₀ + 1 + n : ℕ) : ℝ) + Cg) := h6
      _ ≤ κ * Lg ^ (|Cg| * ((2 * M₀ + n + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog h7) hk0.le
  have hCX : X0 ≤ C := by rw [hC]; have := abs_nonneg C₀; have := abs_nonneg Cg; nlinarith
  have hC0 : 0 ≤ C := hX00.trans hCX
  have hexp : C₀ + |Cg| * ((2 * M₀ + n + 2 : ℕ) : ℝ) ≤ C := by rw [hC]; linarith [le_abs_self C₀]
  calc X0 * Lg ^ C₀ * Pb ^ (2 * M₀ + 1 + n) * Es
      ≤ X0 * Lg ^ C₀ * (κ * Lg ^ (|Cg| * ((2 * M₀ + n + 2 : ℕ) : ℝ))) * Es :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPpow (by positivity)) hEs
    _ = X0 * (Lg ^ C₀ * Lg ^ (|Cg| * ((2 * M₀ + n + 2 : ℕ) : ℝ))) * κ * Es := by ring
    _ = X0 * Lg ^ (C₀ + |Cg| * ((2 * M₀ + n + 2 : ℕ) : ℝ)) * κ * Es := by rw [← Real.rpow_add hΓ]
    _ ≤ C * Lg ^ C * κ * Es := by
        have : Lg ^ (C₀ + |Cg| * ((2 * M₀ + n + 2 : ℕ) : ℝ)) ≤ Lg ^ C :=
          Real.rpow_le_rpow_of_exponent_le hlog hexp
        have h0 : 0 ≤ Lg ^ (C₀ + |Cg| * ((2 * M₀ + n + 2 : ℕ) : ℝ)) := Real.rpow_nonneg hΓ.le _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul hCX this h0 hC0) hk0.le) hEs
    _ = 1 * (C * Lg ^ C * κ * Es) := (one_mul _).symm
    _ ≤ l * (C * Lg ^ C * κ * Es) := mul_le_mul_of_nonneg_right hl1 (by positivity)

/-- Time row O9: given time-dependent envelope bounds on the pieces up to `j` at order
`m + 2 M + 3`, the `n`-th time derivative of the source of piece `j` pairing the effective buoyancy
polynomial with the axial derivative of its swirl envelope satisfies the vorticity time row with
exponent `-1 + 2β`. -/
theorem trow_O9 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m n j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L → n ≤ jt →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      j ≤ p.M →
      EnvTimeBoundUpToR p R (pieces Pr p R Nprev) (fun _ ↦ C₀) (L + bbar * B.sigma κ) j n
        (m + 2 * p.M + 3) →
      TimeRowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C
        (L + bbar * B.sigma κ) j n m .O9 (-1 + 2 * p.β) := by
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  obtain ⟨N₄, hN₄⟩ : ∃ N₄ : ℝ, ∀ N : ℝ, N₄ ≤ N → 0 < β → 1 * Real.log N ^ Cg ≤ N ^ (2 * β) := by
    by_cases hβ : 0 < β
    · obtain ⟨N₀, hN₀⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by linarith)
      exact ⟨N₀, fun N hN _ ↦ hN₀ N hN⟩
    · exact ⟨0, fun N _ h ↦ absurd h hβ⟩
  obtain ⟨δ3, hδ3⟩ : ∃ δ3 : ℝ, δ3 = ((7 * g.r₀ / 8)⁻¹) ^ 3 := ⟨_, rfl⟩
  obtain ⟨κ0, hκ0⟩ : ∃ κ0 : ℝ, κ0 = max 1 ((g.r₀ + g.R₀ / 2 + 2) * (7 * g.r₀ / 8)⁻¹) := ⟨_, rfl⟩
  have hδ30 : 0 ≤ δ3 := by rw [hδ3]; have := g.r₀_pos; positivity
  have hκ01 : 1 ≤ κ0 := by rw [hκ0]; exact le_max_left _ _
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 =
      ((M₀ : ℝ) + 1) ^ 2 * (((M₀ : ℝ) + 1) ^ (M₀ + 2) * ((M₀ : ℝ) + 1) ^ (M₀ + 2) * 2 ^ M₀) :=
    ⟨_, rfl⟩
  have hK10 : 0 ≤ K1 := by rw [hK1]; positivity
  refine ⟨N₄, fun k n i hi C₀ ↦ ?_⟩
  obtain ⟨X0, hX0⟩ : ∃ X0 : ℝ, X0 = 2 ^ (n + k) * |C₀| * K1 * Layer.rowG 2 n *
      (54 * 2 ^ 18 * δ3 * (8 * (36 * 2 ^ 12 * κ0 * 4 ^ M₀)) ^ M₀) * (192 * κ0) ^ n := ⟨_, rfl⟩
  refine ⟨X0 + |C₀| + ((2 * M₀ + n + 2 : ℕ) : ℝ) * |Cg| + 1, ?_⟩
  intro p hβ hN κ B R K Nprev hS hA j L hBT _ hnj bbar hbbar _ hiM hE
  unfold TimeRowHoldsOmega
  intro l s
  have hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg := hS.gauge
  obtain ⟨hNpos, hlog, _, _⟩ := Layer.gauge_basic_bounds p hG
  set C : ℝ := X0 + |C₀| + ((2 * M₀ + n + 2 : ℕ) : ℝ) * |Cg| + 1 with hCdef
  set Lg := Real.log p.N with hLg
  have hLgpos : 0 < Lg := lt_of_lt_of_le one_pos hlog
  have hMp : p.M = M₀ := by rw [hM₀]; change Nat.ceil (1 / p.β ^ 2) = _; rw [hβ]
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 < K.P := lt_of_lt_of_le one_pos hP1
  have hL1 : 1 ≤ L := hP1.trans hBT.planar.P_le
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = L + bbar * B.sigma κ := ⟨_, rfl⟩
  rw [← hLr] at hE ⊢
  have hLLr : L ≤ Lr := by rw [hLr]; exact le_add_of_nonneg_right (mul_nonneg hbbar hσ0)
  have hLr0 : 0 ≤ Lr := zero_le_one.trans (hL1.trans hLLr)
  have hLr1 : 1 ≤ Lr := hL1.trans hLLr
  have hgauge : p.gauge Cg = Lg ^ Cg := rfl
  have hZ : pieceFam Pr p R Nprev i i = piece Pr p R Nprev i := rfl
  obtain ⟨gE, hgdef⟩ : ∃ gE : ℝ → R2 → ℝ, gE = (piece Pr p R Nprev i).th.g l s := ⟨_, rfl⟩
  obtain ⟨qK, hqdef⟩ : ∃ qK : ℝ → R2 → ℝ, qK = fun t x ↦ B.PMkappa p.M t x := ⟨_, rfl⟩
  have hpd : ∀ (f : R2 → ℝ) (x : R2), pd 0 f x = iteratedPartialDeriv [0] f x := fun f x ↦ rfl
  have hcoef : (Def46r.FtO_torqueEnv B R p.N (pieceFam Pr p R Nprev i) i).g l s =
      fun t x ↦ (-1 : ℝ) * (iteratedPartialDeriv [0] (gE t) x * qK t x) := by
    funext t x
    rw [hgdef, hqdef]
    simp only [Def46r.FtO_torqueEnv, hZ, Layer.requad, Fin.sum_univ_two, Fin.isValue, ite_true,
      show ((1 : Fin 2) = 0) = False by decide, ite_false, hpd]
    fin_cases s <;> simp <;> ring
  change Layer.EnvSmooth (Icc B.tIn B.τ)
      ((Def46r.FtO_torqueEnv B R p.N (pieceFam Pr p R Nprev i) i).g l s) ∧
    ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
      (fun s₁ ↦ (Def46r.FtO_torqueEnv B R p.N (pieceFam Pr p R Nprev i) i).g l s s₁ x)
        (Icc B.tIn B.τ) t) ≤
      trowRhsOm p κ B R C Lr i n k t l (-1 + 2 * p.β)
  rw [hcoef]
  have hgJ : Layer.EnvSmooth (Icc B.tIn B.τ) gE :=
    hgdef ▸ (piece_jointSmooth_ring Pr β Cg p hβ R K Nprev hS i hi l s).1
  obtain ⟨hg1, _⟩ := Kit.iterPartial_slice_contDiffOn gE B.tIn B.τ hgJ [0]
  have hdgJ : Layer.EnvSmooth (Icc B.tIn B.τ) (fun t x ↦ iteratedPartialDeriv [0] (gE t) x) := hg1
  obtain ⟨hqJ0, hqball⟩ := trow_O9_s_unq_4_aux_c2_PMkappaTime hBT hwf
  obtain ⟨⟨hJsm, hJev, -, hJrows⟩, -⟩ := trow_O9_s_unq_4_aux_c2_PMkappaJet hBT hwf
  have hqJ : Layer.EnvSmooth (Icc B.tIn B.τ) qK := by rw [hqdef]; exact hqJ0
  have hFJ : Layer.EnvSmooth (Icc B.tIn B.τ) (fun t x ↦
      (-1 : ℝ) * (iteratedPartialDeriv [0] (gE t) x * qK t x)) := by
    change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        (-1 : ℝ) * (iteratedPartialDeriv [0] (gE z.1) z.2 * qK z.1 z.2)) (Icc B.tIn B.τ ×ˢ univ)
    exact contDiffOn_const.mul (hdgJ.mul hqJ)
  refine ⟨hFJ, fun t ht ↦ ?_⟩
  set ℓ' := p.gammaStar * p.ell with hℓ'
  have hγ1 : 1 ≤ p.gammaStar := by
    unfold Layer.LayerParams.gammaStar
    have h1 := hG.psi0_pos; have h2 := hG.psi0_le
    rw [le_div_iff₀ h1]; linarith
  have hℓpos : 0 < p.ell := p.ell_pos
  have hℓ'pos : 0 < ℓ' := by positivity
  have hγg : p.gammaStar ≤ Lg ^ Cg := hgauge ▸ hG.gammaStar
  have hβpos : 0 < β := hβ ▸ p.β_pos
  have hℓ'1 : ℓ' ≤ 1 := by
    have h1 := hN₄ p.N hN hβpos
    rw [one_mul, ← hβ] at h1
    have h2 : p.ell = p.N ^ (-(2 * p.β)) := rfl
    have h3 : p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) = 1 := by cas
    calc ℓ' = p.gammaStar * p.N ^ (-(2 * p.β)) := by rw [hℓ', h2]
      _ ≤ p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) :=
          mul_le_mul_of_nonneg_right (hγg.trans h1) (Real.rpow_nonneg hNpos.le _)
      _ = 1 := h3
  obtain ⟨Ga, hGa⟩ : ∃ Ga : ℕ → R2 → ℝ,
      Ga = fun a y ↦ iteratedDerivWithin a (fun s₁ ↦ iteratedPartialDeriv [0] (gE s₁) y)
        (Icc B.tIn B.τ) t := ⟨_, rfl⟩
  obtain ⟨HK, hHK⟩ : ∃ HK : ℕ → R2 → ℝ, HK = fun b y ↦
      iteratedDerivWithin b (fun s₁ ↦ qK s₁ y) (Icc B.tIn B.τ) t :=
    ⟨_, rfl⟩
  have hGas : ∀ a, ContDiff ℝ ∞ (Ga a) := fun a ↦ by
    rw [hGa]; exact Layer.timeRows_mul_fun_aux_xsmooth hab _ hdgJ a t ht
  have hHKs : ∀ b, ContDiff ℝ ∞ (HK b) := fun b ↦ by
    rw [hHK]; exact Layer.timeRows_mul_fun_aux_xsmooth hab qK hqJ b t ht
  obtain ⟨AK, hAK⟩ : ∃ AK : ℕ → ℝ, AK = fun b ↦ K1 *
      ((54 * (2 : ℝ) ^ 18 * K.P * ((7 * g.r₀ / 8)⁻¹) ^ 3) *
        (8 * (36 * (2 : ℝ) ^ 12 * (max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹)) * 4 ^
          p.M * K.P)) ^ p.M *
        (Layer.rowG 2 b * (3 * (2 : ℝ) ^ 6 *
          (max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹)) * max L 1) ^ b)) := ⟨_, rfl⟩
  have hAK0 : ∀ b, 0 ≤ AK b := fun b ↦ by
    have := g.r₀_pos
    have hr : 0 ≤ Layer.rowG 2 b := by unfold Layer.rowG; positivity
    rw [hAK]; positivity
  have hHKev : ∀ b, ∀ y, HK b y = Analysis.Poly.eval
      (iteratedDerivWithin b (fun s₁ ↦ Analysis.jet p.M (B.kappaEffN s₁)) (Icc B.tIn B.τ) t) y := by
    intro b y
    rw [hHK]; dsimp only
    rw [hqdef]; dsimp only
    simp only [hJev]
    exact trow_O9_s_unq_4_aux_evalComm hab _ hJsm b t ht y
  have hB : ∀ b ≤ n, ∀ v : List (Fin 2), ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v (HK b) y| ≤ AK b := by
    intro b hb v y hy
    rcases le_or_gt v.length (p.M + 2) with _ | hv
    · have hyn : ‖y‖ ≤ 2 * ℓ' := by
        have : dist y 0 < 2 * ℓ' := hy
        rw [dist_zero_right] at this
        exact this.le
      have h := hqball b (hb.trans hnj) t ht ℓ' hℓ'pos hℓ'1 v y hyn
      rw [hHK, hqdef]
      refine h.trans (le_of_eq ?_)
      rw [hAK, hK1, ← hMp]
      ring
    · have hfun : HK b = Analysis.Poly.eval
          (iteratedDerivWithin b (fun s₁ ↦ Analysis.jet p.M (B.kappaEffN s₁)) (Icc B.tIn B.τ) t) :=
        funext (hHKev b)
      rw [hfun, trow_O9_s_unq_4_aux_polyVan _ v (by omega) y, abs_zero]
      exact hAK0 b
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : 0 ≤ envScale p R i t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hlam : ∀ a : ℕ, 0 < Layer.lamPow p a := Layer.lamPow_pos p
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = |C₀| * Lg ^ C₀ * envScale p R i t := ⟨_, rfl⟩
  have hA00 : 0 ≤ A0 := by rw [hA0]; positivity
  have hAg : ∀ a ≤ n, ∀ u : List (Fin 2), u.length ≤ k → ∀ y,
      |iteratedPartialDeriv u (Ga a) y| ≤ A0 * Lr ^ a * Layer.lamPow p (u.length + 1 + a) := by
    intro a ha u hu y
    have h1 := ((hE i hi le_rfl a ha (u.length + 1) (by omega) t ht) l s).1
    simp only [pieces] at h1
    rw [← hgdef] at h1
    have hcomm : Ga a = iteratedPartialDeriv [0] (fun z ↦
        iteratedDerivWithin a (fun s₁ ↦ gE s₁ z) (Icc B.tIn B.τ) t) := by
      rw [hGa]; funext y; exact Layer.timeRows_Xt_aux_comm hab [0] gE hgJ a t ht y
    have h2 : Analysis.cnorm (u.length + 1) (fun z ↦
        iteratedDerivWithin a (fun s₁ ↦ gE s₁ z) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (A0 * Lr ^ a * Layer.lamPow p (u.length + 1 + a)) := by
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hA0]
      have : 0 ≤ Lg ^ C₀ * Lr ^ a * envScale p R i t * Layer.lamPow p (u.length + 1 + a) := by
        have := hlam (u.length + 1 + a); positivity
      calc C₀ * Real.log p.N ^ C₀ * Lr ^ a * envScale p R i t * Layer.lamPow p (u.length + 1 + a)
          = C₀ * (Lg ^ C₀ * Lr ^ a * envScale p R i t * Layer.lamPow p (u.length + 1 + a)) := by
            rw [hLg]; ring
        _ ≤ |C₀| * (Lg ^ C₀ * Lr ^ a * envScale p R i t * Layer.lamPow p (u.length + 1 + a)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) this
        _ = _ := by ring
    rw [hcomm, ← Analysis.iterPartial_append]
    exact Analysis.abs_iterPartial_le_of_cnorm_le
        (by have := hlam (u.length + 1 + a); positivity) h2 (u ++ [0])
      (by simp) y
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hscale : ∀ a u : ℕ, u ≤ k → a ≤ n →
      Layer.lamPow p (u + 1 + a) ≤ Layer.lamPow p (k + n) * p.N ^ (2 * p.β) := by
    intro a u hu ha
    unfold Layer.lamPow
    rw [← Real.rpow_add hNpos]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have : ((u + 1 + a : ℕ) : ℝ) ≤ ((k + n : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : u + 1 + a ≤ k + n + 1)
    have hβ0 : 0 < p.β := p.β_pos
    nlinarith only [this, hβ0]
  set κp : ℝ := max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹) with hκp
  have hκp1 : 1 ≤ κp := le_max_left _ _
  have hRb : 3 * (2 : ℝ) ^ 6 * κp * max L 1 ≤ 192 * κp * Lr := by
    have : max L 1 ≤ Lr := max_le hLLr hLr1
    nlinarith only [this, hκp1]
  have hscale2 : ∀ a b : ℕ, a + b = n → Lr ^ a * (3 * (2 : ℝ) ^ 6 * κp * max L 1) ^ b ≤
      (192 * κp) ^ n * Lr ^ n := by
    intro a b habn
    have h1 : (3 * (2 : ℝ) ^ 6 * κp * max L 1) ^ b ≤ (192 * κp * Lr) ^ b :=
      pow_le_pow_left₀ (by positivity) hRb b
    have h2 : (1 : ℝ) ≤ (192 * κp) ^ a := one_le_pow₀ (by nlinarith only [hκp1])
    calc Lr ^ a * (3 * (2 : ℝ) ^ 6 * κp * max L 1) ^ b ≤ Lr ^ a * (192 * κp * Lr) ^ b :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hLr0 a)
      _ = 1 * ((192 * κp) ^ b * (Lr ^ a * Lr ^ b)) := by rw [mul_pow]; ring
      _ ≤ (192 * κp) ^ a * ((192 * κp) ^ b * (Lr ^ a * Lr ^ b)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (192 * κp) ^ n * Lr ^ n := by rw [← habn, pow_add, pow_add]; ring
  have hrowmono : ∀ b ≤ n, Layer.rowG 2 b ≤ Layer.rowG 2 n := fun b hb ↦
    Layer.timeRows_ampGen_aux_rowG_le (c := (2 : ℝ)) (by norm_num) hb
  obtain ⟨AKC, hAKC⟩ : ∃ AKC : ℝ, AKC = K1 * ((54 * (2 : ℝ) ^ 18 * K.P * ((7 * g.r₀ / 8)⁻¹) ^ 3) *
      (8 * (36 * (2 : ℝ) ^ 12 * κp * 4 ^ M₀ * K.P)) ^ M₀ * Layer.rowG 2 n) := ⟨_, rfl⟩
  have hAKC0 : 0 ≤ AKC := by
    have := g.r₀_pos
    have hr : 0 ≤ Layer.rowG 2 n := by unfold Layer.rowG; positivity
    rw [hAKC]; positivity
  have hAKle : ∀ b ≤ n, ∀ a, a + b = n → AK b * Lr ^ a ≤ AKC * ((192 * κp) ^ n * Lr ^ n) := by
    intro b hb a habn
    rw [hAK, hAKC]
    dsimp only
    rw [hMp]
    have h1 := hscale2 a b habn
    have h2 := hrowmono b hb
    have hr0 : 0 ≤ Layer.rowG 2 b := by unfold Layer.rowG; positivity
    have hpre : 0 ≤ K1 * ((54 * (2 : ℝ) ^ 18 * K.P * ((7 * g.r₀ / 8)⁻¹) ^ 3) *
        (8 * (36 * (2 : ℝ) ^ 12 * κp * 4 ^ M₀ * K.P)) ^ M₀) := by have := g.r₀_pos; positivity
    calc K1 * ((54 * (2 : ℝ) ^ 18 * K.P * ((7 * g.r₀ / 8)⁻¹) ^ 3) *
        (8 * (36 * (2 : ℝ) ^ 12 * κp * 4 ^ M₀ * K.P)) ^ M₀ *
          (Layer.rowG 2 b * (3 * (2 : ℝ) ^ 6 * κp * max L 1) ^ b)) * Lr ^ a
        = (K1 * ((54 * (2 : ℝ) ^ 18 * K.P * ((7 * g.r₀ / 8)⁻¹) ^ 3) *
          (8 * (36 * (2 : ℝ) ^ 12 * κp * 4 ^ M₀ * K.P)) ^ M₀)) *
          (Layer.rowG 2 b * (Lr ^ a * (3 * (2 : ℝ) ^ 6 * κp * max L 1) ^ b)) := by ring
      _ ≤ (K1 * ((54 * (2 : ℝ) ^ 18 * K.P * ((7 * g.r₀ / 8)⁻¹) ^ 3) *
          (8 * (36 * (2 : ℝ) ^ 12 * κp * 4 ^ M₀ * K.P)) ^ M₀)) *
          (Layer.rowG 2 n * ((192 * κp) ^ n * Lr ^ n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 (by positivity) (hr0.trans h2)) hpre
      _ = _ := by ring
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℝ,
      Mb = A0 * AKC * ((192 * κp) ^ n * Lr ^ n) * (Layer.lamPow p (k + n) * p.N ^ (2 * p.β)) :=
        ⟨_, rfl⟩
  have hMb0 : 0 ≤ Mb := by rw [hMb]; have := hlam (k + n); positivity
  have hsuppg : ∀ s₁ ∈ Icc B.tIn B.τ, tsupport (fun y ↦ iteratedPartialDeriv [0] (gE s₁) y) ⊆
      Metric.ball (0 : R2) ℓ' := by
    intro s₁ hs₁
    obtain ⟨hsupp1, hsupp2⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hS s₁ hs₁
    have hg0 : tsupport (gE s₁) ⊆ Metric.ball (0 : R2) ℓ' := by
      rw [hgdef]; exact (hsupp1 i hi l s).1.trans hsupp2
    exact fun y hy ↦ hg0 ((tsupport_iteratedPartialDeriv_subset [0] _) hy)
  have hclos : closure (Metric.ball (0 : R2) ℓ') ⊆ Metric.ball (0 : R2) (2 * ℓ') :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))
  have hLeib :
      (fun x ↦ iteratedDerivWithin n (fun s₁ ↦
        (-1 : ℝ) * (iteratedPartialDeriv [0] (gE s₁) x * qK s₁ x)) (Icc B.tIn B.τ) t) =
      fun x ↦ (-1 : ℝ) * ∑ a ∈ Finset.range (n + 1),
        (n.choose a : ℝ) * (Ga a x * HK (n - a) x) := by
    funext x
    have hgx : ContDiffWithinAt ℝ (n : ℕ) (fun s₁ ↦ iteratedPartialDeriv [0] (gE s₁) x)
        (Icc B.tIn B.τ) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab _ hdgJ x) t ht).of_le (by exact_mod_cast le_top)
    have hhx : ContDiffWithinAt ℝ (n : ℕ) (fun s₁ ↦ qK s₁ x) (Icc B.tIn B.τ) t :=
      ((Layer.timeRows_mul_fun_aux_tslice hab qK hqJ x) t ht).of_le (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_const_mul ht hU (-1 : ℝ) (hgx.mul hhx)]
    have hfg : (fun s₁ ↦ iteratedPartialDeriv [0] (gE s₁) x * qK s₁ x) =
        (fun s₁ ↦ iteratedPartialDeriv [0] (gE s₁) x) * (fun s₁ ↦ qK s₁ x) := rfl
    rw [hfg, iteratedDerivWithin_mul ht hU hgx hhx]
    simp only [hGa, hHK]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  change Analysis.cnorm k (fun x ↦
      iteratedDerivWithin n (fun s₁ ↦ (-1 : ℝ) * (iteratedPartialDeriv [0] (gE s₁) x * qK s₁ x))
    (Icc B.tIn B.τ) t) ≤ _
  rw [hLeib]
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0
    have hg0 : ∀ s₁, gE s₁ = fun _ ↦ 0 := by
      intro s₁; rw [hgdef]; exact (piece_bands_ring Pr p R Nprev i hi).2.2.2.2.1 s s₁
    have hGa0 : ∀ a y, Ga a y = 0 := by
      intro a y; rw [hGa]; dsimp only
      have : (fun s₁ ↦ iteratedPartialDeriv [0] (gE s₁) y) = fun _ ↦ 0 := by
        funext s₁; rw [hg0 s₁]; simp [iteratedPartialDeriv_word, PDE.partialDeriv]
      rw [this, iteratedDerivWithin_const]; simp
    have hz : (fun x ↦ (-1 : ℝ) * ∑ a ∈ Finset.range (n + 1),
        (n.choose a : ℝ) * (Ga a x * HK (n - a) x)) = fun _ ↦ 0 := by
      funext x
      rw [Finset.sum_eq_zero fun a _ ↦ by rw [hGa0]; ring, mul_zero]
    rw [hz]; unfold trowRhsOm
    refine Analysis.cnorm_zero_le k _ ?_
    simp
  have hsum : Analysis.cnorm k (fun x ↦ ∑ a ∈ Finset.range (n + 1),
      (n.choose a : ℝ) * (Ga a x * HK (n - a) x)) ≤
      ENNReal.ofReal (2 ^ n * (2 ^ k * Mb)) := by
    refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
    have hterm_s : ∀ a ∈ Finset.range (n + 1),
        ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ (n.choose a : ℝ) * (Ga a y * HK (n - a) y)) :=
      fun a _ ↦ contDiff_const.mul ((hGas a).mul (hHKs (n - a)))
    rw [Analysis.iterPartial_finset_sum _ _ hterm_s w]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ a ∈ Finset.range (n + 1),
        |iteratedPartialDeriv w (fun y ↦ (n.choose a : ℝ) * (Ga a y * HK (n - a) y)) x| ≤
            (n.choose a : ℝ) * (2 ^ k * Mb) := by
      intro a ha
      have ha' : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      rw [Analysis.iterPartial_const_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      by_cases hx : x ∈ Metric.ball (0 : R2) (2 * ℓ')
      · have hL := Analysis.abs_iteratedPartialDeriv_mul_le_of_prod
            (Metric.ball (0 : R2) (2 * ℓ')) w (Ga a)
            (HK (n - a)) Mb
          ((hGas a).of_le (by exact_mod_cast le_top))
            ((hHKs (n - a)).of_le (by exact_mod_cast le_top)) ?_ x hx
        · exact hL.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hw) hMb0)
        intro u v huv y hy
        have h1 := hAg a ha' u (by omega) y
        have h2 := hB (n - a) (by omega) v y hy
        refine (mul_le_mul h1 h2 (abs_nonneg _)
            (by have := hlam (u.length + 1 + a); positivity)).trans ?_
        have hs1 := hscale a u.length (by omega) ha'
        have hs2 := hAKle (n - a) (by omega) a (by omega)
        calc A0 * Lr ^ a * Layer.lamPow p (u.length + 1 + a) * AK (n - a)
            = A0 * (AK (n - a) * Lr ^ a) * Layer.lamPow p (u.length + 1 + a) := by ring
          _ ≤ A0 * (AKC * ((192 * κp) ^ n * Lr ^ n)) * (Layer.lamPow p (k + n) * p.N ^ (2 * p.β)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hs2 hA00) hs1 (hlam _).le (by positivity)
          _ = Mb := by rw [hMb]; ring
      · have hx' : x ∉ closure (Metric.ball (0 : R2) ℓ') := fun h ↦ hx (hclos h)
        have hcomm : (fun y ↦ Ga a y * HK (n - a) y) =
            fun y ↦ HK (n - a) y * iteratedDerivWithin a (fun s₁ ↦
              iteratedPartialDeriv [0] (gE s₁) y) (Icc B.tIn B.τ) t := by
          funext y; rw [hGa]; ring
        rw [hcomm, Layer.timeRows_smulFun_aux_vanish (fun s₁ y ↦ iteratedPartialDeriv [0] (gE s₁) y)
            hsuppg (HK (n - a)) a ht w hx',
          abs_zero]
        positivity
    calc ∑ a ∈ Finset.range (n + 1),
          |iteratedPartialDeriv w (fun y ↦ (n.choose a : ℝ) * (Ga a y * HK (n - a) y)) x|
        ≤ ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) * (2 ^ k * Mb) := Finset.sum_le_sum hterm
      _ = (∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ)) * (2 ^ k * Mb) := by rw [Finset.sum_mul]
      _ = 2 ^ n * (2 ^ k * Mb) := by
          congr 1
          rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  have h2kM : (0 : ℝ) ≤ 2 ^ n * (2 ^ k * Mb) :=
    mul_nonneg (pow_nonneg (by norm_num) n) (mul_nonneg (pow_nonneg (by norm_num) k) hMb0)
  refine (Layer.cnorm_const_mul_le_of_le h2kM hsum (-1 : ℝ)).trans ?_
  change ENNReal.ofReal (|(-1 : ℝ)| * (2 ^ n * (2 ^ k * Mb))) ≤ ENNReal.ofReal (B.nu κ p.N * l *
    (C * Real.log p.N ^ C * B.sigma κ * Lr ^ n * envScale p R i t * Layer.lamPow p (k + n) *
      p.N ^ (-1 + 2 * p.β)))
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_neg, abs_one, one_mul, ← hLg]
  obtain ⟨hk0, _, hk2⟩ := hG.kappa
  obtain ⟨hA1, _⟩ := hG.Aflat
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hσ : B.sigma κ = Real.sqrt (κ * B.Aflat) := rfl
  have hApos : 0 < B.Aflat := by linarith
  have hνσ : B.nu κ p.N * B.sigma κ = p.N * κ := by
    rw [hν, hσ, Real.sqrt_div hk0.le, mul_assoc, div_mul_eq_mul_div, ← Real.sqrt_mul hk0.le,
      show κ * (κ * B.Aflat) = (κ * κ) * B.Aflat by ring, Real.sqrt_mul (mul_nonneg hk0.le hk0.le),
      Real.sqrt_mul_self hk0.le, mul_div_assoc, div_self (Real.sqrt_pos.2 hApos).ne', mul_one]
  have hκp_le : κp ≤ κ0 * K.P := by
    rw [hκp, hκ0]
    have hδ : 0 < (7 * g.r₀ / 8)⁻¹ := by have := g.r₀_pos; positivity
    refine max_le ?_ ?_
    · calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ max 1 ((g.r₀ + g.R₀ / 2 + 2) * (7 * g.r₀ / 8)⁻¹) * K.P :=
          mul_le_mul (le_max_left _ _) hP1 zero_le_one (by positivity)
    · have hrr : (g.r₀ + g.R₀ / 2 + K.P + 1) ≤ (g.r₀ + g.R₀ / 2 + 2) * K.P := by
        have := g.r₀_pos; have := g.R₀_pos; nlinarith only [hP1, this, g.r₀_pos, g.R₀_pos]
      calc (g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹ ≤
            ((g.r₀ + g.R₀ / 2 + 2) * K.P) * (7 * g.r₀ / 8)⁻¹ :=
            mul_le_mul_of_nonneg_right hrr hδ.le
        _ = ((g.r₀ + g.R₀ / 2 + 2) * (7 * g.r₀ / 8)⁻¹) * K.P := by ring
        _ ≤ max 1 ((g.r₀ + g.R₀ / 2 + 2) * (7 * g.r₀ / 8)⁻¹) * K.P :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hP0.le
  have key := trow_O9_s_unq_4_aux_gauge (κ := κ) (Lg := Lg) (Cg := Cg) (C₀ := C₀) (K1 := K1)
      (δ3 := δ3) (κp := κp)
    (κ0 := κ0) (Pb := K.P) (X0 := X0) (C := C) (Es := envScale p R i t) (n := n) (k := k)
      (M₀ := M₀) l hlpos hLgpos hlog
    hk0 (hgauge ▸ hk2) hP1 (hgauge ▸ hG.P) hK10 hδ30 hκ01 (zero_le_one.trans hκp1)
      hκp_le henv hX0 hCdef
  have hNrw : p.N ^ (-1 + 2 * p.β) = p.N ^ (2 * p.β) / p.N := by
    rw [show (-1 + 2 * p.β) = (2 * p.β) + (-1 : ℝ) by ring,
        Real.rpow_add hNpos, Real.rpow_neg_one]; field_simp
  have hMbeq : 2 ^ n * (2 ^ k * Mb) = (2 ^ n * (2 ^ k * (|C₀| * Lg ^ C₀ * envScale p R i t *
      (K1 * ((54 * 2 ^ 18 * K.P * δ3) *
        (8 * (36 * 2 ^ 12 * κp * 4 ^ M₀ * K.P)) ^ M₀ * Layer.rowG 2 n) * (192 * κp) ^ n)))) *
      (Lr ^ n * (Layer.lamPow p (k + n) * p.N ^ (2 * p.β))) := by grind
  rw [hMbeq, hNrw]
  have hX1 : 0 ≤ Lr ^ n * (Layer.lamPow p (k + n) * p.N ^ (2 * p.β)) := by
    have := hlam (k + n); positivity
  calc (2 ^ n * (2 ^ k * (|C₀| * Lg ^ C₀ * envScale p R i t *
        (K1 * ((54 * 2 ^ 18 * K.P * δ3) *
          (8 * (36 * 2 ^ 12 * κp * 4 ^ M₀ * K.P)) ^ M₀ * Layer.rowG 2 n) * (192 * κp) ^ n)))) *
        (Lr ^ n * (Layer.lamPow p (k + n) * p.N ^ (2 * p.β)))
      ≤ (l * (C * Lg ^ C * κ * envScale p R i t)) *
        (Lr ^ n * (Layer.lamPow p (k + n) * p.N ^ (2 * p.β))) :=
        mul_le_mul_of_nonneg_right key hX1
    _ = B.nu κ p.N * l * (C * Lg ^ C * B.sigma κ * Lr ^ n * envScale p R i t *
        Layer.lamPow p (k + n) *
        (p.N ^ (2 * p.β) / p.N)) := by
        have hN0 : p.N ≠ 0 := hNpos.ne'
        have e2 : B.nu κ p.N * l *
            (C * Lg ^ C * B.sigma κ * Lr ^ n * envScale p R i t * Layer.lamPow p (k + n) *
            (p.N ^ (2 * p.β) / p.N)) = (B.nu κ p.N * B.sigma κ / p.N) *
            (l * (C * Lg ^ C * envScale p R i t) *
              (Lr ^ n * (Layer.lamPow p (k + n) * p.N ^ (2 * p.β)))) := by ring
        rw [e2, hνσ, mul_div_cancel_left₀ κ hN0]
        ring

/-- The axial derivative `∂_z Θ` of the background swirl at the node is smooth in time with `i`-th
derivative at most `P ^ 2 L ^ i` for `i ≤ jt`. -/
private theorem trow_O10_aux_G0 {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g}
    (K : Layer.S4Const)
    (jt : ℕ) (L : ℝ)
    (hwf : B.WellFormed) (hBT : BgTimeDataRing κ p B K jt L) {V : Set R2} (hV : IsOpen V)
    (h0 : (0 : R2) ∈ V)
    (hThV : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Th z.1 z.2) (Icc B.tIn B.τ ×ˢ V)) :
    ContDiffOn ℝ ∞ (fun s ↦ pd 0 (B.Th s) 0) (Icc B.tIn B.τ) ∧
    ∀ i ≤ jt, ∀ t ∈ Icc B.tIn B.τ,
      |iteratedDerivWithin i (fun s ↦ pd 0 (B.Th s) 0) (Icc B.tIn B.τ) t| ≤ K.P ^ 2 * L ^ i := by
  have hab : B.tIn < B.τ := hwf.tIn_lt
  obtain ⟨Tht, ρ, hρ, -, hThJ, hagree⟩ := trow_O7_aux_d_ext hV h0 B.Th hThV
  have hnear : ∀ s, (Tht s) =ᶠ[𝓝 (0 : R2)] (B.Th s) := fun s ↦
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
      (fun y hy ↦ hagree s y hy)
  have hpd0 : ∀ s, pd 0 (B.Th s) 0 = pd 0 (Tht s) 0 := by
    intro s
    change fderiv ℝ (B.Th s) 0 (e 0) = fderiv ℝ (Tht s) 0 (e 0)
    rw [(hnear s).fderiv_eq]
  have hfun : (fun s ↦ pd 0 (B.Th s) 0) = fun s ↦ iteratedPartialDeriv [0] (Tht s) 0 := by
    funext s; rw [hpd0]; rfl
  obtain ⟨_, hJ2⟩ := Kit.iterPartial_slice_contDiffOn Tht B.tIn B.τ hThJ [0]
  refine ⟨?_, fun i hi t ht ↦ ?_⟩
  · rw [hfun]
    have := hJ2 1 0
    simpa [Analysis.mixedPartial, iteratedPartialDeriv_word, pd, PDE.partialDeriv, e] using this
  have hcomm := Layer.timeRows_Xt_aux_comm hab [0] Tht hThJ i t ht 0
  rw [hfun, hcomm]
  have hslice : (fun y ↦ iteratedDerivWithin i (fun s ↦ Tht s y) (Icc B.tIn B.τ) t) =ᶠ[𝓝 (0 : R2)]
      (fun y ↦ iteratedDerivWithin i (fun s ↦ B.Th s y) (Icc B.tIn B.τ) t) :=
    Filter.eventuallyEq_of_mem
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ)) (fun y hy ↦ by
      cas)
  have hx0 : iteratedPartialDeriv [0] (fun y ↦
      iteratedDerivWithin i (fun s ↦ Tht s y) (Icc B.tIn B.τ) t) 0 =
      iteratedPartialDeriv [0] (fun y ↦
        iteratedDerivWithin i (fun s ↦ B.Th s y) (Icc B.tIn B.τ) t) 0 := by
    change fderiv ℝ (iteratedPartialDeriv [] fun y ↦
        iteratedDerivWithin i (fun s ↦ Tht s y) (Icc B.tIn B.τ) t) 0
        (EuclideanSpace.single 0 (1 : ℝ)) =
      fderiv ℝ (iteratedPartialDeriv [] fun y ↦
        iteratedDerivWithin i (fun s ↦ B.Th s y) (Icc B.tIn B.τ) t) 0
        (EuclideanSpace.single 0 (1 : ℝ))
    simp only [iteratedPartialDeriv_word]
    rw [hslice.fderiv_eq]
  rw [hx0]
  have hb := hBT.planar.dtTh' i hi t ht 1 (by nlinarith [Nat.zero_le p.m0, Nat.zero_le p.M])
  have hP : 0 ≤ K.P ^ (1 + 1) * L ^ i := by
    have hP0 : 0 < K.P := lt_of_lt_of_le one_pos K.P_one
    have hL0 : 0 < L := hP0.trans_le hBT.planar.P_le
    positivity
  have := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn hP hb [0] (by simp) 0
      (Metric.mem_ball_self (by norm_num))
  simpa [pow_succ] using this

/-- For each `n` one constant `Cw` works for every well-formed node background with `1 ≤ L` and
`P ≤ L`: `1 / r_c ^ 3` is smooth in time with `i`-th derivative at most `Cw L ^ i` for `i ≤ n`. -/
private theorem trow_O10_aux_rc3 (n : ℕ) : ∃ Cw : ℝ, 0 ≤ Cw ∧
    ∀ {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g} (K : Layer.S4Const) (L : ℝ),
      B.WellFormed → BgTimeDataRing κ p B K n L → 1 ≤ L → K.P ≤ L →
      ContDiffOn ℝ ∞ (fun s ↦ (B.rc s ^ 3)⁻¹) (Icc B.tIn B.τ) ∧
      ∀ i ≤ n, ∀ t ∈ Icc B.tIn B.τ, |iteratedDerivWithin i (fun s ↦ (B.rc s ^ 3)⁻¹) (Icc B.tIn B.τ)
        t| ≤ Cw * L ^ i := by
  obtain ⟨Cw, hCw0, hW⟩ := timeRows_weights_ring g n 0
  refine ⟨Cw, hCw0, fun p B K L hwf hBT hL1 hPL ↦ ?_⟩
  obtain ⟨hs1, -, hb⟩ := hW p K L hwf hBT hL1 hPL
  have hR0 : 0 < g.R₀ / 2 := by have := g.R₀_pos; positivity
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) (g.R₀ / 2) := Metric.mem_ball_self hR0
  have hrad0 : ∀ s, B.rad s 0 = B.rc s := by
    intro s; simp [NodeBackground.rad, NodeBackground.rc, RingGeom.radN, RingGeom.rc,
        RingGeom.rad, Ring3D.rr]
  constructor
  · have hmaps : MapsTo (fun s : ℝ ↦ (s, (0 : R2))) (Icc B.tIn B.τ)
        (Icc B.tIn B.τ ×ˢ Metric.ball (0 : R2) (g.R₀ / 2)) :=
      fun s hs ↦ ⟨hs, h0⟩
    have h := (hs1.comp (contDiffOn_id.prodMk contDiffOn_const) hmaps).pow 3
    refine h.congr fun s _ ↦ ?_
    simp only [Function.comp, id, hrad0, inv_pow]
  · intro i hi t ht
    have h := (hb i hi t ht 0 le_rfl).2.1
    have := Analysis.abs_iteratedPartialDeriv_le_of_cnormOn (by positivity) h [] (by simp) 0 h0
    simpa [iteratedPartialDeriv_word, hrad0] using this

/-- Leibniz bound in time: if `|f^(i)| ≤ A L ^ i` and `|h^(i)| ≤ Bc L ^ i` for `i ≤ n`, then
`|(f h)^(i)| ≤ 2 ^ i A Bc L ^ i`. -/
theorem trow_O10_aux_leib1 {a b : ℝ} (hab : a < b) (f h : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Icc a b))
    (hh : ContDiffOn ℝ ∞ h (Icc a b)) (n : ℕ) (A Bc L : ℝ) (hA : 0 ≤ A) (hL : 1 ≤ L)
    (hfb : ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i f (Icc a b) t| ≤ A * L ^ i)
    (hhb : ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i h (Icc a b) t| ≤ Bc * L ^ i) :
    ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun s ↦ f s * h s) (Icc a b) t| ≤
      2 ^ i * A * Bc * L ^ i := by
  intro i hi t ht
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hfi : ContDiffWithinAt ℝ (i : ℕ) f (Icc a b) t := (hf t ht).of_le (by exact_mod_cast le_top)
  have hhi : ContDiffWithinAt ℝ (i : ℕ) h (Icc a b) t := (hh t ht).of_le (by exact_mod_cast le_top)
  have hmul := iteratedDerivWithin_mul ht hU hfi hhi
  rw [show (fun s ↦ f s * h s) = f * h from rfl, hmul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ c ∈ Finset.range (i + 1),
      |(i.choose c : ℝ) * iteratedDerivWithin c f (Icc a b) t * iteratedDerivWithin (i - c)
          h (Icc a b) t| ≤
        (i.choose c : ℝ) * (A * Bc * L ^ i) := by
    intro c hc
    have hci : c ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)
    rw [abs_mul, abs_mul, Nat.abs_cast]
    have h1 := hfb c (hci.trans hi) t ht
    have h2 := hhb (i - c) (by omega) t ht
    have hLi : L ^ c * L ^ (i - c) = L ^ i := by rw [← pow_add]; congr 1; omega
    calc (i.choose c : ℝ) * |iteratedDerivWithin c f (Icc a b) t| * |iteratedDerivWithin
          (i - c) h (Icc a b) t|
        ≤ (i.choose c : ℝ) * (A * L ^ c) * (Bc * L ^ (i - c)) := by gcongr
      _ = (i.choose c : ℝ) * (A * Bc * L ^ i) := by rw [← hLi]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : ∑ c ∈ Finset.range (i + 1), (i.choose c : ℝ) = 2 ^ i := by
    have := Nat.sum_range_choose i
    exact_mod_cast this
  rw [hsum]; ring_nf; exact le_rfl

/-- For each `n` one constant `Cz` works for every well-formed node background: `g_z` is smooth in
time with `i`-th derivative at most `Cz P ^ 2 L ^ i` for `i ≤ n`. -/
theorem trow_O10_aux_gz (n : ℕ) : ∃ Cz : ℝ, 0 ≤ Cz ∧
    ∀ {κ : ℝ} (p : Layer.LayerParams) {B : NodeBackground g} (K : Layer.S4Const) (jt : ℕ) (L : ℝ),
      B.WellFormed → BgTimeDataRing κ p B K jt L → n ≤ jt →
      ContDiffOn ℝ ∞ B.gz (Icc B.tIn B.τ) ∧
      ∀ i ≤ n, ∀ t ∈ Icc B.tIn B.τ, |iteratedDerivWithin i B.gz (Icc B.tIn B.τ) t| ≤
        Cz * K.P ^ 2 * L ^ i := by
  obtain ⟨Cw, hCw0, hrc⟩ := trow_O10_aux_rc3 (g := g) n
  refine ⟨2 * 2 ^ n * Cw, by positivity, fun p B K jt L hwf hBT hn ↦ ?_⟩
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hP1 : 1 ≤ K.P := K.P_one
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hL1 : 1 ≤ L := hP1.trans hPL
  obtain ⟨hGs, hGb⟩ := trow_O10_aux_G0 (g := g) p K jt L hwf hBT
      (NodeBackground.WellFormed.isOpen_slab34 g)
      (NodeBackground.WellFormed.zero_mem_slab34 g)
    (by exact hwf.smoothTh.mono (row_O7_s_pot_6_aux_hpN (g := g) hwf.node_ok))
  obtain ⟨hRs, hRb⟩ := hrc p K L hwf (bgTimeDataRing_mono hBT hn) hL1 hPL
  have hgz : B.gz = fun s ↦ 2 * (pd 0 (B.Th s) 0 * (B.rc s ^ 3)⁻¹) := by
    funext s
    simp [NodeBackground.gz, Layer.Background.G, e, div_eq_mul_inv]
    ring
  rw [hgz]
  refine ⟨contDiffOn_const.mul (hGs.mul hRs), fun i hi t ht ↦ ?_⟩
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hleib := trow_O10_aux_leib1 hab (fun s ↦ pd 0 (B.Th s) 0) (fun s ↦ (B.rc s ^ 3)⁻¹) hGs hRs n
    (K.P ^ 2) Cw L (by positivity) hL1 (fun i hi t ht ↦ hGb i (hi.trans hn) t ht) hRb i hi t ht
  rw [iteratedDerivWithin_const_mul ht hU (2 : ℝ)
    (((hGs.mul hRs) t ht).of_le (by exact_mod_cast le_top) : ContDiffWithinAt ℝ (i : ℕ) _ _ t)]
  rw [abs_mul, abs_two]
  calc 2 * |iteratedDerivWithin i (fun s ↦ pd 0 (B.Th s) 0 * (B.rc s ^ 3)⁻¹) (Icc B.tIn B.τ) t|
      ≤ 2 * (2 ^ i * K.P ^ 2 * Cw * L ^ i) := by gcongr
    _ ≤ 2 * (2 ^ n * K.P ^ 2 * Cw * L ^ i) := by
        gcongr
        · norm_num
    _ = 2 * 2 ^ n * Cw * K.P ^ 2 * L ^ i := by ring

/-- Time row O10: given time-dependent envelope bounds on the pieces up to `j` at order
`m + 2 M + 3`, the `n`-th time derivative of the source `-g_z` times the swirl of piece `j`
satisfies the vorticity time row with exponent `-1`. -/
theorem trow_O10 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m n j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L → n ≤ jt →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      j ≤ p.M →
      EnvTimeBoundUpToR p R (pieces Pr p R Nprev) (fun _ ↦ C₀) (L + bbar * B.sigma κ) j n
        (m + 2 * p.M + 3) →
      TimeRowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C
        (L + bbar * B.sigma κ) j n m .O10 (-1) := by
  refine ⟨0, fun m n j hj C₀ ↦ ?_⟩
  obtain ⟨Cz, hCz0, hgz⟩ := trow_O10_aux_gz (g := g) n
  refine ⟨2 ^ n * Cz * (|C₀| + 1) + |C₀| + 3 * |Cg| + 1, ?_⟩
  intro p hβ _ κ B R K Nprev hS hA jt L hBT _ hnj bbar hbbar _ hjM hE l q
  have hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg := hS.gauge
  obtain ⟨hNpos, hlog, _, _⟩ := Layer.gauge_basic_bounds p hG
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  set C : ℝ := 2 ^ n * Cz * (|C₀| + 1) + |C₀| + 3 * |Cg| + 1 with hCdef
  have hC1 : 2 ^ n * Cz * |C₀| ≤ C := by
    have : 0 ≤ 2 ^ n * Cz := by positivity
    have := abs_nonneg C₀; have := abs_nonneg Cg; nlinarith
  have hC2 : C₀ + 3 * Cg ≤ C := by
    have := le_abs_self C₀; have := le_abs_self Cg; have := abs_nonneg Cg
    have : 0 ≤ 2 ^ n * Cz * (|C₀| + 1) := by positivity
    linarith
  have hC0 : 0 ≤ C := le_trans (by positivity) hC1
  set Lg := Real.log p.N with hLg
  have hLgpos : 0 < Lg := by linarith
  have hP1 : 1 ≤ K.P := K.P_one
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  set Lr := L + bbar * B.sigma κ with hLr
  have hLLr : L ≤ Lr := le_add_of_nonneg_right (mul_nonneg hbbar hσ0)
  have hLr1 : 1 ≤ Lr := hL1.trans hLLr
  obtain ⟨hgzs, hgzb⟩ := hgz p K jt L hwf hBT hnj
  have hZ : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j := rfl
  set gθ : ℝ → R2 → ℝ := (piece Pr p R Nprev j).th.g l q with hgθ
  have hcoef : (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j RowOmega.O10).g l q =
      fun s x ↦ (-B.gz s) * gθ s x := by rfl
  rw [hcoef]
  have hgJ : Layer.EnvSmooth (Icc B.tIn B.τ) gθ :=
    (piece_jointSmooth_ring Pr β Cg p hβ R K Nprev hS j hj l q).1
  have hcJ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ -B.gz z.1) (Icc B.tIn B.τ ×ˢ univ) :=
    (hgzs.comp contDiffOn_fst fun z hz ↦ (mem_prod.1 hz).1).neg
  refine ⟨hcJ.mul hgJ, fun t ht ↦ ?_⟩
  change Analysis.cnorm m (fun x ↦
      iteratedDerivWithin n (fun s ↦ -B.gz s * gθ s x) (Icc B.tIn B.τ) t) ≤
    ENNReal.ofReal (B.nu κ p.N * l * (C * Real.log p.N ^ C * B.sigma κ * Lr ^ n * envScale p R j t *
      Layer.lamPow p (m + n) * p.N ^ (-1 : ℝ)))
  rw [← hLg]
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : 0 ≤ envScale p R j t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  have hlamdef : ∀ a : ℕ, Layer.lamPow p a = p.N ^ (2 * p.β * (a : ℝ)) := fun a ↦ rfl
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlam : ∀ a : ℕ, 0 < Layer.lamPow p a := fun a ↦ by
    rw [hlamdef]; exact Real.rpow_pos_of_pos hNpos _
  have hlam_mono : ∀ a b : ℕ, a ≤ b → Layer.lamPow p a ≤ Layer.lamPow p b := by
    intro a b hab'
    rw [hlamdef, hlamdef]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab'
      nlinarith [p.β_pos])
  obtain ⟨hk0, hk1, hk2⟩ := hG.kappa
  obtain ⟨hA1, hA2⟩ := hG.Aflat
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hσ : B.sigma κ = Real.sqrt (κ * B.Aflat) := rfl
  have hν0 : 0 ≤ B.nu κ p.N := by rw [hν]; positivity
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · have hg0 : ∀ s, gθ s = fun _ ↦ 0 := fun s ↦ by
      rw [hgθ, hl0]; exact (piece_bands_ring Pr p R Nprev j hj).2.2.2.2.1 q s
    have hz : (fun x ↦ iteratedDerivWithin n (fun s ↦ -B.gz s * gθ s x) (Icc B.tIn B.τ) t) =
        fun _ ↦ (0 : ℝ) := by
      funext x
      have : (fun s ↦ -B.gz s * gθ s x) = fun _ ↦ (0 : ℝ) := by funext s; rw [hg0 s]; simp
      rw [this, iteratedDerivWithin_const]; split_ifs <;> rfl
    rw [hz, hl0]
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    exact Analysis.cnorm_zero_le m _ le_rfl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hlpos
  have hgx : ∀ x, ContDiffOn ℝ ∞ (fun s ↦ gθ s x) (Icc B.tIn B.τ) :=
    fun x ↦ Layer.timeRows_mul_fun_aux_tslice hab gθ hgJ x
  have hLeib : (fun x ↦ iteratedDerivWithin n (fun s ↦ -B.gz s * gθ s x) (Icc B.tIn B.τ) t) =
      fun x ↦ ∑ i ∈ Finset.range (n + 1),
        ((n.choose i : ℝ) * iteratedDerivWithin i (fun s ↦ -B.gz s) (Icc B.tIn B.τ) t) *
        iteratedDerivWithin (n - i) (fun s ↦ gθ s x) (Icc B.tIn B.τ) t := by
    funext x
    have h1 : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ -B.gz s) (Icc B.tIn B.τ) t :=
      (hgzs.neg t ht).of_le (by exact_mod_cast le_top)
    have h2 : ContDiffWithinAt ℝ (n : ℕ) (fun s ↦ gθ s x) (Icc B.tIn B.τ) t :=
      ((hgx x) t ht).of_le (by exact_mod_cast le_top)
    have := iteratedDerivWithin_mul ht hU h1 h2
    rw [show (fun s ↦ -B.gz s * gθ s x) = (fun s ↦ -B.gz s) * (fun s ↦ gθ s x) from rfl, this]
  rw [hLeib]
  have hXs : ∀ i, ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin i (fun s ↦ gθ s x) (Icc B.tIn B.τ) t) :=
    fun i ↦ Layer.timeRows_mul_fun_aux_xsmooth hab gθ hgJ i t ht
  set A1 : ℝ := |C₀| * Lg ^ C₀ * envScale p R j t * Layer.lamPow p (m + n) with hA1
  have hA10 : 0 ≤ A1 := by
    have : 0 < Lg ^ C₀ := Real.rpow_pos_of_pos hLgpos _; have := hlam (m + n); positivity
  have henv_i : ∀ i ≤ n, Analysis.cnorm m (fun x ↦
      iteratedDerivWithin (n - i) (fun s ↦ gθ s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (Lr ^ (n - i) * A1) := by
    intro i hi
    have h := ((hE j hj le_rfl (n - i) (by omega) m (by omega) t ht) l q).1
    simp only [pieces] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have e2 : Layer.lamPow p (m + (n - i)) ≤ Layer.lamPow p (m + n) := hlam_mono _ _ (by omega)
    have h0 : 0 < Lg ^ C₀ := Real.rpow_pos_of_pos hLgpos _
    have := hlam (m + (n - i))
    have hLrp : 0 ≤ Lr ^ (n - i) := pow_nonneg (by linarith) _
    calc C₀ * Real.log p.N ^ C₀ * Lr ^ (n - i) * envScale p R j t * Layer.lamPow p (m + (n - i))
        ≤ |C₀| * Lg ^ C₀ * Lr ^ (n - i) * envScale p R j t * Layer.lamPow p (m + (n - i)) := by
          rw [← hLg]; gcongr; exact le_abs_self _
      _ ≤ |C₀| * Lg ^ C₀ * Lr ^ (n - i) * envScale p R j t * Layer.lamPow p (m + n) := by gcongr
      _ = Lr ^ (n - i) * A1 := by rw [hA1]; ring
  have hgz_i : ∀ i ≤ n, |iteratedDerivWithin i (fun s ↦ -B.gz s) (Icc B.tIn B.τ) t| ≤
      Cz * K.P ^ 2 * L ^ i := by
    intro i hi
    rw [iteratedDerivWithin_fun_neg, abs_neg]
    exact hgzb i hi t ht
  have hLmix : ∀ i ≤ n, L ^ i * Lr ^ (n - i) ≤ Lr ^ n := by
    intro i hi
    calc L ^ i * Lr ^ (n - i) ≤ Lr ^ i * Lr ^ (n - i) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hLLr i)
            (pow_nonneg (by linarith) _)
      _ = Lr ^ n := by rw [← pow_add]; congr 1; omega
  have hterm : ∀ i ∈ Finset.range (n + 1),
      Analysis.cnorm m (fun x ↦
        ((n.choose i : ℝ) * iteratedDerivWithin i (fun s ↦ -B.gz s) (Icc B.tIn B.τ) t) *
        iteratedDerivWithin (n - i) (fun s ↦ gθ s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal ((n.choose i : ℝ) * (Cz * K.P ^ 2 * Lr ^ n * A1)) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hLrp : 0 ≤ Lr ^ (n - i) := pow_nonneg (by linarith) _
    refine (Layer.cnorm_const_mul_le_of_le (mul_nonneg hLrp hA10) (henv_i i hi') _).trans
        (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_mul, Nat.abs_cast]
    have h1 := hgz_i i hi'
    have h2 := hLmix i hi'
    calc (n.choose i : ℝ) * |iteratedDerivWithin i (fun s ↦ -B.gz s) (Icc B.tIn B.τ) t| *
          (Lr ^ (n - i) * A1)
        ≤ (n.choose i : ℝ) * (Cz * K.P ^ 2 * L ^ i) * (Lr ^ (n - i) * A1) := by gcongr
      _ = (n.choose i : ℝ) * (Cz * K.P ^ 2 * (L ^ i * Lr ^ (n - i)) * A1) := by ring
      _ ≤ (n.choose i : ℝ) * (Cz * K.P ^ 2 * Lr ^ n * A1) := by gcongr
  have hsum := Analysis.cnorm_finset_sum_le m
    (fun i x ↦ ((n.choose i : ℝ) * iteratedDerivWithin i (fun s ↦ -B.gz s) (Icc B.tIn B.τ) t) *
      iteratedDerivWithin (n - i) (fun s ↦ gθ s x) (Icc B.tIn B.τ) t) (n + 1)
    (fun i _ ↦ (contDiff_const.mul ((hXs (n - i)).of_le (by exact_mod_cast le_top))))
  refine hsum.trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.sum_mul]
  have hchoose : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hchoose]
  have hgauge : p.gauge Cg = Lg ^ Cg := rfl
  have hApos : 0 < B.Aflat := by linarith
  have hνσ : B.nu κ p.N * B.sigma κ = p.N * κ := by
    rw [hν, hσ, Real.sqrt_div hk0.le, mul_assoc, div_mul_eq_mul_div, ← Real.sqrt_mul hk0.le,
      show κ * (κ * B.Aflat) = (κ * κ) * B.Aflat by ring, Real.sqrt_mul (mul_nonneg hk0.le hk0.le),
      Real.sqrt_mul_self hk0.le, mul_div_assoc, div_self (Real.sqrt_pos.2 hApos).ne', mul_one]
  have hPg : K.P ≤ Lg ^ Cg := hG.P
  have hP2 : K.P ^ 2 ≤ Lg ^ (Cg * 2) := by
    calc K.P ^ 2 ≤ (Lg ^ Cg) ^ 2 := pow_le_pow_left₀ (by linarith) hPg 2
      _ = Lg ^ (Cg * 2) := by
        rw [← Real.rpow_natCast (Lg ^ Cg) 2, ← Real.rpow_mul hLgpos.le]; norm_num
  have hpow : Lg ^ C₀ * Lg ^ (Cg * 2) * Lg ^ Cg ≤ Lg ^ C := by
    rw [← Real.rpow_add hLgpos, ← Real.rpow_add hLgpos]
    exact Real.rpow_le_rpow_of_exponent_le hlog (by linarith)
  have hNinv : p.N * p.N ^ (-1 : ℝ) = 1 := by rw [Real.rpow_neg_one]; field_simp
  have hkey : 2 ^ n * (Cz * K.P ^ 2) * (|C₀| * Lg ^ C₀) ≤ κ * (C * Lg ^ C) := by
    have h1 : 2 ^ n * (Cz * K.P ^ 2) * (|C₀| * Lg ^ C₀) ≤
        (2 ^ n * Cz * |C₀|) * (Lg ^ C₀ * Lg ^ (Cg * 2)) := by
      have : 0 ≤ Lg ^ C₀ := Real.rpow_nonneg hLgpos.le _
      calc 2 ^ n * (Cz * K.P ^ 2) * (|C₀| * Lg ^ C₀) =
            (2 ^ n * Cz * |C₀|) * (Lg ^ C₀ * K.P ^ 2) := by ring
        _ ≤ (2 ^ n * Cz * |C₀|) * (Lg ^ C₀ * Lg ^ (Cg * 2)) := by gcongr
    have h3 : (2 ^ n * Cz * |C₀|) * (Lg ^ C₀ * Lg ^ (Cg * 2)) =
        (Lg ^ Cg)⁻¹ * ((2 ^ n * Cz * |C₀|) * (Lg ^ C₀ * Lg ^ (Cg * 2) * Lg ^ Cg)) := by grind
    have h4 : (Lg ^ Cg)⁻¹ * ((2 ^ n * Cz * |C₀|) * (Lg ^ C₀ * Lg ^ (Cg * 2) * Lg ^ Cg)) ≤
        κ * (C * Lg ^ C) :=
      mul_le_mul (hgauge ▸ hk2) (mul_le_mul hC1 hpow (by positivity) hC0) (by positivity) hk0.le
    linarith [h3.le]
  have hrest : 0 ≤ Lr ^ n * envScale p R j t * Layer.lamPow p (m + n) := by
    have := hlam (m + n); have : 0 ≤ Lr ^ n := pow_nonneg (by linarith) _; positivity
  clear_value A1 C Lr Lg
  subst hA1
  calc 2 ^ n * (Cz * K.P ^ 2 * Lr ^ n *
      (|C₀| * Lg ^ C₀ * envScale p R j t * Layer.lamPow p (m + n)))
      = (2 ^ n * (Cz * K.P ^ 2) * (|C₀| * Lg ^ C₀)) *
        (Lr ^ n * envScale p R j t * Layer.lamPow p (m + n)) := by ring
    _ ≤ (κ * (C * Lg ^ C)) * (Lr ^ n * envScale p R j t * Layer.lamPow p (m + n)) :=
        mul_le_mul_of_nonneg_right hkey hrest
    _ ≤ (κ * (C * Lg ^ C)) * (Lr ^ n * envScale p R j t * Layer.lamPow p (m + n)) * l := by
        have h0 : 0 ≤ (κ * (C * Lg ^ C)) * (Lr ^ n * envScale p R j t * Layer.lamPow p (m + n)) :=
          mul_nonneg (mul_nonneg hk0.le (mul_nonneg hC0 (Real.rpow_nonneg hLgpos.le _))) hrest
        calc _ = (κ * (C * Lg ^ C)) *
              (Lr ^ n * envScale p R j t * Layer.lamPow p (m + n)) * 1 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hl1 h0
    _ = (p.N * κ) * l * (C * Lg ^ C * Lr ^ n * envScale p R j t *
        Layer.lamPow p (m + n) * p.N ^ (-1 : ℝ)) := by
        grind
    _ = B.nu κ p.N * l * (C * Lg ^ C * B.sigma κ * Lr ^ n * envScale p R j t *
        Layer.lamPow p (m + n) * p.N ^ (-1 : ℝ)) := by
        grind

/-- Node time rows of `h` up to space order `M` pass to its Taylor polynomial of degree `M` at every
space order, with the same bounds. -/
private theorem trow_O11_s_cyl_2_aux_n_tTrows {a b : ℝ} (hab : a < b) {h : ℝ → R2 → ℝ}
    (M : ℕ) {jm : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ} (hA0 : ∀ j m t, 0 ≤ A j m t)
    (hh : Layer.NodeTimeRows (Icc a b) h jm M A) (mt : ℕ) :
    Layer.NodeTimeRows (Icc a b) (fun t x ↦ Analysis.taylorTrunc M (h t) x) jm mt A := by
  have hU := uniqueDiffOn_Icc hab
  obtain ⟨ρ, hρ, hj⟩ := hh.1
  have hfam : (fun t x ↦ Analysis.taylorTrunc M (h t) x) = fun t x ↦
      Analysis.Poly.eval (Analysis.jet M (h t)) x := by
    funext t x; rw [Analysis.D3_1_eval_jet]
  rw [hfam]
  have hcoord : ∀ ij : Analysis.Idx M,
      ContDiffOn ℝ ∞ (fun t ↦ Analysis.jet M (h t) ij) (Icc a b) := by
    intro ij
    change ContDiffOn ℝ ∞ (fun t ↦
        iteratedPartialDeriv (List.replicate ij.val.1 (0 : Fin 2) ++
          List.replicate ij.val.2 (1 : Fin 2)) (h t) 0) (Icc a b)
    exact Layer.nodeRows_smooth_aux_node hab hρ hj _
  have hXt : ContDiffOn ℝ ∞ (fun t ↦ Analysis.jet M (h t)) (Icc a b) := contDiffOn_pi.2 hcoord
  refine Layer.nodeRows_poly hab (fun t ↦ Analysis.jet M (h t)) hXt (A := A) hA0 ?_ mt
  intro j' hj' t ht ij
  set w₀ : List (Fin 2) := List.replicate ij.val.1 (0 : Fin 2) ++
      List.replicate ij.val.2 (1 : Fin 2) with hw₀
  have hlen : w₀.length = (ij.val.1 : ℕ) + (ij.val.2 : ℕ) := by simp [hw₀]
  have hproj : iteratedDerivWithin j' (fun t ↦ Analysis.jet M (h t)) (Icc a b) t ij =
      iteratedDerivWithin j' (fun s ↦ iteratedPartialDeriv w₀ (h s) 0) (Icc a b) t := by
    have hXt' : ContDiffWithinAt ℝ (j' : ℕ) (fun t ↦ Analysis.jet M (h t)) (Icc a b) t :=
      (hXt t ht).of_le (by exact_mod_cast le_top)
    have h :=
      Layer.timeRows_Xt_aux_clm (ContinuousLinearMap.proj ij : Analysis.Poly M →L[ℝ] ℝ) hXt' hU ht
    rw [ContinuousLinearMap.proj_apply] at h
    rw [← h]
    rfl
  rw [hproj, ← hlen]
  exact hh.2 w₀ (by rw [hlen]; exact ij.property) j' hj' t ht

/-- The Taylor polynomial of degree `M` of `1 / r` has node time rows up to time order `i + 1`. -/
theorem trow_O11_s_cyl_2_aux_n_PMinvRRows {κ : ℝ} {g : RingGeom} {p : Layer.LayerParams}
    {B : NodeBackground g}
    {K : Layer.S4Const} {i : ℕ} {L : ℝ} (hBT : BgTimeDataRing κ p B K i L)
    (hW : B.WellFormed) (mt : ℕ)
    {c : ℝ} (hc : 2 ≤ c) :
    Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ B.PMinvR p.M t x) (i + 1) mt
      (fun j m _ ↦ (7 * g.r₀ / 8)⁻¹ *
        (36 * c ^ 12 * (max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹)) * 4 ^ p.M * 1) ^ m *
        (Layer.rowG c j * (3 * c ^ 6 *
          (max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹)) * max L 1) ^ j)) := by
  have hab := hW.tIn_lt
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hL0 : 0 ≤ L := hP0.trans hBT.planar.P_le
  have hr0 := g.r₀_pos; have hR0 := g.R₀_pos
  have hrc := trow_O7_aux_d_rcRows hBT hW
  have har : ∀ j ≤ i + 1, (if j = 0 then g.r₀ + g.R₀ / 2 else K.P * L ^ (j - 1)) ≤
      (g.r₀ + g.R₀ / 2 + K.P) * (Layer.rowG c j * max L 1 ^ j) := by
    intro j _
    have hG1 : 1 ≤ Layer.rowG c j := by unfold Layer.rowG; exact one_le_pow₀ (by linarith)
    have hL1 : 1 ≤ max L 1 := le_max_right _ _
    have hLj : 1 ≤ max L 1 ^ j := one_le_pow₀ hL1
    have hprod : 1 ≤ Layer.rowG c j * max L 1 ^ j := by nlinarith
    split_ifs with hj
    · nlinarith
    · have hLpow : L ^ (j - 1) ≤ max L 1 ^ j := by
        calc L ^ (j - 1) ≤ max L 1 ^ (j - 1) := pow_le_pow_left₀ hL0 (le_max_left _ _) _
          _ ≤ max L 1 ^ j := pow_le_pow_right₀ hL1 (by omega)
      have : K.P * L ^ (j - 1) ≤ K.P * (Layer.rowG c j * max L 1 ^ j) := by
        refine mul_le_mul_of_nonneg_left ?_ hP0
        calc L ^ (j - 1) ≤ max L 1 ^ j := hLpow
          _ = 1 * max L 1 ^ j := (one_mul _).symm
          _ ≤ Layer.rowG c j * max L 1 ^ j := mul_le_mul_of_nonneg_right hG1 (by positivity)
      nlinarith
  have hinv := trow_O7_aux_d_radInvRows hab hrc p.M hc (le_max_right L 1) har
    (fun t ht ↦ hW.node_ok t ht)
  exact trow_O11_s_cyl_2_aux_n_tTrows hab p.M
    (fun j m _ ↦ by unfold Layer.rowG; positivity) hinv mt

/-- Node time rows of the Taylor polynomials of degree `M` of `1 / r ^ 3`, the effective buoyancy
field, the pumping field, `Ω / r` and `r_c / r`, all in the shape `A (8 Λb) ^ m rowG c j Rb ^ j`. -/
theorem trow_O11_s_cyl_2_aux_n_PMfamRows {κ : ℝ} {g : RingGeom} {p : Layer.LayerParams}
    {B : NodeBackground g}
    {K : Layer.S4Const} {i : ℕ} {L : ℝ} (hBT : BgTimeDataRing κ p B K i L)
    (hW : B.WellFormed) {c : ℝ}
    (hc : 2 ≤ c) (mt : ℕ) :
    let κ' : ℝ := max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹)
    let L1 : ℝ := max L 1
    let Λb : ℝ := 36 * c ^ 12 * κ' * 4 ^ p.M * K.P
    let Rb : ℝ := 3 * c ^ 6 * κ' * L1
    let δi : ℝ := (7 * g.r₀ / 8)⁻¹
    Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ B.PMinvR3 p.M t x) i mt
      (fun j m _ ↦ (9 * c ^ 12 * δi ^ 3) * (8 * Λb) ^ m * (Layer.rowG c j * Rb ^ j)) ∧
    Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ B.PMkappa p.M t x) i mt
      (fun j m _ ↦ (54 * c ^ 18 * K.P * δi ^ 3) * (8 * Λb) ^ m * (Layer.rowG c j * Rb ^ j)) ∧
    Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ B.PMgz p.M t x) i mt
      (fun j m _ ↦ (54 * c ^ 18 * K.P ^ 2 * δi ^ 3) * (8 * Λb) ^ m * (Layer.rowG c j * Rb ^ j)) ∧
    Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ B.PMOmOverR p.M t x) i mt
      (fun j m _ ↦ (3 * c ^ 6 * K.P * δi) * (8 * Λb) ^ m * (Layer.rowG c j * Rb ^ j)) ∧
    Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ B.PMrcOverR p.M t x) i mt
      (fun j m _ ↦ (3 * c ^ 6 * (g.r₀ + g.R₀ / 2 + K.P) * δi) * (8 * Λb) ^ m *
        (Layer.rowG c j * Rb ^ j)) := by
  intro κ' L1 Λb Rb δi
  obtain ⟨hOm, hTh, hdTh, hinv, hrcN⟩ := trow_O7_aux_d_baseShp hBT hW hc
  have hab := hW.tIn_lt
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := zero_le_one.trans hP1
  have hr0 := g.r₀_pos; have hR0 := g.R₀_pos
  have hδ0 : 0 < δi := by positivity
  have hΛ0 : 0 ≤ Λb := by positivity
  have hRb0 : 0 ≤ Rb := by positivity
  have hΛ2 : Λb ≤ 2 * Λb := by linarith
  have hΛ4 : 2 * Λb ≤ 4 * Λb := by linarith
  have hΛ48 : 4 * Λb ≤ 8 * Λb := by linarith
  have hinv2 := Layer.nodeRows_shp_mul hab hc (fun _ ↦ hδ0.le) (fun _ ↦ hδ0.le) hΛ0
      le_rfl hΛ0 le_rfl
      hRb0 le_rfl hRb0 le_rfl
    hinv hinv
  have hinv3 := Layer.nodeRows_shp_mul hab hc (fun _ ↦ by positivity) (fun _ ↦ hδ0.le)
      (by positivity) le_rfl hΛ0 hΛ2
    hRb0 le_rfl hRb0 le_rfl hinv2 hinv
  have hinv3' : Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ (B.rad t x ^ 3)⁻¹) i p.M
      (fun j m _ ↦ (9 * c ^ 12 * δi ^ 3) * (4 * Λb) ^ m * (Layer.rowG c j * Rb ^ j)) := by
    refine Layer.nodeRows_mono (Layer.nodeRows_sum_aux_congr hinv3 fun t x ↦ ?_) le_rfl le_rfl
        fun j _ m _ t _ ↦ le_of_eq ?_
    · rw [← inv_pow]; ring
    · ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := trow_O11_s_cyl_2_aux_n_tTrows hab p.M
        (fun j m _ ↦ by unfold Layer.rowG; positivity) hinv3' mt
    exact Layer.nodeRows_shp_regrade hc (fun _ ↦ by positivity) (fun _ _ ↦ le_rfl) (by positivity)
        hΛ48 hRb0 le_rfl h
  · have hk := Layer.nodeRows_shp_mul hab hc (fun _ ↦ hP0) (fun _ ↦ by positivity) hΛ0
        (hΛ2.trans hΛ4)
      (by positivity) le_rfl hRb0 le_rfl hRb0 le_rfl hTh hinv3'
    have hk2 := Layer.nodeRows_const_mul hab hk 2
    have hk3 : Layer.NodeTimeRows (Icc B.tIn B.τ) B.kappaEffN i p.M
        (fun j m _ ↦ (54 * c ^ 18 * K.P * δi ^ 3) * (8 * Λb) ^ m * (Layer.rowG c j * Rb ^ j)) := by
      refine Layer.nodeRows_mono (Layer.nodeRows_sum_aux_congr hk2 fun t x ↦ ?_) le_rfl le_rfl
          fun j _ m _ t _ ↦ le_of_eq ?_
      · show 2 * (B.Th t x * (B.rad t x ^ 3)⁻¹) = B.kappaEffN t x
        unfold NodeBackground.kappaEffN; ring
      · rw [abs_two]; ring
    exact trow_O11_s_cyl_2_aux_n_tTrows hab p.M (fun j m _ ↦ by
      unfold Layer.rowG; positivity) hk3 mt
  · have hk := Layer.nodeRows_shp_mul hab hc (fun _ ↦ by positivity) (fun _ ↦ by positivity) hΛ0
        (hΛ2.trans hΛ4)
      (by positivity) le_rfl hRb0 le_rfl hRb0 le_rfl hdTh hinv3'
    have hk2 := Layer.nodeRows_const_mul hab hk 2
    have hk3 : Layer.NodeTimeRows (Icc B.tIn B.τ) B.gzField i p.M
        (fun j m _ ↦ (54 * c ^ 18 * K.P ^ 2 * δi ^ 3) * (8 * Λb) ^ m *
          (Layer.rowG c j * Rb ^ j)) := by
      refine Layer.nodeRows_mono (Layer.nodeRows_sum_aux_congr hk2 fun t x ↦ ?_) le_rfl le_rfl
          fun j _ m _ t _ ↦ le_of_eq ?_
      · show 2 * (pd 0 (B.Th t) x * (B.rad t x ^ 3)⁻¹) = B.gzField t x
        unfold NodeBackground.gzField; ring
      · rw [abs_two]; ring
    exact trow_O11_s_cyl_2_aux_n_tTrows hab p.M (fun j m _ ↦ by
      unfold Layer.rowG; positivity) hk3 mt
  · have hk := Layer.nodeRows_shp_mul hab hc (fun _ ↦ hP0) (fun _ ↦ hδ0.le) hΛ0 le_rfl
        hΛ0 le_rfl hRb0
        le_rfl hRb0 le_rfl
      hOm hinv
    have hk3 : Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ B.Om t x / B.rad t x) i p.M
        (fun j m _ ↦ (3 * c ^ 6 * K.P * δi) * (8 * Λb) ^ m * (Layer.rowG c j * Rb ^ j)) := by
      refine Layer.nodeRows_shp_regrade hc (fun _ ↦ by positivity) (fun _ _ ↦ le_of_eq (by ring))
          (by positivity)
        (hΛ4.trans hΛ48) hRb0 le_rfl (Layer.nodeRows_sum_aux_congr hk fun t x ↦ ?_)
      ring
    exact trow_O11_s_cyl_2_aux_n_tTrows hab p.M (fun j m _ ↦ by
      unfold Layer.rowG; positivity) hk3 mt
  · have hk := Layer.nodeRows_shp_mul hab hc (fun _ ↦ by positivity) (fun _ ↦ hδ0.le) hΛ0 le_rfl hΛ0
        le_rfl hRb0 le_rfl
      hRb0 le_rfl hrcN hinv
    have hk3 : Layer.NodeTimeRows (Icc B.tIn B.τ) (fun t x ↦ B.rc t / B.rad t x) i p.M
        (fun j m _ ↦ (3 * c ^ 6 * (g.r₀ + g.R₀ / 2 + K.P) * δi) * (8 * Λb) ^ m *
          (Layer.rowG c j * Rb ^ j)) := by
      refine Layer.nodeRows_shp_regrade hc (fun _ ↦ by positivity) (fun _ _ ↦ le_of_eq (by ring))
          (by positivity)
        (hΛ4.trans hΛ48) hRb0 le_rfl (Layer.nodeRows_sum_aux_congr hk fun t x ↦ ?_)
      ring
    exact trow_O11_s_cyl_2_aux_n_tTrows hab p.M (fun j m _ ↦ by
      unfold Layer.rowG; positivity) hk3 mt

/-- The analogue of `trow_O9_s_unq_4_aux_c2_coeffBall` for the Taylor polynomial minus its node
value: the same ball bound with an extra factor `ℓ'` at order zero. -/
private theorem trow_O11_s_cyl_2_aux_coeffBall1 {a₀ b₀ : ℝ} (hab : a₀ < b₀) {h : ℝ → R2 → ℝ}
    (M : ℕ) {jm : ℕ}
    {A : ℕ → ℕ → ℝ → ℝ} (hh : Layer.NodeTimeRows (Icc a₀ b₀) h jm M A) {Abar : ℕ → ℝ → ℝ}
    (hAbar0 : ∀ a t, 0 ≤ Abar a t)
    (hAA : ∀ a ≤ jm, ∀ m ≤ M, ∀ t ∈ Icc a₀ b₀, A a m t ≤ Abar a t) :
    Layer.EnvSmooth (Icc a₀ b₀) (fun t x ↦ Analysis.taylorTrunc M (h t) x - h t 0) ∧
    ∀ a ≤ jm, ∀ t ∈ Icc a₀ b₀, ∀ (ℓ' : ℝ), 0 < ℓ' → ℓ' ≤ 1 → ∀ (w : List (Fin 2)),
      ∀ (e : ℕ), max (1 - w.length) 0 = e → ∀ y : R2, ‖y‖ ≤ 2 * ℓ' →
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin a (fun s ↦ Analysis.taylorTrunc M (h s) x - h s 0)
              (Icc a₀ b₀) t) y| ≤
          ((M : ℝ) + 1) ^ 2 * (Abar a t * ((M : ℝ) + 1) ^ (M + 2) *
            ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) * ℓ' ^ e := by
  obtain ⟨hsm, hrepr⟩ := trow_O7_aux_p_coeffRepr1 hab M hh hAbar0 hAA
  refine ⟨hsm, fun a ha t ht ℓ' hℓ hℓ1 w e he y hy ↦ ?_⟩
  obtain ⟨G, hG, hder⟩ := hrepr a ha t ht
  rw [hder]
  exact trow_O11_s_cyl_2_aux_polyBall1 G (Abar a t) ℓ' (hAbar0 a t) hℓ hℓ1 hG w e he y hy

/-- The pumping polynomial minus `g_z` is jointly smooth, and every space derivative of its `a`-th
time derivative, `a ≤ i`, on the ball of radius `2 ℓ'` is at most `Az a` times the polynomial
constant `(M + 1) ^ 2 (M + 1) ^ (M + 2) (M + 1) ^ (M + 2) 2 ^ M`, with an extra `ℓ'` at order zero.
-/
private theorem trow_O11_s_cyl_2_aux_PMgzTime {κ : ℝ} {g : RingGeom} {p : Layer.LayerParams}
    {B : NodeBackground g}
    {K : Layer.S4Const} {i : ℕ} {L : ℝ} (hBT : BgTimeDataRing κ p B K i L) (hW : B.WellFormed) :
    let κ' : ℝ := max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹)
    let L1 : ℝ := max L 1
    let Λb : ℝ := 36 * (2 : ℝ) ^ 12 * κ' * 4 ^ p.M * K.P
    let Rb : ℝ := 3 * (2 : ℝ) ^ 6 * κ' * L1
    let δi : ℝ := (7 * g.r₀ / 8)⁻¹
    let Az : ℕ → ℝ := fun a ↦
      (54 * (2 : ℝ) ^ 18 * K.P ^ 2 * δi ^ 3) * (8 * Λb) ^ p.M * (Layer.rowG 2 a * Rb ^ a)
    Layer.EnvSmooth (Icc B.tIn B.τ) (fun t x ↦ B.PMgz p.M t x - B.gz t) ∧
    ∀ a ≤ i, ∀ t ∈ Icc B.tIn B.τ, ∀ (ℓ' : ℝ), 0 < ℓ' → ℓ' ≤ 1 → ∀ (w : List (Fin 2)),
      ∀ (e : ℕ), max (1 - w.length) 0 = e → ∀ y : R2, ‖y‖ ≤ 2 * ℓ' →
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin a (fun s ↦ B.PMgz p.M s x - B.gz s) (Icc B.tIn B.τ) t) y| ≤
          ((p.M : ℝ) + 1) ^ 2 * (Az a * ((p.M : ℝ) + 1) ^ (p.M + 2) *
            ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M) * ℓ' ^ e := by
  intro κ' L1 Λb Rb δi Az
  have hab := hW.tIn_lt
  have hP1 : 1 ≤ K.P := K.P_one
  have hr0 := g.r₀_pos; have hR0 := g.R₀_pos
  have hκ1 : 1 ≤ κ' := le_max_left _ _
  have hΛb1 : 1 ≤ 8 * Λb := by
    have : (1 : ℝ) ≤ Λb := by
      change 1 ≤ 36 * (2 : ℝ) ^ 12 * κ' * 4 ^ p.M * K.P
      have h4 : (1 : ℝ) ≤ 4 ^ p.M := one_le_pow₀ (by norm_num)
      have := mul_le_mul hκ1 h4 zero_le_one (zero_le_one.trans hκ1)
      nlinarith
    linarith
  obtain ⟨-, hz⟩ := trow_O7_aux_d_kappaEffRows hBT hW (c := 2) le_rfl
  have hmono : ∀ a ≤ i, ∀ m ≤ p.M, ∀ t ∈ Icc B.tIn B.τ,
      (54 * (2 : ℝ) ^ 18 * K.P ^ 2 * δi ^ 3) * (8 * Λb) ^ m * (Layer.rowG 2 a * Rb ^ a) ≤ Az a := by
    intro a _ m hm t _
    change _ ≤ (54 * (2 : ℝ) ^ 18 * K.P ^ 2 * δi ^ 3) * (8 * Λb) ^ p.M * (Layer.rowG 2 a * Rb ^ a)
    have hG : 0 ≤ Layer.rowG 2 a * Rb ^ a := by unfold Layer.rowG; positivity
    exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛb1 hm) (by positivity)) hG
  have hAz0 : ∀ a, 0 ≤ Az a := fun a ↦ by
    change (0 : ℝ) ≤ (54 * (2 : ℝ) ^ 18 * K.P ^ 2 * δi ^ 3) * (8 * Λb) ^ p.M *
        (Layer.rowG 2 a * Rb ^ a)
    unfold Layer.rowG; positivity
  have h := trow_O11_s_cyl_2_aux_coeffBall1 hab p.M hz (Abar := fun a _ ↦ Az a)
      (fun a _ ↦ hAz0 a) hmono
  have hfun : (fun t x ↦ B.PMgz p.M t x - B.gz t) = fun t x ↦
      Analysis.taylorTrunc p.M (B.gzField t) x - B.gzField t 0 := by
    funext t x; rw [trow_O9_s_unq_4_aux_c2_gz_node]; rfl
  rw [hfun]
  refine ⟨h.1, fun a ha t ht ℓ' hℓ hℓ1 w e he y hy ↦ ?_⟩
  have hfx : (fun x ↦ iteratedDerivWithin a (fun s ↦ B.PMgz p.M s x - B.gz s) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin a (fun s ↦
        Analysis.taylorTrunc p.M (B.gzField s) x - B.gzField s 0)
        (Icc B.tIn B.τ) t := by
    funext x; congr 1; funext s; rw [trow_O9_s_unq_4_aux_c2_gz_node]; rfl
  rw [hfx]
  exact h.2 a ha t ht ℓ' hℓ hℓ1 w e he y hy

/-- The coefficient bound `Az a` of the pumping rows is at most `CZ P ^ (e + 2 M + i) L ^ a`, with
`CZ` free of `P` and `L`. -/
private theorem trow_O11_s_cyl_2_aux_AzBound (g : RingGeom) {P L : ℝ} (hP1 : 1 ≤ P)
    (hL1 : 1 ≤ L) (M i e : ℕ) :
    let κ' : ℝ := max 1 ((g.r₀ + g.R₀ / 2 + P + 1) * (7 * g.r₀ / 8)⁻¹)
    let L1 : ℝ := max L 1
    let Λb : ℝ := 36 * (2 : ℝ) ^ 12 * κ' * 4 ^ M * P
    let Rb : ℝ := 3 * (2 : ℝ) ^ 6 * κ' * L1
    let δi : ℝ := (7 * g.r₀ / 8)⁻¹
    let κ₁ : ℝ := max 1 ((g.r₀ + g.R₀ / 2 + 2) * (7 * g.r₀ / 8)⁻¹)
    let CZ : ℝ := 54 * (2 : ℝ) ^ 18 * δi ^ 3 * (8 * (36 * (2 : ℝ) ^ 12 * κ₁ * 4 ^ M)) ^ M *
      Layer.rowG 2 i * (3 * (2 : ℝ) ^ 6 * κ₁) ^ i
    ∀ a ≤ i, (54 * (2 : ℝ) ^ 18 * P ^ e * δi ^ 3) * (8 * Λb) ^ M * (Layer.rowG 2 a * Rb ^ a) ≤
      CZ * P ^ (e + 2 * M + i) * L ^ a := by
  intro κ' L1 Λb Rb δi κ₁ CZ a ha
  have hr0 := g.r₀_pos; have hR0 := g.R₀_pos
  have hδ0 : 0 < δi := by positivity
  have hP0 : 0 ≤ P := zero_le_one.trans hP1
  have hκ₁1 : 1 ≤ κ₁ := le_max_left _ _
  have hL1eq : L1 = L := max_eq_left hL1
  have hκ : κ' ≤ κ₁ * P := by
    have h1 : (g.r₀ + g.R₀ / 2 + P + 1) * (7 * g.r₀ / 8)⁻¹ ≤
        ((g.r₀ + g.R₀ / 2 + 2) * (7 * g.r₀ / 8)⁻¹) * P := by
      rw [mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ hδ0.le
      nlinarith
    refine max_le ?_ (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hP0))
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ κ₁ * P := mul_le_mul hκ₁1 hP1 zero_le_one (zero_le_one.trans hκ₁1)
  set C₁ : ℝ := 8 * (36 * (2 : ℝ) ^ 12 * κ₁ * 4 ^ M) with hC₁
  have hΛ : 8 * Λb ≤ C₁ * P ^ 2 := by
    change 8 * (36 * (2 : ℝ) ^ 12 * κ' * 4 ^ M * P) ≤ C₁ * P ^ 2
    rw [hC₁]
    have : 36 * (2 : ℝ) ^ 12 * κ' * 4 ^ M * P ≤
        36 * (2 : ℝ) ^ 12 * (κ₁ * P) * 4 ^ M * P := by gcongr
    nlinarith [this]
  have hΛ0 : 0 ≤ 8 * Λb := by positivity
  have hΛM : (8 * Λb) ^ M ≤ C₁ ^ M * P ^ (2 * M) := by
    calc (8 * Λb) ^ M ≤ (C₁ * P ^ 2) ^ M := pow_le_pow_left₀ hΛ0 hΛ M
      _ = C₁ ^ M * P ^ (2 * M) := by rw [mul_pow, ← pow_mul]
  have hRb : Rb ≤ (3 * (2 : ℝ) ^ 6 * κ₁) * P * L := by
    change 3 * (2 : ℝ) ^ 6 * κ' * L1 ≤ _
    rw [hL1eq]
    have : 3 * (2 : ℝ) ^ 6 * κ' ≤ 3 * (2 : ℝ) ^ 6 * (κ₁ * P) := by gcongr
    nlinarith
  have hRb0 : 0 ≤ Rb := by positivity
  have hbase1 : 1 ≤ (3 * (2 : ℝ) ^ 6 * κ₁) * P := by nlinarith
  have hRba : Rb ^ a ≤ (3 * (2 : ℝ) ^ 6 * κ₁) ^ i * P ^ i * L ^ a := by
    calc Rb ^ a ≤ ((3 * (2 : ℝ) ^ 6 * κ₁) * P * L) ^ a := pow_le_pow_left₀ hRb0 hRb a
      _ = ((3 * (2 : ℝ) ^ 6 * κ₁) * P) ^ a * L ^ a := by rw [mul_pow]
      _ ≤ ((3 * (2 : ℝ) ^ 6 * κ₁) * P) ^ i * L ^ a :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase1 ha) (by positivity)
      _ = (3 * (2 : ℝ) ^ 6 * κ₁) ^ i * P ^ i * L ^ a := by rw [mul_pow]
  have hrow : Layer.rowG 2 a ≤ Layer.rowG 2 i := by
    unfold Layer.rowG; exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) 2)
  have hrow0 : 0 ≤ Layer.rowG 2 a := by unfold Layer.rowG; positivity
  calc (54 * (2 : ℝ) ^ 18 * P ^ e * δi ^ 3) * (8 * Λb) ^ M * (Layer.rowG 2 a * Rb ^ a)
      ≤ (54 * (2 : ℝ) ^ 18 * P ^ e * δi ^ 3) * (C₁ ^ M * P ^ (2 * M)) *
          (Layer.rowG 2 i * ((3 * (2 : ℝ) ^ 6 * κ₁) ^ i * P ^ i * L ^ a)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hΛM (by positivity))
          (mul_le_mul hrow hRba (by positivity) (hrow0.trans hrow)) (by positivity) (by positivity)
    _ = CZ * P ^ (e + 2 * M + i) * L ^ a := by ring

/-- The bound of `trow_O11_s_cyl_2_aux_PMgzTime` with the constants separated:
`Kpoly CZ P ^ (2 + 2 M + i) L ^ a`, times `ℓ'` at order zero. -/
theorem trow_O11_s_cyl_2_aux_PMgzTimeL {κ : ℝ} {g : RingGeom} {p : Layer.LayerParams}
    {B : NodeBackground g}
    {K : Layer.S4Const} {i : ℕ} {L : ℝ} (hBT : BgTimeDataRing κ p B K i L) (hW : B.WellFormed) :
    let δi : ℝ := (7 * g.r₀ / 8)⁻¹
    let κ₁ : ℝ := max 1 ((g.r₀ + g.R₀ / 2 + 2) * (7 * g.r₀ / 8)⁻¹)
    let CZ : ℝ := 54 * (2 : ℝ) ^ 18 * δi ^ 3 * (8 * (36 * (2 : ℝ) ^ 12 * κ₁ * 4 ^ p.M)) ^
      p.M * Layer.rowG 2 i *
      (3 * (2 : ℝ) ^ 6 * κ₁) ^ i
    let Kpoly : ℝ := ((p.M : ℝ) + 1) ^ 2 *
      (((p.M : ℝ) + 1) ^ (p.M + 2) * ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M)
    Layer.EnvSmooth (Icc B.tIn B.τ) (fun t x ↦ B.PMgz p.M t x - B.gz t) ∧
    ∀ a ≤ i, ∀ t ∈ Icc B.tIn B.τ, ∀ (ℓ' : ℝ), 0 < ℓ' → ℓ' ≤ 1 → ∀ (w : List (Fin 2)),
      ∀ (e : ℕ), max (1 - w.length) 0 = e → ∀ y : R2, ‖y‖ ≤ 2 * ℓ' →
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin a (fun s ↦ B.PMgz p.M s x - B.gz s) (Icc B.tIn B.τ) t) y| ≤
          Kpoly * CZ * K.P ^ (2 + 2 * p.M + i) * L ^ a * ℓ' ^ e := by
  intro δi κ₁ CZ Kpoly
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hBT.planar.P_le
  obtain ⟨hsm, hb⟩ := trow_O11_s_cyl_2_aux_PMgzTime hBT hW
  have hAz := trow_O11_s_cyl_2_aux_AzBound g hP1 hL1 p.M i 2
  refine ⟨hsm, fun a ha t ht ℓ' hℓ hℓ1 w e he y hy ↦ (hb a ha t ht ℓ' hℓ hℓ1 w e he y hy).trans ?_⟩
  have h1 := hAz a ha
  calc ((p.M : ℝ) + 1) ^ 2 * ((54 * (2 : ℝ) ^ 18 * K.P ^ 2 * δi ^ 3) *
          (8 * (36 * (2 : ℝ) ^ 12 * max 1
            ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹) * 4 ^ p.M * K.P)) ^ p.M *
          (Layer.rowG 2 a * (3 * (2 : ℝ) ^ 6 *
            max 1 ((g.r₀ + g.R₀ / 2 + K.P + 1) * (7 * g.r₀ / 8)⁻¹) * max L 1) ^ a) *
          ((p.M : ℝ) + 1) ^ (p.M + 2) * ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M) * ℓ' ^ e
      ≤ ((p.M : ℝ) + 1) ^ 2 * ((CZ * K.P ^ (2 + 2 * p.M + i) * L ^ a) *
          ((p.M : ℝ) + 1) ^ (p.M + 2) * ((p.M : ℝ) + 1) ^ (p.M + 2) * 2 ^ p.M) * ℓ' ^ e := by
        gcongr
    _ = Kpoly * CZ * K.P ^ (2 + 2 * p.M + i) * L ^ a * ℓ' ^ e := by ring

end Layer
end Ring
end EulerBlowup
