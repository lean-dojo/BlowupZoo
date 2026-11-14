/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Regularity.RecipeRegOps.PacketOps
import EulerBlowup.Layer.TimeRates.RowsG1G3O4
import EulerBlowup.Layer.TimeRates.RowsO1O14
import EulerBlowup.Layer.TimeRates.RowsO5O12O13
import EulerBlowup.Layer.TimeRates.RowsO7O9O10

public import EulerBlowup.Layer.TimeRates.Sources.SwirlTorque

/-!
# Time row O11 and the time bound of the sources

The pumping polynomial minus `g_z` has time rows with constants uniform over well-formed node
backgrounds (`trow_O11_aux_PMgzTimeL`), which gives time row O11 of the vorticity table
(`trow_O11`). With all rows, envelope time bounds on the pieces up to `j` make the sources of piece
`j` jointly smooth and give them the source time bound at every time of the stage
(`timeRows_src_ring`).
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

/-- For each `M` and `jm` one pair `CZ`, `eZ` works for every well-formed node background with
`L ≥ 1`: the pumping polynomial minus `g_z` is jointly smooth, and every space derivative of its
`a`-th time derivative on the ball of radius `2 ℓ'` is at most `CZ P ^ eZ L ^ a`, times `ℓ'` at
order zero. -/
private theorem trow_O11_aux_PMgzTimeL (g : RingGeom) (M jm : ℕ) : ∃ CZ : ℝ, 0 ≤ CZ ∧ ∃ eZ : ℕ,
    ∀ (p : Layer.LayerParams), p.M = M →
    ∀ {κ : ℝ} {B : NodeBackground g} (K : Layer.S4Const) (L : ℝ),
      BgTimeDataRing κ p B K jm L → B.WellFormed → 1 ≤ L →
      Layer.EnvSmooth (Icc B.tIn B.τ) (fun t x ↦ B.PMgz p.M t x - B.gz t) ∧
      ∀ a ≤ jm, ∀ t ∈ Icc B.tIn B.τ, ∀ (ℓ' : ℝ), 0 < ℓ' → ℓ' ≤ 1 →
      ∀ (w : List (Fin 2)) (y : R2), ‖y‖ ≤ 2 * ℓ' →
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin a (fun s ↦ B.PMgz p.M s x - B.gz s) (Icc B.tIn B.τ) t) y| ≤
          CZ * K.P ^ eZ * L ^ a * ℓ' ^ (max (1 - w.length) 0) := by
  have hr := g.r₀_pos
  refine ⟨(((M : ℝ) + 1) ^ 2 * (((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M)) *
      (54 * (2 : ℝ) ^ 18 * ((7 * g.r₀ / 8)⁻¹) ^ 3 *
        (8 * (36 * (2 : ℝ) ^ 12 * (max 1 ((g.r₀ + g.R₀ / 2 + 2) * (7 * g.r₀ / 8)⁻¹)) * 4 ^ M)) ^
          M * Layer.rowG 2 jm *
        (3 * (2 : ℝ) ^ 6 * (max 1 ((g.r₀ + g.R₀ / 2 + 2) * (7 * g.r₀ / 8)⁻¹))) ^ jm),
    by unfold Layer.rowG; positivity, 2 + 2 * M + jm, ?_⟩
  intro p hM κ B K L hBT hW _
  have h := trow_O11_s_cyl_2_aux_PMgzTimeL hBT hW
  refine ⟨h.1, fun a ha t ht ℓ' hℓ hℓ1 w y hy ↦ ?_⟩
  have h2 := h.2 a ha t ht ℓ' hℓ hℓ1 w _ rfl y hy
  rw [hM] at h2 ⊢
  exact h2

/-- `N ^ (2β a) (γ N ^ (-2β)) ^ e ≤ γ N ^ (2β m) N ^ (-2β)` when `a + b ≤ m`, with `e = 1` for
`b = 0` and `e = 0` otherwise. -/
private theorem trow_O11_aux_scale (N β γ : ℝ) (hN : 1 ≤ N) (hβ : 0 < β) (hγ : 1 ≤ γ)
    (m a b : ℕ) (hab : a + b ≤ m) :
    N ^ (2 * β * (a : ℝ)) * (γ * N ^ (-(2 * β))) ^ (max (1 - b) 0) ≤
      γ * (N ^ (2 * β * (m : ℝ)) * N ^ (-(2 * β))) := by
  have hNpos : 0 < N := by linarith
  set k : ℕ := max (1 - b) 0
  have hk1 : k ≤ 1 := by omega
  have hkab : (a : ℝ) + 1 ≤ m + k := by exact_mod_cast (by omega : a + 1 ≤ m + k)
  rw [mul_pow, ← Real.rpow_natCast (N ^ (-(2 * β))) k, ← Real.rpow_mul hNpos.le]
  calc N ^ (2 * β * (a : ℝ)) * (γ ^ k * N ^ (-(2 * β) * k))
      = γ ^ k * N ^ (2 * β * (a : ℝ) + -(2 * β) * k) := by rw [Real.rpow_add hNpos]; ring
    _ ≤ γ ^ 1 * N ^ (2 * β * m + -(2 * β)) := by
        apply mul_le_mul (pow_le_pow_right₀ hγ hk1) _ (Real.rpow_nonneg hNpos.le _) (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hN
        nlinarith
    _ = γ * (N ^ (2 * β * (m : ℝ)) * N ^ (-(2 * β))) := by rw [pow_one, Real.rpow_add hNpos]

/-- Under the gauge hypotheses `ν σ = N κ`. -/
private theorem trow_O11_aux_nusigma (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    {K : Layer.S4Const}
    {Nprev Cg : ℝ} (hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg) :
    B.nu κ p.N * B.sigma κ = p.N * κ := by
  obtain ⟨hk0, _, _⟩ := hG.kappa
  obtain ⟨hA1, _⟩ := hG.Aflat
  have hν : B.nu κ p.N = p.N * Real.sqrt (κ / B.Aflat) := rfl
  have hσ : B.sigma κ = Real.sqrt (κ * B.Aflat) := rfl
  have hApos : 0 < B.Aflat := by linarith
  rw [hν, hσ, Real.sqrt_div hk0.le, mul_assoc, div_mul_eq_mul_div, ← Real.sqrt_mul hk0.le,
    show κ * (κ * B.Aflat) = (κ * κ) * B.Aflat by ring, Real.sqrt_mul (mul_nonneg hk0.le hk0.le),
    Real.sqrt_mul_self hk0.le, mul_div_assoc, div_self (Real.sqrt_pos.2 hApos).ne', mul_one]

/-- The constant bookkeeping of `trow_O11`: `2 ^ (n + k + 1) |C₀| Lg ^ C₀ KZ γ Lg ^ Cg ≤ C Lg ^ C`
for `C` large enough. -/
private theorem trow_O11_aux_gauge (n k eZ : ℕ) (Lg C₀ Cg KZ CZ γ C : ℝ) (hLg : 1 ≤ Lg)
    (hKZle : KZ ≤ CZ * Lg ^ (Cg * eZ)) (hγ0 : 0 ≤ γ) (hγ : γ ≤ Lg ^ Cg) (hCZ : 0 ≤ CZ)
    (hC1 : 2 ^ (n + k + 1) * |C₀| * CZ ≤ C) (hC2 : |C₀| + Cg * ((eZ : ℝ) + 2) ≤ C) :
    2 ^ (n + k + 1) * (|C₀| * Lg ^ C₀) * KZ * γ * Lg ^ Cg ≤ C * Lg ^ C := by
  have hLgpos : 0 < Lg := by linarith
  have hC0 : 0 ≤ C := le_trans (by positivity) hC1
  have h3 : Lg ^ C₀ * Lg ^ (Cg * eZ) * Lg ^ Cg * Lg ^ Cg ≤ Lg ^ C := by
    rw [← Real.rpow_add hLgpos, ← Real.rpow_add hLgpos, ← Real.rpow_add hLgpos]
    exact Real.rpow_le_rpow_of_exponent_le hLg (by nlinarith [le_abs_self C₀])
  calc 2 ^ (n + k + 1) * (|C₀| * Lg ^ C₀) * KZ * γ * Lg ^ Cg
      ≤ 2 ^ (n + k + 1) * (|C₀| * Lg ^ C₀) * (CZ * Lg ^ (Cg * eZ)) * Lg ^ Cg * Lg ^ Cg := by
        gcongr
    _ = (2 ^ (n + k + 1) * |C₀| * CZ) * (Lg ^ C₀ * Lg ^ (Cg * eZ) * Lg ^ Cg * Lg ^ Cg) := by ring
    _ ≤ C * Lg ^ C := mul_le_mul hC1 h3 (by positivity) hC0

/-- The binomial sum of the Leibniz rule for row O11 is at most
`2 ^ (n + k + 1) A0 KZ γ L' ^ n λ(k + n) Nq`. -/
private theorem trow_O11_aux_book (n k : ℕ) (A0 KZ γ L L' Nq : ℝ) (lam : ℕ → ℝ)
    (hA0 : 0 ≤ A0) (hKZ : 0 ≤ KZ) (hγ : 0 ≤ γ) (hL : 1 ≤ L) (hLL' : L ≤ L') (hlam0 : ∀ a, 0 ≤ lam a)
    (hlam : ∀ a b, a ≤ b → lam a ≤ lam b) (hNq : 0 ≤ Nq) :
    ∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ) * (2 * (2 ^ k *
      (A0 * L' ^ n1 * (KZ * L ^ (n - n1)) * (γ * (lam (k + n1) * Nq))))) ≤
      2 ^ (n + k + 1) * A0 * KZ * γ * (L' ^ n * (lam (k + n) * Nq)) := by
  have hL0 : 0 ≤ L := by linarith
  have hL'0 : 0 ≤ L' := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = A0 * KZ * γ * (L' ^ n * (lam (k + n) * Nq)) := ⟨_, rfl⟩
  have hMb_le : ∀ n1 ∈ Finset.range (n + 1),
      A0 * L' ^ n1 * (KZ * L ^ (n - n1)) * (γ * (lam (k + n1) * Nq)) ≤ X := by
    intro n1 hn1
    have hn1' : n1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1)
    have h1 : L' ^ n1 * L ^ (n - n1) ≤ L' ^ n := by
      calc L' ^ n1 * L ^ (n - n1) ≤ L' ^ n1 * L' ^ (n - n1) := by gcongr
        _ = L' ^ n := by rw [← pow_add, Nat.add_sub_cancel' hn1']
    have h2 : lam (k + n1) * Nq ≤ lam (k + n) * Nq :=
      mul_le_mul_of_nonneg_right (hlam _ _ (by omega)) hNq
    calc A0 * L' ^ n1 * (KZ * L ^ (n - n1)) * (γ * (lam (k + n1) * Nq))
        = (A0 * KZ * γ) * ((L' ^ n1 * L ^ (n - n1)) * (lam (k + n1) * Nq)) := by ring
      _ ≤ (A0 * KZ * γ) * (L' ^ n * (lam (k + n) * Nq)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h1 h2 (mul_nonneg (hlam0 _) hNq) (pow_nonneg hL'0 n)) (by positivity)
      _ = X := by rw [hX]
  calc ∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ) * (2 * (2 ^ k *
        (A0 * L' ^ n1 * (KZ * L ^ (n - n1)) * (γ * (lam (k + n1) * Nq)))))
      ≤ ∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ) * (2 * (2 ^ k * X)) :=
        Finset.sum_le_sum fun n1 hn1 ↦ by have := hMb_le n1 hn1; gcongr
    _ = (∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ)) * (2 * (2 ^ k * X)) := by
      rw [Finset.sum_mul]
    _ = 2 ^ (n + k + 1) * A0 * KZ * γ * (L' ^ n * (lam (k + n) * Nq)) := by
        have : (∑ n1 ∈ Finset.range (n + 1), (n.choose n1 : ℝ)) = 2 ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [this, hX]; ring

/-- Time row O11: given time-dependent envelope bounds on the pieces up to `j` at order
`m + 2 M + 3`, the `n`-th time derivative of the source given by the deviation of the pumping
polynomial from `g_z` times the swirl of piece `j` satisfies the vorticity time row with exponent
`-1 - 2β`. -/
private theorem trow_O11 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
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
        (L + bbar * B.sigma κ) j n m .O11 (-1 - 2 * p.β) := by
  by_cases hβ0 : 0 < β
  swap
  · refine ⟨0, fun k n i _ C₀ ↦ ⟨0, fun p hβ ↦ absurd (hβ ▸ p.β_pos) hβ0⟩⟩
  obtain ⟨N₂, hN₂⟩ := Layer.exists_log_rpow_le_rpow Cg (by positivity : 0 < 2 * β)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, M₀ = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  refine ⟨N₂, fun k n i hi C₀ ↦ ?_⟩
  obtain ⟨CZ, hCZ0, eZ, hZcell⟩ := trow_O11_aux_PMgzTimeL g M₀ n
  refine ⟨2 ^ (n + k + 1) * (|C₀| + 1) * (CZ + 1) + |C₀| + Cg * ((eZ : ℝ) + 2) + 1, ?_⟩
  intro p hβ hN κ B R K Nprev hS hA j L hBT _ hnj bbar hbbar _ hiM hE l s
  have hG := hS.gauge
  obtain ⟨hNpos, hlog, _, _⟩ := Layer.gauge_basic_bounds p hG
  set C : ℝ := 2 ^ (n + k + 1) * (|C₀| + 1) * (CZ + 1) + |C₀| + Cg * ((eZ : ℝ) + 2) + 1
  have hCgE : 0 ≤ Cg * ((eZ : ℝ) + 2) := by positivity
  have hC1 : 2 ^ (n + k + 1) * |C₀| * CZ ≤ C := by
    have : 2 ^ (n + k + 1) * |C₀| * CZ ≤ 2 ^ (n + k + 1) * (|C₀| + 1) * (CZ + 1) := by
      gcongr <;> linarith
    linarith [abs_nonneg C₀]
  have hC2 : |C₀| + Cg * ((eZ : ℝ) + 2) ≤ C := by
    have : 0 ≤ 2 ^ (n + k + 1) * (|C₀| + 1) * (CZ + 1) := by positivity
    linarith
  set Lg := Real.log p.N with hLgdef
  have hLgpos : 0 < Lg := by linarith
  have hwf := hS.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hMeq : p.M = M₀ := by rw [hM₀]; unfold Layer.LayerParams.M; rw [hβ]
  have hZ : pieceFam Pr p R Nprev i i = piece Pr p R Nprev i := rfl
  have henv : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i t := fun t ht ↦
    mul_nonneg (mul_nonneg (hA t ht).1 (Real.rpow_nonneg hNpos.le _)) (Real.rpow_nonneg hNpos.le _)
  have hlam : ∀ a : ℕ, 0 < Layer.lamPow p a := fun _ ↦ Real.rpow_pos_of_pos hNpos _
  have hν0 : 0 ≤ B.nu κ p.N := Layer.Background.nu_nonneg _ _ hNpos.le
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hσB0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := zero_le_one.trans hP1
  have hL1 : 1 ≤ L := K.P_one.trans hBT.planar.P_le
  set L' := L + bbar * B.sigma κ with hL'def
  have hLL' : L ≤ L' := by rw [hL'def]; linarith [mul_nonneg hbbar hσB0]
  have hNq0 : 0 < p.N ^ (-(2 * p.β)) := Real.rpow_pos_of_pos hNpos _
  have hN1 : 1 ≤ p.N := (Real.one_le_exp zero_le_one).trans hG.N_ge
  have hlam_mono : ∀ a b : ℕ, a ≤ b → Layer.lamPow p a ≤ Layer.lamPow p b := fun a b hab' ↦
    Real.rpow_le_rpow_of_exponent_le hN1 (by have := p.β_pos; gcongr)
  have hrhs0 : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ B.nu κ p.N * l *
      (C * Lg ^ C * B.sigma κ * L' ^ n * envScale p R i t * Layer.lamPow p (k + n) *
        p.N ^ (-1 - 2 * p.β)) := by
    intro t ht
    have := hlam (k + n); have : 0 < Lg ^ C := Real.rpow_pos_of_pos hLgpos _
    have := henv t ht; have : 0 < p.N ^ (-1 - 2 * p.β) := Real.rpow_pos_of_pos hNpos _
    positivity
  change Layer.EnvSmooth (Icc B.tIn B.τ)
      ((Def46r.FtO_gzTaylor B R p.N (pieceFam Pr p R Nprev i) i).g l s) ∧
    ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
        (fun s' ↦ (Def46r.FtO_gzTaylor B R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
          (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (B.nu κ p.N * l * (C * Real.log p.N ^ C * B.sigma κ * L' ^ n *
        envScale p R i t * Layer.lamPow p (k + n) * p.N ^ (-1 - 2 * p.β)))
  rw [← hLgdef]
  set cf : ℝ → R2 → ℝ := fun t x ↦ B.PMgz p.M t x - B.gz t with hcfdef
  set gθ : ℝ → R2 → ℝ := (piece Pr p R Nprev i).th.g l s with hgθdef
  have hcoef : (Def46r.FtO_gzTaylor B R p.N (pieceFam Pr p R Nprev i) i).g l s =
      fun t x ↦ gθ t x * ((-1 : ℝ) * cf t x) + (fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ)) t x *
        (fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ)) t x := by
    funext t x
    change -(B.PMgz p.M t x - B.gz t) * (pieceFam Pr p R Nprev i i).th.g l s t x = _
    rw [hZ, hgθdef, hcfdef]; ring
  by_cases hl : 1 ≤ l
  swap
  · have hl0' : l = 0 := by omega
    have hz : (Def46r.FtO_gzTaylor B R p.N (pieceFam Pr p R Nprev i) i).g l s =
        fun _ _ ↦ (0 : ℝ) := by
      rw [hcoef]; funext t x
      have : gθ t = fun _ ↦ 0 := by
        rw [hgθdef, hl0']; exact (piece_bands_ring Pr p R Nprev i hi).2.2.2.2.1 s t
      rw [this]; ring
    rw [hz]
    refine ⟨contDiffOn_const, fun t ht ↦ ?_⟩
    simp only [iteratedDerivWithin_fun_const_zero]
    exact Analysis.cnorm_zero_le k _ (hrhs0 t ht)
  have hBTn : BgTimeDataRing κ p B K n L := bgTimeDataRing_mono hBT hnj
  obtain ⟨hcfS, hcfR⟩ := hZcell p hMeq K L hBTn hwf hL1
  have hgθ : Layer.EnvSmooth (Icc B.tIn B.τ) gθ :=
    (piece_jointSmooth_ring Pr β Cg p hβ R K Nprev hS i hi l s).1
  have hcf' : Layer.EnvSmooth (Icc B.tIn B.τ) (fun t x ↦ (-1 : ℝ) * cf t x) :=
    contDiffOn_const.mul hcfS
  have hzeroS : Layer.EnvSmooth (Icc B.tIn B.τ) (fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ)) := contDiffOn_const
  set F : Fin 2 → ℝ → R2 → ℝ := fun d ↦ if d = 0 then gθ else fun _ _ ↦ 0 with hFdef
  set G : Fin 2 → ℝ → R2 → ℝ :=
    fun d ↦ if d = 0 then (fun t x ↦ (-1 : ℝ) * cf t x) else fun _ _ ↦ 0 with hGdef
  have hF : ∀ d, Layer.EnvSmooth (Icc B.tIn B.τ) (F d) := by grind
  have hGs : ∀ d, Layer.EnvSmooth (Icc B.tIn B.τ) (G d) := by grind
  have hF0 : F 0 = gθ := by rw [hFdef]; exact ite_eq_left rfl
  have hF1 : F 1 = fun _ _ ↦ (0 : ℝ) := by rw [hFdef]; exact ite_eq_right (by decide)
  have hG0 : G 0 = fun t x ↦ (-1 : ℝ) * cf t x := by rw [hGdef]; exact ite_eq_left rfl
  have hG1 : G 1 = fun _ _ ↦ (0 : ℝ) := by rw [hGdef]; exact ite_eq_right (by decide)
  have hcoef2 : (Def46r.FtO_gzTaylor B R p.N (pieceFam Pr p R Nprev i) i).g l s =
      fun t x ↦ F 0 t x * G 0 t x + F 1 t x * G 1 t x := by grind
  rw [hcoef2]
  refine ⟨((hF 0).mul (hGs 0)).add ((hF 1).mul (hGs 1)), fun t ht ↦ ?_⟩
  set A0 : ℝ := |C₀| * Lg ^ C₀ * envScale p R i t with hA0
  have henvt := henv t ht
  have hA00 : 0 ≤ A0 := by have : 0 < Lg ^ C₀ := Real.rpow_pos_of_pos hLgpos _; positivity
  set ℓ' := p.gammaStar * p.ell with hℓ'
  have hγ1 : 1 ≤ p.gammaStar := by
    unfold Layer.LayerParams.gammaStar
    have h1 := hG.psi0_pos; have h2 := hG.psi0_le
    rw [le_div_iff₀ h1]; linarith
  have hγpos : 0 < p.gammaStar := by linarith
  have hℓ'pos : 0 < ℓ' := by rw [hℓ']; exact mul_pos hγpos hNq0
  have hℓ'1 : ℓ' ≤ 1 := by
    have hγN : p.gammaStar ≤ p.N ^ (2 * β) := hG.gammaStar.trans (hN₂ p.N hN)
    rw [hℓ']
    unfold Layer.LayerParams.ell
    rw [hβ]
    calc p.gammaStar * p.N ^ (-(2 * β)) ≤ p.N ^ (2 * β) * p.N ^ (-(2 * β)) := by gcongr
      _ = 1 := by rw [← Real.rpow_add hNpos]; simp
  set KZ : ℝ := CZ * K.P ^ eZ with hKZ
  have hKZ0 : 0 ≤ KZ := by positivity
  have hgθ_supp : ∀ n1 : ℕ,
      tsupport (fun y ↦ iteratedDerivWithin n1 (fun s' ↦ gθ s' y) (Icc B.tIn B.τ) t) ⊆
      Metric.closedBall (0 : R2) (2 * ℓ') := by
    intro n1
    have hsub : Function.support (fun y ↦
        iteratedDerivWithin n1 (fun s' ↦ gθ s' y) (Icc B.tIn B.τ) t) ⊆
        Metric.ball (0 : R2) ℓ' := by
      intro y hy
      by_contra hyb
      apply hy
      have h0 : ∀ s'' ∈ Icc B.tIn B.τ, gθ s'' y = 0 := by
        intro s'' hs''
        obtain ⟨hsp1, hsp2⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hS s'' hs''
        have hty : y ∉ tsupport (gθ s'') := fun h ↦ hyb ((hsp1 i hi l s).1.trans hsp2 h)
        exact image_eq_zero_of_notMem_tsupport hty
      change iteratedDerivWithin n1 (fun s' ↦ gθ s' y) (Icc B.tIn B.τ) t = 0
      rw [iteratedDerivWithin_congr (f := fun s' ↦ gθ s' y) (g := fun _ ↦ (0 : ℝ)) h0 ht,
          iteratedDerivWithin_const]
      split_ifs <;> rfl
    exact (closure_mono hsub).trans <| Metric.closure_ball_subset_closedBall.trans <|
      Metric.closedBall_subset_closedBall (by linarith)
  have hAg : ∀ (n1 : ℕ), n1 ≤ n → ∀ (u : List (Fin 2)), u.length ≤ k → ∀ y,
      |iteratedPartialDeriv u (fun y ↦
          iteratedDerivWithin n1 (fun s' ↦ gθ s' y) (Icc B.tIn B.τ) t) y| ≤
        A0 * L' ^ n1 * Layer.lamPow p (u.length + n1) := by
    intro n1 hn1 u hu y
    have h1 := (hE i hi le_rfl n1 hn1 u.length (by omega) t ht l s).1
    simp only [pieces] at h1
    have h2 : Analysis.cnorm u.length (fun y ↦
        iteratedDerivWithin n1 (fun s' ↦ gθ s' y) (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (A0 * L' ^ n1 * Layer.lamPow p (u.length + n1)) := by
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      change C₀ * Lg ^ C₀ * L' ^ n1 * envScale p R i t * Layer.lamPow p (u.length + n1) ≤
        |C₀| * Lg ^ C₀ * envScale p R i t * L' ^ n1 * Layer.lamPow p (u.length + n1)
      have h0 : 0 ≤ Lg ^ C₀ * L' ^ n1 * envScale p R i t * Layer.lamPow p (u.length + n1) := by
        have : 0 < Lg ^ C₀ := Real.rpow_pos_of_pos hLgpos _
        have := hlam (u.length + n1); positivity
      linarith [mul_le_mul_of_nonneg_right (le_abs_self C₀) h0]
    exact Analysis.abs_iterPartial_le_of_cnorm_le
        (by have := hlam (u.length + n1); positivity) h2 u le_rfl y
  have hTay : ∀ n2 ≤ n,
      ContDiff ℝ (⊤ : ℕ∞) (fun x ↦
        iteratedDerivWithin n2 (fun s' ↦ (-1 : ℝ) * cf s' x) (Icc B.tIn B.τ) t) ∧
      ∀ (w : List (Fin 2)) (x : R2), x ∈ Metric.closedBall (0 : R2) (2 * ℓ') →
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin n2 (fun s' ↦ (-1 : ℝ) * cf s' x) (Icc B.tIn B.τ) t) x| ≤
          KZ * L ^ n2 * ℓ' ^ (max (1 - w.length) 0) := by
    intro n2 hn2
    have hsm := Layer.timeRows_mul_fun_aux_xsmooth hab _ hcf' n2 t ht
    refine ⟨hsm, fun w x hx ↦ ?_⟩
    have hx' : ‖x‖ ≤ 2 * ℓ' := by simpa [dist_zero_right] using hx
    have hfun : (fun x ↦ iteratedDerivWithin n2 (fun s' ↦ (-1 : ℝ) * cf s' x) (Icc B.tIn B.τ) t) =
        fun x ↦ (-1 : ℝ) * iteratedDerivWithin n2 (fun s' ↦ cf s' x) (Icc B.tIn B.τ) t := by
      funext x; exact iteratedDerivWithin_const_mul_field (-1 : ℝ) _
    rw [hfun, Analysis.iterPartial_const_mul, abs_mul, abs_neg, abs_one, one_mul]
    exact hcfR n2 hn2 t ht ℓ' hℓ'pos hℓ'1 w x hx'
  set Mb : ℕ → ℝ := fun n1 ↦ A0 * L' ^ n1 * (KZ * L ^ (n - n1)) *
      (p.gammaStar * (Layer.lamPow p (k + n1) * p.N ^ (-(2 * p.β)))) with hMb
  have hMb0 : ∀ n1, 0 ≤ Mb n1 := fun n1 ↦ by have := hlam (k + n1); positivity
  have hprod : ∀ (d : Fin 2), ∀ n1 ≤ n, Analysis.cnorm k (fun x ↦
      iteratedDerivWithin n1 (fun s'' ↦ F d s'' x) (Icc B.tIn B.τ) t *
        iteratedDerivWithin (n - n1) (fun s'' ↦ G d s'' x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (2 ^ k * Mb n1) := by
    intro d n1 hn1
    by_cases hd : d = 0
    swap
    · obtain rfl : d = 1 := by fin_cases d <;> simp at hd ⊢
      have hz : (fun x ↦ iteratedDerivWithin n1 (fun s'' ↦ F 1 s'' x) (Icc B.tIn B.τ) t *
          iteratedDerivWithin (n - n1) (fun s'' ↦ G 1 s'' x) (Icc B.tIn B.τ) t) = fun _ ↦ 0 := by
        cas
      rw [hz]
      exact Analysis.cnorm_zero_le k _ (by have := hMb0 n1; positivity)
    subst hd
    rw [hF0, hG0]
    have hgsm : ContDiff ℝ ∞ (fun y ↦
        iteratedDerivWithin n1 (fun s' ↦ gθ s' y) (Icc B.tIn B.τ) t) :=
      Layer.timeRows_mul_fun_aux_xsmooth hab _ hgθ n1 t ht
    obtain ⟨hTs, hTb⟩ := hTay (n - n1) (by omega)
    refine Layer.cnorm_mul_le_of_tsupport_subset (Metric.closedBall (0 : R2) (2 * ℓ')) k _ _
      (fun a' ↦ A0 * L' ^ n1 * Layer.lamPow p (a' + n1))
      (fun b ↦ KZ * L ^ (n - n1) * ℓ' ^ (max (1 - b) 0))
      (hgsm.of_le (by exact_mod_cast le_top)) (hTs.of_le (by exact_mod_cast le_top))
      (hgθ_supp n1) (hAg n1 hn1) (fun v _ y hy ↦ hTb v y hy)
      (fun a' ↦ by have := hlam (a' + n1); positivity) (Mb n1) (hMb0 n1) ?_
    intro a' b hab'
    have hsc := trow_O11_aux_scale p.N p.β p.gammaStar hN1 p.β_pos hγ1 (k + n1)
        (a' + n1) b (by omega)
    have hlamdef : ∀ m : ℕ, Layer.lamPow p m = p.N ^ (2 * p.β * (m : ℝ)) := fun m ↦ rfl
    rw [hlamdef]
    calc A0 * L' ^ n1 * p.N ^ (2 * p.β * ((a' + n1 : ℕ) : ℝ)) * (KZ * L ^ (n - n1) *
        ℓ' ^ (max (1 - b) 0))
        = (A0 * L' ^ n1 * (KZ * L ^ (n - n1))) *
            (p.N ^ (2 * p.β * ((a' + n1 : ℕ) : ℝ)) *
              (p.gammaStar * p.N ^ (-(2 * p.β))) ^ (max (1 - b) 0)) := by
          cas
      _ ≤ (A0 * L' ^ n1 * (KZ * L ^ (n - n1))) *
            (p.gammaStar * (p.N ^ (2 * p.β * ((k + n1 : ℕ) : ℝ)) * p.N ^ (-(2 * p.β)))) :=
          mul_le_mul_of_nonneg_left hsc (by positivity)
      _ = Mb n1 := by simp only [hMb, hlamdef]
  have hleib := Layer.timeRows_rowOm_transport_aux_leib hab F G hF hGs n k ht
    (fun n1 ↦ 2 ^ k * Mb n1) (fun n1 ↦ mul_nonneg (pow_nonneg zero_le_two k) (hMb0 n1)) hprod
  refine hleib.trans (ENNReal.ofReal_le_ofReal ?_)
  have hbook := trow_O11_aux_book n k A0 KZ p.gammaStar L L' (p.N ^ (-(2 * p.β)))
    (Layer.lamPow p) hA00 hKZ0 hγpos.le hL1 hLL' (fun a ↦ (hlam a).le) hlam_mono hNq0.le
  simp only [hMb] at hbook ⊢
  refine hbook.trans ?_
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  obtain ⟨hk0, _, hk2⟩ := hG.kappa
  have hνσ := trow_O11_aux_nusigma p hG
  have hgauge : p.gauge Cg = Lg ^ Cg := rfl
  have hKZle : KZ ≤ CZ * Lg ^ (Cg * eZ) := by
    rw [hKZ]
    refine mul_le_mul_of_nonneg_left ?_ hCZ0
    calc K.P ^ eZ ≤ (Lg ^ Cg) ^ eZ := pow_le_pow_left₀ hP0 (hgauge ▸ hG.P) _
      _ = Lg ^ (Cg * eZ) := by rw [← Real.rpow_natCast (Lg ^ Cg) eZ, ← Real.rpow_mul hLgpos.le]
  have hkey := trow_O11_aux_gauge n k eZ Lg C₀ Cg KZ CZ p.gammaStar C hlog hKZle hγpos.le
      hG.gammaStar hCZ0 hC1 hC2
  have hκg : 1 ≤ κ * Lg ^ Cg :=
    (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hLgpos _)).1 (hgauge ▸ hk2)
  have hrest : 0 ≤ envScale p R i t * (L' ^ n * (Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β)))) := by
    have := hlam (k + n); positivity
  have hNinv : p.N ^ (-1 - 2 * p.β) = p.N⁻¹ * p.N ^ (-(2 * p.β)) := by
    rw [show (-1 - 2 * p.β) = (-1) + (-(2 * p.β)) by ring, Real.rpow_add hNpos, Real.rpow_neg_one]
  calc 2 ^ (n + k + 1) * (|C₀| * Lg ^ C₀ * envScale p R i t) * (CZ * K.P ^ eZ) * p.gammaStar *
        (L' ^ n * (Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β))))
      = (2 ^ (n + k + 1) * (|C₀| * Lg ^ C₀) * KZ * p.gammaStar) *
          (envScale p R i t * (L' ^ n * (Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β))))) := by
            rw [hKZ]; ring
    _ ≤ (2 ^ (n + k + 1) * (|C₀| * Lg ^ C₀) * KZ * p.gammaStar) * (κ * Lg ^ Cg * l) *
          (envScale p R i t * (L' ^ n * (Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β))))) := by
        have h0 : 0 ≤ 2 ^ (n + k + 1) * (|C₀| * Lg ^ C₀) * KZ * p.gammaStar := by positivity
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right h0 (one_le_mul_of_one_le_of_one_le hκg hl1)) hrest
    _ = κ * l * ((2 ^ (n + k + 1) * (|C₀| * Lg ^ C₀) * KZ * p.gammaStar * Lg ^ Cg) *
          (envScale p R i t * (L' ^ n * (Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β)))))) := by ring
    _ ≤ κ * l * ((C * Lg ^ C) *
        (envScale p R i t * (L' ^ n * (Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β)))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkey hrest) (mul_nonneg hk0.le hl0)
    _ = (B.nu κ p.N * B.sigma κ * p.N⁻¹) * l * ((C * Lg ^ C) *
          (envScale p R i t * (L' ^ n * (Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β)))))) := by
        have hk : B.nu κ p.N * B.sigma κ * p.N⁻¹ = κ := by rw [hνσ]; field_simp
        rw [hk]
    _ = B.nu κ p.N * l * (C * Lg ^ C * B.sigma κ * L' ^ n * envScale p R i t *
        Layer.lamPow p (k + n) *
          p.N ^ (-1 - 2 * p.β)) := by rw [hNinv]; ring

/-- The row bound `C Lg ^ C σ Lt e λ N ^ a` grows with `C` and with the exponent `a`. -/
private theorem timeRows_src_ring_s_unq_1_aux_up (C C' Lg σ Lt e lam N a a' : ℝ)
    (hCC : C ≤ C') (hC' : 0 ≤ C')
    (hLg : 1 ≤ Lg) (hσ : 0 ≤ σ) (hLt : 0 ≤ Lt) (he : 0 ≤ e) (hlam : 0 ≤ lam) (hN : 1 ≤ N)
    (haa : a ≤ a') :
    C * Lg ^ C * σ * Lt * e * lam * N ^ a ≤ C' * Lg ^ C' * σ * Lt * e * lam * N ^ a' := by
  have hLg0 : 0 ≤ Lg := zero_le_one.trans hLg
  have hN0 : 0 < N := by linarith
  have hCC' : C * Lg ^ C ≤ C' * Lg ^ C' := by
    rcases le_or_gt C 0 with hc | _
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hLg0 _)) (by positivity)
    · exact mul_le_mul hCC (Real.rpow_le_rpow_of_exponent_le hLg hCC) (Real.rpow_nonneg hLg0 _) hC'
  have hNa : 0 ≤ N ^ a := Real.rpow_nonneg hN0.le _
  have hNaa : N ^ a ≤ N ^ a' := Real.rpow_le_rpow_of_exponent_le hN haa
  have h1 : C * Lg ^ C * σ * Lt * e * lam ≤ C' * Lg ^ C' * σ * Lt * e * lam :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC' hσ) hLt) he) hlam
  exact mul_le_mul h1 hNaa hNa (by positivity)

/-- Smoothness and bounds `S t`, `T t` of two presentations give smoothness and the bound
`S t + T t` of their sum. -/
private theorem timeRows_src_ring_aux_add {a b : ℝ} (hab : a < b) {P Q : Analysis.Pres} {l : ℕ}
    {q : Fin 2} {n m : ℕ} {S T : ℝ → ℝ≥0∞}
    (hP : Layer.EnvSmooth (Icc a b) (P.g l q) ∧ ∀ t ∈ Icc a b,
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s ↦ P.g l q s x) (Icc a b) t) ≤ S t)
    (hQ : Layer.EnvSmooth (Icc a b) (Q.g l q) ∧ ∀ t ∈ Icc a b,
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s ↦ Q.g l q s x) (Icc a b) t) ≤ T t) :
    Layer.EnvSmooth (Icc a b) ((Analysis.Pres.add P Q).g l q) ∧ ∀ t ∈ Icc a b,
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
        (fun s ↦ (Analysis.Pres.add P Q).g l q s x) (Icc a b) t) ≤ S t + T t := by
  obtain ⟨hs, hb⟩ := Layer.timeRows_pieces_src_auxAddT hab P Q l q hP.1 hQ.1
  exact ⟨hs, fun t ht ↦ (hb n m t ht).trans (add_le_add (hP.2 t ht) (hQ.2 t ht))⟩

/-- Smoothness and a bound `S t` of both slots of `Q` carry over to the slots `Q₁` and `-Q₀` of
`trigToOm Q`. -/
private theorem timeRows_src_ring_aux_trig {a b : ℝ} {Q : Analysis.Pres} {l n m : ℕ}
    {S : ℝ → ℝ≥0∞}
    (hQ : ∀ q : Fin 2, Layer.EnvSmooth (Icc a b) (Q.g l q) ∧ ∀ t ∈ Icc a b,
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin n (fun s ↦ Q.g l q s x) (Icc a b) t) ≤ S t)
    (q : Fin 2) :
    Layer.EnvSmooth (Icc a b) ((Layer.trigToOm Q).g l q) ∧ ∀ t ∈ Icc a b,
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin n
        (fun s ↦ (Layer.trigToOm Q).g l q s x) (Icc a b) t) ≤ S t := by
  fin_cases q
  · exact hQ 1
  · refine ⟨(hQ 0).1.neg, fun t ht ↦ ?_⟩
    have hneg : ∀ x, iteratedDerivWithin n (fun s ↦ -Q.g l 0 s x) (Icc a b) t =
        -iteratedDerivWithin n (fun s ↦ Q.g l 0 s x) (Icc a b) t :=
      fun x ↦ iteratedDerivWithin_fun_neg _
    calc _ = Analysis.cnorm m (fun x ↦ -iteratedDerivWithin n (fun s ↦ Q.g l 0 s x) (Icc a b) t) :=
          congrArg _ (funext hneg)
      _ = _ := BoussinesqBlowup.Evolution.reg_neg_size_aux _ _
      _ ≤ S t := (hQ 0).2 t ht

/-- At most `16` copies of the row bound `C Lg ^ C σ Lt e λ N ^ a` are at most the source bound
`17 C Lg ^ (17 C) Lt σ e λ N ^ a`. -/
private theorem timeRows_src_ring_aux_scaleTh {k : ℕ} (hk : k ≤ 16) {C Lg σ Lt e lam Na : ℝ}
    (hC : 1 ≤ C) (hLg : 1 ≤ Lg) (hG : 0 ≤ σ * Lt * e * lam * Na) :
    (k : ℝ≥0∞) * ENNReal.ofReal (C * Lg ^ C * σ * Lt * e * lam * Na) ≤
      ENNReal.ofReal (17 * C * Lg ^ (17 * C) * Lt * σ * e * lam * Na) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul k.cast_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hk' : (k : ℝ) ≤ 16 := by exact_mod_cast hk
  have hkC : (k : ℝ) * C ≤ 17 * C := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hLC : Lg ^ C ≤ Lg ^ (17 * C) := Real.rpow_le_rpow_of_exponent_le hLg (by linarith)
  calc (k : ℝ) * (C * Lg ^ C * σ * Lt * e * lam * Na)
      = k * C * Lg ^ C * (σ * Lt * e * lam * Na) := by ring
    _ ≤ 17 * C * Lg ^ (17 * C) * (σ * Lt * e * lam * Na) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hkC hLC (Real.rpow_nonneg (by linarith) _)
        (by linarith)) hG
    _ = 17 * C * Lg ^ (17 * C) * Lt * σ * e * lam * Na := by ring

/-- The form `A · _` of `timeRows_src_ring_aux_scaleTh`, for a weight `A ≥ 0`. -/
private theorem timeRows_src_ring_aux_scaleOm {k : ℕ} (hk : k ≤ 16) {A C Lg σ Lt e lam Na : ℝ}
    (hA : 0 ≤ A) (hC : 1 ≤ C) (hLg : 1 ≤ Lg) (hG : 0 ≤ σ * Lt * e * lam * Na) :
    (k : ℝ≥0∞) * ENNReal.ofReal (A * (C * Lg ^ C * σ * Lt * e * lam * Na)) ≤
      ENNReal.ofReal (A * (17 * C * Lg ^ (17 * C) * Lt * σ * e * lam * Na)) := by
  rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hA, mul_left_comm]
  gcongr
  exact timeRows_src_ring_aux_scaleTh hk hC hLg hG

/-- Time bound of the sources on the ring. Above a threshold, for every `m`, `n`, piece `j ≥ 1` and
`C₀` there is `Cs` such that, under the recipe hypotheses, background time data with rate
`L ≥ Nprev` and amplitude generator rows `bbar L ^ a`, envelope time bounds with constant `C₀` on
the pieces up to `j` at order `m + 2 M + 3` make the sources of piece `j` jointly smooth and give
them the source time bound with constant `Cs` at every time of the stage. -/
theorem timeRows_src_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (m n j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (p : Layer.LayerParams), p.β =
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
      (∀ (l : ℕ) (q : Fin 2), Layer.EnvSmooth (Icc B.tIn B.τ) ((Ftilde Pr p R Nprev j).th.g l q) ∧
        Layer.EnvSmooth (Icc B.tIn B.τ) ((Ftilde Pr p R Nprev j).om.g l q)) ∧
      ∀ t ∈ Icc B.tIn B.τ, SrcTimeBoundAtR p R (Ftilde Pr p R Nprev) (fun _ ↦ Cs)
        (L + bbar * B.sigma κ) j n m t := by
  obtain ⟨NG1, hG1⟩ := trow_G1 g Pr β Cg
  obtain ⟨NG3, hG3⟩ := trow_G3 g Pr β Cg
  obtain ⟨NG4, hG4⟩ := trow_G4 g Pr β Cg
  obtain ⟨NG5, hG5⟩ := trow_G5 g Pr β Cg
  obtain ⟨NO1, hO1⟩ := trow_O1 g Pr β Cg hCg
  obtain ⟨NO3, hO3⟩ := trow_O3 g Pr β Cg hCg
  obtain ⟨NO4, hO4⟩ := trow_O4 g Pr β Cg hCg
  obtain ⟨NO5, hO5⟩ := trow_O5 g Pr β Cg hCg
  obtain ⟨NO7, hO7⟩ := trow_O7 g Pr β Cg
  obtain ⟨NO8, hO8⟩ := trow_O8 g Pr β Cg
  obtain ⟨NO9, hO9⟩ := trow_O9 g Pr β Cg
  obtain ⟨NO10, hO10⟩ := trow_O10 g Pr β Cg
  obtain ⟨NO11, hO11⟩ := trow_O11 g Pr β Cg hCg
  obtain ⟨NO12, hO12⟩ := trow_O12 g Pr β Cg
  obtain ⟨NO13, hO13⟩ := trow_O13 g Pr β Cg
  obtain ⟨NO14, hO14⟩ := trow_O14 g Pr β Cg
  refine ⟨max NG1 <| max NG3 <| max NG4 <| max NG5 <| max NO1 <| max NO3 <| max NO4 <| max NO5 <|
    max NO7 <| max NO8 <| max NO9 <| max NO10 <| max NO11 <| max NO12 <| max NO13 NO14,
    fun m n j hj C₀ ↦ ?_⟩
  obtain ⟨CG1, hCG1⟩ := hG1 m n j hj C₀
  obtain ⟨CG3, hCG3⟩ := hG3 m n j hj C₀
  obtain ⟨CG4, hCG4⟩ := hG4 m n j hj C₀
  obtain ⟨CG5, hCG5⟩ := hG5 m n j hj C₀
  obtain ⟨CO1, hCO1⟩ := hO1 m n j hj C₀
  obtain ⟨CO3, hCO3⟩ := hO3 m n j hj C₀
  obtain ⟨CO4, hCO4⟩ := hO4 m n j hj C₀
  obtain ⟨CO5, hCO5⟩ := hO5 m n j hj C₀
  obtain ⟨CO7, hCO7⟩ := hO7 m n j hj C₀
  obtain ⟨CO8, hCO8⟩ := hO8 m n j hj C₀
  obtain ⟨CO9, hCO9⟩ := hO9 m n j hj C₀
  obtain ⟨CO10, hCO10⟩ := hO10 m n j hj C₀
  obtain ⟨CO11, hCO11⟩ := hO11 m n j hj C₀
  obtain ⟨CO12, hCO12⟩ := hO12 m n j hj C₀
  obtain ⟨CO13, hCO13⟩ := hO13 m n j hj C₀
  obtain ⟨CO14, hCO14⟩ := hO14 m n j hj C₀
  obtain ⟨C, hC⟩ : ∃ C, max 1 (max CG1 <| max CG3 <| max CG4 <| max CG5 <| max CO1 <| max CO3 <|
      max CO4 <| max CO5 <| max CO7 <| max CO8 <| max CO9 <| max CO10 <| max CO11 <| max CO12 <|
      max CO13 CO14) ≤ C := ⟨_, le_rfl⟩
  simp only [max_le_iff] at hC
  obtain ⟨hC1, hcG1, hcG3, hcG4, hcG5, hcO1, hcO3, hcO4, hcO5, hcO7, hcO8, hcO9, hcO10, hcO11,
    hcO12, hcO13, hcO14⟩ := hC
  refine ⟨17 * C, by linarith, ?_⟩
  intro p hp hN κ B R K Nprev hH hA jt L hBg hNL hn bbar hb hgen hjM hUp
  simp only [max_le_iff] at hN
  obtain ⟨hNG1, hNG3, hNG4, hNG5, hNO1, hNO3, hNO4, hNO5, hNO7, hNO8, hNO9, hNO10, hNO11, hNO12,
    hNO13, hNO14⟩ := hN
  have hG := hH.gauge
  have hNpos : 0 < p.N := (Real.exp_pos 1).trans_le hG.N_ge
  have hN1 : 1 ≤ p.N := (Real.one_le_exp zero_le_one).trans hG.N_ge
  have hlog : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hG.N_ge
  have hσ : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hν : 0 ≤ B.nu κ p.N := Layer.Background.nu_nonneg _ _ hNpos.le
  have hLt : 0 ≤ (L + bbar * B.sigma κ) ^ n := by
    have : 1 ≤ L := hG.Nprev.1.trans hNL
    positivity
  have hlam : 0 ≤ Layer.lamPow p (m + n) := Real.rpow_nonneg hNpos.le _
  have hX (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) : 0 ≤ envScale p R j t :=
    mul_nonneg (mul_nonneg (hA t ht).1 (Real.rpow_nonneg hNpos.le _)) (Real.rpow_nonneg hNpos.le _)
  have hGf (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) : 0 ≤ B.sigma κ * (L + bbar * B.sigma κ) ^ n *
      envScale p R j t * Layer.lamPow p (m + n) * p.N ^ (-(3 * p.β / 2)) := by
    have := hX t ht
    positivity
  have hβ0 : 0 < p.β := p.β_pos
  have hβ1 : p.β ≤ 1 / 80 := p.β_le
  have e1 : -(2 * p.β) ≤ -(3 * p.β / 2) := by linarith
  have e2 : -1 + 3 * p.β ≤ -(3 * p.β / 2) := by linarith
  have e3 : (-1 : ℝ) ≤ -(3 * p.β / 2) := by linarith
  have e4 : -1 + 2 * p.β ≤ -(3 * p.β / 2) := by linarith
  have e5 : -1 - 2 * p.β ≤ -(3 * p.β / 2) := by linarith
  have e6 : -1 + p.β ≤ -(3 * p.β / 2) := by linarith
  have hrowG {r : RowGamma} {Cr a : ℝ} (hCr : Cr ≤ C) (ha : a ≤ -(3 * p.β / 2))
      (hrow : TimeRowHoldsGamma (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j) p κ B R Cr
        (L + bbar * B.sigma κ) j n m r a) :
      TimeRowHoldsGamma (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C
        (L + bbar * B.sigma κ) j n m r (-(3 * p.β / 2)) := fun l q ↦
    ⟨(hrow l q).1, fun t ht ↦ ((hrow l q).2 t ht).trans <| ENNReal.ofReal_le_ofReal <|
      timeRows_src_ring_s_unq_1_aux_up _ _ _ _ _ _ _ _ _ _ hCr (zero_le_one.trans hC1) hlog hσ hLt
        (hX t ht) hlam hN1 ha⟩
  have hrowO {r : RowOmega} {Cr a : ℝ} (hCr : Cr ≤ C) (ha : a ≤ -(3 * p.β / 2))
      (hrow : TimeRowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R Cr
        (L + bbar * B.sigma κ) j n m r a) :
      TimeRowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C
        (L + bbar * B.sigma κ) j n m r (-(3 * p.β / 2)) := fun l q ↦
    ⟨(hrow l q).1, fun t ht ↦ ((hrow l q).2 t ht).trans <| ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_left (timeRows_src_ring_s_unq_1_aux_up _ _ _ _ _ _ _ _ _ _ hCr
        (zero_le_one.trans hC1) hlog hσ hLt (hX t ht) hlam hN1 ha) (mul_nonneg hν l.cast_nonneg)⟩
  have bG1 := hrowG hcG1 e1 <| hCG1 p hp hNG1 R K Nprev hH hA jt L hBg hn bbar hb hUp
  have bG3 := hrowG hcG3 e1 <| hCG3 p hp hNG3 R K Nprev hH hA jt L hBg hNL hn bbar hb hgen hjM hUp
  have bG4 := hrowG hcG4 e1 <| hCG4 p hp hNG4 R K Nprev hH hA jt L hBg hNL hn bbar hb hgen hjM hUp
  have bG5 := hrowG hcG5 e2 <| hCG5 p hp hNG5 R K Nprev hH hA jt L hBg hNL hn bbar hb hgen hjM hUp
  have bO1 := hrowO hcO1 e1 <| hCO1 p hp hNO1 R K Nprev hH hA jt L hBg hNL hn bbar hb hgen hjM hUp
  have bO3 := hrowO hcO3 e3 <| hCO3 p hp hNO3 R K Nprev hH hA jt L hBg hNL hn bbar hb hgen hjM hUp
  have bO4 := hrowO hcO4 e3 <| hCO4 p hp hNO4 R K Nprev hH hA jt L hBg hNL hn bbar hb hgen hjM hUp
  have bO5 := hrowO hcO5 e1 <| hCO5 p hp hNO5 R K Nprev hH hA jt L hBg hNL hn bbar hb hgen hjM hUp
  have bO7 := hrowO hcO7 e1 <| hCO7 p hp hNO7 R K Nprev hH hA jt L hBg hn bbar hb hUp
  have bO8 := hrowO hcO8 e1 <| hCO8 p hp hNO8 R K Nprev hH hA jt L hBg hNL hn bbar hb hgen hjM hUp
  have bO9 := hrowO hcO9 e4 <| hCO9 p hp hNO9 R K Nprev hH hA jt L hBg hNL hn bbar hb hgen hjM hUp
  have bO10 := hrowO hcO10 e3 <|
    hCO10 p hp hNO10 R K Nprev hH hA jt L hBg hNL hn bbar hb hgen hjM hUp
  have bO11 := hrowO hcO11 e5 <|
    hCO11 p hp hNO11 R K Nprev hH hA jt L hBg hNL hn bbar hb hgen hjM hUp
  have bO12 := hrowO hcO12 e2 <|
    hCO12 p hp hNO12 R K Nprev hH hA jt L hBg hNL hn bbar hb hgen hjM hUp
  have bO13 := hrowO hcO13 e6 <|
    hCO13 p hp hNO13 R K Nprev hH hA jt L hBg hNL hn bbar hb hgen hjM hUp
  have bO14 := hrowO hcO14 e6 <|
    hCO14 p hp hNO14 R K Nprev hH hA jt L hBg hNL hn bbar hb hgen hjM hUp
  have hadd := @timeRows_src_ring_aux_add _ _ hH.wf.tIn_lt
  have hΓ (l : ℕ) (q : Fin 2) := hadd (hadd (hadd (bG5 l q) (bG3 l q)) (bG4 l q)) (bG1 l q)
  have hΩ (l : ℕ) (q : Fin 2) := hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd (hadd
    (hadd (bO12 l q) (bO13 l q)) (bO3 l q)) (bO4 l q)) (bO1 l q)) (bO5 l q)) (bO7 l q))
    (bO8 l q)) (bO9 l q)) (bO10 l q)) (bO11 l q)) (bO14 l q)
  refine ⟨fun l q ↦ ⟨(hΓ l q).1, (timeRows_src_ring_aux_trig (hΩ l) q).1⟩, fun t ht l q ↦ ⟨?_, ?_⟩⟩
  · calc _ ≤ _ := (hΓ l q).2 t ht
      _ = ((4 : ℕ) : ℝ≥0∞) * trowRhsTh p κ B R C (L + bbar * B.sigma κ) j n m t
          (-(3 * p.β / 2)) := by push_cast; ring
      _ ≤ _ := timeRows_src_ring_aux_scaleTh (by norm_num) hC1 hlog (hGf t ht)
  · calc _ ≤ _ := (timeRows_src_ring_aux_trig (hΩ l) q).2 t ht
      _ = ((12 : ℕ) : ℝ≥0∞) * trowRhsOm p κ B R C (L + bbar * B.sigma κ) j n m t l
          (-(3 * p.β / 2)) := by push_cast; ring
      _ ≤ _ := timeRows_src_ring_aux_scaleOm (by norm_num) (mul_nonneg hν l.cast_nonneg) hC1 hlog
          (hGf t ht)

end Layer
end Ring
end EulerBlowup
