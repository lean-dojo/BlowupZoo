/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Analysis.PresentationCalculus
import BoussinesqBlowup.Original.Basic
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.Original.Layer.Iteration.Envelope
import BoussinesqBlowup.Original.Lit.PotentialTheory
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The piece sizes and the insertion force

Defines the norm `velCnorm` of a velocity field, in which a vorticity force `F` is measured through
its Biot–Savart velocity `biotSavart F`, and bounds the sizes of the pieces (`piece_size_th`,
`piece_size_om`) through the `C^k` norms of sine and cosine mode sums. It splits the brace term of
the good force (`brace_split`), computes the coefficients of the insertion force
(`insertionForce_coef`, `insertionForce_real`) and proves part (a) of Lemma 4.8, the bound on the
insertion force (`cnorm_insertion_force_le`). A compactly supported
vorticity force has `velCnorm m (biotSavart F) ≤ 4 ρ ‖F‖_(C^m)` (`velCnorm_biotSavart_le`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

variable {κ : ℝ} {M : ℕ} {B : Background}

/-- The norm in which velocity forces are measured: the sum of the `C^m` norms of the two components
of a field. -/
@[expose] def velCnorm (m : ℕ) (v : R2 → R2) : ℝ≥0∞ :=
  Analysis.cnorm m (fun x ↦ v x 0) + Analysis.cnorm m (fun x ↦ v x 1)

/-- Global hypotheses on a background for Lemma 4.8: its temperature and vorticity are supported in
the ball of radius `K.P`, and the temperature, vorticity and velocity have global `C^k` norms at
most `K.P ^ (k + 1)` up to the order the layer needs. -/
structure S4GlobalHyp (B : Background) (p : LayerParams) (K : S4Const) : Prop where
  /-- The background temperature is supported in the closed ball of radius `K.P`. -/
  thSupp : ∀ t ∈ Icc B.tIn B.τ, tsupport (B.Th t) ⊆ Metric.closedBall (0 : R2) K.P
  /-- The background vorticity is supported in the closed ball of radius `K.P`. -/
  omSupp : ∀ t ∈ Icc B.tIn B.τ, tsupport (B.Om t) ⊆ Metric.closedBall (0 : R2) K.P
  /-- Global bounds `‖Th‖_(C^k) ≤ K.P ^ (k + 1)` for `k ≤ m₀ + 2 + (M + 1)(2M + 2)`. -/
  thGlobal : ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnorm k (B.Th t) ≤ ENNReal.ofReal (K.P ^ (k + 1))
  /-- Global bounds `‖Om‖_(C^k) ≤ K.P ^ (k + 1)` in the same range of `k`. -/
  omGlobal : ∀ t ∈ Icc B.tIn B.τ, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnorm k (B.Om t) ≤ ENNReal.ofReal (K.P ^ (k + 1))
  /-- Global bounds on each velocity component, `‖U_i‖_(C^k) ≤ K.P ^ (k + 1)`, in the same range of
  `k`. -/
  uGlobal : ∀ t ∈ Icc B.tIn B.τ, ∀ i : Fin 2, ∀ k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2),
    Analysis.cnorm k (fun x ↦ B.U t x i) ≤ ENNReal.ofReal (K.P ^ (k + 1))

/-- A mode coefficient whose `C^i` norm is at most `W * N ^ (2 * b * i)`, weighted by
`(N * l) ^ (k - i)` with `l ≤ 2 ^ j`, is at most `W * (2 ^ (j * k) * N ^ k)`. -/
theorem cn_mul_pow_le_of_cn_le (N b : ℝ) (k i j l : ℕ) (cni W : ℝ)
    (hN : 1 ≤ N) (hb1 : b ≤ 1 / 2) (hik : i ≤ k) (hl : l ≤ 2 ^ j) (hW : 0 ≤ W)
    (hcn : cni ≤ W * N ^ (2 * b * i)) :
    cni * (N * l) ^ (k - i) ≤ W * (2 ^ (j * k) * N ^ (k : ℝ)) := by
  have hN0 : 0 ≤ N := by linarith
  have h1 : (N * l) ^ (k - i) ≤ (N * 2 ^ j) ^ (k - i) :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hN0) _
  have h2 : (N * 2 ^ j) ^ (k - i) = N ^ (k - i) * (2 : ℝ) ^ (j * (k - i)) := by ring
  have h3 : (2 : ℝ) ^ (j * (k - i)) ≤ 2 ^ (j * k) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h4 : N ^ (2 * b * i) * N ^ (k - i) ≤ N ^ (k : ℝ) := by
    rw [← Real.rpow_natCast N (k - i), ← Real.rpow_add (by linarith), Nat.cast_sub hik]
    apply Real.rpow_le_rpow_of_exponent_le hN
    nlinarith
  have h5 : (N * l) ^ (k - i) ≤ N ^ (k - i) * 2 ^ (j * k) :=
    h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (by positivity))
  calc cni * (N * l) ^ (k - i)
      ≤ (W * N ^ (2 * b * i)) * (N ^ (k - i) * 2 ^ (j * k)) :=
        mul_le_mul hcn h5 (by positivity) (by positivity)
    _ = W * 2 ^ (j * k) * (N ^ (2 * b * i) * N ^ (k - i)) := by ring
    _ ≤ W * 2 ^ (j * k) * N ^ (k : ℝ) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

/-- Arithmetic for `piece_size_th`: a coefficient bound `Cs G E N ^ (2bi)` times the oscillation
factor `(N l) ^ (k - i)` is at most `Cs G E' 2 ^ (jk) N ^ k`, with `E'` the envelope scale of piece
`j`. -/
theorem piece_size_th_aux_arith (N b : ℝ) (k i j l : ℕ) (cni E Cs G : ℝ)
    (hN : 1 ≤ N) (hb1 : b ≤ 1 / 2) (hik : i ≤ k) (hl : l ≤ 2 ^ j)
    (hE : E ≤ 2 * N ^ (-1 + b) * N ^ (-(2 * b * ((j : ℝ) - 1))))
    (hCs : 0 ≤ Cs) (hG : 0 ≤ G) (hcn : cni ≤ Cs * G * E * N ^ (2 * b * i)) :
    cni * (N * l) ^ (k - i) ≤
      Cs * G * (2 * N ^ (-1 + b) * N ^ (-(2 * b * ((j : ℝ) - 1)))) * (2 ^ (j * k) * N ^ (k : ℝ)) :=
  (cn_mul_pow_le_of_cn_le N b k i j l cni _ hN hb1 hik hl (by positivity)
    (hcn.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (mul_nonneg hCs hG))
      (Real.rpow_nonneg (by linarith) _)))).trans_eq (by ring)

/-- `(γ + CX) ^ e ≤ 2 ^ e L ^ (Cg e)` when `γ` and `CX` are at most `L ^ Cg`. -/
theorem piece_size_th_aux_gauge (L Cg γ CX : ℝ) (e : ℕ) (hL : 0 ≤ L) (hγ0 : 0 ≤ γ) (hCX0 : 0 ≤ CX)
    (hγ : γ ≤ L ^ Cg) (hCX : CX ≤ L ^ Cg) :
    (γ + CX) ^ e ≤ 2 ^ e * L ^ (Cg * e) := by
  have h : γ + CX ≤ 2 * L ^ Cg := by linarith
  calc (γ + CX) ^ e ≤ (2 * L ^ Cg) ^ e := pow_le_pow_left₀ (by positivity) h e
    _ = 2 ^ e * L ^ (Cg * e) := by rw [mul_pow, ← Real.rpow_natCast (L ^ Cg), ← Real.rpow_mul hL]

/-- The `C^k` norm of a sum over the two slots is at most the sum of the two norms. -/
private theorem piece_size_th_aux_two {k : ℕ} (F : Fin 2 → R2 → ℝ) (h0 : ContDiff ℝ k (F 0))
    (h1 : ContDiff ℝ k (F 1)) :
    Analysis.cnorm k (fun x ↦ ∑ q : Fin 2, F q x) ≤ Analysis.cnorm k (F 0) +
      Analysis.cnorm k (F 1) := by
  have : (fun x ↦ ∑ q : Fin 2, F q x) = fun x ↦ F 0 x + F 1 x := by norm_num
  rw [this]
  exact Analysis.cnorm_add_le h0 h1

/-- The `C^k` norm of a sum of modes `G l q x * sin (phase)` (and of the cosine sum) over `l ≤ L`
and `q`, from a per-mode estimate of the form of `exists_cnorm_mul_sin_cos_phase_le`: if the `l = 0`
modes vanish and every mode bound `C * (γ + CX) ^ e * ∑ i, cn_i (G l q) * (N * l) ^ (k - i)` with
`1 ≤ l ≤ L` is at most `T`, then both sums have `C^k` norm at most `(L + 1) * (2 * T)`. -/
theorem cnorm_trig_modeSum_le_of_modes {k e L : ℕ} {C γ CX ℓ' t N T : ℝ} {X : ℝ → R2 → ℝ}
    (G : ℕ → Fin 2 → R2 → ℝ) (hT0 : 0 ≤ T) (hXs : ContDiff ℝ ∞ (X t))
    (h45 : ∀ l : ℕ, 1 ≤ l → ∀ (ϑ : ℝ) (g : R2 → ℝ), ContDiff ℝ ∞ g →
      tsupport g ⊆ Metric.ball (0 : R2) ℓ' →
      Analysis.cnorm k (fun x ↦ g x * Real.sin (phaseΦ N l (X t) ϑ x)) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e * ∑ i ∈ Finset.range (k + 1),
            Analysis.cn i g * (N * l) ^ (k - i)) ∧
        Analysis.cnorm k (fun x ↦ g x * Real.cos (phaseΦ N l (X t) ϑ x)) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e * ∑ i ∈ Finset.range (k + 1),
            Analysis.cn i g * (N * l) ^ (k - i)))
    (hgs : ∀ l q, ContDiff ℝ ∞ (G l q))
    (hgsupp : ∀ l, 1 ≤ l → ∀ q, tsupport (G l q) ⊆ Metric.ball (0 : R2) ℓ')
    (hz : ∀ q, G 0 q = 0)
    (hT : ∀ l, 1 ≤ l → l ≤ L → ∀ q,
      C * (γ + CX) ^ e * ∑ i ∈ Finset.range (k + 1),
        Analysis.cn i (G l q) * (N * l) ^ (k - i) ≤ T) :
    Analysis.cnorm k (fun x ↦ ∑ l ∈ Finset.range (L + 1), ∑ q : Fin 2,
        G l q x * Real.sin (Pres2.phase X N l q t x)) ≤ ENNReal.ofReal (((L : ℝ) + 1) * (2 * T)) ∧
      Analysis.cnorm k (fun x ↦ ∑ l ∈ Finset.range (L + 1), ∑ q : Fin 2,
        G l q x * Real.cos (Pres2.phase X N l q t x)) ≤
          ENNReal.ofReal (((L : ℝ) + 1) * (2 * T)) := by
  have hphase : ∀ (l : ℕ) (q : Fin 2) (x : R2),
      Pres2.phase X N l q t x = phaseΦ N l (X t) (Analysis.slotPhase q) x := by
    intro l q x; simp only [Pres2.phase, phaseΦ, phiL]; ring
  have hΦs : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (phaseΦ N l (X t) (Analysis.slotPhase q)) :=
    fun l q ↦ by
    unfold phaseΦ phiL
    exact (contDiff_const.mul (contDiff_const.mul hXs)).add contDiff_const
  have hsum : ∀ f : ℝ → ℝ, (∀ l q, ContDiff ℝ k (fun x ↦ G l q x * f (Pres2.phase X N l q t x))) →
      (∀ l ∈ Finset.range (L + 1), ∀ q,
        Analysis.cnorm k (fun x ↦ G l q x * f (Pres2.phase X N l q t x)) ≤ ENNReal.ofReal T) →
      Analysis.cnorm k (fun x ↦ ∑ l ∈ Finset.range (L + 1), ∑ q : Fin 2,
          G l q x * f (Pres2.phase X N l q t x)) ≤ ENNReal.ofReal (((L : ℝ) + 1) * (2 * T)) := by
    intro f hsm hterm
    have hstep : ∀ l ∈ Finset.range (L + 1), Analysis.cnorm k
        (fun x ↦ ∑ q : Fin 2, G l q x * f (Pres2.phase X N l q t x)) ≤ ENNReal.ofReal (2 * T) := by
      intro l hl
      refine (piece_size_th_aux_two (fun q x ↦ G l q x * f (Pres2.phase X N l q t x))
        (hsm l 0) (hsm l 1)).trans ?_
      rw [two_mul, ENNReal.ofReal_add hT0 hT0]
      exact add_le_add (hterm l hl 0) (hterm l hl 1)
    refine (Analysis.cnorm_finset_sum_le k (fun l x ↦
        ∑ q : Fin 2, G l q x * f (Pres2.phase X N l q t x))
      (L + 1) (fun l _ ↦ ContDiff.sum fun q _ ↦ hsm l q)).trans
      ((Finset.sum_le_sum hstep).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast; ring_nf
  have hzero : ∀ (f : ℝ → ℝ) (q : Fin 2),
      Analysis.cnorm k (fun x ↦ G 0 q x * f (Pres2.phase X N 0 q t x)) ≤ ENNReal.ofReal T := by
    intro f q
    rw [show (fun x ↦ G 0 q x * f (Pres2.phase X N 0 q t x)) = fun _ ↦ (0 : ℝ) by
      funext x; simp [hz q], Analysis.cnorm_zero]
    exact bot_le
  have hmode : ∀ l ∈ Finset.range (L + 1), 1 ≤ l → ∀ q,
      C * (γ + CX) ^ e * ∑ i ∈ Finset.range (k + 1),
        Analysis.cn i (G l q) * (N * l) ^ (k - i) ≤ T :=
    fun l hl hl1 ↦ hT l hl1 (by have := Finset.mem_range.mp hl; omega)
  constructor
  · refine hsum Real.sin (fun l q ↦ ?_) fun l hl q ↦ ?_
    · simp only [hphase]
      exact ((hgs l q).mul (Real.contDiff_sin.comp (hΦs l q))).of_le (by exact_mod_cast le_top)
    · rcases Nat.eq_zero_or_pos l with rfl | hl1
      · exact hzero _ q
      · simp only [hphase]
        exact (h45 l hl1 _ (G l q) (hgs l q) (hgsupp l hl1 q)).1.trans
          (ENNReal.ofReal_le_ofReal (hmode l hl hl1 q))
  · refine hsum Real.cos (fun l q ↦ ?_) fun l hl q ↦ ?_
    · simp only [hphase]
      exact ((hgs l q).mul (Real.contDiff_cos.comp (hΦs l q))).of_le (by exact_mod_cast le_top)
    · rcases Nat.eq_zero_or_pos l with rfl | hl1
      · exact hzero _ q
      · simp only [hphase]
        exact (h45 l hl1 _ (G l q) (hgs l q) (hgsupp l hl1 q)).2.trans
          (ENNReal.ofReal_le_ofReal (hmode l hl hl1 q))

/-- A sine or cosine mode sum with a vanishing zero mode has `C^k` norm at most
`(L + 1) * (2 * T)` when every other mode passes the Lemma 4.5 bound with value at most `T`. -/
theorem cnorm_trig_modeSum_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' t : ℝ), PhaseHyp (X t) M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (L : ℕ) (G : ℕ → Fin 2 → R2 → ℝ) (T : ℝ), 0 ≤ T →
      (∀ l q, ContDiff ℝ ∞ (G l q)) →
      (∀ l, 1 ≤ l → ∀ q, tsupport (G l q) ⊆ Metric.ball (0 : R2) ℓ') →
      (∀ q, G 0 q = 0) →
      (∀ l, 1 ≤ l → l ≤ L → ∀ q,
        C * (γ + CX) ^ e * ∑ i ∈ Finset.range (k + 1),
          Analysis.cn i (G l q) * (N * l) ^ (k - i) ≤ T) →
      Analysis.cnorm k (fun x ↦ ∑ l ∈ Finset.range (L + 1), ∑ q : Fin 2,
          G l q x * Real.sin (Pres2.phase X N l q t x)) ≤ ENNReal.ofReal (((L : ℝ) + 1) * (2 * T)) ∧
        Analysis.cnorm k (fun x ↦ ∑ l ∈ Finset.range (L + 1), ∑ q : Fin 2,
          G l q x * Real.cos (Pres2.phase X N l q t x)) ≤
            ENNReal.ofReal (((L : ℝ) + 1) * (2 * T)) := by
  obtain ⟨C45, hC45, e45, h45⟩ := exists_cnorm_mul_sin_cos_phase_le k
  exact ⟨C45, hC45, e45, fun X M γ CX ℓ' t hPH N hN L G T hT0 hgs hgsupp hz hT ↦
    cnorm_trig_modeSum_le_of_modes G hT0 (abs_iteratedPartialDeriv_phase_le _ _ _ _ _ hPH).1
      (fun l hl ϑ g hg hs ↦ h45 (X t) M γ CX ℓ' hPH N hN l hl ϑ g hg hs) hgs hgsupp hz hT⟩

/-- Size of a piece's temperature. Above a threshold, for each `k` and `j ≥ 1` there is `C` with
`‖realTh (piece j)‖_(C^k) ≤ C (log N) ^ C N ^ (-1 + β) N ^ k N ^ (-2β(j - 1))` on the stage. Each
piece is `N ^ (-2β)` smaller than the one before. -/
theorem piece_size_th (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (k j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (Pres2.realTh R.X p.N (piece Pr p R Nprev j) t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * p.N ^ (-1 + p.β) * p.N ^ (k : ℝ) *
            p.N ^ (-(2 * p.β * ((j : ℝ) - 1)))) := by
  obtain ⟨N₁, h47⟩ := exists_envBoundAt Pr β Cg
  obtain ⟨N₂, hsm⟩ := piece_smooth Pr β Cg
  obtain ⟨N₃, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  refine ⟨max (max N₁ N₂) N₃, ?_⟩
  intro k j hj
  obtain ⟨C45, hC45, e45, h45⟩ := cnorm_trig_modeSum_le k
  have h47k : ∀ i : ℕ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → N₁ ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt Pr p R Nprev C j i t := fun i ↦ h47 i j hj
  choose Cenv hCenv using h47k
  set Cs : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), |Cenv i|
  have hCs1 : 1 ≤ Cs := by
    have : 0 ≤ ∑ i ∈ Finset.range (k + 1), |Cenv i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  have hCs0 : 0 ≤ Cs := by linarith
  have hCi : ∀ i ≤ k, |Cenv i| ≤ Cs := by
    intro i hi
    have : |Cenv i| ≤ ∑ i ∈ Finset.range (k + 1), |Cenv i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (Cenv i)) (Finset.mem_range.mpr (by omega))
    linarith
  set A : ℝ := ((2 : ℝ) ^ j + 1) * 2 * (C45 * 2 ^ e45 * (((k : ℝ) + 1) * (Cs * 2 * 2 ^ (j * k))))
    with hAdef
  have hA0 : 0 ≤ A := by positivity
  set Cfin : ℝ := max A (Cs + Cg * e45) with hCfin
  refine ⟨Cfin, ?_⟩
  intro p hp hN κ B R K Nprev hG hS hA t ht
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ p.N := le_trans (le_max_right _ _) hN
  have hPH := hph p hp hN₃ R K Nprev hG hS t ht
  obtain ⟨hsuppAll, hseed⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS t ht
  obtain ⟨hLth, -, -, -, hz, -, -, -⟩ := piece_bands Pr p R Nprev j hj
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hβ2 : p.β ≤ 1 / 2 := by linarith [p.β_le]
  have hγ0 : 0 ≤ p.gammaStar := by linarith [hPH.one_le_γ]
  obtain ⟨hgr0, hgr⟩ := hA t ht
  have hE0 : 0 ≤ envScale p R j t := by
    unfold envScale
    have : 0 ≤ p.thetaSeed := by unfold LayerParams.thetaSeed; positivity
    positivity
  have hE : envScale p R j t ≤ 2 * p.N ^ (-1 + p.β) * p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) := by
    unfold envScale
    have h := mul_le_mul_of_nonneg_right hgr
      (Real.rpow_nonneg hNpos.le (-(2 * p.β * ((j : ℝ) - 1))))
    simpa [LayerParams.thetaPark] using h
  set P := piece Pr p R Nprev j
  have hgs : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.th.g l q t) := fun l q ↦
    (hsm p hp hN₂ R K Nprev hG hS j hj t ht l q).1.1
  have hgsupp : ∀ (l : ℕ) (q : Fin 2),
      tsupport (P.th.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := fun l q ↦
    (hsuppAll j hj l q).1.trans hseed
  have hgenv : ∀ i ≤ k, ∀ (l : ℕ) (q : Fin 2),
      Analysis.cn i (P.th.g l q t) ≤
        Cs * Real.log p.N ^ Cs * envScale p R j t * p.N ^ (2 * p.β * i) := by
    intro i hi l q
    have h := (hCenv i p hp hN₁ R K Nprev hG hS hA t ht l q).1
    have hrhs0 : 0 ≤ Cs * Real.log p.N ^ Cs * envScale p R j t * p.N ^ (2 * p.β * i) := by
      positivity
    have hCC : Cenv i * Real.log p.N ^ Cenv i ≤ Cs * Real.log p.N ^ Cs := by
      rcases le_or_gt (Cenv i) 0 with hc | _
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hlog0 _))
          (by positivity)
      · have h1 : Cenv i ≤ Cs := le_trans (le_abs_self _) (hCi i hi)
        exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlog1 h1)
          (Real.rpow_nonneg hlog0 _) hCs0
    have hle : Cenv i * Real.log p.N ^ Cenv i * envScale p R j t * lamPow p i ≤
        Cs * Real.log p.N ^ Cs * envScale p R j t * p.N ^ (2 * p.β * i) := by
      unfold lamPow
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hE0)
        (Real.rpow_nonneg hNpos.le _)
    by_cases htop : Analysis.cnorm i (P.th.g l q t) = ⊤
    · have : ENNReal.ofReal (Cenv i * Real.log p.N ^ Cenv i * envScale p R j t * lamPow p i) = ⊤ :=
        eq_top_iff.mpr (htop ▸ h)
      exact absurd this ENNReal.ofReal_ne_top
    · unfold Analysis.cn
      exact ENNReal.toReal_le_of_le_ofReal hrhs0 (h.trans (ENNReal.ofReal_le_ofReal hle))
  set Sc : ℝ := 2 * p.N ^ (-1 + p.β) * p.N ^ (-(2 * p.β * ((j : ℝ) - 1)))
  set T : ℝ := C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
      (((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs * Sc * (2 ^ (j * k) * p.N ^ (k : ℝ))))
  have hT0 : 0 ≤ T := by positivity
  have hstep3 : Analysis.cnorm k (Pres2.realTh R.X p.N P t) ≤
      ENNReal.ofReal (((P.th.L : ℝ) + 1) * (2 * T)) := by
    refine (h45 R.X p.M p.gammaStar K.CX _ t hPH p.N hN1 P.th.L (fun l q ↦ P.th.g l q t) T hT0 hgs
      (fun l _ q ↦ hgsupp l q) (fun q ↦ hz q t) fun l hl1 hlP q ↦ ?_).1
    have hlL : l ≤ 2 ^ j := by omega
    have hsum : ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i) ≤
        ((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs * Sc * (2 ^ (j * k) * p.N ^ (k : ℝ))) := by
      have heach : ∀ i ∈ Finset.range (k + 1),
          Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i) ≤
            Cs * Real.log p.N ^ Cs * Sc * (2 ^ (j * k) * p.N ^ (k : ℝ)) := by
        intro i hi
        have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
        exact piece_size_th_aux_arith p.N p.β k i j l _ _ Cs (Real.log p.N ^ Cs) hN1 hβ2 hik
          hlL hE hCs0 (Real.rpow_nonneg hlog0 _) (hgenv i hik l q)
      calc ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i)
          ≤ ∑ i ∈ Finset.range (k + 1),
              Cs * Real.log p.N ^ Cs * Sc * (2 ^ (j * k) * p.N ^ (k : ℝ)) :=
            Finset.sum_le_sum heach
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hgauge := piece_size_th_aux_gauge (Real.log p.N) Cg p.gammaStar K.CX e45 hlog0 hγ0
      K.CX_pos.le hG.gammaStar hG.CX
    have hs0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Analysis.cn_nonneg _ _) (by positivity)
    calc C45 * (p.gammaStar + K.CX) ^ e45 *
          ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.th.g l q t) * (p.N * l) ^ (k - i)
        ≤ C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
            (((k : ℝ) + 1) * (Cs * Real.log p.N ^ Cs * Sc * (2 ^ (j * k) * p.N ^ (k : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hgauge hC45) hsum hs0 (by positivity)
      _ = T := rfl
  refine hstep3.trans (ENNReal.ofReal_le_ofReal ?_)
  have hL : (P.th.L : ℝ) + 1 ≤ (2 : ℝ) ^ j + 1 := by
    have : (P.th.L : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hLth
    linarith
  have hlogs : Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs ≤ Real.log p.N ^ Cfin := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hlog1
      (by rw [hCfin]; linarith [le_max_right A (Cs + Cg * e45)])
  have hAC : A ≤ Cfin := le_max_left _ _
  set Q : ℝ := p.N ^ (-1 + p.β) * p.N ^ (k : ℝ) * p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hTeq : T = (C45 * 2 ^ e45 * (((k : ℝ) + 1) * (Cs * 2 * 2 ^ (j * k)))) *
      (Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs) * Q := by linarith
  calc ((P.th.L : ℝ) + 1) * (2 * T) ≤ ((2 : ℝ) ^ j + 1) * (2 * T) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
    _ = A * ((Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs) * Q) := by rw [hTeq, hAdef]; ring
    _ ≤ Cfin * (Real.log p.N ^ Cfin * Q) :=
        mul_le_mul hAC (mul_le_mul_of_nonneg_right hlogs hQ0) (by positivity) (le_trans hA0 hAC)
    _ = Cfin * Real.log p.N ^ Cfin * p.N ^ (-1 + p.β) * p.N ^ (k : ℝ) *
          p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) := by rw [hQ]; ring

/-- Under the gauge hypothesis the vorticity scale satisfies `0 ≤ ν ≤ N gauge`. -/
theorem piece_size_om_aux_nu {κ : ℝ} (p : LayerParams) (B : Background) (K : S4Const) (Nprev Cg : ℝ)
    (hG : GaugeHyp κ p B K Nprev Cg) : 0 ≤ B.nu κ p.N ∧ B.nu κ p.N ≤ p.N * p.gauge Cg := by
  have hNpos : 0 < p.N := p.N_pos
  obtain ⟨hκ0, hκ, -⟩ := hG.kappa
  obtain ⟨hA1, -⟩ := hG.Aflat
  have hg1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have h1 : κ / B.Aflat ≤ p.gauge Cg := le_trans (div_le_self hκ0.le hA1) hκ
  have h2 : Real.sqrt (κ / B.Aflat) ≤ p.gauge Cg :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  unfold Background.nu
  exact ⟨by positivity, mul_le_mul_of_nonneg_left h2 hNpos.le⟩

/-- Size of a piece's vorticity. Above a threshold, for each `k` and `j ≥ 1` there is `C` with
`‖realOm (piece j)‖_(C^k) ≤ C (log N) ^ C N ^ (β + k) N ^ (-2β(j - 1))` on the stage. -/
theorem piece_size_om (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (k j : ℕ), 1 ≤ j → ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (Pres2.realOm R.X p.N (piece Pr p R Nprev j) t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * p.N ^ (p.β + k) * p.N ^
            (-(2 * p.β * ((j : ℝ) - 1)))) := by
  obtain ⟨N₁, h47⟩ := exists_envBoundAt Pr β Cg
  obtain ⟨N₂, hsm⟩ := piece_smooth Pr β Cg
  obtain ⟨N₃, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  refine ⟨max (max N₁ N₂) N₃, ?_⟩
  intro k j hj
  obtain ⟨C45, hC45, e45, h45⟩ := cnorm_trig_modeSum_le k
  have h47k : ∀ i : ℕ, ∃ C : ℝ, ∀ (p : LayerParams), p.β = β → N₁ ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt Pr p R Nprev C j i t := fun i ↦ h47 i j hj
  choose Cenv hCenv using h47k
  set Cs : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), |Cenv i|
  have hCs1 : 1 ≤ Cs := by
    have : 0 ≤ ∑ i ∈ Finset.range (k + 1), |Cenv i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  have hCs0 : 0 ≤ Cs := by linarith
  have hCi : ∀ i ≤ k, |Cenv i| ≤ Cs := by
    intro i hi
    have : |Cenv i| ≤ ∑ i ∈ Finset.range (k + 1), |Cenv i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (Cenv i)) (Finset.mem_range.mpr (by omega))
    linarith
  set A : ℝ := ((2 : ℝ) ^ j + 1) * 2 *
      (C45 * 2 ^ e45 * (((k : ℝ) + 1) * ((2 : ℝ) ^ j * Cs * 2 * 2 ^ (j * k)))) with hAdef
  have hA0 : 0 ≤ A := by positivity
  set Cfin : ℝ := max A (Cs + Cg * e45 + Cg) with hCfin
  refine ⟨Cfin, ?_⟩
  intro p hp hN κ B R K Nprev hG hS hA t ht
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ p.N := le_trans (le_max_right _ _) hN
  have hPH := hph p hp hN₃ R K Nprev hG hS t ht
  obtain ⟨hsuppAll, hseed⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS t ht
  obtain ⟨-, hLom, -, -, -, hz, -, -⟩ := piece_bands Pr p R Nprev j hj
  obtain ⟨hnu0, hnu⟩ := piece_size_om_aux_nu p B K Nprev Cg hG
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hβ2 : p.β ≤ 1 / 2 := by linarith [p.β_le]
  have hγ0 : 0 ≤ p.gammaStar := by linarith [hPH.one_le_γ]
  have hgauge0 : 0 ≤ p.gauge Cg := by unfold LayerParams.gauge; exact Real.rpow_nonneg hlog0 _
  obtain ⟨hgr0, hgr⟩ := hA t ht
  have hE0 : 0 ≤ envScale p R j t := by
    unfold envScale
    have : 0 ≤ p.thetaSeed := by unfold LayerParams.thetaSeed; positivity
    positivity
  have hE : envScale p R j t ≤ 2 * p.N ^ (-1 + p.β) * p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) := by
    have h := mul_le_mul_of_nonneg_right hgr
      (Real.rpow_nonneg hNpos.le (-(2 * p.β * ((j : ℝ) - 1))))
    simpa only [envScale, LayerParams.thetaPark] using h
  set P := piece Pr p R Nprev j
  have hgs : ∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞ (P.om.g l q t) := fun l q ↦
    (hsm p hp hN₂ R K Nprev hG hS j hj t ht l q).2.1.1
  have hgsupp : ∀ (l : ℕ) (q : Fin 2),
      tsupport (P.om.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := fun l q ↦
    (hsuppAll j hj l q).2.1.trans hseed
  have hgenv : ∀ i ≤ k, ∀ (l : ℕ) (q : Fin 2),
      Analysis.cn i (P.om.g l q t) ≤
        B.nu κ p.N * l * (Cs * Real.log p.N ^ Cs * envScale p R j t * p.N ^ (2 * p.β * i)) := by
    intro i hi l q
    have h := (hCenv i p hp hN₁ R K Nprev hG hS hA t ht l q).2
    have hνl : 0 ≤ B.nu κ p.N * l := by positivity
    have hrhs0 : 0 ≤ B.nu κ p.N * l *
        (Cs * Real.log p.N ^ Cs * envScale p R j t * p.N ^ (2 * p.β * i)) := by positivity
    have hCC : Cenv i * Real.log p.N ^ Cenv i ≤ Cs * Real.log p.N ^ Cs := by
      rcases le_or_gt (Cenv i) 0 with hc | _
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hlog0 _))
          (by positivity)
      · have h1 : Cenv i ≤ Cs := le_trans (le_abs_self _) (hCi i hi)
        exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlog1 h1)
          (Real.rpow_nonneg hlog0 _) hCs0
    have hle : B.nu κ p.N * l *
        (Cenv i * Real.log p.N ^ Cenv i * envScale p R j t * lamPow p i) ≤
        B.nu κ p.N * l * (Cs * Real.log p.N ^ Cs * envScale p R j t * p.N ^ (2 * p.β * i)) := by
      unfold lamPow
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCC hE0) (Real.rpow_nonneg hNpos.le _)) hνl
    by_cases htop : Analysis.cnorm i (P.om.g l q t) = ⊤
    · have : ENNReal.ofReal (B.nu κ p.N * l *
          (Cenv i * Real.log p.N ^ Cenv i * envScale p R j t * lamPow p i)) = ⊤ :=
        eq_top_iff.mpr (htop ▸ h)
      exact absurd this ENNReal.ofReal_ne_top
    · unfold Analysis.cn
      exact ENNReal.toReal_le_of_le_ofReal hrhs0 (h.trans (ENNReal.ofReal_le_ofReal hle))
  set Sc : ℝ := 2 * p.N ^ (-1 + p.β) * p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) with hSc
  set T : ℝ := C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
      (((k : ℝ) + 1) * ((p.N * p.gauge Cg * (2 : ℝ) ^ j * Cs) * Real.log p.N ^ Cs * Sc *
        (2 ^ (j * k) * p.N ^ (k : ℝ)))) with hT
  have hT0 : 0 ≤ T := by positivity
  have hstep3 : Analysis.cnorm k (Pres2.realOm R.X p.N P t) ≤
      ENNReal.ofReal (((P.om.L : ℝ) + 1) * (2 * T)) := by
    refine (h45 R.X p.M p.gammaStar K.CX _ t hPH p.N hN1 P.om.L (fun l q ↦ P.om.g l q t) T hT0 hgs
      (fun l _ q ↦ hgsupp l q) (fun q ↦ hz q t) fun l hl1 hlP q ↦ ?_).2
    have hlL : l ≤ 2 ^ j := by omega
    have hlR : (l : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hlL
    have hsum : ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.om.g l q t) * (p.N * l) ^ (k - i) ≤
        ((k : ℝ) + 1) * ((p.N * p.gauge Cg * (2 : ℝ) ^ j * Cs) * Real.log p.N ^ Cs * Sc *
          (2 ^ (j * k) * p.N ^ (k : ℝ))) := by
      have heach : ∀ i ∈ Finset.range (k + 1),
          Analysis.cn i (P.om.g l q t) * (p.N * l) ^ (k - i) ≤
            (p.N * p.gauge Cg * (2 : ℝ) ^ j * Cs) * Real.log p.N ^ Cs * Sc *
              (2 ^ (j * k) * p.N ^ (k : ℝ)) := by
        intro i hi
        have hik : i ≤ k := by have := Finset.mem_range.mp hi; omega
        have hcn : Analysis.cn i (P.om.g l q t) ≤
            (B.nu κ p.N * l * Cs) * Real.log p.N ^ Cs * envScale p R j t * p.N ^ (2 * p.β * i) :=
          le_of_le_of_eq (hgenv i hik l q) (by ring)
        have h1 := piece_size_th_aux_arith p.N p.β k i j l _ _ (B.nu κ p.N * l * Cs)
          (Real.log p.N ^ Cs) hN1 hβ2 hik hlL hE (by positivity) (Real.rpow_nonneg hlog0 _) hcn
        refine h1.trans ?_
        have hνl : B.nu κ p.N * l * Cs ≤ p.N * p.gauge Cg * (2 : ℝ) ^ j * Cs :=
          mul_le_mul_of_nonneg_right (mul_le_mul hnu hlR (Nat.cast_nonneg l) (by positivity)) hCs0
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hνl (Real.rpow_nonneg hlog0 _)) (by positivity))
          (by positivity)
      calc ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.om.g l q t) * (p.N * l) ^ (k - i)
          ≤ ∑ i ∈ Finset.range (k + 1),
              (p.N * p.gauge Cg * (2 : ℝ) ^ j * Cs) * Real.log p.N ^ Cs * Sc *
                (2 ^ (j * k) * p.N ^ (k : ℝ)) := Finset.sum_le_sum heach
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hgauge := piece_size_th_aux_gauge (Real.log p.N) Cg p.gammaStar K.CX e45 hlog0 hγ0
      K.CX_pos.le hG.gammaStar hG.CX
    have hs0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.om.g l q t) * (p.N * l) ^ (k - i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (Analysis.cn_nonneg _ _) (by positivity)
    calc C45 * (p.gammaStar + K.CX) ^ e45 *
          ∑ i ∈ Finset.range (k + 1), Analysis.cn i (P.om.g l q t) * (p.N * l) ^ (k - i)
        ≤ C45 * (2 ^ e45 * Real.log p.N ^ (Cg * e45)) *
            (((k : ℝ) + 1) * ((p.N * p.gauge Cg * (2 : ℝ) ^ j * Cs) * Real.log p.N ^ Cs * Sc *
              (2 ^ (j * k) * p.N ^ (k : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hgauge hC45) hsum hs0 (by positivity)
      _ = T := rfl
  refine hstep3.trans (ENNReal.ofReal_le_ofReal ?_)
  have hL : (P.om.L : ℝ) + 1 ≤ (2 : ℝ) ^ j + 1 := by
    have : (P.om.L : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hLom
    linarith
  have hlogs : Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs * p.gauge Cg ≤
      Real.log p.N ^ Cfin := by
    unfold LayerParams.gauge
    rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hlog1
      (by rw [hCfin]; linarith [le_max_right A (Cs + Cg * e45 + Cg)])
  have hAC : A ≤ Cfin := le_max_left _ _
  have hNpow : p.N ^ (-1 + p.β) * p.N * p.N ^ (k : ℝ) = p.N ^ (p.β + k) := by
    conv_lhs => rw [show (p.N ^ (-1 + p.β) * p.N * p.N ^ (k : ℝ)) =
      p.N ^ (-1 + p.β) * p.N ^ (1 : ℝ) * p.N ^ (k : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
  set Q : ℝ := p.N ^ (p.β + k) * p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hTeq : T = (C45 * 2 ^ e45 * (((k : ℝ) + 1) * ((2 : ℝ) ^ j * Cs * 2 * 2 ^ (j * k)))) *
      (Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs * p.gauge Cg) * Q := by
    rw [hT, hSc, hQ, ← hNpow]; ring
  calc ((P.om.L : ℝ) + 1) * (2 * T) ≤ ((2 : ℝ) ^ j + 1) * (2 * T) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
    _ = A * ((Real.log p.N ^ (Cg * e45) * Real.log p.N ^ Cs * p.gauge Cg) * Q) := by
        rw [hTeq, hAdef]; ring
    _ ≤ Cfin * (Real.log p.N ^ Cfin * Q) :=
        mul_le_mul hAC (mul_le_mul_of_nonneg_right hlogs hQ0) (by positivity) (le_trans hA0 hAC)
    _ = Cfin * Real.log p.N ^ Cfin * p.N ^ (p.β + k) *
          p.N ^ (-(2 * p.β * ((j : ℝ) - 1))) := by rw [hQ]; ring

/-- The temperature of a well formed background is smooth at each time of the stage. -/
theorem brace_split_aux_Th (B : Background) (hB : B.WellFormed) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    ContDiff ℝ ∞ (B.Th t) := by
  have hmaps : MapsTo (fun x : R2 ↦ (t, x)) (univ : Set R2) (Icc B.tIn B.τ ×ˢ (univ : Set R2)) :=
    fun x _ ↦ ⟨ht, mem_univ _⟩
  have h2 : ContDiffOn ℝ ∞ (fun x : R2 ↦ B.Th t x) (univ : Set R2) :=
    hB.smoothTh.comp (contDiffOn_const.prodMk contDiffOn_id) hmaps
  exact contDiffOn_univ.1 h2

/-- The vorticity of a well formed background is smooth at each time of the stage. -/
theorem brace_split_aux_Om (B : Background) (hB : B.WellFormed) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    ContDiff ℝ ∞ (B.Om t) := by
  have hU := contDiff_U B hB t ht
  have hOm : B.Om t = fun x ↦ curl2 (B.U t) x := funext (hB.Om_eq t ht)
  rw [hOm]
  have hc : ∀ i : Fin 2, ContDiff ℝ ∞ (fun y ↦ B.U t y i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp hU
  have hpd : ∀ (k i : Fin 2), ContDiff ℝ ∞ (pd k (fun y ↦ B.U t y i)) := fun k i ↦
    contDiff_top_iteratedPartialDeriv (hc i) [k]
  unfold curl2
  exact (hpd 0 1).sub (hpd 1 0)

/-- Taylor polynomials are smooth. -/
theorem brace_split_aux_taylor (M : ℕ) (g : R2 → ℝ) : ContDiff ℝ ∞ (Analysis.taylorTrunc M g) := by
  rw [Analysis.taylorTrunc_eq_sum_monom]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ Analysis.const_mul_monom_contDiff _ _ _

/-- The brace term of the good force splits in two: the advection of the background temperature by
the difference between the exact velocity of piece `j` and its local expansion, plus the advection
of the Taylor remainder `Th - jet_M Th` by the local expansion. The same holds for the vorticity. -/
theorem brace_split (p : LayerParams) (R : RecipeKin κ M B) (Z : ℕ → Pres2) (j : ℕ)
    (hW : B.WellFormed)
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (x : R2) :
    Def46.FgTh_brace R p.N Z j t x =
      advect (fun y ↦ Def46.uEx R p.N (Z j) t y - Def46.uMf R p.N (Z j) t y) (B.Th t) x +
        advect (Def46.uMf R p.N (Z j) t) (fun y ↦ B.Th t y - B.PMTh M t y) x ∧
    Def46.FgOm_brace R p.N Z j t x =
      advect (fun y ↦ Def46.uEx R p.N (Z j) t y - Def46.uMf R p.N (Z j) t y) (B.Om t) x +
        advect (Def46.uMf R p.N (Z j) t) (fun y ↦ B.Om t y - B.PMOm M t y) x := by
  have hTh := (brace_split_aux_Th B hW t ht).differentiable (by simp)
  have hOm := (brace_split_aux_Om B hW t ht).differentiable (by simp)
  have hPTh : Differentiable ℝ (B.PMTh M t) :=
    (brace_split_aux_taylor M (B.Th t)).differentiable (by simp)
  have hPOm : Differentiable ℝ (B.PMOm M t) :=
    (brace_split_aux_taylor M (B.Om t)).differentiable (by simp)
  constructor
  · unfold Def46.FgTh_brace advect
    rw [pd_sub (hTh x) (hPTh x) 0, pd_sub (hTh x) (hPTh x) 1]
    simp only [PiLp.sub_apply]
    ring
  · unfold Def46.FgOm_brace advect
    rw [pd_sub (hOm x) (hPOm x) 0, pd_sub (hOm x) (hPOm x) 1]
    simp only [PiLp.sub_apply]
    ring

/-- Composition with a linear map of norm at most `K ≥ 1/2` costs `(2K) ^ i` in `C^i`:
`‖f ∘ A‖_(C^i) ≤ cn_imax f (2K) ^ i` for `i ≤ imax`. -/
theorem cnorm_comp_clm_le (f : R2 → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (A : R2 →L[ℝ] R2) (K : ℝ) (hK : ‖A‖ ≤ K) (hK1 : 1 / 2 ≤ K) (imax : ℕ) :
    ∀ i ≤ imax, Analysis.cnorm i (fun x ↦ f (A x)) ≤
      ENNReal.ofReal (Analysis.cn imax f * (2 * K) ^ i) := by
  intro i hi
  have hK0 : 0 ≤ K := by linarith
  have hent : ∀ i j : Fin 2, |A (e i) j| ≤ K := by
    intro i j
    calc |A (e i) j| ≤ ‖A (e i)‖ := abs_apply_le_norm _ _
      _ ≤ ‖A‖ * ‖(e i : R2)‖ := A.le_opNorm _
      _ ≤ K := by rw [iteratedFDeriv_iterPartial_aux2, mul_one]; exact hK
  have htop : Analysis.cnorm imax f ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hf.of_le (by exact_mod_cast le_top)) hfc).ne
  have hM0 : 0 ≤ Analysis.cn imax f := Analysis.cn_nonneg _ _
  refine Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_
  have hFw : ContDiff ℝ w.length f := hf.of_le (by exact_mod_cast le_top)
  have hb : ∀ v : List (Fin 2), v.length ≤ w.length → ∀ y, |iteratedPartialDeriv v f y| ≤
      Analysis.cn imax f :=
    fun v hv y ↦ Analysis.abs_iterPartial_le_cn htop v (hv.trans (hw.trans hi)) y
  have h1 := Analysis.abs_iteratedPartialDeriv_comp_clm_le A K hent hK0 w f
      (Analysis.cn imax f) hM0 hFw hb x
  refine h1.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hw) hM0

/-- The coefficients of the insertion force: on harmonic 1, slot 0 they are minus the ramp
derivative times the evolved seed, `θ_seed f(Φ(t_in, t) x/ℓ)` times the growth for the temperature
and `ν` times `whatD` for the vorticity, and all other coefficients vanish. -/
theorem insertionForce_coef {κ : ℝ} (Pr : Profiles) (p : LayerParams) {B : Background}
    (R : RecipeKin κ p.M B) (Nprev : ℝ) (t : ℝ) (x : R2) :
    (insertionForce Pr p R Nprev).th.g 1 0 t x =
        -(rampDeriv Pr B Nprev t *
          (p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) * R.growth t)) ∧
    (insertionForce Pr p R Nprev).om.g 1 0 t x =
        -(rampDeriv Pr B Nprev t *
          (B.nu κ p.N * 1 * (p.thetaSeed * Pr.f (p.ell⁻¹ • R.backLabel t B.tIn x) * R.whatD t))) ∧
    (∀ (l : ℕ) (q : Fin 2), (l, q) ≠ (1, (0 : Fin 2)) →
        (insertionForce Pr p R Nprev).th.g l q t x = 0 ∧
        (insertionForce Pr p R Nprev).om.g l q t x = 0) ∧
    (insertionForce Pr p R Nprev).th.L = 1 ∧ (insertionForce Pr p R Nprev).om.L = 1 := by
  exact R.layerKin.smulTime_solOp_seedMode_coef Pr p (rampDeriv Pr B Nprev)
      (P := insertionForce Pr p R Nprev) rfl t x

/-- The realised insertion force has a single harmonic, its coefficient on harmonic 1, slot 0, times
the sine (temperature) or cosine (vorticity) of the phase. -/
theorem insertionForce_real {κ : ℝ} (Pr : Profiles) (p : LayerParams) {B : Background}
    (R : RecipeKin κ p.M B) (Nprev : ℝ) (t : ℝ) :
    (Pres2.realTh R.X p.N (insertionForce Pr p R Nprev) t =
        fun x ↦ (insertionForce Pr p R Nprev).th.g 1 0 t x *
          Real.sin (Pres2.phase R.X p.N 1 0 t x)) ∧
    (Pres2.realOm R.X p.N (insertionForce Pr p R Nprev) t =
        fun x ↦ (insertionForce Pr p R Nprev).om.g 1 0 t x *
          Real.cos (Pres2.phase R.X p.N 1 0 t x)) := by
  constructor
  · funext x
    obtain ⟨-, -, hz, hL1, -⟩ := insertionForce_coef Pr p R Nprev t x
    have h00 := (hz 0 0 (by decide)).1
    have h01 := (hz 0 1 (by decide)).1
    have h11 := (hz 1 1 (by decide)).1
    unfold Pres2.realTh
    rw [hL1]
    simp [Finset.sum_range_succ, Fin.sum_univ_two, h00, h01, h11]
  · funext x
    obtain ⟨-, -, hz, -, hL2⟩ := insertionForce_coef Pr p R Nprev t x
    have h00 := (hz 0 0 (by decide)).2
    have h01 := (hz 0 1 (by decide)).2
    have h11 := (hz 1 1 (by decide)).2
    unfold Pres2.realOm
    rw [hL2]
    simp [Finset.sum_range_succ, Fin.sum_univ_two, h00, h01, h11]

/-- The sine and cosine coefficients `vS`, `vC` of the local velocity of a packet are smooth and
supported in the ball of radius `ℓ'`. -/
theorem contDiff_vS_vC (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ) (h : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) :
    ContDiff ℝ ∞ (vS N l X g K) ∧ ContDiff ℝ ∞ (vC N l X g K) ∧
    (∀ i : Fin 2, tsupport (fun x ↦ vS N l X g K x i) ⊆ Metric.ball (0 : R2) ℓ') ∧
    (∀ i : Fin 2, tsupport (fun x ↦ vC N l X g K x i) ⊆ Metric.ball (0 : R2) ℓ') := by
  obtain ⟨hre, him, -, -, -, -⟩ :=
    contDiff_parAK_re_im X M γ CX ℓ' h N hN l hl g hg hsupp K
  have hXs := contDiff_of_phaseHyp X M γ CX ℓ' h
  have hPX := contDiff_perpGrad hXs
  have hParS : ContDiff ℝ ∞ (vParS N l X g K) := by fun_prop [vParS]
  have hParC : ContDiff ℝ ∞ (vParC N l X g K) := by fun_prop [vParC]
  have hPerpS : ContDiff ℝ ∞ (vPerpS N l X g K) := by
    unfold vPerpS; exact (contDiff_perpGrad him).neg
  have hPerpC : ContDiff ℝ ∞ (vPerpC N l X g K) := by
    unfold vPerpC; exact contDiff_perpGrad hre
  have hvS : ContDiff ℝ ∞ (vS N l X g K) := by unfold vS; exact hParS.add hPerpS
  have hvC : ContDiff ℝ ∞ (vC N l X g K) := by unfold vC; exact hParC.add hPerpC
  have hsup := vParts_eq_zero_of_notMem X M γ CX ℓ' h N hN l hl g hg hsupp K
  refine ⟨hvS, hvC, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine (tsupport_subset_tsupport_of_eq_zero fun y hy ↦ ?_).trans hsupp
    obtain ⟨h1, -, h3, -⟩ := hsup y hy
    change (vParS N l X g K y + vPerpS N l X g K y) i = 0
    rw [h1, h3]; simp
  · refine (tsupport_subset_tsupport_of_eq_zero fun y hy ↦ ?_).trans hsupp
    obtain ⟨-, h2, -, h4⟩ := hsup y hy
    change (vParC N l X g K y + vPerpC N l X g K y) i = 0
    rw [h2, h4]; simp

/-- Velocity norm of a packet. For each `m` and `K` the Biot–Savart velocity of a packet
`g cos (N l X + ϑ)` has `velCnorm m` at most
`C (γ + CX) ^ e G0 ((N l) ^ m/(N l) + (2 N l) ^ m (λ/(N l)) ^ (K + 1))`, from the local expansion
and Lemma 4.2. -/
theorem exists_velCnorm_biotSavart_packet_le : ∀ m K : ℕ, ∃ C : ℝ,
    0 ≤ C ∧ ∃ e : ℕ,
    ∀ (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ), PhaseHyp X M γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : R2 → ℝ) (G0 lam : ℝ),
      EnvHyp g ℓ' G0 lam (N * l) (m + 2 * K + 2) → ∀ ϑ : ℝ,
        velCnorm m (biotSavart (packet N l X ϑ g)) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e * G0 *
            ((N * l) ^ m / (N * l) + (2 * N * l) ^ m * (lam / (N * l)) ^ (K + 1))) := by
  have hP := Lit.potential_theory_R2
  intro m K
  obtain ⟨C45, hC45, e45, h45⟩ := exists_cnorm_mul_sin_cos_phase_le m
  obtain ⟨Cs, hCs, es, hst⟩ := exists_cnormV_vParts_le (m + 2 * K + 2)
  obtain ⟨Cz, hCz, ez, hsz⟩ := exists_cnormV_biotSavart_packet_sub_uK_le (m + 2 * K + 2)
  refine ⟨2 * (2 * (C45 * (((m : ℝ) + 1) * (2 * Cs))) + Cz), by positivity, e45 + es + ez, ?_⟩
  intro X M γ CX ℓ' h N hN l hl g G0 lam hE ϑ
  have hγ := h.one_le_γ
  have hCX := h.CX_pos
  have hb1 : 1 ≤ γ + CX := by linarith
  have hg := hE.smooth
  have hsupp := hE.supp
  have hG0 := hE.G0_nonneg
  have hlam1 := hE.one_le_lam
  have hlamNl := hE.lam_le
  have hNl0 : 0 < N * l := by linarith
  have hratio : lam / (N * l) ≤ 1 := (div_le_one hNl0).mpr hlamNl
  set pk := packet N l X ϑ g with hpk
  set bs := biotSavart pk with hbs
  set VS := vS N l X g K with hVS
  set VC := vC N l X g K with hVC
  set Φ := phaseΦ N l X ϑ
  set U : R2 → R2 := fun x ↦ Real.sin (Φ x) • VS x + Real.cos (Φ x) • VC x with hU
  have huK : ∀ x, uK N (phiL l X) ϑ g K x = U x :=
    uK_eq_sin_add_cos X M γ CX ℓ' h N hN l hl g hg hsupp K ϑ
  obtain ⟨hvS, hvC, hsS, hsC⟩ := contDiff_vS_vC X M γ CX ℓ' h N hN l hl g hg hsupp K
  obtain ⟨hsinS, hcosS⟩ := contDiff_sin_cos_phase X M γ CX ℓ' h N l ϑ
  have hpk_s : ContDiff ℝ ∞ pk := by rw [hpk]; exact hg.mul hcosS
  have hpk_T : tsupport pk ⊆ tsupport g :=
    tsupport_subset_tsupport_of_eq_zero fun y hy ↦ by
      rw [hpk]; change g y * _ = 0; rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hpk_c : HasCompactSupport pk :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ℓ') (isClosed_tsupport _)
      ((hpk_T.trans hsupp).trans Metric.ball_subset_closedBall)
  have hbs_s : ContDiff ℝ ∞ bs := biotSavart_contDiff hP pk hpk_s hpk_c
  have hU_s : ContDiff ℝ ∞ U := (hsinS.smul hvS).add (hcosS.smul hvC)
  have hcomp : ∀ (F : R2 → R2), ContDiff ℝ ∞ F → ∀ i : Fin 2, ContDiff ℝ ∞ (fun x ↦ F x i) :=
    fun F hF i ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp hF
  have hcompm : ∀ (F : R2 → R2), ContDiff ℝ ∞ F → ∀ i : Fin 2, ContDiff ℝ m (fun x ↦ F x i) :=
    fun F hF i ↦ (hcomp F hF i).of_le (by exact_mod_cast le_top)
  have herr : ∀ i : Fin 2, Analysis.cnorm m (fun x ↦ bs x i - U x i) ≤
      ENNReal.ofReal (Cz * (γ + CX) ^ ez * (G0 * (2 * N * l) ^ m * (lam / (N * l)) ^ (K + 1))) := by
    intro i
    have hz := hsz X M γ CX ℓ' h N hN l hl g G0 lam hE m K ϑ le_rfl
    have hfun : (fun x ↦ bs x i - U x i) =
        fun x ↦ (biotSavart (packet N l X ϑ g) x - uK N (phiL l X) ϑ g K x) i := by cas
    rw [hfun]
    refine le_trans ?_ hz
    unfold cnormV
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hcnv : ∀ (i' : ℕ), i' ≤ m → ∀ i : Fin 2,
      Analysis.cn i' (fun x ↦ VS x i) ≤ 2 * Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ i' ∧
      Analysis.cn i' (fun x ↦ VC x i) ≤ 2 * Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ i' := by
    intro i' hi' i
    obtain ⟨hPS, hPC, hQS, hQC⟩ := hst X M γ CX ℓ' h N hN l hl g G0 lam hE i' K (by omega)
    have hlampow : lam ^ i' ≤ (N * l) ^ i' := pow_le_pow_left₀ (by linarith) hlamNl i'
    have hA0 : 0 ≤ Cs * (γ + CX) ^ es * (G0 / (N * l) * lam ^ i') := by positivity
    have hB0 : 0 ≤ Cs * (γ + CX) ^ es * (G0 / (N * l) * (lam / (N * l)) * lam ^ i') := by positivity
    have hcomp_le : ∀ (F : R2 → R2) (r : ℝ), 0 ≤ r → cnormV i' F ≤ ENNReal.ofReal r →
        Analysis.cn i' (fun x ↦ F x i) ≤ r := by
      intro F r hr hF
      apply cn_le_of_cnorm_le hr
      refine le_trans ?_ hF
      unfold cnormV
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    have e1 := hcomp_le _ _ hA0 hPS
    have e2 := hcomp_le _ _ hA0 hPC
    have e3 := hcomp_le _ _ hB0 hQS
    have e4 := hcomp_le _ _ hB0 hQC
    have hB_le_A : Cs * (γ + CX) ^ es * (G0 / (N * l) * (lam / (N * l)) * lam ^ i') ≤
        Cs * (γ + CX) ^ es * (G0 / (N * l) * lam ^ i') := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc G0 / (N * l) * (lam / (N * l)) * lam ^ i' ≤ G0 / (N * l) * 1 * lam ^ i' := by gcongr
        _ = G0 / (N * l) * lam ^ i' := by ring
    have hA_le : Cs * (γ + CX) ^ es * (G0 / (N * l) * lam ^ i') ≤
        Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ i' := by
      rw [mul_assoc (Cs * (γ + CX) ^ es)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlampow (by positivity))
        (by positivity)
    have hi'top : ((i' : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    have hsup0 := vParts_eq_zero_of_notMem X M γ CX ℓ' h N hN l hl g hg hsupp K
    have hcpt : ∀ f : R2 → ℝ, (∀ y, y ∉ tsupport g → f y = 0) → HasCompactSupport f := fun f hf ↦
      IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) ℓ') (isClosed_tsupport _)
        (((tsupport_subset_tsupport_of_eq_zero hf).trans hsupp).trans Metric.ball_subset_closedBall)
    have hfin : ∀ f : R2 → ℝ, ContDiff ℝ i' f → (∀ y, y ∉ tsupport g → f y = 0) →
        Analysis.cnorm i' f ≠ ⊤ := fun f hf hz ↦ (Analysis.cnorm_lt_top hf (hcpt f hz)).ne
    constructor
    · have hsplit : (fun x ↦ VS x i) = fun x ↦ vParS N l X g K x i + vPerpS N l X g K x i := by
        rfl
      rw [hsplit]
      have hs1 : ContDiff ℝ i' (fun x ↦ vParS N l X g K x i) := by
        have hXs := contDiff_of_phaseHyp X M γ CX ℓ' h
        obtain ⟨hre, -, -, -, -, -⟩ :=
          contDiff_parAK_re_im X M γ CX ℓ' h N hN l hl g hg hsupp K
        have : ContDiff ℝ ∞ (vParS N l X g K) := by
          unfold vParS; exact ((contDiff_const.mul hre).neg).smul
              (contDiff_perpGrad hXs)
        exact (hcomp _ this i).of_le hi'top
      have hs2 : ContDiff ℝ i' (fun x ↦ vPerpS N l X g K x i) := by
        obtain ⟨-, him, -, -, -, -⟩ :=
          contDiff_parAK_re_im X M γ CX ℓ' h N hN l hl g hg hsupp K
        have : ContDiff ℝ ∞ (vPerpS N l X g K) := by
          unfold vPerpS; exact (contDiff_perpGrad him).neg
        exact (hcomp _ this i).of_le hi'top
      have hz1 : ∀ y, y ∉ tsupport g → vParS N l X g K y i = 0 := fun y hy ↦ by cas
      have hz2 : ∀ y, y ∉ tsupport g → vPerpS N l X g K y i = 0 := fun y hy ↦ by cas
      calc Analysis.cn i' (fun x ↦ vParS N l X g K x i + vPerpS N l X g K x i)
          ≤ Analysis.cn i' (fun x ↦ vParS N l X g K x i) + Analysis.cn i' (fun x ↦
            vPerpS N l X g K x i) :=
            Analysis.cn_add_le hs1 hs2 (hfin _ hs1 hz1) (hfin _ hs2 hz2)
        _ ≤ Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ i' +
            Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ i' :=
            add_le_add (e1.trans hA_le) ((e3.trans hB_le_A).trans hA_le)
        _ = _ := by ring
    · have hsplit : (fun x ↦ VC x i) = fun x ↦ vParC N l X g K x i + vPerpC N l X g K x i := by
        rfl
      rw [hsplit]
      have hs1 : ContDiff ℝ i' (fun x ↦ vParC N l X g K x i) := by
        have hXs := contDiff_of_phaseHyp X M γ CX ℓ' h
        obtain ⟨-, him, -, -, -, -⟩ :=
          contDiff_parAK_re_im X M γ CX ℓ' h N hN l hl g hg hsupp K
        have : ContDiff ℝ ∞ (vParC N l X g K) := by
          unfold vParC; exact ((contDiff_const.mul him).neg).smul
              (contDiff_perpGrad hXs)
        exact (hcomp _ this i).of_le hi'top
      have hs2 : ContDiff ℝ i' (fun x ↦ vPerpC N l X g K x i) := by
        obtain ⟨hre, -, -, -, -, -⟩ :=
          contDiff_parAK_re_im X M γ CX ℓ' h N hN l hl g hg hsupp K
        have : ContDiff ℝ ∞ (vPerpC N l X g K) := by
          unfold vPerpC; exact contDiff_perpGrad hre
        exact (hcomp _ this i).of_le hi'top
      have hz1 : ∀ y, y ∉ tsupport g → vParC N l X g K y i = 0 := fun y hy ↦ by cas
      have hz2 : ∀ y, y ∉ tsupport g → vPerpC N l X g K y i = 0 := fun y hy ↦ by cas
      calc Analysis.cn i' (fun x ↦ vParC N l X g K x i + vPerpC N l X g K x i)
          ≤ Analysis.cn i' (fun x ↦ vParC N l X g K x i) + Analysis.cn i' (fun x ↦
            vPerpC N l X g K x i) :=
            Analysis.cn_add_le hs1 hs2 (hfin _ hs1 hz1) (hfin _ hs2 hz2)
        _ ≤ Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ i' +
            Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ i' :=
            add_le_add (e2.trans hA_le) ((e4.trans hB_le_A).trans hA_le)
        _ = _ := by ring
  set T1 : ℝ := C45 * (γ + CX) ^ e45 *
      (((m : ℝ) + 1) * (2 * Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ m)) with hT1
  have hT1_0 : 0 ≤ T1 := by positivity
  have hsumv : ∀ (v : R2 → R2), (∀ i' ≤ m, ∀ i : Fin 2,
        Analysis.cn i' (fun x ↦ v x i) ≤ 2 * Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ i') →
      ∀ i : Fin 2, C45 * (γ + CX) ^ e45 *
        ∑ i' ∈ Finset.range (m + 1), Analysis.cn i' (fun x ↦ v x i) * (N * l) ^ (m - i') ≤ T1 := by
    intro v hv i
    rw [hT1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have heach : ∀ i' ∈ Finset.range (m + 1), Analysis.cn i' (fun x ↦ v x i) * (N * l) ^ (m - i') ≤
        2 * Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ m := by
      intro i' hi'
      have hi'm : i' ≤ m := by have := Finset.mem_range.mp hi'; omega
      calc Analysis.cn i' (fun x ↦ v x i) * (N * l) ^ (m - i')
          ≤ (2 * Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ i') * (N * l) ^ (m - i') :=
            mul_le_mul_of_nonneg_right (hv i' hi'm i) (by positivity)
        _ = 2 * Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ m := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi'm]
    calc ∑ i' ∈ Finset.range (m + 1), Analysis.cn i' (fun x ↦ v x i) * (N * l) ^ (m - i')
        ≤ ∑ i' ∈ Finset.range (m + 1), 2 * Cs * (γ + CX) ^ es * (G0 / (N * l)) * (N * l) ^ m :=
          Finset.sum_le_sum heach
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hUi : ∀ i : Fin 2, Analysis.cnorm m (fun x ↦ U x i) ≤ ENNReal.ofReal T1 +
      ENNReal.ofReal T1 := by
    intro i
    have hsplit : (fun x ↦ U x i) =
        fun x ↦ VS x i * Real.sin (Φ x) + VC x i * Real.cos (Φ x) := by
      funext x; rw [hU]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hsplit]
    have hs1 : ContDiff ℝ m (fun x ↦ VS x i * Real.sin (Φ x)) :=
      ((hcomp _ hvS i).mul hsinS).of_le (by exact_mod_cast le_top)
    have hs2 : ContDiff ℝ m (fun x ↦ VC x i * Real.cos (Φ x)) :=
      ((hcomp _ hvC i).mul hcosS).of_le (by exact_mod_cast le_top)
    refine (Analysis.cnorm_add_le hs1 hs2).trans (add_le_add ?_ ?_)
    · refine ((h45 X M γ CX ℓ' h N hN l hl ϑ (fun x ↦ VS x i) (hcomp _ hvS i) (hsS i)).1).trans
        (ENNReal.ofReal_le_ofReal (hsumv VS (fun i' hi' i ↦ (hcnv i' hi' i).1) i))
    · refine ((h45 X M γ CX ℓ' h N hN l hl ϑ (fun x ↦ VC x i) (hcomp _ hvC i) (hsC i)).2).trans
        (ENNReal.ofReal_le_ofReal (hsumv VC (fun i' hi' i ↦ (hcnv i' hi' i).2) i))
  set T2 : ℝ := Cz * (γ + CX) ^ ez * (G0 * (2 * N * l) ^ m * (lam / (N * l)) ^ (K + 1)) with hT2
  have hT2_0 : 0 ≤ T2 := by positivity
  have hcompb : ∀ i : Fin 2, Analysis.cnorm m (fun x ↦ bs x i) ≤ ENNReal.ofReal (2 * T1 + T2) := by
    intro i
    have hsplit : (fun x ↦ bs x i) = fun x ↦ U x i + (bs x i - U x i) := by norm_num
    rw [hsplit]
    refine (Analysis.cnorm_add_le (hcompm U hU_s i)
        ((hcompm _ hbs_s i).sub (hcompm U hU_s i))).trans ?_
    calc Analysis.cnorm m (fun x ↦ U x i) + Analysis.cnorm m (fun x ↦ bs x i - U x i)
        ≤ (ENNReal.ofReal T1 + ENNReal.ofReal T1) + ENNReal.ofReal T2 := add_le_add (hUi i) (herr i)
      _ = ENNReal.ofReal (2 * T1 + T2) := by
          rw [← ENNReal.ofReal_add hT1_0 hT1_0, ← ENNReal.ofReal_add (by positivity) hT2_0]
          congr 1; ring
  have hvel : velCnorm m bs ≤ ENNReal.ofReal (2 * (2 * T1 + T2)) := by
    unfold velCnorm
    calc Analysis.cnorm m (fun x ↦ bs x 0) + Analysis.cnorm m (fun x ↦ bs x 1)
        ≤ ENNReal.ofReal (2 * T1 + T2) + ENNReal.ofReal (2 * T1 + T2) :=
          add_le_add (hcompb 0) (hcompb 1)
      _ = ENNReal.ofReal (2 * (2 * T1 + T2)) := by cas
  refine hvel.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow1 : (γ + CX) ^ (e45 + es) ≤ (γ + CX) ^ (e45 + es + ez) :=
    pow_le_pow_right₀ hb1 (by omega)
  have hpow2 : (γ + CX) ^ ez ≤ (γ + CX) ^ (e45 + es + ez) := pow_le_pow_right₀ hb1 (by omega)
  have hQ1 : 0 ≤ G0 * ((N * l) ^ m / (N * l)) := by positivity
  have hQ2 : 0 ≤ G0 * ((2 * N * l) ^ m * (lam / (N * l)) ^ (K + 1)) := by positivity
  have hT1' : T1 = C45 * (((m : ℝ) + 1) * (2 * Cs)) * (γ + CX) ^ (e45 + es) *
      (G0 * ((N * l) ^ m / (N * l))) := by rw [hT1, pow_add]; ring
  have hT2' : T2 = Cz * (γ + CX) ^ ez * (G0 * ((2 * N * l) ^ m * (lam / (N * l)) ^ (K + 1))) := by
    linarith
  have i1 : T1 ≤ C45 * (((m : ℝ) + 1) * (2 * Cs)) * (γ + CX) ^ (e45 + es + ez) *
      (G0 * ((N * l) ^ m / (N * l))) := by
    rw [hT1']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 (by positivity)) hQ1
  have i2 : T2 ≤ Cz * (γ + CX) ^ (e45 + es + ez) *
      (G0 * ((2 * N * l) ^ m * (lam / (N * l)) ^ (K + 1))) := by
    rw [hT2']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 hCz) hQ2
  have j1 : 0 ≤ C45 * (((m : ℝ) + 1) * (2 * Cs)) * (γ + CX) ^ (e45 + es + ez) *
      (G0 * ((2 * N * l) ^ m * (lam / (N * l)) ^ (K + 1))) := by positivity
  have j2 : 0 ≤ Cz * (γ + CX) ^ (e45 + es + ez) * (G0 * ((N * l) ^ m / (N * l))) := by positivity
  nlinarith [i1, i2, j1, j2]

/-- Arithmetic for the temperature part of `cnorm_insertion_force_le`: the `C^m₀` bound of the
insertion force collapses to a gauge power times `N ^ (-1)`. -/
theorem insertion_temperature_arith (N G b : ℝ) (m0 : ℕ) (Cf C45 e3 cabs γs : ℝ) (e45 : ℕ) (bc : ℝ)
    (cni : ℕ → ℝ) (hcn0 : ∀ i, 0 ≤ cni i) (hN : 1 ≤ N) (hb : b ≤ 1 / 2) (hCf : 0 ≤ Cf)
    (hC45 : 0 ≤ C45) (hγs1 : 1 ≤ γs) (hγsG : γs ≤ G) (hbc : 0 ≤ bc) (hbcG : bc ≤ 2 * G)
    (hcabs0 : 0 ≤ cabs) (hcabs : cabs * N ^ (m0 : ℝ) ≤ 2 * G * e3 * N ^ (-1 : ℝ))
    (hcn : ∀ i ≤ m0, cni i ≤ cabs * Cf * (2 * (γs * N ^ (2 * b))) ^ i) :
    C45 * bc ^ e45 * ∑ i ∈ Finset.range (m0 + 1), cni i * (N * 1) ^ (m0 - i) ≤
      (C45 * 2 ^ e45 * (((m0 : ℝ) + 1) * (Cf * 2 ^ m0 * (2 * e3)))) *
        G ^ (e45 + m0 + 1) * N ^ (-1 : ℝ) := by
  have hG : 1 ≤ G := by linarith
  have hN0 : 0 < N := by linarith
  have h2γ : 1 ≤ 2 * γs := by linarith
  have heach : ∀ i ∈ Finset.range (m0 + 1),
      cni i * (N * 1) ^ (m0 - i) ≤ cabs * Cf * (2 * γs) ^ m0 * N ^ (m0 : ℝ) := by
    intro i hi
    have him : i ≤ m0 := by have := Finset.mem_range.mp hi; omega
    rw [mul_one]
    have h1 : (2 * (γs * N ^ (2 * b))) ^ i = (2 * γs) ^ i * N ^ (2 * b * i) := by
      rw [show 2 * (γs * N ^ (2 * b)) = (2 * γs) * N ^ (2 * b) by ring, mul_pow,
        ← Real.rpow_natCast (N ^ (2 * b)) i, ← Real.rpow_mul hN0.le]
    have h2 : (2 * γs) ^ i ≤ (2 * γs) ^ m0 := pow_le_pow_right₀ h2γ him
    have h3 : N ^ (2 * b * i) * N ^ (m0 - i) ≤ N ^ (m0 : ℝ) := by
      rw [← Real.rpow_natCast N (m0 - i), ← Real.rpow_add hN0, Nat.cast_sub him]
      apply Real.rpow_le_rpow_of_exponent_le hN
      nlinarith
    have hcn' := hcn i him
    rw [h1] at hcn'
    calc cni i * N ^ (m0 - i) ≤ (cabs * Cf * ((2 * γs) ^ i * N ^ (2 * b * i))) * N ^ (m0 - i) :=
          mul_le_mul_of_nonneg_right hcn' (by positivity)
      _ = cabs * Cf * (2 * γs) ^ i * (N ^ (2 * b * i) * N ^ (m0 - i)) := by ring
      _ ≤ cabs * Cf * (2 * γs) ^ m0 * N ^ (m0 : ℝ) := by gcongr
  have hsum : ∑ i ∈ Finset.range (m0 + 1), cni i * (N * 1) ^ (m0 - i) ≤
      ((m0 : ℝ) + 1) * (cabs * Cf * (2 * γs) ^ m0 * N ^ (m0 : ℝ)) := by
    refine (Finset.sum_le_sum heach).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hbce : bc ^ e45 ≤ 2 ^ e45 * G ^ e45 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hbc hbcG e45
  have hγpow : (2 * γs) ^ m0 ≤ 2 ^ m0 * G ^ m0 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) m0
  calc C45 * bc ^ e45 * ∑ i ∈ Finset.range (m0 + 1), cni i * (N * 1) ^ (m0 - i)
      ≤ C45 * (2 ^ e45 * G ^ e45) * (((m0 : ℝ) + 1) * (cabs * Cf * (2 * γs) ^ m0 * N ^ (m0 : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hbce hC45) hsum
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hcn0 i) (by positivity))
          (by positivity)
    _ = C45 * 2 ^ e45 * (((m0 : ℝ) + 1) * Cf) * G ^ e45 *
        ((2 * γs) ^ m0 * (cabs * N ^ (m0 : ℝ))) := by
        linarith
    _ ≤ C45 * 2 ^ e45 * (((m0 : ℝ) + 1) * Cf) * G ^ e45 *
          ((2 ^ m0 * G ^ m0) * (2 * G * e3 * N ^ (-1 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hγpow hcabs (by positivity) (by positivity)
    _ = (C45 * 2 ^ e45 * (((m0 : ℝ) + 1) * (Cf * 2 ^ m0 * (2 * e3)))) *
          (G ^ e45 * G ^ m0 * G) * N ^ (-1 : ℝ) := by ring
    _ = _ := by rw [← pow_add G e45 m0, ← pow_succ]

/-- Arithmetic for the vorticity part of `cnorm_insertion_force_le`: the velocity norm bound of the
insertion force collapses to a gauge power times `N ^ (-1)`. -/
theorem insertion_vorticity_arith (N G b lam G0 : ℝ) (m0 M : ℕ) (Cf Cv e3 γs bc : ℝ) (ev : ℕ)
    (hN : 1 ≤ N) (hb : b ≤ 1 / 4) (hM : 1 ≤ M) (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv)
    (he3 : 0 ≤ e3) (hγs1 : 1 ≤ γs) (hγsG : γs ≤ G) (hbc : 0 ≤ bc) (hbcG : bc ≤ 2 * G)
    (hlam : lam = 2 * (γs * N ^ (2 * b))) (hG00 : 0 ≤ G0)
    (hG0 : G0 ≤ 2 * G * (N * G) * N ^ (-1 - (m0 : ℝ)) * e3 * Cf) :
    Cv * bc ^ ev * G0 * (N ^ m0 / N + (2 * N) ^ m0 * (lam / N) ^ (M + 1)) ≤
      (Cv * 2 ^ ev * (2 * e3 * Cf) * (1 + 2 ^ m0 * 2 ^ (M + 1))) * G ^ (ev + M + 3) *
        N ^ (-1 : ℝ) := by
  have hG : 1 ≤ G := by linarith
  have hN0 : 0 < N := by linarith
  have hG0' : 0 ≤ G := by linarith
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  have hG1pow : ∀ a b : ℕ, a ≤ b → G ^ a ≤ G ^ b := fun a b h ↦ pow_le_pow_right₀ hG h
  have e1 : N ^ (-1 - (m0 : ℝ)) * N ^ m0 = N ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast N m0, ← Real.rpow_add hN0]; ring_nf
  have e2 : N * N ^ (-1 - (m0 : ℝ)) * N ^ m0 = 1 := by
    rw [mul_assoc, e1, Real.rpow_neg_one, mul_inv_cancel₀ hN0.ne']
  have eA : N * N ^ (-1 - (m0 : ℝ)) * (N ^ m0 / N) = N ^ (-1 : ℝ) := by grind
  have eB : N * N ^ (-1 - (m0 : ℝ)) * (2 * N) ^ m0 = 2 ^ m0 := by
    rw [mul_pow, show N * N ^ (-1 - (m0 : ℝ)) * (2 ^ m0 * N ^ m0) =
      2 ^ m0 * (N * N ^ (-1 - (m0 : ℝ)) * N ^ m0) by ring, e2, mul_one]
  have hratio : (lam / N) ^ (M + 1) ≤ (2 * G) ^ (M + 1) * N ^ (-1 : ℝ) := by
    have hsplit : lam / N = (2 * γs) * N ^ (2 * b - 1) := by
      rw [hlam, Real.rpow_sub_one hN0.ne']; ring
    rw [hsplit, mul_pow, ← Real.rpow_natCast (N ^ (2 * b - 1)) (M + 1), ← Real.rpow_mul hN0.le]
    have hexp : (2 * b - 1) * ((M + 1 : ℕ) : ℝ) ≤ -1 := by
      have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
      push_cast
      nlinarith
    have h1 : N ^ ((2 * b - 1) * ((M + 1 : ℕ) : ℝ)) ≤ N ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN hexp
    have h2 : (2 * γs) ^ (M + 1) ≤ (2 * G) ^ (M + 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    exact mul_le_mul h2 h1 (by positivity) (by positivity)
  set Q : ℝ := 2 * e3 * Cf with hQ
  have hG0' : G0 ≤ Q * G ^ 2 * (N * N ^ (-1 - (m0 : ℝ))) := by linarith
  have tA : G0 * (N ^ m0 / N) ≤ Q * G ^ 2 * N ^ (-1 : ℝ) := by
    calc G0 * (N ^ m0 / N) ≤ (Q * G ^ 2 * (N * N ^ (-1 - (m0 : ℝ)))) * (N ^ m0 / N) :=
          mul_le_mul_of_nonneg_right hG0' (by positivity)
      _ = Q * G ^ 2 * (N * N ^ (-1 - (m0 : ℝ)) * (N ^ m0 / N)) := by ring
      _ = Q * G ^ 2 * N ^ (-1 : ℝ) := by rw [eA]
  have tB : G0 * ((2 * N) ^ m0 * (lam / N) ^ (M + 1)) ≤
      Q * G ^ 2 * (2 ^ m0 * ((2 * G) ^ (M + 1) * N ^ (-1 : ℝ))) := by
    calc G0 * ((2 * N) ^ m0 * (lam / N) ^ (M + 1))
        ≤ (Q * G ^ 2 * (N * N ^ (-1 - (m0 : ℝ)))) * ((2 * N) ^ m0 * (lam / N) ^ (M + 1)) :=
          mul_le_mul_of_nonneg_right hG0' (by positivity)
      _ = Q * G ^ 2 * ((N * N ^ (-1 - (m0 : ℝ)) * (2 * N) ^ m0) * (lam / N) ^ (M + 1)) := by ring
      _ = Q * G ^ 2 * (2 ^ m0 * (lam / N) ^ (M + 1)) := by rw [eB]
      _ ≤ Q * G ^ 2 * (2 ^ m0 * ((2 * G) ^ (M + 1) * N ^ (-1 : ℝ))) := by gcongr
  have hbce : bc ^ ev ≤ 2 ^ ev * G ^ ev := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hbc hbcG ev
  have hsum : G0 * (N ^ m0 / N + (2 * N) ^ m0 * (lam / N) ^ (M + 1)) ≤
      Q * (1 + 2 ^ m0 * 2 ^ (M + 1)) * G ^ (M + 3) * N ^ (-1 : ℝ) := by
    rw [mul_add]
    refine (add_le_add tA tB).trans ?_
    have g1 : G ^ 2 ≤ G ^ (M + 3) := hG1pow 2 (M + 3) (by omega)
    have g2 : G ^ 2 * (2 * G) ^ (M + 1) = 2 ^ (M + 1) * G ^ (M + 3) := by rw [mul_pow]; ring
    calc Q * G ^ 2 * N ^ (-1 : ℝ) + Q * G ^ 2 * (2 ^ m0 * ((2 * G) ^ (M + 1) * N ^ (-1 : ℝ)))
        = Q * N ^ (-1 : ℝ) * (G ^ 2 + 2 ^ m0 * (G ^ 2 * (2 * G) ^ (M + 1))) := by ring
      _ ≤ Q * N ^ (-1 : ℝ) * (G ^ (M + 3) + 2 ^ m0 * (2 ^ (M + 1) * G ^ (M + 3))) := by
          rw [g2]; gcongr
      _ = Q * (1 + 2 ^ m0 * 2 ^ (M + 1)) * G ^ (M + 3) * N ^ (-1 : ℝ) := by ring
  calc Cv * bc ^ ev * G0 * (N ^ m0 / N + (2 * N) ^ m0 * (lam / N) ^ (M + 1))
      = (Cv * bc ^ ev) * (G0 * (N ^ m0 / N + (2 * N) ^ m0 * (lam / N) ^ (M + 1))) := by ring
    _ ≤ (Cv * (2 ^ ev * G ^ ev)) * (Q * (1 + 2 ^ m0 * 2 ^ (M + 1)) * G ^ (M + 3) * N ^ (-1 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hbce hCv) hsum (by positivity) (by positivity)
    _ = (Cv * 2 ^ ev * (2 * e3 * Cf) * (1 + 2 ^ m0 * 2 ^ (M + 1))) * (G ^ ev * G ^ (M + 3)) *
          N ^ (-1 : ℝ) := by rw [hQ]; ring
    _ = _ := by rw [hQ, ← pow_add G ev (M + 3), show ev + (M + 3) = ev + M + 3 by omega]

/-- The coefficients of the insertion force on harmonic 1 are smooth, supported in the ball of
radius `γ* ℓ`, with explicit derivative bounds `cθ`, `cω`, under the gauge and stage hypotheses and
the burn-in bound `‖R̂(t, t_in)‖ ≤ e³`. -/
theorem insertionForce_coef_bounds (Pr : Profiles) (Cg : ℝ) (p : LayerParams) {κ : ℝ}
    {B : Background}
    (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ) (hG : GaugeHyp κ p B K Nprev Cg)
    (hS : S4Hyp R p K) (hramp3 : ∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ →
      ‖R.Rhat t B.tIn‖ ≤ Real.exp 3)
    (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) (imax : ℕ) :
    ∃ cθ cω : ℝ,
      ContDiff ℝ ∞ ((insertionForce Pr p R Nprev).th.g 1 0 t) ∧
      ContDiff ℝ ∞ ((insertionForce Pr p R Nprev).om.g 1 0 t) ∧
      tsupport ((insertionForce Pr p R Nprev).th.g 1 0 t) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
      tsupport ((insertionForce Pr p R Nprev).om.g 1 0 t) ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
      HasCompactSupport ((insertionForce Pr p R Nprev).om.g 1 0 t) ∧
      (∀ i ≤ imax, Analysis.cn i ((insertionForce Pr p R Nprev).th.g 1 0 t) ≤
        |cθ| * Analysis.cn imax Pr.f * (2 * (p.gammaStar * p.N ^ (2 * p.β))) ^ i) ∧
      (∀ i ≤ imax, Analysis.cn i ((insertionForce Pr p R Nprev).om.g 1 0 t) ≤
        |cω| * Analysis.cn imax Pr.f * (2 * (p.gammaStar * p.N ^ (2 * p.β))) ^ i) ∧
      |cθ| ≤ 2 * p.gauge Cg * Real.exp 3 * p.thetaSeed ∧
      |cω| ≤ 2 * p.gauge Cg * (p.N * p.gauge Cg) * p.thetaSeed * Real.exp 3 := by
  have hfs : ContDiff ℝ ∞ Pr.f := Pr.hf.smooth.smooth
  have hfc : HasCompactSupport Pr.f := Pr.hf.smooth.compact
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hG1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hγs : 1 ≤ p.gammaStar := by
    unfold LayerParams.gammaStar
    rw [le_div_iff₀ hG.psi0_pos]; linarith [hG.psi0_le]
  obtain ⟨hNp1, hNpG⟩ := hG.Nprev
  have hNp0 : 0 < Nprev := by linarith
  obtain ⟨hnu0, hnuG⟩ := piece_size_om_aux_nu p B K Nprev Cg hG
  have htS0 : 0 < p.thetaSeed := p.thetaSeed_pos
  obtain ⟨hr0, hr2, hroff⟩ := rampDeriv_bound Pr B Nprev hNp0 t
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hS.wf.tIn_lt.le
  have hram : rampDeriv Pr B Nprev t * ‖R.Rhat t B.tIn‖ ≤ 2 * Nprev * Real.exp 3 := by
    by_cases htr : t ≤ B.tIn + Nprev⁻¹
    · have hb := hramp3 t ht htr
      exact mul_le_mul hr2 hb (norm_nonneg _) (by positivity)
    · rw [hroff (Or.inr (lt_of_not_ge htr)), zero_mul]; positivity
  have hcoord : ∀ (L : R2 →L[ℝ] R2) (j : Fin 2), |L (e 0) j| ≤ ‖L‖ := fun L j ↦
    calc |L (e 0) j| ≤ ‖L (e 0)‖ := abs_apply_le_norm _ _
      _ ≤ ‖L‖ * ‖(e 0 : R2)‖ := L.le_opNorm _
      _ = ‖L‖ := by rw [iteratedFDeriv_iterPartial_aux2, mul_one]
  have hgrowth : |R.growth t| ≤ ‖R.Rhat t B.tIn‖ := hcoord _ 0
  have hwhat : |R.whatD t| ≤ ‖R.Rhat t B.tIn‖ := hcoord _ 1
  set A : R2 →L[ℝ] R2 := (p.ell⁻¹ : ℝ) • R.Phi B.tIn t with hAdef
  have hell0 : 0 < p.ell := p.ell_pos
  have hellinv : p.ell⁻¹ = p.N ^ (2 * p.β) := by
    unfold LayerParams.ell; rw [Real.rpow_neg hNpos.le, inv_inv]
  have hN2b : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_pos])
  have hK1 : 1 / 2 ≤ p.gammaStar * p.N ^ (2 * p.β) := by nlinarith
  have hAK : ‖A‖ ≤ p.gammaStar * p.N ^ (2 * p.β) := by
    rw [hAdef, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hell0), hellinv, mul_comm]
    exact mul_le_mul_of_nonneg_right (hS.deform t ht B.tIn htIn) (by positivity)
  have hcomp := cnorm_comp_clm_le Pr.f hfs hfc A _ hAK hK1 imax
  have hfA : ContDiff ℝ ∞ (fun x ↦ Pr.f (A x)) := hfs.comp A.contDiff
  set cθ : ℝ := -(rampDeriv Pr B Nprev t * p.thetaSeed * R.growth t) with hcθ
  set cω : ℝ := -(rampDeriv Pr B Nprev t * B.nu κ p.N * p.thetaSeed * R.whatD t) with hcω
  have hcoef := fun x ↦ insertionForce_coef Pr p R Nprev t x
  have hgθ : (insertionForce Pr p R Nprev).th.g 1 0 t = fun x ↦ cθ * Pr.f (A x) := by
    funext x; rw [(hcoef x).1, hcθ, hAdef]
    simp only [smul_apply, RecipeKin.backLabel]; ring
  have hgω : (insertionForce Pr p R Nprev).om.g 1 0 t = fun x ↦ cω * Pr.f (A x) := by
    funext x; rw [(hcoef x).2.1, hcω, hAdef]
    simp only [smul_apply, RecipeKin.backLabel]; ring
  obtain ⟨-, hseed⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hS t ht
  have hcl : IsClosed (seedSupp Pr p R t) :=
    (isClosed_tsupport _).preimage (R.Phi B.tIn t).continuous
  have hsub : ∀ c : ℝ, tsupport (fun x ↦ c * Pr.f (A x)) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    intro c
    refine (closure_minimal (fun x hx ↦ ?_) hcl).trans hseed
    have hfx : Pr.f (A x) ≠ 0 := fun h0 ↦ hx (by simp [h0])
    change R.backLabel t B.tIn x ∈ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y))
    apply subset_tsupport
    rw [Function.mem_support]
    simpa [hAdef, RecipeKin.backLabel] using hfx
  refine ⟨cθ, cω, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgθ]; exact contDiff_const.mul hfA
  · rw [hgω]; exact contDiff_const.mul hfA
  · rw [hgθ]; exact hsub cθ
  · rw [hgω]; exact hsub cω
  · rw [hgω]
    exact IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (p.gammaStar * p.ell))
      (isClosed_tsupport _) ((hsub cω).trans Metric.ball_subset_closedBall)
  · intro i hi
    rw [hgθ, Analysis.cn_smul cθ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cn_le_of_cnorm_le
      (mul_nonneg (Analysis.cn_nonneg _ _) (pow_nonneg (by linarith [hK1]) _))
        (hcomp i hi)) (abs_nonneg _)
  · intro i hi
    rw [hgω, Analysis.cn_smul cω, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cn_le_of_cnorm_le
      (mul_nonneg (Analysis.cn_nonneg _ _) (pow_nonneg (by linarith [hK1]) _))
        (hcomp i hi)) (abs_nonneg _)
  · rw [hcθ, abs_neg, abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_pos htS0]
    calc rampDeriv Pr B Nprev t * p.thetaSeed * |R.growth t|
        ≤ rampDeriv Pr B Nprev t * p.thetaSeed * ‖R.Rhat t B.tIn‖ := by gcongr
      _ = (rampDeriv Pr B Nprev t * ‖R.Rhat t B.tIn‖) * p.thetaSeed := by ring
      _ ≤ (2 * Nprev * Real.exp 3) * p.thetaSeed := mul_le_mul_of_nonneg_right hram htS0.le
      _ ≤ (2 * p.gauge Cg * Real.exp 3) * p.thetaSeed := by gcongr
  · rw [hcω, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_pos htS0,
      abs_of_nonneg hnu0]
    calc rampDeriv Pr B Nprev t * B.nu κ p.N * p.thetaSeed * |R.whatD t|
        ≤ rampDeriv Pr B Nprev t * B.nu κ p.N * p.thetaSeed * ‖R.Rhat t B.tIn‖ := by gcongr
      _ = (rampDeriv Pr B Nprev t * ‖R.Rhat t B.tIn‖) * B.nu κ p.N * p.thetaSeed := by ring
      _ ≤ (2 * Nprev * Real.exp 3) * (p.N * p.gauge Cg) * p.thetaSeed := by gcongr
      _ ≤ (2 * p.gauge Cg * Real.exp 3) * (p.N * p.gauge Cg) * p.thetaSeed := by gcongr
      _ = _ := by ring

/-- Two bounds of order `G ^ a * N⁻¹` with `G = L ^ Cg ≥ 1` add up to at most `N ^ (-1/2)` once the
polylog factor `L ^ (Cg * amax)` is absorbed by `N ^ (1/2)`. -/
theorem add_le_ofReal_rpow_neg_half {X Y : ℝ≥0∞} {N G L Aθ Aω Cg : ℝ} {a b amax : ℕ} (hNpos : 0 < N)
    (hL0 : 0 ≤ L) (hG1 : 1 ≤ G) (hG : G = L ^ Cg) (ha : a ≤ amax) (hb : b ≤ amax) (hAθ0 : 0 ≤ Aθ)
    (hAω0 : 0 ≤ Aω) (habs : (Aθ + Aω) * L ^ (Cg * amax) ≤ N ^ (1 / 2 : ℝ))
    (hX : X ≤ ENNReal.ofReal (Aθ * G ^ a * N ^ (-1 : ℝ)))
    (hY : Y ≤ ENNReal.ofReal (Aω * G ^ b * N ^ (-1 : ℝ))) :
    X + Y ≤ ENNReal.ofReal (N ^ (-(1 / 2 : ℝ))) := by
  have hN1r : 0 ≤ N ^ (-1 : ℝ) := Real.rpow_nonneg hNpos.le _
  refine (add_le_add hX hY).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Aθ * G ^ a * N ^ (-1 : ℝ) + Aω * G ^ b * N ^ (-1 : ℝ)
      ≤ Aθ * G ^ amax * N ^ (-1 : ℝ) + Aω * G ^ amax * N ^ (-1 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG1 ha) hAθ0) hN1r)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG1 hb) hAω0) hN1r)
    _ = (Aθ + Aω) * L ^ (Cg * amax) * N ^ (-1 : ℝ) := by
        rw [hG, ← Real.rpow_natCast, ← Real.rpow_mul hL0]; ring
    _ ≤ N ^ (1 / 2 : ℝ) * N ^ (-1 : ℝ) := mul_le_mul_of_nonneg_right habs hN1r
    _ = N ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add hNpos]; norm_num

/-- Lemma 4.8(a), the insertion force. Above a threshold, under the gauge, stage and amplitude
hypotheses, potential theory and the burn-in conditions, the good force of piece 0, the ramp
derivative `w'` times the evolved seed, is at most `N ^ (-1/2)` in `C^m₀` plus velocity norm at
every time of the stage. -/
theorem cnorm_insertion_force_le (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → PotentialTheoryR2 →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rhat t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (FgoodTh Pr p R Nprev 0 t) +
            velCnorm p.m0 (biotSavart (FgoodOm Pr p R Nprev 0 t)) ≤
          ENNReal.ofReal (p.N ^ (-(1 / 2 : ℝ))) := by
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  by_cases hPT : PotentialTheoryR2
  swap
  · exact ⟨0, fun p _ _ κ B R K Nprev _ _ _ hP ↦ absurd hP hPT⟩
  set imax : ℕ := m0β + 2 * Mβ + 2
  set Cf : ℝ := Analysis.cn imax Pr.f
  have hCf0 : 0 ≤ Cf := Analysis.cn_nonneg _ _
  obtain ⟨C45, hC45, e45, h45⟩ := exists_cnorm_mul_sin_cos_phase_le m0β
  obtain ⟨Cv, hCv, ev, hvel⟩ := exists_velCnorm_biotSavart_packet_le m0β Mβ
  obtain ⟨N₃, hph⟩ := phaseHyp_of_gaugeHyp β Cg
  set Aθ : ℝ := C45 * 2 ^ e45 * (((m0β : ℝ) + 1) * (Cf * 2 ^ m0β * (2 * Real.exp 3)))
  set Aω : ℝ := Cv * 2 ^ ev * (2 * Real.exp 3 * Cf) * (1 + 2 ^ m0β * 2 ^ (Mβ + 1))
  have hAθ0 : 0 ≤ Aθ := by positivity
  have hAω0 : 0 ≤ Aω := by positivity
  set amax : ℕ := max (e45 + m0β + 1) (ev + Mβ + 3)
  obtain ⟨N₁, hN₁⟩ := polylog_absorb 2 Cg (1 - 2 * β) (by linarith)
  obtain ⟨N₂, hN₂⟩ := polylog_absorb (Aθ + Aω) (Cg * amax) (1 / 2) (by norm_num)
  refine ⟨max (max N₁ N₂) N₃, ?_⟩
  intro p hp hN κ B R K Nprev hG hS _ _ hramp3 _ t ht
  have hN1' := hN₁ p.N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
  have hN2' := hN₂ p.N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have hN₃ : N₃ ≤ p.N := le_trans (le_max_right _ _) hN
  have hm0 : p.m0 = m0β := by rw [hm0β]; unfold LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold LayerParams.M; rw [hp]
  have hPH := hph p hp hN₃ R K Nprev hG hS t ht
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hG.N_ge
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hG1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hγs : 1 ≤ p.gammaStar := hPH.one_le_γ
  have hγG : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hCXG : K.CX ≤ p.gauge Cg := hG.CX
  have hCX0 := K.CX_pos
  have hβp : p.β = β := hp
  have hβ2 : p.β ≤ 1 / 2 := by rw [hβp]; linarith
  have hβ4 : p.β ≤ 1 / 4 := by rw [hβp]; linarith
  have hM1 : 1 ≤ Mβ := by cas
  have hthm : p.thetaSeed * p.N ^ (m0β : ℝ) = p.N ^ (-1 : ℝ) := by
    unfold LayerParams.thetaSeed; rw [hm0, ← Real.rpow_add hNpos]; ring_nf
  have hts : p.thetaSeed = p.N ^ (-1 - (m0β : ℝ)) := by unfold LayerParams.thetaSeed; rw [hm0]
  obtain ⟨cθ, cω, hgθs, hgωs, hgθT, hgωT, hgωc, hcnθ, hcnω, hcθabs, hcωabs⟩ :=
    insertionForce_coef_bounds Pr Cg p R K Nprev hG hS hramp3 t ht imax
  have hphase : ∀ x : R2, Pres2.phase R.X p.N 1 0 t x =
      phaseΦ p.N 1 (R.X t) (Analysis.slotPhase 0) x := by
    intro x; simp only [Pres2.phase, phaseΦ, phiL]; push_cast; ring
  obtain ⟨hrealTh, hrealOm⟩ := insertionForce_real Pr p R Nprev t
  have hθ : Analysis.cnorm p.m0 (FgoodTh Pr p R Nprev 0 t) ≤
      ENNReal.ofReal (Aθ * p.gauge Cg ^ (e45 + m0β + 1) * p.N ^ (-1 : ℝ)) := by
    have hF : FgoodTh Pr p R Nprev 0 t = fun x ↦ (insertionForce Pr p R Nprev).th.g 1 0 t x *
        Real.sin (phaseΦ p.N 1 (R.X t) (Analysis.slotPhase 0) x) := by
      funext x; rw [FgoodTh, ite_eq_left rfl, hrealTh]; simp only [hphase]
    rw [hF, hm0]
    have h1 := (h45 (R.X t) p.M p.gammaStar K.CX _ hPH p.N hN1 1 le_rfl (Analysis.slotPhase 0) _
      hgθs hgθT).1
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Nat.cast_one]
    have hcabs : |cθ| * p.N ^ (m0β : ℝ) ≤ 2 * p.gauge Cg * Real.exp 3 * p.N ^ (-1 : ℝ) := by
      calc |cθ| * p.N ^ (m0β : ℝ) ≤ (2 * p.gauge Cg * Real.exp 3 * p.thetaSeed) * p.N ^ (m0β : ℝ) :=
            mul_le_mul_of_nonneg_right hcθabs (by positivity)
        _ = 2 * p.gauge Cg * Real.exp 3 * (p.thetaSeed * p.N ^ (m0β : ℝ)) := by ring
        _ = _ := by rw [hthm]
    exact insertion_temperature_arith p.N (p.gauge Cg) p.β m0β Cf C45 (Real.exp 3) (|cθ|)
        p.gammaStar e45
      (p.gammaStar + K.CX) (fun i ↦ Analysis.cn i ((insertionForce Pr p R Nprev).th.g 1 0 t))
      (fun i ↦ Analysis.cn_nonneg _ _) hN1 hβ2 hCf0
      hC45 hγs hγG (by positivity) (by linarith) (abs_nonneg _) hcabs
      (fun i hi ↦ hcnθ i (by omega))
  have hlamN : 2 * (p.gammaStar * p.N ^ (2 * p.β)) ≤ p.N * (1 : ℕ) := by
    rw [Nat.cast_one, mul_one]
    calc 2 * (p.gammaStar * p.N ^ (2 * p.β)) = (2 * p.gammaStar) * p.N ^ (2 * p.β) := by ring
      _ ≤ (2 * p.gauge Cg) * p.N ^ (2 * p.β) := by gcongr
      _ ≤ p.N ^ (1 - 2 * β) * p.N ^ (2 * p.β) :=
          mul_le_mul_of_nonneg_right (by unfold LayerParams.gauge; linarith) (by positivity)
      _ = p.N := by rw [← Real.rpow_add hNpos, hβp]; norm_num
  have hN2b : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_pos])
  have hEnv : EnvHyp ((insertionForce Pr p R Nprev).om.g 1 0 t) (p.gammaStar * p.ell)
      (|cω| * Cf) (2 * (p.gammaStar * p.N ^ (2 * p.β))) (p.N * (1 : ℕ)) imax := by
    refine ⟨hgωs, hgωT, by positivity, ?_, hlamN, ?_, ?_⟩
    · have := one_le_mul_of_one_le_of_one_le hγs hN2b; linarith
    · unfold LayerParams.ell
      have h1 : p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β)) = 1 := by cas
      have e : 2 * (p.gammaStar * p.N ^ (2 * p.β)) * (p.gammaStar * p.N ^ (-(2 * p.β))) =
          2 * (p.gammaStar * p.gammaStar) * (p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β))) := by ring
      rw [e, h1, mul_one]
      nlinarith [hγs]
    · intro i hi
      have htop : Analysis.cnorm i ((insertionForce Pr p R Nprev).om.g 1 0 t) ≠ ⊤ :=
        (Analysis.cnorm_lt_top (hgωs.of_le (by exact_mod_cast le_top)) hgωc).ne
      rw [Analysis.cnorm_le_ofReal_iff htop (by positivity)]
      exact hcnω i hi
  have hω : velCnorm p.m0 (biotSavart (FgoodOm Pr p R Nprev 0 t)) ≤
      ENNReal.ofReal (Aω * p.gauge Cg ^ (ev + Mβ + 3) * p.N ^ (-1 : ℝ)) := by
    have hF : FgoodOm Pr p R Nprev 0 t =
        packet p.N 1 (R.X t) (Analysis.slotPhase 0) ((insertionForce Pr p R Nprev).om.g 1 0 t) := by
      funext x; rw [FgoodOm, ite_eq_left rfl, hrealOm]; simp only [packet, hphase]
    rw [hF, hm0]
    have h1 := hvel (R.X t) p.M p.gammaStar K.CX _ hPH p.N hN1 1 le_rfl _ _ _ hEnv
      (Analysis.slotPhase 0)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Nat.cast_one, mul_one]
    have hG0le : |cω| * Cf ≤
        2 * p.gauge Cg * (p.N * p.gauge Cg) * p.N ^ (-1 - (m0β : ℝ)) * Real.exp 3 * Cf := by
      rw [← hts]; exact mul_le_mul_of_nonneg_right hcωabs hCf0
    exact insertion_vorticity_arith p.N (p.gauge Cg) p.β _ _ m0β Mβ Cf Cv (Real.exp 3) p.gammaStar
      (p.gammaStar + K.CX) ev hN1 hβ4 hM1 hCf0 hCv (Real.exp_pos 3).le hγs hγG (by positivity)
      (by linarith) rfl (by positivity) hG0le
  exact add_le_ofReal_rpow_neg_half hNpos hlog0 hG1 rfl (le_max_left _ _)
      (le_max_right _ _) hAθ0 hAω0
    hN2' hθ hω

/-- A smooth `F` supported in the ball of radius `ρ` has velocity force norm
`velCnorm m (biotSavart F) ≤ 4 ρ ‖F‖_(C^m)`. -/
theorem velCnorm_biotSavart_le (F : R2 → ℝ) (hF : ContDiff ℝ ∞ F)
    (ρ : ℝ) (hρ : 0 < ρ) (hs : tsupport F ⊆ Metric.ball (0 : R2) ρ) (m : ℕ) (A : ℝ) (hA0 : 0 ≤ A)
    (hA : Analysis.cnorm m F ≤ ENNReal.ofReal A) :
    velCnorm m (biotSavart F) ≤ ENNReal.ofReal (2 * (2 * ρ * A)) := by
  have hP := Lit.potential_theory_R2
  have hc : HasCompactSupport F :=
    (isCompact_closedBall (0 : R2) ρ).of_isClosed_subset (isClosed_tsupport F)
      (hs.trans Metric.ball_subset_closedBall)
  have hcomp : ∀ i : Fin 2, Analysis.cnorm m (fun x ↦ biotSavart F x i) ≤
      ENNReal.ofReal (2 * ρ * A) := by
    intro i
    apply Analysis.cnorm_le_of_forall_le
    intro w hw x
    have hcomm := biotSavart_iterPartial_comm hP F hF hc w i
    rw [hcomm]
    have hG : ContDiff ℝ ∞ (iteratedPartialDeriv w F) := by
      exact contDiff_top_iteratedPartialDeriv hF w
    have hGs : tsupport (iteratedPartialDeriv w F) ⊆ Metric.ball (0 : R2) ρ := by
      exact (tsupport_iteratedPartialDeriv_subset w _).trans hs
    have hGb : ∀ y, |iteratedPartialDeriv w F y| ≤ A := fun y ↦ by
      exact Analysis.abs_iterPartial_le_of_cnorm_le hA0 hA w hw y
    have hsup := biotSavart_sup hP ρ hρ (iteratedPartialDeriv w F) hG hGs A hGb x
    exact (abs_apply_le_norm _ i).trans hsup
  unfold velCnorm
  calc Analysis.cnorm m (fun x ↦ biotSavart F x 0) + Analysis.cnorm m (fun x ↦ biotSavart F x 1)
      ≤ ENNReal.ofReal (2 * ρ * A) + ENNReal.ofReal (2 * ρ * A) := add_le_add (hcomp 0) (hcomp 1)
    _ = ENNReal.ofReal (2 * (2 * ρ * A)) := by cas

/-- The approximate stream function `psiK` of a packet is smooth. -/
theorem contDiff_psiK (X : R2 → ℝ) (M : ℕ) (γ CX ℓ' : ℝ)
    (h : PhaseHyp X M γ CX ℓ')
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : R2 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hsupp : tsupport g ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) (ϑ : ℝ) :
    ContDiff ℝ ∞ (psiK N (phiL l X) ϑ g K) := by
  have hAK := contDiff_parAK X M γ CX ℓ' h N hN l hl g hg hsupp K
  have hX := contDiff_of_phaseHyp X M γ CX ℓ' h
  have hφr : ContDiff ℝ ∞ (fun x ↦ N * phiL l X x + ϑ) := by
    unfold phiL; fun_prop
  have hφ : ContDiff ℝ ∞ (fun x ↦ ((N * phiL l X x + ϑ : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hφr
  have hexp : ContDiff ℝ ∞ (fun x ↦ Complex.exp (Complex.I * ((N * phiL l X x + ϑ : ℝ) : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul hφ)
  unfold psiK
  exact Complex.reCLM.contDiff.comp (hAK.mul hexp)

end Layer
end BoussinesqBlowup
