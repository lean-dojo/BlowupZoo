/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Framework.Ladder.Planar
public import AffineCore.Gauge.Framework.Ladder.MasterInduction
public import AffineCore.Gauge.Statement.TimeRegularity.Rows
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The rows as a row system

We connect the rows `RowE1` to `RowE7psi` of Proposition 4.11
(`AffineCore.Gauge.Statement.TimeRegularity.Rows`) to the master induction. A `MasterRun` packages
the data of a skeleton run: the letters, the clocks `X`, the scales, rates, tilts and times of the
stages, and the readings (angle gaps, log lengths, amplitudes, tilts, pair angles, gradients, the
top pair, the stirring angle). `MasterRun.Facts` lists what the run satisfies: signs and orderings,
the ordinary differential equations of the readings on each stage window, the phase-by-phase
formulas for the tilts, the identities between the readings, and the smallness facts of the
schedule.

`MasterRun.Row` reads row `r` of Proposition 4.11 for the run at every stage, `rowSystem` makes the
rows a `RowSystem`, and `master` is the master induction for it. `ladderSum_eq_L` and the
`IsLaddered` lemmas translate between ladder sums and `ofFn` ladders.
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup Ladders TimeRegularity

namespace Ladders

/-- A ladder sum is the value of the `ofFn` ladder. -/
private theorem ladderSum_eq_L (X a : ℕ → ℝ) (l k : ℕ) :
    ladderSum X a l k = (Ladder.ofFn X a l).L k := by
  rw [ladderSum, Ladder.L_ofFn]

/-- Ladder sums with nonnegative clocks and amplitudes are nonnegative. -/
private theorem ladderSum_nonneg {X a : ℕ → ℝ} {l : ℕ} (hX : ∀ j ≤ l, 0 ≤ X j)
    (ha : ∀ j ≤ l, 0 ≤ a j) (k : ℕ) : 0 ≤ ladderSum X a l k := by
  unfold ladderSum
  exact Finset.sum_nonneg fun j hj ↦
    mul_nonneg (ha j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
      (pow_nonneg (hX j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) k)

/-- `IsLaddered` is monotone in the constants. -/
private theorem IsLaddered.mono_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C C' : ℕ → ℝ} {n : ℕ} {t₁ t₂ : ℝ} {f : ℝ → E} {S : ℝ}
    {X a : ℕ → ℝ} {l : ℕ} (h : IsLaddered C n t₁ t₂ f S X a l)
    (hC : ∀ k, 1 ≤ k → k ≤ n → C k ≤ C' k) (hL : ∀ k, 0 ≤ ladderSum X a l k) :
    IsLaddered C' n t₁ t₂ f S X a l :=
  ⟨h.1, h.2.1, fun k hk hkn t ht ↦
    (h.2.2 k hk hkn t ht).trans (mul_le_mul_of_nonneg_right (hC k hk hkn) (hL k))⟩

/-- Ladder membership with an `ofFn` ladder gives `IsLaddered`. -/
theorem IsLaddered.of_ladderMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : CSeq}
    {n : ℕ} {t₁ t₂ : ℝ} {f : ℝ → E} {S : ℝ}
    {X a : ℕ → ℝ} {l : ℕ} (h : LadderMem C n t₁ t₂ f S (Ladder.ofFn X a l)) :
    IsLaddered C n t₁ t₂ f S X a l :=
  ⟨h.smooth, h.size, fun k hk hkn t ht ↦ by rw [ladderSum_eq_L]; exact h.deriv_le k hk hkn t ht⟩

/-- `IsLaddered` on a nondegenerate interval with nonnegative amplitudes and positive clocks gives
ladder membership with the `ofFn` ladder. -/
theorem IsLaddered.ladderMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : CSeq} {n : ℕ}
    {t₁ t₂ : ℝ} {f : ℝ → E} {S : ℝ}
    {X a : ℕ → ℝ} {l : ℕ} (h : IsLaddered C n t₁ t₂ f S X a l) (hlt : t₁ < t₂)
    (ha : ∀ j ≤ l, 0 ≤ a j) (hX : ∀ j ≤ l, 0 < X j) :
    LadderMem C n t₁ t₂ f S (Ladder.ofFn X a l) where
  lt := hlt
  smooth := h.1
  wf := Ladder.WF_ofFn ha hX
  size := h.2.1
  deriv_le := fun k hk hkn t ht ↦ by rw [← ladderSum_eq_L]; exact h.2.2 k hk hkn t ht

end Ladders

/-- The letter gauge of Theorem A. -/
abbrev letterGauge (W : StageWindows) (A : TimeRegularity.Letters) (P : DesignParams) : ℝ :=
  TimeRegularity.letterGauge W A P

/-- The data of a skeleton run for the master induction. -/
structure MasterRun where
  /-- The windows. -/
  W : StageWindows
  /-- The Theorem A letters. -/
  A : TimeRegularity.Letters
  /-- The clock `X_l = Λ_l Γ_l` of each stage. -/
  X : ℕ → ℝ
  /-- The gradient scales `σ_j`. -/
  sig : ℕ → ℝ
  /-- The planting tilts `s_j`. -/
  s : ℕ → ℝ
  /-- The growth rates `Γ_j`. -/
  Gam : ℕ → ℝ
  /-- The tilt amplitudes `ϖ_j`. -/
  varpi : ℕ → ℝ
  /-- The design. -/
  P : DesignParams
  /-- The error size `ε`. -/
  eps : ℝ
  /-- Planting times. -/
  tIn : ℕ → ℝ
  /-- Growth ends. -/
  tA : ℕ → ℝ
  /-- Blend ends. -/
  t1 : ℕ → ℝ
  /-- Landing times. -/
  tB : ℕ → ℝ
  /-- Angle gaps `ϑ_q` between consecutive layers. -/
  vartheta : ℕ → ℝ → ℝ
  /-- Log covector lengths `ρ_q`. -/
  rho : ℕ → ℝ → ℝ
  /-- Covector lengths `‖ζ_q‖`. -/
  zetaAbs : ℕ → ℝ → ℝ
  /-- Amplitudes `-Θ_q`. -/
  Pamp : ℕ → ℝ → ℝ
  /-- Vorticity amplitudes `Ω_q`. -/
  Omega : ℕ → ℝ → ℝ
  /-- Tilts `φ_q`. -/
  phi : ℕ → ℝ → ℝ
  /-- Pair angles `θ_{p,k}`. -/
  theta : ℕ → ℕ → ℝ → ℝ
  /-- Gradient amplitudes `A_q`. -/
  Aamp : ℕ → ℝ → ℝ
  /-- Effective gradients `𝒢_q`. -/
  G : ℕ → ℝ → ℝ
  /-- The top pair `Y_l`. -/
  Y : ℕ → ℝ → R2
  /-- The stirring angle `ψ`. -/
  psi : ℝ → ℝ
  /-- Inverse frequency factors `N_q⁻¹`. -/
  Ninv : ℕ → ℝ
  /-- Kick strengths `λ_l`. -/
  lam : ℕ → ℝ
  /-- Log gains `L_l`. -/
  L : ℕ → ℝ
  /-- Frequencies `N_q`. -/
  Nsch : ℕ → ℝ
  /-- Horizontal covector components at the blend end. -/
  zeta1T1 : ℕ → ℝ
  /-- The base constant sequence `ν` bounding the profile derivatives. -/
  nu : CSeq

/-- The facts a skeleton run satisfies: signs, orderings, the equations of the readings and the
smallness of the schedule. -/
structure MasterRun.Facts (run : MasterRun) : Prop where

  /-- The windows are valid. -/
  hW : run.W.Valid
  /-- The letters are valid. -/
  hA : run.A.Valid
  /-- The design is admissible. -/
  hP : run.P.Admissible

  /-- The clocks are positive. -/
  X_pos : ∀ j, 0 < run.X j
  /-- The clocks increase along the stages. -/
  X_mono : ∀ i j, i ≤ j → run.X i ≤ run.X j
  /-- The gradient scales are positive. -/
  sig_pos : ∀ j, 0 < run.sig j
  /-- The planting tilts are nonnegative. -/
  s_nonneg : ∀ j, 0 ≤ run.s j
  /-- The rates are nonnegative. -/
  Gam_nonneg : ∀ j, 0 ≤ run.Gam j
  /-- The rates of the stages `j ≥ 1` are positive. -/
  Gam_pos : ∀ j, 1 ≤ j → 0 < run.Gam j
  /-- The stirring angle is smooth on each stage window. -/
  psi_smooth : ∀ l : ℕ, 1 ≤ l → ContDiffOn ℝ ∞ run.psi (Set.Icc (run.tIn l) (run.tB l))
  /-- The tilts of the layers up to `l` are smooth on the window of stage `l`. -/
  phi_smooth : ∀ l j : ℕ, 1 ≤ l → j ≤ l →
    ContDiffOn ℝ ∞ (run.phi j) (Set.Icc (run.tIn l) (run.tB l))
  /-- The tilt amplitudes are nonnegative. -/
  varpi_nonneg : ∀ j, 0 ≤ run.varpi j
  /-- `c_Λ ≥ 0`. -/
  cLam_nonneg : 0 ≤ run.P.cLam
  /-- `s_* ≥ 0`. -/
  sStar_nonneg : 0 ≤ run.P.sStar
  /-- `z_+ ≥ 0`. -/
  zPlus_nonneg : 0 ≤ run.P.zPlus
  /-- `ε ≥ 0`. -/
  eps_nonneg : 0 ≤ run.eps
  /-- The landing amplitudes are nonnegative. -/
  P_end_nonneg : ∀ q, 1 ≤ q → 0 ≤ run.Pamp q (run.tB q)
  /-- Growth takes positive time. -/
  tIn_lt_tA : ∀ l, 1 ≤ l → run.tIn l < run.tA l
  /-- The blend takes positive time. -/
  tA_lt_t1 : ∀ l, 1 ≤ l → run.tA l < run.t1 l
  /-- The steer takes positive time. -/
  t1_lt_tB : ∀ l, 1 ≤ l → run.t1 l < run.tB l

  /-- The smooth step `η` is smooth. -/
  eta_smooth : ContDiff ℝ ∞ run.P.eta
  /-- The kick bump `η₂` is smooth. -/
  eta2_smooth : ContDiff ℝ ∞ run.P.eta2
  /-- `ν` bounds every derivative of `η`. -/
  eta_dom : ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k run.P.eta x| ≤ run.nu k
  /-- `ν` bounds every derivative of `η₂`. -/
  eta2_dom : ∀ (k : ℕ) (x : ℝ), |iteratedDeriv k run.P.eta2 x| ≤ run.nu k

  /-- `σ_0² = A_0`. -/
  sig0_sq : run.sig 0 ^ 2 = run.P.A0
  /-- The frequencies are nonnegative. -/
  Nsch_nonneg : ∀ q, 0 ≤ run.Nsch q
  /-- `N_q P_q(t_b) ≤ σ_q² / ζ_lo`. -/
  NP_le : ∀ q : ℕ, 1 ≤ q → run.Nsch q * run.Pamp q (run.tB q) ≤ run.sig q ^ 2 / run.W.zetaLo
  /-- `A_0 ≤ ε σ_{l-1} Γ_l` for `l ≥ 2`. -/
  A0_small : ∀ l : ℕ, 2 ≤ l → run.P.A0 ≤ run.eps * run.sig (l - 1) * run.Gam l
  /-- The vorticity of the previous layer is at most `ε σ_{l-1}` during the blend, for `l ≥ 3`. -/
  Omega_blend_small : ∀ l : ℕ, 3 ≤ l → ∀ t ∈ Set.Icc (run.tA l) (run.t1 l),
    |run.Omega (l - 1) t| ≤ run.eps * run.sig (l - 1)
  /-- The first tilt is `s_*` during growth and blend of stage one. -/
  phi_one_GB : ∀ t ∈ Set.Icc (run.tIn 1) (run.t1 1), run.phi 1 t = run.P.sStar

  /-- `Γ_1 = σ_0 sin s_*`. -/
  Gam_one_eq : run.Gam 1 = run.sig 0 * Real.sin run.P.sStar
  /-- `X_1 = Λ_1 Γ_1`. -/
  X_one_eq : run.X 1 = run.P.Lambda1 * run.Gam 1
  /-- `Λ_1 ≥ 2 c_Λ H_2`. -/
  Lambda1_ge : 2 * run.P.cLam * run.P.H2 ≤ run.P.Lambda1
  /-- `ϖ_1 = c_Λ Λ_1 s_*`. -/
  varpi_one_eq : run.varpi 1 = run.P.cLam * run.P.Lambda1 * run.P.sStar

  /-- Equation of the angle gaps. -/
  angle_ode : ∀ l q : ℕ, 2 ≤ q → q ≤ l → ∀ t ∈ Set.Icc (run.tIn l) (run.tB l),
    HasDerivWithinAt (run.vartheta q)
      (-(run.Omega (q - 1) t * Real.sin (run.vartheta q t) * Real.sin (run.vartheta q t)) -
        ∑ p ∈ Finset.Icc 1 (q - 2),
          run.Omega p t * Real.sin (run.vartheta q t) *
            Real.sin (run.theta p q t + run.theta p (q - 1) t))
      (Set.Icc (run.tIn l) (run.tB l)) t
  /-- Equation of the log covector lengths. -/
  rho_ode : ∀ l q : ℕ, 2 ≤ q → q ≤ l → ∀ t ∈ Set.Icc (run.tIn l) (run.tB l),
    HasDerivWithinAt (run.rho q)
      ((1 / 2) * (run.Omega (q - 1) t * Real.sin (2 * run.vartheta q t)) +
        (1 / 2) * ∑ p ∈ Finset.Icc 1 (q - 2), run.Omega p t * Real.sin (2 * run.theta p q t))
      (Set.Icc (run.tIn l) (run.tB l)) t

  /-- `‖ζ_q‖ = e^(ρ_q)`. -/
  zetaAbs_eq_exp : ∀ l q : ℕ, 2 ≤ q → q ≤ l → ∀ t ∈ Set.Icc (run.tIn l) (run.tB l),
    run.zetaAbs q t = Real.exp (run.rho q t)

  /-- Equation of the vorticity amplitudes: `Ω_p' = -A_p sin φ_p`. -/
  Omega_ode : ∀ l p : ℕ, 1 ≤ p → p + 1 ≤ l → ∀ t ∈ Set.Icc (run.tIn l) (run.tB l),
    HasDerivWithinAt (run.Omega p) (-(run.Aamp p t * Real.sin (run.phi p t)))
      (Set.Icc (run.tIn l) (run.tB l)) t
  /-- Older tilts in terms of the newest tilt and the pair angles. -/
  phi_split : ∀ l p : ℕ, 1 ≤ p →
    (p + 1 < l → ∀ t ∈ Set.Icc (run.tIn l) (run.t1 l),
        run.phi p t = run.phi (l - 1) t - run.theta p (l - 1) t) ∧
      (p < l → ∀ t ∈ Set.Icc (run.t1 l) (run.tB l), run.phi p t = run.phi l t - run.theta p l t)
  /-- The inverse frequency factors are nonnegative. -/
  Ninv_nonneg : ∀ q, 0 ≤ run.Ninv q
  /-- Bound on the inverse frequency factors. -/
  Ninv_le : ∀ q, 1 ≤ q →
    run.Ninv q ≤ run.W.zetaHi * (1 + run.eps) * run.Pamp q (run.tB q) /
        ((1 - run.eps) * run.sig q ^ 2)
  /-- Equation of the amplitudes: `P_q' = -N_q⁻¹ 𝒢_q ‖ζ_q‖⁻¹ Ω_q`. -/
  P_ode : ∀ l q : ℕ, 1 ≤ q → q + 1 ≤ l → ∀ t ∈ Set.Icc (run.tIn l) (run.tB l),
    HasDerivWithinAt (run.Pamp q)
      (-(run.Ninv q * run.G q t * (run.zetaAbs q t)⁻¹ * run.Omega q t))
        (Set.Icc (run.tIn l) (run.tB l)) t
  /-- `𝒢_1` is the unit `σ_0 Γ_1`. -/
  G_one : ∀ l : ℕ, 1 ≤ l → ∀ t ∈ Set.Icc (run.tIn l) (run.tB l), run.G 1 t = unitU run.sig run.Gam 1
  /-- The first covector has unit length. -/
  zetaAbs_one : ∀ l : ℕ, 1 ≤ l → ∀ t ∈ Set.Icc (run.tIn l) (run.tB l), run.zetaAbs 1 t = 1

  /-- The previous tilt is zero during growth. -/
  phi_zero_G : ∀ l : ℕ, 1 ≤ l → ∀ t ∈ Set.Icc (run.tIn l) (run.tA l), run.phi (l - 1) t = 0
  /-- The previous tilt is zero during the blend of the first two stages. -/
  phi_zero_Bl12 : ∀ l : ℕ, 1 ≤ l → l ≤ 2 → ∀ t ∈ Set.Icc (run.tA l) (run.t1 l),
        run.phi (l - 1) t = 0
  /-- The first tilt during the first steer, from the steer prescription. -/
  phi_S1 : ∀ t ∈ Set.Icc (run.t1 1) (run.tB 1),
    run.phi 1 t = Real.arcsin (Real.sin run.P.sStar * (1 - run.P.eta (run.Gam 1 * (t - run.t1 1))) -
      run.lam 1 * run.P.eta2 (run.X 1 * (t - run.t1 1) - run.L 1))
  /-- The newest tilt during the steer, from the steer prescription. -/
  phi_S : ∀ l : ℕ, 2 ≤ l → ∀ t ∈ Set.Icc (run.t1 l) (run.tB l),
    run.phi l t = Real.arcsin ((run.zeta1T1 l * (1 - run.P.eta (run.Gam l * (t - run.t1 l))) -
      run.lam l * run.zetaAbs l (run.t1 l) * run.P.eta2 (run.X l * (t - run.t1 l) - run.L l)) *
        Real.exp (-(run.rho l t)))
  /-- Equation of the previous tilt during the blend, for `l ≥ 3`. -/
  blend_ode : ∀ l : ℕ, 3 ≤ l → ∀ t ∈ Set.Icc (run.tA l) (run.t1 l),
    HasDerivWithinAt (run.phi (l - 1))
      (-(run.P.eta (run.Gam l * (t - run.tA l)) * run.Omega (l - 1) t *
        Real.sin (run.vartheta l t) *
            (Real.cos (run.phi l t))⁻¹ * Real.sin (run.phi (l - 1) t)) +
        run.P.eta (run.Gam l * (t - run.tA l)) *
          (Real.sin (run.vartheta l t) * ∑ i ∈ Finset.Icc 1 (l - 2),
            run.Omega i t * Real.sin (run.theta i l t + run.theta i (l - 1) t)) -
        run.P.eta (run.Gam l * (t - run.tA l)) *
          ((1 / 2) * ∑ i ∈ Finset.Icc 1 (l - 2), run.Omega i t * Real.sin (2 * run.theta i l t)) *
            Real.tan (run.phi l t) -
        (1 - run.P.eta (run.Gam l * (t - run.tA l))) *
          ((1 / 2) * ∑ i ∈ Finset.Icc 1 (l - 2),
            run.Omega i t * Real.sin (2 * run.theta i (l - 1) t)) *
            Real.tan (run.phi (l - 1) t))
      (Set.Icc (run.tA l) (run.t1 l)) t
  /-- The newest tilt is the previous tilt plus the angle gap during growth and blend. -/
  phi_top_GB : ∀ l : ℕ, 2 ≤ l → ∀ t ∈ Set.Icc (run.tIn l) (run.t1 l),
    run.phi l t = run.phi (l - 1) t + run.vartheta l t

  /-- Equation of the top pair: `Y' = ampGen (𝒢 / (σ ‖ζ‖), σ ‖ζ‖ sin φ) Y`. -/
  Y_ode : ∀ l : ℕ, 1 ≤ l → ∀ t ∈ Set.Icc (run.tIn l) (run.tB l),
    HasDerivWithinAt (run.Y l)
      ((BoussinesqBlowup.Layer.ampGen (run.G l t / (run.sig (l - 1) * run.zetaAbs l t))
        (run.sig (l - 1) * run.zetaAbs l t * Real.sin (run.phi l t))) (run.Y l t))
      (Set.Icc (run.tIn l) (run.tB l)) t

  /-- `θ_{0,k} = s_* + Σ_{2 ≤ q ≤ k} ϑ_q`. -/
  theta0_sum : ∀ l k : ℕ, 1 ≤ k → k ≤ l → ∀ t ∈ Set.Icc (run.tIn l) (run.tB l),
    run.theta 0 k t = run.P.sStar + ∑ q ∈ Finset.Icc 2 k, run.vartheta q t
  /-- `θ_{p,k} = Σ_{p < q ≤ k} ϑ_q`. -/
  theta_sum : ∀ l p k : ℕ, 1 ≤ p → p < k → k ≤ l → ∀ t ∈ Set.Icc (run.tIn l) (run.tB l),
    run.theta p k t = ∑ q ∈ Finset.Icc (p + 1) k, run.vartheta q t
  /-- `A_q = N_q ‖ζ_q‖ P_q`. -/
  A_eq : ∀ l q : ℕ, 1 ≤ q → q + 1 ≤ l → ∀ t ∈ Set.Icc (run.tIn l) (run.tB l),
    run.Aamp q t = run.Nsch q * run.zetaAbs q t * run.Pamp q t
  /-- `𝒢_q = A_0 sin θ_{0,q} + Σ_{i < q} A_i sin θ_{i,q}`. -/
  G_eq : ∀ l q : ℕ, 1 ≤ q → q ≤ l → ∀ t ∈ Set.Icc (run.tIn l) (run.tB l),
    run.G q t = run.P.A0 * Real.sin (run.theta 0 q t) +
      ∑ i ∈ Finset.Icc 1 (q - 1), run.Aamp i t * Real.sin (run.theta i q t)
  /-- `ψ = 0` during growth and blend of stage one. -/
  psi_zero_1 : ∀ t ∈ Set.Icc (run.tIn 1) (run.t1 1), run.psi t = 0
  /-- `ψ = θ_{0,l-1} - φ_{l-1}` during growth and blend of stage `l ≥ 2`. -/
  psi_eq_GB : ∀ l : ℕ, 2 ≤ l → ∀ t ∈ Set.Icc (run.tIn l) (run.t1 l),
    run.psi t = run.theta 0 (l - 1) t - run.phi (l - 1) t
  /-- `ψ = θ_{0,l} - φ_l` during the steer. -/
  psi_eq_S : ∀ l : ℕ, 1 ≤ l → ∀ t ∈ Set.Icc (run.t1 l) (run.tB l),
    run.psi t = run.theta 0 l t - run.phi l t

  /-- Bound on the horizontal covector component at the blend end. -/
  zeta1T1_le : ∀ l : ℕ, 2 ≤ l → |run.zeta1T1 l| ≤ run.W.zetaHi * (run.W.Cvth + run.eps) * run.s l
  /-- Range of the kick strengths for `l ≥ 2`. -/
  lam_le : ∀ l : ℕ, 2 ≤ l → 0 ≤ run.lam l ∧
    run.lam l * run.zetaAbs l (run.t1 l) ≤
      run.P.cLam * run.W.zetaHi * steerWeight run.P.cLam run.P.sStar run.varpi l
  /-- Range of the first kick strength. -/
  lam_one_le : 0 ≤ run.lam 1 ∧ run.lam 1 ≤ run.P.Lambda1 * run.P.sStar
  /-- `z_+ ≤ 1/2`. -/
  zPlus_le_half : run.P.zPlus ≤ 1 / 2
  /-- Size of the first stage's steer term. -/
  Z1_size : ∀ t ∈ Set.Icc (run.t1 1) (run.tB 1),
    |Real.sin run.P.sStar * (1 - run.P.eta (run.Gam 1 * (t - run.t1 1))) -
      run.lam 1 * run.P.eta2 (run.X 1 * (t - run.t1 1) - run.L 1)| ≤ run.P.zPlus
  /-- `Γ_k ≤ X_k`. -/
  Gam_le_X : ∀ k : ℕ, 1 ≤ k → run.Gam k ≤ run.X k

  /-- `s_k σ_{k-1} ≤ (1 + 2ε) Γ_k` for `k ≥ 2`. -/
  s_sig_le_Gam : ∀ k : ℕ, 2 ≤ k → run.s k * run.sig (k - 1) ≤ (1 + 2 * run.eps) * run.Gam k
  /-- `σ_p ϖ_l ≤ (1 + 2ε) X_{p+1}` for `1 ≤ p < l`. -/
  sig_steer_le_X : ∀ l p : ℕ, 2 ≤ l → 1 ≤ p → p + 1 ≤ l →
    run.sig p * steerWeight run.P.cLam run.P.sStar run.varpi l ≤ (1 + 2 * run.eps) * run.X (p + 1)
  /-- `σ_i ≤ ε σ_{i+1}`. -/
  sig_le_eps_sig_succ : ∀ i : ℕ, run.sig i ≤ run.eps * run.sig (i + 1)
  /-- `Γ_k ≤ ε Γ_{k+1}`. -/
  Gam_le_eps_Gam_succ : ∀ k : ℕ, 1 ≤ k → run.Gam k ≤ run.eps * run.Gam (k + 1)
  /-- `Σ_{1 ≤ p ≤ m} σ_p ≤ (1 + 2ε) σ_m`. -/
  sig_sum_le : ∀ m : ℕ, ∑ p ∈ Finset.Icc 1 m, run.sig p ≤ (1 + 2 * run.eps) * run.sig m
  /-- `Σ_{p ≤ q-2} σ_p s_{p+1} ≤ (1 + 2ε) s_{q-1} σ_{q-2}` for `q ≥ 3`. -/
  sig_s_sum_le : ∀ q : ℕ, 3 ≤ q →
    ∑ p ∈ Finset.Icc 1 (q - 2), run.sig p * run.s (p + 1) ≤
        (1 + 2 * run.eps) * (run.s (q - 1) * run.sig (q - 2))
  /-- `Σ_{p ≤ q-2} s_{p+1} σ_p² ≤ (1 + 2ε) s_{q-1} σ_{q-2}²` for `q ≥ 3`. -/
  s_sig_sq_sum_le : ∀ q : ℕ, 3 ≤ q →
    ∑ p ∈ Finset.Icc 1 (q - 2), run.s (p + 1) * run.sig p ^ 2 ≤
      (1 + 2 * run.eps) * (run.s (q - 1) * run.sig (q - 2) ^ 2)
  /-- `Γ_k ≤ ε X_k` for `k ≥ 2`. -/
  Gam_le_eps_X : ∀ k : ℕ, 2 ≤ k → run.Gam k ≤ run.eps * run.X k
  /-- `ε ≤ 1`. -/
  eps_le_one : run.eps ≤ 1
  /-- `ε g^8 ≤ 1` for the letter gauge `g`. -/
  eps_gauge : run.eps * letterGauge run.W run.A run.P ^ 8 ≤ 1
  /-- The clock quotients from `p` sum to at most `1 + 2ε`. -/
  kap_sum_le : ∀ p m : ℕ,
    ∑ j ∈ Finset.range (m + 1), (if p + 1 ≤ j then clockQuot run.sig p j else 0) ≤ 1 + 2 * run.eps
  /-- `Σ_{k < j ≤ m} s_j ≤ ε s_k`. -/
  s_tail_le : ∀ k m : ℕ, 1 ≤ k → ∑ j ∈ Finset.Icc (k + 1) m, run.s j ≤ run.eps * run.s k
  /-- `Σ_{1 ≤ p ≤ q-2} σ_p ≤ ε σ_{q-1}` for `q ≥ 2`. -/
  sig_sum_prev_le : ∀ q : ℕ, 2 ≤ q → ∑ p ∈ Finset.Icc 1 (q - 2), run.sig p ≤
        run.eps * run.sig (q - 1)
  /-- The weights `ŝ` sum to at most `(1 + 4ε) s_{p+1}`. -/
  sHat_sum_le : ∀ p k l : ℕ, p < k →
    ∑ j ∈ Finset.range (l + 1), (if p + 1 ≤ j then sHat run.s run.sig k j else 0) ≤
        (1 + 4 * run.eps) * run.s (p + 1)
  /-- `Σ_{p ≤ q-2} s_{p+1} σ_p² ≤ ε σ_{q-1} Γ_q` for `q ≥ 2`. -/
  s_sig_sq_sum_le_Gam : ∀ q : ℕ, 2 ≤ q →
    ∑ p ∈ Finset.Icc 1 (q - 2), run.s (p + 1) * run.sig p ^ 2 ≤
        run.eps * (run.sig (q - 1) * run.Gam q)
  /-- `s_k ≤ ε` for `k ≥ 2`. -/
  s_le_eps : ∀ k : ℕ, 2 ≤ k → run.s k ≤ run.eps
  /-- `s_k ≤ ε ϖ_k` for `k ≥ 2`. -/
  s_le_eps_steer : ∀ k : ℕ, 2 ≤ k →
        run.s k ≤ run.eps * steerWeight run.P.cLam run.P.sStar run.varpi k
  /-- `ϖ_k ≤ ε` for `k ≥ 2`. -/
  varpi_le_eps : ∀ k : ℕ, 2 ≤ k → run.varpi k ≤ run.eps
  /-- The steer weights are at most `ε` for `k ≥ 2`. -/
  steer_le_eps : ∀ k : ℕ, 2 ≤ k → steerWeight run.P.cLam run.P.sStar run.varpi k ≤ run.eps
  /-- `s_{l-1} σ_{l-2} ≤ ε Γ_l` for `l ≥ 3`. -/
  frak_s_le : ∀ l : ℕ, 3 ≤ l → run.s (l - 1) * run.sig (l - 2) ≤ run.eps * run.Gam l
  /-- `X_k ≤ ε X_{k+1}`. -/
  X_le_eps_X_succ : ∀ k : ℕ, 1 ≤ k → run.X k ≤ run.eps * run.X (k + 1)
  /-- `s_* > 0`. -/
  sStar_pos : 0 < run.P.sStar
  /-- `s_* ≤ 1`. -/
  sStar_le_one : run.P.sStar ≤ 1
  /-- `σ_p / σ_{j-1} ≤ ε ϖ_j` for `p + 2 ≤ j`. -/
  clockQuot_le_eps_steer : ∀ p j : ℕ, 2 ≤ j → p + 2 ≤ j →
    clockQuot run.sig p j ≤ run.eps * steerWeight run.P.cLam run.P.sStar run.varpi j

  /-- Smallness of the summed `E2` amplitudes. -/
  ampE2_sum_small : ∀ l q : ℕ, 2 ≤ q → q ≤ l →
    2 * ∑ j ∈ Finset.range (l + 1),
      (if q ≤ j then run.Gam q / run.X j * clockQuot run.sig (q - 1) j else 0) ≤ 1

namespace MasterRun

/-- Each stage window is nondegenerate. -/
theorem tIn_lt_tB (run : MasterRun) (H : run.Facts) {l : ℕ} (hl : 1 ≤ l) : run.tIn l < run.tB l :=
  ((H.tIn_lt_tA l hl).trans (H.tA_lt_t1 l hl)).trans (H.t1_lt_tB l hl)

/-- Row `r` of Proposition 4.11 for the run, at every stage `l ≥ 1`. -/
@[expose] def Row (run : MasterRun) (r : RowName) (C : CSeq) (n : ℕ) : Prop :=
  ∀ l : ℕ, 1 ≤ l →
    match r with
    | .E1 => RowE1 run.W C n l (run.tIn l) (run.tB l) run.X run.sig run.s run.vartheta
    | .E2rho => RowE2rho run.W C n l (run.tIn l) (run.tB l) run.X run.sig run.Gam run.rho
    | .E2zeta => RowE2zeta run.W C n l (run.tIn l) (run.tB l) run.X run.sig run.Gam run.zetaAbs
    | .E3 => RowE3 run.eps C n l (run.tIn l) (run.tB l) run.X run.sig run.tB run.Pamp
    | .E4 => RowE4 run.W C n l (run.tIn l) (run.tB l) run.X run.sig run.Omega
    | .E5 =>
        RowE5 run.W run.P run.eps C n l run.tIn run.tA run.t1 run.tB run.X run.s run.varpi run.phi
    | .E6 => RowE6 run.W C n l (run.tIn l) (run.tB l) run.X run.Pamp run.Y
    | .E7theta =>
        RowE7theta run.W run.P run.eps C n l (run.tIn l) (run.tB l) run.X run.sig run.s run.theta
    | .E7A => RowE7A run.W run.eps C n l (run.tIn l) (run.tB l) run.X run.sig run.Gam run.Aamp
    | .E7G => RowE7G run.W run.eps C n l (run.tIn l) (run.tB l) run.X run.sig run.Gam run.G
    | .E7psi => RowE7psi run.P C n l (run.tIn l) (run.tB l) run.X run.varpi run.psi

/-- Clock quotients are nonnegative. -/
theorem clockQuot_nonneg (run : MasterRun) (H : run.Facts) (p j : ℕ) : 0 ≤ clockQuot run.sig p j :=
  div_nonneg (H.sig_pos p).le (H.sig_pos _).le

/-- Clock quotients with the diagonal set to `1` are nonnegative. -/
theorem clockQuotPlus_nonneg (run : MasterRun) (H : run.Facts) (p j : ℕ) :
    0 ≤ clockQuotPlus run.sig p j := by
  unfold clockQuotPlus; split_ifs
  · exact zero_le_one
  · exact run.clockQuot_nonneg H p j

/-- The weights `ŝ` are nonnegative. -/
theorem sHat_nonneg (run : MasterRun) (H : run.Facts) (k j : ℕ) : 0 ≤ sHat run.s run.sig k j :=
  mul_nonneg (H.s_nonneg _) (run.clockQuot_nonneg H _ _)

/-- The steer weights are nonnegative. -/
theorem steerWeight_nonneg (run : MasterRun) (H : run.Facts) (j : ℕ) :
    0 ≤ steerWeight run.P.cLam run.P.sStar run.varpi j :=
  H.varpi_nonneg j

/-- The units `σ_{q-1} Γ_q` are nonnegative. -/
theorem unitU_nonneg (run : MasterRun) (H : run.Facts) (q : ℕ) : 0 ≤ unitU run.sig run.Gam q :=
  mul_nonneg (H.sig_pos _).le (H.Gam_nonneg q)

/-- Ladder sums of the run's clocks with nonnegative amplitudes are nonnegative. -/
private theorem ladderSum_nonneg_of (run : MasterRun) (H : run.Facts) {a : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j) (l k : ℕ) :
    0 ≤ ladderSum run.X a l k :=
  Ladders.ladderSum_nonneg (fun j _ ↦ (H.X_pos j).le) (fun j _ ↦ ha j) k

/-- `C♯_θ ≥ 0`. -/
theorem cSharpTheta_nonneg (run : MasterRun) (H : run.Facts) : 0 ≤
    TimeRegularity.cSharpTheta run.W :=
  zero_le_one.trans H.hW.Cvth_gt.le

/-- `C♯_A ≥ 0`. -/
theorem cSharpA_nonneg (run : MasterRun) (H : run.Facts) : 0 ≤ TimeRegularity.cSharpA run.W := by
  have := H.hW.zetaHi_gt; unfold TimeRegularity.cSharpA; linarith

/-- `C♯_G ≥ 0`. -/
theorem cSharpG_nonneg (run : MasterRun) (H : run.Facts) : 0 ≤ TimeRegularity.cSharpG
    run.W run.eps :=
  mul_nonneg (add_nonneg zero_le_one H.eps_nonneg) (zero_le_one.trans H.hW.Cvth_gt.le)

/-- `C♯_θ ≥ 1`. -/
theorem Facts.one_le_cSharpTheta {run : MasterRun} (H : run.Facts) :
    1 ≤ TimeRegularity.cSharpTheta run.W :=
  H.hW.Cvth_gt.le

/-- `C♯_A ≥ 1`. -/
theorem Facts.one_le_cSharpA {run : MasterRun} (H : run.Facts) : 1 ≤
    TimeRegularity.cSharpA run.W := by
  have := H.hW.zetaHi_gt; unfold TimeRegularity.cSharpA; linarith

/-- `C♯_G ≥ 1`. -/
theorem Facts.one_le_cSharpG {run : MasterRun} (H : run.Facts) :
    1 ≤ TimeRegularity.cSharpG run.W run.eps := by
  unfold TimeRegularity.cSharpG
  have h1 := H.hW.Cvth_gt; have h0 := H.eps_nonneg; nlinarith

/-- The gradient scales increase: `σ_{p-1} ≤ σ_p` for `p ≥ 1`. -/
theorem Facts.sig_pred_le {run : MasterRun} (H : run.Facts) {p : ℕ} (hp : 1 ≤ p) :
    run.sig (p - 1) ≤ run.sig p := by
  have h := H.sig_le_eps_sig_succ (p - 1)
  rw [Nat.sub_add_cancel hp] at h
  exact h.trans ((mul_le_mul_of_nonneg_right H.eps_le_one (H.sig_pos p).le).trans_eq (one_mul _))

/-- `if c then x else 0` is nonnegative for `x ≥ 0`. -/
theorem ite_nonneg {c : Prop} [Decidable c] {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (if c then x else 0) := by
  positivity

/-- The rows of a run as a row system, monotone in the constants. -/
@[expose] def rowSystem (run : MasterRun) (H : run.Facts) : RowSystem where
  Row := run.Row
  mono := by
    intro r C C' n hC h l hl
    have h := h l hl
    have hL : ∀ {a : ℕ → ℝ}, (∀ j, 0 ≤ a j) → ∀ k, 0 ≤ ladderSum run.X a l k :=
      fun ha k ↦ run.ladderSum_nonneg_of H ha l k
    cases r with
    | E1 =>
      intro q hq hql
      exact (h q hq hql).mono_const hC
        (hL fun j ↦ ite_nonneg (mul_nonneg (H.s_nonneg q) (run.clockQuot_nonneg H _ _)))
    | E2rho =>
      intro q hq hql
      exact (h q hq hql).mono_const hC (hL fun j ↦ ite_nonneg
        (mul_nonneg (div_nonneg (H.Gam_nonneg q) (H.X_pos j).le) (run.clockQuot_nonneg H _ _)))
    | E2zeta =>
      intro q hq hql
      obtain ⟨h1, h2⟩ := h q hq hql
      have ha : ∀ j : ℕ, (0 : ℝ) ≤
          (if q ≤ j then run.Gam q / run.X j * clockQuot run.sig (q - 1) j else 0) :=
        fun j ↦ ite_nonneg
          (mul_nonneg (div_nonneg (H.Gam_nonneg q) (H.X_pos j).le) (run.clockQuot_nonneg H _ _))
      exact ⟨h1.mono_const hC (hL ha), h2.mono_const hC (hL ha)⟩
    | E3 =>
      intro q hq hql
      refine (h q hq hql).mono_const hC (hL fun j ↦ ite_nonneg ?_)
      exact mul_nonneg (mul_nonneg
          (mul_nonneg (add_nonneg zero_le_one (mul_nonneg zero_le_two H.eps_nonneg))
            (H.P_end_nonneg q hq))
        (div_nonneg (H.sig_pos _).le (H.sig_pos _).le)) (run.clockQuotPlus_nonneg H _ _)
    | E4 =>
      intro p hp hpl
      exact (h p hp hpl).mono_const hC
        (hL fun j ↦ ite_nonneg (mul_nonneg (H.sig_pos p).le (run.clockQuot_nonneg H _ _)))
    | E5 =>
      obtain ⟨hG, hB12, hB3, hS2, hS1⟩ := h
      have hz : ∀ k, 0 ≤ ladderSum run.X (fun _ ↦ (0 : ℝ)) l k := hL fun _ ↦ le_rfl
      refine ⟨hG.mono_const hC hz, fun h2 ↦ (hB12 h2).mono_const hC hz,
        fun h3 ↦ (hB3 h3).mono_const hC (hL fun j ↦ ite_nonneg (H.s_nonneg l)),
        fun h2 ↦ (hS2 h2).mono_const hC (hL fun j ↦ ite_nonneg (run.steerWeight_nonneg H l)),
        fun h1 ↦ (hS1 h1).mono_const hC (hL fun j ↦ ite_nonneg H.sStar_nonneg)⟩
    | E6 =>
      obtain ⟨hsm, hsz, hd⟩ := h
      refine ⟨hsm, hsz, fun k hk hkn ↦ ?_⟩
      obtain ⟨Pc, hPs, hPc⟩ := hd k hk hkn
      exact ⟨Pc, hPs, fun t ht ↦ ⟨(hPc t ht).1.trans
        (mul_le_mul_of_nonneg_right (hC k hk hkn) (pow_nonneg (H.X_pos l).le k)), (hPc t ht).2⟩⟩
    | E7theta =>
      intro p k hpk hkl
      exact (h p k hpk hkl).mono_const hC
        (hL fun j ↦ ite_nonneg (mul_nonneg (run.cSharpTheta_nonneg H) (run.sHat_nonneg H _ _)))
    | E7A =>
      intro q hq hql
      refine (h q hq hql).mono_const hC (hL fun j ↦ ite_nonneg ?_)
      refine mul_nonneg (mul_nonneg (run.cSharpA_nonneg H) (sq_nonneg _))
          (add_nonneg (ite_nonneg ?_) ?_)
      · exact mul_nonneg (div_nonneg (H.Gam_nonneg q) (H.X_pos j).le) (run.clockQuot_nonneg H _ _)
      · exact mul_nonneg (div_nonneg (H.sig_pos _).le (H.sig_pos _).le)
            (run.clockQuotPlus_nonneg H _ _)
    | E7G =>
      intro q hq hql
      obtain ⟨e, he0, he1, he2, he3, he4, hm⟩ := h q hq hql
      exact ⟨e, he0, he1, he2, he3, he4,
        hm.mono_const hC (hL fun j ↦ mul_nonneg (run.unitU_nonneg H q) (he0 j))⟩
    | E7psi =>
      exact h.mono_const hC (hL fun j ↦ ite_nonneg (run.steerWeight_nonneg H j))

/-- The master induction for a run: with step leaves for all constant sequences and the rows at
order zero, all rows hold at every order for the master constants. -/
theorem master (run : MasterRun) (H : run.Facts) (Phi : RowName → ℕ → (ℕ → ℝ) → ℝ)
    (hPhi : ∀ r, IndexLocal (Phi r))
    (L : ∀ (C : CSeq) (n : ℕ), StepLeaves (run.rowSystem H) Phi C n)
    (h0 : RowsHold (run.rowSystem H) (AffineCore.master Phi) 0) :
    ∀ n, RowsHold (run.rowSystem H) (AffineCore.master Phi) n :=
  master_all_of_uniform_leaves (run.rowSystem H) hPhi L h0

end MasterRun

end AffineCore

end
