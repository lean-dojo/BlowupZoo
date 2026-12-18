/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit

public import EulerBlowup.Layer.TimeRates.JointSmooth
public import BoussinesqBlowup.Layer.TimeRates.NodesB.ModelVelocity
public import BoussinesqBlowup.Layer.TimeRates.Pieces.Fields

/-!
# Time rows of the phase factors and the real packets

Time rows of the phase of a ring recipe and of a realized vorticity presentation
(`timeRows_phaseFactors_ring`, `timeRows_realPacket_ring`). The phase gradient splits at the node
into its constant part `ξ_N`, with only order-0 node rows, and a rest with node rows
(`nodeRows_dX_recipe_split_ring`, `nodeRows_dX_node_split_ring`), and `1 / (N² |∇(l X)|²)` has node
time rows relative to its node value (`nodeRows_gradSqInv_recipe_split_ring`). We also define
`vMpresSub`, the model velocity presentation minus its leading part.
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

/-- Time rows of the phase of a ring recipe: the planar `Layer.PhaseTimeRows` on the ball of radius
`2 γ* ℓ` with rates `c (1 + |MX|)`, `P` and `rowG c (j + 1) (L + P²)`. -/
theorem timeRows_phaseFactors_ring (g : RingGeom) (β Cg : ℝ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L →
      ∀ (MX : ℝ), (∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX) → 1 ≤ L →
      Layer.PhaseTimeRows (Icc B.tIn B.τ) R.X (2 * (p.gammaStar * p.ell)) (j + 1)
        (c * (1 + |MX|)) K.P
        (Layer.rowG c (j + 1) * (L + K.P ^ 2)) := by
  obtain ⟨c, hc1, Nthr, hXN⟩ := timeRows_X_node_ring g β Cg
  refine ⟨c, hc1, Nthr, ?_⟩
  intro p hpβ hNp κ B R K Nprev hRH hA j L hBT MX hMX hL1
  have hG := hRH.gauge
  obtain ⟨hCoef, -⟩ := hXN p hpβ hNp R K Nprev hRH hA j L hBT MX hMX
  obtain ⟨hXs, hrows⟩ := hCoef
  have hP1 : 1 ≤ K.P := K.P_one
  have hP0 : 0 ≤ K.P := zero_le_one.trans hP1
  have hMX1 : 1 ≤ 1 + |MX| := by have := abs_nonneg MX; linarith
  have hMXle : MX ≤ 1 + |MX| := by have := le_abs_self MX; linarith
  have hS4.rowG1 : 1 ≤ Layer.rowG c (j + 1) := one_le_pow₀ hc1
  refine ⟨hXs, by nlinarith, hP1, by nlinarith, ?_⟩
  intro n hn1 hnj t ht w y hy
  have hy' : y ∈ Metric.ball (0 : R2) (2 * p.gammaStar * p.ell) := by rw [mul_assoc]; exact hy
  have hnn : 0 ≤ Layer.rowG c n * (L + K.P ^ 2) ^ n * K.P ^ (w.length - 1) * MX := by
    have hMX0 : 0 ≤ MX := le_trans (norm_nonneg _) (hMX t ht)
    have : 0 ≤ Layer.rowG c n := pow_nonneg (zero_le_one.trans hc1) _
    positivity
  have hb := BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn hnn
      (hrows n hnj w.length t ht) w le_rfl y hy'
  refine hb.trans ?_
  have hG : Layer.rowG c n * (L + K.P ^ 2) ^ n ≤ (Layer.rowG c (j + 1) * (L + K.P ^ 2)) ^ n := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold Layer.rowG
    rw [← pow_mul]
    refine pow_le_pow_right₀ hc1 ?_
    have h1 : n + 2 ≤ j + 1 + 2 := by omega
    calc (n + 2) ^ 2 ≤ (j + 1 + 2) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (j + 1 + 2) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (j + 1 + 2) ^ 2 * n := Nat.mul_le_mul_left _ hn1
  have hMX0 : 0 ≤ MX := le_trans (norm_nonneg _) (hMX t ht)
  have hpow0 : 0 ≤ K.P ^ (w.length - 1) := pow_nonneg hP0 _
  calc Layer.rowG c n * (L + K.P ^ 2) ^ n * K.P ^ (w.length - 1) * MX
      = (Layer.rowG c n * (L + K.P ^ 2) ^ n) * K.P ^ (w.length - 1) * MX := by ring
    _ ≤ (Layer.rowG c (j + 1) * (L + K.P ^ 2)) ^ n * K.P ^ (w.length - 1) * (1 + |MX|) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hG hpow0) hMXle hMX0 (by positivity)
    _ = 1 * (1 + |MX|) * K.P ^ (w.length - 1) *
        (Layer.rowG c (j + 1) * (L + K.P ^ 2)) ^ n := by ring
    _ ≤ c * (1 + |MX|) * K.P ^ (w.length - 1) * (Layer.rowG c (j + 1) * (L + K.P ^ 2)) ^ n := by
        gcongr

/-- `C₀ Lg ^ C₀ ≤ max C₀ 1 Lg ^ max C₀ 1` for `Lg ≥ 1`. -/
theorem trow_G3_s_cyl_1_aux_cmax (C₀ Lg : ℝ) (hL : 1 ≤ Lg) :
    C₀ * Lg ^ C₀ ≤ max C₀ 1 * Lg ^ (max C₀ 1) := by
  have hL0 : 0 < Lg := by linarith
  rcases le_or_gt C₀ 0 with h | _
  · have h1 : C₀ * Lg ^ C₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (Real.rpow_nonneg hL0.le _)
    have h2 : 0 ≤ max C₀ 1 * Lg ^ (max C₀ 1) :=
      mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (Real.rpow_nonneg hL0.le _)
    linarith
  · exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _))
      (Real.rpow_nonneg hL0.le _) (le_trans zero_le_one (le_max_right _ _))

/-- Time rows of a realized vorticity presentation: its `j'`-th time derivatives have `C^k` norm at
most `C (L + 1) (N (L + 1)(MX + 1)) ^ k` times a convolution of the envelope time rows `aω` with
powers of `N ^ (1 - 2β) (L + 1) γ* (MX + 1)(L + P²)`. -/
theorem timeRows_realPacket_ring (g : RingGeom) (β Cg : ℝ) :
    ∃ C : ℕ → ℝ, (∀ n, 1 ≤ C n) ∧ (∀ n n', n ≤ n' → C n ≤ C n') ∧ ∃ Nthr : ℝ,
      ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L →
      ∀ (MX : ℝ), (∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX) →
      ∀ (P : Layer.Pres2) (kmax : ℕ) (Λ : ℝ) (aθ aω : ℕ → ℝ → ℝ), 1 ≤ Λ → Λ ≤ p.N →
      (∀ i t, 0 ≤ aθ i t) → (∀ i t, 0 ≤ aω i t) →
      (∀ (l : ℕ) (q : Fin 2), Layer.EnvSmooth (Icc B.tIn B.τ) (P.th.g l q) ∧
        Layer.EnvSmooth (Icc B.tIn B.τ) (P.om.g l q)) →
      (∀ i ≤ jt + 1, ∀ m ≤ kmax, ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
        (l ≤ P.th.L → Analysis.cnorm m (fun x ↦
          iteratedDerivWithin i (fun s ↦ P.th.g l q s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (aθ i t * Λ ^ m)) ∧
        (l ≤ P.om.L → Analysis.cnorm m (fun x ↦
          iteratedDerivWithin i (fun s ↦ P.om.g l q s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (aω i t * Λ ^ m))) →
      (∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc B.tIn B.τ,
        tsupport (P.th.g l q t) ⊆ Metric.ball 0 (p.gammaStar * p.ell) ∧
          tsupport (P.om.g l q t) ⊆ Metric.ball 0 (p.gammaStar * p.ell)) →
      ∀ j' ≤ jt + 1, ∀ k ≤ kmax, ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
          Layer.Pres2.realTh R.X p.N P s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (C (j' + k) * ((P.th.L : ℝ) + 1) *
            (p.N * ((P.th.L : ℝ) + 1) * (MX + 1)) ^ k *
            ∑ a ∈ Finset.range (j' + 1),
              (p.N ^ (1 - 2 * p.β) * ((P.th.L : ℝ) + 1) * p.gammaStar * (MX + 1) * (L + K.P ^ 2)) ^
                a * aθ (j' - a) t) ∧
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
          Layer.Pres2.realOm R.X p.N P s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (C (j' + k) * ((P.om.L : ℝ) + 1) *
            (p.N * ((P.om.L : ℝ) + 1) * (MX + 1)) ^ k *
            ∑ a ∈ Finset.range (j' + 1),
              (p.N ^ (1 - 2 * p.β) * ((P.om.L : ℝ) + 1) * p.gammaStar * (MX + 1) * (L + K.P ^ 2)) ^
                a * aω (j' - a) t) := by
  obtain ⟨c, hc1, Nthr, hXN⟩ := timeRows_X_node_ring g β Cg
  obtain ⟨N₀, hN₀⟩ := Layer.polylog_absorb 1 Cg 1 one_pos
  have hrG1 : ∀ n, 1 ≤ Layer.rowG c n := fun n ↦ one_le_pow₀ hc1
  have hrGm : ∀ n n', n ≤ n' → Layer.rowG c n ≤ Layer.rowG c n' := fun n n' h ↦
    pow_le_pow_right₀ hc1 (Nat.pow_le_pow_left (by omega) 2)
  obtain ⟨hK1, -, hKle⟩ := Layer.timeRows_realPacket_aux_K (Layer.rowG c) hrG1 hrGm
  have hK0 : ∀ n : ℕ, (0 : ℝ) ≤ (2 ^ n * Layer.rowG c n) ^ n := fun n ↦ zero_le_one.trans (hK1 n)
  refine ⟨fun n ↦ 2 * 4 ^ n * (2 ^ n * Layer.rowG c n) ^ n, fun n ↦
      ?_, fun n n' h ↦ ?_, max Nthr N₀, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))) (hK1 n)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by norm_num))
        (hKle n n' h) (hK0 n)
      (by positivity)
  intro p hpβ hpN κ B R K Nprev hRH hA j L hBT MX hMX P kmax Λ aθ aω hΛ1 hΛN hAθ0 hAω0 hPs hPr hsupp
      j' hj' k hk t ht
  have hG := hRH.gauge
  obtain ⟨hcoef, hnode⟩ := hXN p hpβ ((le_max_left _ _).trans hpN) R K Nprev hRH hA j L hBT MX hMX
  have hab : B.tIn < B.τ := hRH.wf.tIn_lt
  have hN1 : 1 ≤ p.N := by have := Real.add_one_le_exp (1 : ℝ); linarith [hG.N_ge]
  have hN0 : 0 < p.N := by linarith
  have hpsi := hG.psi0_pos
  have hγ1 : 1 ≤ p.gammaStar := by
    change (1 : ℝ) ≤ 10 / p.psi0
    rw [le_div_iff₀ hpsi]; linarith [hG.psi0_le]
  have hℓ0 : 0 < p.ell := Real.rpow_pos_of_pos hN0 _
  have hNℓ : p.N * p.ell = p.N ^ (1 - 2 * p.β) := by
    change p.N * p.N ^ (-(2 * p.β)) = _
    rw [show (1 : ℝ) - 2 * p.β = 1 + -(2 * p.β) by ring, Real.rpow_add hN0, Real.rpow_one]
  have he1 : 1 ≤ p.N ^ (1 - 2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_le])
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hPN : K.P ≤ p.N := by
    have h := hN₀ p.N ((le_max_right _ _).trans hpN)
    rw [one_mul, Real.rpow_one] at h
    exact hG.P.trans h
  have hL1 : 1 ≤ L + K.P ^ 2 := le_add_of_le_of_nonneg (K.P_one.trans hBT.planar.P_le) (sq_nonneg _)
  have hMX0 : 0 ≤ MX := (norm_nonneg _).trans (hMX B.tIn ⟨le_rfl, hab.le⟩)
  have hSb1 : ∀ Lp : ℕ, (1 : ℝ) ≤ p.N * ((Lp : ℝ) + 1) * (MX + 1) := fun Lp ↦
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hN1 (by linarith [Nat.cast_nonneg (α := ℝ) Lp]))
      (by linarith)
  have hΛS : ∀ Lp : ℕ, Λ ≤ p.N * ((Lp : ℝ) + 1) * (MX + 1) := fun Lp ↦
    calc Λ ≤ p.N := hΛN
      _ ≤ p.N * ((Lp : ℝ) + 1) :=
        le_mul_of_one_le_right hN0.le (by linarith [Nat.cast_nonneg (α := ℝ) Lp])
      _ ≤ p.N * ((Lp : ℝ) + 1) * (MX + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
  have hTb0 : ∀ Lp : ℕ, (0 : ℝ) ≤ p.N ^ (1 - 2 * p.β) * ((Lp : ℝ) + 1) * p.gammaStar * (MX + 1) *
      (L + K.P ^ 2) := by
    intro Lp
    have := zero_le_one.trans hL1
    positivity
  have hbud := fun Lp : ℕ ↦
      Layer.timeRows_realPacket_aux_budget R.X c (L + K.P ^ 2) MX p.N p.gammaStar p.ell
    (p.N ^ (1 - 2 * p.β)) K.P (j + 1) hc1 hL1 hMX0 hN1 hγ1 hℓ0 he1 hNℓ hP0 hPN (fun a ha k' s hs ↦
      hcoef.2 a ha k' s hs)
    (fun a ha s hs y hy ↦ (hnode a ha s hs).2.2 y hy) Lp
  have hth := Layer.timeRows_realPacket_aux_slot hab (p.gammaStar * p.ell) R.X hcoef.1 p.N _ _
      (hTb0 P.th.L)
    (Layer.rowG c) hrG1 hrGm (j + 1) kmax Λ hΛ1 (hΛS P.th.L) P.th aθ hAθ0 (fun l q ↦ (hPs l q).1)
    (fun i hi m hm s hs l hl q ↦ (hPr i hi m hm s hs l q).1 hl) (fun l q s hs ↦ (hsupp l q s hs).1)
    (fun l hl s hs ↦ (hbud P.th.L l hl s hs).1) (fun l hl s hs ↦ (hbud P.th.L l hl s hs).2)
      j' hj' k hk t ht
  have hom := Layer.timeRows_realPacket_aux_slot hab (p.gammaStar * p.ell) R.X hcoef.1 p.N _ _
      (hTb0 P.om.L)
    (Layer.rowG c) hrG1 hrGm (j + 1) kmax Λ hΛ1 (hΛS P.om.L) P.om aω hAω0 (fun l q ↦ (hPs l q).2)
    (fun i hi m hm s hs l hl q ↦ (hPr i hi m hm s hs l q).2 hl) (fun l q s hs ↦ (hsupp l q s hs).2)
    (fun l hl s hs ↦ (hbud P.om.L l hl s hs).1) (fun l hl s hs ↦ (hbud P.om.L l hl s hs).2)
      j' hj' k hk t ht
  constructor
  · refine le_trans hth.1 (le_of_eq ?_)
    congr 1
  · refine le_trans hom.2 (le_of_eq ?_)
    congr 1

/-- After `t₁` the normalised wave vector is smooth with time derivatives at most
`rowG 9 j' L ^ j' |ξ_N|`. -/
private theorem nodeRows_dX_recipe_split_ring_s_unq_4_aux_xi {g : RingGeom}
    (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ) (hRH : RecipeHyp p R K Nprev Cg)
    (i : ℕ) (L : ℝ) (hBT : BgTimeDataRing κ p B K i L) (t₁ : ℝ) (ht₁' : B.tIn ≤ t₁)
    (ht₁τ : t₁ < B.τ) :
    ContDiffOn ℝ ∞ (fun s ↦ R.xiN s) (Icc t₁ B.τ) ∧
    ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
      ‖iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc t₁ B.τ) t‖ ≤
        Layer.rowG 9 j' * L ^ j' * ‖R.xiN t‖ := by
  obtain ⟨𝓛, h𝓛, h𝓛n⟩ := Layer.timeRows_xi_aux_adj
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hU := uniqueDiffOn_Icc ht₁τ
  have hL1 : 1 ≤ L := K.P_one.trans hBT.planar.P_le
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hUera := uniqueDiffOn_Icc hRH.wf.tIn_lt
  have hM : 1 ≤ p.M := by
    change 1 ≤ Nat.ceil (1 / p.β ^ 2)
    exact Nat.one_le_iff_ne_zero.2
        (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by have := p.β_pos; positivity)))
  set A : ℝ → (R2 →L[ℝ] R2) := fun s ↦ -(𝓛 (B.D s)) with hAdef
  have hξode : ∀ s ∈ Icc t₁ B.τ,
      HasDerivWithinAt (fun s ↦ R.xiN s) (A s (R.xiN s)) (Icc t₁ B.τ) s := by
    intro s hs
    have h := (hasDerivWithinAt_xiN B hRH.wf p.M hM R.Xt R.phase s (hera hs)).mono hera
    have hval : -(ContinuousLinearMap.adjoint (B.D s) (Layer.xiN R.Xt s)) = A s (R.xiN s) := by
      rw [hAdef]; simp only [neg_apply, h𝓛]; rfl
    rw [← hval]; exact h
  have hAC : ContDiffOn ℝ ∞ A (Icc t₁ B.τ) :=
    (𝓛.contDiff.comp_contDiffOn (hBT.planar.smoothD.mono hera)).neg
  have hαA : ∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ, ‖iteratedDerivWithin a A (Icc t₁ B.τ) s‖ ≤
      2 * L ^ (a + 1) := by
    intro a ha s hs
    have hDs : ContDiffOn ℝ ∞ (fun s ↦ B.D s) (Icc t₁ B.τ) := hBT.planar.smoothD.mono hera
    have h1 : iteratedDerivWithin a A (Icc t₁ B.τ) s =
        -(𝓛 (iteratedDerivWithin a (fun s ↦ B.D s) (Icc t₁ B.τ) s)) := by
      rw [hAdef, show (fun s ↦ -(𝓛 (B.D s))) = -(fun s ↦ 𝓛 (B.D s)) from rfl,
          iteratedDerivWithin_neg]
      congr 1
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
        show (fun s ↦ 𝓛 (B.D s)) = 𝓛 ∘ (fun s ↦ B.D s) from rfl,
        ContinuousLinearMap.iteratedFDerivWithin_comp_left 𝓛
          ((hDs s hs).of_le (hle a)) hU hs le_rfl]
      rfl
    rw [h1, norm_neg]
    refine (𝓛.le_opNorm _).trans ?_
    have h2 := hBT.planar.dtD a ha s (hera hs)
    have h3 : ‖iteratedDerivWithin a (fun s ↦ B.D s) (Icc t₁ B.τ) s‖ ≤ L ^ (a + 1) := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_subset hera hU hUera (hBT.planar.smoothD.of_le (hle a)) hs,
        ← iteratedDerivWithin_eq_iteratedFDerivWithin]
      exact h2
    exact mul_le_mul h𝓛n h3 (norm_nonneg _) (by norm_num)
  obtain ⟨hξC, hξrows⟩ := Layer.ode_timeRows ht₁τ (fun s ↦ R.xiN s) A hAC hξode i
      (fun a ↦ 2 * L ^ (a + 1))
    (fun a ↦ by positivity) hαA
  refine ⟨hξC, fun j' hj' t ht ↦ ?_⟩
  have hξgeo := Layer.odeBound_geometric (fun a ↦ 2 * L ^ (a + 1)) ‖R.xiN t‖ 2 L (norm_nonneg _)
      (by norm_num) hL1
    (fun a ↦ ⟨by positivity, le_of_eq rfl⟩) j'
  have hfact := Layer.timeRows_props_aux_fact j'
  calc ‖iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc t₁ B.τ) t‖
      ≤ ‖R.xiN t‖ * (j'.factorial : ℝ) * (3 * (2 + 1) * L) ^ j' := (hξrows j' hj' t ht).trans hξgeo
    _ = ((j'.factorial : ℝ) * 9 ^ j') * L ^ j' * ‖R.xiN t‖ := by rw [mul_pow]; norm_num; ring
    _ ≤ Layer.rowG 9 j' * L ^ j' * ‖R.xiN t‖ := by gcongr

/-- Split node rows of the phase gradient: time rows of the wave vector relative to its size, and
node time rows of `∂_d X` with the factor `|ξ_N| (2 MX P) ^ m`. -/
theorem nodeRows_dX_recipe_split_ring (g : RingGeom) (β Cg : ℝ) :
    ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (MX : ℝ), (∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX) → 1 ≤ MX →
      ContDiffOn ℝ ∞ R.Xt (Icc t₁ B.τ) ∧ ContDiffOn ℝ ∞ (fun s ↦ R.xiN s) (Icc t₁ B.τ) ∧
      (∀ (j' : ℕ), ∀ t ∈ Icc t₁ B.τ,
        iteratedDerivWithin j' R.Xt (Icc t₁ B.τ) t =
          iteratedDerivWithin j' R.Xt (Icc B.tIn B.τ) t) ∧
      (∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc t₁ B.τ) t‖ ≤
          Layer.rowG c j' * L ^ j' * ‖R.xiN t‖) ∧
      ∀ (mt : ℕ) (d : Fin 2), Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (R.X t) x) (i + 1) mt
        (fun j m t ↦ ‖R.xiN t‖ * (2 * MX * K.P) ^ m * (Layer.rowG c j * (L + K.P ^ 2) ^ j)) := by
  obtain ⟨c₁, hc₁, N₁, hT⟩ := timeRows_Xt_split_ring g β Cg
  obtain ⟨c₀, _, N₀, hT0⟩ := timeRows_Xt_ring g β Cg
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = 9 := ⟨9, rfl⟩
  refine ⟨max (max c₁ c₂) 2, le_max_right _ _, max N₁ N₀, ?_⟩
  intro p hpβ hpN κ B R K Nprev hRH hA i L hBT hPL t₁ bbar ht₁ ht₁τ _ MX hMX hMX1
  set c := max (max c₁ c₂) 2
  have hc1c : c₁ ≤ c := (le_max_left _ _).trans (le_max_left _ _)
  have hc2c : c₂ ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have hc2 : (2 : ℝ) ≤ c := le_max_right _ _
  have hN1 : N₁ ≤ p.N := (le_max_left _ _).trans hpN
  have hN0 : N₀ ≤ p.N := (le_max_right _ _).trans hpN
  have hXrows := hT p hpβ hN1 R K Nprev hRH hA i L hBT MX hMX
  obtain ⟨hXsm, -⟩ := hT0 p hpβ hN0 R K Nprev hRH hA i L hBT MX hMX
  have hNp : 0 < Nprev := zero_lt_one.trans_le hRH.gauge.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  obtain ⟨hxiC, hSrows⟩ := nodeRows_dX_recipe_split_ring_s_unq_4_aux_xi p R K Nprev Cg hRH i L
      hBT t₁ ht₁' ht₁τ
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hU := uniqueDiffOn_Icc ht₁τ
  have hUe := uniqueDiffOn_Icc (lt_of_le_of_lt ht₁' ht₁τ)
  have hL1 : 1 ≤ L := K.P_one.trans hPL
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hrow1 : ∀ n, Layer.rowG c₁ n ≤ Layer.rowG c n :=
    fun n ↦ pow_le_pow_left₀ (by linarith) hc1c _
  have hrow2 : ∀ n, Layer.rowG c₂ n ≤ Layer.rowG c n :=
    fun n ↦ pow_le_pow_left₀ (by linarith) hc2c _
  have hXsm' : ContDiffOn ℝ ∞ R.Xt (Icc t₁ B.τ) := hXsm.mono hera
  have hres : ∀ (j' : ℕ), ∀ t ∈ Icc t₁ B.τ,
      iteratedDerivWithin j' R.Xt (Icc t₁ B.τ) t =
        iteratedDerivWithin j' R.Xt (Icc B.tIn B.τ) t := by
    intro j' t ht
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset hera hU hUe (hXsm.of_le (hle j')) ht]
  have hxi : ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
      ‖iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc t₁ B.τ) t‖ ≤
        Layer.rowG c j' * L ^ j' * ‖R.xiN t‖ := by
    intro j' hj' t ht
    have h1 := hSrows j' hj' t ht
    rw [← hc₂] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hrow2 j') (by positivity)) (norm_nonneg _))
  have hstretch : ∀ t ∈ Icc t₁ B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖Analysis.Poly.linVec (R.Xt t)‖ :=
    fun t ht ↦ (hRH.stretch t (hera ht)).1
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hLP : ∀ j' : ℕ, L ^ j' ≤ (L + K.P ^ 2) ^ j' := fun j' ↦
    pow_le_pow_left₀ hL0 (le_add_of_nonneg_right (by positivity)) j'
  have h1 : ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ, ∀ ij : Analysis.Idx p.M,
      (ij.val.1 : ℕ) + (ij.val.2 : ℕ) = 1 →
      |iteratedDerivWithin j' R.Xt (Icc t₁ B.τ) t ij| ≤
          Layer.rowG c j' * (L + K.P ^ 2) ^ j' * ‖Analysis.Poly.linVec (R.Xt t)‖ := by
    intro j' hj' t ht ij hij
    have hXt' : ContDiffWithinAt ℝ (j' : ℕ) R.Xt (Icc t₁ B.τ) t := (hXsm' t ht).of_le (hle j')
    have hproj : iteratedDerivWithin j' (fun s ↦ R.Xt s ij) (Icc t₁ B.τ) t =
        iteratedDerivWithin j' R.Xt (Icc t₁ B.τ) t ij :=
      Layer.timeRows_Xt_aux_clm (ContinuousLinearMap.proj ij : Analysis.Poly p.M →L[ℝ] ℝ) hXt' hU ht
    obtain ⟨k, hk⟩ := Layer.nodeRows_dX_recipe_aux_idx ij hij
    have hξ' : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ R.xiN s) (Icc t₁ B.τ) t :=
      (hxiC t ht).of_le (hle j')
    have hcomp := Layer.timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) k) hξ' hU ht
    have hcomp' : iteratedDerivWithin j' (fun s ↦ R.xiN s k) (Icc t₁ B.τ) t =
        (iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc t₁ B.τ) t) k := hcomp
    have hfun : (fun s ↦ R.Xt s ij) = fun s ↦ R.xiN s k := funext fun s ↦ hk (R.Xt s)
    rw [← hproj, hfun, hcomp', ← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ k).trans ((hxi j' hj' t ht).trans ?_)
    exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hLP j') (by unfold Layer.rowG; positivity)) (norm_nonneg _)
  have hd : ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ, ∀ ij : Analysis.Idx p.M, 2 ≤
      (ij.val.1 : ℕ) + (ij.val.2 : ℕ) →
      |iteratedDerivWithin j' R.Xt (Icc t₁ B.τ) t ij| ≤
        Layer.rowG c j' * (L + K.P ^ 2) ^ j' * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) -
            1) * MX := by
    intro j' hj' t ht ij _
    rw [hres j' t ht]
    refine (hXrows j' hj' t (hera ht) ij).trans ?_
    have h0 : 0 ≤ (L + K.P ^ 2) ^ j' * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) -
        1) * MX := by positivity
    calc Layer.rowG c₁ j' * (L + K.P ^ 2) ^ j' * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) * MX
        = Layer.rowG c₁ j' * ((L + K.P ^ 2) ^ j' * K.P ^
          ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) * MX) := by
          ring
      _ ≤ Layer.rowG c j' * ((L + K.P ^ 2) ^ j' * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) *
          MX) :=
          mul_le_mul_of_nonneg_right (hrow1 j') h0
      _ = _ := by ring
  have h0 : ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ, ∀ ij : Analysis.Idx p.M,
      (ij.val.1 : ℕ) + (ij.val.2 : ℕ) = 0 →
      |iteratedDerivWithin j' R.Xt (Icc t₁ B.τ) t ij| ≤
          Layer.rowG c j' * (L + K.P ^ 2) ^ j' * MX := by
    intro j' hj' t ht ij hij
    rw [hres j' t ht]
    have h := hXrows j' hj' t (hera ht) ij
    rw [hij] at h
    simp only [zero_tsub, pow_zero, mul_one] at h
    refine h.trans ?_
    have h0' : 0 ≤ (L + K.P ^ 2) ^ j' * MX := by positivity
    calc Layer.rowG c₁ j' * (L + K.P ^ 2) ^ j' * MX =
          Layer.rowG c₁ j' * ((L + K.P ^ 2) ^ j' * MX) := by ring
      _ ≤ Layer.rowG c j' * ((L + K.P ^ 2) ^ j' * MX) := mul_le_mul_of_nonneg_right (hrow1 j') h0'
      _ = _ := by ring
  refine ⟨hXsm', hxiC, hres, hxi, fun mt d ↦ ?_⟩
  exact Layer.nodeRows_dX_split ht₁τ hc2 R.Xt hXsm' (by positivity) hP0 hMX1 hstretch h1 hd h0 mt d

/-- Node time rows of `1 / (N² |∇(l X)|²)` relative to its node value `1 / (N² l² |ξ_N|²)`. -/
theorem nodeRows_gradSqInv_recipe_split_ring (g : RingGeom) (β Cg : ℝ) :
    ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (MX : ℝ), (∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX) → 1 ≤ MX →
      (∀ t ∈ Icc t₁ B.τ, Layer.gradSq (R.X t) 0 = ‖R.xiN t‖ ^ 2 ∧ 0 < ‖R.xiN t‖) ∧
      (∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
        Layer.gradSq (R.X t) x ≠ 0) ∧
      ∀ (l : ℕ), 1 ≤ l → ∀ (mt : ℕ),
        Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦
          (p.N ^ 2 * Layer.gradSq (fun y ↦ (l : ℝ) * R.X t y) x)⁻¹) (i + 1) mt
          (fun j m t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹ *
            (432 * c ^ 18 * 4 ^ mt * (2 * MX * K.P)) ^ m *
            (Layer.rowG c j * (18 * c ^ 12 * (L + K.P ^ 2)) ^ j)) := by
  obtain ⟨c, hc2, N₁, hD⟩ := nodeRows_dX_recipe_split_ring g β Cg
  refine ⟨c, hc2, N₁, ?_⟩
  intro p hpβ hpN κ B R K Nprev hRH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB MX hMX hMX1
  have hN1 : N₁ ≤ p.N := hpN
  obtain ⟨-, -, -, -, hdX⟩ :=
    hD p hpβ hN1 R K Nprev hRH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB MX hMX hMX1
  have hNp : 0 < Nprev := zero_lt_one.trans_le hRH.gauge.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hL1 : 1 ≤ L := K.P_one.trans hPL
  have hNpos : 0 < p.N := p.N_pos
  have hPhase := fun t (ht : t ∈ Icc t₁ B.τ) ↦ hRH.phase t (hera ht)
  have hXd : ∀ t x, DifferentiableAt ℝ (R.X t) x := fun t x ↦
    show DifferentiableAt ℝ (Analysis.Poly.eval (R.Xt t))
      x from Analysis.R10_propagator_aux1 (R.Xt t) x
  have hgs : ∀ t, Layer.gradSq (R.X t) 0 = ‖R.xiN t‖ ^ 2 := by
    intro t
    have h1 := Layer.fderiv_poly_eval_zero_e (R.Xt t)
    have e0 : pd 0 (R.X t) 0 = R.xiN t 0 := h1.1
    have e1 : pd 1 (R.X t) 0 = R.xiN t 1 := h1.2
    unfold Layer.gradSq
    rw [e0, e1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hstretch : ∀ t ∈ Icc t₁ B.τ, 0 < ‖R.xiN t‖ := fun t ht ↦
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).trans_le (hRH.stretch t (hera ht)).1
  have hne : ∀ t ∈ Icc t₁ B.τ, ∀ x ∈ Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell)),
      Layer.gradSq (R.X t) x ≠ 0 := by
    intro t ht x hx
    have hband :=
      (phaseRing_grad_band_X g (R.X t) p.M p.gammaStar K.CX
          (p.gammaStar * p.ell) (hPhase t ht) x hx).1
    have hgn : ‖Layer.gradV (R.X t) x‖ = gradSize (R.X t) x := by
      unfold gradSize; rw [Layer.fderiv_eq_innerSL_gradV, innerSL_apply_norm]
    have hsq : Layer.gradSq (R.X t) x = ‖Layer.gradV (R.X t) x‖ ^ 2 := by
      rw [Layer.gradV, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      unfold Layer.gradSq
      simp [e]
    rw [hsq, hgn]
    exact pow_ne_zero 2 (by linarith : 0 < gradSize (R.X t) x).ne'
  refine ⟨fun t ht ↦ ⟨hgs t, hstretch t ht⟩, hne, fun l hl mt ↦ ?_⟩
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hl)
  have hP1 : 1 ≤ K.P := K.P_one
  have hΛ : (1 : ℝ) ≤ 2 * MX * K.P := by nlinarith
  have hLP0 : (0 : ℝ) ≤ L + K.P ^ 2 := by positivity
  have hρ : (0 : ℝ) < 2 * (p.gammaStar * p.ell) := by
    have := (hPhase t₁ ⟨le_rfl, ht₁τ.le⟩).ℓ'_pos
    linarith
  have h := Layer.nodeRows_gradSqInv ht₁τ hc2 (X := R.X) (l := (l : ℝ)) (N := p.N)
      (ax := fun t ↦ ‖R.xiN t‖) (mt := mt)
    hl0 hNpos hLP0 hΛ (fun t ↦ norm_nonneg _) (fun d ↦ hdX mt d) (fun t _ ↦ (hgs t).symm.le)
    (fun t ht ↦ by rw [hgs t]; exact pow_pos (hstretch t ht) 2) hρ (fun t _ x _ ↦ hXd t x) hne
  exact Layer.nodeRows_mono h le_rfl le_rfl fun j _ m _ t _ ↦ by rw [hgs t]

/-- The phase gradient split at the node: the constant part `ξ_N` has only order-0 node rows, and
the rest `∂_d X - ξ_{N,d}` has node rows of order at least 1 bounded by `MX P ^ m`. -/
theorem nodeRows_dX_node_split_ring (g : RingGeom) (β Cg : ℝ) :
    ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeDataRing κ p B K i L → K.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (MX : ℝ), (∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ MX) → 1 ≤ MX → ∀ (mt : ℕ) (d : Fin 2),
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ R.xiN t d) (i + 1) mt
          (fun j m t ↦ if m = 0 then ‖R.xiN t‖ * (Layer.rowG c j * L ^ j) else 0) ∧
      Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (R.X t) x - R.xiN t d) (i + 1) mt
          (fun j m _ ↦
            if 1 ≤ m then MX * K.P ^ m * (Layer.rowG c j * (L + K.P ^ 2) ^ j) else 0) := by
  obtain ⟨c, hc2, N₁, hD⟩ := nodeRows_dX_recipe_split_ring g β Cg
  obtain ⟨c₁, hc₁, N₂, hT⟩ := timeRows_Xt_split_ring g β Cg
  refine ⟨max c c₁, hc2.trans (le_max_left _ _), max N₁ N₂, ?_⟩
  intro p hpβ hpN κ B R K Nprev hRH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB MX hMX hMX1 mt d
  set c' := max c c₁
  have hcc : c ≤ c' := le_max_left _ _
  have hc1c : c₁ ≤ c' := le_max_right _ _
  have hN1 : N₁ ≤ p.N := (le_max_left _ _).trans hpN
  have hN2 : N₂ ≤ p.N := (le_max_right _ _).trans hpN
  obtain ⟨hXsm', hxiC, hres, hxi, -⟩ :=
    hD p hpβ hN1 R K Nprev hRH hA i L hBT hPL t₁ bbar ht₁ ht₁τ hB MX hMX hMX1
  have hXrows := hT p hpβ hN2 R K Nprev hRH hA i L hBT MX hMX
  have hNp : 0 < Nprev := zero_lt_one.trans_le hRH.gauge.Nprev.1
  have ht₁' : B.tIn ≤ t₁ := le_trans (by linarith [inv_pos.2 hNp]) ht₁
  have hera : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc_left ht₁'
  have hU := uniqueDiffOn_Icc ht₁τ
  have hL1 : 1 ≤ L := K.P_one.trans hPL
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hle : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun n ↦ by exact_mod_cast le_top
  have hrow : ∀ n, Layer.rowG c n ≤ Layer.rowG c' n := fun n ↦ pow_le_pow_left₀ (by linarith) hcc _
  have hrow1 : ∀ n, Layer.rowG c₁ n ≤ Layer.rowG c' n :=
    fun n ↦ pow_le_pow_left₀ (by linarith) hc1c _
  have hξ' : ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
      |iteratedDerivWithin j' (fun s ↦ R.xiN s d) (Icc t₁ B.τ) t| ≤
          Layer.rowG c' j' * L ^ j' * ‖R.xiN t‖ := by
    intro j' hj' t ht
    have hξC : ContDiffWithinAt ℝ (j' : ℕ) (fun s ↦ R.xiN s) (Icc t₁ B.τ) t :=
      (hxiC t ht).of_le (hle j')
    have hcomp := Layer.timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) d) hξC hU ht
    have hcomp' : iteratedDerivWithin j' (fun s ↦ R.xiN s d) (Icc t₁ B.τ) t =
        (iteratedDerivWithin j' (fun s ↦ R.xiN s) (Icc t₁ B.τ) t) d := hcomp
    rw [hcomp', ← Real.norm_eq_abs]
    refine (PiLp.norm_apply_le _ d).trans ((hxi j' hj' t ht).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hrow j') (by positivity))
        (norm_nonneg _)
  have hxiCd : ContDiffOn ℝ ∞ (fun s ↦ R.xiN s d) (Icc t₁ B.τ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) d).contDiff.comp_contDiffOn hxiC
  have hξfam0 := Layer.nodeRows_timeDep hxiCd hξ' (fun j t ↦ by unfold Layer.rowG; positivity) mt
  have hξfam : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t _ ↦ R.xiN t d) (i + 1) mt
      (fun j m t ↦ if m = 0 then ‖R.xiN t‖ * (Layer.rowG c' j * L ^ j) else 0) := by
    have hv := Layer.nodeRows_vanish hξfam0 (fun m ↦ ¬ m = 0) fun t _ w _ hV ↦ by
      rcases w with _ | ⟨i', w'⟩
      · exact absurd rfl hV
      · exact congrFun (BoussinesqBlowup.Evolution.cnormOn_const_le_aux (R.xiN t d) i' w') 0
    refine Layer.nodeRows_mono hv le_rfl le_rfl fun j _ m _ t _ ↦ ?_
    by_cases hm : m = 0
    · rw [ite_eq_right (by simpa using hm), ite_eq_left hm]; exact le_of_eq (by ring)
    · rw [ite_eq_left hm, ite_eq_right hm]
  set A : ℕ → ℕ → ℝ → ℝ := fun j deg _ ↦
      Layer.rowG c' j * (L + K.P ^ 2) ^ j * K.P ^ (deg - 1) * MX with hA
  have hA0 : ∀ j deg t, 0 ≤ A j deg t := fun j deg t ↦ by
    simp only [hA]; unfold Layer.rowG; positivity
  have hAX : ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ, ∀ ij : Analysis.Idx p.M,
      |iteratedDerivWithin j' R.Xt (Icc t₁ B.τ) t ij| ≤ A j' ((ij.val.1 : ℕ) + (ij.val.2 :
          ℕ)) t := by
    intro j' hj' t ht ij
    rw [hres j' t ht]
    refine (hXrows j' hj' t (hera ht) ij).trans ?_
    simp only [hA]
    have h0 : 0 ≤ (L + K.P ^ 2) ^ j' * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) -
        1) * MX := by positivity
    calc Layer.rowG c₁ j' * (L + K.P ^ 2) ^ j' * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) * MX
        = Layer.rowG c₁ j' * ((L + K.P ^ 2) ^ j' * K.P ^
          ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) * MX) := by
          ring
      _ ≤ Layer.rowG c' j' * ((L + K.P ^ 2) ^ j' * K.P ^ ((ij.val.1 : ℕ) + (ij.val.2 : ℕ) - 1) *
          MX) :=
          mul_le_mul_of_nonneg_right (hrow1 j') h0
      _ = _ := by ring
  have hX := Layer.nodeRows_poly ht₁τ R.Xt hXsm' hA0 hAX (mt + 1)
  have hpd := Layer.nodeRows_pd ht₁τ hX d
  have hsum := Layer.nodeRows_add ht₁τ hpd (Layer.nodeRows_const_mul ht₁τ hξfam (-1))
  have hfam0 : Layer.NodeTimeRows (Icc t₁ B.τ) (fun t x ↦ pd d (R.X t) x - R.xiN t d) (i + 1) mt
      (fun j m t ↦ A j (m + 1) t +
        |(-1 : ℝ)| * (if m = 0 then ‖R.xiN t‖ * (Layer.rowG c' j * L ^ j) else 0)) :=
    Layer.nodeRows_sum_aux_congr hsum fun t x ↦ by
      rw [neg_one_mul, ← sub_eq_add_neg]; rfl
  have hv := Layer.nodeRows_vanish hfam0 (fun m ↦ m < 1) fun t _ w _ hV ↦ by
    have hV' : w.length < 1 := hV
    have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw
    change pd d (R.X t) 0 - R.xiN t d = 0
    rw [sub_eq_zero]
    have h1 := Layer.fderiv_poly_eval_zero_e (R.Xt t)
    fin_cases d
    · exact h1.1
    · exact h1.2
  refine ⟨hξfam, Layer.nodeRows_mono hv le_rfl le_rfl fun j _ m _ t _ ↦ ?_⟩
  by_cases hm : 1 ≤ m
  · rw [ite_eq_right (by omega), ite_eq_left hm, ite_eq_right (by omega)]
    simp only [hA, Nat.add_sub_cancel, mul_zero, add_zero]
    exact le_of_eq (by ring)
  · rw [ite_eq_left (by omega), ite_eq_right hm]

/-- The model velocity presentation minus its leading part `Layer.uMpresLead`. -/
@[expose]
def vMpresSub (g : RingGeom) (xc : ℝ → R2) (M : ℕ) (X : ℝ → R2 → ℝ) (N : ℝ) (P : Analysis.Pres)
    (m : Fin 2) : Analysis.Pres :=
  ⟨P.L, fun l s t x ↦ (vMpres g xc M X N P m).g l s t x - (Layer.uMpresLead X N P m).g l s t x⟩

end Layer
end Ring
end EulerBlowup
