/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Analysis.DiffToolkit
import EulerBlowup.Layer.Recipe.Tables
import EulerBlowup.Layer.Velocity.Bounds
import PDE.FDeriv.PartialDeriv.Support

import CAS.CEGA
public import EulerBlowup.Layer.Recipe.QuadPres

/-!
# The bilinear term at zero

Lemma 4.8 (b') on the ring: past a threshold in `N`, the zero-mode bilinear vorticity part of the
force of a piece is small in `C^{m0}` (`cnorm_bilinear_zero_mode_le`). The proof uses envelope
bounds on the pieces of a ring recipe (`lemma48_bprime_recipe_aux_envUpTo`), the swirl quadratic
part (`s_lit3_1b_aux_core`) and a smooth stand-in for the radial weight `r ^ s`
(`exists_smooth_radial_weight`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)

namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup PDE

variable {g : RingGeom}

/-- Exponent arithmetic for Lemma 4.8 (b'): `2 β (m0 + 1) ≤ 1/4 - 18 β` for the layer parameters. -/
private theorem bprime_exponent (p : Layer.LayerParams) : 2 * p.β * ((p.m0 : ℝ) + 1) ≤
    1 / 4 - 18 * p.β := by
  have hβ := p.β_pos
  have hβ' := p.β_le
  have h10 : (10 : ℝ) ≤ 1 / (8 * p.β) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hfl : (10 : ℕ) ≤ Nat.floor (1 / (8 * p.β)) := Nat.le_floor (by exact_mod_cast h10)
  have hm0 : (p.m0 : ℝ) = (Nat.floor (1 / (8 * p.β)) : ℝ) - 10 := by
    rw [Layer.LayerParams.m0, Nat.cast_sub hfl]; norm_num
  have hfle : (Nat.floor (1 / (8 * p.β)) : ℝ) ≤ 1 / (8 * p.β) := Nat.floor_le (by positivity)
  have hm : (p.m0 : ℝ) + 1 ≤ 1 / (8 * p.β) - 9 := by rw [hm0]; linarith
  calc 2 * p.β * ((p.m0 : ℝ) + 1) ≤ 2 * p.β * (1 / (8 * p.β) - 9) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = 1 / 4 - 18 * p.β := by field_simp; ring

/-- Positivity facts under the gauge hypotheses and the amplitude bound: `N > 0`, `log N ≥ 1`,
`ν ≥ 0` and `envScale ≥ 0`. -/
theorem env_basic_pos {κ : ℝ} {rg : RingGeom} {B : NodeBackground rg}
    (p : Layer.LayerParams)
    (R : NodeRecipeKin κ p.M B) {K : Layer.S4Const} {Nprev Cg : ℝ}
    (hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg)
    (hA : AmpBound p R) (i : ℕ) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    0 < p.N ∧ 1 ≤ Real.log p.N ∧ 0 ≤ B.nu κ p.N ∧ 0 ≤ envScale p R i t := by
  have hNpos : 0 < p.N := p.N_pos
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hν : 0 ≤ B.nu κ p.N := by
    change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  have hth : 0 < p.thetaSeed := p.thetaSeed_pos
  have henv : 0 ≤ envScale p R i t := by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hA t ht).1 hth.le) (Real.rpow_nonneg hNpos.le _)
  exact ⟨hNpos, hlog, hν, henv⟩

/-- The gauge exponent `Cg` is nonnegative once `N ≥ e²`. -/
private theorem lemma48_bprime_recipe_aux_aux_Cg_nonneg (p : Layer.LayerParams) {κ : ℝ}
    {rg : RingGeom}
    {B : NodeBackground rg}
    {K : Layer.S4Const} {Nprev Cg : ℝ} (hG : Layer.GaugeHyp κ p B.toBackground K Nprev Cg)
    (hN : Real.exp 2 ≤ p.N) : 0 ≤ Cg := by
  by_contra hneg
  push Not at hneg
  have hlog : 1 < Real.log p.N := by
    have : (2 : ℝ) ≤ Real.log p.N := by
      rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hN
    linarith
  have h1 : p.gauge Cg < 1 := by
    unfold Layer.LayerParams.gauge
    exact Real.rpow_lt_one_of_one_lt_of_neg hlog hneg
  have h2 := hG.P
  have h3 := K.P_one
  linarith

/-- Envelope bounds on the pieces of a ring recipe: past a threshold in `N`, the pieces up to
`j ≤ M + 1` satisfy `EnvBoundUpTo` at all orders up to `mtop` with one constant. -/
theorem lemma48_bprime_recipe_aux_envUpTo (rg : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (j : ℕ), 1 ≤ j → ∀ mtop : ℕ, ∃ C₀ : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M + 1 →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j mtop := by
  by_cases hCg : 0 ≤ Cg
  swap
  · refine ⟨Real.exp 2, fun j _ mtop ↦ ⟨0, fun p _ hN κ B R K Nprev hH _ _ ↦ ?_⟩⟩
    exact absurd (lemma48_bprime_recipe_aux_aux_Cg_nonneg p hH.gauge hN) hCg
  obtain ⟨Nthr, henv⟩ := envBound_recipe_ring rg Pr β Cg hCg
  refine ⟨Nthr, fun j _ mtop ↦ ?_⟩
  have hC : ∀ i ∈ Finset.Icc 1 j, ∀ m' ∈ Finset.range (mtop + 1), ∃ C : ℝ,
      ∀ (p : Layer.LayerParams),
      p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → i ≤ p.M + 1 →
      ∀ t ∈ Icc B.tIn B.τ, EnvBoundAt (pieces Pr p R Nprev) p κ B R C i m' t := by
    intro i hi m' _
    exact henv m' i (Finset.mem_Icc.mp hi).1
  choose! Cf hCf using hC
  refine ⟨∑ i ∈ Finset.Icc 1 j, ∑ m' ∈ Finset.range (mtop + 1), |Cf i m'|, ?_⟩
  intro p hp hN κ B R K Nprev hH hA hjM i hi hij m' hm' s hs
  have hi' : i ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨hi, hij⟩
  have hm'' : m' ∈ Finset.range (mtop + 1) := Finset.mem_range.mpr (by omega)
  have hb := hCf i hi' m' hm'' p hp hN R K Nprev hH hA (by omega) s hs
  obtain ⟨hNpos, hlog, hν, hes⟩ := env_basic_pos p R hH.gauge hA i s hs
  refine envBoundAt_mono p R (pieces Pr p R Nprev) i m' s hlog
      hNpos hν hes ?_ hb
  calc |Cf i m'| ≤ ∑ m'' ∈ Finset.range (mtop + 1), |Cf i m''| :=
        Finset.single_le_sum (f := fun m'' ↦ |Cf i m''|) (fun _ _ ↦ abs_nonneg _) hm''
    _ ≤ ∑ i' ∈ Finset.Icc 1 j, ∑ m'' ∈ Finset.range (mtop + 1), |Cf i' m''| :=
        Finset.single_le_sum (f := fun i' ↦ ∑ m'' ∈ Finset.range (mtop + 1), |Cf i' m''|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hi'

/-- The ring phase regime transported along an equality of degrees. -/
theorem s_lit3_1b_aux_castPhase {M M' : ℕ} (hM : M = M') (rg : RingGeom) (X : R2 → ℝ) {γ CX ℓ' : ℝ}
    (h : PhaseRegimeRing rg X M γ CX ℓ') : PhaseRegimeRing rg X M' γ CX ℓ' := by grind

/-- The swirl quadratic part of the force of piece `j` has `C^{m0}` norm at most
`A (log N) ^ a sqrt(κ / A_flat) N ^ (-7/4 - 16 β)` on the stage, past a threshold in `N`. -/
theorem s_lit3_1b_aux_core (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr A a : ℝ, 0 ≤ A ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Def46r.FgG_quad B R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (A * Real.log p.N ^ a * Real.sqrt (κ / B.Aflat) * p.N ^
            (-(7 / 4 : ℝ) - 16 * p.β)) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, 0, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  set mtop : ℕ := k + 2 * Mβ + 2
  set L : ℕ := 2 ^ Mβ
  obtain ⟨Cq, hCq, eq, hquad⟩ := exists_cnorm_quad_pres_le_ring g k Mβ L
  obtain ⟨N₁, hup⟩ := lemma48_bprime_recipe_aux_envUpTo g Pr β Cg
  have hup' : ∀ j : ℕ, ∃ C₀ : ℝ, 1 ≤ j → ∀ (p : Layer.LayerParams), p.β = β → N₁ ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M + 1 →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j mtop := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨C₀, hC₀⟩ := hup j hj mtop
      exact ⟨C₀, fun _ ↦ hC₀⟩
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose C₀ hC₀ using hup'
  set Cs : ℝ := 32 * (1 + ∑ i ∈ Finset.range (Mβ + 1), |C₀ i|)
  have hCsum0 : 0 ≤ ∑ i ∈ Finset.range (Mβ + 1), |C₀ i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hCs1 : 1 ≤ Cs := by linarith
  have hCi8 : ∀ i ≤ Mβ, 32 * |C₀ i| ≤ Cs := by
    intro i hi
    have : |C₀ i| ≤ ∑ i ∈ Finset.range (Mβ + 1), |C₀ i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (C₀ i)) (Finset.mem_range.mpr (by omega))
    linarith
  obtain ⟨N₂, hsumE⟩ := sumTo_envHyp_ring g Pr β Cg
  obtain ⟨N₃, hEH⟩ := envHyp_of_envBound_ring g Pr β Cg
  have N₄ : ℝ := 0
  set A1 : ℝ := Cq * 2 ^ eq * (Cs ^ 2 * ((Mβ : ℝ) * (((L : ℝ) + 1) ^ 3 * 4)))
  refine ⟨max (max N₁ N₂) (max N₃ N₄), 2 * A1, Cg * eq + 2 * Cs, by positivity, ?_⟩
  intro p hp hN κ B R K Nprev hS hA j hj hjM t ht
  have hG := hS.gauge
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hm0 : p.m0 = k := by rw [hkdef]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hjMβ : j ≤ Mβ := hM ▸ hjM
  have hEnv := hC₀ j hj p hp hN₁ R K Nprev hS hA (by omega)
  have hPH := hS.phase t ht
  have hxc := hS.wf.node_ok t ht
  have hPH' : PhaseRegimeRing g (R.X t) Mβ p.gammaStar K.CX (p.gammaStar * p.ell) :=
    s_lit3_1b_aux_castPhase hM g (R.X t) hPH
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hγs : 1 ≤ p.gammaStar := hPH.one_le_γ
  have hγG : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hCXG : K.CX ≤ p.gauge Cg := hG.CX
  have hCX0 := K.CX_pos
  have hb0 : 0 ≤ p.gammaStar + K.CX := by linarith
  have hbG : p.gammaStar + K.CX ≤ 2 * p.gauge Cg := by linarith
  set sq : ℝ := Real.sqrt (κ / B.Aflat)
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hν : B.nu κ p.N = p.N * sq := rfl
  set Cp : ℝ := max 0 (C₀ j * Real.log p.N ^ C₀ j) with hCp
  have hCp0 : 0 ≤ Cp := le_max_left _ _
  have hCp8 : 32 * Cp ≤ Cs * Real.log p.N ^ Cs := by
    rw [hCp]
    rcases le_or_gt (C₀ j * Real.log p.N ^ C₀ j) 0 with hc | hc
    · rw [max_eq_left hc]; simp only [mul_zero]; positivity
    · rw [max_eq_right hc.le]
      have h1 : 32 * C₀ j ≤ Cs := le_trans (by linarith [le_abs_self (C₀ j)]) (hCi8 j hjMβ)
      have h2 : C₀ j ≤ Cs := by linarith
      calc 32 * (C₀ j * Real.log p.N ^ C₀ j) = (32 * C₀ j) * Real.log p.N ^ C₀ j := by ring
        _ ≤ Cs * Real.log p.N ^ Cs :=
          mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlog1 h2)
            (Real.rpow_nonneg hlog0 _) (by linarith)
  set E1 : ℝ := envScale p R 1 t with hE1def
  obtain ⟨hgr0, hgr⟩ := hA t ht
  have hE10 : 0 ≤ E1 := (envScale_le_envScale_one_ring p R t hgr0 hN1 1 le_rfl).1
  have hθp : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hgr16 : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by linarith
  have hE1 : E1 ≤ 64 * p.N ^ (-1 + p.β) := by
    rw [hE1def]; unfold envScale
    have : p.N ^ (-(p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by norm_num
    rw [this, mul_one]
    have h3 : p.thetaPark = p.N ^ (-1 + p.β) := by unfold Layer.LayerParams.thetaPark; ring_nf
    rw [← h3]; exact hgr16
  have hE10' : 0 ≤ E1 / 32 := by positivity
  have hE1' : E1 / 32 ≤ 2 * p.N ^ (-1 + p.β) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 32)]; linarith
  have hk := Layer.m0_le_inv_eight_beta_sub_ten β hβ0 hβ80 k hkdef
  set Z := pieceFam Pr p R Nprev j
  have hZj : Z j = piece Pr p R Nprev j := rfl
  obtain ⟨hLth_j, hLom_j, -, -, hzth_j, hzom_j, -⟩ := piece_bands_ring Pr p R Nprev j hj
  have hpow : (2 : ℕ) ^ j ≤ L := Nat.pow_le_pow_right (by norm_num) hjMβ
  have hPjE : ∀ (l : ℕ), 1 ≤ l → ∀ s : Fin 2,
      EnvHypRing g ((piece Pr p R Nprev j).om.g l s t) (p.gammaStar * p.ell)
        ((p.N * sq * (1 * (Cp * E1))) * l)
        (p.N ^ (2 * p.β)) (p.N * l) mtop ∧
      EnvHypRing g ((piece Pr p R Nprev j).th.g l s t) (p.gammaStar * p.ell) (1 * (Cp * E1))
        (p.N ^ (2 * p.β)) (p.N * l) mtop := by
    intro l hl s
    obtain ⟨hth, hom⟩ := (hEH p hp hN₃ R K Nprev hS (C₀ j) j mtop hEnv).1 j hj le_rfl t ht l hl s
    obtain ⟨hEj0, hEj⟩ := envScale_le_envScale_one_ring p R t hgr0 hN1 j hj
    have h1 : max 0 (C₀ j * Real.log p.N ^ C₀ j * envScale p R j t) ≤ 1 * (Cp * E1) := by
      rw [one_mul]
      refine max_le (by positivity) ?_
      calc C₀ j * Real.log p.N ^ C₀ j * envScale p R j t ≤ Cp * envScale p R j t :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hEj0
        _ ≤ Cp * E1 := mul_le_mul_of_nonneg_left hEj hCp0
    have h2 : max 0 (B.nu κ p.N * l * (C₀ j * Real.log p.N ^ C₀ j * envScale p R j t)) ≤
        (p.N * sq * (1 * (Cp * E1))) * l := by
      refine max_le (by positivity) ?_
      rw [hν]
      calc p.N * sq * l * (C₀ j * Real.log p.N ^ C₀ j * envScale p R j t)
          ≤ p.N * sq * l * (1 * (Cp * E1)) :=
            mul_le_mul_of_nonneg_left ((le_max_right _ _).trans h1) (by positivity)
        _ = _ := by ring
    exact ⟨envHypRing_mono_size hom h2,
        envHypRing_mono_size hth h1⟩
  set D₁ := Analysis.Pres.dot (fun q ↦ vMpres g B.xc Mβ R.X p.N (Z j).om q)
    (fun q ↦ Layer.presGrad R.X p.N q (sumTo Z j).th) with hD₁
  set D₂ := Analysis.Pres.dot (fun q ↦ vMpres g B.xc Mβ R.X p.N (sumTo Z (j - 1)).om q)
    (fun q ↦ Layer.presGrad R.X p.N q (Z j).th) with hD₂
  obtain ⟨hz1, ⟨hL1, -⟩, hE1Q⟩ := hsumE p hp hN₂ R K Nprev hS hA (C₀ j) j mtop hEnv j le_rfl t ht
  have hb1 := hquad B.xc R.X t hxc p.gammaStar K.CX (p.gammaStar * p.ell) hPH' p.N hN1 (Z j).om
      (sumTo Z j).th
    (p.N * sq * (1 * (Cp * E1))) (j * (Cp * E1)) (p.N ^ (2 * p.β)) (by positivity) (by positivity)
    (by rw [hZj]; exact hLom_j.trans hpow) (hL1.trans hpow) (by rw [hZj]; exact fun s ↦ hzom_j s t)
    (fun s ↦ (hz1 s).1) (fun l hl _ s ↦ by rw [hZj]; exact (hPjE l hl s).1)
    (fun l hl _ s ↦ (hE1Q l hl s).1) 0 1
  obtain ⟨hz2, ⟨-, hL2⟩, hE2P⟩ :=
    hsumE p hp hN₂ R K Nprev hS hA (C₀ j) j mtop hEnv (j - 1) (Nat.sub_le j 1) t ht
  have hpow' : (2 : ℕ) ^ (j - 1) ≤ L :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le j 1)).trans hpow
  have hb2 := hquad B.xc R.X t hxc p.gammaStar K.CX (p.gammaStar * p.ell) hPH' p.N hN1
      (sumTo Z (j - 1)).om (Z j).th
    (p.N * sq * (((j - 1 : ℕ) : ℝ) * (Cp * E1))) (1 * (Cp * E1)) (p.N ^ (2 * p.β)) (by positivity)
      (by positivity)
    (hL2.trans hpow') (by rw [hZj]; exact hLth_j.trans hpow) (fun s ↦ (hz2 s).2)
    (by rw [hZj]; exact fun s ↦ hzth_j s t)
    (fun l hl _ s ↦ by
      have := (hE2P l hl s).2
      rw [hν] at this
      have heq : p.N * sq * (((j - 1 : ℕ) : ℝ) * (Cp * E1)) * l =
          p.N * sq * (((j - 1 : ℕ) : ℝ) *
            (max 0 (C₀ j * Real.log p.N ^ C₀ j) * envScale p R 1 t)) * l := by
        rfl
      rw [heq]; exact this)
    (fun l hl _ s ↦ by rw [hZj]; exact (hPjE l hl s).2) 0 1
  have hUM : ∀ (P : Analysis.Pres) (q : Fin 2), vMpres g B.xc p.M R.X p.N P q =
      vMpres g B.xc Mβ R.X p.N P q :=
    fun P q ↦ congrArg (fun M' : ℕ ↦ vMpres g B.xc M' R.X p.N P q) hM
  have hF : Def46r.FgG_quad B R p.N Z j t = fun x ↦ D₁.g 0 1 t x + D₂.g 0 1 t x := by
    funext x
    change Analysis.Pres.coef (Analysis.Pres.dot (fun q ↦ vMpres g B.xc p.M R.X p.N (Z j).om q)
        (fun q ↦ Layer.presGrad R.X p.N q (sumTo Z j).th)) 0 1 t x +
      Analysis.Pres.coef (Analysis.Pres.dot (fun q ↦
        vMpres g B.xc p.M R.X p.N (sumTo Z (j - 1)).om q)
        (fun q ↦ Layer.presGrad R.X p.N q (Z j).th)) 0 1 t x = _
    unfold Analysis.Pres.coef
    rw [ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _)]
    simp only [hUM, hD₁, hD₂]
  rw [hF, hm0]
  have hsm : ∀ {F : R2 → ℝ}, ContDiff ℝ ∞ F → ContDiff ℝ k F :=
    fun hF ↦ hF.of_le (by exact_mod_cast le_top)
  refine (Analysis.cnorm_add_le (hsm hb1.1) (hsm hb2.1)).trans ?_
  refine (add_le_add hb1.2 hb2.2).trans ?_
  have hjR : (1 : ℝ) * j ≤ Mβ := by rw [one_mul]; exact_mod_cast hjMβ
  have hjR' : ((j - 1 : ℕ) : ℝ) * 1 ≤ Mβ := by
    rw [mul_one]; exact_mod_cast (Nat.sub_le j 1).trans hjMβ
  have a1 := Layer.quadratic_term_arith p.N (p.gauge Cg) (p.gammaStar + K.CX) Cq Cs sq (E1 / 32)
      (Real.log p.N) p.β Cg
    1 j eq k Mβ L (32 * Cp) hN1 hb0 hbG hCq hCs1 hsq0 hE10' hE1' hlog1 rfl (by positivity)
      hCp8 zero_le_one
    (Nat.cast_nonneg j) hjR (hp ▸ hβ0) (hp ▸ hk)
  have a2 := Layer.quadratic_term_arith p.N (p.gauge Cg) (p.gammaStar + K.CX) Cq Cs sq (E1 / 32)
      (Real.log p.N) p.β Cg
    ((j - 1 : ℕ) : ℝ) 1 eq k Mβ L (32 * Cp) hN1 hb0 hbG hCq hCs1 hsq0 hE10' hE1' hlog1 rfl
      (by positivity) hCp8
    (Nat.cast_nonneg _) zero_le_one hjR' (hp ▸ hβ0) (hp ▸ hk)
  have e88 : 32 * Cp * (E1 / 32) = Cp * E1 := by ring
  rw [e88] at a1 a2
  set T : ℝ := A1 * Real.log p.N ^ (Cg * ↑eq + 2 * Cs) * sq * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)
  have hx1 : 0 ≤ Cq * (p.gammaStar + K.CX) ^ eq * (p.N * sq * (1 * (Cp * E1)) * (↑j * (Cp * E1)) *
      ((L : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) := by positivity
  have hx2 : 0 ≤ Cq * (p.gammaStar + K.CX) ^ eq *
      (p.N * sq * (((j - 1 : ℕ) : ℝ) * (Cp * E1)) * (1 * (Cp * E1)) *
      ((L : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) := by positivity
  rw [← ENNReal.ofReal_add hx1 hx2]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ T + T := add_le_add a1 a2
    _ = 2 * A1 * Real.log p.N ^ (Cg * ↑eq + 2 * Cs) * Real.sqrt (κ / B.Aflat) * p.N ^
        (-(7 / 4 : ℝ) - 16 * p.β) := by
        ring

/-- Functions equal near 0 have the same Taylor truncation. -/
theorem taylorTrunc_congr_of_eventuallyEq (M : ℕ) {f h : R2 → ℝ} (hfg : f =ᶠ[𝓝 (0 : R2)] h) :
    Analysis.taylorTrunc M f = Analysis.taylorTrunc M h := by
  funext x
  unfold Analysis.taylorTrunc Analysis.mixedPartial
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(Filter.EventuallyEq.iteratedPartialDeriv hfg _).eq_of_nhds]

/-- For an admissible node, offsets with `|y| < 2 R₀` have `r > 0`, the set `r > 0` is open, and the
radial weights `r ^ s` for `s ∈ {1, -1, -3}` are smooth on it. -/
private theorem lemma48_bprime_recipe_aux_rad (rg : RingGeom) (xc : R2) (hxc : rg.NodeOK xc) (s : ℤ)
    (hs : s = 1 ∨ s = -1 ∨ s = -3) :
    (∀ y : R2, ‖y‖ < 2 * rg.R₀ → 0 < rg.radN xc y) ∧ IsOpen {y : R2 | 0 < rg.radN xc y} ∧
      ContDiffOn ℝ ∞ (fun y ↦ rg.radN xc y ^ s) {y : R2 | 0 < rg.radN xc y} := by
  have hR := rg.R₀_pos
  have hRle := rg.R₀_le
  have hrad : rg.radN xc = fun y : R2 ↦ (rg.r₀ + xc 1) + y 1 := by cas
  have hsm : ContDiff ℝ ∞ (rg.radN xc) := by
    rw [hrad]; exact contDiff_const.add (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  refine ⟨fun y hy ↦ ?_, isOpen_lt continuous_const hsm.continuous, ?_⟩
  · have hx1 : |xc 1| ≤ ‖xc‖ := by
      have h := PiLp.norm_apply_le xc 1
      rwa [Real.norm_eq_abs] at h
    have hy1 : |y 1| ≤ ‖y‖ := by
      have h := PiLp.norm_apply_le y 1
      rwa [Real.norm_eq_abs] at h
    have h1 := abs_le.mp hx1
    have h2 := abs_le.mp hy1
    have h3 : ‖xc‖ ≤ rg.R₀ / 2 := hxc
    rw [hrad]
    change 0 < rg.r₀ + xc 1 + y 1
    linarith
  · rcases hs with rfl | rfl | rfl
    · simp only [zpow_one]; exact hsm.contDiffOn
    · simp only [zpow_neg, zpow_one]
      exact hsm.contDiffOn.inv fun y hy ↦ ne_of_gt hy
    · have h3 : (fun y ↦ rg.radN xc y ^ (-3 : ℤ)) = fun y ↦ (rg.radN xc y ^ 3)⁻¹ := by rfl
      rw [h3]
      exact (hsm.pow 3).contDiffOn.inv fun y hy ↦ pow_ne_zero 3 (ne_of_gt hy)

/-- A smooth bump times a function smooth on an open set containing the bump's support is smooth. -/
private theorem lemma48_bprime_recipe_aux_bumpify (χ : ContDiffBump (0 : R2))
    (f : R2 → ℝ) (U : Set R2)
    (hU : IsOpen U)
    (hsub : Metric.closedBall (0 : R2) χ.rOut ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (fun y ↦ χ y * f y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Metric.closedBall (0 : R2) χ.rOut
  · exact χ.contDiff.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds (hsub hy)))
  · have hlt : χ.rOut < ‖y‖ := by rwa [mem_closedBall_zero_iff, not_le] at hy
    have hev : (fun y ↦ χ y * f y) =ᶠ[𝓝 y] fun _ ↦ 0 := by
      have ho : IsOpen {z : R2 | χ.rOut < ‖z‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [ho.mem_nhds hlt] with z hz
      have : χ z = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hz)
      rw [this, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- A smooth stand-in `W` for the radial weight `r ^ s` with bounded `C^{M + 1}` norm on the ball of
radius 2, whose Taylor remainder of degree `M` has derivatives at most
`C (2 ℓ') ^ (M + 1) (2 ℓ')^-|v|` on the ball of radius `2 ℓ'`. -/
theorem exists_smooth_radial_weight (rg : RingGeom) (M m : ℕ) (hm : m ≤ M + 1) (s : ℤ)
    (hs : s = 1 ∨ s = -1 ∨ s = -3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (xc : R2), rg.NodeOK xc → ∀ ℓ' : ℝ, 0 < ℓ' → 2 * ℓ' ≤ 1 → 4 * ℓ' ≤ rg.R₀ →
      ∃ W : R2 → ℝ, ContDiff ℝ ∞ W ∧
        (∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'), W y = rg.radN xc y ^ s) ∧
        Analysis.taylorTrunc M W = Analysis.taylorTrunc M (fun y ↦ rg.radN xc y ^ s) ∧
        (∀ k ≤ M + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k W ≤ ENNReal.ofReal C) ∧
        ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
          |iteratedPartialDeriv v (fun x ↦ W x - Analysis.taylorTrunc M W x) y| ≤
            (C * (2 * ℓ') ^ (M + 1)) * ((2 * ℓ')⁻¹) ^ v.length := by
  have hR := rg.R₀_pos
  have hr0 := rg.r₀_pos
  let χ : ContDiffBump (0 : R2) := ⟨rg.R₀ / 2, 3 * rg.R₀ / 4, by positivity, by linarith⟩
  let χ₂ : ContDiffBump (0 : R2) := ⟨rg.R₀, 3 * rg.R₀ / 2, hR, by linarith⟩
  obtain ⟨CT, hCT0, hCT⟩ := Layer.taylor_rem_ball M
  choose Cr hCr0 hCr using fun k ↦ radN_weight_bounds k
  set Arad : ℝ := ∑ k ∈ Finset.range (M + 2), Cr k * rg.r₀ ^ (s - (k : ℤ))
  have hArad0 : 0 ≤ Arad := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hCr0 k) (zpow_pos hr0 _).le
  have hAradk : ∀ k ≤ M + 1, Cr k * rg.r₀ ^ (s - (k : ℤ)) ≤ Arad := fun k hk ↦
    Finset.single_le_sum (f := fun k ↦ Cr k * rg.r₀ ^ (s - (k : ℤ)))
      (fun i _ ↦ mul_nonneg (hCr0 i) (zpow_pos hr0 _).le) (Finset.mem_range.mpr (by omega))
  have hχtop : Analysis.cnorm (M + 1) χ ≠ ⊤ :=
    (Analysis.cnorm_lt_top (χ.contDiff (n := ((M + 1 : ℕ) : ℕ∞))) χ.hasCompactSupport).ne
  set Aχ : ℝ := Analysis.cn (M + 1) χ
  have hAχ0 : 0 ≤ Aχ := Analysis.cn_nonneg _ _
  set A : ℝ := 2 ^ (M + 1) * Aχ * Arad with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨max (CT * A) A, le_max_of_le_right hA0, ?_⟩
  have hC1 : CT * A ≤ max (CT * A) A := le_max_left _ _
  have hC2 : A ≤ max (CT * A) A := le_max_right _ _
  intro xc hxc ℓ' hℓ h2ℓ h4ℓ
  obtain ⟨hpos, hUo, hw0⟩ := lemma48_bprime_recipe_aux_rad rg xc hxc s hs
  have hsub2 : Metric.closedBall (0 : R2) χ₂.rOut ⊆ {y : R2 | 0 < rg.radN xc y} := fun y hy ↦
    hpos y (by
      have := mem_closedBall_zero_iff.mp hy
      have hr2 : χ₂.rOut = 3 * rg.R₀ / 2 := rfl
      rw [hr2] at this
      change ‖y‖ < 2 * rg.R₀
      linarith)
  have hw1 : ContDiff ℝ ∞ (fun y ↦ χ₂ y * rg.radN xc y ^ s) :=
    lemma48_bprime_recipe_aux_bumpify χ₂ _ _ hUo hsub2 hw0
  have hw1eq : ∀ y ∈ Metric.ball (0 : R2) rg.R₀, χ₂ y * rg.radN xc y ^ s = rg.radN xc y ^ s := by
    intro y hy
    rw [χ₂.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
  have hW : ContDiff ℝ ∞ (fun y ↦ χ y * (χ₂ y * rg.radN xc y ^ s)) := χ.contDiff.mul hw1
  have hχ1 : ∀ y : R2, ‖y‖ ≤ rg.R₀ / 2 → χ y = 1 := fun y hy ↦
    χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hy)
  have hWeq : ∀ y : R2, ‖y‖ < rg.R₀ / 2 → χ y * (χ₂ y * rg.radN xc y ^ s) = rg.radN xc y ^ s := by
    intro y hy
    rw [hχ1 y hy.le, one_mul, hw1eq y (by rw [mem_ball_zero_iff]; linarith)]
  refine ⟨fun y ↦ χ y * (χ₂ y * rg.radN xc y ^ s), hW, fun y hy ↦ hWeq y ?_, ?_, ?_⟩
  · have := mem_ball_zero_iff.mp hy; linarith
  · apply taylorTrunc_congr_of_eventuallyEq
    have ho : Metric.ball (0 : R2) (rg.R₀ / 2) ∈ 𝓝 (0 : R2) :=
      Metric.ball_mem_nhds 0 (by positivity)
    filter_upwards [ho] with y hy
    exact hWeq y (mem_ball_zero_iff.mp hy)
  · have hbd : ∀ w : List (Fin 2), w.length ≤ M + 1 → ∀ y ∈ Metric.ball (0 : R2) 2,
        |iteratedPartialDeriv w (fun y ↦ χ y * (χ₂ y * rg.radN xc y ^ s)) y| ≤ A := by
      intro w hw y _
      by_cases hyR : y ∈ Metric.ball (0 : R2) rg.R₀
      · have hAb : ∀ v : List (Fin 2), v.length ≤ M + 1 → ∀ z ∈ Metric.ball (0 : R2) rg.R₀,
            |iteratedPartialDeriv v χ z| ≤ Aχ * (1 : ℝ) ^ v.length := by
          intro v hv z _
          rw [one_pow, mul_one]
          exact Analysis.abs_iterPartial_le_cn hχtop v hv z
        have hBb : ∀ v : List (Fin 2), v.length ≤ M + 1 → ∀ z ∈ Metric.ball (0 : R2) rg.R₀,
            |iteratedPartialDeriv v (fun y ↦ χ₂ y * rg.radN xc y ^ s) z| ≤
                Arad * (1 : ℝ) ^ v.length := by
          intro v hv z hz
          rw [one_pow, mul_one]
          have heq :=
            (Filter.EventuallyEq.iteratedPartialDeriv (f := fun y ↦ χ₂ y * rg.radN xc y ^ s)
            (g := fun y ↦ rg.radN xc y ^ s) (x := z)
            (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun u hu ↦ hw1eq u hu)
              v).eq_of_nhds
          rw [heq]
          exact (hCr v.length rg xc hxc s hs v rfl z hz).trans (hAradk v.length hv)
        have h := Layer.abs_iteratedPartialDeriv_mul_le_pow_pow
            (Metric.ball (0 : R2) rg.R₀) (M + 1) χ
          (fun y ↦ χ₂ y * rg.radN xc y ^ s) Aχ Arad 1 χ.contDiff hw1 hAχ0 hArad0 le_rfl
            hAb hBb w hw y hyR
        rw [one_pow, mul_one] at h
        rw [hA]; exact h
      · have hlt : 3 * rg.R₀ / 4 < ‖y‖ := by
          rw [mem_ball_zero_iff, not_lt] at hyR; linarith
        have hev : (fun y ↦ χ y * (χ₂ y * rg.radN xc y ^ s)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
          have ho : IsOpen {z : R2 | 3 * rg.R₀ / 4 < ‖z‖} :=
            isOpen_lt continuous_const continuous_norm
          filter_upwards [ho.mem_nhds hlt] with z hz
          have : χ z = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hz)
          rw [this, zero_mul]
        rw [(Filter.EventuallyEq.iteratedPartialDeriv hev w).eq_of_nhds, Analysis.iterPartial_zero]
        simpa using hA0
    have hcn : ∀ k ≤ M + 1, Analysis.cnormOn (Metric.ball (0 : R2) 2) k (fun y ↦
        χ y * (χ₂ y * rg.radN xc y ^ s))
        ≤ ENNReal.ofReal A := fun k hk ↦
      BoussinesqBlowup.Analysis.cnormOn_le_of_forall fun w hw y hy ↦ hbd w (hw.trans hk) y hy
    have hrem := hCT _ A hA0 hW hcn
    refine ⟨fun k hk ↦ (hcn k hk).trans (ENNReal.ofReal_le_ofReal hC2), ?_⟩
    intro v hv y hy
    have hy2 : ‖y‖ < 2 * ℓ' := by simpa using hy
    have hy1 : ‖y‖ ≤ 1 := by linarith
    have hvM : v.length ≤ M + 1 := hv.trans hm
    have h1 := hrem v hvM y hy1
    have hpow : ‖y‖ ^ (M + 1 - v.length) ≤ (2 * ℓ') ^ (M + 1) * ((2 * ℓ')⁻¹) ^ v.length := by
      calc ‖y‖ ^ (M + 1 - v.length) ≤ (2 * ℓ') ^ (M + 1 - v.length) :=
            pow_le_pow_left₀ (norm_nonneg _) hy2.le _
        _ = (2 * ℓ') ^ (M + 1) * ((2 * ℓ')⁻¹) ^ v.length := by
            rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add,
                Nat.sub_add_cancel hvM]
    calc |iteratedPartialDeriv v (fun x ↦ χ x * (χ₂ x * rg.radN xc x ^ s)
            - Analysis.taylorTrunc M (fun y ↦ χ y * (χ₂ y * rg.radN xc y ^ s)) x) y|
        ≤ CT * A * ‖y‖ ^ (M + 1 - v.length) := h1
      _ ≤ CT * A * ((2 * ℓ') ^ (M + 1) * ((2 * ℓ')⁻¹) ^ v.length) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ max (CT * A) A * ((2 * ℓ') ^ (M + 1) * ((2 * ℓ')⁻¹) ^ v.length) :=
          mul_le_mul_of_nonneg_right hC1 (by positivity)
      _ = _ := by ring

/-- A function switched on by a condition keeps the smoothness and the `C^n` bound of the original.
-/
private theorem lemma48_bprime_recipe_aux_ite {P : Prop} [Decidable P] {S : Set R2} {n : ℕ}
    {F : R2 → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hF : ContDiffOn ℝ ∞ F S) (h : Analysis.cnormOn S n F ≤ ENNReal.ofReal b) :
    ContDiffOn ℝ ∞ (fun x ↦ if P then F x else 0) S ∧
      Analysis.cnormOn S n (fun x ↦ if P then F x else 0) ≤ ENNReal.ofReal b := by
  by_cases hP : P
  · simp only [hP, ite_true]; exact ⟨hF, h⟩
  · simp only [hP, ite_false]
    refine ⟨contDiffOn_const, ?_⟩
    refine Analysis.cnormOn_le_of_forall fun w _ x _ ↦ ?_
    rw [Analysis.iterPartial_zero w]; simpa using hb

/-- The zero function is smooth, vanishes, and satisfies every envelope bound `G λ ^ i`. -/
private theorem lemma48_bprime_recipe_aux_zeroEnv {S : Set R2} {G lam : ℝ} (hG : 0 ≤ G)
    (hlam : 0 ≤ lam) (f : R2 → ℝ)
    (hf : f = fun _ ↦ 0) :
    ContDiff ℝ ∞ f ∧ (∀ x, f x = 0) ∧ ∀ i : ℕ, Analysis.cnormOn S i f ≤
      ENNReal.ofReal (G * lam ^ i) := by
  subst hf
  refine ⟨contDiff_const, fun _ ↦ rfl, fun i ↦ ?_⟩
  refine Analysis.cnormOn_le_of_forall fun w _ x _ ↦ ?_
  rw [Analysis.iterPartial_zero w]; simp only [abs_zero]; positivity

/-- Monotonicity `max 0 (C L ^ C) ≤ C' L ^ C'` for `L ≥ 1` and `|C| ≤ C'`. -/
private theorem lemma48_bprime_recipe_aux_logMono {L C C' : ℝ} (hL : 1 ≤ L) (hC : |C| ≤ C') :
    max 0 (C * L ^ C) ≤ C' * L ^ C' := by
  have hLpos : 0 < L := by linarith
  have h0 : 0 ≤ L ^ C := Real.rpow_nonneg hLpos.le _
  have h1 : L ^ C ≤ L ^ C' := Real.rpow_le_rpow_of_exponent_le hL ((le_abs_self C).trans hC)
  refine max_le (mul_nonneg ((abs_nonneg C).trans hC) (Real.rpow_nonneg hLpos.le _)) ?_
  calc C * L ^ C ≤ |C| * L ^ C := mul_le_mul_of_nonneg_right (le_abs_self C) h0
    _ ≤ C' * L ^ C' := mul_le_mul hC h1 h0 ((abs_nonneg C).trans hC)

/-- Under the amplitude bound the piece size satisfies `0 ≤ envScale ≤ 64 θ_park`. -/
private theorem lemma48_bprime_recipe_aux_envScale (p : Layer.LayerParams) {κ : ℝ} {rg : RingGeom}
    {B : NodeBackground rg}
    (R : NodeRecipeKin κ p.M B) (hA : AmpBound p R) (hN1 : 1 ≤ p.N) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ)
    (i : ℕ) (hi : 1 ≤ i) : 0 ≤ envScale p R i t ∧ envScale p R i t ≤ 64 * p.thetaPark := by
  have hts : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  obtain ⟨hgr, hamp'⟩ := hA t ht
  have hNpos' : 0 < p.N := by linarith
  have hpark0 : 0 ≤ p.thetaPark := by
    unfold Layer.LayerParams.thetaPark; exact Real.rpow_nonneg hNpos'.le _
  have hamp : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by linarith
  unfold envScale
  have h1 : p.N ^ (-(p.β * ((i : ℝ) - 1))) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hN1
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    nlinarith [p.β_pos]
  refine ⟨by positivity, ?_⟩
  calc R.growth t * p.thetaSeed * p.N ^ (-(p.β * ((i : ℝ) - 1))) ≤ R.growth t * p.thetaSeed * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 64 * p.thetaPark := by rw [mul_one]; exact hamp

/-- Absorption of the logarithms and the ring radius: if `C r⁻³ (log N) ^ C ≤ N ^ (3/4)` then
`C (log N) ^ C r⁻³ N ^ (-7/4 - 16 β) ≤ N⁻¹`. -/
private theorem lemma48_bprime_recipe_aux_absorb {N C r β : ℝ} (hN : 1 ≤ N) (hβ : 0 < β)
    (habs : C * r⁻¹ ^ 3 * Real.log N ^ C ≤ N ^ (3 / 4 : ℝ)) :
    C * Real.log N ^ C * r⁻¹ ^ 3 * N ^ (-(7 / 4 : ℝ) - 16 * β) ≤ N ^ (-(1 : ℝ)) := by
  have hNpos : 0 < N := by linarith
  have h1 : C * Real.log N ^ C * r⁻¹ ^ 3 * N ^ (-(7 / 4 : ℝ) - 16 * β) =
      (C * r⁻¹ ^ 3 * Real.log N ^ C) * N ^ (-(7 / 4 : ℝ) - 16 * β) := by ring
  have h2 : N ^ (3 / 4 : ℝ) * N ^ (-(7 / 4 : ℝ) - 16 * β) = N ^ (-(1 : ℝ) - 16 * β) := by
    rw [← Real.rpow_add hNpos]; ring_nf
  rw [h1]
  calc (C * r⁻¹ ^ 3 * Real.log N ^ C) * N ^ (-(7 / 4 : ℝ) - 16 * β)
      ≤ N ^ (3 / 4 : ℝ) * N ^ (-(7 / 4 : ℝ) - 16 * β) :=
        mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg hNpos.le _)
    _ = N ^ (-(1 : ℝ) - 16 * β) := h2
    _ ≤ N ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)

/-- Lemma 4.8 (b') on the ring: past a threshold in `N`, the zero-mode bilinear vorticity part of
the force of piece `j` has `C^{m0}` norm at most `C (log N) ^ C r₀⁻³ N ^ (-7/4 - 16 β)` and at most
`N⁻¹`. -/
theorem cnorm_bilinear_zero_mode_le (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * g.r₀⁻¹ ^ 3 * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)) ∧
        Analysis.cnorm p.m0 (Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (p.N ^ (-(1 : ℝ))) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨0, 0, fun p hp ↦ absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  obtain ⟨m0β, hm0β⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  obtain ⟨Mβ, hMβ⟩ : ∃ M : ℕ, M = Nat.ceil (1 / β ^ 2) := ⟨_, rfl⟩
  have hkM : m0β ≤ Mβ + 1 := by
    have h1 : (m0β : ℝ) ≤ 1 / (8 * β) := by
      rw [hm0β]
      have := Nat.floor_le (show 0 ≤ 1 / (8 * β) by positivity)
      have h2 : ((Nat.floor (1 / (8 * β)) - 10 : ℕ) : ℝ) ≤ (Nat.floor (1 / (8 * β)) : ℝ) := by
        norm_num
      linarith
    have h2 : 1 / (8 * β) ≤ 1 / β ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h3 : 1 / β ^ 2 ≤ (Mβ : ℝ) := by rw [hMβ]; exact Nat.le_ceil _
    have : (m0β : ℝ) ≤ Mβ + 1 := by linarith
    exact_mod_cast this
  obtain ⟨N₁, hUp⟩ := lemma48_bprime_recipe_aux_envUpTo g Pr β Cg
  have hC0 : ∀ j ∈ Finset.Icc 1 (Mβ + 1), ∃ C₀ : ℝ, ∀ (p : Layer.LayerParams), p.β = β → N₁ ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M + 1 →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m0β + 1) :=
    fun j hj ↦ hUp j (Finset.mem_Icc.mp hj).1 (m0β + 1)
  choose! C₀ hC₀ using hC0
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = 1 + ∑ j ∈ Finset.Icc 1 (Mβ + 1), |C₀ j| := ⟨_, rfl⟩
  have hCs1 : 1 ≤ Cs := by
    rw [hCs]; linarith [Finset.sum_nonneg
        (fun j (_ : j ∈ Finset.Icc 1 (Mβ + 1)) ↦ abs_nonneg (C₀ j))]
  obtain ⟨N₂, hEH⟩ := envHyp_of_envBound_ring g Pr β Cg
  obtain ⟨N₃, hST⟩ := sumTo_envHyp_ring g Pr β Cg
  obtain ⟨Cw, hCw0, hW⟩ := exists_smooth_radial_weight g Mβ m0β hkM (-3)
      (Or.inr (Or.inr rfl))
  have hR₀ := g.R₀_pos
  have hr₀ := g.r₀_pos
  obtain ⟨N₄, hN₄⟩ := Layer.polylog_absorb (max 2 (4 / g.R₀)) Cg (2 * β) (by linarith)
  obtain ⟨Kβ, hKβ⟩ : ∃ K : ℝ, K = ((2 : ℝ) ^ Mβ + 1) ^ 2 * (2 * 2 ^ (m0β + 1)) * 2 ^
      m0β * (2 * Cw) *
      (2 * ((Mβ : ℝ) + 1)) * 4096 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max (Kβ * Cs ^ 2 * g.r₀ ^ 3) (2 * Cs) + 1 := ⟨_, rfl⟩
  have hC1 : Kβ * Cs ^ 2 * g.r₀ ^ 3 ≤ C := by
    rw [hC]; linarith [le_max_left (Kβ * Cs ^ 2 * g.r₀ ^ 3) (2 * Cs)]
  have hC2 : 2 * Cs ≤ C := by rw [hC]; linarith [le_max_right (Kβ * Cs ^ 2 * g.r₀ ^ 3) (2 * Cs)]
  have hC0' : 0 ≤ C := by linarith
  obtain ⟨N₅, hN₅⟩ := Layer.polylog_absorb (C * g.r₀⁻¹ ^ 3) C (3 / 4) (by norm_num)
  refine ⟨max (max (max N₁ N₂) (max N₃ N₄)) (max N₅ (Real.exp 1)), C, ?_⟩
  intro p hp hN κ B R K Nprev hH hA j hj1 hjM t ht
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN₁, hN₂⟩, hN₃, hN₄'⟩, hN₅', hNe⟩ := hN
  have hm0 : p.m0 = m0β := by rw [hm0β]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe
  have hlog1 : 1 ≤ Real.log p.N := by rw [Real.le_log_iff_exp_le hNpos]; exact hNe
  have hlog0 : 0 < Real.log p.N := by linarith
  have hθpos : 0 < p.thetaPark := p.thetaPark_pos
  have hxc : g.NodeOK (B.xc t) := hH.wf.node_ok t ht
  have hph := hH.phase t ht
  have hℓpos : 0 < p.gammaStar * p.ell := hph.ℓ'_pos
  have hℓsmall : 2 * (p.gammaStar * p.ell) ≤ 1 ∧ 4 * (p.gammaStar * p.ell) ≤ g.R₀ := by
    have h1 : max 2 (4 / g.R₀) * Real.log p.N ^ Cg ≤ p.N ^ (2 * β) := hN₄ p.N hN₄'
    have hγP : p.gammaStar ≤ Real.log p.N ^ Cg := hH.gauge.gammaStar
    have hell : p.ell = p.N ^ (-(2 * p.β)) := rfl
    have hℓ : p.gammaStar * p.ell * p.N ^ (2 * β) ≤ Real.log p.N ^ Cg := by
      rw [hell, hp, mul_assoc, ← Real.rpow_add hNpos]; norm_num; exact hγP
    have ha : 0 < max 2 (4 / g.R₀) := lt_max_of_lt_left (by norm_num)
    have hkey : max 2 (4 / g.R₀) * (p.gammaStar * p.ell) ≤ 1 := by
      have hpow : 0 < p.N ^ (2 * β) := Real.rpow_pos_of_pos hNpos _
      have := mul_le_mul_of_nonneg_left hℓ ha.le
      have h2 : max 2 (4 / g.R₀) * (p.gammaStar * p.ell) * p.N ^ (2 * β) ≤ p.N ^ (2 * β) := by
        linarith
      exact le_of_mul_le_mul_right (by linarith) hpow
    constructor
    · have := mul_le_mul_of_nonneg_right (le_max_left 2 (4 / g.R₀)) hℓpos.le
      linarith
    · have := mul_le_mul_of_nonneg_right (le_max_right 2 (4 / g.R₀)) hℓpos.le
      have h3 : 4 / g.R₀ * (p.gammaStar * p.ell) ≤ 1 := this.trans hkey
      rw [div_mul_eq_mul_div, div_le_one hR₀] at h3
      exact h3
  obtain ⟨hℓ2, hℓ4⟩ := hℓsmall
  have hjI : j ∈ Finset.Icc 1 (Mβ + 1) := Finset.mem_Icc.mpr ⟨hj1, by omega⟩
  have hUpj : EnvBoundUpTo (pieces Pr p R Nprev) p κ B R (C₀ j) j (m0β + 1) :=
    hC₀ j hjI p hp hN₁ R K Nprev hH hA (by omega)
  have hPc := hEH p hp hN₂ R K Nprev hH (C₀ j) j (m0β + 1) hUpj
  have hSm := hST p hp hN₃ R K Nprev hH hA (C₀ j) j (m0β + 1) hUpj
  have hPB := piece_bands_ring Pr p R Nprev j hj1
  have hCj : |C₀ j| ≤ Cs := by
    rw [hCs]
    have := Finset.single_le_sum (f := fun i ↦ |C₀ i|) (fun _ _ ↦ abs_nonneg _) hjI
    linarith
  have hlam1 : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_pos])
  have hlam0 : 0 ≤ p.N ^ (2 * p.β) := by positivity
  have hGs0 : 0 ≤ Cs * Real.log p.N ^ Cs * (64 * p.thetaPark) := by positivity
  have hlogC : max 0 (C₀ j * Real.log p.N ^ C₀ j) ≤ Cs * Real.log p.N ^ Cs :=
    lemma48_bprime_recipe_aux_logMono hlog1 hCj
  have hGA : max 0 (C₀ j * Real.log p.N ^ C₀ j * envScale p R j t) ≤
      Cs * Real.log p.N ^ Cs * (64 * p.thetaPark) := by
    obtain ⟨he0, he2⟩ := lemma48_bprime_recipe_aux_envScale p R hA hN1 t ht j hj1
    refine max_le hGs0 ?_
    calc C₀ j * Real.log p.N ^ C₀ j * envScale p R j t
        ≤ max 0 (C₀ j * Real.log p.N ^ C₀ j) * envScale p R j t :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) he0
      _ ≤ Cs * Real.log p.N ^ Cs * (64 * p.thetaPark) := mul_le_mul hlogC he2 he0 (by positivity)
  have hGS : ∀ n ≤ j, (n : ℝ) * (max 0 (C₀ j * Real.log p.N ^ C₀ j) * envScale p R 1 t) ≤
      (Mβ : ℝ) * (Cs * Real.log p.N ^ Cs * (64 * p.thetaPark)) := by
    intro n hn
    obtain ⟨he0, he2⟩ := lemma48_bprime_recipe_aux_envScale p R hA hN1 t ht 1 le_rfl
    have hnM : (n : ℝ) ≤ Mβ := by exact_mod_cast (hn.trans (hM ▸ hjM))
    exact mul_le_mul hnM (mul_le_mul hlogC he2 he0 (by positivity)) (by positivity)
        (Nat.cast_nonneg _)
  have hAe : ∀ (l : ℕ) (s : Fin 2), ContDiff ℝ ∞ (((pieceFam Pr p R Nprev j) j).th.g l s t) ∧
      (∀ x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell),
        ((pieceFam Pr p R Nprev j) j).th.g l s t x = 0) ∧
      ∀ i ≤ m0β + 1, Analysis.cnormOn univ i (((pieceFam Pr p R Nprev j) j).th.g l s t) ≤
        ENNReal.ofReal (Cs * Real.log p.N ^ Cs * (64 * p.thetaPark) * (p.N ^ (2 * p.β)) ^ i) := by
    intro l s
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · obtain ⟨h1, h2, h3⟩ := lemma48_bprime_recipe_aux_zeroEnv (S := univ) hGs0 hlam0 _
          (hPB.2.2.2.2.1 s t)
      exact ⟨h1, fun x _ ↦ h2 x, fun i _ ↦ h3 i⟩
    · have E := (hPc.1 j hj1 le_rfl t ht l hl s).1
      refine ⟨E.smooth, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦
          hx (E.supp hm), fun i hi ↦ ?_⟩
      rw [Analysis.cnormOn_univ]
      exact (E.bound i hi).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hGA (by positivity)))
  have hSe : ∀ (l : ℕ) (s : Fin 2),
      ContDiff ℝ ∞ ((Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
        (sumTo (pieceFam Pr p R Nprev j) j).th).g l s t) ∧
      (∀ x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell),
        (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th).g l s t x = 0) ∧
      ∀ i ≤ m0β + 1, Analysis.cnormOn univ i
        ((Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th).g l s t) ≤
        ENNReal.ofReal (2 * ((Mβ : ℝ) * (Cs * Real.log p.N ^ Cs * (64 * p.thetaPark))) *
          (p.N ^ (2 * p.β)) ^ i) := by
    intro l s
    have hco : ∀ n ≤ j, ContDiff ℝ ∞ ((sumTo (pieceFam Pr p R Nprev j) n).th.coef l s t) ∧
        (∀ x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell),
          (sumTo (pieceFam Pr p R Nprev j) n).th.coef l s t x = 0) ∧
        ∀ i ≤ m0β + 1, Analysis.cnormOn univ i
          ((sumTo (pieceFam Pr p R Nprev j) n).th.coef l s t) ≤
          ENNReal.ofReal ((Mβ : ℝ) * (Cs * Real.log p.N ^ Cs * (64 * p.thetaPark)) *
            (p.N ^ (2 * p.β)) ^ i) := by
      intro n hn
      have hG0 : 0 ≤ (Mβ : ℝ) * (Cs * Real.log p.N ^ Cs * (64 * p.thetaPark)) := by positivity
      by_cases hL : l ≤ (sumTo (pieceFam Pr p R Nprev j) n).th.L
      · have ec : (sumTo (pieceFam Pr p R Nprev j) n).th.coef l s t =
            (sumTo (pieceFam Pr p R Nprev j) n).th.g l s t := by
          funext x; simp [Analysis.Pres.coef, hL]
        rw [ec]
        rcases Nat.eq_zero_or_pos l with rfl | hl
        · obtain ⟨h1, h2, h3⟩ := lemma48_bprime_recipe_aux_zeroEnv (S := univ) hG0 hlam0 _
              ((hSm n hn t ht).1 s).1
          exact ⟨h1, fun x _ ↦ h2 x, fun i _ ↦ h3 i⟩
        · have E := ((hSm n hn t ht).2.2 l hl s).1
          refine ⟨E.smooth, fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hm ↦
              hx (E.supp hm), fun i hi ↦ ?_⟩
          rw [Analysis.cnormOn_univ]
          exact (E.bound i hi).trans
              (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hGS n hn) (by positivity)))
      · have ec : (sumTo (pieceFam Pr p R Nprev j) n).th.coef l s t = fun _ ↦ 0 := by
          funext x; simp [Analysis.Pres.coef, hL]
        obtain ⟨h1, h2, h3⟩ := lemma48_bprime_recipe_aux_zeroEnv (S := univ) hG0 hlam0 _ ec
        exact ⟨h1, fun x _ ↦ h2 x, fun i _ ↦ h3 i⟩
    have e :
        (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th).g l s t = fun x ↦
        (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th.coef l s t x +
        (sumTo (pieceFam Pr p R Nprev j) j).th.coef l s t x := rfl
    obtain ⟨a1, a2, a3⟩ := hco (j - 1) (Nat.sub_le _ _)
    obtain ⟨b1, b2, b3⟩ := hco j le_rfl
    rw [e]
    refine ⟨a1.add b1, fun x hx ↦ by
      change _ + _ = (0 : ℝ); rw [a2 x hx, b2 x hx, add_zero], fun i hi ↦ ?_⟩
    have := Evolution.cnormOn_add_le isOpen_univ a1.contDiffOn b1.contDiffOn (by positivity)
        (by positivity)
        (a3 i hi) (b3 i hi)
    exact this.trans (le_of_eq (by ring_nf))
  have hGSs0 : 0 ≤ 2 * ((Mβ : ℝ) * (Cs * Real.log p.N ^ Cs * (64 * p.thetaPark))) := by positivity
  obtain ⟨Pb, hPb⟩ : ∃ Pb : ℝ, Pb = 2 ^ (m0β + 1) * (Cs * Real.log p.N ^ Cs * (64 * p.thetaPark)) *
      (2 * ((Mβ : ℝ) * (Cs * Real.log p.N ^ Cs * (64 * p.thetaPark)))) * (p.N ^ (2 * p.β)) ^
        (m0β + 1) := ⟨_, rfl⟩
  have hPb0 : 0 ≤ Pb := by rw [hPb]; positivity
  have hprod : ∀ (l₁ l₂ : ℕ) (s : Fin 2),
      ContDiff ℝ ∞ (fun x ↦ ((pieceFam Pr p R Nprev j) j).th.g l₁ s t x *
        (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ s t x) ∧
      Analysis.cnormOn univ (m0β + 1) (fun x ↦
        ((pieceFam Pr p R Nprev j) j).th.g l₁ s t x *
        (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ s t x) ≤ ENNReal.ofReal Pb := by
    intro l₁ l₂ s
    refine ⟨(hAe l₁ s).1.mul (hSe l₂ s).1, ?_⟩
    rw [hPb]
    exact Layer.cnormOn_mul_le_graded isOpen_univ (hAe l₁ s).1.contDiffOn (hSe l₂ s).1.contDiffOn
        hGs0 hGSs0 hlam1
      (fun i hi ↦ (hAe l₁ s).2.2 i hi) (fun i hi ↦ (hSe l₂ s).2.2 i hi)
  have hmul :
      (Analysis.Pres.mul ((pieceFam Pr p R Nprev j) j).th
        (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th)).g 0 1 t = fun x ↦
      ∑ l₁ ∈ Finset.range (((pieceFam Pr p R Nprev j) j).th.L + 1),
      ∑ l₂ ∈ Finset.range ((Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
        (sumTo (pieceFam Pr p R Nprev j) j).th).L + 1),
      ((if l₁ + l₂ =
        0 then (((pieceFam Pr p R Nprev j) j).th.g l₁ 1 t x *
                (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                  (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 1 t x -
                ((pieceFam Pr p R Nprev j) j).th.g l₁ 0 t x *
                (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                  (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 0 t x) / 2 else 0) +
        (if ((l₁ : ℤ) - l₂).natAbs =
          0 then (((pieceFam Pr p R Nprev j) j).th.g l₁ 1 t x *
                  (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                    (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 1 t x +
                  ((pieceFam Pr p R Nprev j) j).th.g l₁ 0 t x *
                  (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                    (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 0 t x) / 2
          else 0)) := by rfl
  have hterm : ∀ l₁ l₂ : ℕ, ContDiffOn ℝ ∞ (fun x ↦
      (if l₁ + l₂ =
        0 then (((pieceFam Pr p R Nprev j) j).th.g l₁ 1 t x *
                (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                  (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 1 t x -
                ((pieceFam Pr p R Nprev j) j).th.g l₁ 0 t x *
                (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                  (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 0 t x) / 2 else 0) +
        (if ((l₁ : ℤ) - l₂).natAbs =
          0 then (((pieceFam Pr p R Nprev j) j).th.g l₁ 1 t x *
                  (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                    (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 1 t x +
                  ((pieceFam Pr p R Nprev j) j).th.g l₁ 0 t x *
                  (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                    (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 0 t x) / 2
          else 0)) univ ∧
      Analysis.cnormOn univ (m0β + 1) (fun x ↦
      (if l₁ + l₂ =
        0 then (((pieceFam Pr p R Nprev j) j).th.g l₁ 1 t x *
                (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                  (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 1 t x -
                ((pieceFam Pr p R Nprev j) j).th.g l₁ 0 t x *
                (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                  (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 0 t x) / 2 else 0) +
        (if ((l₁ : ℤ) - l₂).natAbs =
          0 then (((pieceFam Pr p R Nprev j) j).th.g l₁ 1 t x *
                  (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                    (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 1 t x +
                  ((pieceFam Pr p R Nprev j) j).th.g l₁ 0 t x *
                  (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                    (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 0 t x) / 2
          else 0)) ≤ ENNReal.ofReal (Pb + Pb) := by
    intro l₁ l₂
    obtain ⟨c1, b1⟩ := hprod l₁ l₂ 1
    obtain ⟨c0, b0⟩ := hprod l₁ l₂ 0
    have hd : Analysis.cnormOn univ (m0β + 1)
        (fun x ↦
          (((pieceFam Pr p R Nprev j) j).th.g l₁ 1 t x *
            (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
              (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 1 t x -
            ((pieceFam Pr p R Nprev j) j).th.g l₁ 0 t x *
            (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
              (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 0 t x) / 2) ≤
          ENNReal.ofReal Pb := by
      have h := Evolution.cnormOn_sub_le isOpen_univ c1.contDiffOn c0.contDiffOn hPb0 hPb0 b1 b0
      have h2 := Evolution.cnormOn_const_mul_le (1 / 2 : ℝ) h
      have e :
          (fun x ↦
            (((pieceFam Pr p R Nprev j) j).th.g l₁ 1 t x *
              (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 1 t x -
              ((pieceFam Pr p R Nprev j) j).th.g l₁ 0 t x *
              (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 0 t x) / 2) =
          fun x ↦ (1 / 2 : ℝ) * (((pieceFam Pr p R Nprev j) j).th.g l₁ 1 t x *
            (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
              (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 1 t x -
            ((pieceFam Pr p R Nprev j) j).th.g l₁ 0 t x *
            (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
              (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 0 t x) := by
        cas
      rw [e]
      refine h2.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    have hs : Analysis.cnormOn univ (m0β + 1)
        (fun x ↦
          (((pieceFam Pr p R Nprev j) j).th.g l₁ 1 t x *
            (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
              (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 1 t x +
            ((pieceFam Pr p R Nprev j) j).th.g l₁ 0 t x *
            (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
              (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 0 t x) / 2) ≤
          ENNReal.ofReal Pb := by
      have h := Evolution.cnormOn_add_le isOpen_univ c1.contDiffOn c0.contDiffOn hPb0 hPb0 b1 b0
      have h2 := Evolution.cnormOn_const_mul_le (1 / 2 : ℝ) h
      have e :
          (fun x ↦
            (((pieceFam Pr p R Nprev j) j).th.g l₁ 1 t x *
              (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 1 t x +
              ((pieceFam Pr p R Nprev j) j).th.g l₁ 0 t x *
              (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 0 t x) / 2) =
          fun x ↦ (1 / 2 : ℝ) * (((pieceFam Pr p R Nprev j) j).th.g l₁ 1 t x *
            (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
              (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 1 t x +
            ((pieceFam Pr p R Nprev j) j).th.g l₁ 0 t x *
            (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
              (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 0 t x) := by
        cas
      rw [e]
      refine h2.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
    obtain ⟨i1c, i1b⟩ := lemma48_bprime_recipe_aux_ite (P := l₁ + l₂ = 0) hPb0
      ((c1.sub c0).div_const 2).contDiffOn hd
    obtain ⟨i2c, i2b⟩ := lemma48_bprime_recipe_aux_ite (P := ((l₁ : ℤ) - l₂).natAbs = 0) hPb0
      ((c1.add c0).div_const 2).contDiffOn hs
    exact ⟨i1c.add i2c, Evolution.cnormOn_add_le isOpen_univ i1c i2c hPb0 hPb0 i1b i2b⟩
  have hLA : (((pieceFam Pr p R Nprev j) j).th.L : ℝ) + 1 ≤ 2 ^ Mβ + 1 := by
    have h1 : ((pieceFam Pr p R Nprev j) j).th.L ≤ 2 ^ j := hPB.1
    have h2 : 2 ^ j ≤ 2 ^ Mβ := Nat.pow_le_pow_right (by norm_num) (hM ▸ hjM)
    have : (((pieceFam Pr p R Nprev j) j).th.L : ℝ) ≤ 2 ^ Mβ := by exact_mod_cast h1.trans h2
    linarith
  have hLS :
      ((Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
        (sumTo (pieceFam Pr p R Nprev j) j).th).L : ℝ) + 1 ≤ 2 ^ Mβ + 1 := by
    have h1 : (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th.L ≤ 2 ^ (j - 1) :=
      (hSm (j - 1) (Nat.sub_le _ _) t ht).2.1.1
    have h2 : (sumTo (pieceFam Pr p R Nprev j) j).th.L ≤ 2 ^ j := (hSm j le_rfl t ht).2.1.1
    have h3 : 2 ^ (j - 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    have h4 : 2 ^ j ≤ 2 ^ Mβ := Nat.pow_le_pow_right (by norm_num) (hM ▸ hjM)
    have h5 :
        (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th).L ≤ 2 ^ Mβ := by
      change max _ _ ≤ _
      exact max_le ((h1.trans h3).trans h4) (h2.trans h4)
    have :
        ((Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th).L : ℝ) ≤ 2 ^ Mβ := by exact_mod_cast h5
    linarith
  have hMulC :
      ContDiff ℝ ∞
      ((Analysis.Pres.mul ((pieceFam Pr p R Nprev j) j).th
        (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th)).g 0 1 t) := by
    rw [hmul]
    exact ContDiff.sum fun l₁ _ ↦ ContDiff.sum fun l₂ _ ↦ contDiffOn_univ.mp (hterm l₁ l₂).1
  have hMulB : Analysis.cnormOn univ (m0β + 1)
      ((Analysis.Pres.mul ((pieceFam Pr p R Nprev j) j).th
        (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th)).g 0 1 t) ≤
      ENNReal.ofReal (((2 : ℝ) ^ Mβ + 1) ^ 2 * (Pb + Pb)) := by
    rw [hmul]
    have hin : ∀ l₁ ∈ Finset.range (((pieceFam Pr p R Nprev j) j).th.L + 1),
        Analysis.cnormOn univ (m0β + 1) (fun x ↦
        ∑ l₂ ∈ Finset.range ((Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th).L + 1),
        ((if l₁ + l₂ =
          0 then (((pieceFam Pr p R Nprev j) j).th.g l₁ 1 t x *
                  (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                    (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 1 t x -
                  ((pieceFam Pr p R Nprev j) j).th.g l₁ 0 t x *
                  (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                    (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 0 t x) / 2 else 0) +
          (if ((l₁ : ℤ) - l₂).natAbs =
            0 then (((pieceFam Pr p R Nprev j) j).th.g l₁ 1 t x *
                    (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                      (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 1 t x +
                    ((pieceFam Pr p R Nprev j) j).th.g l₁ 0 t x *
                    (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
                      (sumTo (pieceFam Pr p R Nprev j) j).th).g l₂ 0 t x) / 2
            else 0))) ≤ ENNReal.ofReal (∑ _ ∈ Finset.range ((Analysis.Pres.add
              (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
              (sumTo (pieceFam Pr p R Nprev j) j).th).L + 1), (Pb + Pb)) := fun l₁ _ ↦
      Evolution.cnormOn_sum_le isOpen_univ _ _ (fun l₂ _ ↦ (hterm l₁ l₂).1) _
        (fun _ _ ↦ by positivity)
        (fun l₂ _ ↦ (hterm l₁ l₂).2)
    have hout :=
      Evolution.cnormOn_sum_le isOpen_univ (Finset.range (((pieceFam Pr p R Nprev j) j).th.L + 1)) _
      (fun l₁ _ ↦ ContDiffOn.sum fun l₂ _ ↦ (hterm l₁ l₂).1) _ (fun _ _ ↦ by positivity) hin
    refine hout.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    have h2 : 0 ≤ Pb + Pb := by positivity
    calc ((((pieceFam Pr p R Nprev j) j).th.L : ℝ) + 1) *
          ((((Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
            (sumTo (pieceFam Pr p R Nprev j) j).th).L : ℝ) + 1) * (Pb + Pb))
        ≤ (2 ^ Mβ + 1) * ((2 ^ Mβ + 1) * (Pb + Pb)) :=
          mul_le_mul hLA (mul_le_mul_of_nonneg_right hLS h2) (by positivity) (by positivity)
      _ = _ := by ring
  have hMulZ : ∀ x ∉ Metric.ball (0 : R2) (p.gammaStar * p.ell),
      (Analysis.Pres.mul ((pieceFam Pr p R Nprev j) j).th
        (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th)).g 0 1 t x = 0 := by
    intro x hx
    rw [hmul]
    refine Finset.sum_eq_zero fun l₁ _ ↦ Finset.sum_eq_zero fun l₂ _ ↦ ?_
    simp only [(hAe l₁ 1).2.1 x hx, (hAe l₁ 0).2.1 x hx, zero_mul, sub_zero,
        add_zero, zero_div, ite_self]
  have hG :
      (Layer.presGrad R.X p.N 0 (Analysis.Pres.mul ((pieceFam Pr p R Nprev j) j).th
        (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th))).g 0 1 t = fun x ↦
      pd 0
      ((Analysis.Pres.mul ((pieceFam Pr p R Nprev j) j).th
        (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th)).g 0 1 t) x := by
    funext x
    simp [Layer.presGrad, show ((1 : Fin 2) = 0) = False by decide]
  have hGC : ContDiff ℝ ∞ (fun x ↦
      pd 0
      ((Analysis.Pres.mul ((pieceFam Pr p R Nprev j) j).th
        (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th)).g 0 1 t) x) :=
    contDiff_top_partialDeriv (i := 0) hMulC
  have hGB : Analysis.cnormOn univ m0β (fun x ↦
      pd 0
      ((Analysis.Pres.mul ((pieceFam Pr p R Nprev j) j).th
        (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th)).g 0 1 t) x) ≤
      ENNReal.ofReal (((2 : ℝ) ^ Mβ + 1) ^ 2 * (Pb + Pb)) :=
    (Evolution.cnormOn_partialDeriv_le m0β _ 0).trans hMulB
  have hcl : IsClosed (Metric.closedBall (0 : R2) (p.gammaStar * p.ell)) :=
    Metric.isClosed_closedBall
  have hMulT :
      tsupport
      ((Analysis.Pres.mul ((pieceFam Pr p R Nprev j) j).th
        (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th)).g 0 1 t) ⊆
      Metric.closedBall (0 : R2) (p.gammaStar * p.ell) :=
    closure_minimal (fun x hx ↦ by_contra fun h' ↦ (Function.mem_support.mp hx)
      (hMulZ x fun hm ↦ h' (Metric.ball_subset_closedBall hm))) hcl
  have hGZ : ∀ x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell),
      pd 0
      ((Analysis.Pres.mul ((pieceFam Pr p R Nprev j) j).th
        (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th)).g 0 1 t) x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦
      hx (((PDE.tsupport_partialDeriv_subset 0).trans hMulT) hm)
  obtain ⟨W, hWs, _, hWT, hWb, hWrem⟩ := hW (B.xc t) hxc (p.gammaStar * p.ell) hℓpos hℓ2 hℓ4
  have e3 : (fun y ↦ g.radN (B.xc t) y ^ (-3 : ℤ)) = fun x ↦ (B.rad t x ^ 3)⁻¹ := by rfl
  have hPM : B.PMinvR3 p.M t = Analysis.taylorTrunc Mβ W := by
    rw [hWT, e3, hM]
    rfl
  have hS2 : IsOpen (Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell))) := Metric.isOpen_ball
  have hTs : ContDiff ℝ ∞ (Analysis.taylorTrunc Mβ W) := Layer.brace_split_aux_taylor _ _
  have hJ1 : Analysis.cnormOn (Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell))) m0β W ≤
      ENNReal.ofReal Cw :=
    (Analysis.cnormOn_mono_set (Metric.ball_subset_ball (by linarith)) m0β W).trans (hWb m0β hkM)
  have hJ2 : Analysis.cnormOn (Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell))) m0β
      (fun x ↦ W x - Analysis.taylorTrunc Mβ W x) ≤ ENNReal.ofReal Cw := by
    refine Analysis.cnormOn_le_of_forall fun v hv y hy ↦ ?_
    refine (hWrem v hv y hy).trans ?_
    have ha : 0 < 2 * (p.gammaStar * p.ell) := by linarith
    have hk : v.length ≤ Mβ + 1 := hv.trans hkM
    have : (2 * (p.gammaStar * p.ell)) ^ (Mβ + 1) * ((2 * (p.gammaStar * p.ell))⁻¹) ^
        v.length ≤ 1 := by
      rw [inv_pow, ← pow_sub₀ _ ha.ne' hk]
      exact pow_le_one₀ ha.le hℓ2
    calc Cw * (2 * (p.gammaStar * p.ell)) ^ (Mβ + 1) * (2 * (p.gammaStar * p.ell))⁻¹ ^ v.length
        = Cw * ((2 * (p.gammaStar * p.ell)) ^ (Mβ + 1) *
          ((2 * (p.gammaStar * p.ell))⁻¹) ^ v.length) := by ring
      _ ≤ Cw * 1 := mul_le_mul_of_nonneg_left this hCw0
      _ = Cw := mul_one _
  have hJ : Analysis.cnormOn (Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell))) m0β
      (fun x ↦ -B.PMinvR3 p.M t x) ≤
      ENNReal.ofReal (Cw + Cw) := by
    have h := Evolution.cnormOn_sub_le hS2 hWs.contDiffOn (hWs.sub hTs).contDiffOn hCw0 hCw0 hJ1 hJ2
    have e : (fun x ↦ W x - (W x - Analysis.taylorTrunc Mβ W x)) = Analysis.taylorTrunc Mβ W := by
      funext x; ring
    rw [e] at h
    have h2 := Evolution.cnormOn_const_mul_le (-1 : ℝ) h
    rw [hPM]
    refine (le_of_eq ?_).trans (h2.trans (le_of_eq ?_))
    · congr 1; funext x; ring
    · rw [abs_neg, abs_one, one_mul]
  have hQ : Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev j) j t =
      fun x ↦ -B.PMinvR3 p.M t x *
        pd 0
        ((Analysis.Pres.mul ((pieceFam Pr p R Nprev j) j).th
          (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
            (sumTo (pieceFam Pr p R Nprev j) j).th)).g 0 1 t) x := by
    funext x
    change -B.PMinvR3 p.M t x *
        (Layer.presGrad R.X p.N 0 (Analysis.Pres.mul ((pieceFam Pr p R Nprev j) j).th
          (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
            (sumTo (pieceFam Pr p R Nprev j) j).th))).g 0 1 t x = _
    rw [hG]
  have hQB : Analysis.cnormOn (Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell))) m0β
      (fun x ↦ -B.PMinvR3 p.M t x *
        pd 0
        ((Analysis.Pres.mul ((pieceFam Pr p R Nprev j) j).th
          (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
            (sumTo (pieceFam Pr p R Nprev j) j).th)).g 0 1 t) x) ≤
      ENNReal.ofReal (2 ^ m0β * (Cw + Cw) * (((2 : ℝ) ^ Mβ + 1) ^ 2 * (Pb + Pb))) :=
    Evolution.cnormOn_mul_le hS2 (hTs.neg.contDiffOn.congr fun x _ ↦ by rw [hPM]) hGC.contDiffOn
      (by positivity)
      (by positivity) hJ ((Analysis.cnormOn_mono_set (subset_univ _) m0β _).trans hGB)
  have hloc : Analysis.cnorm m0β (fun x ↦
      -B.PMinvR3 p.M t x * pd 0
      ((Analysis.Pres.mul ((pieceFam Pr p R Nprev j) j).th
        (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
          (sumTo (pieceFam Pr p R Nprev j) j).th)).g 0 1 t) x) =
      Analysis.cnormOn (Metric.ball (0 : R2) (2 * (p.gammaStar * p.ell))) m0β
        (fun x ↦ -B.PMinvR3 p.M t x *
          pd 0
          ((Analysis.Pres.mul ((pieceFam Pr p R Nprev j) j).th
            (Analysis.Pres.add (sumTo (pieceFam Pr p R Nprev j) (j - 1)).th
              (sumTo (pieceFam Pr p R Nprev j) j).th)).g 0 1 t) x) := by
    refine Evolution.cnorm_eq_cnormOn_ball_of_vanish (ρ := p.gammaStar * p.ell) (by linarith)
        (fun x hx ↦ ?_) m0β
    have hx' : x ∉ Metric.closedBall (0 : R2) (p.gammaStar * p.ell) := fun h ↦ by
      rw [mem_closedBall_zero_iff] at h; linarith
    rw [hGZ x hx', mul_zero]
  have hexp : 2 * p.β * ((p.m0 : ℝ) + 1) ≤ 1 / 4 - 18 * p.β := bprime_exponent p
  rw [hm0] at hexp
  have hθ2 : p.thetaPark ^ 2 = p.N ^ ((-1 + p.β) * 2) := by
    unfold Layer.LayerParams.thetaPark; rw [Real.rpow_mul hNpos.le]; norm_cast
  have hN2 : (p.N ^ (2 * p.β)) ^ (m0β + 1) = p.N ^ (2 * p.β * ((m0β : ℝ) + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_cast
  have hNexp : p.thetaPark ^ 2 * (p.N ^ (2 * p.β)) ^ (m0β + 1) ≤
      p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) := by
    rw [hθ2, hN2, ← Real.rpow_add hNpos]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hL2 : (Real.log p.N ^ Cs) ^ 2 = Real.log p.N ^ (2 * Cs) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0.le]; norm_cast; ring_nf
  have hLC : Real.log p.N ^ (2 * Cs) ≤ Real.log p.N ^ C :=
    Real.rpow_le_rpow_of_exponent_le hlog1 hC2
  have hTB : 2 ^ m0β * (Cw + Cw) * (((2 : ℝ) ^ Mβ + 1) ^ 2 * (Pb + Pb)) ≤
      Kβ * Cs ^ 2 * Real.log p.N ^ (2 * Cs) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) := by
    have hM1 : (Mβ : ℝ) ≤ (Mβ : ℝ) + 1 := by linarith
    have e1 : 2 ^ m0β * (Cw + Cw) * (((2 : ℝ) ^ Mβ + 1) ^ 2 * (Pb + Pb)) =
        (((2 : ℝ) ^ Mβ + 1) ^ 2 * (2 * 2 ^ (m0β + 1)) * 2 ^ m0β * (2 * Cw) *
          (2 * (Mβ : ℝ)) * 4096) * Cs ^ 2 *
          (Real.log p.N ^ Cs) ^ 2 * (p.thetaPark ^ 2 * (p.N ^ (2 * p.β)) ^ (m0β + 1)) := by
      rw [hPb]; ring
    rw [e1, hL2, hKβ]
    calc (((2 : ℝ) ^ Mβ + 1) ^ 2 * (2 * 2 ^ (m0β + 1)) * 2 ^ m0β * (2 * Cw) *
          (2 * (Mβ : ℝ)) * 4096) * Cs ^ 2 *
          Real.log p.N ^ (2 * Cs) * (p.thetaPark ^ 2 * (p.N ^ (2 * p.β)) ^ (m0β + 1))
        ≤ (((2 : ℝ) ^ Mβ + 1) ^ 2 * (2 * 2 ^ (m0β + 1)) * 2 ^ m0β * (2 * Cw) *
          (2 * ((Mβ : ℝ) + 1)) * 4096) * Cs ^ 2 *
          Real.log p.N ^ (2 * Cs) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) := by
          gcongr
      _ = _ := by ring
  have hfirst : 2 ^ m0β * (Cw + Cw) * (((2 : ℝ) ^ Mβ + 1) ^ 2 * (Pb + Pb)) ≤
      C * Real.log p.N ^ C * g.r₀⁻¹ ^ 3 * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) := by
    refine hTB.trans ?_
    have hr3 : g.r₀ ^ 3 * g.r₀⁻¹ ^ 3 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hr₀.ne', one_pow]
    calc Kβ * Cs ^ 2 * Real.log p.N ^ (2 * Cs) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)
        = (Kβ * Cs ^ 2 * g.r₀ ^ 3) * Real.log p.N ^ (2 * Cs) *
          (g.r₀⁻¹ ^ 3 * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)) := by
          rw [show (Kβ * Cs ^ 2 * g.r₀ ^ 3) * Real.log p.N ^ (2 * Cs) *
              (g.r₀⁻¹ ^ 3 * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β))
            = Kβ * Cs ^ 2 * Real.log p.N ^ (2 * Cs) * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β) *
              (g.r₀ ^ 3 * g.r₀⁻¹ ^ 3) by ring,
            hr3, mul_one]
      _ ≤ C * Real.log p.N ^ C * (g.r₀⁻¹ ^ 3 * p.N ^ (-(7 / 4 : ℝ) - 16 * p.β)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hC1 hLC (Real.rpow_nonneg hlog0.le _) hC0'
      _ = _ := by ring
  rw [hQ, hm0, hloc]
  have hA1 := hQB.trans (ENNReal.ofReal_le_ofReal hfirst)
  refine ⟨hA1, hA1.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact lemma48_bprime_recipe_aux_absorb hN1 p.β_pos (hN₅ p.N hN₅')

end EulerBlowup.Ring.Layer
