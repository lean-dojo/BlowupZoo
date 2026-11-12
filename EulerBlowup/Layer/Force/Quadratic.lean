/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import EulerBlowup.Layer.Recipe.RowsG5O12.QuadraticSources
import EulerBlowup.Layer.Velocity.Bounds

import EulerBlowup.Layer.Force.Quadratic.Bilinear
public import EulerBlowup.Layer.Force.LastPiece

/-!
# Lemma 4.8 (c) on the ring

Lemma 4.8 (c): the quadratic vorticity part `FgO_quad` of the good force is small in the norm of
the layer (`cnorm_quad_vorticity_le_ring`). The zero-mode parts of the quadratic vorticity term
(`s_lit3_1c_aux_coreQuad`) and of the quadratic stretching term
(`lemma48_c_ring_s_cyl_8_aux_stretch`) are bounded separately, with the Taylor truncation of
`1 / r` at an admissible node (`lemma48_c_ring_s_cyl_8_aux_PMinv`). The bilinear term at zero is
in `EulerBlowup.Layer.Force.Quadratic.Bilinear`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)
namespace EulerBlowup.Ring.Layer
open BoussinesqBlowup PDE
variable {g : RingGeom}

/-- Arithmetic step of Lemma 4.8 (c): the product of the factor bounds of the quadratic term is at
most an explicit constant times `(log N) ^ (Cg eq + 2 Cs) sq² N ^ (-3/4 - 16 β)`. -/
private theorem lemma48_c_ring_s_cyl_8_aux_arith64 (N G b Cq Cs sq E1 lgN β Cg c₁ c₂ : ℝ)
    (eq k Mβ L : ℕ) (Cp : ℝ)
    (hN : 1 ≤ N) (hb0 : 0 ≤ b) (hbG : b ≤ 2 * G) (hCq : 0 ≤ Cq) (hCs : 1 ≤ Cs)
    (hsq : 0 ≤ sq) (hE0 : 0 ≤ E1) (hE : E1 ≤ 64 * N ^ (-1 + β)) (hlg : 1 ≤ lgN)
    (hGdef : G = lgN ^ Cg)
    (hCp0 : 0 ≤ Cp) (hCp : Cp ≤ Cs * lgN ^ Cs) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc : c₁ * c₂ ≤ Mβ)
    (hβ : 0 < β) (hk : (k : ℝ) ≤ 1 / (8 * β) - 10) :
    Cq * b ^ eq * ((N * sq * (c₁ * (Cp * E1))) * (N * sq * (c₂ * (Cp * E1)) * L) *
      ((L : ℝ) + 1) ^ 3 / N *
        (N ^ (2 * β)) ^ (k + 1)) ≤
      (Cq * 2 ^ eq * (Cs ^ 2 * ((Mβ : ℝ) * ((L : ℝ) * (((L : ℝ) + 1) ^ 3 * 4096))))) * lgN ^
        (Cg * eq + 2 * Cs) *
        (sq * sq) * N ^ (-(3 / 4 : ℝ) - 16 * β) := by
  have hN0 : 0 < N := by linarith
  have hlg0 : 0 ≤ lgN := by linarith
  have hNpow : N * (E1 * E1) * (N ^ (2 * β)) ^ (k + 1) ≤ 4096 * N ^ (-(3 / 4 : ℝ) - 16 * β) := by
    have hEE : E1 * E1 ≤ (64 * N ^ (-1 + β)) * (64 * N ^ (-1 + β)) :=
      mul_le_mul hE hE hE0 (by positivity)
    have hlam : (N ^ (2 * β)) ^ (k + 1) = N ^ (2 * β * ((k : ℝ) + 1)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; push_cast; ring_nf
    rw [hlam]
    calc N * (E1 * E1) * N ^ (2 * β * ((k : ℝ) + 1))
        ≤ N * ((64 * N ^ (-1 + β)) * (64 * N ^ (-1 + β))) * N ^ (2 * β * ((k : ℝ) + 1)) := by gcongr
      _ = 4096 * (N ^ (1 : ℝ) * N ^ (-1 + β) * N ^ (-1 + β) * N ^ (2 * β * ((k : ℝ) + 1))) := by cas
      _ = 4096 * N ^ ((1 : ℝ) + (-1 + β) + (-1 + β) + 2 * β * ((k : ℝ) + 1)) := by cas
      _ ≤ 4096 * N ^ (-(3 / 4 : ℝ) - 16 * β) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN ?_) (by norm_num)
          have h2 : 2 * β * (k : ℝ) ≤ 1 / 4 - 20 * β := by
            have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 2 * β)
            have e : 2 * β * (1 / (8 * β) - 10) = 1 / 4 - 20 * β := by field_simp; ring
            linarith
          nlinarith
  have hbpow : b ^ eq ≤ 2 ^ eq * lgN ^ (Cg * eq) := by
    calc b ^ eq ≤ (2 * G) ^ eq := pow_le_pow_left₀ hb0 hbG eq
      _ = 2 ^ eq * lgN ^ (Cg * eq) := by
          rw [mul_pow, hGdef, ← Real.rpow_natCast (lgN ^ Cg), ← Real.rpow_mul hlg0]
  have hCp2 : Cp * Cp ≤ Cs ^ 2 * lgN ^ (2 * Cs) := by
    calc Cp * Cp ≤ (Cs * lgN ^ Cs) * (Cs * lgN ^ Cs) := mul_le_mul hCp hCp hCp0 (by positivity)
      _ = Cs ^ 2 * (lgN ^ Cs * lgN ^ Cs) := by ring
      _ = Cs ^ 2 * lgN ^ (2 * Cs) := by rw [← Real.rpow_add (by linarith)]; ring_nf
  have e : Cq * b ^ eq * ((N * sq * (c₁ * (Cp * E1))) * (N * sq * (c₂ * (Cp * E1)) * L) *
      ((L : ℝ) + 1) ^ 3 / N *
        (N ^ (2 * β)) ^ (k + 1)) =
      Cq * b ^ eq * (Cp * Cp) * (c₁ * c₂) * (L : ℝ) * ((L : ℝ) + 1) ^ 3 * (sq * sq) *
        (N * (E1 * E1) * (N ^ (2 * β)) ^ (k + 1)) * (N / N) := by ring
  rw [e, div_self hN0.ne', mul_one]
  calc Cq * b ^ eq * (Cp * Cp) * (c₁ * c₂) * (L : ℝ) * ((L : ℝ) + 1) ^ 3 * (sq * sq) *
        (N * (E1 * E1) * (N ^ (2 * β)) ^ (k + 1))
      ≤ Cq * (2 ^ eq * lgN ^ (Cg * eq)) * (Cs ^ 2 * lgN ^ (2 * Cs)) * (Mβ : ℝ) * (L : ℝ) *
        ((L : ℝ) + 1) ^ 3 * (sq * sq) *
          (4096 * N ^ (-(3 / 4 : ℝ) - 16 * β)) := by
        gcongr
    _ = (Cq * 2 ^ eq * (Cs ^ 2 * ((Mβ : ℝ) * ((L : ℝ) * (((L : ℝ) + 1) ^ 3 * 4096))))) *
        (lgN ^ (Cg * eq) * lgN ^ (2 * Cs)) *
          (sq * sq) * N ^ (-(3 / 4 : ℝ) - 16 * β) := by ring
    _ = _ := by rw [← Real.rpow_add (by linarith)]

/-- Envelope hypotheses pass from the two envelopes of a mode to its trigonometric recombination
`Layer.omToTrig`. -/
private theorem s_lit3_1c_aux_omToTrig {rg : RingGeom} {P : Analysis.Pres} {t : ℝ} {l : ℕ}
    {ℓ' G lam Nl : ℝ} {imax : ℕ}
    (h0 : EnvHypRing rg (P.g l 0 t) ℓ' G lam Nl imax)
    (h1 : EnvHypRing rg (P.g l 1 t) ℓ' G lam Nl imax) :
    ∀ s : Fin 2, EnvHypRing rg ((Layer.omToTrig P).g l s t) ℓ' G lam Nl imax := by
  intro s
  have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
  rcases hs with rfl | rfl
  · have hfun : (Layer.omToTrig P).g l 0 t = fun x ↦ (-1) * P.g l 1 t x := by
      funext x; change (if (0 : Fin 2) = 0 then -P.g l 1 t x else P.g l 0 t x) = _; simp
    rw [hfun]
    refine ⟨contDiff_const.mul h1.smooth, ?_, h1.G0_nonneg, h1.r0inv_le_lam, h1.lam_le,
        h1.lam_ell, fun i hi ↦ ?_⟩
    · exact (Layer.tsupport_subset_tsupport_of_eq_zero (g := P.g l 1 t) fun y hy ↦ by
        rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]).trans h1.supp
    · exact (Layer.cnorm_const_mul_le_of_abs_le_one _ (by norm_num)).trans (h1.bound i hi)
  · have hfun : (Layer.omToTrig P).g l 1 t = P.g l 0 t := by rfl
    rw [hfun]; exact h0

/-- The model-velocity presentation vanishes outside any closed set outside which the source
presentation vanishes. -/
private theorem s_lit3_1c_aux_VM (rg : RingGeom) (xc : ℝ → R2) (Xt : ℝ → R2 → ℝ) (t : ℝ)
    (hxc : rg.NodeOK (xc t))
    (Mt : ℕ) (γ CX ℓ' : ℝ) (hX : PhaseRegimeRing rg (Xt t) Mt γ CX ℓ') (N : ℝ) (hN : 1 ≤ N)
    {K : Set R2} (hK : IsClosed K) {P : Analysis.Pres}
    (hreg : ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2), ContDiff ℝ ∞ (P.g l q t) ∧ tsupport (P.g l q t) ⊆
      Metric.ball (0 : R2) ℓ')
    (h : ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, P.g l sl t x = 0) (m : Fin 2) :
    ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ K, (vMpres rg xc Mt Xt N P m).g l sl t x = 0 := by
  intro l sl x hx
  have hk : ∀ q : Fin 2, vSRing rg (xc t) N l (Xt t) (P.g l q t) Mt x = 0 ∧
      vCRing rg (xc t) N l (Xt t) (P.g l q t) Mt x = 0 := by
    intro q
    rcases Nat.eq_zero_or_pos l with h0 | hl
    · subst h0; exact pjw_s_pot_6_auxv_vSC0 rg (xc t) N (Xt t) _ Mt x
    · have hxT : x ∉ tsupport (P.g l q t) := fun hmem ↦
        hx ((closure_minimal (fun y hy ↦ by
          by_contra hyK; exact hy (h l q y hyK)) hK) hmem)
      obtain ⟨a1, a2, a3, a4⟩ :=
        vParts_ring_eq_zero_of_notMem rg (xc t) hxc (Xt t) Mt γ CX ℓ' hX N hN l hl
        (P.g l q t) (hreg l hl q).1 (hreg l hl q).2 Mt x hxT
      constructor
      · change vParSRing rg (xc t) N l (Xt t) (P.g l q t) Mt x +
            vPerpSRing rg (xc t) N l (Xt t) (P.g l q t) Mt x = 0
        rw [a1, a3, add_zero]
      · change vParCRing rg (xc t) N l (Xt t) (P.g l q t) Mt x +
            vPerpCRing rg (xc t) N l (Xt t) (P.g l q t) Mt x = 0
        rw [a2, a4, add_zero]
  change (∑ q : Fin 2, Layer.requad q ((vSRing rg (xc t) N l (Xt t) (P.g l q t) Mt x) m)
      ((vCRing rg (xc t) N l (Xt t) (P.g l q t) Mt x) m) sl) = 0
  rw [Fin.sum_univ_two, (hk 0).1, (hk 0).2, (hk 1).1, (hk 1).2]
  fin_cases sl <;> simp [Layer.requad]

/-- The zero-mode part of the quadratic vorticity term `quadO` of piece `j` is smooth, supported in
the ball of radius `γ* ℓ`, with `C^{m0}` norm at most
`A (log N) ^ a (κ / A_flat) N ^ (-3/4 - 16 β)`. -/
private theorem s_lit3_1c_aux_coreQuad (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr A a : ℝ, 0 ≤ A ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        ContDiff ℝ ∞ (Analysis.Pres.P0 (Def46r.quadO B R p.N (pieceFam Pr p R Nprev j) j) t) ∧
        tsupport (Analysis.Pres.P0 (Def46r.quadO B R p.N (pieceFam Pr p R Nprev j) j) t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        Analysis.cnorm p.m0 (Analysis.Pres.P0
          (Def46r.quadO B R p.N (pieceFam Pr p R Nprev j) j) t) ≤
          ENNReal.ofReal (A * Real.log p.N ^ a *
            (Real.sqrt (κ / B.Aflat) * Real.sqrt (κ / B.Aflat)) *
            p.N ^ (-(3 / 4 : ℝ) - 16 * p.β)) := by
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
  set Cs : ℝ := 1 + ∑ i ∈ Finset.range (Mβ + 1), |C₀ i|
  have hCs1 : 1 ≤ Cs := by
    have : 0 ≤ ∑ i ∈ Finset.range (Mβ + 1), |C₀ i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  have hCi : ∀ i ≤ Mβ, |C₀ i| ≤ Cs := by
    intro i hi
    have : |C₀ i| ≤ ∑ i ∈ Finset.range (Mβ + 1), |C₀ i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (C₀ i)) (Finset.mem_range.mpr (by omega))
    linarith
  obtain ⟨N₂, hsumE⟩ := sumTo_envHyp_ring g Pr β Cg
  obtain ⟨N₃, hEH⟩ := envHyp_of_envBound_ring g Pr β Cg
  have N₄ : ℝ := 0
  set A1 : ℝ := Cq * 2 ^ eq * (Cs ^ 2 * ((Mβ : ℝ) * ((L : ℝ) * (((L : ℝ) + 1) ^ 3 * 4096))))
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
  set sq : ℝ := Real.sqrt (κ / B.Aflat) with hsq
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hν : B.nu κ p.N = p.N * sq := rfl
  set Cp : ℝ := max 0 (C₀ j * Real.log p.N ^ C₀ j)
  have hCp0 : 0 ≤ Cp := le_max_left _ _
  have hCpCs : Cp ≤ Cs * Real.log p.N ^ Cs := by
    refine max_le (by positivity) ?_
    rcases le_or_gt (C₀ j) 0 with hc | _
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hlog0 _)) (by positivity)
    · have h1 : C₀ j ≤ Cs := le_trans (le_abs_self _) (hCi j hjMβ)
      exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlog1 h1) (Real.rpow_nonneg hlog0 _)
        (by linarith)
  set E1 : ℝ := envScale p R 1 t with hE1def
  obtain ⟨hgr0, hgr⟩ := hA t ht
  have hE10 : 0 ≤ E1 := (envScale_le_envScale_one_ring p R t hgr0 hN1 1 le_rfl).1
  have hE1 : E1 ≤ 64 * p.N ^ (-1 + p.β) := by
    rw [hE1def]; unfold envScale
    have : p.N ^ (-(p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by norm_num
    rw [this, mul_one]
    have hθ0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
    have hgs0 : 0 ≤ R.growth t * p.thetaSeed :=
      mul_nonneg hgr0 (by positivity)
    have h64 : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by nlinarith [hgr, hθ0, hgs0]
    exact h64
  have hk := Layer.m0_le_inv_eight_beta_sub_ten β hβ0 hβ80 k hkdef
  set Z := pieceFam Pr p R Nprev j
  have hZj : Z j = piece Pr p R Nprev j := rfl
  obtain ⟨_, hLom_j, -, -, _, hzom_j, -⟩ := piece_bands_ring Pr p R Nprev j hj
  have hpow : (2 : ℕ) ^ j ≤ L := Nat.pow_le_pow_right (by norm_num) hjMβ
  have hpow' : (2 : ℕ) ^ (j - 1) ≤ L :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le j 1)).trans hpow
  have hPjE : ∀ (l : ℕ), 1 ≤ l → l ≤ (piece Pr p R Nprev j).om.L → ∀ q : Fin 2,
      EnvHypRing g ((piece Pr p R Nprev j).om.g l q t) (p.gammaStar * p.ell)
        ((p.N * sq * (1 * (Cp * E1))) * l)
        (p.N ^ (2 * p.β)) (p.N * l) mtop ∧
      EnvHypRing g ((piece Pr p R Nprev j).om.g l q t) (p.gammaStar * p.ell)
        (p.N * sq * (1 * (Cp * E1)) * L)
        (p.N ^ (2 * p.β)) (p.N * l) mtop := by
    intro l hl hlL q
    obtain ⟨-, hom⟩ := (hEH p hp hN₃ R K Nprev hS (C₀ j) j mtop hEnv).1 j hj le_rfl t ht l hl q
    obtain ⟨hEj0, hEj⟩ := envScale_le_envScale_one_ring p R t hgr0 hN1 j hj
    have hlR : (l : ℝ) ≤ L := by exact_mod_cast hlL.trans (hLom_j.trans hpow)
    have h1 : C₀ j * Real.log p.N ^ C₀ j * envScale p R j t ≤ 1 * (Cp * E1) := by
      rw [one_mul]
      calc C₀ j * Real.log p.N ^ C₀ j * envScale p R j t ≤ Cp * envScale p R j t :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hEj0
        _ ≤ Cp * E1 := mul_le_mul_of_nonneg_left hEj hCp0
    have h2 : max 0 (B.nu κ p.N * l * (C₀ j * Real.log p.N ^ C₀ j * envScale p R j t)) ≤
        (p.N * sq * (1 * (Cp * E1))) * l := by
      refine max_le (by positivity) ?_
      rw [hν]
      calc p.N * sq * l * (C₀ j * Real.log p.N ^ C₀ j * envScale p R j t)
          ≤ p.N * sq * l * (1 * (Cp * E1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have h3 : (p.N * sq * (1 * (Cp * E1))) * l ≤ p.N * sq * (1 * (Cp * E1)) * L :=
      mul_le_mul_of_nonneg_left hlR (by positivity)
    exact ⟨envHypRing_mono_size hom h2,
        envHypRing_mono_size hom (h2.trans h3)⟩
  set D₁ := Analysis.Pres.dot (fun q ↦ vMpres g B.xc Mβ R.X p.N (Z j).om q)
    (fun q ↦ Layer.presGrad R.X p.N q (Layer.omToTrig (sumTo Z j).om)) with hD₁
  set D₂ := Analysis.Pres.dot (fun q ↦ vMpres g B.xc Mβ R.X p.N (sumTo Z (j - 1)).om q)
    (fun q ↦ Layer.presGrad R.X p.N q (Layer.omToTrig (Z j).om)) with hD₂
  obtain ⟨hz1, ⟨-, hL1⟩, hE1Q⟩ := hsumE p hp hN₂ R K Nprev hS hA (C₀ j) j mtop hEnv j le_rfl t ht
  obtain ⟨hQ1L, hQ1z⟩ := Layer.omToTrig_harmonic_zero (sumTo Z j).om t (fun q ↦ (hz1 q).2)
  have hb1 := hquad B.xc R.X t hxc p.gammaStar K.CX (p.gammaStar * p.ell) hPH' p.N hN1 (Z j).om
      (Layer.omToTrig (sumTo Z j).om)
    (p.N * sq * (1 * (Cp * E1))) (p.N * sq * (j * (Cp * E1)) * L) (p.N ^ (2 * p.β)) (by positivity)
      (by positivity)
    (by rw [hZj]; exact hLom_j.trans hpow) (by rw [hQ1L]; exact hL1.trans hpow)
      (by rw [hZj]; exact fun s ↦ hzom_j s t)
    hQ1z (fun l hl hlL s ↦ by rw [hZj] at hlL ⊢; exact (hPjE l hl hlL s).1)
    (fun l hl hlL s ↦ by
      have hlR : (l : ℝ) ≤ L := by rw [hQ1L] at hlL; exact_mod_cast hlL.trans (hL1.trans hpow)
      have hq := fun q ↦ envHypRing_mono_size ((hE1Q l hl q).2)
        (show B.nu κ p.N * (↑j * (max 0 (C₀ j * Real.log p.N ^ C₀ j) * envScale p R 1 t)) * ↑l ≤
          p.N * sq * (↑j * (Cp * E1)) * ↑L from by
            rw [hν]; exact mul_le_mul_of_nonneg_left hlR (by positivity))
      exact s_lit3_1c_aux_omToTrig (hq 0) (hq 1) s) 0 1
  obtain ⟨hz2, ⟨-, hL2⟩, hE2P⟩ :=
    hsumE p hp hN₂ R K Nprev hS hA (C₀ j) j mtop hEnv (j - 1) (Nat.sub_le j 1) t ht
  obtain ⟨hQ2L, hQ2z⟩ := Layer.omToTrig_harmonic_zero (piece Pr p R Nprev j).om t
      (fun q ↦ hzom_j q t)
  have hb2 := hquad B.xc R.X t hxc p.gammaStar K.CX (p.gammaStar * p.ell) hPH' p.N hN1
      (sumTo Z (j - 1)).om
    (Layer.omToTrig (Z j).om)
    (p.N * sq * (((j - 1 : ℕ) : ℝ) * (Cp * E1))) (p.N * sq * (1 * (Cp * E1)) * L) (p.N ^ (2 * p.β))
    (by positivity) (by positivity)
    (hL2.trans hpow') (by rw [hZj, hQ2L]; exact hLom_j.trans hpow) (fun s ↦ (hz2 s).2)
    (by rw [hZj]; exact hQ2z)
    (fun l hl _ s ↦ by
      have := (hE2P l hl s).2
      rw [hν] at this
      have heq : p.N * sq * (((j - 1 : ℕ) : ℝ) * (Cp * E1)) * l =
          p.N * sq * (((j - 1 : ℕ) : ℝ) *
            (max 0 (C₀ j * Real.log p.N ^ C₀ j) * envScale p R 1 t)) * l := by
        rfl
      rw [heq]; exact this)
    (fun l hl hlL s ↦ by
      rw [hZj] at hlL ⊢
      rw [hQ2L] at hlL
      exact s_lit3_1c_aux_omToTrig (hPjE l hl hlL 0).2 (hPjE l hl hlL 1).2 s) 0 1
  have hUM : ∀ (P : Analysis.Pres) (q : Fin 2), vMpres g B.xc p.M R.X p.N P q =
      vMpres g B.xc Mβ R.X p.N P q :=
    fun P q ↦ congrArg (fun M' : ℕ ↦ vMpres g B.xc M' R.X p.N P q) hM
  have hF : Analysis.Pres.P0 (Def46r.quadO B R p.N Z j) t = fun x ↦
      D₁.g 0 1 t x + D₂.g 0 1 t x := by
    funext x
    change Analysis.Pres.coef (Analysis.Pres.dot (fun q ↦ vMpres g B.xc p.M R.X p.N (Z j).om q)
        (fun q ↦ Layer.presGrad R.X p.N q (Layer.omToTrig (sumTo Z j).om))) 0 1 t x +
      Analysis.Pres.coef (Analysis.Pres.dot (fun q ↦
        vMpres g B.xc p.M R.X p.N (sumTo Z (j - 1)).om q)
        (fun q ↦ Layer.presGrad R.X p.N q (Layer.omToTrig (Z j).om))) 0 1 t x = _
    unfold Analysis.Pres.coef
    rw [ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _)]
    simp only [hUM, hD₁, hD₂]
  obtain ⟨hsuppAll, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hS t ht
  have hKc : IsClosed (seedSupp Pr p R t) :=
    (isClosed_tsupport _).preimage (R.Phi B.tIn t).continuous
  have hstab := pjw_s_pot_6_auxdStable Pr p R Nprev j
  have hZv : ∀ i, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t, (Z i).th.g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t, (Z i).om.g l sl t x = 0) := by
    intro i
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      have : Z 0 = Layer.Pres2.zero := (hstab 0).1 (Nat.zero_le _)
      rw [this]; exact ⟨Layer.pres_zero_eq_zero_off t _, Layer.pres_zero_eq_zero_off t _⟩
    rcases le_or_gt i j with hij | hij
    · have : Z i = piece Pr p R Nprev i := (hstab i).1 hij
      rw [this]
      constructor
      · intro l sl x hx
        exact image_eq_zero_of_notMem_tsupport fun h ↦ hx ((hsuppAll i hpos l sl).1 h)
      · intro l sl x hx
        exact image_eq_zero_of_notMem_tsupport fun h ↦ hx ((hsuppAll i hpos l sl).2.1 h)
    · have : Z i = Layer.Pres2.zero := (hstab i).2 hij
      rw [this]; exact ⟨Layer.pres_zero_eq_zero_off t _, Layer.pres_zero_eq_zero_off t _⟩
  have hUMj : ∀ m, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
      (vMpres g B.xc p.M R.X p.N (Z j).om m).g l sl t x = 0 :=
    fun m ↦ s_lit3_1c_aux_VM g B.xc R.X t hxc p.M p.gammaStar K.CX (p.gammaStar * p.ell)
      hPH p.N hN1 hKc
      (fun l _ q ↦ ⟨(piece_smooth_ring Pr β Cg p hp R K Nprev hS j hj t ht l q).2.1.1,
        ((hsuppAll j hj l q).2.1).trans hseed⟩) (hZv j).2 m
  have hUMs : ∀ m, ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
      (vMpres g B.xc p.M R.X p.N (sumTo Z (j - 1)).om m).g l sl t x = 0 :=
    fun m ↦ s_lit3_1c_aux_VM g B.xc R.X t hxc p.M p.gammaStar K.CX (p.gammaStar * p.ell)
      hPH p.N hN1 hKc
      (fun l hl q ↦ ⟨(hE2P l hl q).2.smooth, (hE2P l hl q).2.supp⟩)
      (Layer.pres2_sum_eq_zero_off (F := fun i ↦ Z (i + 1)) (fun i ↦ hZv (i + 1)) (j - 1)).2 m
  have hQv : ∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t,
      (Def46r.quadO B R p.N Z j).g l sl t x = 0 := by
    unfold Def46r.quadO
    exact Layer.pres_add_eq_zero_off (Layer.pres_dot_eq_zero_off hUMj)
        (Layer.pres_dot_eq_zero_off hUMs)
  have hTsupp : tsupport (Analysis.Pres.P0 (Def46r.quadO B R p.N Z j) t) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    refine (closure_minimal (fun x hx ↦ ?_) hKc).trans hseed
    by_contra hxK
    exact hx (hQv 0 1 x hxK)
  have hsmF : ContDiff ℝ ∞ (Analysis.Pres.P0 (Def46r.quadO B R p.N Z j) t) := by
    rw [hF]; exact hb1.1.add hb2.1
  refine ⟨hsmF, hTsupp, ?_⟩
  rw [hF, hm0]
  have hsm : ∀ {F : R2 → ℝ}, ContDiff ℝ ∞ F → ContDiff ℝ k F :=
    fun hF ↦ hF.of_le (by exact_mod_cast le_top)
  refine (Analysis.cnorm_add_le (hsm hb1.1) (hsm hb2.1)).trans ?_
  refine (add_le_add hb1.2 hb2.2).trans ?_
  have hjR : (1 : ℝ) * j ≤ Mβ := by rw [one_mul]; exact_mod_cast hjMβ
  have hjR' : ((j - 1 : ℕ) : ℝ) * 1 ≤ Mβ := by
    rw [mul_one]; exact_mod_cast (Nat.sub_le j 1).trans hjMβ
  have a1 := lemma48_c_ring_s_cyl_8_aux_arith64 p.N (p.gauge Cg) (p.gammaStar + K.CX) Cq Cs sq E1
      (Real.log p.N) p.β Cg
    1 j eq k Mβ L Cp hN1 hb0 hbG hCq hCs1 hsq0 hE10 hE1 hlog1 rfl hCp0 hCpCs zero_le_one
    (Nat.cast_nonneg j) hjR (hp ▸ hβ0) (hp ▸ hk)
  have a2 := lemma48_c_ring_s_cyl_8_aux_arith64 p.N (p.gauge Cg) (p.gammaStar + K.CX) Cq Cs sq E1
      (Real.log p.N) p.β Cg
    ((j - 1 : ℕ) : ℝ) 1 eq k Mβ L Cp hN1 hb0 hbG hCq hCs1 hsq0 hE10 hE1 hlog1 rfl hCp0 hCpCs
    (Nat.cast_nonneg _) zero_le_one hjR' (hp ▸ hβ0) (hp ▸ hk)
  set T : ℝ := A1 * Real.log p.N ^ (Cg * ↑eq + 2 * Cs) * (sq * sq) * p.N ^
      (-(3 / 4 : ℝ) - 16 * p.β) with hT
  have hx1 : 0 ≤ Cq * (p.gammaStar + K.CX) ^ eq *
      (p.N * sq * (1 * (Cp * E1)) * (p.N * sq * (↑j * (Cp * E1)) * ↑L) *
      ((L : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) := by positivity
  have hx2 : 0 ≤ Cq * (p.gammaStar + K.CX) ^ eq * (p.N * sq * (((j - 1 : ℕ) : ℝ) * (Cp * E1)) *
      (p.N * sq * (1 * (Cp * E1)) * ↑L) * ((L : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^
        (k + 1)) := by positivity
  rw [← ENNReal.ofReal_add hx1 hx2]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ T + T := add_le_add a1 a2
    _ = 2 * A1 * Real.log p.N ^ (Cg * ↑eq + 2 * Cs) *
        (Real.sqrt (κ / B.Aflat) * Real.sqrt (κ / B.Aflat)) *
          p.N ^ (-(3 / 4 : ℝ) - 16 * p.β) := by rw [hT, hsq]; ring

/-- A function switched on by a condition keeps its smoothness. -/
private theorem lemma48_c_ring_s_cyl_8_aux_ite_smooth {n : ℕ∞} {f : R2 → ℝ} (c : Prop) [Decidable c]
    (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ if c then f x else 0) := by
  by_cases hc : c <;> simp only [hc, ite_true, ite_false]
  · exact hf
  · exact contDiff_const

/-- A function switched on by a condition keeps its `C^m` bound. -/
private theorem lemma48_c_ring_s_cyl_8_aux_ite_cnorm {m : ℕ} {f : R2 → ℝ} (c : Prop)
    [Decidable c] {r : ℝ}
    (hf : Analysis.cnorm m f ≤ ENNReal.ofReal r) : Analysis.cnorm m (fun x ↦ if c then f x else 0) ≤
      ENNReal.ofReal r := by
  by_cases hc : c <;> simp only [hc, ite_true, ite_false]
  · exact hf
  · rw [Analysis.cnorm_zero]; exact bot_le

/-- Product of two envelopes supported in the ball of radius `ℓ'` with `‖f‖_{C^i} ≤ A λ ^ i` and
`‖h‖_{C^i} ≤ Bc λ ^ i`: smooth with `C^m` norm at most `2 ^ m A Bc λ ^ m`. -/
private theorem lemma48_c_ring_s_cyl_8_aux_prod (m : ℕ) {f h : R2 → ℝ}
    {ℓ' A Bc lam : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ Bc) (hlam : 1 ≤ lam)
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (hfs : tsupport f ⊆ Metric.ball (0 : R2) ℓ')
    (hhs : tsupport h ⊆ Metric.ball (0 : R2) ℓ')
    (hfb : ∀ i ≤ m, Analysis.cn i f ≤ A * lam ^ i) (hhb : ∀ i ≤ m, Analysis.cn i h ≤ Bc * lam ^ i) :
    ContDiff ℝ ∞ (fun x ↦ f x * h x) ∧
      Analysis.cnorm m (fun x ↦ f x * h x) ≤ ENNReal.ofReal (2 ^ m * A * Bc * lam ^ m) := by
  have hfc : HasCompactSupport f := Layer.hasCompactSupport_of_tsupport_subset_ball hfs
  have hhc : HasCompactSupport h := Layer.hasCompactSupport_of_tsupport_subset_ball hhs
  have hpt : ∀ {g : R2 → ℝ} {G : ℝ}, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∀ i ≤ m, Analysis.cn i g ≤ G * lam ^ i) →
      ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ (Set.univ : Set R2), |iteratedPartialDeriv v g y| ≤
        G * lam ^ v.length := by
    intro g G hg hgc hgb v hv y _
    have hne : Analysis.cnorm v.length g ≠ ⊤ :=
      (Analysis.cnorm_lt_top (hg.of_le (by exact_mod_cast le_top)) hgc).ne
    exact (Analysis.abs_iterPartial_le_cn hne v le_rfl y).trans (hgb v.length hv)
  refine ⟨hf.mul hh, Analysis.cnorm_le_of_forall_le fun w hw x ↦ ?_⟩
  have h := Layer.abs_iteratedPartialDeriv_mul_le_pow_pow Set.univ m f h A Bc lam hf hh hA hB hlam
      (hpt hf hfc hfb)
      (hpt hh hhc hhb) w hw x
    (Set.mem_univ _)
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlam hw) (by positivity))

/-- Each envelope of the product of two presentations with banded envelopes vanishes outside the
common closed set, is supported in the ball of radius `ℓ'` and has `C^m` norm at most
`(U.L + 1) (V.L + 1) 4 2 ^ m AU AV λ ^ m`. -/
private theorem lemma48_c_ring_s_cyl_8_aux_mulBand (m : ℕ) (U V : Analysis.Pres) (t : ℝ)
    (ℓ' AU AV lam : ℝ)
    (hAU : 0 ≤ AU) (hAV : 0 ≤ AV) (hlam : 1 ≤ lam) (Kc : Set R2) (hKc : IsClosed Kc)
    (hKb : Kc ⊆ Metric.ball (0 : R2) ℓ')
    (hUs : ∀ l ≤ U.L, ∀ (s : Fin 2), ContDiff ℝ ∞ (U.g l s t))
    (hVs : ∀ l ≤ V.L, ∀ (s : Fin 2), ContDiff ℝ ∞ (V.g l s t))
    (hUz : ∀ (l : ℕ) (s : Fin 2), ∀ x ∉ Kc, U.g l s t x = 0)
    (hVsp : ∀ l ≤ V.L, ∀ (s : Fin 2), tsupport (V.g l s t) ⊆ Metric.ball (0 : R2) ℓ')
    (hUb : ∀ i ≤ m, ∀ l ≤ U.L, ∀ s : Fin 2, Analysis.cn i (U.g l s t) ≤ AU * lam ^ i)
    (hVb : ∀ i ≤ m, ∀ l ≤ V.L, ∀ s : Fin 2, Analysis.cn i (V.g l s t) ≤ AV * lam ^ i) :
    ∀ (l : ℕ) (s : Fin 2), ContDiff ℝ ∞ ((Analysis.Pres.mul U V).g l s t) ∧
      (∀ x ∉ Kc, (Analysis.Pres.mul U V).g l s t x = 0) ∧
      tsupport ((Analysis.Pres.mul U V).g l s t) ⊆ Metric.ball (0 : R2) ℓ' ∧
      Analysis.cnorm m ((Analysis.Pres.mul U V).g l s t) ≤
        ENNReal.ofReal (((U.L : ℝ) + 1) * ((V.L : ℝ) + 1) * (4 * (2 ^ m * AU * AV * lam ^ m))) := by
  intro l s
  set K : ℝ := 2 ^ m * AU * AV * lam ^ m
  have hK0 : 0 ≤ K := by positivity
  have hUsp : ∀ (l : ℕ) (s : Fin 2), tsupport (U.g l s t) ⊆ Metric.ball (0 : R2) ℓ' := fun l s ↦
    (Layer.tsupport_subset_of_eq_zero_off hKc (fun y hy ↦ hUz l s y hy)).trans hKb
  have hP : ∀ l₁ ≤ U.L, ∀ l₂ ≤ V.L, ∀ a b : Fin 2,
      ContDiff ℝ ∞ (fun x ↦ U.g l₁ a t x * V.g l₂ b t x) ∧
      Analysis.cnorm m (fun x ↦ U.g l₁ a t x * V.g l₂ b t x) ≤ ENNReal.ofReal K := by
    intro l₁ hl₁ l₂ hl₂ a b
    exact lemma48_c_ring_s_cyl_8_aux_prod m hAU hAV hlam (hUs l₁ hl₁ a) (hVs l₂ hl₂ b) (hUsp l₁ a)
        (hVsp l₂ hl₂ b)
      (fun i hi ↦ hUb i hi l₁ hl₁ a) (fun i hi ↦ hVb i hi l₂ hl₂ b)
  have hcomb : ∀ l₁ ≤ U.L, ∀ l₂ ≤ V.L, ∀ (a b a' b' : Fin 2) (σ τ : ℝ), |σ| ≤ 1 → |τ| ≤ 1 →
      ContDiff ℝ ∞ (fun x ↦ σ *
        (U.g l₁ a t x * V.g l₂ b t x + τ * (U.g l₁ a' t x * V.g l₂ b' t x)) / 2) ∧
      Analysis.cnorm m (fun x ↦ σ *
        (U.g l₁ a t x * V.g l₂ b t x + τ * (U.g l₁ a' t x * V.g l₂ b' t x)) / 2) ≤
        ENNReal.ofReal (K + K) := by
    intro l₁ hl₁ l₂ hl₂ a b a' b' σ τ hσ hτ
    obtain ⟨s1, b1⟩ := hP l₁ hl₁ l₂ hl₂ a b
    obtain ⟨s2, b2⟩ := hP l₁ hl₁ l₂ hl₂ a' b'
    have s2' : ContDiff ℝ ∞ (fun x ↦ τ * (U.g l₁ a' t x * V.g l₂ b' t x)) := contDiff_const.mul s2
    have b2' : Analysis.cnorm m (fun x ↦ τ * (U.g l₁ a' t x * V.g l₂ b' t x)) ≤ ENNReal.ofReal K :=
      (Layer.cnorm_const_mul_le_of_abs_le_one _ hτ).trans b2
    have ssum : ContDiff ℝ ∞ (fun x ↦
        U.g l₁ a t x * V.g l₂ b t x + τ * (U.g l₁ a' t x * V.g l₂ b' t x)) := s1.add s2'
    have bsum : Analysis.cnorm m (fun x ↦
        U.g l₁ a t x * V.g l₂ b t x + τ * (U.g l₁ a' t x * V.g l₂ b' t x)) ≤
        ENNReal.ofReal (K + K) := by
      rw [ENNReal.ofReal_add hK0 hK0]
      exact (Analysis.cnorm_add_le (s1.of_le (by exact_mod_cast le_top))
          (s2'.of_le (by exact_mod_cast le_top))).trans
        (add_le_add b1 b2')
    have hσ2 : |σ / 2| ≤ 1 := by rw [abs_div, abs_two]; linarith [abs_nonneg σ]
    have e : (fun x ↦ σ * (U.g l₁ a t x * V.g l₂ b t x + τ * (U.g l₁ a' t x * V.g l₂ b' t x)) / 2) =
        fun x ↦ (σ / 2) * (U.g l₁ a t x * V.g l₂ b t x + τ * (U.g l₁ a' t x * V.g l₂ b' t x)) := by
      grind
    rw [e]
    exact ⟨contDiff_const.mul ssum, (Layer.cnorm_const_mul_le_of_abs_le_one _ hσ2).trans bsum⟩
  set Smd : ℕ → ℕ → R2 → ℝ := fun l₁ l₂ x ↦
    (if s = 0 then
      ((if l₁ + l₂ =
          l then (U.g l₁ 0 t x * V.g l₂ 1 t x + U.g l₁ 1 t x * V.g l₂ 0 t x) / 2 else 0) +
       (if ((l₁ : ℤ) - l₂).natAbs = l then
          (((l₁ : ℤ) - l₂).sign : ℝ) *
              (U.g l₁ 0 t x * V.g l₂ 1 t x - U.g l₁ 1 t x * V.g l₂ 0 t x) / 2
        else 0))
    else
      ((if l₁ + l₂ =
          l then (U.g l₁ 1 t x * V.g l₂ 1 t x - U.g l₁ 0 t x * V.g l₂ 0 t x) / 2 else 0) +
       (if ((l₁ : ℤ) - l₂).natAbs = l then
          (U.g l₁ 1 t x * V.g l₂ 1 t x + U.g l₁ 0 t x * V.g l₂ 0 t x) / 2 else 0))) with hSmd
  have hband : (Analysis.Pres.mul U V).g l s t = fun x ↦
      ∑ l₁ ∈ Finset.range (U.L + 1), ∑ l₂ ∈ Finset.range (V.L + 1), Smd l₁ l₂ x := by rfl
  have hsign : ∀ z : ℤ, |((z.sign : ℤ) : ℝ)| ≤ 1 := by
    intro z
    rcases lt_trichotomy z 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; simp
    · rw [h, Int.sign_zero]; simp
    · rw [Int.sign_eq_one_of_pos h]; simp
  have hSmd_l : ∀ l₁ ∈ Finset.range (U.L + 1), ∀ l₂ ∈ Finset.range (V.L + 1),
      ContDiff ℝ ∞ (Smd l₁ l₂) ∧ Analysis.cnorm m (Smd l₁ l₂) ≤ ENNReal.ofReal (4 * K) ∧
      (∀ x ∉ Kc, Smd l₁ l₂ x = 0) := by
    intro l₁ hl₁ l₂ hl₂
    have hl₁' : l₁ ≤ U.L := by have := Finset.mem_range.mp hl₁; omega
    have hl₂' : l₂ ≤ V.L := by have := Finset.mem_range.mp hl₂; omega
    have hm1 : |(-1 : ℝ)| ≤ 1 := by simp
    obtain ⟨sA, bA⟩ := hcomb l₁ hl₁' l₂ hl₂' 0 1 1 0 1 1 (by simp) (by simp)
    obtain ⟨sB, bB⟩ := hcomb l₁ hl₁' l₂ hl₂' 0 1 1 0 (((l₁ : ℤ) - l₂).sign : ℝ) (-1) (hsign _) hm1
    obtain ⟨sC, bC⟩ := hcomb l₁ hl₁' l₂ hl₂' 1 1 0 0 1 (-1) (by simp) hm1
    obtain ⟨sD, bD⟩ := hcomb l₁ hl₁' l₂ hl₂' 1 1 0 0 1 1 (by simp) (by simp)
    have h4K : ENNReal.ofReal (K + K) + ENNReal.ofReal (K + K) = ENNReal.ofReal (4 * K) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    have hzero : ∀ x ∉ Kc, Smd l₁ l₂ x = 0 := by
      intro x hx
      have h0 : ∀ a : Fin 2, U.g l₁ a t x = 0 := fun a ↦ hUz l₁ a x hx
      simp only [hSmd, h0, zero_mul, add_zero, sub_zero, mul_zero, zero_div,
        ite_self]
    have key : ContDiff ℝ ∞ (Smd l₁ l₂) ∧ Analysis.cnorm m (Smd l₁ l₂) ≤
        ENNReal.ofReal (4 * K) := by
      rw [← h4K]
      by_cases hs : s = 0
      · have e : Smd l₁ l₂ = fun x ↦
            (if l₁ + l₂ = l then
              (fun x ↦ 1 * (U.g l₁ 0 t x * V.g l₂ 1 t x + 1 * (U.g l₁ 1 t x * V.g l₂ 0 t x)) / 2)
                  x else 0) +
            (if ((l₁ : ℤ) - l₂).natAbs = l then
              (fun x ↦ (((l₁ : ℤ) - l₂).sign : ℝ) *
                (U.g l₁ 0 t x * V.g l₂ 1 t x + (-1) * (U.g l₁ 1 t x * V.g l₂ 0 t x)) /
                  2) x else 0) := by
          grind
        rw [e]
        exact ⟨(lemma48_c_ring_s_cyl_8_aux_ite_smooth _ sA).add
            (lemma48_c_ring_s_cyl_8_aux_ite_smooth _ sB),
          (Analysis.cnorm_add_le ((lemma48_c_ring_s_cyl_8_aux_ite_smooth _ sA).of_le
            (by exact_mod_cast le_top))
            ((lemma48_c_ring_s_cyl_8_aux_ite_smooth _ sB).of_le (by exact_mod_cast le_top))).trans
            (add_le_add (lemma48_c_ring_s_cyl_8_aux_ite_cnorm _ bA)
              (lemma48_c_ring_s_cyl_8_aux_ite_cnorm _ bB))⟩
      · have e : Smd l₁ l₂ = fun x ↦
            (if l₁ + l₂ = l then
              (fun x ↦ 1 * (U.g l₁ 1 t x * V.g l₂ 1 t x + (-1) * (U.g l₁ 0 t x * V.g l₂ 0 t x)) / 2)
                  x else 0) +
            (if ((l₁ : ℤ) - l₂).natAbs = l then
              (fun x ↦ 1 * (U.g l₁ 1 t x * V.g l₂ 1 t x + 1 * (U.g l₁ 0 t x * V.g l₂ 0 t x)) / 2)
                  x else 0) := by
          grind
        rw [e]
        exact ⟨(lemma48_c_ring_s_cyl_8_aux_ite_smooth _ sC).add
            (lemma48_c_ring_s_cyl_8_aux_ite_smooth _ sD),
          (Analysis.cnorm_add_le ((lemma48_c_ring_s_cyl_8_aux_ite_smooth _ sC).of_le
            (by exact_mod_cast le_top))
            ((lemma48_c_ring_s_cyl_8_aux_ite_smooth _ sD).of_le (by exact_mod_cast le_top))).trans
            (add_le_add (lemma48_c_ring_s_cyl_8_aux_ite_cnorm _ bC)
              (lemma48_c_ring_s_cyl_8_aux_ite_cnorm _ bD))⟩
    exact ⟨key.1, key.2, hzero⟩
  have hkle : ((m : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  have hinner : ∀ l₁ ∈ Finset.range (U.L + 1),
      ContDiff ℝ ∞ (fun x ↦ ∑ l₂ ∈ Finset.range (V.L + 1), Smd l₁ l₂ x) ∧
      Analysis.cnorm m (fun x ↦ ∑ l₂ ∈ Finset.range (V.L + 1), Smd l₁ l₂ x) ≤
        ENNReal.ofReal (((V.L : ℝ) + 1) * (4 * K)) := by
    intro l₁ hl₁
    refine ⟨ContDiff.sum fun l₂ hl₂ ↦ (hSmd_l l₁ hl₁ l₂ hl₂).1, ?_⟩
    calc Analysis.cnorm m (fun x ↦ ∑ l₂ ∈ Finset.range (V.L + 1), Smd l₁ l₂ x)
        ≤ ∑ l₂ ∈ Finset.range (V.L + 1), Analysis.cnorm m (Smd l₁ l₂) :=
          Analysis.cnorm_finset_sum_le m (fun l₂ x ↦ Smd l₁ l₂ x) (V.L + 1)
            (fun l₂ hl₂ ↦ ((hSmd_l l₁ hl₁ l₂ (Finset.mem_range.mpr hl₂)).1).of_le hkle)
      _ ≤ ∑ l₂ ∈ Finset.range (V.L + 1), ENNReal.ofReal (4 * K) :=
          Finset.sum_le_sum fun l₂ hl₂ ↦ (hSmd_l l₁ hl₁ l₂ hl₂).2.1
      _ = ENNReal.ofReal (((V.L : ℝ) + 1) * (4 * K)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          push_cast; ring_nf
  have hsm : ContDiff ℝ ∞ ((Analysis.Pres.mul U V).g l s t) := by
    rw [hband]; exact ContDiff.sum fun l₁ hl₁ ↦ (hinner l₁ hl₁).1
  have hz : ∀ x ∉ Kc, (Analysis.Pres.mul U V).g l s t x = 0 := by
    intro x hx
    rw [hband]
    exact Finset.sum_eq_zero fun l₁ hl₁ ↦ Finset.sum_eq_zero fun l₂ hl₂ ↦
        (hSmd_l l₁ hl₁ l₂ hl₂).2.2 x hx
  refine ⟨hsm, hz, (Layer.tsupport_subset_of_eq_zero_off hKc (fun y hy ↦ hz y hy)).trans hKb, ?_⟩
  rw [hband]
  calc Analysis.cnorm m (fun x ↦ ∑ l₁ ∈ Finset.range (U.L + 1),
      ∑ l₂ ∈ Finset.range (V.L + 1), Smd l₁ l₂ x)
      ≤ ∑ l₁ ∈ Finset.range (U.L + 1),
        Analysis.cnorm m (fun x ↦ ∑ l₂ ∈ Finset.range (V.L + 1), Smd l₁ l₂ x) :=
        Analysis.cnorm_finset_sum_le m (fun l₁ x ↦
          ∑ l₂ ∈ Finset.range (V.L + 1), Smd l₁ l₂ x) (U.L + 1)
          (fun l₁ hl₁ ↦ ((hinner l₁ (Finset.mem_range.mpr hl₁)).1).of_le hkle)
    _ ≤ ∑ l₁ ∈ Finset.range (U.L + 1), ENNReal.ofReal (((V.L : ℝ) + 1) * (4 * K)) :=
        Finset.sum_le_sum fun l₁ hl₁ ↦ (hinner l₁ hl₁).2
    _ = ENNReal.ofReal (((U.L : ℝ) + 1) * ((V.L : ℝ) + 1) * (4 * K)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        push_cast; ring_nf

/-- The Taylor truncation of `1 / r` at an admissible node is smooth with derivatives at most
`C Pg ^ (M + 1)` on the ball of radius 2, when `1 ≤ Pg` and `1/r₀ ≤ Pg`. -/
private theorem lemma48_c_ring_s_cyl_8_aux_PMinv (M : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (rg : RingGeom) (xc : R2), rg.NodeOK xc →
    ∀ (Pg : ℝ), 1 ≤ Pg → rg.r₀⁻¹ ≤ Pg →
      ContDiff ℝ ∞ (Analysis.taylorTrunc M (fun x ↦ (rg.radN xc x)⁻¹)) ∧
      ∀ (w : List (Fin 2)) (x : R2), ‖x‖ ≤ 2 →
        |iteratedPartialDeriv w (Analysis.taylorTrunc M (fun x ↦ (rg.radN xc x)⁻¹)) x| ≤
            C * Pg ^ (M + 1) := by
  choose Cw hCw0 hCw using radN_weight_bounds
  set Cmax : ℝ := ∑ k ∈ Finset.range (M + 1), Cw k
  have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg fun k _ ↦ hCw0 k
  have hCk : ∀ k ≤ M, Cw k ≤ Cmax := fun k hk ↦
    Finset.single_le_sum (fun k _ ↦ hCw0 k) (Finset.mem_range.mpr (by omega))
  refine ⟨((M : ℝ) + 1) ^ 2 * (Cmax * ((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M),
      by positivity, ?_⟩
  intro rg xc hxc Pg hP1 hrP
  set f : R2 → ℝ := fun x ↦ (rg.radN xc x)⁻¹ with hf
  refine ⟨Layer.brace_split_aux_taylor M f, fun w x hx ↦ ?_⟩
  have hfz : f = fun y ↦ rg.radN xc y ^ (-1 : ℤ) := by funext y; rw [hf, zpow_neg_one]
  set G := Analysis.jet M f with hGdef
  have hE : Analysis.taylorTrunc M f = Analysis.Poly.eval G := by rw [hGdef, Analysis.D3_1_eval_jet]
  have hr0 : 0 < rg.r₀ := rg.r₀_pos
  have hG : ∀ ij : Analysis.Idx M, |G ij| ≤ Cmax * Pg ^ (M + 1) := by
    intro ij
    set i : ℕ := (ij.1.1 : ℕ)
    set j : ℕ := (ij.1.2 : ℕ)
    have hij : i + j ≤ M := ij.2
    set v : List (Fin 2) := List.replicate i (0 : Fin 2) ++ List.replicate j (1 : Fin 2) with hv
    have hvlen : v.length = i + j := by simp [hv]
    change |iteratedPartialDeriv v f 0| ≤ _
    have h0 : (0 : R2) ∈ Metric.ball (0 : R2) rg.R₀ := Metric.mem_ball_self rg.R₀_pos
    have h1 := hCw (i + j) rg xc hxc (-1) (Or.inr (Or.inl rfl)) v hvlen 0 h0
    rw [← hfz] at h1
    have h2 : rg.r₀ ^ ((-1 : ℤ) - ((i + j : ℕ) : ℤ)) ≤ Pg ^ (M + 1) := by
      have e : rg.r₀ ^ ((-1 : ℤ) - ((i + j : ℕ) : ℤ)) = (rg.r₀⁻¹) ^ (i + j + 1) := by
        rw [← zpow_natCast, inv_zpow', show (-(((i + j + 1 : ℕ) : ℤ))) =
            (-1 : ℤ) - ((i + j : ℕ) : ℤ) by push_cast; ring]
      rw [e]
      calc (rg.r₀⁻¹) ^ (i + j + 1) ≤
            Pg ^ (i + j + 1) := pow_le_pow_left₀ (inv_nonneg.mpr hr0.le) hrP _
        _ ≤ Pg ^ (M + 1) := pow_le_pow_right₀ hP1 (by omega)
    calc |iteratedPartialDeriv v f 0| ≤ Cw (i + j) * rg.r₀ ^ ((-1 : ℤ) - ((i + j : ℕ) : ℤ)) := h1
      _ ≤ Cmax * Pg ^ (M + 1) := mul_le_mul (hCk _ hij) h2 (zpow_nonneg hr0.le _) hCmax0
  rw [hE]
  have h := Layer.abs_deriv_poly_le G (Cmax * Pg ^ (M + 1)) (by positivity) hG w x hx
  calc |iteratedPartialDeriv w (Analysis.Poly.eval G) x|
      ≤ ((M : ℝ) + 1) ^ 2 * (Cmax * Pg ^ (M + 1) * ((M : ℝ) + 1) ^ (M + 2) *
        ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) := h
    _ = _ := by ring

/-- The product of the radial model velocity of one presentation with the trigonometric vorticity of
another has envelopes supported in the ball of radius `ℓ'` with `C^m` norm at most
`C (γ + CX) ^ e G1 G2 (L + 1)² / N λ ^ m`. -/
private theorem lemma48_c_ring_s_cyl_8_aux_stretchPres (rg : RingGeom) : ∀ (m Mt L : ℕ), ∃ C : ℝ,
    0 ≤ C ∧ ∃ e : ℕ,
    ∀ (xc : ℝ → R2) (Xt : ℝ → R2 → ℝ) (t : ℝ), rg.NodeOK (xc t) →
    ∀ (γ CX ℓ' : ℝ), PhaseRegimeRing rg (Xt t) Mt γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (P Q : Analysis.Pres) (G1 G2 lam : ℝ), 0 ≤ G1 → 0 ≤ G2 → 1 ≤ lam →
      P.L ≤ L → Q.L ≤ L →
      (∀ s : Fin 2, Q.g 0 s t = fun _ ↦ 0) →
      (∀ l : ℕ, 1 ≤ l → l ≤ P.L → ∀ s : Fin 2,
          EnvHypRing rg (P.g l s t) ℓ' (G1 * l) lam (N * l) (m + 2 * Mt + 2)) →
      (∀ l : ℕ, 1 ≤ l → l ≤ Q.L → ∀ s : Fin 2,
          EnvHypRing rg (Q.g l s t) ℓ' G2 lam (N * l) (m + 2 * Mt + 2)) →
      ∀ (Kc : Set R2), IsClosed Kc → Kc ⊆ Metric.ball (0 : R2) ℓ' →
      (∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2), ContDiff ℝ ∞ (P.g l q t) ∧ tsupport (P.g l q t) ⊆
        Metric.ball (0 : R2) ℓ') →
      (∀ (l : ℕ) (s : Fin 2), ∀ x ∉ Kc, P.g l s t x = 0) →
      ∀ (l : ℕ) (s : Fin 2),
        ContDiff ℝ ∞ ((Analysis.Pres.mul (vMpres rg xc Mt Xt N P 1) (Layer.omToTrig Q)).g l s t) ∧
        (∀ x ∉ Kc,
          (Analysis.Pres.mul (vMpres rg xc Mt Xt N P 1) (Layer.omToTrig Q)).g l s t x = 0) ∧
        tsupport ((Analysis.Pres.mul (vMpres rg xc Mt Xt N P 1) (Layer.omToTrig Q)).g l s t) ⊆
          Metric.ball (0 : R2) ℓ' ∧
        Analysis.cnorm m
          ((Analysis.Pres.mul (vMpres rg xc Mt Xt N P 1) (Layer.omToTrig Q)).g l s t) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e * (G1 * G2 * ((L : ℝ) + 1) ^ 2 / N * lam ^ m)) := by
  intro m Mt L
  obtain ⟨Cs, hCs, es, hst⟩ := exists_cnormV_vParts_ring_le rg (m + 2 * Mt + 2)
  refine ⟨16 * 2 ^ m * Cs, by positivity, es, ?_⟩
  intro xc Xt t hxc γ CX ℓ' hX N hN P Q G1 G2 lam hG1 hG2 hlam hPL hQL hQ0 hEP hEQ Kc hKc
      hKb hreg hPz l s
  have hγ := hX.one_le_γ
  have hCX := hX.CX_pos
  set U := vMpres rg xc Mt Xt N P 1
  set V := Layer.omToTrig Q
  have hUL : U.L = P.L := rfl
  have hVL : V.L = Q.L := rfl
  set AU : ℝ := 4 * Cs * (γ + CX) ^ es * (G1 / N)
  have hAU0 : 0 ≤ AU := by positivity
  have hU0 : ∀ s : Fin 2, U.g 0 s t = fun _ ↦ 0 := by
    intro s; funext x
    change (∑ q : Fin 2, Layer.requad q ((vSRing rg (xc t) N 0 (Xt t) (P.g 0 q t) Mt x) 1)
      ((vCRing rg (xc t) N 0 (Xt t) (P.g 0 q t) Mt x) 1) s) = 0
    have hk := fun q ↦ pjw_s_pot_6_auxv_vSC0 rg (xc t) N (Xt t) (P.g 0 q t) Mt x
    rw [Fin.sum_univ_two, (hk 0).1, (hk 0).2, (hk 1).1, (hk 1).2]
    fin_cases s <;> simp [Layer.requad]
  have hUband : ∀ l : ℕ, 1 ≤ l → l ≤ P.L → ∀ s : Fin 2,
      ContDiff ℝ ∞ (U.g l s t) ∧ ∀ i ≤ m, Analysis.cn i (U.g l s t) ≤ AU * lam ^ i := by
    intro l hl hlL s
    obtain ⟨⟨sw0, sw1, -, -⟩, -, hbW, -, -, hid⟩ :=
      paired_slot_velocity_bounds (m + 2 * Mt + 2) Cs es hCs rg hst (xc t) hxc (Xt t) Mt γ
        CX ℓ' hX N hN l hl
        (P.g l 0 t) (P.g l 1 t) G1 lam hG1 (hEP l hl hlL 0) (hEP l hl hlL 1) m le_rfl
    have hcomp : ∀ (F : R2 → R2), ContDiff ℝ ∞ F → ContDiff ℝ ∞ (fun x ↦ F x 1) :=
      fun F hF ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp hF
    have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    rcases hs with rfl | rfl
    · have e : U.g l 0 t = fun x ↦ (vSRing rg (xc t) N l (Xt t) (P.g l 0 t) Mt x -
          vCRing rg (xc t) N l (Xt t) (P.g l 1 t) Mt x) 1 := by
        funext x
        change (∑ q : Fin 2, Layer.requad q ((vSRing rg (xc t) N l (Xt t) (P.g l q t) Mt x) 1)
          ((vCRing rg (xc t) N l (Xt t) (P.g l q t) Mt x) 1) 0) = _
        rw [Fin.sum_univ_two]
        exact (hid 1 x).1
      rw [e]
      exact ⟨hcomp _ sw0, fun i hi ↦ (hbW i hi 1).1⟩
    · have e : U.g l 1 t = fun x ↦ (vCRing rg (xc t) N l (Xt t) (P.g l 0 t) Mt x +
          vSRing rg (xc t) N l (Xt t) (P.g l 1 t) Mt x) 1 := by
        funext x
        change (∑ q : Fin 2, Layer.requad q ((vSRing rg (xc t) N l (Xt t) (P.g l q t) Mt x) 1)
          ((vCRing rg (xc t) N l (Xt t) (P.g l q t) Mt x) 1) 1) = _
        rw [Fin.sum_univ_two]
        exact (hid 1 x).2
      rw [e]
      exact ⟨hcomp _ sw1, fun i hi ↦ (hbW i hi 1).2.1⟩
  have hcn0 : ∀ (i : ℕ) (A : ℝ), 0 ≤ A → Analysis.cn i (fun _ : R2 ↦ (0 : ℝ)) ≤ A := by
    intro i A hA; unfold Analysis.cn; rw [Analysis.cnorm_zero]; simpa using hA
  have hUs : ∀ l ≤ U.L, ∀ s : Fin 2, ContDiff ℝ ∞ (U.g l s t) := by
    intro l hl s
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hU0]; exact contDiff_const
    · exact (hUband l hpos hl s).1
  have hUb : ∀ i ≤ m, ∀ l ≤ U.L, ∀ s : Fin 2, Analysis.cn i (U.g l s t) ≤ AU * lam ^ i := by
    intro i hi l hl s
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hU0]; exact hcn0 i _ (by positivity)
    · exact (hUband l hpos hl s).2 i hi
  have hUz : ∀ (l : ℕ) (s : Fin 2), ∀ x ∉ Kc, U.g l s t x = 0 :=
    s_lit3_1c_aux_VM rg xc Xt t hxc Mt γ CX ℓ' hX N hN hKc hreg hPz 1
  have hV0 : ∀ s : Fin 2, V.g 0 s t = fun _ ↦ 0 := (Layer.omToTrig_harmonic_zero Q t hQ0).2
  have hVE : ∀ l : ℕ, 1 ≤ l → l ≤ Q.L →
      ∀ s : Fin 2, EnvHypRing rg (V.g l s t) ℓ' G2 lam (N * l) (m + 2 * Mt + 2) :=
    fun l hl hlL s ↦ s_lit3_1c_aux_omToTrig (hEQ l hl hlL 0) (hEQ l hl hlL 1) s
  have hVs : ∀ l ≤ V.L, ∀ s : Fin 2, ContDiff ℝ ∞ (V.g l s t) := by
    intro l hl s
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hV0]; exact contDiff_const
    · exact (hVE l hpos hl s).smooth
  have hVsp : ∀ l ≤ V.L, ∀ s : Fin 2, tsupport (V.g l s t) ⊆ Metric.ball (0 : R2) ℓ' := by
    intro l hl s
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hV0]
      intro x hx; exact absurd hx (by simp [tsupport])
    · exact (hVE l hpos hl s).supp
  have hVb : ∀ i ≤ m, ∀ l ≤ V.L, ∀ s : Fin 2, Analysis.cn i (V.g l s t) ≤ G2 * lam ^ i := by
    intro i hi l hl s
    rcases Nat.eq_zero_or_pos l with h0 | hpos
    · subst h0; rw [hV0]; exact hcn0 i _ (by positivity)
    · have hb := (hVE l hpos hl s).bound i (by omega)
      have hrhs : 0 ≤ G2 * lam ^ i := by positivity
      by_cases htop : Analysis.cnorm i (V.g l s t) = ⊤
      · exact absurd (eq_top_iff.mpr (htop ▸ hb)) ENNReal.ofReal_ne_top
      · unfold Analysis.cn; exact ENNReal.toReal_le_of_le_ofReal hrhs hb
  obtain ⟨hsm, hz, hsp, hbd⟩ :=
    lemma48_c_ring_s_cyl_8_aux_mulBand m U V t ℓ' AU G2 lam hAU0 hG2 hlam Kc hKc hKb
    hUs hVs hUz hVsp hUb hVb l s
  refine ⟨hsm, hz, hsp, hbd.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hLU : (U.L : ℝ) + 1 ≤ (L : ℝ) + 1 := by rw [hUL]; exact_mod_cast Nat.add_le_add_right hPL 1
  have hLV : (V.L : ℝ) + 1 ≤ (L : ℝ) + 1 := by rw [hVL]; exact_mod_cast Nat.add_le_add_right hQL 1
  calc ((U.L : ℝ) + 1) * ((V.L : ℝ) + 1) * (4 * (2 ^ m * AU * G2 * lam ^ m))
      ≤ ((L : ℝ) + 1) * ((L : ℝ) + 1) * (4 * (2 ^ m * AU * G2 * lam ^ m)) := by gcongr
    _ = 16 * 2 ^ m * Cs * (γ + CX) ^ es * (G1 * G2 * ((L : ℝ) + 1) ^ 2 / N * lam ^ m) := by ring

/-- Leibniz bound for `a f` with `a` bounded with its derivatives on the ball of radius 2 and `f`
supported in the ball of radius `ℓ' ≤ 1`: `C^m` norm at most `2 ^ m Aa Af`. -/
private theorem lemma48_c_ring_s_cyl_8_aux_polyMul (m : ℕ) {a f : R2 → ℝ} {ℓ' Aa Af : ℝ}
    (hAa : 0 ≤ Aa) (hAf : 0 ≤ Af)
    (hℓ1 : ℓ' ≤ 1) (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ Metric.ball (0 : R2) ℓ')
    (hab : ∀ w : List (Fin 2), w.length ≤ m → ∀ x : R2, ‖x‖ ≤ 2 → |iteratedPartialDeriv w a x| ≤ Aa)
    (hfb : Analysis.cnorm m f ≤ ENNReal.ofReal Af) :
    ContDiff ℝ ∞ (fun x ↦ a x * f x) ∧ tsupport (fun x ↦ a x * f x) ⊆ Metric.ball (0 : R2) ℓ' ∧
      Analysis.cnorm m (fun x ↦ a x * f x) ≤ ENNReal.ofReal (2 ^ m * Aa * Af) := by
  have hsub : tsupport (fun x ↦ a x * f x) ⊆ Metric.ball (0 : R2) ℓ' :=
    (tsupport_mul_subset_right (f := a) (g := f)).trans hfs
  have hsub2 : tsupport (fun x ↦ a x * f x) ⊆ Metric.ball (0 : R2) 2 :=
    hsub.trans (Metric.ball_subset_ball (by linarith))
  have hfc : HasCompactSupport f := Layer.hasCompactSupport_of_tsupport_subset_ball hfs
  have hne : Analysis.cnorm m f ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hf.of_le (by exact_mod_cast le_top)) hfc).ne
  have hcnf : Analysis.cn m f ≤ Af := by
    unfold Analysis.cn; exact ENNReal.toReal_le_of_le_ofReal hAf hfb
  refine ⟨ha.mul hf, hsub, ?_⟩
  rw [← Analysis.cnormOn_eq_cnorm_of_tsupport_subset hsub2]
  apply BoussinesqBlowup.Analysis.cnormOn_le_of_forall
  intro w hw x hx
  have hA : ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) 2,
      |iteratedPartialDeriv v a y| ≤ Aa * (1 : ℝ) ^ v.length := by
    intro v hv y hy
    rw [one_pow, mul_one]
    exact hab v hv y (le_of_lt (by simpa using hy))
  have hB : ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) 2,
      |iteratedPartialDeriv v f y| ≤ Analysis.cn m f * (1 : ℝ) ^ v.length := by
    intro v hv y _
    rw [one_pow, mul_one]
    exact Analysis.abs_iterPartial_le_cn hne v hv y
  have h := Layer.abs_iteratedPartialDeriv_mul_le_pow_pow _ m a f Aa (Analysis.cn m f) 1 ha hf hAa
      (Analysis.cn_nonneg _ _) le_rfl
      hA hB w hw x hx
  rw [one_pow, mul_one] at h
  exact h.trans (by gcongr)

/-- The zero-mode part of the quadratic stretching term `stretchQuadO` of piece `j` is supported in
the ball of radius `γ* ℓ` with `C^{m0}` norm at most `A (log N) ^ a (κ / A_flat) N ^ (-3/4 - 16 β)`.
-/
private theorem lemma48_c_ring_s_cyl_8_aux_stretch (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr A a : ℝ, 0 ≤ A ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        ContDiff ℝ ∞ (Analysis.Pres.P0
          (Def46r.stretchQuadO B R p.N (pieceFam Pr p R Nprev j) j) t) ∧
        tsupport (Analysis.Pres.P0 (Def46r.stretchQuadO B R p.N (pieceFam Pr p R Nprev j) j) t) ⊆
          Metric.ball (0 : R2) (p.gammaStar * p.ell) ∧
        Analysis.cnorm p.m0 (Analysis.Pres.P0
          (Def46r.stretchQuadO B R p.N (pieceFam Pr p R Nprev j) j) t) ≤
          ENNReal.ofReal (A * Real.log p.N ^ a *
            (Real.sqrt (κ / B.Aflat) * Real.sqrt (κ / B.Aflat)) *
            p.N ^ (-(3 / 4 : ℝ) - 16 * p.β)) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, 0, le_rfl, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  set mtop : ℕ := k + 2 * Mβ + 2
  set L : ℕ := 2 ^ Mβ
  obtain ⟨Cq, hCq, eq, hstr⟩ := lemma48_c_ring_s_cyl_8_aux_stretchPres g k Mβ L
  obtain ⟨Cpm, hCpm, hPM⟩ := lemma48_c_ring_s_cyl_8_aux_PMinv Mβ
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
  set Cs : ℝ := 1 + ∑ i ∈ Finset.range (Mβ + 1), |C₀ i|
  have hCs1 : 1 ≤ Cs := by
    have : 0 ≤ ∑ i ∈ Finset.range (Mβ + 1), |C₀ i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  have hCi : ∀ i ≤ Mβ, |C₀ i| ≤ Cs := by
    intro i hi
    have : |C₀ i| ≤ ∑ i ∈ Finset.range (Mβ + 1), |C₀ i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (C₀ i)) (Finset.mem_range.mpr (by omega))
    linarith
  obtain ⟨N₂, hsumE⟩ := sumTo_envHyp_ring g Pr β Cg
  obtain ⟨N₃, hEH⟩ := envHyp_of_envBound_ring g Pr β Cg
  set A1 : ℝ := Cq * 2 ^ eq * (Cs ^ 2 * ((Mβ : ℝ) * ((L : ℝ) * (((L : ℝ) + 1) ^ 3 * 4096))))
  refine ⟨max (max N₁ N₂) N₃, 2 ^ k * Cpm * (2 * A1), Cg * ((Mβ : ℝ) + 1) +
      (Cg * eq + 2 * Cs), by positivity, ?_⟩
  intro p hp hN κ B R K Nprev hS hA j hj hjM t ht
  have hG := hS.gauge
  have hN₁ : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN₃ : N₃ ≤ p.N := le_trans (le_max_right _ _) hN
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
  have hG1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hγs : 1 ≤ p.gammaStar := hPH.one_le_γ
  have hγG : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hCXG : K.CX ≤ p.gauge Cg := hG.CX
  have hCX0 := K.CX_pos
  have hb0 : 0 ≤ p.gammaStar + K.CX := by linarith
  have hbG : p.gammaStar + K.CX ≤ 2 * p.gauge Cg := by linarith
  have hℓ1 : p.gammaStar * p.ell ≤ 1 := hPH.ℓ'_le.trans (min_le_left _ _)
  have hlam1 : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith [p.β_pos])
  set sq : ℝ := Real.sqrt (κ / B.Aflat)
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hν : B.nu κ p.N = p.N * sq := rfl
  set Cp : ℝ := max 0 (C₀ j * Real.log p.N ^ C₀ j)
  have hCp0 : 0 ≤ Cp := le_max_left _ _
  have hCpCs : Cp ≤ Cs * Real.log p.N ^ Cs := by
    refine max_le (by positivity) ?_
    rcases le_or_gt (C₀ j) 0 with hc | _
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hlog0 _)) (by positivity)
    · have h1 : C₀ j ≤ Cs := le_trans (le_abs_self _) (hCi j hjMβ)
      exact mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hlog1 h1) (Real.rpow_nonneg hlog0 _)
        (by linarith)
  set E1 : ℝ := envScale p R 1 t with hE1def
  obtain ⟨hgr0, hgr⟩ := hA t ht
  have hE10 : 0 ≤ E1 := (envScale_le_envScale_one_ring p R t hgr0 hN1 1 le_rfl).1
  have hE1 : E1 ≤ 64 * p.N ^ (-1 + p.β) := by
    rw [hE1def]; unfold envScale
    have : p.N ^ (-(p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by norm_num
    rw [this, mul_one]
    have hθ0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
    have hgs0 : 0 ≤ R.growth t * p.thetaSeed :=
      mul_nonneg hgr0 (by positivity)
    have h64 : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by nlinarith [hgr, hθ0, hgs0]
    exact h64
  have hk := Layer.m0_le_inv_eight_beta_sub_ten β hβ0 hβ80 k hkdef
  set Z := pieceFam Pr p R Nprev j
  have hZj : Z j = piece Pr p R Nprev j := rfl
  obtain ⟨-, hLom_j, -, -, -, hzom_j, -⟩ := piece_bands_ring Pr p R Nprev j hj
  have hpow : (2 : ℕ) ^ j ≤ L := Nat.pow_le_pow_right (by norm_num) hjMβ
  have hpow' : (2 : ℕ) ^ (j - 1) ≤ L :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le j 1)).trans hpow
  have hPjE : ∀ (l : ℕ), 1 ≤ l → l ≤ (piece Pr p R Nprev j).om.L → ∀ q : Fin 2,
      EnvHypRing g ((piece Pr p R Nprev j).om.g l q t) (p.gammaStar * p.ell)
        ((p.N * sq * (1 * (Cp * E1))) * l)
        (p.N ^ (2 * p.β)) (p.N * l) mtop ∧
      EnvHypRing g ((piece Pr p R Nprev j).om.g l q t) (p.gammaStar * p.ell)
        (p.N * sq * (1 * (Cp * E1)) * L)
        (p.N ^ (2 * p.β)) (p.N * l) mtop := by
    intro l hl hlL q
    obtain ⟨-, hom⟩ := (hEH p hp hN₃ R K Nprev hS (C₀ j) j mtop hEnv).1 j hj le_rfl t ht l hl q
    obtain ⟨hEj0, hEj⟩ := envScale_le_envScale_one_ring p R t hgr0 hN1 j hj
    have hlR : (l : ℝ) ≤ L := by exact_mod_cast hlL.trans (hLom_j.trans hpow)
    have h1 : C₀ j * Real.log p.N ^ C₀ j * envScale p R j t ≤ 1 * (Cp * E1) := by
      rw [one_mul]
      calc C₀ j * Real.log p.N ^ C₀ j * envScale p R j t ≤ Cp * envScale p R j t :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hEj0
        _ ≤ Cp * E1 := mul_le_mul_of_nonneg_left hEj hCp0
    have h2 : max 0 (B.nu κ p.N * l * (C₀ j * Real.log p.N ^ C₀ j * envScale p R j t)) ≤
        (p.N * sq * (1 * (Cp * E1))) * l := by
      refine max_le (by positivity) ?_
      rw [hν]
      calc p.N * sq * l * (C₀ j * Real.log p.N ^ C₀ j * envScale p R j t)
          ≤ p.N * sq * l * (1 * (Cp * E1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have h3 : (p.N * sq * (1 * (Cp * E1))) * l ≤ p.N * sq * (1 * (Cp * E1)) * L :=
      mul_le_mul_of_nonneg_left hlR (by positivity)
    exact ⟨envHypRing_mono_size hom h2,
        envHypRing_mono_size hom (h2.trans h3)⟩
  obtain ⟨hz1, ⟨-, hL1⟩, hE1Q⟩ := hsumE p hp hN₂ R K Nprev hS hA (C₀ j) j mtop hEnv j le_rfl t ht
  obtain ⟨_, ⟨-, hL2⟩, hE2P⟩ :=
    hsumE p hp hN₂ R K Nprev hS hA (C₀ j) j mtop hEnv (j - 1) (Nat.sub_le j 1) t ht
  obtain ⟨hsuppAll, hseed⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hS t ht
  have hKc : IsClosed (seedSupp Pr p R t) :=
    (isClosed_tsupport _).preimage (R.Phi B.tIn t).continuous
  have hstab := pjw_s_pot_6_auxdStable Pr p R Nprev j
  have hZv : ∀ i, (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t, (Z i).th.g l sl t x = 0) ∧
      (∀ (l : ℕ) (sl : Fin 2), ∀ x ∉ seedSupp Pr p R t, (Z i).om.g l sl t x = 0) := by
    intro i
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      have : Z 0 = Layer.Pres2.zero := (hstab 0).1 (Nat.zero_le _)
      rw [this]; exact ⟨Layer.pres_zero_eq_zero_off t _, Layer.pres_zero_eq_zero_off t _⟩
    rcases le_or_gt i j with hij | hij
    · have : Z i = piece Pr p R Nprev i := (hstab i).1 hij
      rw [this]
      constructor
      · intro l sl x hx
        exact image_eq_zero_of_notMem_tsupport fun h ↦ hx ((hsuppAll i hpos l sl).1 h)
      · intro l sl x hx
        exact image_eq_zero_of_notMem_tsupport fun h ↦ hx ((hsuppAll i hpos l sl).2.1 h)
    · have : Z i = Layer.Pres2.zero := (hstab i).2 hij
      rw [this]; exact ⟨Layer.pres_zero_eq_zero_off t _, Layer.pres_zero_eq_zero_off t _⟩
  have hregj : ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2), ContDiff ℝ ∞ ((Z j).om.g l q t) ∧
      tsupport ((Z j).om.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := fun l _ q ↦
    ⟨(piece_smooth_ring Pr β Cg p hp R K Nprev hS j hj t ht l q).2.1.1,
      ((hsuppAll j hj l q).2.1).trans hseed⟩
  have hregS : ∀ (l : ℕ), 1 ≤ l →
      ∀ (q : Fin 2), ContDiff ℝ ∞ ((sumTo Z (j - 1)).om.g l q t) ∧
      tsupport ((sumTo Z (j - 1)).om.g l q t) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
    fun l hl q ↦ ⟨(hE2P l hl q).2.smooth, (hE2P l hl q).2.supp⟩
  have hSv := (Layer.pres2_sum_eq_zero_off (F := fun i ↦ Z (i + 1)) (fun i ↦ hZv (i + 1)) (j - 1)).2
  set M₁ := Analysis.Pres.mul (vMpres g B.xc Mβ R.X p.N (Z j).om 1)
      (Layer.omToTrig (sumTo Z j).om) with hM₁
  set M₂ := Analysis.Pres.mul (vMpres g B.xc Mβ R.X p.N (sumTo Z (j - 1)).om 1)
      (Layer.omToTrig (Z j).om) with hM₂
  have hb1 := hstr B.xc R.X t hxc p.gammaStar K.CX (p.gammaStar * p.ell) hPH' p.N hN1 (Z j).om
      (sumTo Z j).om
    (p.N * sq * (1 * (Cp * E1))) (p.N * sq * (j * (Cp * E1)) * L) (p.N ^ (2 * p.β)) (by positivity)
      (by positivity)
    hlam1 (by rw [hZj]; exact hLom_j.trans hpow) (hL1.trans hpow) (fun s ↦ (hz1 s).2)
    (fun l hl hlL s ↦ by rw [hZj] at hlL ⊢; exact (hPjE l hl hlL s).1)
    (fun l hl hlL s ↦ by
      have hlR : (l : ℝ) ≤ L := by exact_mod_cast hlL.trans (hL1.trans hpow)
      exact envHypRing_mono_size ((hE1Q l hl s).2)
        (show B.nu κ p.N * (↑j * (max 0 (C₀ j * Real.log p.N ^ C₀ j) * envScale p R 1 t)) * ↑l ≤
          p.N * sq * (↑j * (Cp * E1)) * ↑L from by
            rw [hν]; exact mul_le_mul_of_nonneg_left hlR (by positivity)))
    (seedSupp Pr p R t) hKc hseed (by rw [hZj]; exact hregj) (hZv j).2 0 1
  have hb2 := hstr B.xc R.X t hxc p.gammaStar K.CX (p.gammaStar * p.ell) hPH' p.N hN1
      (sumTo Z (j - 1)).om (Z j).om
    (p.N * sq * (((j - 1 : ℕ) : ℝ) * (Cp * E1))) (p.N * sq * (1 * (Cp * E1)) * L) (p.N ^ (2 * p.β))
    (by positivity) (by positivity) hlam1 (hL2.trans hpow') (by rw [hZj]; exact hLom_j.trans hpow)
    (by rw [hZj]; exact fun s ↦ hzom_j s t)
    (fun l hl _ s ↦ by
      have := (hE2P l hl s).2
      rw [hν] at this
      have heq : p.N * sq * (((j - 1 : ℕ) : ℝ) * (Cp * E1)) * l =
          p.N * sq * (((j - 1 : ℕ) : ℝ) *
            (max 0 (C₀ j * Real.log p.N ^ C₀ j) * envScale p R 1 t)) * l := by
        rfl
      rw [heq]; exact this)
    (fun l hl hlL s ↦ by rw [hZj] at hlL ⊢; exact (hPjE l hl hlL s).2)
    (seedSupp Pr p R t) hKc hseed hregS hSv 0 1
  obtain ⟨s1, z1, -, c1⟩ := hb1
  obtain ⟨s2, z2, -, c2⟩ := hb2
  have hUM : ∀ (P : Analysis.Pres) (q : Fin 2), vMpres g B.xc p.M R.X p.N P q =
      vMpres g B.xc Mβ R.X p.N P q :=
    fun P q ↦ congrArg (fun M' : ℕ ↦ vMpres g B.xc M' R.X p.N P q) hM
  have hPMeq : B.PMinvR p.M t = Analysis.taylorTrunc Mβ (fun x ↦ (g.radN (B.xc t) x)⁻¹) := by
    rw [show p.M = Mβ from hM]; rfl
  obtain ⟨hPMs, hPMb⟩ := hPM g (B.xc t) hxc (p.gauge Cg) hG1 hS.r0_gauge.2
  set a : R2 → ℝ := fun x ↦ -B.PMinvR p.M t x with hadef
  have has : ContDiff ℝ ∞ a := by rw [hadef, hPMeq]; exact hPMs.neg
  have hab : ∀ w : List (Fin 2), w.length ≤ k → ∀ x : R2, ‖x‖ ≤ 2 → |iteratedPartialDeriv w a x| ≤
      Cpm * p.gauge Cg ^ (Mβ + 1) := by
    intro w _ x hx
    have e : a = fun x ↦ (-1 : ℝ) * Analysis.taylorTrunc Mβ (fun x ↦ (g.radN (B.xc t) x)⁻¹) x := by
      funext y; rw [hadef]; simp only [hPMeq]; ring
    rw [e, Analysis.iterPartial_const_mul, abs_mul]
    simp only [abs_neg, abs_one, one_mul]
    exact hPMb w x hx
  set f : R2 → ℝ := fun x ↦ M₁.g 0 1 t x + M₂.g 0 1 t x with hfdef
  have hF : Analysis.Pres.P0 (Def46r.stretchQuadO B R p.N Z j) t = fun x ↦ a x * f x := by
    funext x
    change (-B.PMinvR p.M t x) *
      (Analysis.Pres.coef (Analysis.Pres.mul (vMpres g B.xc p.M R.X p.N (Z j).om 1)
        (Layer.omToTrig (sumTo Z j).om)) 0 1 t x +
        Analysis.Pres.coef (Analysis.Pres.mul
          (vMpres g B.xc p.M R.X p.N (sumTo Z (j - 1)).om 1)
          (Layer.omToTrig (Z j).om))
          0 1 t x) = _
    unfold Analysis.Pres.coef
    rw [ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _)]
    simp only [hUM, hM₁, hM₂, hfdef, hadef]
  have hfs : ContDiff ℝ ∞ f := s1.add s2
  have hfz : ∀ x ∉ seedSupp Pr p R t, f x = 0 := fun x hx ↦ by
    change M₁.g 0 1 t x + M₂.g 0 1 t x = 0
    rw [z1 x hx, z2 x hx, add_zero]
  have hfsupp : tsupport f ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
    (Layer.tsupport_subset_of_eq_zero_off hKc (fun y hy ↦ hfz y hy)).trans hseed
  have hjR : (1 : ℝ) * j ≤ Mβ := by rw [one_mul]; exact_mod_cast hjMβ
  have hjR' : ((j - 1 : ℕ) : ℝ) * 1 ≤ Mβ := by
    rw [mul_one]; exact_mod_cast (Nat.sub_le j 1).trans hjMβ
  have a1 := lemma48_c_ring_s_cyl_8_aux_arith64 p.N (p.gauge Cg) (p.gammaStar + K.CX) Cq Cs sq E1
      (Real.log p.N) p.β Cg
    1 j eq k Mβ L Cp hN1 hb0 hbG hCq hCs1 hsq0 hE10 hE1 hlog1 rfl hCp0 hCpCs zero_le_one
    (Nat.cast_nonneg j) hjR (hp ▸ hβ0) (hp ▸ hk)
  have a2 := lemma48_c_ring_s_cyl_8_aux_arith64 p.N (p.gauge Cg) (p.gammaStar + K.CX) Cq Cs sq E1
      (Real.log p.N) p.β Cg
    ((j - 1 : ℕ) : ℝ) 1 eq k Mβ L Cp hN1 hb0 hbG hCq hCs1 hsq0 hE10 hE1 hlog1 rfl hCp0 hCpCs
    (Nat.cast_nonneg _) zero_le_one hjR' (hp ▸ hβ0) (hp ▸ hk)
  set T : ℝ := A1 * Real.log p.N ^ (Cg * ↑eq + 2 * Cs) * (sq * sq) * p.N ^
      (-(3 / 4 : ℝ) - 16 * p.β) with hT
  have hT0 : 0 ≤ T := by positivity
  have hL1' : (1 : ℝ) ≤ (L : ℝ) + 1 := by have : (0 : ℝ) ≤ L := Nat.cast_nonneg _; linarith
  have hup1 : ∀ (G1 G2 : ℝ), 0 ≤ G1 → 0 ≤ G2 →
      Cq * (p.gammaStar + K.CX) ^ eq * (G1 * G2 * ((L : ℝ) + 1) ^ 2 / p.N * (p.N ^ (2 * p.β)) ^ k) ≤
        Cq * (p.gammaStar + K.CX) ^ eq *
          (G1 * G2 * ((L : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1)) := by
    intro G1 G2 hG1 hG2
    have h2 : ((L : ℝ) + 1) ^ 2 ≤ ((L : ℝ) + 1) ^ 3 := pow_le_pow_right₀ hL1' (by norm_num)
    have h3 : (p.N ^ (2 * p.β)) ^ k ≤ (p.N ^ (2 * p.β)) ^ (k + 1) :=
      pow_le_pow_right₀ hlam1 (Nat.le_succ k)
    have : G1 * G2 * ((L : ℝ) + 1) ^ 2 / p.N * (p.N ^ (2 * p.β)) ^ k ≤
        G1 * G2 * ((L : ℝ) + 1) ^ 3 / p.N * (p.N ^ (2 * p.β)) ^ (k + 1) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      gcongr
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have c1' : Analysis.cnorm k (M₁.g 0 1 t) ≤ ENNReal.ofReal T :=
    c1.trans (ENNReal.ofReal_le_ofReal ((hup1 _ _ (by positivity) (by positivity)).trans a1))
  have c2' : Analysis.cnorm k (M₂.g 0 1 t) ≤ ENNReal.ofReal T := by
    refine c2.trans (ENNReal.ofReal_le_ofReal ((hup1 _ _ (by positivity) (by positivity)).trans ?_))
    exact a2
  have hfb : Analysis.cnorm k f ≤ ENNReal.ofReal (T + T) := by
    rw [ENNReal.ofReal_add hT0 hT0]
    exact (Analysis.cnorm_add_le (s1.of_le (by exact_mod_cast le_top))
        (s2.of_le (by exact_mod_cast le_top))).trans
      (add_le_add c1' c2')
  obtain ⟨hPs, hPsupp, hPb⟩ :=
    lemma48_c_ring_s_cyl_8_aux_polyMul k (by positivity) (by positivity) hℓ1 has hfs hfsupp
    hab hfb
  rw [hF, hm0]
  refine ⟨hPs, hPsupp, hPb.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hgpow : p.gauge Cg ^ (Mβ + 1) = Real.log p.N ^ (Cg * ((Mβ : ℝ) + 1)) := by
    unfold Layer.LayerParams.gauge
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]; push_cast; ring_nf
  have hlogs : Real.log p.N ^ (Cg * ((Mβ : ℝ) + 1)) * Real.log p.N ^ (Cg * ↑eq + 2 * Cs) =
      Real.log p.N ^ (Cg * ((Mβ : ℝ) + 1) + (Cg * ↑eq + 2 * Cs)) := by cas
  have hfin : 2 ^ k * (Cpm * p.gauge Cg ^ (Mβ + 1)) * (T + T) =
      2 ^ k * Cpm * (2 * A1) * Real.log p.N ^
        (Cg * ((Mβ : ℝ) + 1) + (Cg * ↑eq + 2 * Cs)) * (sq * sq) *
        p.N ^ (-(3 / 4 : ℝ) - 16 * p.β) := by
    rw [hT, ← hlogs, ← hgpow]; ring
  exact hfin.le

/-- Lemma 4.8 (c) on the ring: past a threshold in `N`, the quadratic vorticity part `FgO_quad` of
the force of piece `j` has `C^{m0}` norm at most `C (log N) ^ C (κ / A_flat) N ^ (-3/4 - 16 β)`, and
its velocity form has norm at most `N ^ (-1/2) / 10`. -/
theorem cnorm_quad_vorticity_le_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr C : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ j, 1 ≤ j → j ≤ p.M → ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm p.m0 (Def46r.FgO_quad B R p.N (pieceFam Pr p R Nprev j) j t) ≤
          ENNReal.ofReal (C * Real.log p.N ^ C * (κ / B.Aflat) * p.N ^ (-(3 / 4 : ℝ) - 16 * p.β)) ∧
        velCnormRing g (B.xc t) p.m0
          (velFormRing Kop (B.xc t) (Def46r.FgO_quad B R p.N (pieceFam Pr p R Nprev j) j t)) ≤
          ENNReal.ofReal (p.N ^ (-(1 / 2 : ℝ)) / 10) := by
  set k : ℕ := Nat.floor (1 / (8 * β)) - 10 with hkdef
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨0, 0, fun p hp _ ↦ ?_⟩
    exact absurd ⟨hp ▸ p.β_pos, hp ▸ p.β_le⟩ hβ
  obtain ⟨hβ0, hβ80⟩ := hβ
  obtain ⟨Nq, Aq, aq, hAq0, hq⟩ := s_lit3_1c_aux_coreQuad g Pr β Cg
  obtain ⟨Ns, As, as_, hAs0, hs⟩ := lemma48_c_ring_s_cyl_8_aux_stretch g Pr β Cg
  obtain ⟨CK, hCK⟩ := vM_ring_s_cyl_4_aux_p9_KN_cbound hK k
  set C : ℝ := max (Aq + As) (max (max aq as_) 1)
  have hAC : Aq + As ≤ C := le_max_left _ _
  have haqC : aq ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hasC : as_ ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  obtain ⟨N₃, habsorb⟩ := Layer.polylog_absorb (10 * ((CK : ℝ) * C)) (C + Cg) (1 / 4) (by norm_num)
  refine ⟨max (max Nq Ns) N₃, C, ?_⟩
  intro p hp hpN κ B R K Nprev hR hA j hj hjM t ht
  have hNq : Nq ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpN
  have hNs : Ns ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpN
  have hN₃ : N₃ ≤ p.N := le_trans (le_max_right _ _) hpN
  have hG := hR.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hm0 : p.m0 = k := by rw [hkdef]; unfold Layer.LayerParams.m0; rw [hp]
  have hPH := hR.phase t ht
  have hρR : p.gammaStar * p.ell ≤ g.R₀ / 2 :=
    le_trans hPH.ℓ'_le ((min_le_right _ _).trans (min_le_left _ _))
  have hκ0 : 0 ≤ κ := hG.kappa.1.le
  have hAf1 : 1 ≤ B.Aflat := hG.Aflat.1
  have hX0 : 0 ≤ κ / B.Aflat := div_nonneg hκ0 (by linarith)
  have hXle : κ / B.Aflat ≤ Real.log p.N ^ Cg :=
    (div_le_self hκ0 hAf1).trans hG.kappa.2.1
  have hsq2 : Real.sqrt (κ / B.Aflat) * Real.sqrt (κ / B.Aflat) = κ / B.Aflat :=
    Real.mul_self_sqrt hX0
  obtain ⟨hq1, hq2, hq3⟩ := hq p hp hNq R K Nprev hR hA j hj hjM t ht
  obtain ⟨hs1, hs2, hs3⟩ := hs p hp hNs R K Nprev hR hA j hj hjM t ht
  rw [hsq2] at hq3 hs3
  set S : ℝ := p.N ^ (-(3 / 4 : ℝ) - 16 * p.β) with hSdef
  have hS0 : 0 ≤ S := Real.rpow_nonneg hNpos.le _
  set F : R2 → ℝ := Def46r.FgO_quad B R p.N (pieceFam Pr p R Nprev j) j t
  have hF : F = fun x ↦ Analysis.Pres.P0 (Def46r.quadO B R p.N (pieceFam Pr p R Nprev j) j) t x +
      Analysis.Pres.P0 (Def46r.stretchQuadO B R p.N (pieceFam Pr p R Nprev j) j) t x := rfl
  have hdom : ∀ {A a : ℝ}, 0 ≤ A → a ≤ C → A * Real.log p.N ^ a * (κ / B.Aflat) * S ≤
      A * Real.log p.N ^ C * (κ / B.Aflat) * S := by
    intro A a hA0 haC
    have : Real.log p.N ^ a ≤ Real.log p.N ^ C := Real.rpow_le_rpow_of_exponent_le hlog1 haC
    gcongr
  have hsum : Analysis.cnorm p.m0 F ≤
      ENNReal.ofReal (C * Real.log p.N ^ C * (κ / B.Aflat) * S) := by
    rw [hF]
    refine (Analysis.cnorm_add_le (hq1.of_le (by exact_mod_cast le_top))
        (hs1.of_le (by exact_mod_cast le_top))).trans ?_
    refine (add_le_add hq3 hs3).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Aq * Real.log p.N ^ aq * (κ / B.Aflat) * S + As * Real.log p.N ^ as_ * (κ / B.Aflat) * S
        ≤ Aq * Real.log p.N ^ C * (κ / B.Aflat) * S + As * Real.log p.N ^ C * (κ / B.Aflat) * S :=
          add_le_add (hdom hAq0 haqC) (hdom hAs0 hasC)
      _ = (Aq + As) * Real.log p.N ^ C * (κ / B.Aflat) * S := by ring
      _ ≤ C * Real.log p.N ^ C * (κ / B.Aflat) * S := by gcongr
  refine ⟨hsum, ?_⟩
  have hFs : ContDiff ℝ ∞ F := by rw [hF]; exact hq1.add hs1
  have hUc :
      IsClosed (tsupport (Analysis.Pres.P0 (Def46r.quadO B R p.N (pieceFam Pr p R Nprev j) j) t) ∪
      tsupport (Analysis.Pres.P0 (Def46r.stretchQuadO B R p.N (pieceFam Pr p R Nprev j) j) t)) :=
    (isClosed_tsupport _).union (isClosed_tsupport _)
  have hFsupp : tsupport F ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    refine (Layer.tsupport_subset_of_eq_zero_off hUc (fun y hy ↦ ?_)).trans
        (Set.union_subset hq2 hs2)
    rw [Set.mem_union, not_or] at hy
    rw [hF]
    change Analysis.Pres.P0 _ t y + Analysis.Pres.P0 _ t y = 0
    rw [image_eq_zero_of_notMem_tsupport hy.1, image_eq_zero_of_notMem_tsupport hy.2, add_zero]
  have hFsupp' : tsupport F ⊆ Metric.closedBall (0 : R2) g.R₀ :=
    hFsupp.trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith [g.R₀_pos])))
  have hFc : HasCompactSupport F :=
    (isCompact_closedBall (0 : R2) g.R₀).of_isClosed_subset (isClosed_tsupport _) hFsupp'
  have hKN := hCK (B.xc t) (hR.wf.node_ok t ht) F hFs hFc hFsupp'
  change velCnormRing g (B.xc t) p.m0 (KN Kop (B.xc t) F) ≤ _
  rw [hm0] at hsum ⊢
  have habs := habsorb p.N hN₃
  have hreal : (CK : ℝ) * (C * Real.log p.N ^ C * (κ / B.Aflat) * S) ≤
      p.N ^ (-(1 / 2 : ℝ)) / 10 := by
    have h1 : (CK : ℝ) * (C * Real.log p.N ^ C * (κ / B.Aflat) * S) ≤
        ((CK : ℝ) * C) * Real.log p.N ^ (C + Cg) * S := by
      calc (CK : ℝ) * (C * Real.log p.N ^ C * (κ / B.Aflat) * S)
          ≤ (CK : ℝ) * (C * Real.log p.N ^ C * Real.log p.N ^ Cg * S) := by gcongr
        _ = ((CK : ℝ) * C) * (Real.log p.N ^ C * Real.log p.N ^ Cg) * S := by ring
        _ = ((CK : ℝ) * C) * Real.log p.N ^ (C + Cg) * S := by rw [← Real.rpow_add (by linarith)]
    have h2 : ((CK : ℝ) * C) * Real.log p.N ^ (C + Cg) ≤ p.N ^ (1 / 4 : ℝ) / 10 := by linarith
    have h3 : p.N ^ (1 / 4 : ℝ) / 10 * S ≤ p.N ^ (-(1 / 2 : ℝ)) / 10 := by
      rw [hSdef, div_mul_eq_mul_div, ← Real.rpow_add hNpos]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply Real.rpow_le_rpow_of_exponent_le hN1
      linarith [p.β_pos]
    calc (CK : ℝ) * (C * Real.log p.N ^ C * (κ / B.Aflat) * S) ≤
          ((CK : ℝ) * C) * Real.log p.N ^ (C + Cg) * S := h1
      _ ≤ p.N ^ (1 / 4 : ℝ) / 10 * S := mul_le_mul_of_nonneg_right h2 hS0
      _ ≤ _ := h3
  refine hKN.trans ?_
  calc (CK : ℝ≥0∞) * Analysis.cnorm k F
      ≤ (CK : ℝ≥0∞) * ENNReal.ofReal (C * Real.log p.N ^ C * (κ / B.Aflat) * S) := by gcongr
    _ = ENNReal.ofReal ((CK : ℝ) * (C * Real.log p.N ^ C * (κ / B.Aflat) * S)) := by norm_num
    _ ≤ ENNReal.ofReal (p.N ^ (-(1 / 2 : ℝ)) / 10) := ENNReal.ofReal_le_ofReal hreal

end EulerBlowup.Ring.Layer
