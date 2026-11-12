/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Layer.Recipe.Tables

public import EulerBlowup.Layer.TimeRates.Weights.Radial
public import EulerBlowup.Layer.Recipe.QuadPres

/-!
# The Duhamel step in time

The Duhamel representation of a piece as the time integral of its sources
(`timeRows_duhamelStep_ring_s_pot_2_aux_repr`) carries envelope time bounds from one piece to the
next (`timeRows_duhamelStep_ring_s_pot_2_aux_main`). The time rows of the radial weights and the
envelope time bounds are in `EulerBlowup.Layer.TimeRates.Weights.Radial`.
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

/-- A threshold past which `(log N) ^ Cg ≤ N ^ (β / 2)`. -/
private theorem timeRows_duhamelStep_ring_s_pot_2_aux_thr (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N → Real.log p.N ^ Cg ≤
      p.N ^ (p.β / 2) := by
  by_cases hβ : 0 < β
  · have hlo := (isLittleO_log_rpow_rpow_atTop Cg (by positivity : 0 < β / 2)).bound
        (c := 1) one_pos
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hlo
    refine ⟨max N₀ 1, fun p hpβ hpN ↦ ?_⟩
    have h := hN₀ p.N ((le_max_left _ _).trans hpN)
    have hN1 : 1 ≤ p.N := (le_max_right _ _).trans hpN
    have hN0 : 0 ≤ p.N := zero_le_one.trans hN1
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hN1) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hN0 _)] at h
    rw [hpβ]; exact h
  · exact ⟨0, fun p hpβ _ ↦ absurd (hpβ ▸ p.β_pos) hβ⟩

/-- The Duhamel representation of piece `i + 1`: its swirl and vorticity envelopes are the time
integrals from `t_in` of the envelope maps `envTh` and `envOm` applied to the negated error of piece
`i`. -/
private theorem timeRows_duhamelStep_ring_s_pot_2_aux_repr (Pr : Layer.Profiles)
    (p : Layer.LayerParams)
    {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (i : ℕ) (hi : 1 ≤ i)
    (l : ℕ) (q : Fin 2) :
    ((piece Pr p R Nprev (i + 1)).th.g l q = fun t x ↦ ∫ s in B.tIn..t,
        envTh R p.N l ((Analysis.Pres.neg (Ftilde Pr p R Nprev i).th).coef l q s)
          ((Analysis.Pres.neg (Ftilde Pr p R Nprev i).om).coef l q s) s t x) ∧
    ((piece Pr p R Nprev (i + 1)).om.g l q = fun t x ↦ ∫ s in B.tIn..t,
        envOm R p.N l ((Analysis.Pres.neg (Ftilde Pr p R Nprev i).th).coef l q s)
          ((Analysis.Pres.neg (Ftilde Pr p R Nprev i).om).coef l q s) s t x) := by
  have hi0 : i ≠ 0 := by omega
  have hpiece : piece Pr p R Nprev (i + 1) =
      Layer.duhamel R p.N (Layer.Pres2.neg (Ftilde Pr p R Nprev i)) := by
    change pieceFam Pr p R Nprev (i + 1) (i + 1) = _
    simp [pieceFam, hi0, Ftilde, Def46r.nextPiece]
  rw [hpiece]
  exact ⟨rfl, rfl⟩

/-- The Duhamel step in time with explicit constants. If the constants `Qe` and `Qs` satisfy
`Qs n k + 2 ^ n 2 ^ k (Qe n k + 2 Qe n (k + 1)) + Qe n k ≤ Qe (n + 1) k`, piece `i + 1` has the
envelope bound `Qe 0 k`, and the error of piece `i` has source time bounds `Qs m k` for `m ≤ n`,
then piece `i + 1` has envelope time bounds `Qe n' k` for `n' ≤ n + 1`. -/
private theorem timeRows_duhamelStep_ring_s_pot_2_aux_envStep (g : RingGeom)
    (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (i n : ℕ), 1 ≤ i → n ≤ j → ∀ (Qe Qs : ℕ → ℕ → ℝ), (∀ n k, 0 ≤ Qe n k) →
      (∀ n k, 0 ≤ Qs n k) →
      (∀ n k, Qs n k + 2 ^ n * 2 ^ k * (Qe n k + 2 * Qe n (k + 1)) + Qe n k ≤ Qe (n + 1) k) →
      (∀ (k : ℕ), ∀ t ∈ Icc B.tIn B.τ,
        EnvBoundAt (pieces Pr p R Nprev) p κ B R (Qe 0 k) (i + 1) k t) →
      (∀ m ≤ n, ∀ (k : ℕ), ∀ t ∈ Icc B.tIn B.τ,
        SrcTimeBoundAtR p R (Ftilde Pr p R Nprev) (fun _ ↦ Qs m k)
          (L + bbar * B.sigma κ) i m k t) →
      ∀ n' ≤ n + 1, ∀ (k : ℕ), ∀ t ∈ Icc B.tIn B.τ,
        EnvTimeBoundAtR p R (pieces Pr p R Nprev) (fun _ ↦ Qe n' k) (L + bbar * B.sigma κ)
          (i + 1) n' k t := by
  obtain ⟨N2, hN2⟩ := timeRows_duhamelStep_ring_s_pot_2_aux_thr β Cg
  refine ⟨N2,
      fun p hpβ hpN κ B R K Nprev hH hA j L hBT bbar hbbar hrows i n hi hnj Qe Qs hQe hQs hrec
    h0 hsrc ↦ ?_⟩
  have hG := hH.gauge
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hab.le
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hN1le : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNpos : 0 < p.N := by linarith
  have hlg : 1 ≤ Real.log p.N := by rwa [Real.le_log_iff_exp_le hNpos]
  have hL1 : 1 ≤ L := K.P_one.trans hBT.planar.P_le
  have hPL : K.P ≤ L := hBT.planar.P_le
  have hP0 : 0 ≤ K.P := zero_le_one.trans K.P_one
  have hL0 : 0 ≤ L := by linarith
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hLL' : L ≤ L + bbar * B.sigma κ := by have := mul_nonneg hbbar hσ0; linarith
  have hL'1 : 1 ≤ L + bbar * B.sigma κ := hL1.trans hLL'
  have hσbL' : B.sigma κ * bbar ≤ L + bbar * B.sigma κ := by nlinarith
  have hM1 : 1 ≤ p.M := by
    change 1 ≤ Nat.ceil (1 / p.β ^ 2)
    exact Nat.one_le_iff_ne_zero.2
        (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by have := p.β_pos; positivity)))
  have h43 : FirstOrderHypRing R p.N :=
    ⟨hwf, hG.kappa.1, lt_of_lt_of_le one_pos hG.Aflat.1, hNpos, hM1,
      hH.coefSmooth.1.continuousOn, hH.coefSmooth.2.1.continuousOn, hH.coefSmooth.2.2.continuousOn⟩
  have hAgen : ContDiffOn ℝ ∞ (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) := by
    have hfun : (fun s ↦ Layer.ampGen (R.a s) (R.b s)) = fun s ↦
        (R.a s) • Layer.ampGen 1 0 + (R.b s) • Layer.ampGen 0 1 := by
      funext s
      ext v i
      have h1 := Layer.ampGen_opNorm_apply_aux (R.a s) (R.b s) v
      have h2 := Layer.ampGen_opNorm_apply_aux (1 : ℝ) 0 v
      have h3 := Layer.ampGen_opNorm_apply_aux (0 : ℝ) 1 v
      fin_cases i
      · simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        simp [h1.1, h2.1, h3.1]
      · simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        simp [h1.2, h2.2, h3.2]
    rw [hfun]
    have ha : ContDiffOn ℝ ∞ R.a (Icc B.tIn B.τ) := hH.coefSmooth.1
    have hb : ContDiffOn ℝ ∞ R.b (Icc B.tIn B.τ) := hH.coefSmooth.2.1
    exact (ha.smul contDiffOn_const).add (hb.smul contDiffOn_const)
  have hρ1 : p.gammaStar * p.ell ≤ 1 := (hH.phase B.tIn htIn).ℓ'_le.trans (min_le_left _ _)
  have hjs := piece_jointSmooth_ring Pr β Cg p hpβ R K Nprev hH
  have hgr : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ R.growth t := fun t ht ↦ (hA t ht).1
  have hts : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have heS0 : ∀ (i' : ℕ), 1 ≤ i' → ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i' t := fun i' _ t ht ↦ by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hgr t ht) hts) (Real.rpow_nonneg hNpos.le _)
  have hlam0 : ∀ m, 0 ≤ Layer.lamPow p m := fun m ↦ by unfold Layer.lamPow; positivity
  have hlam : ∀ m m' : ℕ, m ≤ m' → Layer.lamPow p m ≤ Layer.lamPow p m' := fun m m' h ↦ by
    unfold Layer.lamPow
    refine Real.rpow_le_rpow_of_exponent_le hN1le ?_
    have : (m : ℝ) ≤ m' := by exact_mod_cast h
    have := p.β_pos
    nlinarith
  have hσg := sigma_le_gauge p R K Nprev Cg hCg hH
  have hσN : B.sigma κ ≤ p.N ^ (p.β / 2) :=
    hσg.2.trans (by have := hN2 p hpβ hpN; simpa [Layer.LayerParams.gauge] using this)
  set δ : ℝ := B.sigma κ * p.N ^ (-(3 * p.β / 2)) with hδ_def
  have hδ0 : 0 ≤ δ := mul_nonneg hσ0 (Real.rpow_nonneg hNpos.le _)
  have hee' : ∀ t ∈ Icc B.tIn B.τ, envScale p R i t * δ ≤ envScale p R (i + 1) t := by
    intro t ht
    unfold envScale
    have hexp : p.N ^ (-(p.β * ((i : ℝ) - 1))) * δ ≤ p.N ^ (-(p.β * (((i + 1 : ℕ) : ℝ) - 1))) := by
      have h1 : p.N ^ (-(p.β * ((i : ℝ) - 1))) * δ ≤
          p.N ^ (-(p.β * ((i : ℝ) - 1))) * (p.N ^ (p.β / 2) * p.N ^ (-(3 * p.β / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hσN (Real.rpow_nonneg hNpos.le _))
          (Real.rpow_nonneg hNpos.le _)
      refine h1.trans (le_of_eq ?_)
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1
      push_cast
      ring
    calc R.growth t * p.thetaSeed * p.N ^ (-(p.β * ((i : ℝ) - 1))) * δ
        = R.growth t * p.thetaSeed * (p.N ^ (-(p.β * ((i : ℝ) - 1))) * δ) := by ring
      _ ≤ R.growth t * p.thetaSeed * p.N ^ (-(p.β * (((i + 1 : ℕ) : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg (hgr t ht) hts)
  set lg := Real.log p.N with hlg_def
  set L' := L + bbar * B.sigma κ with hL'_def
  set eS : ℝ → ℝ := fun t ↦ max (envScale p R (i + 1) t) 0
  set eS' : ℝ → ℝ := fun t ↦ max (envScale p R i t) 0
  have heS_eq : ∀ t ∈ Icc B.tIn B.τ, eS t = envScale p R (i + 1) t :=
    fun t ht ↦ max_eq_left (heS0 (i + 1) (by omega) t ht)
  have heS'_eq : ∀ t ∈ Icc B.tIn B.τ, eS' t = envScale p R i t :=
    fun t ht ↦ max_eq_left (heS0 i hi t ht)
  set X : ℕ → ℕ → ℝ → ℝ := fun n k t ↦
      Qe n k * lg ^ Qe n k * L' ^ n * eS t * Layer.lamPow p (k + n) with hX_def
  set SH : ℕ → ℕ → ℝ → ℝ := fun n k t ↦
    Qs n k * lg ^ Qs n k * L' ^ n * eS' t * Layer.lamPow p (k + n) * δ with hSH_def
  have hX : ∀ n k t, 0 ≤ X n k t := fun n k t ↦ by
    have := hQe n k; have := hlam0 (k + n); have : 0 ≤ eS t := le_max_right _ _
    simp only [hX_def]; positivity
  have hSH : ∀ n k t, 0 ≤ SH n k t := fun n k t ↦ by
    have := hQs n k; have := hlam0 (k + n); have : 0 ≤ eS' t := le_max_right _ _
    simp only [hSH_def]; positivity
  have hσbPL' : B.sigma κ * bbar + K.P ≤ L + bbar * B.sigma κ := by nlinarith
  have hrcadd : ∀ n₀ k t, Layer.rowConv (fun m _ _ ↦ (B.sigma κ * bbar + K.P) * L ^ m) X n₀ k t =
      Layer.rowConv (fun m _ _ ↦ B.sigma κ * bbar * L ^ m) X n₀ k t +
        Layer.rowConv (fun m _ _ ↦ K.P * L ^ m) X n₀ k t := by
    intro n₀ k t
    simp only [Layer.rowConv, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hcl : ∀ n₀, n₀ < n + 1 → ∀ (k : ℕ), ∀ t ∈ Icc B.tIn B.τ,
      SH n₀ k t + Layer.rowConv (fun m _ _ ↦ B.sigma κ * bbar * L ^ m) X n₀ k t +
        Layer.rowConv (fun m _ _ ↦ K.P * L ^ m) X n₀ k t +
        2 * Layer.rowConv (fun m _ _ ↦ L ^ (m + 1)) (fun m k t ↦ X m (k + 1) t) n₀ k t ≤
          X (n₀ + 1) k t := by
    intro n₀ _ k t ht
    have he : 0 ≤ eS t := le_max_right _ _
    have he' : 0 ≤ eS' t := le_max_right _ _
    have hee't : eS' t * δ ≤ eS t := by rw [heS_eq t ht, heS'_eq t ht]; exact hee' t ht
    have h := Layer.timeRows_pieces_aux_closure lg L' L (B.sigma κ * bbar + K.P) δ eS eS'
        (Layer.lamPow p)
      hlg hL'1 hL0 hLL' hσbPL' hδ0 hlam0 hlam Qe Qs hQe hQs hrec n₀ k t
      he he' hee't
    rw [hrcadd] at h
    simpa only [hX_def, hSH_def, add_assoc] using h
  set Agen : ℝ → (R2 →L[ℝ] R2) := fun s ↦ Layer.ampGen (R.a s) (R.b s) with hAgen_def
  have hArows : Layer.FunTimeRows (Icc B.tIn B.τ) Agen j (fun a ↦ bbar * L ^ a) := ⟨hAgen, hrows⟩
  set Lm0 : (R2 →L[ℝ] R2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.apply ℝ R2 (e 1)) with hLm0_def
  set Lm1 : (R2 →L[ℝ] R2) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.apply ℝ R2 (e 0)) with hLm1_def
  have hLm0a : ∀ s, Lm0 (Agen s) = R.a s := fun s ↦ by
    simp only [hLm0_def, hAgen_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        PiLp.proj_apply,
      (Layer.ampGen_opNorm_apply_aux _ _ _).1]
    simp [e]
  have hLm1b : ∀ s, Lm1 (Agen s) = R.b s := fun s ↦ by
    simp only [hLm1_def, hAgen_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        PiLp.proj_apply,
      (Layer.ampGen_opNorm_apply_aux _ _ _).2]
    simp [e]
  have hLmn : ∀ (c : Fin 2) (v : R2), ‖v‖ ≤ 1 →
      ‖(EuclideanSpace.proj (𝕜 := ℝ) c).comp (ContinuousLinearMap.apply ℝ R2 v)‖ ≤ 1 := fun c v hv ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ by
      calc ‖((EuclideanSpace.proj (𝕜 := ℝ) c).comp (ContinuousLinearMap.apply ℝ R2 v)) T‖ =
            |T v c| := by simp
        _ ≤ ‖T v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (T v) c
        _ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
        _ ≤ 1 * ‖T‖ := by nlinarith [norm_nonneg T]
  have he1 : ‖(e 1 : R2)‖ ≤ 1 := by simp [e]
  have he0 : ‖(e 0 : R2)‖ ≤ 1 := by simp [e]
  have hLm0n : ‖Lm0‖ ≤ 1 := hLmn 0 (e 1) he1
  have hLm1n : ‖Lm1‖ ≤ 1 := hLmn 1 (e 0) he0
  have haRows := Layer.funTimeRows_clm hab Lm0 Agen j _ hArows
  have hbRows := Layer.funTimeRows_clm hab Lm1 Agen j _ hArows
  intro n' hn' k t ht l q
  simp only [pieces]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · obtain ⟨-, -, -, -, hth0, hom0, -, -⟩ := piece_bands_ring Pr p R Nprev (i + 1) (by omega)
    have e0 :
        (fun x ↦ iteratedDerivWithin n' (fun s ↦
          (piece Pr p R Nprev (i + 1)).th.g 0 q s x) (Icc B.tIn B.τ) t) =
        fun _ ↦ iteratedDerivWithin n' (fun _ : ℝ ↦ (0 : ℝ)) (Icc B.tIn B.τ) t := by cas
    have e1 :
        (fun x ↦ iteratedDerivWithin n' (fun s ↦
          (piece Pr p R Nprev (i + 1)).om.g 0 q s x) (Icc B.tIn B.τ) t) =
        fun _ ↦ iteratedDerivWithin n' (fun _ : ℝ ↦ (0 : ℝ)) (Icc B.tIn B.τ) t := by cas
    rw [e0, e1]
    exact ⟨Layer.timeRows_neg_Ppos_aux_zero _ _ _ _ _, Layer.timeRows_neg_Ppos_aux_zero _ _ _ _ _⟩
  set ν : ℝ := B.nu κ p.N * l
  have hν : 0 < ν := by
    have h1 : 0 < B.nu κ p.N := by
      unfold Layer.Background.nu
      exact mul_pos hNpos (Real.sqrt_pos.2 (div_pos h43.kappa_pos h43.Aflat_pos))
    have h2 : (0 : ℝ) < l := by exact_mod_cast hl
    exact mul_pos h1 h2
  set Fθ := (Ftilde Pr p R Nprev i).th
  set Fω := (Ftilde Pr p R Nprev i).om
  obtain ⟨-, -, hFθs, hFωs⟩ := hjs i hi l q
  have hcθ := Layer.timeRows_pieces_aux_negCoef Fθ l q hFθs
  have hcω := Layer.timeRows_pieces_aux_negCoef Fω l q hFωs
  set hθ : ℝ → R2 → ℝ := (Analysis.Pres.neg Fθ).coef l q
  set hω : ℝ → R2 → ℝ := (Analysis.Pres.neg Fω).coef l q
  obtain ⟨hreθ, hreω⟩ := timeRows_duhamelStep_ring_s_pot_2_aux_repr Pr p R Nprev i hi l q
  set E0 : ℝ → R2 → ℝ := fun t x ↦ ∫ s in B.tIn..t, envTh R p.N l (hθ s) (hω s) s t x
  set E1 : ℝ → R2 → ℝ := fun t x ↦ ∫ s in B.tIn..t, envOm R p.N l (hθ s) (hω s) s t x
  have hE0eq : (piece Pr p R Nprev (i + 1)).th.g l q = E0 := hreθ
  have hE1eq : (piece Pr p R Nprev (i + 1)).om.g l q = E1 := hreω
  obtain ⟨hE0s, hE1s, -, -⟩ := hjs (i + 1) (by omega) l q
  rw [hE0eq] at hE0s
  rw [hE1eq] at hE1s
  have hsupp : ∀ t ∈ Icc B.tIn B.τ, tsupport (E0 t) ⊆ Metric.ball 0 (p.gammaStar * p.ell) ∧
      tsupport (E1 t) ⊆ Metric.ball 0 (p.gammaStar * p.ell) := by
    intro t ht
    obtain ⟨hpc, hball⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
    obtain ⟨h1, h2, -, -⟩ := hpc (i + 1) (by omega) l q
    rw [hE0eq] at h1
    rw [hE1eq] at h2
    exact ⟨h1.trans hball, h2.trans hball⟩
  set α : ℝ → ℝ := fun t ↦ B.sigma κ * R.a t / ν with hα_def
  set βc : ℝ → ℝ := fun t ↦ ν * (B.sigma κ * R.b t) with hβc_def
  have hαf : α = fun t ↦ (B.sigma κ / ν) • Lm0 (Agen t) := by
    funext t; rw [hLm0a, smul_eq_mul]; simp only [hα_def]; ring
  have hβf : βc = fun t ↦ (ν * B.sigma κ) • Lm1 (Agen t) := by
    funext t; rw [hLm1b, smul_eq_mul]; simp only [hβc_def]; ring
  have hαR :=
    (Layer.funTimeRows_add_smul hab (fun t ↦ Lm0 (Agen t)) (fun t ↦ Lm0 (Agen t)) j _
      _ haRows haRows
    (B.sigma κ / ν)).2
  have hβR :=
    (Layer.funTimeRows_add_smul hab (fun t ↦ Lm1 (Agen t)) (fun t ↦ Lm1 (Agen t)) j _
      _ hbRows hbRows
    (ν * B.sigma κ)).2
  rw [← hαf] at hαR
  rw [← hβf] at hβR
  have hαr : ∀ m ≤ n, ∀ t ∈ Icc B.tIn B.τ, ν * |iteratedDerivWithin m α (Icc B.tIn B.τ) t| ≤
      B.sigma κ * bbar * L ^ m ∧
      |iteratedDerivWithin m βc (Icc B.tIn B.τ) t| ≤ ν * (B.sigma κ * bbar * L ^ m) := by
    intro m hm t ht
    have hmj : m ≤ j := hm.trans hnj
    have h1 := hαR.2 m hmj t ht
    have h2 := hβR.2 m hmj t ht
    rw [Real.norm_eq_abs] at h1 h2
    have hbL : 0 ≤ bbar * L ^ m := mul_nonneg hbbar (pow_nonneg hL0 m)
    constructor
    · have h3 : |iteratedDerivWithin m α (Icc B.tIn B.τ) t| ≤ B.sigma κ / ν * (bbar * L ^ m) := by
        refine h1.trans ?_
        rw [abs_of_nonneg (div_nonneg hσ0 hν.le)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hbL hLm0n) (div_nonneg hσ0 hν.le)
      calc ν * |iteratedDerivWithin m α (Icc B.tIn B.τ) t| ≤ ν * (B.sigma κ / ν * (bbar * L ^ m)) :=
            mul_le_mul_of_nonneg_left h3 hν.le
        _ = B.sigma κ * bbar * L ^ m := by field_simp
    · refine h2.trans ?_
      rw [abs_of_nonneg (mul_nonneg hν.le hσ0)]
      calc ν * B.sigma κ * (‖Lm1‖ * (bbar * L ^ m)) ≤ ν * B.sigma κ * (bbar * L ^ m) :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hbL hLm1n) (mul_nonneg hν.le hσ0)
        _ = ν * (B.sigma κ * bbar * L ^ m) := by ring
  have hmain := Layer.timeRows_pieces_aux_transportGrowth hab hρ1 ν hν E0 E1 hθ hω α βc B.mu
      (fun t ↦ B.D t)
    hE0s hE1s hcθ.1 hcω.1 hαR.1 hβR.1 hBT.smoothMu hBT.planar.smoothD hsupp
    (fun t ht x ↦ timeRows_duhamelStep_ring_s_pot_2_aux_duhPDE R p.N h43 l hl hθ
      hω hcθ.1 hcω.1 t ht x)
    n X SH (fun m ↦ B.sigma κ * bbar * L ^ m) (fun m ↦ K.P * L ^ m) (fun m ↦ L ^ (m + 1)) hX hSH
    (fun m ↦ mul_nonneg (mul_nonneg hσ0 hbbar) (pow_nonneg hL0 m)) (fun m ↦
      mul_nonneg hP0 (pow_nonneg hL0 m))
    (fun m ↦ pow_nonneg hL0 _) ?_ ?_ hαr
    (fun m hm t ht ↦ hBT.dtMu m (hm.trans hnj) t ht)
    (fun m hm t ht ↦ hBT.planar.dtD m (hm.trans hnj) t ht) hcl
    n' (by omega) k t ht
  rotate_left
  · intro k t ht
    have h := h0 k t ht l q
    simp only [pieces] at h
    rw [hE0eq, hE1eq] at h
    have eX : Qe 0 k * Real.log p.N ^ Qe 0 k * envScale p R (i + 1) t *
        Layer.lamPow p k = X 0 k t := by
      cas
    rw [eX] at h
    exact h
  · intro m hm k t ht
    have h := hsrc m hm k t ht l q
    have eS : Qs m k * Real.log p.N ^ Qs m k * (L + bbar * B.sigma κ) ^ m * B.sigma κ *
        envScale p R i t *
        Layer.lamPow p (k + m) * p.N ^ (-(3 * p.β / 2)) = SH m k t := by
      simp only [hSH_def, heS'_eq t ht, hlg_def, hL'_def, hδ_def]; ring
    rw [eS] at h
    exact ⟨hcθ.2 m k t _ (hSH m k t) h.1, hcω.2 m k t _ (mul_nonneg hν.le (hSH m k t)) h.2⟩
  rw [hE0eq, hE1eq]
  have eX : (fun _ : ℕ ↦ Qe n' k) (n' + k) * Real.log p.N ^ (fun _ : ℕ ↦ Qe n' k) (n' + k) *
      (L + bbar * B.sigma κ) ^ n' *
      envScale p R (i + 1) t * Layer.lamPow p (k + n') = X n' k t := by cas
  rw [eX]
  exact hmain

/-- An envelope time bound with constants `Cp` also holds with any `Cp'` that is at least `Cp` at
the order `j' + k`. -/
theorem timeRows_duhamelStep_ring_s_pot_2_aux_monoR {g : RingGeom} (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Z : ℕ → Layer.Pres2) (Cp Cp' : ℕ → ℝ) (L : ℝ) (i j' k : ℕ) (t : ℝ)
    (h : EnvTimeBoundAtR p R Z Cp L i j' k t) (hle : Cp (j' + k) ≤ Cp' (j' + k))
    (h0 : 0 ≤ Cp (j' + k))
    (hlog : 1 ≤ Real.log p.N) (hL : 0 ≤ L) (henv : 0 ≤ envScale p R i t) (hν : 0 ≤ B.nu κ p.N)
    (hN : 0 < p.N) :
    EnvTimeBoundAtR p R Z Cp' L i j' k t := by
  intro l q
  obtain ⟨h1, h2⟩ := h l q
  have hlam : 0 ≤ Layer.lamPow p (k + j') := by unfold Layer.lamPow; exact Real.rpow_nonneg hN.le _
  have hC' : 0 ≤ Cp' (j' + k) := h0.trans hle
  have hkey : Cp (j' + k) * Real.log p.N ^ Cp (j' + k) ≤
      Cp' (j' + k) * Real.log p.N ^ Cp' (j' + k) :=
    mul_le_mul hle (Real.rpow_le_rpow_of_exponent_le hlog hle)
      (Real.rpow_nonneg (by linarith) _) hC'
  have hmain : Cp (j' + k) * Real.log p.N ^ Cp (j' + k) * L ^ j' * envScale p R i t *
      Layer.lamPow p (k + j') ≤
      Cp' (j' + k) * Real.log p.N ^ Cp' (j' + k) * L ^ j' * envScale p R i t *
        Layer.lamPow p (k + j') :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkey (pow_nonneg hL _)) henv) hlam
  refine ⟨h1.trans (ENNReal.ofReal_le_ofReal hmain), h2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_left hmain (mul_nonneg hν (Nat.cast_nonneg _))

/-- The Duhamel step in time. Above a threshold, for every `n`, piece `j ≥ 1` and source constants
`Cs` there are constants `Ce` such that smooth sources of piece `j` with source time bounds up to
order `n` make piece `j + 1` jointly smooth with envelope time bounds up to order `n + 1`. -/
theorem timeRows_duhamelStep_ring_s_pot_2_aux_main (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (n j : ℕ), 1 ≤ j → ∀ Cs : ℕ → ℝ, (∀ m, 0 ≤ Cs m) → ∃ Ce : ℕ → ℝ, (∀ m, 0 ≤ Ce m) ∧
      ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L → n ≤ jt →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      j ≤ p.M →
      (∀ (l : ℕ) (q : Fin 2), Layer.EnvSmooth (Icc B.tIn B.τ) ((Ftilde Pr p R Nprev j).th.g l q) ∧
        Layer.EnvSmooth (Icc B.tIn B.τ) ((Ftilde Pr p R Nprev j).om.g l q)) →
      (∀ n' ≤ n, ∀ (k : ℕ), ∀ t ∈ Icc B.tIn B.τ,
        SrcTimeBoundAtR p R (Ftilde Pr p R Nprev) Cs (L + bbar * B.sigma κ) j n' k t) →
      (∀ (l : ℕ) (q : Fin 2), Layer.EnvSmooth (Icc B.tIn B.τ)
        ((piece Pr p R Nprev (j + 1)).th.g l q) ∧
        Layer.EnvSmooth (Icc B.tIn B.τ) ((piece Pr p R Nprev (j + 1)).om.g l q)) ∧
      ∀ n' ≤ n + 1, ∀ (k : ℕ), ∀ t ∈ Icc B.tIn B.τ,
        EnvTimeBoundAtR p R (pieces Pr p R Nprev) Ce (L + bbar * B.sigma κ) (j + 1) n' k t := by
  obtain ⟨N1, hN1⟩ := timeRows_duhamelStep_ring_s_pot_2_aux_envStep g Pr β Cg hCg
  obtain ⟨N3, hN3⟩ := envBound_recipe_ring g Pr β Cg hCg
  refine ⟨max (max N1 N3) (Real.exp 1), fun n j hj Cs hCs ↦ ?_⟩
  have hC0ex := fun k ↦ hN3 k (j + 1) (by omega)
  choose C0 hC0 using hC0ex
  set Qs : ℕ → ℕ → ℝ := fun n k ↦ Cs (n + k)
  set Qe : ℕ → ℕ → ℝ := fun n ↦
    Nat.rec (motive := fun _ ↦ ℕ → ℝ) (fun k ↦ max (C0 k) 0)
      (fun n QeN k ↦ Qs n k + 2 ^ n * 2 ^ k * (QeN k + 2 * QeN (k + 1)) + QeN k) n
  have hQe0 : ∀ k, Qe 0 k = max (C0 k) 0 := fun k ↦ rfl
  have hQeS : ∀ n k, Qe (n + 1) k = Qs n k + 2 ^ n * 2 ^ k * (Qe n k + 2 * Qe n (k + 1)) + Qe n k :=
    fun n k ↦ rfl
  have hQs : ∀ n k, 0 ≤ Qs n k := fun n k ↦ hCs _
  have hQe : ∀ n k, 0 ≤ Qe n k := by
    intro n
    induction n with
    | zero => intro k; rw [hQe0]; exact le_max_right _ _
    | succ n ih => intro k; rw [hQeS]; have := ih k; have := ih (k + 1); have := hQs n k; positivity
  have hrec : ∀ n k, Qs n k + 2 ^ n * 2 ^ k * (Qe n k + 2 * Qe n (k + 1)) + Qe n k ≤ Qe (n + 1) k :=
    fun n k ↦ (hQeS n k).symm.le
  set Ce : ℕ → ℝ := fun s ↦ ∑ m ∈ Finset.range (s + 1), Qe m (s - m) with hCe_def
  have hCe0 : ∀ s, 0 ≤ Ce s := fun s ↦ Finset.sum_nonneg fun m _ ↦ hQe _ _
  have hCeQ : ∀ n' k, Qe n' k ≤ Ce (n' + k) := by
    intro n' k
    have h := Finset.single_le_sum (f := fun m ↦ Qe m (n' + k - m)) (fun m _ ↦ hQe m _)
      (Finset.mem_range.mpr (show n' < n' + k + 1 by omega))
    simpa [hCe_def, Nat.add_sub_cancel_left] using h
  refine ⟨Ce, hCe0,
      fun p hpβ hpN κ B R K Nprev hH hA jt L hBT _ hnj bbar hbbar hrows hjM _ hsrc ↦ ?_⟩
  have hN1' : N1 ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN
  have hN3' : N3 ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN
  have hNe : Real.exp 1 ≤ p.N := (le_max_right _ _).trans hpN
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hlog : 1 ≤ Real.log p.N := by rwa [Real.le_log_iff_exp_le hNpos]
  have hjs := piece_jointSmooth_ring Pr β Cg p hpβ R K Nprev hH
  have hgr : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ R.growth t := fun t ht ↦ (hA t ht).1
  have hts : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have henv : ∀ (i' : ℕ), ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i' t := fun i' t ht ↦ by
    unfold envScale
    exact mul_nonneg (mul_nonneg (hgr t ht) hts) (Real.rpow_nonneg hNpos.le _)
  have hν0 : 0 ≤ B.nu κ p.N := by
    unfold Layer.Background.nu
    exact (mul_pos hNpos (Real.sqrt_pos.2
        (div_pos hH.gauge.kappa.1 (lt_of_lt_of_le one_pos hH.gauge.Aflat.1)))).le
  have hL0 : 0 ≤ L + bbar * B.sigma κ := by
    have hL1 : 1 ≤ L := K.P_one.trans hBT.planar.P_le
    have : 0 ≤ bbar * B.sigma κ := mul_nonneg hbbar (Real.sqrt_nonneg _)
    linarith
  refine ⟨fun l q ↦ ⟨(hjs (j + 1) (by omega) l q).1, (hjs (j + 1) (by omega) l q).2.1⟩, ?_⟩
  have h0 : ∀ (k : ℕ), ∀ t ∈ Icc B.tIn B.τ,
      EnvBoundAt (pieces Pr p R Nprev) p κ B R (Qe 0 k) (j + 1) k t := by
    intro k t ht
    rw [hQe0]
    exact envBound_recipe_ring_s_unq_1_aux_mono _ p κ B R _ _ _ _ t
        (hC0 k p hpβ hN3' R K Nprev hH hA (by omega) t ht) (le_max_left _ _) (le_max_right _ _) hlog
        (henv _ t ht) hν0
  have hsrc' : ∀ m ≤ n, ∀ (k : ℕ), ∀ t ∈ Icc B.tIn B.τ,
      SrcTimeBoundAtR p R (Ftilde Pr p R Nprev) (fun _ ↦ Qs m k) (L + bbar * B.sigma κ) j m k t :=
    fun m hm k t ht ↦ hsrc m hm k t ht
  intro n' hn' k t ht
  have h := hN1 p hpβ hN1' R K Nprev hH hA jt L hBT bbar hbbar hrows j n hj hnj Qe Qs hQe hQs hrec
      h0 hsrc' n' hn' k t ht
  exact timeRows_duhamelStep_ring_s_pot_2_aux_monoR p R _ (fun _ ↦ Qe n' k) Ce _ _ _ _ t h
      (hCeQ n' k) (hQe n' k)
    hlog hL0 (henv _ t ht) hν0 hNpos

end Layer
end Ring
end EulerBlowup
