/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Original.Layer.TimeRates.Pieces.PieceRows

import CAS.CEGA
public import BoussinesqBlowup.Original.Layer.TimeRates.T3.PhaseRows.Leibniz

/-!
# Envelope time rows of the real packets of the pieces

`realPacket_pieces` proves the envelope time rows of the pieces that every term of the good force
uses: each piece and each partial sum of pieces has no harmonic 0, at most `2^jp` harmonics and
jointly smooth coefficients supported in the ball of radius `γ* ℓ`, and its time derivatives are
envelopes on the scale `N^(-2β)`. The rows stay true for larger sizes
(`timeRows_rowTh_quad_aux_etrMono`), and `realPacket_pieces_aux_slotOut` and
`realPacket_pieces_aux_assemble` unpack and repackage them for one presentation.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

/-- Unpacks the envelope time rows of a presentation whose harmonic 0 vanishes: every coefficient is
jointly smooth and supported in the ball of radius `r`, the time derivatives of order `i ≤ jm` of
the coefficients in harmonics `l ≥ 1` have `C^m` norm at most `G l i t λ^m` for `m ≤ imax`, and
those in harmonic 0 vanish in every norm. -/
private theorem realPacket_pieces_aux_slotOut {a b : ℝ} (Q : Analysis.Pres)
    {r lam N : ℝ} {jm imax : ℕ}
    (G : ℕ → ℕ → ℝ → ℝ)
    (hz : ∀ (q : Fin 2) (t : ℝ), Q.g 0 q t = fun _ ↦ 0)
    (h : ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2,
      EnvTimeRows (Icc a b) (Q.g l q) r (G l) lam (N * l) jm imax) :
    (∀ (l : ℕ) (q : Fin 2), EnvSmooth (Icc a b) (Q.g l q)) ∧
    (∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc a b, tsupport (Q.g l q t) ⊆ Metric.ball 0 r) ∧
    (∀ i ≤ jm, ∀ m ≤ imax, ∀ t ∈ Icc a b, ∀ (l : ℕ) (q : Fin 2), 1 ≤ l →
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ Q.g l q s x) (Icc a b) t) ≤
        ENNReal.ofReal (G l i t * lam ^ m)) ∧
    (∀ (i m : ℕ) (t : ℝ) (q : Fin 2) (c : ℝ), 0 ≤ c →
      Analysis.cnorm m (fun x ↦ iteratedDerivWithin i (fun s ↦ Q.g 0 q s x) (Icc a b) t) ≤
        ENNReal.ofReal c) := by
  have hz' : ∀ q : Fin 2, Q.g 0 q = fun _ _ ↦ 0 := fun q ↦ funext fun t ↦ hz q t
  have hemp : tsupport (fun _ : R2 ↦ (0 : ℝ)) = ∅ := by rw [tsupport_eq_empty_iff]; rfl
  refine ⟨fun l q ↦ ?_, fun l q t ht ↦ ?_, fun i hi m hm t ht l q hl ↦
      ((h l hl q).2 i hi t ht).bound m hm,
    fun i m t q c _ ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [hz' q]; exact contDiffOn_const
    · exact (h l hl q).1
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [hz q t, hemp]; exact Set.empty_subset _
    · have e := (h l hl q).2 0 (Nat.zero_le _) t ht
      simp only [iteratedDerivWithin_zero] at e
      exact e.supp
  · have hfun : (fun x ↦ iteratedDerivWithin i (fun s ↦ Q.g 0 q s x) (Icc a b) t) = fun _ ↦ 0 := by
      cas
    rw [hfun, Analysis.cnorm_zero]
    exact bot_le

/-- Packages the rows of `realPacket_pieces` for one presentation. From vanishing harmonic 0, at
most `2^jp` harmonics, and envelope time rows of size `A i t` for the temperature and `ν A i t l`
for the vorticity in each harmonic `l ≥ 1`, it derives joint smoothness, the support in the ball of
radius `r`, nonnegativity of the sizes, and the `C^m` bounds `A i t Λ^m` and `ν 2^jp A i t Λ^m` on
the time derivatives of all coefficients. -/
theorem realPacket_pieces_aux_assemble {a b : ℝ} (P : Pres2) {r Λ N ν : ℝ} {jm imax : ℕ} (jp : ℕ)
    (A : ℕ → ℝ → ℝ)
    (hν : 0 ≤ ν) (hA : ∀ i t, 0 ≤ A i t) (hΛ : 0 ≤ Λ)
    (hz : ∀ (q : Fin 2) (t : ℝ), P.th.g 0 q t = (fun _ ↦ 0) ∧ P.om.g 0 q t = (fun _ ↦ 0))
    (hL : P.th.L ≤ 2 ^ jp ∧ P.om.L ≤ 2 ^ jp)
    (h3 : ∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
      EnvTimeRows (Icc a b) (P.th.g l q) r (fun i t ↦ A i t) Λ (N * l) jm imax ∧
      EnvTimeRows (Icc a b) (P.om.g l q) r (fun i t ↦ ν * A i t * l) Λ (N * l) jm imax) :
    (∀ (q : Fin 2) (t : ℝ), P.th.g 0 q t = (fun _ ↦ 0) ∧ P.om.g 0 q t = (fun _ ↦ 0)) ∧
    (P.th.L ≤ 2 ^ jp ∧ P.om.L ≤ 2 ^ jp) ∧
    (∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
      EnvTimeRows (Icc a b) (P.th.g l q) r (fun i t ↦ A i t) Λ (N * l) jm imax ∧
      EnvTimeRows (Icc a b) (P.om.g l q) r (fun i t ↦ ν * A i t * l) Λ (N * l) jm imax) ∧
    (∀ (l : ℕ) (q : Fin 2), EnvSmooth (Icc a b) (P.th.g l q) ∧ EnvSmooth (Icc a b) (P.om.g l q)) ∧
    (∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc a b,
      tsupport (P.th.g l q t) ⊆ Metric.ball 0 r ∧ tsupport (P.om.g l q t) ⊆ Metric.ball 0 r) ∧
    (∀ (i : ℕ) (t : ℝ), 0 ≤ A i t) ∧
    (∀ (i : ℕ) (t : ℝ), 0 ≤ ν * 2 ^ jp * A i t) ∧
    (∀ i ≤ jm, ∀ m ≤ imax, ∀ t ∈ Icc a b, ∀ (l : ℕ) (q : Fin 2),
      (l ≤ P.th.L → Analysis.cnorm m (fun x ↦
        iteratedDerivWithin i (fun s ↦ P.th.g l q s x) (Icc a b) t) ≤
        ENNReal.ofReal (A i t * Λ ^ m)) ∧
      (l ≤ P.om.L → Analysis.cnorm m (fun x ↦
        iteratedDerivWithin i (fun s ↦ P.om.g l q s x) (Icc a b) t) ≤
        ENNReal.ofReal (ν * 2 ^ jp * A i t * Λ ^ m))) := by
  obtain ⟨hsT, hsuT, hrT, hzT⟩ :=
    realPacket_pieces_aux_slotOut P.th (fun _ i t ↦ A i t) (fun q t ↦ (hz q t).1)
    (fun l hl q ↦ (h3 l hl q).1)
  obtain ⟨hsO, hsuO, hrO, hzO⟩ :=
    realPacket_pieces_aux_slotOut P.om (fun l i t ↦ ν * A i t * l) (fun q t ↦ (hz q t).2)
    (fun l hl q ↦ (h3 l hl q).2)
  refine ⟨hz, hL, h3, fun l q ↦ ⟨hsT l q, hsO l q⟩, fun l q t ht ↦
      ⟨hsuT l q t ht, hsuO l q t ht⟩, hA,
    fun i t ↦ by have := hA i t; positivity, fun i hi m hm t ht l q ↦ ⟨fun hl ↦ ?_, fun hl ↦ ?_⟩⟩
  · rcases Nat.eq_zero_or_pos l with rfl | hl1
    · exact hzT i m t q _ (by have := hA i t; positivity)
    · exact hrT i hi m hm t ht l q hl1
  · rcases Nat.eq_zero_or_pos l with rfl | hl1
    · exact hzO i m t q _ (by have := hA i t; positivity)
    · refine (hrO i hi m hm t ht l q hl1).trans (ENNReal.ofReal_le_ofReal ?_)
      have hl2 : (l : ℝ) ≤ 2 ^ jp := by exact_mod_cast hl.trans hL.2
      have hAi := hA i t
      calc ν * A i t * l * Λ ^ m ≤ ν * A i t * 2 ^ jp * Λ ^ m := by gcongr
        _ = ν * 2 ^ jp * A i t * Λ ^ m := by ring

/-- Envelope time rows of the pieces, used by every term of the good force. There are constants
`Cω n` and a threshold such that, under the gauge, stage and amplitude hypotheses, background time
data of order `j` with rate `L ≥ Nprev`, and a bound `b̄ L^a` on the `a`-th time derivatives of the
amplitude generator for `a ≤ j`, the following holds for each piece `1 ≤ jp ≤ M`. Both the piece
itself and the sum of its first `cnt ≤ jp` pieces have no harmonic 0 and at most `2^jp` harmonics,
and their coefficients are jointly smooth and supported in the ball of radius `γ* ℓ`.

Their time derivatives of order `i ≤ j + 1` are envelopes on the scale `N^(-2β)` of size
`cnt Cω i (log N)^(Cω i) (L + b̄ σ)^i max(envScale_1(t), 0) N^(2βi)` for the temperature, with an
extra factor `ν l` in harmonic `l` for the vorticity. The statement also records
`1 ≤ N^(2β) ≤ N`. -/
theorem realPacket_pieces (Pr : Profiles) (β Cg : ℝ) (imax : ℕ) :
    ∃ Cω : ℕ → ℝ, (∀ n, 0 ≤ Cω n) ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      1 ≤ p.N ^ (2 * p.β) ∧ p.N ^ (2 * p.β) ≤ p.N ∧
      ∀ (jp : ℕ), 1 ≤ jp → jp ≤ p.M → ∀ (cnt : ℕ) (P : Pres2),
        (cnt = 1 ∧ P = pieceFam Pr p R Nprev jp jp ∨ cnt ≤ jp ∧
          P = Def46.sumTo (pieceFam Pr p R Nprev jp) cnt) →
        (∀ (q : Fin 2) (t : ℝ), P.th.g 0 q t = (fun _ ↦ 0) ∧ P.om.g 0 q t = (fun _ ↦ 0)) ∧
        (P.th.L ≤ 2 ^ jp ∧ P.om.L ≤ 2 ^ jp) ∧
        (∀ (l : ℕ), 1 ≤ l → ∀ (q : Fin 2),
          EnvTimeRows (Icc B.tIn B.τ) (P.th.g l q) (p.gammaStar * p.ell)
            (fun i t ↦ (cnt : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
              max (envScale p R 1 t) 0 * lamPow p i))
            (p.N ^ (2 * p.β)) (p.N * l) (j + 1) imax ∧
          EnvTimeRows (Icc B.tIn B.τ) (P.om.g l q) (p.gammaStar * p.ell)
            (fun i t ↦
              B.nu κ p.N * ((cnt : ℝ) *
                (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
                  max (envScale p R 1 t) 0 * lamPow p i)) * l)
            (p.N ^ (2 * p.β)) (p.N * l) (j + 1) imax) ∧
        (∀ (l : ℕ) (q : Fin 2), EnvSmooth (Icc B.tIn B.τ) (P.th.g l q) ∧
          EnvSmooth (Icc B.tIn B.τ) (P.om.g l q)) ∧
        (∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc B.tIn B.τ,
          tsupport (P.th.g l q t) ⊆ Metric.ball 0 (p.gammaStar * p.ell) ∧
            tsupport (P.om.g l q t) ⊆ Metric.ball 0 (p.gammaStar * p.ell)) ∧
        (∀ (i : ℕ) (t : ℝ), 0 ≤ (cnt : ℝ) *
          (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
            max (envScale p R 1 t) 0 * lamPow p i)) ∧
        (∀ (i : ℕ) (t : ℝ), 0 ≤ B.nu κ p.N * 2 ^ jp *
          ((cnt : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
            max (envScale p R 1 t) 0 * lamPow p i))) ∧
        (∀ i ≤ j + 1, ∀ m ≤ imax, ∀ t ∈ Icc B.tIn B.τ, ∀ (l : ℕ) (q : Fin 2),
          (l ≤ P.th.L → Analysis.cnorm m (fun x ↦
            iteratedDerivWithin i (fun s ↦ P.th.g l q s x) (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal ((cnt : ℝ) *
              (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
                max (envScale p R 1 t) 0 * lamPow p i) *
              (p.N ^ (2 * p.β)) ^ m)) ∧
          (l ≤ P.om.L → Analysis.cnorm m (fun x ↦
            iteratedDerivWithin i (fun s ↦ P.om.g l q s x) (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (B.nu κ p.N * 2 ^ jp *
              ((cnt : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
                max (envScale p R 1 t) 0 * lamPow p i)) *
              (p.N ^ (2 * p.β)) ^ m))) := by
  obtain ⟨Cω, hCω0, N₀, hETR⟩ := envTimeRows_pieces Pr β Cg imax
  refine ⟨Cω, hCω0, N₀, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hS hA j L hBT hNL bbar hbbar hB
  have hab : B.tIn < B.τ := hS.wf.tIn_lt
  have hN1 : 1 ≤ p.N := by have := Real.add_one_le_exp (1 : ℝ); linarith [hG.N_ge]
  have hN0 : 0 < p.N := by linarith
  have hβ0 : 0 < p.β := p.β_pos
  have hΛ1 : 1 ≤ p.N ^ (2 * p.β) := Real.one_le_rpow hN1 (by linarith)
  have hΛN : p.N ^ (2 * p.β) ≤ p.N := by
    conv_rhs => rw [← Real.rpow_one p.N]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [p.β_le])
  refine ⟨hΛ1, hΛN, ?_⟩
  intro jp hjp hjpM cnt P hP
  have hpc := hETR p hpβ hpN R K Nprev hG hS hA j L hBT hNL bbar hbbar hB
  have hlog0 : 0 ≤ Real.log p.N := Real.log_nonneg hN1
  have hL0 : 0 ≤ L := zero_le_one.trans (K.P_one.trans hBT.P_le)
  have hσ0 : 0 ≤ B.sigma κ := by unfold Background.sigma; exact Real.sqrt_nonneg _
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Background.nu; positivity
  have hlp : ∀ i, 0 ≤ lamPow p i := fun i ↦ by unfold lamPow; exact Real.rpow_nonneg hN0.le _
  have hA0 : ∀ (i : ℕ) (t : ℝ),
      0 ≤ Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i * max (envScale p R 1 t) 0 *
        lamPow p i := by
    intro i t
    have := hCω0 i
    have := hlp i
    have : 0 ≤ Real.log p.N ^ Cω i := Real.rpow_nonneg hlog0 _
    positivity
  have hcA0 : ∀ (i : ℕ) (t : ℝ),
      0 ≤ (cnt : ℝ) * (Cω i * Real.log p.N ^ Cω i * (L + bbar * B.sigma κ) ^ i *
        max (envScale p R 1 t) 0 * lamPow p i) :=
    fun i t ↦ mul_nonneg (Nat.cast_nonneg _) (hA0 i t)
  have hlamℓ : 1 ≤ p.N ^ (2 * p.β) * (p.gammaStar * p.ell) :=
    (((hpc jp hjp hjpM 1 le_rfl 0).1).2 0 (Nat.zero_le _) B.tIn ⟨le_rfl, hab.le⟩).lam_ell
  have hlamN : ∀ l : ℕ, 1 ≤ l → p.N ^ (2 * p.β) ≤ p.N * l := fun l hl ↦
    hΛN.trans (le_mul_of_one_le_right hN0.le (by exact_mod_cast hl))
  have hsize : ∀ i, 1 ≤ i → ∀ (n : ℕ), ∀ t ∈ Icc B.tIn B.τ,
      Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n * envScale p R i t * lamPow p n ≤
        Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n * max (envScale p R 1 t) 0 *
          lamPow p n := by
    intro i hi n t ht
    obtain ⟨hgr0, -⟩ := hA t ht
    have h1 := (envScale_le_envScale_one p R t hgr0 hN1 i hi).2.trans (le_max_left _ 0)
    have h2 : 0 ≤ Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n := by
      have := hCω0 n
      have : 0 ≤ Real.log p.N ^ Cω n := Real.rpow_nonneg hlog0 _
      positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) (hlp n)
  have hband : ∀ i, 1 ≤ i → i ≤ jp → ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2,
      EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i).th.g l q) (p.gammaStar * p.ell)
        (fun n t ↦ Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n *
          max (envScale p R 1 t) 0 * lamPow p n)
        (p.N ^ (2 * p.β)) (p.N * l) (j + 1) imax ∧
      EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i).om.g l q) (p.gammaStar * p.ell)
        (fun n t ↦ B.nu κ p.N *
          (Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n *
            max (envScale p R 1 t) 0 * lamPow p n) * l)
        (p.N ^ (2 * p.β)) (p.N * l) (j + 1) imax := by
    intro i hi hij l hl q
    obtain ⟨hth, hom⟩ := hpc i hi (hij.trans hjpM) l hl q
    refine ⟨timeRows_rowTh_quad_aux_etrMono hth fun n _ t ht ↦ hsize i hi n t ht,
      timeRows_rowTh_quad_aux_etrMono hom fun n _ t ht ↦ ?_⟩
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    calc B.nu κ p.N * l * (Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n *
        envScale p R i t * lamPow p n)
        ≤ B.nu κ p.N * l *
            (Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n *
              max (envScale p R 1 t) 0 * lamPow p n) :=
          mul_le_mul_of_nonneg_left (hsize i hi n t ht) (mul_nonneg hν0 hl0)
      _ = _ := by ring
  rcases hP with ⟨rfl, rfl⟩ | ⟨hcnt, rfl⟩
  · rw [(pieceFam_stable Pr p R Nprev jp jp).1 le_rfl]
    obtain ⟨hLth, hLom, -, -, hzth, hzom, -⟩ := piece_bands Pr p R Nprev jp hjp
    refine realPacket_pieces_aux_assemble (piece Pr p R Nprev jp) jp _ hν0 hcA0
        (zero_le_one.trans hΛ1)
      (fun q t ↦ ⟨hzth q t, hzom q t⟩) ⟨hLth, hLom⟩ fun l hl q ↦ ?_
    obtain ⟨hth, hom⟩ := hband jp hjp le_rfl l hl q
    exact ⟨timeRows_rowTh_quad_aux_etrMono hth fun n _ t _ ↦ by
      simp only [Nat.cast_one, one_mul]; exact le_rfl,
      timeRows_rowTh_quad_aux_etrMono hom fun n _ t _ ↦ by
        simp only [Nat.cast_one, one_mul]; exact le_rfl⟩
  · obtain ⟨hz, ⟨hL1, hL2⟩, hrows⟩ := timeRows_rowTh_quad_aux_sumEnvT Pr p R Nprev hab jp cnt hcnt
      (G := fun n t ↦ Cω n * Real.log p.N ^ Cω n * (L + bbar * B.sigma κ) ^ n *
        max (envScale p R 1 t) 0 * lamPow p n)
      hA0 hν0 hΛ1 hlamN hlamℓ fun i hi hin l hl q ↦ hband i hi (hin.trans hcnt) l hl q
    have hpow : 2 ^ cnt ≤ 2 ^ jp := Nat.pow_le_pow_right (by norm_num) hcnt
    exact realPacket_pieces_aux_assemble _ jp _ hν0 hcA0 (zero_le_one.trans hΛ1) hz
        ⟨hL1.trans hpow, hL2.trans hpow⟩ hrows

end Layer
end BoussinesqBlowup
