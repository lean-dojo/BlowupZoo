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
import BoussinesqBlowup.Layer.Stage.StageProposition.Force
import BoussinesqBlowup.Layer.TimeRates.Force.Total
import EulerBlowup.Layer.Stage.LayerForce
import EulerBlowup.Layer.TimeRates.Corrector
import EulerBlowup.Layer.TimeRates.Leaks
import EulerBlowup.Layer.TimeRates.RXEnds
import EulerBlowup.Layer.TimeRates.Transport
import PDE.FDeriv.PartialDeriv.Regularity
import Mathlib.Analysis.Calculus.ContDiff.WithLp

public import EulerBlowup.Layer.TimeRates.Total.QuadraticAndBrace
public import EulerBlowup.Layer.Stage.Layer.Fields

/-!
# Time rates of the whole layer force

The quadratic and brace terms give the time rates of the good force of a piece
(`time_rates_force_good_ring`) and of the whole layer force (`time_rates_force_ring`), with the
threshold `NthrForceRing` (`nthrForceRing_spec`). The time derivatives of the vorticity force are
admissible sources with rows on the half plane (`FlayerOm_dt_admSrc_ring`,
`force_om_vorticity_rows_ring`). The time rates of the quadratic and brace terms are in
`EulerBlowup.Layer.TimeRates.Total.QuadraticAndBrace`.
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

/-- The ring velocity norm of a finite sum of smooth velocity fields is at most the sum of their
norms. -/
private theorem time_rates_force_good_ring_s_asm_2_aux_velsum (g : RingGeom) (xc : R2) (m : ℕ)
    (V : ℕ → R2 → R2) :
    ∀ n : ℕ, (∀ i < n + 1, ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ V i x k) (halfPlaneN g xc)) →
      velCnormRing g xc m (fun x ↦ ∑ i ∈ Finset.range (n + 1), V i x) ≤
        ∑ i ∈ Finset.range (n + 1), velCnormRing g xc m (V i) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [zero_add, Finset.range_one, Finset.sum_singleton]
    exact le_rfl
  | succ n ih =>
    intro hV
    have hcomp : ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ (∑ i ∈ Finset.range (n + 1), V i x) k)
        (halfPlaneN g xc) := by
      intro k
      have : (fun x ↦ (∑ i ∈ Finset.range (n + 1), V i x) k) = fun x ↦
          ∑ i ∈ Finset.range (n + 1), V i x k := by
        norm_num
      rw [this]
      exact ContDiffOn.sum fun i hi ↦ hV i (by have := Finset.mem_range.mp hi; omega) k
    have h := velCnormRing_add g xc m (fun x ↦ ∑ i ∈ Finset.range (n + 1), V i x) (V (n + 1)) hcomp
      (hV (n + 1) (by omega))
    have e : (fun x ↦ ∑ i ∈ Finset.range (n + 1 + 1), V i x) =
        fun x ↦ (∑ i ∈ Finset.range (n + 1), V i x) + V (n + 1) x := by
      funext x; rw [Finset.sum_range_succ]
    rw [e, Finset.sum_range_succ]
    exact h.trans (add_le_add (ih (fun i hi k ↦ hV i (by omega) k)) le_rfl)

/-- Swirl `C^m` norm plus velocity norm of a finite sum of force pairs is at most the sum of the
bounds of the pairs, when each vorticity part is an admissible source. -/
private theorem time_rates_force_good_ring_s_asm_2_aux_assembleN (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (xc : R2)
    (m n : ℕ) (H L : ℕ → R2 → ℝ) (b : ℕ → ℝ≥0∞)
    (hH : ∀ i < n + 1, ContDiff ℝ ∞ (H i))
    (hL : ∀ i < n + 1, Ring3D.AdmSrc g.r₀ (fun y ↦ L i (y - xc)))
    (hb : ∀ i < n + 1, Analysis.cnorm m (H i) +
      velCnormRing g xc m (velFormRing Kop xc (L i)) ≤ b i) :
    Analysis.cnorm m (fun x ↦ ∑ i ∈ Finset.range (n + 1), H i x) +
      velCnormRing g xc m (velFormRing Kop xc (fun x ↦ ∑ i ∈ Finset.range (n + 1), L i x)) ≤
      ∑ i ∈ Finset.range (n + 1), b i := by
  have hKsum := (KN_sum_range Kop hK xc (n + 1) L hL).2
  have hKs' : velFormRing Kop xc (fun x ↦ ∑ i ∈ Finset.range (n + 1), L i x) =
      fun x ↦ ∑ i ∈ Finset.range (n + 1), velFormRing Kop xc (L i) x := hKsum
  rw [hKs']
  have hV : ∀ i < n + 1, ∀ k : Fin 2,
      ContDiffOn ℝ ∞ (fun x ↦ velFormRing Kop xc (L i) x k) (halfPlaneN g xc) :=
    fun i hi k ↦ corrector_residual_small_N_s_rd_1_aux_Ksmooth g hK xc (hL i hi) k
  have h1 := Analysis.cnorm_finset_sum_le m H (n + 1) (fun i hi ↦
      (hH i hi).of_le (by exact_mod_cast le_top))
  have h2 := time_rates_force_good_ring_s_asm_2_aux_velsum g xc m (fun i ↦
      velFormRing Kop xc (L i)) n hV
  calc Analysis.cnorm m (fun x ↦ ∑ i ∈ Finset.range (n + 1), H i x) +
        velCnormRing g xc m (fun x ↦ ∑ i ∈ Finset.range (n + 1), velFormRing Kop xc (L i) x)
      ≤ ∑ i ∈ Finset.range (n + 1), Analysis.cnorm m (H i) +
          ∑ i ∈ Finset.range (n + 1), velCnormRing g xc m (velFormRing Kop xc (L i)) :=
            add_le_add h1 h2
    _ = ∑ i ∈ Finset.range (n + 1),
        (Analysis.cnorm m (H i) + velCnormRing g xc m (velFormRing Kop xc (L i))) := by
        rw [← Finset.sum_add_distrib]
    _ ≤ ∑ i ∈ Finset.range (n + 1), b i := Finset.sum_le_sum fun i hi ↦ hb i (Finset.mem_range.1 hi)

/-- Time rows of the good force of a piece on the ring. Above a threshold, under the hypotheses of
Lemma 4.8 and background time data of order `j` with rate `L ≥ Nprev`, for `j' ≤ j` with `j' ≤ m₀`,
each piece `1 ≤ jp ≤ M` and each time of the stage, the `j'`-th time derivative of the good force
has swirl `C^(m₀ - j')` norm plus velocity norm of its vorticity part at most `L ^ j' N ^ (-1/4)`.
-/
theorem time_rates_force_good_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        ∀ jp, 1 ≤ jp → jp ≤ p.M →
          Analysis.cnorm (p.m0 - j') (fun x ↦
            iteratedDerivWithin j' (fun s ↦ FgoodG Kop Pr p R Nprev jp s x) (Icc B.tIn B.τ) t) +
              velCnormRing g (B.xc t) (p.m0 - j')
                (velFormRing Kop (B.xc t) (fun x ↦
                  iteratedDerivWithin j' (fun s ↦
                    FgoodO Kop Pr p R Nprev jp s x) (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (L ^ j' * p.N ^ (-(1 / 4 : ℝ))) := by
  classical
  obtain ⟨Ns, hsm⟩ := time_rates_force_good_smooth_ring g Kop hK Pr β Cg
  obtain ⟨N1, h1⟩ := time_rates_force_good_quad_ring g Kop hK Pr β Cg hCg
  obtain ⟨N2, h2⟩ := time_rates_force_good_leakSelf_ring g Kop hK Pr β Cg hCg
  obtain ⟨N3, h3⟩ := time_rates_force_good_leakOlder_ring g Kop hK Pr β Cg hCg
  obtain ⟨N4, h4⟩ := time_rates_force_good_brace_ring g Kop hK Pr β Cg hCg
  obtain ⟨N5, h5⟩ := time_rates_force_good_transport_ring g Kop hK Pr β Cg hCg
  obtain ⟨N6, h6⟩ := time_rates_force_good_RX_ring g Kop hK Pr β Cg hCg
  obtain ⟨N7, h7⟩ := time_rates_force_good_rem_ring g Kop hK Pr β Cg hCg
  refine ⟨max (max (max Ns N1) (max N2 N3)) (max (max N4 N5) (max N6 N7)), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hGl hA hramp3 hburn j L hBg hNL j' hj' hj'm t ht jp hjp1 hjpM
  simp only [max_le_iff] at hpN
  obtain ⟨⟨⟨hNs, hN1⟩, hN2, hN3⟩, ⟨hN4, hN5⟩, hN6, hN7⟩ := hpN
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hxc : g.NodeOK (B.xc t) := hwf.node_ok t ht
  have hNpos : 0 < p.N := p.N_pos
  have hL0 : 0 ≤ L := zero_le_one.trans (K.P_one.trans hBg.planar.P_le)
  set X : ℝ := L ^ j' * p.N ^ (-(1 / 4 : ℝ))
  have hX0 : 0 ≤ X := mul_nonneg (pow_nonneg hL0 _) (Real.rpow_nonneg hNpos.le _)
  set Kc : Set R2 := Metric.closedBall (0 : R2) (2 * g.R₀)
  have hKcpt : IsCompact Kc := isCompact_closedBall _ _
  have hKcl : IsClosed Kc := Metric.isClosed_closedBall
  have htsK : ∀ {f h : R2 → ℝ}, tsupport f ⊆ Kc → tsupport h ⊆ Kc →
      tsupport (fun x ↦ f x + h x) ⊆ Kc :=
    fun hf hh ↦ (tsupport_add _ _).trans (Set.union_subset hf hh)
  have hadmSlice : ∀ {G : ℝ → R2 → ℝ}, Layer.EnvSmooth (Icc B.tIn B.τ) G →
      (∀ s ∈ Icc B.tIn B.τ, tsupport (G s) ⊆ Kc) →
      Ring3D.AdmSrc g.r₀ (fun y ↦
        iteratedDerivWithin j' (fun s ↦ G s (y - B.xc t)) (Icc B.tIn B.τ) t) := by
    intro G hGs hGk
    have hsl := (Layer.time_rates_force_aux_slice hab G hGs j' t ht).1
    have hz := (Layer.time_rates_force_aux_sliceZero G hKcpt hKcl
      (fun s hs x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hGk s hs h)) j' t ht).1
    have hts : tsupport (fun x ↦ iteratedDerivWithin j' (fun s ↦ G s x) (Icc B.tIn B.τ) t) ⊆ Kc :=
      closure_minimal (fun x hx ↦ by by_contra h; exact hx (hz x h)) hKcl
    exact time_rates_force_good_brace_ring_s_asm_1_aux_adm_of_supp g (B.xc t) hxc _ hsl hts
  obtain ⟨g1, g2, g3, g4, g5, g6, ⟨o1, s1⟩, ⟨o2, s2⟩, ⟨o3, s3⟩, ⟨o4, s4⟩, ⟨o5, s5⟩,
      ⟨o6, s6⟩, ⟨o7, s7⟩,
    ⟨o8, s8⟩, ⟨o9, s9⟩, -⟩ := (hsm p hpβ hNs R K Nprev hH hGl hA hramp3 hburn).1 jp hjp1 hjpM
  set Γf : ℕ → ℝ → R2 → ℝ := fun i ↦ match i with
    | 0 => Def46r.FgG_quad B R p.N (pieceFam Pr p R Nprev jp) jp
    | 1 => Def46r.FgG_leakSelf B Kop R p.N (pieceFam Pr p R Nprev jp) jp
    | 2 => Def46r.FgG_leakOlder B Kop R p.N (pieceFam Pr p R Nprev jp) jp
    | 3 => Def46r.FgG_brace B Kop R p.N (pieceFam Pr p R Nprev jp) jp
    | 4 => Def46r.FgG_transport B R p.N (pieceFam Pr p R Nprev jp) jp
    | 5 => Def46r.FgG_RX B R p.N (pieceFam Pr p R Nprev jp) jp
    | _ => fun _ _ ↦ 0 with hΓf
  set Ωf : ℕ → ℝ → R2 → ℝ := fun i ↦ match i with
    | 0 => fun s x ↦ Def46r.FgO_quad B R p.N (pieceFam Pr p R Nprev jp) jp s x +
            Def46r.FgO_bilinearZero B R p.N (pieceFam Pr p R Nprev jp) jp s x
    | 1 => Def46r.FgO_leakSelf B Kop R p.N (pieceFam Pr p R Nprev jp) jp
    | 2 => Def46r.FgO_leakOlder B Kop R p.N (pieceFam Pr p R Nprev jp) jp
    | 3 => Def46r.FgO_brace B Kop R p.N (pieceFam Pr p R Nprev jp) jp
    | 4 => Def46r.FgO_transport B R p.N (pieceFam Pr p R Nprev jp) jp
    | 5 => Def46r.FgO_RX B R p.N (pieceFam Pr p R Nprev jp) jp
    | _ => fun s x ↦ Def46r.FgO_torqueRem B R p.N (pieceFam Pr p R Nprev jp) jp s x +
            Def46r.FgO_stretchRem B R p.N (pieceFam Pr p R Nprev jp) jp s x with hΩf
  have hΓs : ∀ i < 7, Layer.EnvSmooth (Icc B.tIn B.τ) (Γf i) := by
    intro i hi
    interval_cases i
    exacts [g1, g2, g3, g4, g5, g6, contDiffOn_const]
  have hΩs : ∀ i < 7, Layer.EnvSmooth (Icc B.tIn B.τ) (Ωf i) ∧ ∀ s ∈ Icc B.tIn B.τ,
      tsupport (Ωf i s) ⊆ Kc := by
    intro i hi
    interval_cases i
    exacts [⟨o1.add o2, fun s hs ↦ htsK (s1 s hs) (s2 s hs)⟩, ⟨o3, s3⟩, ⟨o4, s4⟩, ⟨o5, s5⟩,
        ⟨o6, s6⟩, ⟨o7, s7⟩,
      ⟨o8.add o9, fun s hs ↦ htsK (s8 s hs) (s9 s hs)⟩]
  have hjp0 : jp ≠ 0 := by omega
  have eG : FgoodG Kop Pr p R Nprev jp = fun s x ↦ ∑ i ∈ Finset.range 7, Γf i s x := by
    funext s x
    simp only [FgoodG, ite_eq_right hjp0, Def46r.FgG, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, hΓf]
    ring
  have eO : FgoodO Kop Pr p R Nprev jp = fun s x ↦ ∑ i ∈ Finset.range 7, Ωf i s x := by
    funext s x
    simp only [FgoodO, ite_eq_right hjp0, Def46r.FgO, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, hΩf]
    ring
  obtain ⟨-, -, hsG⟩ := Layer.timeRows_rowTh_quad_aux_dsum hab Γf j' t ht 7 hΓs
  obtain ⟨-, -, hsO⟩ := Layer.timeRows_rowTh_quad_aux_dsum hab Ωf j' t ht 7
      (fun i hi ↦ (hΩs i hi).1)
  have eG' :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦ FgoodG Kop Pr p R Nprev jp s x) (Icc B.tIn B.τ) t) =
      fun x ↦ ∑ i ∈ Finset.range 7,
        iteratedDerivWithin j' (fun s ↦ Γf i s x) (Icc B.tIn B.τ) t := by
    rw [← hsG]; funext x; simp only [eG]
  have eO' :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦ FgoodO Kop Pr p R Nprev jp s x) (Icc B.tIn B.τ) t) =
      fun x ↦ ∑ i ∈ Finset.range 7,
        iteratedDerivWithin j' (fun s ↦ Ωf i s x) (Icc B.tIn B.τ) t := by
    rw [← hsO]; funext x; simp only [eO]
  have hbd : ∀ i < 7,
      Analysis.cnorm (p.m0 - j') (fun x ↦
        iteratedDerivWithin j' (fun s ↦ Γf i s x) (Icc B.tIn B.τ) t) +
        velCnormRing g (B.xc t) (p.m0 - j') (velFormRing Kop (B.xc t)
          (fun x ↦ iteratedDerivWithin j' (fun s ↦ Ωf i s x) (Icc B.tIn B.τ) t)) ≤
            ENNReal.ofReal (X / 8) := by
    intro i hi
    interval_cases i
    · exact h1 p hpβ hN1 R K Nprev hH hGl hA hramp3 hburn j L hBg hNL j' hj' hj'm t ht jp hjp1 hjpM
    · exact h2 p hpβ hN2 R K Nprev hH hGl hA hramp3 hburn j L hBg hNL j' hj' hj'm t ht jp hjp1 hjpM
    · exact h3 p hpβ hN3 R K Nprev hH hGl hA hramp3 hburn j L hBg hNL j' hj' hj'm t ht jp hjp1 hjpM
    · exact h4 p hpβ hN4 R K Nprev hH hGl hA hramp3 hburn j L hBg hNL j' hj' hj'm t ht jp hjp1 hjpM
    · exact h5 p hpβ hN5 R K Nprev hH hGl hA hramp3 hburn j L hBg hNL j' hj' hj'm t ht jp hjp1 hjpM
    · exact h6 p hpβ hN6 R K Nprev hH hGl hA hramp3 hburn j L hBg hNL j' hj' hj'm t ht jp hjp1 hjpM
    · have hz : (fun x : R2 ↦ iteratedDerivWithin j' (fun s ↦ Γf 6 s x) (Icc B.tIn B.τ) t) =
          fun _ ↦ 0 := by
        funext x
        change iteratedDerivWithin j' (fun _ ↦ (0 : ℝ)) (Icc B.tIn B.τ) t = 0
        rw [iteratedDerivWithin_const]; split_ifs <;> rfl
      rw [hz, Analysis.cnorm_zero, zero_add]
      exact h7 p hpβ hN7 R K Nprev hH hGl hA hramp3 hburn j L hBg hNL j' hj' hj'm t ht jp hjp1 hjpM
  have hfin := time_rates_force_good_ring_s_asm_2_aux_assembleN g Kop hK (B.xc t) (p.m0 - j') 6
    (fun i x ↦ iteratedDerivWithin j' (fun s ↦ Γf i s x) (Icc B.tIn B.τ) t)
    (fun i x ↦ iteratedDerivWithin j' (fun s ↦ Ωf i s x) (Icc B.tIn B.τ) t) (fun _ ↦
      ENNReal.ofReal (X / 8))
    (fun i hi ↦ (Layer.time_rates_force_aux_slice hab (Γf i) (hΓs i hi) j' t ht).1)
    (fun i hi ↦ hadmSlice (hΩs i hi).1 (hΩs i hi).2) hbd
  rw [eG', eO']
  refine hfin.trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h78 : (7 : ℝ≥0∞) * ENNReal.ofReal (X / 8) = ENNReal.ofReal (7 * (X / 8)) := by norm_num
  rw [show ((7 : ℕ) : ℝ≥0∞) = 7 from by norm_num, h78]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- The assembly of the layer force bound: `M + 1` piece forces bounded by `X` each, the end terms
and the corrector residual by `X / 2` each, give `(M + 2) X` for the sum. -/
private theorem time_rates_force_ring_s_asm_2_aux_assemble (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (xc : R2)
    (m M : ℕ) (X : ℝ) (hX : 0 ≤ X)
    (F G : ℕ → R2 → ℝ) (Ft Gt Cθ Cω : R2 → ℝ)
    (hF : ∀ j < M + 1, ContDiff ℝ ∞ (F j))
    (hG : ∀ j < M + 1, Ring3D.AdmSrc g.r₀ (fun y ↦ G j (y - xc)))
    (hFt : ContDiff ℝ ∞ Ft) (hGt : Ring3D.AdmSrc g.r₀ (fun y ↦ Gt (y - xc)))
    (hCθ : ContDiff ℝ ∞ Cθ) (hCω : Ring3D.AdmSrc g.r₀ (fun y ↦ Cω (y - xc)))
    (hb : ∀ j < M + 1, Analysis.cnorm m (F j) +
      velCnormRing g xc m (velFormRing Kop xc (G j)) ≤ ENNReal.ofReal X)
    (hbt : Analysis.cnorm m Ft + velCnormRing g xc m (velFormRing Kop xc Gt) ≤
      ENNReal.ofReal (X / 2))
    (hbc : Analysis.cnorm m Cθ + velCnormRing g xc m (velFormRing Kop xc Cω) ≤
      ENNReal.ofReal (X / 2)) :
    Analysis.cnorm m (fun x ↦ (∑ j ∈ Finset.range (M + 1), F j x + Ft x) + Cθ x) +
      velCnormRing g xc m (velFormRing Kop xc (fun x ↦
        (∑ j ∈ Finset.range (M + 1), G j x + Gt x) + Cω x)) ≤
      ENNReal.ofReal (((M : ℝ) + 2) * X) := by
  set H : ℕ → R2 → ℝ := fun i ↦ if i < M + 1 then F i else if i = M + 1 then Ft else Cθ with hHdef
  set L : ℕ → R2 → ℝ := fun i ↦ if i < M + 1 then G i else if i = M + 1 then Gt else Cω with hLdef
  have hHi : ∀ i < M + 1, H i = F i := fun i hi ↦ by simp only [hHdef, ite_eq_left hi]
  have hLi : ∀ i < M + 1, L i = G i := fun i hi ↦ by simp only [hLdef, ite_eq_left hi]
  have hH1 : H (M + 1) = Ft := by simp only [hHdef, lt_irrefl, ite_false, ite_true]
  have hL1 : L (M + 1) = Gt := by simp only [hLdef, lt_irrefl, ite_false, ite_true]
  have hH2 : H (M + 1 + 1) = Cθ := by grind
  have hL2 : L (M + 1 + 1) = Cω := by grind
  have hθfun : (fun x ↦ (∑ j ∈ Finset.range (M + 1), F j x + Ft x) + Cθ x) =
      fun x ↦ ∑ i ∈ Finset.range (M + 3), H i x := by
    funext x
    symm
    rw [show M + 3 = M + 1 + 1 + 1 from rfl, Finset.sum_range_succ (fun i ↦ H i x) (M + 1 + 1),
      Finset.sum_range_succ (fun i ↦ H i x) (M + 1), hH1, hH2,
      Finset.sum_congr rfl fun i hi ↦ (congrFun (hHi i (Finset.mem_range.1 hi)) x)]
  have hωfun : (fun x ↦ (∑ j ∈ Finset.range (M + 1), G j x + Gt x) + Cω x) =
      fun x ↦ ∑ i ∈ Finset.range (M + 3), L i x := by
    funext x
    symm
    rw [show M + 3 = M + 1 + 1 + 1 from rfl, Finset.sum_range_succ (fun i ↦ L i x) (M + 1 + 1),
      Finset.sum_range_succ (fun i ↦ L i x) (M + 1), hL1, hL2,
      Finset.sum_congr rfl fun i hi ↦ (congrFun (hLi i (Finset.mem_range.1 hi)) x)]
  have hHs : ∀ i < M + 3, ContDiff ℝ m (H i) := by
    intro i hi
    rcases Nat.lt_or_ge i (M + 1) with h | h
    · rw [hHi i h]; exact (hF i h).of_le (by exact_mod_cast le_top)
    · rcases Nat.eq_or_lt_of_le h with h' | h'
      · rw [← h', hH1]; exact hFt.of_le (by exact_mod_cast le_top)
      · have : i = M + 1 + 1 := by omega
        rw [this, hH2]; exact hCθ.of_le (by exact_mod_cast le_top)
  have hLs : ∀ i < M + 3, Ring3D.AdmSrc g.r₀ (fun y ↦ L i (y - xc)) := by grind
  rw [hθfun, hωfun]
  have hKsum := (KN_sum_range Kop hK xc (M + 3) L hLs).2
  have hKs' : velFormRing Kop xc (fun x ↦ ∑ i ∈ Finset.range (M + 3), L i x) =
      fun x ↦ ∑ i ∈ Finset.range (M + 3), velFormRing Kop xc (L i) x := hKsum
  rw [hKs']
  have hV : ∀ i < M + 2 + 1, ∀ k : Fin 2,
      ContDiffOn ℝ ∞ (fun x ↦ velFormRing Kop xc (L i) x k) (halfPlaneN g xc) :=
    fun i hi k ↦ corrector_residual_small_N_s_rd_1_aux_Ksmooth g hK xc (hLs i (by omega)) k
  have h1 := Analysis.cnorm_finset_sum_le m H (M + 3) hHs
  have h2 := time_rates_force_good_ring_s_asm_2_aux_velsum g xc m (fun i ↦
      velFormRing Kop xc (L i)) (M + 2) hV
  have hsum : ∑ i ∈ Finset.range (M + 3),
      (Analysis.cnorm m (H i) + velCnormRing g xc m (velFormRing Kop xc (L i))) ≤
      ∑ _ ∈ Finset.range (M + 1), ENNReal.ofReal X +
        ENNReal.ofReal (X / 2) + ENNReal.ofReal (X / 2) := by
    rw [show M + 3 = M + 1 + 1 + 1 from rfl,
      Finset.sum_range_succ (fun i ↦
        Analysis.cnorm m (H i) + velCnormRing g xc m (velFormRing Kop xc (L i))) (M + 1 + 1),
      Finset.sum_range_succ (fun i ↦
        Analysis.cnorm m (H i) + velCnormRing g xc m (velFormRing Kop xc (L i))) (M + 1),
      hH1, hH2, hL1, hL2]
    refine add_le_add (add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) hbt) hbc
    have hi' := Finset.mem_range.1 hi
    rw [hHi i hi', hLi i hi']
    exact hb i hi'
  have hb0 : 0 ≤ X / 2 := by positivity
  have hreal : ∑ _ ∈ Finset.range (M + 1), ENNReal.ofReal X + ENNReal.ofReal (X / 2) +
      ENNReal.ofReal (X / 2)
      = ENNReal.ofReal (((M : ℝ) + 1) * X + X / 2 + X / 2) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_add (by positivity) hb0,
      ENNReal.ofReal_add (by positivity) hb0, ENNReal.ofReal_mul (by positivity)]
    norm_cast
  calc Analysis.cnorm m (fun x ↦ ∑ i ∈ Finset.range (M + 3), H i x) +
        velCnormRing g xc m (fun x ↦ ∑ i ∈ Finset.range (M + 3), velFormRing Kop xc (L i) x)
      ≤ ∑ i ∈ Finset.range (M + 3), Analysis.cnorm m (H i) +
          ∑ i ∈ Finset.range (M + 3), velCnormRing g xc m (velFormRing Kop xc (L i)) :=
            add_le_add h1 h2
    _ = ∑ i ∈ Finset.range (M + 3),
        (Analysis.cnorm m (H i) + velCnormRing g xc m (velFormRing Kop xc (L i))) := by
        rw [← Finset.sum_add_distrib]
    _ ≤ _ := hsum
    _ = _ := hreal
    _ = ENNReal.ofReal (((M : ℝ) + 2) * X) := by congr 1; ring

/-- Time rows of the ring layer force. Above a threshold, under the hypotheses of Lemma 4.8 and
background time data of order `j` with rate `L ≥ Nprev`, for `j' ≤ j` with `j' ≤ m₀` and every time
of the stage, the `j'`-th time derivative of the layer force has swirl `C^(m₀ - j')` norm plus
velocity norm of its vorticity part at most `L ^ (j' + 1) (M + 2) N ^ (-1/4)`.

Each time derivative costs one space derivative of the budget `m₀` and one factor of the rate `L`.
-/
theorem time_rates_force_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm (p.m0 - j')
              (fun x ↦ iteratedDerivWithin j' (fun s ↦
                FlayerGam Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t) +
            velCnormRing g (B.xc t) (p.m0 - j')
              (velFormRing Kop (B.xc t)
                (fun x ↦ iteratedDerivWithin j' (fun s ↦
                  FlayerOm Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t)) ≤
          ENNReal.ofReal (L ^ (j' + 1) * (((p.M : ℝ) + 2) * p.N ^ (-(1 / 4 : ℝ)))) := by
  classical
  obtain ⟨Ns, hsmooth⟩ := time_rates_force_good_smooth_ring g Kop hK Pr β Cg
  obtain ⟨Ncs, hcsmooth⟩ := time_rates_force_corr_smooth_ring g Kop hK Pr β Cg χ₀ hχ
  obtain ⟨Na, ha⟩ := time_rates_force_ends_ring g Kop hK Pr β Cg hCg
  obtain ⟨Nb, hb⟩ := time_rates_force_good_ring g Kop hK Pr β Cg hCg
  obtain ⟨Nc, hc⟩ := time_rates_force_corr_ring g Kop hK Pr β Cg hCg χ₀ hχ
  refine ⟨max (max (max Ns Ncs) Na) (max Nb Nc), ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hGl hA hramp3 hburn j L hBg hNL j' hj' hj'm t ht
  simp only [max_le_iff] at hpN
  obtain ⟨⟨⟨hNs, hNcs⟩, hNa⟩, hNb, hNc⟩ := hpN
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hNpos : 0 < p.N := p.N_pos
  have hL1 : 1 ≤ L := K.P_one.trans hBg.planar.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hN4 : 0 ≤ p.N ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hNpos.le _
  have hX : 0 ≤ L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) := mul_nonneg (pow_nonneg hL0 _) hN4
  have hLp : L ^ j' * p.N ^ (-(1 / 4 : ℝ)) ≤ L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.le_succ j')) hN4
  have hLp2 : L ^ j' * p.N ^ (-(1 / 4 : ℝ)) / 2 ≤ L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ)) / 2 :=
    div_le_div_of_nonneg_right hLp zero_le_two
  have hxc : g.NodeOK (B.xc t) := hwf.node_ok t ht
  set Kc : Set R2 := Metric.closedBall (0 : R2) (2 * g.R₀)
  have hKcpt : IsCompact Kc := isCompact_closedBall _ _
  have hKcl : IsClosed Kc := Metric.isClosed_closedBall
  have htsK : ∀ {f h : R2 → ℝ}, tsupport f ⊆ Kc → tsupport h ⊆ Kc →
      tsupport (fun x ↦ f x + h x) ⊆ Kc :=
    fun hf hh ↦ (tsupport_add _ _).trans (Set.union_subset hf hh)
  have hzero : ∀ {G : ℝ → R2 → ℝ}, (∀ s ∈ Icc B.tIn B.τ, tsupport (G s) ⊆ Kc) →
      ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Kc, G s x = 0 :=
    fun hG s hs x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hG s hs h)
  have hadmSlice : ∀ {G : ℝ → R2 → ℝ}, Layer.EnvSmooth (Icc B.tIn B.τ) G →
      (∀ s ∈ Icc B.tIn B.τ, tsupport (G s) ⊆ Kc) →
      Ring3D.AdmSrc g.r₀ (fun y ↦
        iteratedDerivWithin j' (fun s ↦ G s (y - B.xc t)) (Icc B.tIn B.τ) t) := by
    intro G hGs hGk
    have hsl := (Layer.time_rates_force_aux_slice hab G hGs j' t ht).1
    have hz := (Layer.time_rates_force_aux_sliceZero G hKcpt hKcl (hzero hGk) j' t ht).1
    have hts : tsupport (fun x ↦ iteratedDerivWithin j' (fun s ↦ G s x) (Icc B.tIn B.τ) t) ⊆ Kc :=
      closure_minimal (fun x hx ↦ by by_contra h; exact hx (hz x h)) hKcl
    exact time_rates_force_good_brace_ring_s_asm_1_aux_adm_of_supp g (B.xc t) hxc _ hsl hts
  obtain ⟨hfam, hinsG, ⟨hinsO, hinsOs⟩, htailG, ⟨htailO, htailOs⟩⟩ :=
    hsmooth p hpβ hNs R K Nprev hH hGl hA hramp3 hburn
  obtain ⟨hcorrG, ⟨hcorrO, hcorrOs⟩⟩ := hcsmooth p hpβ hNcs R K Nprev hH hGl hA hramp3 hburn
  have hFg : ∀ jp < p.M + 1, Layer.EnvSmooth (Icc B.tIn B.τ) (FgoodG Kop Pr p R Nprev jp) ∧
      Layer.EnvSmooth (Icc B.tIn B.τ) (FgoodO Kop Pr p R Nprev jp) ∧
      ∀ s ∈ Icc B.tIn B.τ, tsupport (FgoodO Kop Pr p R Nprev jp s) ⊆ Kc := by
    intro jp hjp
    rcases Nat.eq_zero_or_pos jp with h0 | hpos
    · subst h0; exact ⟨hinsG, hinsO, hinsOs⟩
    · obtain ⟨g1, g2, g3, g4, g5, g6, ⟨o1, s1⟩, ⟨o2, s2⟩, ⟨o3, s3⟩, ⟨o4, s4⟩, ⟨o5, s5⟩,
          ⟨o6, s6⟩, ⟨o7, s7⟩,
        ⟨o8, s8⟩, ⟨o9, s9⟩, -⟩ := hfam jp hpos (by omega)
      have hjp0 : jp ≠ 0 := by omega
      have eG : FgoodG Kop Pr p R Nprev jp = fun s x ↦
          Def46r.FgG B Kop R p.N (pieceFam Pr p R Nprev jp) jp s x := by
        funext s x; simp only [FgoodG, ite_eq_right hjp0]
      have eO : FgoodO Kop Pr p R Nprev jp = fun s x ↦
          Def46r.FgO B Kop R p.N (pieceFam Pr p R Nprev jp) jp s x := by
        funext s x; simp only [FgoodO, ite_eq_right hjp0]
      refine ⟨?_, ?_, ?_⟩
      · rw [eG]
        change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
            Def46r.FgG B Kop R p.N (pieceFam Pr p R Nprev jp) jp z.1 z.2) _
        simp only [Def46r.FgG]
        exact ((((g1.add g2).add g3).add g4).add g5).add g6
      · rw [eO]
        change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
            Def46r.FgO B Kop R p.N (pieceFam Pr p R Nprev jp) jp z.1 z.2) _
        simp only [Def46r.FgO]
        exact (((((((o1.add o2).add o3).add o4).add o5).add o6).add o8).add o9).add o7
      · intro s hs
        rw [eO]
        change tsupport (fun x ↦ Def46r.FgO B Kop R p.N (pieceFam Pr p R Nprev jp) jp s x) ⊆ Kc
        simp only [Def46r.FgO]
        exact htsK
            (htsK
              (htsK
                (htsK (htsK (htsK (htsK (htsK (s1 s hs) (s2 s hs)) (s3 s hs)) (s4 s hs)) (s5 s hs))
          (s6 s hs)) (s8 s hs)) (s9 s hs)) (s7 s hs)
  have hF : ∀ jp < p.M + 1, ContDiff ℝ ∞
      (fun x ↦ iteratedDerivWithin j' (fun s ↦ FgoodG Kop Pr p R Nprev jp s x) (Icc B.tIn B.τ) t) :=
    fun jp hjp ↦
      (Layer.time_rates_force_aux_slice hab (FgoodG Kop Pr p R Nprev jp) (hFg jp hjp).1 j' t ht).1
  have hG' : ∀ jp < p.M + 1, Ring3D.AdmSrc g.r₀
      (fun y ↦ iteratedDerivWithin j' (fun s ↦
        FgoodO Kop Pr p R Nprev jp s (y - B.xc t)) (Icc B.tIn B.τ) t) :=
    fun jp hjp ↦ hadmSlice (hFg jp hjp).2.1 (hFg jp hjp).2.2
  have hFt : ContDiff ℝ ∞ (fun x ↦ iteratedDerivWithin j'
      (fun s ↦ Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) s x) (Icc B.tIn B.τ) t) :=
    (Layer.time_rates_force_aux_slice hab _ htailG j' t ht).1
  have hGt : Ring3D.AdmSrc g.r₀ (fun y ↦ iteratedDerivWithin j'
      (fun s ↦ Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s (y - B.xc t))
        (Icc B.tIn B.τ) t) :=
    hadmSlice htailO htailOs
  have hCθ : ContDiff ℝ ∞ (fun x ↦
      iteratedDerivWithin j' (fun s ↦ corrResGam Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t) :=
    (Layer.time_rates_force_aux_slice hab _ hcorrG j' t ht).1
  have hCω : Ring3D.AdmSrc g.r₀ (fun y ↦ iteratedDerivWithin j'
      (fun s ↦ corrResOm Kop Pr p R Nprev χ₀ s (y - B.xc t)) (Icc B.tIn B.τ) t) :=
    hadmSlice hcorrO hcorrOs
  obtain ⟨-, hsθc, hsθ⟩ := Layer.timeRows_rowTh_quad_aux_dsum hab (fun jp s x ↦
      FgoodG Kop Pr p R Nprev jp s x) j' t ht
    (p.M + 1) (fun jp hjp ↦ (hFg jp hjp).1)
  obtain ⟨-, hsωc, hsω⟩ := Layer.timeRows_rowTh_quad_aux_dsum hab (fun jp s x ↦
      FgoodO Kop Pr p R Nprev jp s x) j' t ht
    (p.M + 1) (fun jp hjp ↦ (hFg jp hjp).2.1)
  have hFtc :=
    (Layer.time_rates_force_aux_slice hab
        (Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M)) htailG j' t ht).2
  have hGtc :=
    (Layer.time_rates_force_aux_slice hab
        (Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M)) htailO j' t ht).2
  have hCθc :=
    (Layer.time_rates_force_aux_slice hab (corrResGam Kop Pr p R Nprev χ₀) hcorrG j' t ht).2
  have hCωc :=
    (Layer.time_rates_force_aux_slice hab (corrResOm Kop Pr p R Nprev χ₀) hcorrO j' t ht).2
  have hθ :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦
        FlayerGam Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t) =
      fun x ↦ (∑ jp ∈ Finset.range (p.M + 1),
          iteratedDerivWithin j' (fun s ↦ FgoodG Kop Pr p R Nprev jp s x) (Icc B.tIn B.τ) t +
        iteratedDerivWithin j' (fun s ↦ Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) s x)
          (Icc B.tIn B.τ) t) +
        iteratedDerivWithin j' (fun s ↦ corrResGam Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t := by
    funext x
    have e1 := iteratedDerivWithin_fun_add ht hUq ((hsθc x).add (hFtc x)) (hCθc x)
    have e2 := iteratedDerivWithin_fun_add ht hUq (hsθc x) (hFtc x)
    have e3 := congrFun hsθ x
    calc iteratedDerivWithin j' (fun s ↦ FlayerGam Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t
        = iteratedDerivWithin j' (fun s ↦
          ((∑ jp ∈ Finset.range (p.M + 1), FgoodG Kop Pr p R Nprev jp s x) +
            Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) s x) +
              corrResGam Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t := rfl
      _ = _ := by simp only [e1, e2, e3]
  have hω :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦
        FlayerOm Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t) =
      fun x ↦ (∑ jp ∈ Finset.range (p.M + 1),
          iteratedDerivWithin j' (fun s ↦ FgoodO Kop Pr p R Nprev jp s x) (Icc B.tIn B.τ) t +
        iteratedDerivWithin j' (fun s ↦ Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x)
          (Icc B.tIn B.τ) t) +
        iteratedDerivWithin j' (fun s ↦ corrResOm Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t := by
    funext x
    have e1 := iteratedDerivWithin_fun_add ht hUq ((hsωc x).add (hGtc x)) (hCωc x)
    have e2 := iteratedDerivWithin_fun_add ht hUq (hsωc x) (hGtc x)
    have e3 := congrFun hsω x
    calc iteratedDerivWithin j' (fun s ↦ FlayerOm Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t
        = iteratedDerivWithin j' (fun s ↦
          ((∑ jp ∈ Finset.range (p.M + 1), FgoodO Kop Pr p R Nprev jp s x) +
            Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x) +
              corrResOm Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t := rfl
      _ = _ := by simp only [e1, e2, e3]
  have hends := ha p hpβ hNa R K Nprev hH hGl hA hramp3 hburn j L hBg hNL j' hj' hj'm t ht
  have hbF : ∀ jp < p.M + 1,
      Analysis.cnorm (p.m0 - j') (fun x ↦
        iteratedDerivWithin j' (fun s ↦ FgoodG Kop Pr p R Nprev jp s x) (Icc B.tIn B.τ) t) +
        velCnormRing g (B.xc t) (p.m0 - j') (velFormRing Kop (B.xc t)
          (fun x ↦ iteratedDerivWithin j' (fun s ↦
            FgoodO Kop Pr p R Nprev jp s x) (Icc B.tIn B.τ) t)) ≤
        ENNReal.ofReal (L ^ (j' + 1) * p.N ^ (-(1 / 4 : ℝ))) := by
    intro jp hjp
    rcases Nat.eq_zero_or_pos jp with h0 | hpos
    · subst h0
      exact hends.1.trans (ENNReal.ofReal_le_ofReal hLp)
    · exact (hb p hpβ hNb R K Nprev hH hGl hA hramp3 hburn j L hBg hNL j' hj' hj'm t ht jp hpos
        (by omega)).trans (ENNReal.ofReal_le_ofReal hLp)
  have hbt := hends.2.trans (ENNReal.ofReal_le_ofReal hLp2)
  have hbc := hc p hpβ hNc R K Nprev hH hGl hA hramp3 hburn j L hBg hNL j' hj' hj'm t ht
  have hfin := time_rates_force_ring_s_asm_2_aux_assemble g Kop hK (B.xc t) (p.m0 - j') p.M _ hX
    (fun jp x ↦ iteratedDerivWithin j' (fun s ↦ FgoodG Kop Pr p R Nprev jp s x) (Icc B.tIn B.τ) t)
    (fun jp x ↦ iteratedDerivWithin j' (fun s ↦ FgoodO Kop Pr p R Nprev jp s x) (Icc B.tIn B.τ) t)
    _ _ _ _ hF hG' hFt hGt hCθ hCω hbF hbt hbc
  have e1 := congrArg (Analysis.cnorm (p.m0 - j')) hθ
  have e2 := congrArg (fun f : R2 → ℝ ↦
      velCnormRing g (B.xc t) (p.m0 - j') (velFormRing Kop (B.xc t) f)) hω
  rw [e1, e2]
  refine hfin.trans_eq ?_
  congr 1
  ring

/-- The frequency threshold above which `time_rates_force_ring` applies, chosen from that existence
statement. -/
def NthrForceRing (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) : ℝ :=
  Classical.choose (time_rates_force_ring g Kop hK Pr β Cg hCg χ₀ hχ)

/-- The time rows of the ring layer force hold for every layer whose frequency is at least
`NthrForceRing`: the `j'`-th time derivative of the force is at most
`L ^ (j' + 1) (M + 2) N ^ (-1/4)` in swirl `C^(m₀ - j')` norm plus velocity norm. -/
theorem nthrForceRing_spec (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∀ (p : Layer.LayerParams), p.β = β → NthrForceRing g Kop hK Pr β Cg hCg χ₀ hχ ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm (p.m0 - j')
              (fun x ↦ iteratedDerivWithin j' (fun s ↦
                FlayerGam Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t) +
            velCnormRing g (B.xc t) (p.m0 - j')
              (velFormRing Kop (B.xc t)
                (fun x ↦ iteratedDerivWithin j' (fun s ↦
                  FlayerOm Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t)) ≤
          ENNReal.ofReal (L ^ (j' + 1) * (((p.M : ℝ) + 2) * p.N ^ (-(1 / 4 : ℝ)))) := by
  exact Classical.choose_spec (time_rates_force_ring g Kop hK Pr β Cg hCg χ₀ hχ)

/-- A function jointly smooth on `[a, b] × S` for an open `S` containing the closed ball of radius
`ρ`, and vanishing off that ball, is jointly smooth on `[a, b] × ℝ²`. -/
private theorem FlayerOm_dt_admSrc_ring_aux_glue {a b : ℝ} {F : ℝ → R2 → ℝ} {S : Set R2}
    (hS : IsOpen S) {ρ : ℝ}
    (hball : Metric.closedBall (0 : R2) ρ ⊆ S)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ S))
    (hz : ∀ s ∈ Icc a b, ∀ x ∉ Metric.closedBall (0 : R2) ρ, F s x = 0) :
      Layer.EnvSmooth (Icc a b) F := by
  change ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a b ×ˢ univ)
  rintro ⟨t, x⟩ ⟨ht, -⟩
  by_cases hx : x ∈ S
  · have hmem : Icc a b ×ˢ S ∈ 𝓝[Icc a b ×ˢ univ] (t, x) := by
      refine mem_nhdsWithin.mpr ⟨univ ×ˢ S, isOpen_univ.prod hS, ⟨mem_univ _, hx⟩, ?_⟩
      rintro w ⟨⟨-, hw2⟩, hw3, -⟩
      exact ⟨hw3, hw2⟩
    exact (hF (t, x) ⟨ht, hx⟩).mono_of_mem_nhdsWithin hmem
  · have hxρ : ρ < ‖x‖ := by
      by_contra h
      push Not at h
      exact hx (hball (mem_closedBall_zero_iff.2 h))
    have hopen : IsOpen {z : ℝ × R2 | ρ < ‖z.2‖} := isOpen_lt continuous_const continuous_snd.norm
    have hev : (fun z : ℝ × R2 ↦ F z.1 z.2) =ᶠ[𝓝[Icc a b ×ˢ univ] (t, x)] fun _ ↦ (0 : ℝ) := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨(Icc a b ×ˢ (univ : Set R2)) ∩
          {z : ℝ × R2 | ρ < ‖z.2‖},
        inter_mem_nhdsWithin (Icc a b ×ˢ (univ : Set R2)) (hopen.mem_nhds hxρ), ?_⟩
      rintro ⟨s, y⟩ ⟨⟨hs, -⟩, hy⟩
      simp only [Set.mem_ofPred_eq] at hy
      exact hz s hs y fun h ↦ (not_le.mpr hy) (mem_closedBall_zero_iff.1 h)
    exact contDiffWithinAt_const.congr_of_eventuallyEq hev
      (hz t ht x fun h ↦ (not_le.mpr hxρ) (mem_closedBall_zero_iff.1 h))

/-- The velocity law applied at the moving node to a jointly smooth family supported in the ball of
radius `2 R₀` is jointly smooth in time and in the half plane `Ring3D.halfPlane (3 r₀ / 4)`. -/
private theorem FlayerOm_dt_admSrc_ring_aux_KN {g : RingGeom} {Kop : (R2 → ℝ) → R2 → R2}
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (B : NodeBackground g) (hwf : B.WellFormed) {f : ℝ → R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc B.tIn B.τ ×ˢ univ))
    (hfs : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀), f s x = 0)
    (i : Fin 2) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ KN Kop (B.xc z.1) (f z.1) z.2 i)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
  have hab := hwf.tIn_lt
  have hxc := hwf.smoothxc
  have hR := g.R₀_le
  have hR0 := g.R₀_pos
  have hxc1 : ∀ s ∈ Icc B.tIn B.τ, |B.xc s 1| ≤ g.R₀ / 2 := fun s hs ↦ by
    have h1 : ‖B.xc s‖ ≤ g.R₀ / 2 := hwf.node_ok s hs
    have := PiLp.norm_apply_le (B.xc s) 1
    rw [Real.norm_eq_abs] at this
    exact this.trans h1
  have hxcJ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.xc z.1) (Icc B.tIn B.τ ×ˢ (univ : Set R2)) :=
    hxc.comp contDiffOn_fst fun z hz ↦ hz.1
  have hOm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 (z.2 - B.xc z.1))
      (Icc B.tIn B.τ ×ˢ (univ : Set R2)) :=
    hf.comp (contDiffOn_fst.prodMk (contDiffOn_snd.sub hxcJ)) fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hsupp : ∀ s ∈ Icc B.tIn B.τ, tsupport (fun y ↦ f s (y - B.xc s)) ⊆
      Metric.closedBall (0 : R2) (5 * g.R₀ / 2) := by
    intro s hs
    have hK : IsClosed (Metric.closedBall (B.xc s) (2 * g.R₀)) := Metric.isClosed_closedBall
    have h1 : Function.support (fun y ↦ f s (y - B.xc s)) ⊆
        Metric.closedBall (B.xc s) (2 * g.R₀) := by
      intro y hy
      by_contra hy'
      refine hy (hfs s hs (y - B.xc s) fun h ↦ hy' ?_)
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact mem_closedBall_zero_iff.1 h
    refine (closure_minimal h1 hK).trans ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have h1 : ‖B.xc s‖ ≤ g.R₀ / 2 := hwf.node_ok s hs
    have := norm_add_le (y - B.xc s) (B.xc s)
    simp only [sub_add_cancel] at this
    exact mem_closedBall_zero_iff.2 (by linarith)
  have hR5 : 5 * g.R₀ / 2 < g.r₀ := by linarith
  have hKc := pjw_s_pot_6_aux2_K_closed_era g.r₀ Kop hK B.tIn B.τ (5 * g.R₀ / 2) hab hR5
      (fun s y ↦ f s (y - B.xc s)) hOm hsupp
  have hmap : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, B.xc z.1 + z.2) : ℝ × R2))
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) :=
    (contDiffOn_fst.prodMk ((hxc.comp contDiffOn_fst fun _ ↦ And.left).add contDiffOn_snd))
  have hmaps : MapsTo (fun z : ℝ × R2 ↦ ((z.1, B.xc z.1 + z.2) : ℝ × R2))
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4))
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane g.r₀) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hz2 : -(3 * g.r₀ / 4) < z.2 1 := hz.2
    have h1 := (abs_le.mp (hxc1 z.1 hz.1)).1
    change -g.r₀ < (B.xc z.1 + z.2) 1
    rw [PiLp.add_apply]
    linarith
  have hcomp := hKc.comp hmap hmaps
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp_contDiffOn hcomp).congr
      fun z _ ↦ rfl

/-- Each time derivative of a jointly smooth family supported in the ball of radius `2 R₀`,
recentred at a node with `‖xc‖ ≤ R₀ / 2`, is an admissible source supported in the ball of radius
`2 R₀` around `xc`. -/
private theorem FlayerOm_dt_admSrc_ring_aux_adm (g : RingGeom) {a b : ℝ} (hab : a < b)
    {F : ℝ → R2 → ℝ}
    (hF : Layer.EnvSmooth (Icc a b) F)
    (hz : ∀ s ∈ Icc a b, ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀), F s x = 0) {xc : R2}
    (hxc : ‖xc‖ ≤ g.R₀ / 2)
    (j' : ℕ) {t : ℝ} (ht : t ∈ Icc a b) :
    Ring3D.AdmSrc g.r₀ (fun y ↦ iteratedDerivWithin j' (fun s ↦ F s (y - xc)) (Icc a b) t) ∧
      tsupport (fun y ↦ iteratedDerivWithin j' (fun s ↦ F s (y - xc)) (Icc a b) t) ⊆
        Metric.closedBall xc (2 * g.R₀) := by
  have hR := g.R₀_le
  have hr := g.r₀_pos
  have hG := (Layer.time_rates_force_aux_slice hab F hF j' t ht).1
  have hG0 :=
    (Layer.time_rates_force_aux_sliceZero F (isCompact_closedBall (0 : R2) (2 * g.R₀))
        Metric.isClosed_closedBall
    hz j' t ht).1
  have hfun : (fun y ↦ iteratedDerivWithin j' (fun s ↦ F s (y - xc)) (Icc a b) t) =
      (fun x ↦ iteratedDerivWithin j' (fun s ↦ F s x) (Icc a b) t) ∘ (fun y ↦ y - xc) := rfl
  have hsub : tsupport (fun y ↦ iteratedDerivWithin j' (fun s ↦ F s (y - xc)) (Icc a b) t) ⊆
      Metric.closedBall xc (2 * g.R₀) := by
    have h1 : Function.support (fun y ↦ iteratedDerivWithin j' (fun s ↦ F s (y - xc)) (Icc a b) t) ⊆
        Metric.closedBall xc (2 * g.R₀) := by
      intro y hy
      by_contra hy'
      refine hy (hG0 (y - xc) fun h ↦ hy' ?_)
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact mem_closedBall_zero_iff.1 h
    exact closure_minimal h1 Metric.isClosed_closedBall
  refine ⟨⟨?_, ?_, ?_⟩, hsub⟩
  · rw [hfun]; exact hG.comp (contDiff_id.sub contDiff_const)
  · exact IsCompact.of_isClosed_subset (isCompact_closedBall xc (2 * g.R₀))
        (isClosed_tsupport _) hsub
  · intro y hy
    have h1 := hsub hy
    rw [Metric.mem_closedBall, dist_eq_norm] at h1
    have h2 : |(y - xc) 1| ≤ 2 * g.R₀ := by
      have := PiLp.norm_apply_le (y - xc) 1
      rw [Real.norm_eq_abs] at this
      exact this.trans h1
    have h3 : |xc 1| ≤ g.R₀ / 2 := by
      have := PiLp.norm_apply_le xc 1
      rw [Real.norm_eq_abs] at this
      exact this.trans hxc
    change -g.r₀ < y 1
    rw [PiLp.sub_apply] at h2
    have := (abs_le.mp h2).1; have := (abs_le.mp h3).1
    linarith

/-- Above `NthrForceRing` and under the hypotheses of Lemma 4.8, the swirl part of the layer force
is jointly smooth and vanishes off the ball of radius `2 R₀`. -/
theorem FlayerGam_dt_admSrc_ring_s_unq_4_aux_core (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∀ (p : Layer.LayerParams), p.β = β → NthrForceRing g Kop hK Pr β Cg hCg χ₀ hχ ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      Layer.EnvSmooth (Icc B.tIn B.τ) (FlayerGam Kop Pr p R Nprev χ₀) ∧
        ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀),
          FlayerGam Kop Pr p R Nprev χ₀ s x = 0 := by
  intro p hpβ _ κ B R K Nprev hRH hGl _ _ _
  have hwf := hRH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hR := g.R₀_le
  have hR0 := g.R₀_pos
  have hM1 : 1 ≤ p.M := by
    unfold Layer.LayerParams.M
    exact Nat.one_le_ceil_iff.2 (by have := p.β_pos; positivity)
  have hxc1 : ∀ s ∈ Icc B.tIn B.τ, |B.xc s 1| ≤ g.R₀ / 2 := fun s hs ↦ by
    have h1 : ‖B.xc s‖ ≤ g.R₀ / 2 := hwf.node_ok s hs
    have := PiLp.norm_apply_le (B.xc s) 1
    rw [Real.norm_eq_abs] at this
    exact this.trans h1
  obtain ⟨S, hSdef⟩ : ∃ S : Set R2, S = Ring3D.halfPlane (3 * g.r₀ / 4) := ⟨_, rfl⟩
  have hSopen : IsOpen S := by
    rw [hSdef]
    exact isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have hballS : Metric.closedBall (0 : R2) (2 * g.R₀) ⊆ S := by
    intro x hx
    rw [hSdef]
    have h1 : |x 1| ≤ 2 * g.R₀ := by
      have := PiLp.norm_apply_le x 1
      rw [Real.norm_eq_abs] at this
      exact this.trans (mem_closedBall_zero_iff.1 hx)
    change -(3 * g.r₀ / 4) < x 1
    have := (abs_le.mp h1).1
    linarith
  have hsubU : Icc B.tIn B.τ ×ˢ S ⊆ Icc B.tIn B.τ ×ˢ (univ : Set R2) :=
    Set.prod_mono le_rfl (subset_univ _)
  have hsubD : Icc B.tIn B.τ ×ˢ S ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    refine ⟨hs, ?_⟩
    rw [hSdef] at hx
    have hx' : -(3 * g.r₀ / 4) < x 1 := hx
    have h1 := (abs_le.mp (hxc1 s hs)).1
    change 0 < g.r₀ + (B.xc s + x) 1
    rw [PiLp.add_apply]
    linarith
  have hJS := piece_jointSmooth_ring Pr β Cg p hpβ R K Nprev hRH
  have hΩJ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ omegaPiecesR Pr p R Nprev z.1 z.2)
      (Icc B.tIn B.τ ×ˢ (univ : Set R2)) := by
    have h := Layer.piece_jointSmooth_auxJ_sum (Finset.range p.M) (fun k _ ↦
      (pjw_s_pot_6_aux2_real B R hwf p.N (P := piece Pr p R Nprev (k + 1)) (fun l q ↦
        (hJS (k + 1) (by omega) l q).1)
        (fun l q ↦ (hJS (k + 1) (by omega) l q).2.1)).2)
    exact h.congr fun z _ ↦ rfl
  have hΩ0' : ∀ s ∈ Icc B.tIn B.τ, ∀ y ∉ Metric.closedBall (0 : R2) (g.R₀ / 2),
      omegaPiecesR Pr p R Nprev s y = 0 :=
    fun s hs y hy ↦ (layer_contDiff_eq_zero_off g Pr p R K Nprev Cg hRH s hs).2.2 y hy
  have hχs : ContDiff ℝ ∞ χ₀ := hχ.smooth
  have hχ0 : ∀ y ∉ Metric.closedBall (0 : R2) (2 * g.R₀), χ₀ y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy
      (Metric.closedBall_subset_closedBall (by linarith)
        (Metric.ball_subset_closedBall (hχ.supp h)))
  obtain ⟨hThD, _, _, -⟩ := pjw_s_pot_6_aux2_bg B hwf
  obtain ⟨-, _, _, _, _, -⟩ := pjw_s_pot_6_aux2_rad B hwf
  have hΩball : ∀ s ∈ Icc B.tIn B.τ, tsupport (omegaPiecesR Pr p R Nprev s) ⊆
      Metric.ball (0 : R2) g.R₀ := by
    intro s hs
    have h1 : Function.support (omegaPiecesR Pr p R Nprev s) ⊆
        Metric.closedBall (0 : R2) (g.R₀ / 2) :=
      fun y hy ↦ by_contra fun h' ↦ hy (hΩ0' s hs y h')
    exact (closure_minimal h1 Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (by linarith))
  have hc : ContDiffOn ℝ ∞ (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) :=
    (corrCoeffR_timeRows_ring hab g.R₀ (omegaPiecesR Pr p R Nprev) hΩJ hΩball).1
  have hcV : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ corrVelR Kop B χ₀ z.1 z.2 i)
      (Icc B.tIn B.τ ×ˢ S) := by
    intro i; rw [hSdef]
    exact (FlayerOm_dt_admSrc_ring_aux_KN hK B hwf (f := fun _ y ↦ χ₀ y)
        ((hχs.comp contDiff_snd).contDiffOn)
      (fun s _ y hy ↦ hχ0 y hy) i).congr fun z _ ↦ rfl
  have hΓJ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ gamLayer Pr p R Nprev z.1 z.2)
      (Icc B.tIn B.τ ×ˢ (univ : Set R2)) := by
    have h := Layer.piece_jointSmooth_auxJ_sum (Finset.range p.M) (fun k _ ↦
      (pjw_s_pot_6_aux2_real B R hwf p.N (P := piece Pr p R Nprev (k + 1)) (fun l q ↦
        (hJS (k + 1) (by omega) l q).1)
        (fun l q ↦ (hJS (k + 1) (by omega) l q).2.1)).1)
    exact h.congr fun z _ ↦ rfl
  have hΓ0 : ∀ s ∈ Icc B.tIn B.τ, ∀ y ∉ Metric.closedBall (0 : R2) (2 * g.R₀),
      gamLayer Pr p R Nprev s y = 0 :=
    fun s hs y hy ↦ (layer_contDiff_eq_zero_off g Pr p R K Nprev Cg hRH s hs).1.2 y
      fun h ↦ hy (Metric.closedBall_subset_closedBall (by linarith) h)
  have hTh0 : ∀ s ∈ Icc B.tIn B.τ, ∀ y ∉ Metric.closedBall (0 : R2) (2 * g.R₀), B.Th s y = 0 :=
    fun s hs y hy ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hy (hGl.thSupp s hs h)
  have hThS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Th z.1 z.2) (Icc B.tIn B.τ ×ˢ S) := by
    have h := hThD.mono hsubD
    rw [Layer.piece_jointSmooth_auxJ_unc] at h
    exact h
  have hThJ' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Th z.1 z.2) (Icc B.tIn B.τ ×ˢ (univ : Set R2)) :=
    FlayerOm_dt_admSrc_ring_aux_glue hSopen hballS hThS hTh0
  have hTΓ : ContDiffOn ℝ ∞ (Function.uncurry fun s y ↦ B.Th s y + gamLayer Pr p R Nprev s y)
      (Icc B.tIn B.τ ×ˢ (univ : Set R2)) := hThJ'.add hΓJ
  have hpdTΓ : ∀ i : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd i (fun y ↦ B.Th z.1 y + gamLayer Pr p R Nprev z.1 y) z.2)
      (Icc B.tIn B.τ ×ˢ S) := fun i ↦ (Layer.piece_jointSmooth_auxJ_pderiv hUq i hTΓ).mono hsubU
  have hcS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ corrCoeffN Pr p R Nprev z.1) (Icc B.tIn B.τ ×ˢ S) :=
    hc.comp contDiffOn_fst fun z hz ↦ hz.1
  have hcorr : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ corrResGam Kop Pr p R Nprev χ₀ z.1 z.2)
      (Icc B.tIn B.τ ×ˢ S) := by
    have h := hcS.mul (((hcV 0).mul (hpdTΓ 0)).add ((hcV 1).mul (hpdTΓ 1)))
    exact h.congr fun z _ ↦ by simp only [corrResGam, advect]
  have hFg : ∀ k, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ FgoodG Kop Pr p R Nprev k z.1 z.2)
      (Icc B.tIn B.τ ×ˢ S) := fun k ↦
    ((fg_s_pot_2_aux_main Pr β Cg p hpβ R K Nprev Kop hK hRH k).1).mono hsubD
  have hth4 : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Ftilde Pr p R Nprev p.M).th.g l sl))
      (Icc B.tIn B.τ ×ˢ (univ : Set R2)) := fun l sl ↦ (hJS p.M hM1 l sl).2.2.1
  have hom4 : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Ftilde Pr p R Nprev p.M).om.g l sl))
      (Icc B.tIn B.τ ×ˢ (univ : Set R2)) := fun l sl ↦ (hJS p.M hM1 l sl).2.2.2
  have hFt0 := (pjw_s_pot_6_aux2_real B R hwf p.N hth4 hom4).1
  have hFt : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) z.1 z.2) (Icc B.tIn B.τ ×ˢ S) := by
    have h1 := hFt0.mono hsubU
    rw [Layer.piece_jointSmooth_auxJ_unc] at h1
    exact h1
  have hJ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ FlayerGam Kop Pr p R Nprev χ₀ z.1 z.2)
      (Icc B.tIn B.τ ×ˢ S) := by
    have h := ((ContDiffOn.sum (s := Finset.range (p.M + 1)) fun k _ ↦ hFg k).add hFt).add hcorr
    refine h.congr ?_
    intro z _
    change FlayerGam Kop Pr p R Nprev χ₀ z.1 z.2 =
      ((∑ i ∈ Finset.range (p.M + 1), FgoodG Kop Pr p R Nprev i z.1 z.2) +
        Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) z.1 z.2) +
          corrResGam Kop Pr p R Nprev χ₀ z.1 z.2
    rfl
  have hKcl : IsClosed (Metric.closedBall (0 : R2) (2 * g.R₀)) := Metric.isClosed_closedBall
  have hzero : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀),
      FlayerGam Kop Pr p R Nprev χ₀ s x = 0 := by
    intro s hs x hx
    have hparts := fun k (hk : k ≤ p.M) ↦
        FgParts_sum_reg_ring g Kop hK Pr β Cg p hpβ R K Nprev hRH hGl k hk s hs
    have hg0 : ∀ k ∈ Finset.range (p.M + 1), FgoodG Kop Pr p R Nprev k s x = 0 := fun k hk ↦
      image_eq_zero_of_notMem_tsupport fun h ↦
        hx ((hparts k (by simpa [Nat.lt_succ_iff] using hk)).1.2.2 h)
    have ht0 : Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) s x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (((hparts p.M le_rfl).2.2.1 hM1).2.2 h)
    have hTΓ0 : ∀ y ∉ Metric.closedBall (0 : R2) (2 * g.R₀),
        (fun y ↦ B.Th s y + gamLayer Pr p R Nprev s y) y = 0 :=
      fun y hy ↦ by simp only; rw [hTh0 s hs y hy, hΓ0 s hs y hy, add_zero]
    have e2 : corrResGam Kop Pr p R Nprev χ₀ s x = 0 := by
      unfold corrResGam
      rw [Layer.advect_eq_zero_of_eq_zero_off hKcl hTΓ0 _ x hx, mul_zero]
    change ((∑ i ∈ Finset.range (p.M + 1), FgoodG Kop Pr p R Nprev i s x) +
        Layer.Pres2.realTh R.X p.N (Ftilde Pr p R Nprev p.M) s x) +
          corrResGam Kop Pr p R Nprev χ₀ s x = 0
    rw [Finset.sum_eq_zero hg0, ht0, e2]
    ring
  exact ⟨FlayerOm_dt_admSrc_ring_aux_glue hSopen hballS hJ hzero, hzero⟩

/-- Above `NthrForceRing`, under the recipe and global hypotheses, the vorticity part of the layer
force is jointly smooth and vanishes off the ball of radius `2 R₀`. -/
theorem FlayerOm_admSrc_ring_s_unq_4_aux_core0 (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∀ (p : Layer.LayerParams), p.β = β → NthrForceRing g Kop hK Pr β Cg hCg χ₀ hχ ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K →
      Layer.EnvSmooth (Icc B.tIn B.τ) (FlayerOm Kop Pr p R Nprev χ₀) ∧
        ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀),
          FlayerOm Kop Pr p R Nprev χ₀ s x = 0 := by
  intro p hpβ _ κ B R K Nprev hRH hGl
  have hwf := hRH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hUq : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hab
  have hR := g.R₀_le
  have hR0 := g.R₀_pos
  have hM1 : 1 ≤ p.M := by
    unfold Layer.LayerParams.M
    exact Nat.one_le_ceil_iff.2 (by have := p.β_pos; positivity)
  have hxc1 : ∀ s ∈ Icc B.tIn B.τ, |B.xc s 1| ≤ g.R₀ / 2 := fun s hs ↦ by
    have h1 : ‖B.xc s‖ ≤ g.R₀ / 2 := hwf.node_ok s hs
    have := PiLp.norm_apply_le (B.xc s) 1
    rw [Real.norm_eq_abs] at this
    exact this.trans h1
  obtain ⟨S, hSdef⟩ : ∃ S : Set R2, S = Ring3D.halfPlane (3 * g.r₀ / 4) := ⟨_, rfl⟩
  have hSopen : IsOpen S := by
    rw [hSdef]
    exact isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have hballS : Metric.closedBall (0 : R2) (2 * g.R₀) ⊆ S := by
    intro x hx
    rw [hSdef]
    have h1 : |x 1| ≤ 2 * g.R₀ := by
      have := PiLp.norm_apply_le x 1
      rw [Real.norm_eq_abs] at this
      exact this.trans (mem_closedBall_zero_iff.1 hx)
    change -(3 * g.r₀ / 4) < x 1
    have := (abs_le.mp h1).1
    linarith
  have hsubU : Icc B.tIn B.τ ×ˢ S ⊆ Icc B.tIn B.τ ×ˢ (univ : Set R2) :=
    Set.prod_mono le_rfl (subset_univ _)
  have hsubD : Icc B.tIn B.τ ×ˢ S ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    refine ⟨hs, ?_⟩
    rw [hSdef] at hx
    have hx' : -(3 * g.r₀ / 4) < x 1 := hx
    have h1 := (abs_le.mp (hxc1 s hs)).1
    change 0 < g.r₀ + (B.xc s + x) 1
    rw [PiLp.add_apply]
    linarith
  have hJS := piece_jointSmooth_ring Pr β Cg p hpβ R K Nprev hRH
  have hΩJ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ omegaPiecesR Pr p R Nprev z.1 z.2)
      (Icc B.tIn B.τ ×ˢ (univ : Set R2)) := by
    have h := Layer.piece_jointSmooth_auxJ_sum (Finset.range p.M) (fun k _ ↦
      (pjw_s_pot_6_aux2_real B R hwf p.N (P := piece Pr p R Nprev (k + 1)) (fun l q ↦
        (hJS (k + 1) (by omega) l q).1)
        (fun l q ↦ (hJS (k + 1) (by omega) l q).2.1)).2)
    exact h.congr fun z _ ↦ rfl
  have hΩ0 : ∀ s ∈ Icc B.tIn B.τ, ∀ y ∉ Metric.closedBall (0 : R2) (2 * g.R₀),
      omegaPiecesR Pr p R Nprev s y = 0 :=
    fun s hs y hy ↦ (layer_contDiff_eq_zero_off g Pr p R K Nprev Cg hRH s hs).2.2 y
      fun h ↦ hy (Metric.closedBall_subset_closedBall (by linarith) h)
  have hΩ0' : ∀ s ∈ Icc B.tIn B.τ, ∀ y ∉ Metric.closedBall (0 : R2) (g.R₀ / 2),
      omegaPiecesR Pr p R Nprev s y = 0 :=
    fun s hs y hy ↦ (layer_contDiff_eq_zero_off g Pr p R K Nprev Cg hRH s hs).2.2 y hy
  have hOm0 : ∀ s ∈ Icc B.tIn B.τ, ∀ y ∉ Metric.closedBall (0 : R2) (2 * g.R₀), B.Om s y = 0 :=
    fun s hs y hy ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hy (hGl.omSupp s hs h)
  have hχs : ContDiff ℝ ∞ χ₀ := hχ.smooth
  have hχ0 : ∀ y ∉ Metric.closedBall (0 : R2) (2 * g.R₀), χ₀ y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy
      (Metric.closedBall_subset_closedBall (by linarith)
        (Metric.ball_subset_closedBall (hχ.supp h)))
  obtain ⟨-, hU, hOmJ, -⟩ := pjw_s_pot_6_aux2_bg B hwf
  obtain ⟨-, hrcS, hradEq, hradJ, hrc78, -⟩ := pjw_s_pot_6_aux2_rad B hwf
  have hmuS := pjw_s_pot_6_aux2_mu B hwf
  have hΩball : ∀ s ∈ Icc B.tIn B.τ, tsupport (omegaPiecesR Pr p R Nprev s) ⊆
      Metric.ball (0 : R2) g.R₀ := by
    intro s hs
    have h1 : Function.support (omegaPiecesR Pr p R Nprev s) ⊆
        Metric.closedBall (0 : R2) (g.R₀ / 2) :=
      fun y hy ↦ by_contra fun h' ↦ hy (hΩ0' s hs y h')
    exact (closure_minimal h1 Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (by linarith))
  have hc : ContDiffOn ℝ ∞ (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) :=
    (corrCoeffR_timeRows_ring hab g.R₀ (omegaPiecesR Pr p R Nprev) hΩJ hΩball).1
  have hc' : ContDiffOn ℝ ∞ (derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ))
      (Icc B.tIn B.τ) :=
    contDiffOn_infty.2 fun n ↦ hc.derivWithin hUq (by exact_mod_cast le_top)
  have hflat : derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) B.tIn = 0 :=
    (layer_flat_at_insertion_ring Pr p R K Nprev Cg hRH).2.2
  have hcausal : ∀ s ∈ Icc B.tIn B.τ, derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn s) s =
      derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h0 | hpos
    · have he : Icc B.tIn s \ {s} = ∅ := by rw [← h0, Set.Icc_self, Set.sdiff_self]
      have hnot : ¬AccPt s (Filter.principal (Icc B.tIn s)) := by
        rw [accPt_principal_iff_clusterPt, he, clusterPt_principal_iff]
        push Not
        exact ⟨Set.univ, Filter.univ_mem, by simp⟩
      rw [derivWithin_zero_of_not_accPt hnot, ← h0, hflat]
    · have hcd := (differentiableWithinAt_corrCoeffN g Pr p R K Nprev Cg hRH s hs).hasDerivWithinAt
      exact (hcd.mono (Set.Icc_subset_Icc_right hs.2)).derivWithin
          (uniqueDiffOn_Icc hpos s ⟨hs.1, le_rfl⟩)
  have hωL : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ omegaLayerR Pr p R Nprev χ₀ z.1 z.2)
      (Icc B.tIn B.τ ×ˢ (univ : Set R2)) := by
    have h :=
      hΩJ.add ((hc.comp contDiffOn_fst fun _ ↦ And.left).mul ((hχs.comp contDiff_snd).contDiffOn))
    exact h.congr fun z _ ↦ rfl
  have hωL0 : ∀ s ∈ Icc B.tIn B.τ, ∀ y ∉ Metric.closedBall (0 : R2) (2 * g.R₀),
      omegaLayerR Pr p R Nprev χ₀ s y = 0 := by
    intro s hs y hy
    change omegaPiecesR Pr p R Nprev s y + corrCoeffR (omegaPiecesR Pr p R Nprev) s * χ₀ y = 0
    rw [hΩ0 s hs y hy, hχ0 y hy, mul_zero, add_zero]
  have hvL : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ vLayer Kop Pr p R Nprev χ₀ z.1 z.2 i)
      (Icc B.tIn B.τ ×ˢ S) := by
    intro i; rw [hSdef]
    exact (FlayerOm_dt_admSrc_ring_aux_KN hK B hwf hωL hωL0 i).congr fun z _ ↦ rfl
  have hcV : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ corrVelR Kop B χ₀ z.1 z.2 i)
      (Icc B.tIn B.τ ×ˢ S) := by
    intro i; rw [hSdef]
    exact (FlayerOm_dt_admSrc_ring_aux_KN hK B hwf (f := fun _ y ↦ χ₀ y)
        ((hχs.comp contDiff_snd).contDiffOn)
      (fun s _ y hy ↦ hχ0 y hy) i).congr fun z _ ↦ rfl
  have hUS : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 i) (Icc B.tIn B.τ ×ˢ S) :=
    fun i ↦ by
    have h := (hU i).mono hsubD
    rw [Layer.piece_jointSmooth_auxJ_unc] at h
    exact h
  have hOmS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Om z.1 z.2) (Icc B.tIn B.τ ×ˢ S) := by
    have h := hOmJ.mono hsubD
    rw [Layer.piece_jointSmooth_auxJ_unc] at h
    exact h
  have hOmJ' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Om z.1 z.2) (Icc B.tIn B.τ ×ˢ (univ : Set R2)) :=
    FlayerOm_dt_admSrc_ring_aux_glue hSopen hballS hOmS hOm0
  have hOΩ : ContDiffOn ℝ ∞ (Function.uncurry fun s y ↦ B.Om s y + omegaPiecesR Pr p R Nprev s y)
      (Icc B.tIn B.τ ×ˢ (univ : Set R2)) := hOmJ'.add hΩJ
  have hpdOΩ : ∀ i : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        pd i (fun y ↦ B.Om z.1 y + omegaPiecesR Pr p R Nprev z.1 y) z.2)
      (Icc B.tIn B.τ ×ˢ S) := fun i ↦ (Layer.piece_jointSmooth_auxJ_pderiv hUq i hOΩ).mono hsubU
  have hOΩS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.Om z.1 z.2 + omegaPiecesR Pr p R Nprev z.1 z.2)
      (Icc B.tIn B.τ ×ˢ S) :=
    hOΩ.mono hsubU
  have hradS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.rad z.1 z.2) (Icc B.tIn B.τ ×ˢ S) :=
    hradJ.mono hsubU
  have hrad0 : ∀ z ∈ Icc B.tIn B.τ ×ˢ S, B.rad z.1 z.2 ≠ 0 := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    rw [hSdef] at hx
    have hx' : -(3 * g.r₀ / 4) < x 1 := hx
    rw [hradEq]
    have := hrc78 s hs
    exact ne_of_gt (by change 0 < B.rc s + x 1; linarith)
  have hcS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ corrCoeffN Pr p R Nprev z.1) (Icc B.tIn B.τ ×ˢ S) :=
    hc.comp contDiffOn_fst fun z hz ↦ hz.1
  have hc'S : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) z.1) (Icc B.tIn B.τ ×ˢ S) :=
    hc'.comp contDiffOn_fst fun z hz ↦ hz.1
  have hmuS' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.mu z.1 * B.rc z.1) (Icc B.tIn B.τ ×ˢ S) :=
    (hmuS.comp contDiffOn_fst fun _ ↦ And.left).mul (hrcS.comp contDiffOn_fst fun z hz ↦ hz.1)
  have hpdχ : ∀ i : Fin 2, ContDiff ℝ ∞ (pd i χ₀) := fun i ↦
    ((contDiff_infty_iff_fderiv.1 hχs).2).clm_apply contDiff_const
  have hpdχS : ∀ i : Fin 2,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd i χ₀ z.2) (Icc B.tIn B.τ ×ˢ S) := fun i ↦
    ((hpdχ i).comp contDiff_snd).contDiffOn
  have hxdot : ∀ s ∈ Icc B.tIn B.τ, (nodeVel B.xc s) 1 = B.mu s * B.rc s := by
    intro s hs
    have h : g.rc B.xc s ≠ 0 := ne_of_gt (lt_of_lt_of_le (by linarith) (hrc78 s hs))
    change (nodeVel B.xc s) 1 = (nodeVel B.xc s) 1 / g.rc B.xc s * g.rc B.xc s
    field_simp
  have hE : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      derivWithin (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) z.1 * χ₀ z.2 +
      ((B.U z.1 z.2 0 + vLayer Kop Pr p R Nprev χ₀ z.1 z.2 0) *
        (corrCoeffN Pr p R Nprev z.1 * pd 0 χ₀ z.2) +
        (B.U z.1 z.2 1 + vLayer Kop Pr p R Nprev χ₀ z.1 z.2 1) *
          (corrCoeffN Pr p R Nprev z.1 * pd 1 χ₀ z.2)) +
      corrCoeffN Pr p R Nprev z.1 *
        ((corrVelR Kop B χ₀ z.1 z.2 0) * pd 0 (fun y ↦
          B.Om z.1 y + omegaPiecesR Pr p R Nprev z.1 y) z.2 +
          (corrVelR Kop B χ₀ z.1 z.2 1) * pd 1 (fun y ↦
            B.Om z.1 y + omegaPiecesR Pr p R Nprev z.1 y) z.2) -
      ((B.U z.1 z.2 1 + vLayer Kop Pr p R Nprev χ₀ z.1 z.2 1) + B.mu z.1 * B.rc z.1) /
        B.rad z.1 z.2 *
        (corrCoeffN Pr p R Nprev z.1 * χ₀ z.2) -
      corrCoeffN Pr p R Nprev z.1 * ((corrVelR Kop B χ₀ z.1 z.2 1) / B.rad z.1 z.2) *
        (B.Om z.1 z.2 + omegaPiecesR Pr p R Nprev z.1 z.2)) (Icc B.tIn B.τ ×ˢ S) := by fun_prop
  have hcorr : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ corrResOm Kop Pr p R Nprev χ₀ z.1 z.2)
      (Icc B.tIn B.τ ×ˢ S) := by
    refine hE.congr ?_
    rintro ⟨s, x⟩ ⟨hs, -⟩
    change corrResOm Kop Pr p R Nprev χ₀ s x = _
    unfold corrResOm advect stretchFrame
    rw [hcausal s hs, hxdot s hs, pd_const_mul, pd_const_mul]
    rfl
  have hFg : ∀ k, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ FgoodO Kop Pr p R Nprev k z.1 z.2)
      (Icc B.tIn B.τ ×ˢ S) := fun k ↦
    ((fg_s_pot_2_aux_main Pr β Cg p hpβ R K Nprev Kop hK hRH k).2).mono hsubD
  have hth4 : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Ftilde Pr p R Nprev p.M).th.g l sl))
      (Icc B.tIn B.τ ×ˢ (univ : Set R2)) := fun l sl ↦ (hJS p.M hM1 l sl).2.2.1
  have hom4 : ∀ (l : ℕ) (sl : Fin 2),
      ContDiffOn ℝ ∞ (Function.uncurry ((Ftilde Pr p R Nprev p.M).om.g l sl))
      (Icc B.tIn B.τ ×ˢ (univ : Set R2)) := fun l sl ↦ (hJS p.M hM1 l sl).2.2.2
  have hFt0 := (pjw_s_pot_6_aux2_real B R hwf p.N hth4 hom4).2
  have hFt : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) z.1 z.2) (Icc B.tIn B.τ ×ˢ S) := by
    have h1 := hFt0.mono hsubU
    rw [Layer.piece_jointSmooth_auxJ_unc] at h1
    exact h1
  have hthrough : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ forceOmThrough Kop Pr p R Nprev p.M z.1 z.2)
      (Icc B.tIn B.τ ×ˢ S) := by
    have h := (ContDiffOn.sum (s := Finset.range (p.M + 1)) fun k _ ↦ hFg k).add hFt
    refine h.congr ?_
    intro z _
    simp only [forceOmThrough]
  have hJ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ FlayerOm Kop Pr p R Nprev χ₀ z.1 z.2)
      (Icc B.tIn B.τ ×ˢ S) := by
    refine (hthrough.add hcorr).congr ?_
    intro z _
    simp only [FlayerOm]
  have hKcl : IsClosed (Metric.closedBall (0 : R2) (2 * g.R₀)) := Metric.isClosed_closedBall
  have hzero : ∀ s ∈ Icc B.tIn B.τ, ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀),
      FlayerOm Kop Pr p R Nprev χ₀ s x = 0 := by
    intro s hs x hx
    have hparts := fun k (hk : k ≤ p.M) ↦
        FgParts_sum_reg_ring g Kop hK Pr β Cg p hpβ R K Nprev hRH hGl k hk s hs
    have hg0 : ∀ k ∈ Finset.range (p.M + 1), FgoodO Kop Pr p R Nprev k s x = 0 := fun k hk ↦
      image_eq_zero_of_notMem_tsupport fun h ↦
        hx ((hparts k (by simpa [Nat.lt_succ_iff] using hk)).2.1.2.2.1 h)
    have ht0 : Layer.Pres2.realOm R.X p.N (Ftilde Pr p R Nprev p.M) s x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (((hparts p.M le_rfl).2.2.2 hM1).2.2.1 h)
    have hcχ0 : ∀ y ∉ Metric.closedBall (0 : R2) (2 * g.R₀), corrCoeffN Pr p R Nprev s * χ₀ y =
        0 := fun y hy ↦ by
      grind
    have hOΩ0 : ∀ y ∉ Metric.closedBall (0 : R2) (2 * g.R₀),
        B.Om s y + omegaPiecesR Pr p R Nprev s y = 0 := fun y hy ↦ by
      grind
    have e1 : forceOmThrough Kop Pr p R Nprev p.M s x = 0 := by
      unfold forceOmThrough
      rw [Finset.sum_eq_zero hg0, ht0, add_zero]
    have e2 : corrResOm Kop Pr p R Nprev χ₀ s x = 0 := by
      unfold corrResOm
      rw [hχ0 x hx, Layer.advect_eq_zero_of_eq_zero_off hKcl hcχ0 _ x hx,
          Layer.advect_eq_zero_of_eq_zero_off hKcl hOΩ0 _ x hx,
        hOΩ0 x hx]
      ring
    unfold FlayerOm
    rw [e1, e2, add_zero]
  exact ⟨FlayerOm_dt_admSrc_ring_aux_glue hSopen hballS hJ hzero, hzero⟩

/-- Above `NthrForceRing` and under the hypotheses of Lemma 4.8, each time derivative `j' ≤ j` of
the vorticity part of the layer force, recentred at the node, is an admissible source supported in
the ball of radius `2 R₀` around the node. -/
private theorem FlayerOm_dt_admSrc_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∀ (p : Layer.LayerParams), p.β = β → NthrForceRing g Kop hK Pr β Cg hCg χ₀ hχ ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        Ring3D.AdmSrc g.r₀
            (fun y ↦ iteratedDerivWithin j' (fun s ↦
              FlayerOm Kop Pr p R Nprev χ₀ s (y - B.xc t)) (Icc B.tIn B.τ) t) ∧
          tsupport (fun y ↦ iteratedDerivWithin j' (fun s ↦
            FlayerOm Kop Pr p R Nprev χ₀ s (y - B.xc t)) (Icc B.tIn B.τ) t) ⊆
            Metric.closedBall (B.xc t) (2 * g.R₀) := by
  intro p hpβ hpN κ B R K Nprev hRH hGl _ _ _ j L _ _ j' _ _ t ht
  obtain ⟨hEnv, hzero⟩ := FlayerOm_admSrc_ring_s_unq_4_aux_core0 g Kop hK Pr β Cg hCg χ₀ hχ p hpβ
      hpN R K Nprev hRH hGl
  exact FlayerOm_dt_admSrc_ring_aux_adm g hRH.wf.tIn_lt hEnv hzero (hRH.wf.node_ok t ht) j' ht

/-- Rows of the vorticity force on the half plane: above `NthrForceRing`, under the hypotheses of
Lemma 4.8 and background time data, the `j'`-th time derivative of the vorticity part of the layer
force has `C^(m₀ - j' - 1)` norm on `Ring3D.halfPlane (3 r₀ / 4)` at most
`2 L ^ (j' + 1) (M + 2) N ^ (-1/4)`, for `j' + 1 ≤ m₀`. -/
theorem force_om_vorticity_rows_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∀ (p : Layer.LayerParams), p.β = β → NthrForceRing g Kop hK Pr β Cg hCg χ₀ hχ ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → S4GlobalHypRing B p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, t ≤ B.tIn + Nprev⁻¹ → ‖R.Rtil t B.tIn‖ ≤ Real.exp 3) →
      Nprev⁻¹ ≤ 2 / B.sigma κ →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j, j' + 1 ≤ p.m0 →
      ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) (p.m0 - j' - 1)
            (fun x ↦ iteratedDerivWithin j' (fun s ↦
              FlayerOm Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (2 * (L ^ (j' + 1) * (((p.M : ℝ) + 2) * p.N ^ (-(1 / 4 : ℝ))))) := by
  intro p hpβ hpN κ B R K Nprev hRH hGl hA hRtil hNprev j L hBT hNL j' hj' hj'm t ht
  have hspec := nthrForceRing_spec g Kop hK Pr β Cg hCg χ₀ hχ p hpβ hpN R K Nprev hRH hGl hA hRtil
      hNprev j L hBT hNL j' hj'
    (by omega) t ht
  have hadm := FlayerOm_dt_admSrc_ring g Kop hK Pr β Cg hCg χ₀ hχ p hpβ hpN R K Nprev hRH hGl hA
      hRtil hNprev j L hBT hNL j'
    hj' (by omega) t ht
  obtain ⟨f, hf⟩ : ∃ f : R2 → ℝ, f = fun x ↦
      iteratedDerivWithin j' (fun s ↦ FlayerOm Kop Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t :=
    ⟨_, rfl⟩
  obtain ⟨xc, hxc⟩ : ∃ xc : R2, xc = B.xc t := ⟨_, rfl⟩
  have hadm' : Ring3D.AdmSrc g.r₀ (fun y ↦ f (y - xc)) := by rw [hf, hxc]; exact hadm.1
  obtain ⟨v, hv⟩ : ∃ v : R2 → R2, v = velFormRing Kop xc f := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = L ^ (j' + 1) * (((p.M : ℝ) + 2) * p.N ^ (-(1 / 4 : ℝ))) := ⟨_, rfl⟩
  have hG := hRH.gauge
  have hNpos : 0 < p.N := p.N_pos
  have hL0 : 0 ≤ L := le_trans (le_trans zero_le_one hG.Nprev.1) hNL
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  rw [← hf, ← hxc, ← hX] at hspec
  rw [← hf, ← hX]
  have hvel : velCnormRing g xc (p.m0 - j') v ≤ ENNReal.ofReal X := by
    rw [hv]; exact le_trans le_add_self hspec
  have hvi : ∀ i : Fin 2, Analysis.cnormOn (halfPlaneN g xc) (p.m0 - j') (fun x ↦ v x i) ≤
      ENNReal.ofReal X := by
    intro i
    unfold velCnormRing cnormVOn at hvel
    fin_cases i
    · exact (le_max_left _ _).trans hvel
    · exact (le_max_right _ _).trans hvel
  obtain ⟨hHopen, hHmem⟩ := isOpen_halfPlaneN_and_mem_iff g xc
  have hvsm : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x ↦ v x i) (halfPlaneN g xc) := by
    intro i
    have hu := hK.smooth (fun y ↦ f (y - xc)) hadm'
    have hcomp : ContDiffOn ℝ ∞ (fun x ↦ Kop (fun y ↦ f (y - xc)) (xc + x)) (halfPlaneN g xc) :=
      hu.comp (contDiffOn_const.add contDiffOn_id) fun x hx ↦ (hHmem x).1 hx
    rw [hv]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.comp_contDiffOn hcomp
  have hpd : ∀ (h : R2 → ℝ) (i : Fin 2) (x : R2), pd i h x = ∂[i] h x := fun _ _ _ ↦ rfl
  have hcurl : EqOn f (fun x ↦ ∂[0] (fun y ↦ v y 1) x - ∂[1] (fun y ↦ v y 0) x)
      (halfPlaneN g xc) := by
    intro x hx
    have h := hK.curl_eq (fun y ↦ f (y - xc)) hadm' (xc + x) ((hHmem x).1 hx)
    simp only [add_sub_cancel_left] at h
    rw [← h]
    unfold curl2
    rw [hpd, hpd]
    have e1 : ∀ i k : Fin 2, ∂[i] (fun y ↦ (Kop (fun y ↦ f (y - xc)) y) k) (xc + x) =
        ∂[i] (fun y ↦ v y k) x := by
      intro i k
      rw [hv]
      exact (iteratedPartialDeriv_comp_const_add (fun y ↦
          (Kop (fun y ↦ f (y - xc)) y) k) xc [i] x).symm
    rw [e1, e1]
  have hm : p.m0 - j' - 1 + 1 = p.m0 - j' := by omega
  have hd0 : Analysis.cnormOn (halfPlaneN g xc) (p.m0 - j' - 1) (∂[0] (fun y ↦ v y 1)) ≤
      ENNReal.ofReal X :=
    le_trans (BoussinesqBlowup.Evolution.cnormOn_partialDeriv_le _ _ _) (by rw [hm]; exact hvi 1)
  have hd1 : Analysis.cnormOn (halfPlaneN g xc) (p.m0 - j' - 1) (∂[1] (fun y ↦ v y 0)) ≤
      ENNReal.ofReal X :=
    le_trans (BoussinesqBlowup.Evolution.cnormOn_partialDeriv_le _ _ _) (by rw [hm]; exact hvi 0)
  have hsub := BoussinesqBlowup.Evolution.cnormOn_sub_le hHopen
      (ContDiffOn.partialDeriv (hvsm 1) 0 hHopen (by simp))
    (ContDiffOn.partialDeriv (hvsm 0) 1 hHopen (by simp)) hX0 hX0 hd0 hd1
  have hH : Analysis.cnormOn (halfPlaneN g xc) (p.m0 - j' - 1) f ≤ ENNReal.ofReal (X + X) := by
    rw [BoussinesqBlowup.Evolution.cnormOn_congr hHopen hcurl]; exact hsub
  have hsubset : Ring3D.halfPlane (3 * g.r₀ / 4) ⊆ halfPlaneN g xc := by
    intro x hx
    have hx' : -(3 * g.r₀ / 4) < x 1 := hx
    have hN : ‖xc‖ ≤ g.R₀ / 2 := by rw [hxc]; exact hRH.wf.node_ok t ht
    have hxc1 : |xc 1| ≤ g.R₀ / 2 := by
      have := PiLp.norm_apply_le xc 1
      rw [Real.norm_eq_abs] at this
      exact this.trans hN
    have hR := g.R₀_le
    have hr := g.r₀_pos
    change 0 < g.radN xc x
    have e : g.radN xc x = g.r₀ + (xc 1 + x 1) := by rfl
    rw [e]
    have := (abs_le.mp hxc1).1
    linarith
  calc Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) (p.m0 - j' - 1) f
      ≤ Analysis.cnormOn (halfPlaneN g xc) (p.m0 - j' - 1) f :=
        Analysis.cnormOn_mono_set hsubset _ _
    _ ≤ ENNReal.ofReal (X + X) := hH
    _ = ENNReal.ofReal (2 * X) := by rw [two_mul]

end Layer
end Ring
end EulerBlowup
