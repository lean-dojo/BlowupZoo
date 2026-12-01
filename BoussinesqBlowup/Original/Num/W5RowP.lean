/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Kit.ODE
import BoussinesqBlowup.Original.ReducedSystem.WindowEstimates

public import BoussinesqBlowup.Original.Num.W5Row
public import BoussinesqBlowup.Original.Num.SlabRead
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.Real.Pi.Bounds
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
import Mathlib.Order.CompletePartialOrder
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
# W5 for dressed stages

W5 under a dressing. The control is still `C^2` (`flatRealizedControl_C2_dressed`), and in the
window its second derivative is `otPDDP`, the general second derivative `otPDDg` evaluated with
`C' = Φ + η` and `C'' = (1 + ε₁) Φ' + η'`. The perturbations enter the W5 reading as clamped
auxiliaries in symmetric boxes (`otFieldW5P.auxiliaries`). `W5P_of_cert` reads `|otPDDP| ≤ 15.5`
off a dressed over-tilt tube.
-/

public section

noncomputable section
open Real Set Filter Topology

namespace BoussinesqBlowup.Num
open ReducedSystem

/-- The second time derivative of `β / C` for a general path with `C' = C1` and `C'' = C2`. -/
def otG2g (T σv D u C C1 C2 H1 H1d H1dd H2 H2d H2dd : ℝ) : ℝ :=
  (otBetaUU T σv D u C H1 H1d H1dd H2 H2d H2dd + 2 * otBetaUC T H1d * C1 + otBetaC T H1 * C2) / C
    - 2 * (otBetaU T σv D u C H1 H1d H2 H2d + otBetaC T H1 * C1) * C1 / C ^ 2
    - otBeta T σv D u C H1 H2 * C2 / C ^ 2
    + 2 * otBeta T σv D u C H1 H2 * C1 ^ 2 / C ^ 3
/-- The second time derivative of the window control along a general path with `C' = C1` and
`C'' = C2`. -/
def otPDDg (e T σv D u C C1 C2 H1 H1d H1dd H2 H2d H2dd : ℝ) : ℝ :=
  otG2g T σv D u C C1 C2 H1 H1d H1dd H2 H2d H2dd / (1 + e * (otBeta T σv D u C H1 H2 / C) ^ 2)
    - 2 * e * (otBeta T σv D u C H1 H2 / C) * otG1 T σv D u C C1 H1 H1d H2 H2d ^ 2
      / (1 + e * (otBeta T σv D u C H1 H2 / C) ^ 2) ^ 2
/-- `otPDDg` for a dressed trajectory: `C' = Φ + η` and `C'' = (1 + ε₁) Φ' + η'`. -/
def otPDDP (e T σv D u C Φ η ε1 ηd H1 H1d H1dd H2 H2d H2dd : ℝ) : ℝ :=
  otPDDg e T σv D u C (Φ + η) ((1 + ε1) * otPhiDot e T σv D u C H1 H2 + ηd) H1 H1d H1dd H2 H2d H2dd

/-- Along any positive `C` with two derivatives, the second derivative of the over-tilt control is
`otPDDg`. -/
theorem flatOverTiltControl_iteratedDeriv_two_gen {ψ₀ σv D sv a b : ℝ}
    {C C1 C2 : ℝ → ℝ} (hψ : 0 < ψ₀)
    (hC : ∀ v ∈ Ioo a b, HasDerivAt C (C1 v) v) (hC1 : ∀ v ∈ Ioo a b, HasDerivAt C1 (C2 v) v)
    (hpos : ∀ v ∈ Ioo a b, 0 < C v) {s : ℝ} (hs : s ∈ Ioo a b) :
    iteratedDeriv 2 (fun t ↦ flatOverTiltControl ψ₀ σv D (t - sv) (C t)) s =
      otPDDg (ψ₀ ^ 2) (tan ψ₀ / ψ₀) σv D (s - sv) (C s) (C1 s) (C2 s) (otH1 (s - sv))
        (otH1d (s - sv)) (otH1dd (s - sv))
        (otH2 D (s - sv)) (otH2d D (s - sv)) (otH2dd D (s - sv)) := by
  have hψne : ψ₀ ≠ 0 := hψ.ne'
  set g : ℝ → ℝ := fun t ↦ otBeta (tan ψ₀ / ψ₀) σv D (t - sv) (C t) (otH1 (t - sv))
      (otH2 D (t - sv)) / C t
    with hgdef
  set gd : ℝ → ℝ := fun t ↦
      otG1 (tan ψ₀ / ψ₀) σv D (t - sv) (C t) (C1 t) (otH1 (t - sv)) (otH1d (t - sv))
    (otH2 D (t - sv)) (otH2d D (t - sv)) with hgddef
  have key : ∀ v ∈ Ioo a b, HasDerivAt g (gd v) v ∧
      HasDerivAt gd (otG2g (tan ψ₀ / ψ₀) σv D (v - sv) (C v) (C1 v) (C2 v) (otH1 (v - sv))
        (otH1d (v - sv))
        (otH1dd (v - sv)) (otH2 D (v - sv)) (otH2d D (v - sv)) (otH2dd D (v - sv))) v := by
    intro v hv
    have hCv := hC v hv
    have hCne := (hpos v hv).ne'
    have hβ := otBeta_hasDerivAt_along (tan ψ₀ / ψ₀) σv D sv hCv
    have hb1 := otBetaDot_hasDerivAt_along (tan ψ₀ / ψ₀) σv D sv (C := C) (Φ := C1) hCv (hC1 v hv)
    constructor
    · have h1 := hβ.div hCv hCne
      have h1' : HasDerivAt g _ v := h1
      refine h1'.congr_deriv ?_
      simp only [hgddef]
      unfold otG1
      field_simp
    · have h2 := (hb1.div hCv hCne).sub ((hβ.mul (hC1 v hv)).div (hCv.pow 2) (pow_ne_zero 2 hCne))
      have h2' : HasDerivAt gd _ v := h2
      refine h2'.congr_deriv ?_
      simp only [Pi.pow_apply, Pi.mul_apply]
      unfold otG2g
      field_simp
      ring
  have hP : (fun t ↦ flatOverTiltControl ψ₀ σv D (t - sv) (C t)) = fun t ↦
      arctan (ψ₀ * g t) / ψ₀ := by
    funext t
    simp only [hgdef]
    unfold flatOverTiltControl
    rw [flatBeta_eq_otBeta, mul_div_assoc]
  rw [hP]
  have hg_ev : ∀ v ∈ Ioo a b, ∀ᶠ v' in 𝓝 v, HasDerivAt g (gd v') v' := by
    intro v hv
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with v' hv'
    exact (key v' hv').1
  have hderiv1 : deriv (fun t ↦ arctan (ψ₀ * g t) / ψ₀) =ᶠ[𝓝 s] fun v ↦
      gd v / (1 + ψ₀ ^ 2 * g v ^ 2) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with v hv
    exact (WindowEstimates.lemmaE1_k_PD2 hψne (hg_ev v hv) rfl (key v hv).2).1.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1.deriv_eq,
    (WindowEstimates.lemmaE1_k_PD2 hψne (hg_ev s hs) rfl (key s hs).2).2.deriv]
  simp only [hgdef, hgddef]
  unfold otPDDg
  ring

/-- A solution of `f' = G(t, f)` with `G` of class `C^1` is of class `C^2` on an open set. -/
private theorem flatRealizedControl_C2_dressed_aux_ode {G : ℝ → St → St} {U : Set (ℝ × St)}
    (hG : ContDiffOn ℝ 1 (fun p : ℝ × St ↦ G p.1 p.2) U) {f : ℝ → St} {I : Set ℝ} (hI : IsOpen I)
    (hf : ∀ t ∈ I, HasDerivAt f (G t (f t)) t) (hmem : ∀ t ∈ I, (t, f t) ∈ U) :
    ContDiffOn ℝ 2 f I := by
  have hdiff : DifferentiableOn ℝ f I :=
    fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt
  have hderiv : ∀ t ∈ I, deriv f t = G t (f t) := fun t ht ↦ (hf t ht).deriv
  have key : ∀ n : ℕ, n ≤ 1 → ContDiffOn ℝ n f I → ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f I := by
    intro n hn ih
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hI]
    refine ⟨hdiff, fun h ↦ ?_, ?_⟩
    · exact absurd h (by simp)
    · have hpair : ContDiffOn ℝ n (fun t ↦ (t, f t)) I := contDiffOn_id.prodMk ih
      have hcomp := (hG.of_le (by exact_mod_cast hn)).comp hpair (fun t ht ↦ hmem t ht)
      exact hcomp.congr fun t ht ↦ hderiv t ht
  have h0 : ContDiffOn ℝ ((0 : ℕ) : WithTop ℕ∞) f I := by
    exact_mod_cast contDiffOn_zero.2 hdiff.continuousOn
  have h1 := key 0 (by norm_num) h0
  have h2 := key 1 le_rfl h1
  exact_mod_cast h2

/-- If `C' ≥ Φ - 0.00032 |C| - 0.002`, `Φ` does not decrease while `C > 0`, `C(a) > 0` and
`Φ(a) ≥ 1`, then `C` stays positive on `[a, b]`. -/
private theorem flatRealizedControl_C2_dressed_aux_hold {C Φ C' Φ' : ℝ → ℝ} {a b : ℝ}
    (hCc : ContinuousOn C (Icc a b)) (hΦc : ContinuousOn Φ (Icc a b))
    (hCd : ∀ t ∈ Ioo a b, HasDerivAt C (C' t) t) (hΦd : ∀ t ∈ Ioo a b, HasDerivAt Φ (Φ' t) t)
    (hC' : ∀ t ∈ Ioo a b, Φ t - 0.00032 * |C t| - 0.002 ≤ C' t)
    (hΦ' : ∀ t ∈ Ioo a b, 0 < C t → 0 ≤ Φ' t) (hCa : 0 < C a) (hΦa : 1 ≤ Φ a) :
    ∀ s ∈ Icc a b, 0 < C s := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s₀, hs₀, hbad⟩ := hcon
  set S := Icc a b ∩ C ⁻¹' (Iic 0)
  have hSc : IsClosed S := hCc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨s₀, hs₀, hbad⟩
  have hSbdd : BddBelow S := ⟨a, fun s hs ↦ hs.1.1⟩
  set t := sInf S
  have htS : t ∈ S := hSc.csInf_mem hSne hSbdd
  have htI : t ∈ Icc a b := htS.1
  have hCt : C t ≤ 0 := htS.2
  have hat : a < t := by
    rcases eq_or_lt_of_le htI.1 with h | h
    · exfalso; rw [← h] at hCt; linarith
    · exact h
  have hbefore : ∀ s ∈ Ico a t, 0 < C s := by
    intro s hs
    by_contra hneg
    push Not at hneg
    have hsS : s ∈ S := ⟨⟨hs.1, le_trans hs.2.le htI.2⟩, hneg⟩
    have := csInf_le hSbdd hsS
    linarith [hs.2]
  have hΦmono : MonotoneOn Φ (Icc a t) :=
    monotoneOn_of_hasDerivAt_nonneg (hΦc.mono (Icc_subset_Icc le_rfl htI.2))
      (fun s hs ↦ hΦd s ⟨hs.1, lt_of_lt_of_le hs.2 htI.2⟩)
      (fun s hs ↦ hΦ' s ⟨hs.1, lt_of_lt_of_le hs.2 htI.2⟩ (hbefore s ⟨hs.1.le, hs.2⟩))
  have hΦge : ∀ s ∈ Icc a t, 1 ≤ Φ s := fun s hs ↦
    hΦa.trans (hΦmono (left_mem_Icc.2 hat.le) hs hs.1)
  have htend : Tendsto C (𝓝[<] t) (𝓝 (C t)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hat]
    exact (hCc t htI).tendsto.mono_left
        (nhdsWithin_mono _ (fun s hs ↦ ⟨hs.1.le, le_trans hs.2.le htI.2⟩))
  have hev : ∀ᶠ s in 𝓝[<] t, C s < 1 := htend.eventually_lt_const (by linarith)
  have hev2 : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo a t := Ioo_mem_nhdsLT hat
  obtain ⟨l, hlt, hl⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hev.and hev2)
  set t₀ := max l ((a + t) / 2)
  have ht₀t : t₀ < t := max_lt hlt (by linarith)
  have hat₀ : a < t₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hsub : Ioo t₀ t ⊆ Ioo l t := fun s hs ↦ ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, hs.2⟩
  have hCmono : MonotoneOn C (Icc t₀ t) := by
    refine monotoneOn_of_hasDerivAt_nonneg (hCc.mono (Icc_subset_Icc hat₀.le htI.2))
      (fun s hs ↦ hCd s ⟨lt_trans hat₀ hs.1, lt_of_lt_of_le hs.2 htI.2⟩) (fun s hs ↦ ?_)
    have hs' : s ∈ Ioo a b := ⟨lt_trans hat₀ hs.1, lt_of_lt_of_le hs.2 htI.2⟩
    obtain ⟨hC1, -⟩ := hl (hsub hs)
    have hCpos := hbefore s ⟨hs'.1.le, hs.2⟩
    have habs : |C s| < 1 := by rw [abs_of_pos hCpos]; exact hC1
    have h1 := hC' s hs'
    have h2 := hΦge s ⟨hs'.1.le, hs.2.le⟩
    nlinarith
  have hmid : t₀ < (t₀ + t) / 2 ∧ (t₀ + t) / 2 < t := ⟨by linarith, by linarith⟩
  have hpos := hbefore ((t₀ + t) / 2) ⟨by linarith, hmid.2⟩
  have hle := hCmono ⟨hmid.1.le, hmid.2.le⟩ (right_mem_Icc.2 ht₀t.le) hmid.2.le
  linarith

/-- The control of a dressed manoeuvre with `D ≥ 1/5` and small `Λ`, `η` is of class `C^2` on
`[0, ∞)`. -/
theorem flatRealizedControl_C2_dressed {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (d : Dressing) (hd : d.IsC1)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (M : FlatManoeuvre ψ₀ c₀ Θ₀ w d) (hD : u0 ≤ M.D) :
    ContDiffOn ℝ 2 M.control (Ici 0) := by
  obtain ⟨hB, hΘ₀⟩ := hbox
  have hψ := hB.ψ₀_pos
  have hψ1 := hB.ψ₀_le
  have hψ' : ψ₀ ≤ 1 / 2 := by linarith
  have hsv0 : 0 < M.R.sv := M.R.sv_pos
  have hDpos : 0 < M.D := M.D_pos
  have hu0pos : 0 < u0 := by unfold u0; norm_num
  have hpi3 := Real.pi_gt_three
  have hpi : ψ₀ < π / 2 := by linarith
  have htan : 0 < tan ψ₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hψ hpi
  have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (show ((2 : ℕ) : WithTop ℕ∞) ≤
        ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top)
  have h1top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (show ((1 : ℕ) : WithTop ℕ∞) ≤
        ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.mpr le_top)
  obtain ⟨hsv, _, -, -, hΦsv1, hσpos, hCsv_pos, hCsv_le⟩ :=
    stretch_bound_run_aux ⟨hB, hΘ₀⟩ d hd heps hΛ hη M.R
  have hσ : 0 ≤ M.σv := le_of_lt hσpos
  obtain ⟨hε1c, hε2c, hε3c, hΛc, hηc⟩ := id hd
  set U : Set (ℝ × St) := {p : ℝ × St | 0 < p.2 0}
  have hUopen : IsOpen U := isOpen_lt continuous_const ((continuous_apply 0).comp continuous_snd)
  have hGs0 : ContDiffOn ℝ 1 (fun p : ℝ × St ↦
      flatOverTiltField ψ₀ M.σv M.D M.R.sv Dressing.trivial p.1 p.2) U :=
    (flatRealizedControl_smooth_field_aux ψ₀ M.σv M.D M.R.sv hψ).of_le h1top
  have hGs : ContDiffOn ℝ 1 (fun p : ℝ × St ↦
      flatOverTiltField ψ₀ M.σv M.D M.R.sv d p.1 p.2) U := by
    rw [contDiffOn_pi]
    have h0 := contDiffOn_pi.1 hGs0
    have hC0 : ContDiff ℝ 1 (fun p : ℝ × St ↦ p.2 0) :=
      (contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 4)).comp contDiff_snd
    have hC1 : ContDiff ℝ 1 (fun p : ℝ × St ↦ p.2 1) :=
      (contDiff_apply ℝ (fun _ ↦ ℝ) (1 : Fin 4)).comp contDiff_snd
    have c0 : ContDiffOn ℝ 1 (fun p : ℝ × St ↦
        flatOverTiltField ψ₀ M.σv M.D M.R.sv d p.1 p.2 0) U := by
      refine ((hC1.add (((hΛc.comp contDiff_fst).mul hC0).add
          (hηc.comp contDiff_fst))).contDiffOn).congr ?_
      intro p _
      rw [(flatOverTiltField_lipschitz_apply_aux ψ₀ M.σv M.D M.R.sv d p.1 p.2).1]
      rfl
    have c1 : ContDiffOn ℝ 1 (fun p : ℝ × St ↦
        flatOverTiltField ψ₀ M.σv M.D M.R.sv d p.1 p.2 1) U := by
      refine ((((contDiff_const (c := (1 : ℝ))).add (hε1c.comp contDiff_fst)).contDiffOn).mul
          (h0 1)).congr ?_
      intro p _
      rw [(flatOverTiltField_lipschitz_apply_aux ψ₀ M.σv M.D M.R.sv d p.1 p.2).2.1,
        (flatOverTiltField_lipschitz_apply_aux ψ₀ M.σv M.D M.R.sv Dressing.trivial p.1 p.2).2.1]
      simp [Dressing.trivial]
    have c2 : ContDiffOn ℝ 1 (fun p : ℝ × St ↦
        flatOverTiltField ψ₀ M.σv M.D M.R.sv d p.1 p.2 2) U := by
      refine ((((contDiff_const (c := (1 : ℝ))).add (hε2c.comp contDiff_fst)).contDiffOn).mul
          (h0 2)).congr ?_
      intro p _
      rw [(flatOverTiltField_lipschitz_apply_aux ψ₀ M.σv M.D M.R.sv d p.1 p.2).2.2.1,
        (flatOverTiltField_lipschitz_apply_aux ψ₀ M.σv M.D M.R.sv Dressing.trivial p.1 p.2).2.2.1]
      simp [Dressing.trivial]
    have c3 : ContDiffOn ℝ 1 (fun p : ℝ × St ↦
        flatOverTiltField ψ₀ M.σv M.D M.R.sv d p.1 p.2 3) U := by
      refine ((((contDiff_const (c := (1 : ℝ))).add (hε3c.comp contDiff_fst)).contDiffOn).mul
          (h0 3)).congr ?_
      intro p _
      rw [(flatOverTiltField_lipschitz_apply_aux ψ₀ M.σv M.D M.R.sv d p.1 p.2).2.2.2,
        (flatOverTiltField_lipschitz_apply_aux ψ₀ M.σv M.D M.R.sv Dressing.trivial p.1 p.2).2.2.2]
      simp [Dressing.trivial]
    intro i
    fin_cases i
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  have hGc : ContinuousOn (fun p : ℝ × St ↦ flatOverTiltField ψ₀ M.σv M.D M.R.sv d p.1 p.2) U :=
    hGs.continuousOn
  obtain ⟨hxc, hxd⟩ := M.R.solves
  obtain ⟨hy0, hyc, hyd⟩ := M.overTilt
  have hyC : ∀ s ∈ Icc M.R.sv (M.R.sv + M.D),
      (M.R.x M.R.sv).C ≤ (M.y s).C ∧ (M.R.x M.R.sv).Φ ≤ (M.y s).Φ :=
    flatOverTilt_C_Phi_monotone ψ₀ M.σv M.D M.R.sv hψ hψ' hσ d heps hΛ hη (M.R.x M.R.sv)
      hCsv_pos hCsv_le hΦsv1 M.y M.overTilt
  obtain ⟨hh0, hhc, hhd⟩ := M.holdTraj
  have hCSD : 0 < (M.y (M.R.sv + M.D)).C :=
    lt_of_lt_of_le hCsv_pos (hyC _ (right_mem_Icc.mpr (by linarith))).1
  have hΦSD : 1 ≤ (M.y (M.R.sv + M.D)).Φ :=
    hΦsv1.trans (hyC _ (right_mem_Icc.mpr (by linarith))).2
  have hhC : ∀ T, ∀ s ∈ Icc (M.R.sv + M.D) (M.R.sv + M.D + T), 0 < (M.h s).C := by
    intro T s hs
    have hcI : ContinuousOn M.h (Icc (M.R.sv + M.D) (M.R.sv + M.D + T)) :=
      hhc.mono Icc_subset_Ici_self
    have hCc : ContinuousOn (fun s ↦ (M.h s).C) (Icc (M.R.sv + M.D) (M.R.sv + M.D + T)) :=
      (continuous_apply 0).comp_continuousOn hcI
    have hΦc : ContinuousOn (fun s ↦ (M.h s).Φ) (Icc (M.R.sv + M.D) (M.R.sv + M.D + T)) :=
      (continuous_apply 1).comp_continuousOn hcI
    have hCd : ∀ t ∈ Ioo (M.R.sv + M.D) (M.R.sv + M.D + T),
        HasDerivAt (fun s ↦ (M.h s).C) ((M.h t).Φ + (d.Λ t * (M.h t).C + d.ηadd t)) t := by
      intro t ht
      have := (hasDerivAt_pi.1 (hhd t ht.1)) 0
      simpa [dressedRsField, St.C, Dressing.η] using this
    have hΦd : ∀ t ∈ Ioo (M.R.sv + M.D) (M.R.sv + M.D + T), HasDerivAt (fun s ↦ (M.h s).Φ)
        ((1 + d.ε₁ t) * (sin (ψ₀ * holdControl ψ₀ (M.h t).C) / ψ₀)) t := by
      intro t ht
      have := (hasDerivAt_pi.1 (hhd t ht.1)) 1
      simpa [dressedRsField, St.Φ] using this
    refine flatRealizedControl_C2_dressed_aux_hold hCc hΦc hCd hΦd ?_ ?_
      (by simp only [hh0]; exact hCSD) (by simp only [hh0]; exact hΦSD) s hs
    · intro t _
      have h1 := hΛ t
      have h2 := hη t
      rw [abs_le] at h1 h2
      have h3 : |d.Λ t * (M.h t).C| ≤ 0.00032 * |(M.h t).C| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hΛ t) (abs_nonneg _)
      have h4 := neg_abs_le (d.Λ t * (M.h t).C)
      linarith
    · intro t _ hCt
      have he := (heps t).1
      rw [abs_le] at he
      refine mul_nonneg (by linarith) (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_) hψ.le)
      · unfold holdControl; rw [mul_div_cancel₀ _ hψ.ne']
        exact (Real.arctan_pos.mpr (div_pos hψ hCt)).le
      · unfold holdControl; rw [mul_div_cancel₀ _ hψ.ne']
        linarith [Real.arctan_lt_pi_div_two (ψ₀ / (M.h t).C), Real.pi_gt_three]
  have htraj_pre : ∀ s, s ≤ M.R.sv → M.traj s = M.R.x s := fun s hs ↦ by
    change (if s ≤ M.R.sv then M.R.x s else if s ≤ M.R.sv + M.D then M.y s else M.h s) = _
    rw [ite_eq_left hs]
  have htraj_ot : ∀ s, M.R.sv < s → s ≤ M.R.sv + M.D → M.traj s = M.y s := fun s hs hs' ↦ by
    change (if s ≤ M.R.sv then M.R.x s else if s ≤ M.R.sv + M.D then M.y s else M.h s) = _
    rw [ite_eq_right (not_le.mpr hs), ite_eq_left hs']
  have htraj_hold : ∀ s, M.R.sv + M.D < s → M.traj s = M.h s := fun s hs ↦ by
    change (if s ≤ M.R.sv then M.R.x s else if s ≤ M.R.sv + M.D then M.y s else M.h s) = _
    rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hs)]
  have htraj_sv : M.traj M.R.sv = M.R.x M.R.sv := htraj_pre _ le_rfl
  have htraj_SD : M.traj (M.R.sv + M.D) = M.y (M.R.sv + M.D) := htraj_ot _ (by linarith) le_rfl
  have hCtraj : ∀ s, M.R.sv < s → 0 < (M.traj s).C := by
    intro s hs
    by_cases h2 : s ≤ M.R.sv + M.D
    · rw [htraj_ot s hs h2]; exact lt_of_lt_of_le hCsv_pos (hyC s ⟨hs.le, h2⟩).1
    · push Not at h2
      rw [htraj_hold s h2]; exact hhC (s - (M.R.sv + M.D)) s ⟨h2.le, by linarith⟩
  obtain ⟨δ, hδ0, hδ1, hCpre⟩ : ∃ δ > 0, δ < M.R.sv - 1 ∧ ∀ s ∈ Icc (M.R.sv - δ) M.R.sv, 0 <
      (M.R.x s).C := by
    have hcont : ContinuousWithinAt (fun s ↦ (M.R.x s).C) (Icc 0 M.R.sv) M.R.sv :=
      ((continuous_apply 0).comp_continuousOn hxc) M.R.sv ⟨hsv0.le, le_rfl⟩
    obtain ⟨δ₁, hδ₁, hball⟩ :=
      Metric.continuousWithinAt_iff.mp hcont ((M.R.x M.R.sv).C / 2) (by positivity)
    refine ⟨min (δ₁ / 2) ((M.R.sv - 1) / 2), lt_min (by linarith) (by linarith), ?_, ?_⟩
    · have := min_le_right (δ₁ / 2) ((M.R.sv - 1) / 2); linarith
    · intro s hs
      have hmin1 := min_le_left (δ₁ / 2) ((M.R.sv - 1) / 2)
      have hmin2 := min_le_right (δ₁ / 2) ((M.R.sv - 1) / 2)
      have hsI : s ∈ Icc 0 M.R.sv := ⟨by linarith [hs.1], hs.2⟩
      have hdist : dist s M.R.sv < δ₁ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]; linarith [hs.1]
      have hb := hball hsI hdist
      rw [Real.dist_eq] at hb
      have hb2 := (abs_lt.1 hb).1
      beta_reduce at hb2
      linarith
  have hCall : ∀ s ∈ Ioi (M.R.sv - δ), 0 < (M.traj s).C := by
    intro s hs
    by_cases h1 : s ≤ M.R.sv
    · rw [htraj_pre s h1]; exact hCpre s ⟨le_of_lt hs, h1⟩
    · exact hCtraj s (not_le.mp h1)
  have hF1 : ∀ s, s ≤ M.R.sv → ∀ x : St, 0 < x.C →
      dressedRsField ψ₀ d s 1 x = flatOverTiltField ψ₀ M.σv M.D M.R.sv d s x := by
    intro s hs x hC
    have hβ : flatBeta ψ₀ M.σv M.D (s - M.R.sv) x.C = x.C * tan ψ₀ / ψ₀ := by
      unfold flatBeta
      rw [flatStep_of_nonpos ((s - M.R.sv) / u0)
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hu0pos.le)]
      ring
    have hctl : flatOverTiltControl ψ₀ M.σv M.D (s - M.R.sv) x.C = 1 := by
      unfold flatOverTiltControl
      rw [hβ, show ψ₀ * (x.C * tan ψ₀ / ψ₀) / x.C = tan ψ₀ by field_simp,
        Real.arctan_tan (by linarith) hpi, div_self hψ.ne']
    rw [← hctl]
    exact flat_bridge ψ₀ M.σv M.D M.R.sv s d x hψ hC
  have hF2 : ∀ s, M.R.sv + M.D ≤ s → ∀ x : St, 0 < x.C →
      dressedRsField ψ₀ d s (holdControl ψ₀ x.C) x =
        flatOverTiltField ψ₀ M.σv M.D M.R.sv d s x := by
    intro s hs x hC
    have hβ1 : flatBeta ψ₀ M.σv M.D (s - M.R.sv) x.C = 1 := by
      unfold flatBeta flatHump
      rw [flatStep_of_one_le ((s - M.R.sv) / u0) (by rw [le_div_iff₀ hu0pos]; linarith),
        flatStep_of_one_le ((s - M.R.sv - M.D + u0) / u0) (by rw [le_div_iff₀ hu0pos]; linarith)]
      ring
    have hctl : flatOverTiltControl ψ₀ M.σv M.D (s - M.R.sv) x.C = holdControl ψ₀ x.C := by
      unfold flatOverTiltControl holdControl; rw [hβ1, mul_one]
    rw [← hctl]
    exact flat_bridge ψ₀ M.σv M.D M.R.sv s d x hψ hC
  have hUmem : ∀ s ∈ Ioi (M.R.sv - δ), (s, M.traj s) ∈ U := fun s hs ↦ hCall s hs
  have hderiv : ∀ s ∈ Ioi (M.R.sv - δ),
      HasDerivAt M.traj (flatOverTiltField ψ₀ M.σv M.D M.R.sv d s (M.traj s)) s := by
    intro s hs
    have hGat : ∀ {s₀ : ℝ} {x₀ : St}, 0 < x₀.C →
        ContinuousAt (fun p : ℝ × St ↦ flatOverTiltField ψ₀ M.σv M.D M.R.sv d p.1 p.2) (s₀, x₀) :=
      fun hC ↦ hGc.continuousAt (hUopen.mem_nhds hC)
    rcases lt_trichotomy s M.R.sv with hlt | heq | hgt
    · have hs1 : 1 < s := by have := hs; simp only [mem_Ioi] at this; linarith
      have hd := hxd s ⟨by linarith, hlt⟩
      rw [show flatControl s = 1 from flatStep_of_one_le s hs1.le,
        hF1 s hlt.le _ (hCpre s ⟨le_of_lt hs, hlt.le⟩)] at hd
      have hev : M.traj =ᶠ[nhds s] M.R.x :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) (fun t ht ↦ htraj_pre t (le_of_lt ht))
      rw [htraj_pre s hlt.le]
      exact hd.congr_of_eventuallyEq hev
    · subst heq
      set e := flatOverTiltField ψ₀ M.σv M.D M.R.sv d M.R.sv (M.R.x M.R.sv) with he
      have hL : HasDerivWithinAt M.R.x e (Iic M.R.sv) M.R.sv := by
        have hdiff : DifferentiableOn ℝ M.R.x (Ioo (M.R.sv - δ) M.R.sv) := fun t ht ↦
          (hxd t ⟨by linarith [ht.1], ht.2⟩).differentiableAt.differentiableWithinAt
        have hcont : ContinuousWithinAt M.R.x (Ioo (M.R.sv - δ) M.R.sv) M.R.sv :=
          (hxc M.R.sv ⟨hsv0.le, le_rfl⟩).mono (fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩)
        have hmem : Ioo (M.R.sv - δ) M.R.sv ∈ nhdsWithin M.R.sv (Iio M.R.sv) :=
          Ioo_mem_nhdsLT (by linarith)
        refine hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hcont hmem ?_
        have hder : ∀ t ∈ Ioo (M.R.sv - δ) M.R.sv, deriv M.R.x t =
            flatOverTiltField ψ₀ M.σv M.D M.R.sv d t (M.R.x t) := by
          intro t ht
          have hd := hxd t ⟨by linarith [ht.1], ht.2⟩
          rw [show flatControl t = 1 from flatStep_of_one_le t (by linarith [ht.1]),
            hF1 t ht.2.le _ (hCpre t ⟨ht.1.le, ht.2.le⟩)] at hd
          exact hd.deriv
        have hten : Filter.Tendsto (fun t ↦ (t, M.R.x t)) (nhdsWithin M.R.sv (Iio M.R.sv))
            (nhds (M.R.sv, M.R.x M.R.sv)) := by
          have h1 : Filter.Tendsto M.R.x (nhdsWithin M.R.sv (Ioo (M.R.sv - δ) M.R.sv))
              (nhds (M.R.x M.R.sv)) :=
            hcont.tendsto
          rw [nhdsWithin_Ioo_eq_nhdsLT (by linarith)] at h1
          exact (Filter.tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds h1
        refine ((hGat hCsv_pos).tendsto.comp hten).congr' ?_
        filter_upwards [hmem] with t ht using (hder t ht).symm
      have hR : HasDerivWithinAt M.y e (Icc M.R.sv (M.R.sv + M.D)) M.R.sv := by
        have := BoussinesqBlowup.Kit.hasDerivWithinAt_left_endpoint
          (v := fun t x ↦ flatOverTiltField ψ₀ M.σv M.D M.R.sv d t x)
          (by linarith : M.R.sv < M.R.sv + M.D) hyc hyd ?_
        · rw [he, ← hy0]; exact this
        · have hcont : ContinuousWithinAt M.y (Icc M.R.sv (M.R.sv + M.D)) M.R.sv :=
            hyc M.R.sv ⟨le_rfl, by linarith⟩
          have h1 : Filter.Tendsto M.y (nhdsWithin M.R.sv (Ioi M.R.sv)) (nhds (M.y M.R.sv)) := by
            have := hcont.tendsto
            rw [nhdsWithin_Icc_eq_nhdsGE (by linarith)] at this
            exact this.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
          have hten : Filter.Tendsto (fun t ↦ (t, M.y t)) (nhdsWithin M.R.sv (Ioi M.R.sv))
              (nhds (M.R.sv, M.y M.R.sv)) :=
            (Filter.tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds h1
          have hC' : 0 < (M.y M.R.sv).C := by rw [hy0]; exact hCsv_pos
          exact (hGat hC').tendsto.comp hten
      have hL' : HasDerivWithinAt M.traj e (Iic M.R.sv) M.R.sv :=
        hL.congr (fun t ht ↦ htraj_pre t ht) htraj_sv
      have hR' : HasDerivWithinAt M.traj e (Icc M.R.sv (M.R.sv + M.D)) M.R.sv := by
        refine hR.congr (fun t ht ↦ ?_) (by rw [htraj_sv, hy0])
        rcases eq_or_lt_of_le ht.1 with h | h
        · rw [← h, htraj_sv, hy0]
        · exact htraj_ot t h ht.2
      have hunion := hL'.union hR'
      have hnhds : Iic M.R.sv ∪ Icc M.R.sv (M.R.sv + M.D) ∈ nhds M.R.sv := by
        rw [Iic_union_Icc_eq_Iic (by linarith)]; exact Iic_mem_nhds (by linarith)
      rw [htraj_sv]
      exact hunion.hasDerivAt hnhds
    · rcases lt_trichotomy s (M.R.sv + M.D) with h1 | h2 | h3
      · have hd := hyd s ⟨hgt, h1⟩
        have hev : M.traj =ᶠ[nhds s] M.y :=
          Filter.eventually_of_mem (Ioo_mem_nhds hgt h1) (fun t ht ↦ htraj_ot t ht.1 ht.2.le)
        rw [htraj_ot s hgt h1.le]
        exact hd.congr_of_eventuallyEq hev
      · subst h2
        set S := M.R.sv + M.D
        set e := flatOverTiltField ψ₀ M.σv M.D M.R.sv d S (M.y S) with he
        have hyS : 0 < (M.y S).C := hCSD
        have hL : HasDerivWithinAt M.y e (Iic S) S := by
          have hdiff : DifferentiableOn ℝ M.y (Ioo M.R.sv S) := fun t ht ↦
            (hyd t ht).differentiableAt.differentiableWithinAt
          have hcont : ContinuousWithinAt M.y (Ioo M.R.sv S) S :=
            (hyc S ⟨by linarith, le_rfl⟩).mono Ioo_subset_Icc_self
          have hmem : Ioo M.R.sv S ∈ nhdsWithin S (Iio S) := Ioo_mem_nhdsLT (by linarith)
          refine hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hcont hmem ?_
          have hten : Filter.Tendsto (fun t ↦ (t, M.y t)) (nhdsWithin S (Iio S))
              (nhds (S, M.y S)) := by
            have h1 : Filter.Tendsto M.y (nhdsWithin S (Ioo M.R.sv S)) (nhds (M.y S)) :=
              hcont.tendsto
            rw [nhdsWithin_Ioo_eq_nhdsLT (by linarith)] at h1
            exact (Filter.tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds h1
          refine ((hGat hyS).tendsto.comp hten).congr' ?_
          filter_upwards [hmem] with t ht using ((hyd t ht).deriv).symm
        have hR : HasDerivWithinAt M.h e (Icc S (S + 1)) S := by
          have hhc' : ContinuousOn M.h (Icc S (S + 1)) := hhc.mono Icc_subset_Ici_self
          have hhd' : ∀ t ∈ Ioo S (S + 1),
              HasDerivAt M.h (flatOverTiltField ψ₀ M.σv M.D M.R.sv d t (M.h t)) t := by
            intro t ht
            have hd := hhd t ht.1
            rwa [hF2 t ht.1.le _ (hhC 1 t ⟨ht.1.le, ht.2.le⟩)] at hd
          have := BoussinesqBlowup.Kit.hasDerivWithinAt_left_endpoint
            (v := fun t x ↦ flatOverTiltField ψ₀ M.σv M.D M.R.sv d t x)
            (by linarith : S < S + 1) hhc' hhd' ?_
          · rw [he, ← hh0]; exact this
          · have hcont : ContinuousWithinAt M.h (Icc S (S + 1)) S := hhc' S ⟨le_rfl, by linarith⟩
            have h1 : Filter.Tendsto M.h (nhdsWithin S (Ioi S)) (nhds (M.h S)) := by
              have := hcont.tendsto
              rw [nhdsWithin_Icc_eq_nhdsGE (by linarith)] at this
              exact this.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
            have hten : Filter.Tendsto (fun t ↦ (t, M.h t)) (nhdsWithin S (Ioi S))
                (nhds (S, M.h S)) :=
              (Filter.tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds h1
            have hC' : 0 < (M.h S).C := by rw [hh0]; exact hyS
            exact (hGat hC').tendsto.comp hten
        have hL' : HasDerivWithinAt M.traj e (Ioc M.R.sv S) S :=
          (hL.mono (fun _ ↦ And.right)).congr (fun t ht ↦ htraj_ot t ht.1 ht.2) htraj_SD
        have hR' : HasDerivWithinAt M.traj e (Icc S (S + 1)) S := by
          refine hR.congr (fun t ht ↦ ?_) (by rw [htraj_SD, hh0])
          rcases eq_or_lt_of_le ht.1 with h | h
          · rw [← h, htraj_SD, hh0]
          · exact htraj_hold t h
        have hunion := hL'.union hR'
        have hnhds : Ioc M.R.sv S ∪ Icc S (S + 1) ∈ nhds S := by
          rw [Ioc_union_Icc_eq_Ioc (by linarith) (by linarith)]
          exact Ioc_mem_nhds (by linarith) (by linarith)
        rw [htraj_SD]
        exact hunion.hasDerivAt hnhds
      · have hd := hhd s h3
        rw [hF2 s h3.le _ (hhC (s - (M.R.sv + M.D)) s ⟨h3.le, by linarith⟩)] at hd
        have hev : M.traj =ᶠ[nhds s] M.h :=
          Filter.eventually_of_mem (Ioi_mem_nhds h3) (fun t ht ↦ htraj_hold t ht)
        rw [htraj_hold s h3]
        exact hd.congr_of_eventuallyEq hev
  have htrajS : ContDiffOn ℝ 2 M.traj (Ioi (M.R.sv - δ)) :=
    flatRealizedControl_C2_dressed_aux_ode
      (G := fun t x ↦ flatOverTiltField ψ₀ M.σv M.D M.R.sv d t x) hGs isOpen_Ioi hderiv hUmem
  have hCS : ContDiffOn ℝ 2 (fun s ↦ (M.traj s).C) (Ioi (M.R.sv - δ)) :=
    (contDiff_apply ℝ (fun _ ↦ ℝ) (0 : Fin 4)).comp_contDiffOn htrajS
  set K : ℝ → ℝ := fun s ↦ ψ₀ * (1 + flatHump M.σv M.D (s - M.R.sv)) / (M.traj s).C - tan ψ₀ with hK
  set Pf : ℝ → ℝ := fun s ↦ Real.arctan (tan ψ₀ + flatStep ((s - M.R.sv) / u0) * K s) / ψ₀ with hPf
  have hform : ∀ s ∈ Ioi (M.R.sv - δ), M.control s = Pf s := by
    intro s hs
    have hCpos := hCall s hs
    have hs1 : 1 ≤ s := by have := hs; simp only [mem_Ioi] at this; linarith
    change flatRealizedControl ψ₀ M.σv M.D M.R.sv (fun τ ↦ (M.traj τ).C) s = Pf s
    unfold flatRealizedControl
    split_ifs with h1 h2
    · rw [show flatControl s = 1 from flatStep_of_one_le s hs1, hPf]
      simp only
      rw [flatStep_of_nonpos ((s - M.R.sv) / u0)
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hu0pos.le),
        zero_mul, add_zero, Real.arctan_tan (by linarith) hpi, div_self hψ.ne']
    · rw [hPf, hK]
      unfold flatOverTiltControl
      congr 2
      unfold flatBeta
      field_simp
      ring
    · push Not at h1 h2
      rw [hPf, hK]
      unfold holdControl
      have hH : flatStep ((s - M.R.sv) / u0) = 1 :=
        flatStep_of_one_le _ (by rw [le_div_iff₀ hu0pos]; linarith)
      have hhump : flatHump M.σv M.D (s - M.R.sv) = 0 := by
        unfold flatHump
        rw [flatStep_of_one_le ((s - M.R.sv - M.D + u0) / u0)
            (by rw [le_div_iff₀ hu0pos]; linarith)]
        ring
      simp only [hH, hhump]
      congr 2
      ring
  have hPfS : ContDiffOn ℝ 2 Pf (Ioi (M.R.sv - δ)) := by
    have hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ ↦ flatStep ((s - M.R.sv) / u0)) :=
      flatStep_contDiff.comp ((contDiff_id.sub contDiff_const).div_const u0)
    have hhump : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun s : ℝ ↦ flatHump M.σv M.D (s - M.R.sv)) := by
      unfold flatHump bProfile
      exact ((contDiff_const.mul (contDiff_id.sub contDiff_const)).mul
        ((contDiff_const.sub ((contDiff_id.sub contDiff_const).div_const M.D)).pow 2)).mul
        (contDiff_const.sub (flatStep_contDiff.comp
          ((((contDiff_id.sub contDiff_const).sub contDiff_const).add
            contDiff_const).div_const u0)))
    have hKS : ContDiffOn ℝ 2 K (Ioi (M.R.sv - δ)) := by
      rw [hK]
      exact (((contDiff_const.mul (contDiff_const.add hhump)).of_le h2top).contDiffOn.div hCS
        (fun s hs ↦ (hCall s hs).ne')).sub contDiffOn_const
    rw [hPf]
    exact (Real.contDiff_arctan.comp_contDiffOn
        (contDiffOn_const.add ((hH.of_le h2top).contDiffOn.mul hKS))).div_const ψ₀
  intro x _
  by_cases hxs : x < M.R.sv
  · have hev : M.control =ᶠ[nhds x] flatStep :=
      Filter.eventually_of_mem (Iio_mem_nhds hxs) (fun s hs ↦ by
        change flatRealizedControl ψ₀ M.σv M.D M.R.sv (fun τ ↦ (M.traj τ).C) s = flatStep s
        unfold flatRealizedControl
        rw [ite_eq_left (le_of_lt hs)]; rfl)
    exact ((flatStep_contDiff.of_le h2top).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
  · push Not at hxs
    have hxI : x ∈ Ioi (M.R.sv - δ) := by change M.R.sv - δ < x; linarith
    have h1 : ContDiffAt ℝ 2 Pf x := hPfS.contDiffAt (isOpen_Ioi.mem_nhds hxI)
    have hev : M.control =ᶠ[nhds x] Pf := Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hxI) hform
    exact (h1.congr_of_eventuallyEq hev).contDiffWithinAt

/-- In the window of a dressed manoeuvre, `C' = Φ + η`, `(Φ + η)' = (1 + ε₁) Φ' + η'`, `C` and `Φ`
stay above their crossing values, and `C(s_v) > 0`. -/
theorem overTilt_stretch_dressed {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (d : Dressing) (hd : d.IsC1)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (M : FlatManoeuvre ψ₀ c₀ Θ₀ w d) {ηd : ℝ → ℝ}
    (hηd : ∀ s ∈ Ioo M.R.sv (M.R.sv + M.D), HasDerivAt (fun τ ↦ d.η τ (M.y τ).C) (ηd s) s) :
    (∀ s ∈ Ioo M.R.sv (M.R.sv + M.D),
      HasDerivAt (fun t ↦ (M.y t).C) ((M.y s).Φ + d.η s (M.y s).C) s) ∧
    (∀ s ∈ Ioo M.R.sv (M.R.sv + M.D), HasDerivAt (fun t ↦ (M.y t).Φ + d.η t (M.y t).C)
      ((1 + d.ε₁ s) * otPhiDot (ψ₀ ^ 2) (tan ψ₀ / ψ₀) M.σv M.D (s - M.R.sv) (M.y s).C
        (otH1 (s - M.R.sv)) (otH2 M.D (s - M.R.sv))
        + ηd s) s) ∧
    (∀ s ∈ Icc M.R.sv (M.R.sv + M.D), (M.R.x M.R.sv).C ≤ (M.y s).C ∧ (M.R.x M.R.sv).Φ ≤ (M.y s).Φ) ∧
    0 < (M.R.x M.R.sv).C := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  have hψ := hIB.ψ₀_pos
  have hψ1 := hIB.ψ₀_le
  have hψ2 : ψ₀ ≤ 1 / 2 := by linarith
  obtain ⟨_, _, _, _, hΦ1, hσpos, hCpos, hCle⟩ :=
    stretch_bound_run_aux ⟨hIB, hΘ₀⟩ d hd heps hΛ hη M.R
  have hmon := flatOverTilt_C_Phi_monotone ψ₀ M.σv M.D M.R.sv hψ hψ2 hσpos.le d heps hΛ hη
    (M.R.x M.R.sv) hCpos hCle hΦ1 M.y M.overTilt
  obtain ⟨_, _, hyd⟩ := M.overTilt
  have hCd : ∀ t ∈ Ioo M.R.sv (M.R.sv + M.D),
      HasDerivAt (fun s ↦ (M.y s).C) ((M.y t).Φ + d.η t (M.y t).C) t :=
    fun t ht ↦ (hasDerivAt_pi.mp (hyd t ht)) 0
  have hΦd : ∀ t ∈ Ioo M.R.sv (M.R.sv + M.D), HasDerivAt (fun s ↦ (M.y s).Φ)
      ((1 + d.ε₁ t) * (flatBeta ψ₀ M.σv M.D (t - M.R.sv) (M.y t).C /
        otDen ψ₀ (flatBeta ψ₀ M.σv M.D (t - M.R.sv) (M.y t).C - 1) (M.y t).C)) t :=
    fun t ht ↦ (hasDerivAt_pi.mp (hyd t ht)) 1
  refine ⟨hCd, ?_, hmon, hCpos⟩
  intro s hs
  have h := (hΦd s hs).add (hηd s hs)
  refine h.congr_deriv ?_
  rw [otDen_flat, flatBeta_eq_otBeta]
  rfl

/-- Dressed W5 from a bound in the window: if `|otPDDP| ≤ 15.5` inside the window and `D ≥ 1/5`, the
control's second derivative is at most `15.5` in absolute value on `[0, s_v + D]`. -/
theorem W5P_of_pdd_bound {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w)
    (d : Dressing) (hd : d.IsC1)
    (heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (M : FlatManoeuvre ψ₀ c₀ Θ₀ w d) (hD : u0 ≤ M.D) {ηd : ℝ → ℝ}
    (hηd : ∀ s ∈ Ioo M.R.sv (M.R.sv + M.D), HasDerivAt (fun τ ↦ d.η τ (M.y τ).C) (ηd s) s)
    (hbd : ∀ s ∈ Ioo M.R.sv (M.R.sv + M.D),
      |otPDDP (ψ₀ ^ 2) (tan ψ₀ / ψ₀) M.σv M.D (s - M.R.sv) (M.y s).C (M.y s).Φ (d.η s (M.y s).C)
          (d.ε₁ s) (ηd s)
        (otH1 (s - M.R.sv)) (otH1d (s - M.R.sv)) (otH1dd (s - M.R.sv))
        (otH2 M.D (s - M.R.sv)) (otH2d M.D (s - M.R.sv)) (otH2dd M.D (s - M.R.sv))| ≤ 15.5) :
    ∀ s ∈ Icc 0 (M.R.sv + M.D), |iteratedDerivWithin 2 M.control (Ici 0) s| ≤ 15.5 := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  have hψ := hIB.ψ₀_pos
  obtain ⟨hCd, hC1d, hmon, hCpos⟩ := overTilt_stretch_dressed ⟨hIB, hΘ₀⟩ d hd heps hΛ hη M hηd
  have hCpos' : ∀ v ∈ Ioo M.R.sv (M.R.sv + M.D), 0 < (M.y v).C := fun v hv ↦
    lt_of_lt_of_le hCpos (hmon v (Ioo_subset_Icc_self hv)).1
  have hsmooth := flatRealizedControl_C2_dressed ⟨hIB, hΘ₀⟩ d hd heps hΛ hη M hD
  have hF2c : ContinuousOn (iteratedDerivWithin 2 M.control (Ici 0)) (Ici 0) :=
    hsmooth.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ici 0)
  have hint : ∀ s : ℝ, 0 < s → iteratedDerivWithin 2 M.control (Ici 0) s =
      iteratedDeriv 2 M.control s := by
    intro s hs0
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      (hsmooth.contDiffAt (Ici_mem_nhds hs0)) (mem_Ici.2 hs0.le)
  have hpre : ∀ s ∈ Ioo 0 M.R.sv, |iteratedDerivWithin 2 M.control (Ici 0) s| ≤ 15.5 := by
    intro s hs
    rw [hint s hs.1, ((control_eventuallyEq M).1 s hs.2).iteratedDeriv_eq 2]
    exact (BoussinesqBlowup.Lit.flatStep_rampCost s).trans (by norm_num)
  have hot : ∀ s ∈ Ioo M.R.sv (M.R.sv + M.D),
      |iteratedDerivWithin 2 M.control (Ici 0) s| ≤ 15.5 := by
    intro s hs
    have hs0 : 0 < s := lt_trans M.R.sv_pos hs.1
    rw [hint s hs0, ((control_eventuallyEq M).2 s hs).iteratedDeriv_eq 2,
      flatOverTiltControl_iteratedDeriv_two_gen (σv := M.σv) (D := M.D) hψ hCd hC1d hCpos' hs]
    exact hbd s hs
  intro s hs
  have hSc :
      IsClosed (Icc 0 (M.R.sv + M.D) ∩
        (fun s ↦ |iteratedDerivWithin 2 M.control (Ici 0) s|) ⁻¹' Iic (15.5 : ℝ)) :=
    (continuous_abs.comp_continuousOn (hF2c.mono Icc_subset_Ici_self)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hsub : Ioo 0 M.R.sv ∪ Ioo M.R.sv (M.R.sv + M.D) ⊆
      Icc 0 (M.R.sv + M.D) ∩ (fun s ↦ |iteratedDerivWithin 2 M.control (Ici 0) s|) ⁻¹' Iic
        (15.5 : ℝ) := by
    rintro t (ht | ht)
    · exact ⟨⟨ht.1.le, by linarith [ht.2, M.D_pos]⟩, hpre t ht⟩
    · exact ⟨⟨by linarith [ht.1, M.R.sv_pos], ht.2.le⟩, hot t ht⟩
  have hclo : Icc 0 (M.R.sv + M.D) ⊆ closure (Ioo 0 M.R.sv ∪ Ioo M.R.sv (M.R.sv + M.D)) := by
    rw [closure_union, closure_Ioo M.R.sv_pos.ne,
        closure_Ioo (by linarith [M.D_pos] : M.R.sv ≠ M.R.sv + M.D)]
    intro t ht
    rcases le_total t M.R.sv with h | h
    · exact Or.inl ⟨ht.1, h⟩
    · exact Or.inr ⟨h, ht.2⟩
  exact ((closure_minimal hsub hSc) (hclo hs)).2

/-- `C'' = (1 + ε₁) Φ' + η'` as a formula. -/
@[expose] def w5pC2E : Expr :=
  Expr.add (Expr.mul (Expr.add (Expr.const 1) (Expr.var 11)) w5PhiDotE) (Expr.var 14)
/-- `C' = Φ + η` as a formula. -/
@[expose] def w5pC1E : Expr := Expr.add (Expr.var 1) (Expr.var 10)
/-- The `u`-derivative of the hump term as a formula in the dressed W5 variables. -/
@[expose] def w5pHumpUE : Expr :=
  Expr.sub (Expr.mul (Expr.mul (Expr.var 5) w5BrE) (Expr.sub (Expr.const 1) (Expr.var 9)))
    (Expr.mul (Expr.mul (Expr.mul (Expr.var 5) (Expr.var 7))
      (Expr.sqr (Expr.sub (Expr.const 1) (Expr.div (Expr.var 7) (Expr.var 6))))) (Expr.var 16))
/-- The second `u`-derivative of the hump term in the dressed W5 variables. -/
@[expose] def w5pHumpUUE : Expr :=
  Expr.sub
    (Expr.sub
      (Expr.mul (Expr.mul (Expr.var 5)
        (Expr.div
          (Expr.sub (Expr.mul (Expr.const 6) (Expr.div (Expr.var 7) (Expr.var 6))) (Expr.const 4))
          (Expr.var 6)))
        (Expr.sub (Expr.const 1) (Expr.var 9)))
      (Expr.mul (Expr.mul (Expr.mul (Expr.const 2) (Expr.var 5)) w5BrE) (Expr.var 16)))
    (Expr.mul (Expr.mul (Expr.mul (Expr.var 5) (Expr.var 7))
      (Expr.sqr (Expr.sub (Expr.const 1) (Expr.div (Expr.var 7) (Expr.var 6))))) (Expr.var 18))
/-- `otBetaU` in the dressed W5 variables. -/
@[expose] def w5pBetaUE : Expr :=
  Expr.add (Expr.add (Expr.neg (Expr.mul (Expr.mul (Expr.var 0) (Expr.var 4)) (Expr.var 15)))
    (Expr.mul w5pHumpUE (Expr.var 8)))
    (Expr.mul (Expr.add (Expr.const 1) otBtE) (Expr.var 15))
/-- `otBetaUU` in the dressed W5 variables. -/
@[expose] def w5pBetaUUE : Expr :=
  Expr.add
    (Expr.add (Expr.add (Expr.neg (Expr.mul (Expr.mul (Expr.var 0) (Expr.var 4)) (Expr.var 17)))
      (Expr.mul w5pHumpUUE (Expr.var 8)))
      (Expr.mul (Expr.mul (Expr.const 2) w5pHumpUE) (Expr.var 15)))
    (Expr.mul (Expr.add (Expr.const 1) otBtE) (Expr.var 17))
/-- `otBetaUC` in the dressed W5 variables. -/
@[expose] def w5pBetaUCE : Expr := Expr.neg (Expr.mul (Expr.var 4) (Expr.var 15))
/-- The time derivative of `β` along a dressed trajectory, as a formula. -/
@[expose] def w5pB1E : Expr := Expr.add w5pBetaUE (Expr.mul w5BetaCE w5pC1E)
/-- The time derivative of `β / C` along a dressed trajectory, as a formula. -/
@[expose] def w5pG1E : Expr :=
  Expr.sub (Expr.div w5pB1E (Expr.var 0))
    (Expr.div (Expr.mul otBetaE w5pC1E) (Expr.sqr (Expr.var 0)))
/-- The second time derivative of `β / C` along a dressed trajectory, as a formula. -/
@[expose] def w5pG2E : Expr :=
  Expr.add
    (Expr.sub
      (Expr.sub
        (Expr.div
          (Expr.add (Expr.add w5pBetaUUE (Expr.mul (Expr.mul (Expr.const 2) w5pBetaUCE) w5pC1E))
            (Expr.mul w5BetaCE w5pC2E)) (Expr.var 0))
        (Expr.div (Expr.mul (Expr.mul (Expr.const 2) w5pB1E) w5pC1E) (Expr.sqr (Expr.var 0))))
      (Expr.div (Expr.mul otBetaE w5pC2E) (Expr.sqr (Expr.var 0))))
    (Expr.div (Expr.mul (Expr.mul (Expr.const 2) otBetaE) (Expr.sqr w5pC1E))
      (Expr.mul (Expr.sqr (Expr.var 0)) (Expr.var 0)))
/-- `otPDDP`, the dressed second derivative of the window control, as a formula. -/
@[expose] def otPDDPE : Expr :=
  Expr.sub (Expr.div w5pG2E (Expr.add (Expr.const 1) (Expr.mul (Expr.var 3) (Expr.sqr w5GE))))
    (Expr.div (Expr.mul (Expr.mul (Expr.mul (Expr.const 2) (Expr.var 3)) w5GE) (Expr.sqr w5pG1E))
      (Expr.sqr (Expr.add (Expr.const 1) (Expr.mul (Expr.var 3) (Expr.sqr w5GE)))))

/-- The symmetric interval `[-q, q]`, rounded outward. -/
@[expose]
def symBox (q : ℚ) : FixedInterval := ⟨(FixedInterval.const (-q)).lo, (FixedInterval.const q).hi⟩

/-- The field for the dressed W5 reading, with the twelve dressed W5 auxiliaries. -/
abbrev otFieldW5P (tab : List HCell) (εbar ηbar ηdbar : ℚ) : FieldData :=
  ⟨3, 4, 12, otRhs3, auxiliaries tab εbar ηbar ηdbar⟩
where
  /-- The dressed W5 auxiliaries over a time interval: `u`, the two edges, the boxes
  `[-ηbar, ηbar]`, `[-εbar, εbar]` (three times) and `[-ηdbar, ηdbar]` for the perturbations
  and `η'`, and the edges' first and second derivatives.
  Only parameter arrays of size four are accepted. The unused second components are
  value-format placeholders; they do not represent the actual time derivatives. -/
  auxiliaries (tab : List HCell) (εbar ηbar ηdbar : ℚ) (U : FixedInterval)
      (P : Array FixedInterval) :
      Option (Array (FixedInterval × FixedInterval)) :=
    if P.size = 4 then
      let D := P.getD 3 ⟨0, 0⟩
      let z : FixedInterval := ⟨0, 0⟩
      let five : FixedInterval := FixedInterval.const 5
      let tf : FixedInterval := FixedInterval.const 25
      let Y1 := FixedInterval.mul five U
      let Y2 := FixedInterval.add (FixedInterval.mul five (FixedInterval.sub U D))
           (FixedInterval.const 1)
      some #[(U, z), (tabH tab 0 Y1, z), (tabH tab 0 Y2, z),
             (symBox ηbar, z), (symBox εbar, z), (symBox εbar, z), (symBox εbar, z),
               (symBox ηdbar, z),
             (FixedInterval.mul five (tabH tab 1 Y1), z),
             (FixedInterval.mul five (tabH tab 1 Y2), z),
             (FixedInterval.mul tf (tabH tab 2 Y1), z), (FixedInterval.mul tf (tabH tab 2 Y2), z)]
    else none

/-- Clamps `x` to `[-q, q]`. -/
def clampR (q x : ℝ) : ℝ := max (-q) (min q x)

/-- The real dressed W5 auxiliaries along a trajectory, with each perturbation clamped to its bound.
-/
private def otAuxW5PR (εbar ηbar ηdbar : ℚ) (d : Dressing) (y : ℝ → St) (sv : ℝ) (ηd : ℝ → ℝ)
    (u D : ℝ) (k : ℕ) : ℝ :=
  [u, otH1 u, otH2 D u, clampR ηbar (d.η (sv + u) (y (sv + u)).C), clampR εbar (d.ε₁ (sv + u)),
    clampR εbar (d.ε₂ (sv + u)),
    clampR εbar (d.ε₃ (sv + u)), clampR ηdbar (ηd (sv + u)), otH1d u, otH2d D u, otH1dd u,
      otH2dd D u].getD k 0

/-- A clamped number lies in the symmetric box. -/
private theorem otAuxW5P_sound_aux {x : ℝ} {q : ℚ} (hq : 0 ≤ q) :
    FixedInterval.mem (clampR q x) (symBox q) := by
  have h1 := FixedInterval.mem_const (-q)
  have h2 := FixedInterval.mem_const q
  have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hlo : -(q : ℝ) ≤ clampR q x := le_max_left _ _
  have hhi : clampR q x ≤ (q : ℝ) := max_le (by linarith) (min_le_left _ _)
  push_cast at h1
  refine ⟨?_, ?_⟩
  · change ((FixedInterval.const (-q)).lo : ℝ) ≤ clampR (q : ℝ) x * 2 ^ 60
    exact h1.1.trans (by nlinarith [hlo, show (0 : ℝ) < 2 ^ 60 by positivity])
  · change clampR (q : ℝ) x * 2 ^ 60 ≤ ((FixedInterval.const q).hi : ℝ)
    exact le_trans (by nlinarith [hhi, show (0 : ℝ) < 2 ^ 60 by positivity]) h2.2
/-- Soundness of `otFieldW5P.auxiliaries` for a sound table, nonnegative bounds and `D` in the
box. -/
private theorem otAuxW5P_sound (tab : List HCell) (hs : TableSound tab) (εbar ηbar ηdbar : ℚ)
    (h0 : 0 ≤ εbar ∧ 0 ≤ ηbar ∧ 0 ≤ ηdbar)
    (d : Dressing) (y : ℝ → St) (sv : ℝ) (ηd : ℝ → ℝ) (D : ℝ)
    (P : Array FixedInterval) (hP : FixedInterval.mem D (P.getD 3 ⟨0, 0⟩)) (U : FixedInterval)
    (arr : Array (FixedInterval × FixedInterval))
    (harr : otFieldW5P.auxiliaries tab εbar ηbar ηdbar U P = some arr) (u : ℝ)
    (hu : FixedInterval.mem u U) (k : ℕ)
    (hk : k < 12) :
    FixedInterval.mem (otAuxW5PR εbar ηbar ηdbar d y sv ηd u D k)
      (arr.getD k (⟨0, 0⟩, ⟨0, 0⟩)).1 := by
  obtain ⟨hε0, hη0, hηd0⟩ := h0
  have h5 : FixedInterval.mem (5 : ℝ) (FixedInterval.const 5) := by
    have h := FixedInterval.mem_const 5
    push_cast at h
    exact h
  have h25 : FixedInterval.mem (25 : ℝ) (FixedInterval.const 25) := by
    have h := FixedInterval.mem_const 25
    push_cast at h
    exact h
  have h1c : FixedInterval.mem (1 : ℝ) (FixedInterval.const 1) := by
    have h := FixedInterval.mem_const 1
    push_cast at h
    exact h
  have hY1 : FixedInterval.mem (5 * u) (FixedInterval.mul (FixedInterval.const 5) U) :=
    FixedInterval.mem_mul h5 hu
  have hY2 : FixedInterval.mem (5 * (u - D) + 1)
      (FixedInterval.add (FixedInterval.mul (FixedInterval.const 5)
        (FixedInterval.sub U (P.getD 3 ⟨0, 0⟩))) (FixedInterval.const 1)) :=
    FixedInterval.mem_add (FixedInterval.mem_mul h5 (FixedInterval.mem_sub hu hP)) h1c
  obtain ⟨a1, b1, c1⟩ := tabH_sound' tab hs hY1
  obtain ⟨a2, b2, c2⟩ := tabH_sound' tab hs hY2
  have hsq : ∀ x : ℝ, x / u0 ^ 2 = 25 * x := fun x ↦ by
    rw [div_eq_iff (by unfold u0; norm_num)]
    unfold u0
    ring
  have e1 : otH1 u = flatStep (5 * u) := by unfold otH1; rw [(u0_div u D).1]
  have e2 : otH2 D u = flatStep (5 * (u - D) + 1) := by unfold otH2; rw [(u0_div u D).2]
  have e3 : otH1d u = 5 * deriv flatStep (5 * u) := by
    unfold otH1d; rw [(u0_div u D).1, (u0_div (deriv flatStep (5 * u)) D).1]
  have e4 : otH2d D u = 5 * deriv flatStep (5 * (u - D) + 1) := by
    unfold otH2d; rw [(u0_div u D).2, (u0_div (deriv flatStep (5 * (u - D) + 1)) D).1]
  have e5 : otH1dd u = 25 * iteratedDeriv 2 flatStep (5 * u) := by
    unfold otH1dd; rw [(u0_div u D).1, hsq]
  have e6 : otH2dd D u = 25 * iteratedDeriv 2 flatStep (5 * (u - D) + 1) := by
    unfold otH2dd; rw [(u0_div u D).2, hsq]
  unfold otFieldW5P.auxiliaries at harr
  split_ifs at harr with hsz
  dsimp only at harr
  obtain rfl := Option.some.inj harr
  interval_cases k
  · exact hu
  · change FixedInterval.mem (otH1 u) _
    rw [e1]; exact a1
  · change FixedInterval.mem (otH2 D u) _
    rw [e2]; exact a2
  · exact otAuxW5P_sound_aux hη0
  · exact otAuxW5P_sound_aux hε0
  · exact otAuxW5P_sound_aux hε0
  · exact otAuxW5P_sound_aux hε0
  · exact otAuxW5P_sound_aux hηd0
  · change FixedInterval.mem (otH1d u) _
    rw [e3]; exact FixedInterval.mem_mul h5 b1
  · change FixedInterval.mem (otH2d D u) _
    rw [e4]; exact FixedInterval.mem_mul h5 b2
  · change FixedInterval.mem (otH1dd u) _
    rw [e5]; exact FixedInterval.mem_mul h25 c1
  · change FixedInterval.mem (otH2dd D u) _
    rw [e6]; exact FixedInterval.mem_mul h25 c2

/-- The value-only meaning of `otFieldW5P` along a given dressed trajectory. -/
def otValSemW5P (tab : List HCell) (hs : TableSound tab) (εbar ηbar ηdbar : ℚ)
    (h0 : 0 ≤ εbar ∧ 0 ≤ ηbar ∧ 0 ≤ ηdbar)
    (d : Dressing) (y : ℝ → St) (sv : ℝ) (ηd : ℝ → ℝ) :
      FieldValSem (otFieldW5P tab εbar ηbar ηdbar) where
  pOK p := 0 < p 0 ∧ p 0 ≤ 1 / 10000 ∧ 0 < p 3
  auxR u p k := otAuxW5PR εbar ηbar ηdbar d y sv ηd u (p 3) k.val
  aux_sound p P _ hP U arr harr u hu k :=
    otAuxW5P_sound tab hs εbar ηbar ηdbar h0 d y sv ηd (p 3) P (hP 3) U arr harr u hu k.val k.isLt

/-- `otPDDPE` evaluates to `otPDDP` with the clamped perturbations. -/
theorem evalR_otPDDPE (tab : List HCell) (hs : TableSound tab) (εbar ηbar ηdbar : ℚ)
    (h0 : 0 ≤ εbar ∧ 0 ≤ ηbar ∧ 0 ≤ ηdbar)
    (d : Dressing) (y : ℝ → St) (sv : ℝ) (ηd : ℝ → ℝ) (u : ℝ) (x : Fin 3 → ℝ) (p : Fin 4 → ℝ) :
    evalR otPDDPE ((otValSemW5P tab hs εbar ηbar ηdbar h0 d y sv ηd).env u x p) =
      otPDDP (p 0) (p 1) (p 2) (p 3) u (x 0) (x 1) (clampR ηbar (d.η (sv + u) (y (sv + u)).C))
        (clampR εbar (d.ε₁ (sv + u)))
        (clampR ηdbar (ηd (sv + u))) (otH1 u) (otH1d u) (otH1dd u) (otH2 (p 3) u) (otH2d (p 3) u)
          (otH2dd (p 3) u) := by
  have hgen : ∀ ρ : ℕ → ℝ, evalR otPDDPE ρ =
      otPDDP (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 0) (ρ 1) (ρ 10) (ρ 11) (ρ 14)
      (ρ 8) (ρ 15) (ρ 17) (ρ 9) (ρ 16) (ρ 18) := by
    intro ρ
    simp [otPDDPE, w5pG2E, w5pG1E, w5GE, w5pB1E, w5pC1E, w5pC2E, w5PhiDotE, w5pBetaUE, w5pBetaUUE,
        w5BetaCE, w5pBetaUCE,
      otBtE, w5pHumpUE, w5pHumpUUE, w5BrE, otBetaE, otDenE, evalR, otPDDP, otPDDg, otG1, otG2g,
        otBetaU, otBetaUU, otBetaC,
      otBetaUC, otHump, otHumpU, otHumpUU, otBeta, otPhiDot, otDenNF]
    ring
  rw [hgen]
  rfl

/-- Clamping does nothing to a number within its bound. -/
private theorem W5P_of_cert_aux {x : ℝ} {q : ℚ} (h : |x| ≤ (q : ℝ)) : clampR q x = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold clampR
  rw [min_eq_right h2, max_eq_right h1]
/-- Dressed W5 from a tube: for a dressed manoeuvre with perturbations within `εbar`, `ηbar`,
`ηdbar`, if the trajectory stays in a tube covering `[0, D]` and the slab readings of `otPDDPE` lie
in `[-15.5, 15.5]`, then the control's second derivative is at most `15.5` in absolute value on
`[0, s_v + D]`. -/
theorem W5P_of_cert (tab : List HCell) (hs : TableSound tab) (εbar ηbar ηdbar : ℚ)
    (pcs : List PieceCert) (P : Array FixedInterval) (b vhi vlo : ℤ)
    {ψ₀ c₀ Θ₀ w : ℝ} (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (d : Dressing) (hd : d.IsC1)
    (hε : ∀ s, |d.ε₁ s| ≤ (εbar : ℝ) ∧ |d.ε₂ s| ≤ (εbar : ℝ) ∧ |d.ε₃ s| ≤ (εbar : ℝ))
    (hεb : (εbar : ℝ) ≤ 0.0015)
    (hΛ : ∀ s, |d.Λ s| ≤ 0.00032) (hη : ∀ s, |d.ηadd s| ≤ 0.002)
    (M : FlatManoeuvre ψ₀ c₀ Θ₀ w d) (hD : u0 ≤ M.D) {ηd : ℝ → ℝ}
    (hηd : ∀ s ∈ Ioo M.R.sv (M.R.sv + M.D), HasDerivAt (fun τ ↦ d.η τ (M.y τ).C) (ηd s) s)
    (hηb : ∀ s ∈ Ioo M.R.sv (M.R.sv + M.D), |d.η s (M.y s).C| ≤ (ηbar : ℝ))
    (hηdb : ∀ s ∈ Ioo M.R.sv (M.R.sv + M.D), |ηd s| ≤ (ηdbar : ℝ))
    (hP : ∀ k : Fin 4, FixedInterval.mem (otParams ψ₀ M.σv M.D k) (P.getD k ⟨0, 0⟩))
    (hcov : covers pcs 0 b = true) (hb : M.D * 2 ^ 60 ≤ (b : ℝ))
    (htube : ∀ u ∈ Icc 0 M.D, ∀ k : Fin 3, tubeLo pcs k u ≤ yB M.y M.R.sv k u ∧
      yB M.y M.R.sv k u ≤ tubeHi pcs k u)
    (hvhi : slabSupExpr (otFieldW5P tab εbar ηbar ηdbar) P pcs otPDDPE 0 b = some vhi)
    (hvlo : slabInfExpr (otFieldW5P tab εbar ηbar ηdbar) P pcs otPDDPE 0 b = some vlo)
    (hhi : vhi ≤ (FixedInterval.const 15.5).lo) (hlo : (FixedInterval.const (-15.5)).hi ≤ vlo) :
    ∀ s ∈ Icc 0 (M.R.sv + M.D), |iteratedDerivWithin 2 M.control (Ici 0) s| ≤ 15.5 := by
  obtain ⟨hIB, hΘ₀⟩ := hbox
  have hψ := hIB.ψ₀_pos
  have hψ1 := hIB.ψ₀_le
  have h2pos : (0 : ℝ) < 2 ^ 60 := by positivity
  have hψsq : ψ₀ ^ 2 ≤ 1 / 10000 :=
    calc ψ₀ ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hψ.le hψ1 2
      _ = 1 / 10000 := by norm_num
  have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 := fun s ↦
    ⟨(hε s).1.trans hεb, (hε s).2.1.trans hεb, (hε s).2.2.trans hεb⟩
  have hmid : M.R.sv + M.D / 2 ∈ Ioo M.R.sv (M.R.sv + M.D) :=
    ⟨by linarith [M.D_pos], by linarith [M.D_pos]⟩
  have h0 : 0 ≤ εbar ∧ 0 ≤ ηbar ∧ 0 ≤ ηdbar := by
    refine ⟨?_, ?_, ?_⟩
    · have := (abs_nonneg _).trans (hε 0).1; exact_mod_cast this
    · have := (abs_nonneg _).trans (hηb _ hmid); exact_mod_cast this
    · have := (abs_nonneg _).trans (hηdb _ hmid); exact_mod_cast this
  have hpOK : (otValSemW5P tab hs εbar ηbar ηdbar h0 d M.y M.R.sv ηd).pOK
      (otParams ψ₀ M.σv M.D) := by
    change 0 < ψ₀ ^ 2 ∧ ψ₀ ^ 2 ≤ 1 / 10000 ∧ 0 < M.D
    exact ⟨by positivity, hψsq, M.D_pos⟩
  have hc1 := FixedInterval.mem_const 15.5
  have hc2 := FixedInterval.mem_const (-15.5)
  have hq1 : ((15.5 : ℚ) : ℝ) = (15.5 : ℝ) := by norm_num
  have hq2 : ((-15.5 : ℚ) : ℝ) = (-15.5 : ℝ) := by norm_num
  rw [hq1] at hc1
  rw [hq2] at hc2
  refine W5P_of_pdd_bound ⟨hIB, hΘ₀⟩ d hd heps hΛ hη M hD hηd (fun s hsI ↦ ?_)
  have hu0 : 0 < s - M.R.sv := by linarith [hsI.1]
  have huD : s - M.R.sv < M.D := by linarith [hsI.2]
  have hmemu : FixedInterval.mem (s - M.R.sv) ⟨0, b⟩ := by
    refine ⟨?_, ?_⟩
    · push_cast; exact mul_nonneg hu0.le h2pos.le
    · exact le_trans (mul_le_mul_of_nonneg_right huD.le h2pos.le) hb
  have hx := htube (s - M.R.sv) ⟨hu0.le, huD.le⟩
  obtain ⟨hsup, hinf⟩ := slabSupInfExpr_sound_val (otFieldW5P tab εbar ηbar ηdbar)
    (otValSemW5P tab hs εbar ηbar ηdbar h0 d M.y M.R.sv ηd) P pcs otPDDPE 0 b hcov
    (otParams ψ₀ M.σv M.D) hpOK hP (s - M.R.sv) hmemu (fun k ↦ yB M.y M.R.sv k (s - M.R.sv)) hx
  have hhiR := hsup vhi hvhi
  have hloR := hinf vlo hvlo
  rw [evalR_otPDDPE] at hhiR hloR
  have es : M.R.sv + (s - M.R.sv) = s := by ring
  have ec1 : clampR ηbar (d.η (M.R.sv + (s - M.R.sv)) (M.y (M.R.sv + (s - M.R.sv))).C) =
      d.η s (M.y s).C := by
    rw [es]; exact W5P_of_cert_aux (hηb s hsI)
  have ec2 : clampR εbar (d.ε₁ (M.R.sv + (s - M.R.sv))) = d.ε₁ s := by
    rw [es]; exact W5P_of_cert_aux (hε s).1
  have ec3 : clampR ηdbar (ηd (M.R.sv + (s - M.R.sv))) = ηd s := by
    rw [es]; exact W5P_of_cert_aux (hηdb s hsI)
  rw [ec1, ec2, ec3] at hhiR hloR
  change otPDDP (ψ₀ ^ 2) (tan ψ₀ / ψ₀) M.σv M.D (s - M.R.sv) (M.y (M.R.sv + (s - M.R.sv))).C
      (M.y (M.R.sv + (s - M.R.sv))).Φ (d.η s (M.y s).C) (d.ε₁ s) (ηd s) (otH1 (s - M.R.sv))
        (otH1d (s - M.R.sv)) (otH1dd (s - M.R.sv))
      (otH2 M.D (s - M.R.sv)) (otH2d M.D (s - M.R.sv)) (otH2dd M.D (s - M.R.sv)) ≤
        (vhi : ℝ) / 2 ^ 60 at hhiR
  change (vlo : ℝ) / 2 ^ 60 ≤
      otPDDP (ψ₀ ^ 2) (tan ψ₀ / ψ₀) M.σv M.D (s - M.R.sv) (M.y (M.R.sv + (s - M.R.sv))).C
      (M.y (M.R.sv + (s - M.R.sv))).Φ (d.η s (M.y s).C) (d.ε₁ s) (ηd s) (otH1 (s - M.R.sv))
        (otH1d (s - M.R.sv)) (otH1dd (s - M.R.sv))
      (otH2 M.D (s - M.R.sv)) (otH2d M.D (s - M.R.sv)) (otH2dd M.D (s - M.R.sv)) at hloR
  rw [es] at hhiR hloR
  have hhi' : (vhi : ℝ) / 2 ^ 60 ≤ 15.5 := by
    rw [div_le_iff₀ h2pos]
    exact le_trans (by exact_mod_cast hhi) hc1.1
  have hlo' : (-15.5 : ℝ) ≤ (vlo : ℝ) / 2 ^ 60 := by
    rw [le_div_iff₀ h2pos]
    exact le_trans hc2.2 (by exact_mod_cast hlo)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

end BoussinesqBlowup.Num
