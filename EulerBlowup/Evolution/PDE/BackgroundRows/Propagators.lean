/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.TowerEstimates.PDE
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import EulerBlowup.Evolution.PDE.Interface
import CAS.CEGA
import PDE.FDeriv.PartialDeriv.Dilation

/-!
# Rows 2 and 3 and the derivative bounds of the base layer

We prove rows 2 and 3, the bounds on the deformation, the stretch and the amplitude propagator of a
layer (`row2_deform_stretch_ring`, `row3_propagator_ring`), and from them the recipe hypotheses
`RecipeHyp` of a layer on its era (`recipeHyp_on_era`) and the phase lemma constant (`c43R_spec`).
We also name the thresholds and constants of the node cross and node normal bounds (`NcrNthrRingOf`,
`NnrNthrRingOf`), and give derivative bounds for the background swirl
(`backgroundRowsRing_above_s_unq_3_aux_GamBar`) and for the velocity and vorticity of a smooth
stream function supported in the core (`backgroundRowsRing_above_s_unq_3_aux_stream`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open PDE

section Constants
variable (g : RingGeom) (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (Pr : Layer.Profiles) (β Cg : ℝ)
  (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀)

/-- Frequency threshold of the node cross bound `Layer.vLayer_nodeCross_ring`. -/
@[expose] def NcrNthrRingOf : ℝ :=
  Classical.choose (Layer.vLayer_nodeCross_ring g K hK Pr β (max Cg 0) (le_max_right Cg 0) χ₀ hχ)

/-- Constant of the node cross bound `Layer.vLayer_nodeCross_ring`. -/
@[expose] def NcrCRingOf : ℝ :=
  Classical.choose (Classical.choose_spec
      (Layer.vLayer_nodeCross_ring g K hK Pr β (max Cg 0) (le_max_right Cg 0) χ₀ hχ))

/-- Frequency threshold of the node normal row `Layer.vLayer_nodeNormalRow_ring`. -/
@[expose] def NnrNthrRingOf : ℝ :=
  Classical.choose (Layer.vLayer_nodeNormalRow_ring g K hK Pr β (max Cg 0)
    (le_max_right Cg 0) χ₀ hχ)

/-- Constant of the node normal row `Layer.vLayer_nodeNormalRow_ring`. -/
@[expose] def NnrCRingOf : ℝ :=
  Classical.choose (Classical.choose_spec
      (Layer.vLayer_nodeNormalRow_ring g K hK Pr β (max Cg 0) (le_max_right Cg 0) χ₀ hχ))

end Constants

/-- Row 2, deformation and stretch: with `H2m`, the kinematic propagator of a recipe is at most `γ*`
and its normalised wave vector stays in `[2^(-1/2), 6.5/ψ₀]`. -/
theorem row2_deform_stretch_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (m : ℕ) (hm : 1 ≤ m)
    (s : ℝ) (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s)) (hK : T.IsKinOnRing m s R)
    (hH2 : T.pl.H2m m s)
    (hN : 0 < T.pl.N m) :
    (∀ s' ∈ Icc (T.pl.tIn m) s, ∀ u ∈ Icc (T.pl.tIn m) s, ‖R.Phi u s'‖ ≤ (T.pl.P m).gammaStar) ∧
      ∀ u ∈ Icc (T.pl.tIn m) s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN u‖ ∧
      ‖R.xiN u‖ ≤ 6.5 / (T.pl.P m).psi0 := by
  have hm0 : m ≠ 0 := by omega
  have hxiN : ∀ u ∈ Icc (T.pl.tIn m) s, R.xiN u = T.pl.xiN m u := by
    intro u hu
    have hX : R.X u = T.pl.X m u := funext (hK.X_eq u hu)
    have h := Layer.fderiv_poly_eval_zero_e (R.Xt u)
    have h0 : R.xiN u 0 = pd 0 (T.pl.X m u) 0 := by rw [← hX]; exact h.1.symm
    have h1 : R.xiN u 1 = pd 1 (T.pl.X m u) 0 := by rw [← hX]; exact h.2.symm
    rw [Tower.TowerData.xiN, ite_eq_right hm0]
    ext i
    fin_cases i
    · simpa [e] using h0
    · simpa [e] using h1
  have hnorm : ∀ u ∈ Icc (T.pl.tIn m) s, ‖T.pl.xi m u‖ = T.pl.N m * ‖R.xiN u‖ := by
    intro u hu
    rw [Tower.TowerData.xi, norm_smul, Real.norm_of_nonneg hN.le, hxiN u hu]
  refine ⟨fun s' hs' u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [hK.Phi_eq s' hs' u hu]
    exact hH2.1 s' hs' u hu
  · obtain ⟨h1, h2⟩ := hH2.2 u hu
    rw [hnorm u hu] at h1 h2
    constructor
    · rw [mul_comm] at h1
      exact le_of_mul_le_mul_left h1 hN
    · have h3 : T.pl.N m * ‖R.xiN u‖ ≤ T.pl.N m * (6.5 / (T.pl.P m).psi0) := by
        calc _ ≤ 6.5 * T.pl.N m / T.pl.psi0 m := h2
          _ = _ := by simp only [Tower.TowerData.psi0]; ring
      exact le_of_mul_le_mul_left h3 hN

/-- Row 3, the amplitude propagator: the planar bound `‖R̂(u, s')‖ growth(s') ≤ C growth(u)` passes
to the recipe with the factor `e^(2·10⁻⁷)`. -/
theorem row3_propagator_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (m : ℕ)
    (s C ε : ℝ) (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s)) (hK : T.IsKinOnRing m s R)
    (hd : Layer.DressHyp R ε)
    (hpl : ∀ s' ∈ Icc (T.pl.tIn m) s, ∀ u ∈ Icc (T.pl.tIn m) s, s' ≤ u →
      ‖T.pl.Rhat m u s'‖ * T.pl.growth m s' ≤ C * T.pl.growth m u) :
    ∀ s' ∈ Icc (T.pl.tIn m) s, ∀ u ∈ Icc (T.pl.tIn m) s, s' ≤ u →
      ‖R.Rhat u s'‖ * R.growth s' ≤ C * Real.exp (2e-7) * R.growth u := by
  intro s' hs' u hu hsu
  have htIn : T.pl.tIn m ≤ s := hs'.1.trans hs'.2
  have hI : T.pl.tIn m ∈ Icc (T.pl.tIn m) s := ⟨le_rfl, htIn⟩
  have hgr : ∀ t ∈ Icc (T.pl.tIn m) s, T.pl.growth m t = R.growth t := by
    intro t ht
    have h1 := (Layer.Rtil_design R t).1
    have h2 := hK.Rtil_eq (T.pl.tIn m) hI t ht
    change T.pl.Rhat m t (T.pl.tIn m) (e 0) 0 = R.growth t
    rw [← h2]
    exact h1
  have hg1 : T.pl.growth m (T.pl.tIn m) = 1 := by
    rw [hgr _ hI]
    change R.Rhat (T.pl.tIn m) (T.pl.tIn m) (e 0) 0 = 1
    rw [R.prop.init (T.pl.tIn m) hI]
    simp [e]
  have hCg : 0 ≤ C * T.pl.growth m u := by
    have h := hpl _ hI u hu hu.1
    rw [hg1, mul_one] at h
    exact (norm_nonneg _).trans h
  have hE := Layer.Rhat_le_Rtil R hd.mu_int s' hs' u hu
  have hEle : Real.exp (2 * ∫ τ in (T.nbg m s).tIn..(T.nbg m s).τ, |(T.nbg m s).mu τ|) ≤
      Real.exp 2e-7 := by
    apply Real.exp_le_exp.mpr
    have := hd.mu_small
    norm_num at this ⊢
    linarith
  have hRtil : R.Rtil u s' = T.pl.Rhat m u s' := hK.Rtil_eq s' hs' u hu
  rw [← hgr s' hs', ← hgr u hu]
  rcases le_or_gt (T.pl.growth m s') 0 with hneg | hpos
  · calc ‖R.Rhat u s'‖ * T.pl.growth m s' ≤ 0 :=
          mul_nonpos_iff.mpr (Or.inl ⟨norm_nonneg _, hneg⟩)
      _ ≤ C * Real.exp 2e-7 * T.pl.growth m u := by
          have := Real.exp_pos (2e-7 : ℝ)
          nlinarith [hCg]
  · calc ‖R.Rhat u s'‖ * T.pl.growth m s'
        ≤ (Real.exp (2 * ∫ τ in (T.nbg m s).tIn..(T.nbg m s).τ, |(T.nbg m s).mu τ|) * ‖R.Rtil u s'‖)
            * T.pl.growth m s' := mul_le_mul_of_nonneg_right hE hpos.le
      _ = Real.exp (2 * ∫ τ in (T.nbg m s).tIn..(T.nbg m s).τ, |(T.nbg m s).mu τ|)
            * (‖T.pl.Rhat m u s'‖ * T.pl.growth m s') := by rw [hRtil]; ring
      _ ≤ Real.exp (2 * ∫ τ in (T.nbg m s).tIn..(T.nbg m s).τ, |(T.nbg m s).mu τ|) *
          (C * T.pl.growth m u) :=
          mul_le_mul_of_nonneg_left (hpl s' hs' u hu hsu) (Real.exp_pos _).le
      _ ≤ Real.exp 2e-7 * (C * T.pl.growth m u) := mul_le_mul_of_nonneg_right hEle hCg
      _ = C * Real.exp 2e-7 * T.pl.growth m u := by ring

/-- The recipe hypotheses `RecipeHyp` of layer `m` on its era, from the propagator bounds, smooth
coefficients and a stretching rate at most the gauge. -/
theorem recipeHyp_on_era {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (m : ℕ)
    (s : ℝ) (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s)) (Kc : Layer.S4Const) (Cg : ℝ)
    (hwf : (T.nbg m s).WellFormed)
    (hphase : ∀ t ∈ Icc (T.pl.tIn m) s,
      Layer.PhaseRegimeRing g (R.X t) (T.pl.P m).M (T.pl.P m).gammaStar Kc.CX
        ((T.pl.P m).gammaStar * (T.pl.P m).ell))
    (hH2 : (∀ s' ∈ Icc (T.pl.tIn m) s, ∀ u ∈ Icc (T.pl.tIn m) s, ‖R.Phi u s'‖ ≤
      (T.pl.P m).gammaStar) ∧
      ∀ u ∈ Icc (T.pl.tIn m) s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN u‖ ∧
      ‖R.xiN u‖ ≤ 6.5 / (T.pl.P m).psi0)
    (hgeo : ∀ u ∈ Icc (T.pl.tIn m) s, Metric.ball (0 : R2) 2 ⊆
      Layer.halfPlaneN g ((T.nbg m s).xc u))
    (hH4 : ∀ u ∈ Icc (T.pl.tIn m) s,
      ∀ k ≤ (T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2),
      (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩
        Layer.halfPlaneN g ((T.nbg m s).xc u)) k
        (fun x ↦ (T.nbg m s).U u x i) ≤
          ENNReal.ofReal (Kc.P ^ (k + 1))) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k ((T.nbg m s).Th u) ≤
        ENNReal.ofReal (Kc.P ^ (k + 1)) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2 ∩ Layer.halfPlaneN g ((T.nbg m s).xc u)) k
        ((T.nbg m s).Om u) ≤
        ENNReal.ofReal (Kc.P ^ (k + 1)))
    (hH1 : ∀ s' ∈ Icc (T.pl.tIn m) s, ∀ u ∈ Icc (T.pl.tIn m) s, s' ≤ u →
      ‖R.Rhat u s'‖ * R.growth s' ≤ Kc.CR' * R.growth u)
    (hH6 : s - T.pl.tIn m ≤ Kc.Tera)
    (hcoef : ContDiffOn ℝ ∞ R.ad (Icc (T.pl.tIn m) s) ∧ ContDiffOn ℝ ∞ R.bd (Icc (T.pl.tIn m) s) ∧
      ContDiffOn ℝ ∞ (T.nbg m s).mu (Icc (T.pl.tIn m) s))
    (hexact : Layer.ExactSiteCoeffs (T.pl.P m) R)
    (hgrowth : ∀ u ∈ Icc (T.pl.tIn m) s, 0 < R.growth u)
    (himu : ∀ u ∈ Icc (T.pl.tIn m) s, |(T.nbg m s).imu u| ≤ 1)
    (hgauge : Layer.GaugeHyp κc (T.pl.P m) (T.nbg m s).toBackground Kc (T.pl.N (m - 1)) Cg)
    (hr0 : g.r₀ ≤ (T.pl.P m).gauge Cg ∧ g.r₀⁻¹ ≤ (T.pl.P m).gauge Cg)
    (hmu : ∀ t ∈ Icc (T.pl.tIn m) s, |(T.nbg m s).mu t| ≤ (T.pl.P m).gauge Cg) :
    Layer.RecipeHyp (T.pl.P m) R Kc (T.pl.N (m - 1)) Cg := by
  refine ⟨hwf, hphase, hH2.1, hH2.2, ?_, ?_, ?_, hH1, hH6, hcoef, himu, hexact,
      hgrowth, hgauge, hr0, hmu⟩
  · intro u hu i k hk
    have h := (hH4 u hu k hk).1 i
    rwa [Set.inter_eq_left.mpr (hgeo u hu)] at h
  · intro u hu k hk; exact (hH4 u hu k hk).2.1
  · intro u hu k hk
    have h := (hH4 u hu k hk).2.2
    rwa [Set.inter_eq_left.mpr (hgeo u hu)] at h

/-- The phase lemma constant: `C43R β ≥ 1`, and the `L43` hypothesis with stretch bound `γ'` gives
the phase hypothesis `PhaseHypRing` with constant `C43R β (γ(1 + T)P)^(e43R β)`. -/
theorem c43R_spec (β : ℝ) : 1 ≤ C43R β ∧
    ∀ (κ : ℝ) (g : RingGeom) (B : Layer.NodeBackground g) (R : Layer.NodeRecipeKin κ
      (Nat.ceil (1 / β ^ 2)) B) (γ P T : ℝ),
      Layer.KinBoundsHypRing R γ P T →
    ∀ γ' : ℝ, (∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ ∧ ‖R.xiN t‖ ≤ γ') →
    ∀ t ∈ Icc B.tIn B.τ, ∀ ℓ' : ℝ, 0 < ℓ' → ℓ' ≤ 1 →
      Layer.PhaseHypRing (R.X t) (Nat.ceil (1 / β ^ 2)) γ'
        (C43R β * (γ * (1 + T) * P) ^ e43R β) ℓ' := by
  obtain ⟨h1, h⟩ := Classical.choose_spec (Layer.phaseHypRing_phase (Nat.ceil (1 / β ^ 2)))
  exact ⟨h1, Classical.choose_spec h⟩

/-- Derivative bounds for the older layers in terms of the frequency of the current layer: the
derivatives of order `k` of `θ_L` and `ω_L` are polylogarithmic multiples of `(L/2β)^(4k/β)`. -/
theorem backgroundRowsRing_above_s_unq_3_aux_holder {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles} (hκ : 0 < κc)
    (Cz : ℝ → ℕ → ℝ) (T' : TowerData g κc Pr) (m : ℕ) (t' β L : ℝ) (K Hn S : ℕ)
    (hβ : (T'.pl.P m).β = β) (hβ0' : 0 < β) (hβ1' : β ≤ 1 / 80) (hL2 : 2 ≤ L) (hS1 : 1 ≤ S)
    (hHn : Hn = Nat.ceil (1 / (80 * β)) + 1)
    (hSge : (∑ h ∈ Finset.range Hn, ∑ k ∈ Finset.range (K + 1), |Cz (2 ^ h * β) k|) ≤ (S : ℝ))
    (hold : ∀ i, 1 ≤ i → i < m → ∀ u ∈ Icc (T'.pl.tIn m) t',
      1 ≤ (T'.nbg i u).Aflat ∧
      ∀ k ≤ K,
        Analysis.cnorm k (T'.pl.θL i u) ≤ ENNReal.ofReal
          (Cz (T'.pl.P i).β k * Real.log (T'.pl.N i) ^ Cz (T'.pl.P i).β k *
            (T'.pl.P i).thetaPark * T'.pl.N i ^ (k : ℝ)) ∧
        Analysis.cnorm k (T'.pl.omL i u) ≤ ENNReal.ofReal
          (Cz (T'.pl.P i).β k * Real.log (T'.pl.N i) ^ Cz (T'.pl.P i).β k *
            (T'.nbg i u).nu κc (T'.pl.N i) * (T'.pl.P i).thetaPark * T'.pl.N i ^ (k : ℝ)))
    (hsch : ∀ i, 1 ≤ i → i < m → Real.exp 1 ≤ T'.pl.N i ∧
      T'.pl.N i ≤ (L / (2 * (T'.pl.P (i + 1)).β)) ^ (4 / (T'.pl.P i).β) ∧
      0 < (T'.pl.P i).β ∧ (T'.pl.P i).β ≤ 1 / 80 ∧ ∃ h : ℕ, (T'.pl.P i).β = 2 ^ h * (T'.pl.P m).β) :
    ∀ i, 1 ≤ i → i < m → ∀ u ∈ Icc (T'.pl.tIn m) t', ∀ k ≤ K, ∀ w : List (Fin 2),
      w.length ≤ k → ∀ x,
      |iteratedPartialDeriv w (T'.pl.θL i u) x| ≤
        S * ((4 / β) * Real.log L + (4 / β) * Real.log (1 / (2 * β))) ^ S * (L / (2 * β)) ^
          (4 * (k : ℝ) / β) ∧
      |iteratedPartialDeriv w (T'.pl.omL i u) x| ≤
        S * ((4 / β) * Real.log L + (4 / β) * Real.log (1 / (2 * β))) ^ S * Real.sqrt κc *
          (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β) := by
  intro i hi him u hu k hk w hw x
  have hL0 : 0 < L := by linarith
  set ℓ : ℝ := (4 / β) * Real.log L + (4 / β) * Real.log (1 / (2 * β)) with hℓdef
  have hB1 : 1 ≤ L / (2 * β) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hℓ0 : 0 ≤ ℓ := by
    have h4 : ℓ = (4 / β) * Real.log (L / (2 * β)) := by
      rw [hℓdef, Real.log_div hL0.ne' (by positivity), one_div, Real.log_inv]; ring
    rw [h4]; exact mul_nonneg (by positivity) (Real.log_nonneg hB1)
  have hY1 : 0 ≤ S * ℓ ^ S * (L / (2 * β)) ^ (4 * (k : ℝ) / β) := by positivity
  have hY2 : 0 ≤ S * ℓ ^ S * Real.sqrt κc * (L / (2 * β)) ^ (4 * ((k : ℝ) + 1) / β) := by positivity
  obtain ⟨hAf, hsz⟩ := hold i hi him u hu
  obtain ⟨hθ, hω⟩ := hsz k hk
  obtain ⟨hNe, hNi, hβi0, hβi1, h, hh⟩ := hsch i hi him
  rw [hβ] at hh
  obtain ⟨hββi, hhH⟩ := TowerEstimates.backgroundRows_above_aux_dyadic β _ h hβ0' hh hβi1
  have hβn : β ≤ (T'.pl.P (i + 1)).β ∧ (T'.pl.P (i + 1)).β ≤ 1 / 80 := by
    rcases Nat.lt_or_ge (i + 1) m with hlt | hge
    · obtain ⟨-, -, -, hb1, h', hh'⟩ := hsch (i + 1) (by omega) hlt
      rw [hβ] at hh'
      exact ⟨(TowerEstimates.backgroundRows_above_aux_dyadic β _ h' hβ0' hh' hb1).1, hb1⟩
    · have : i + 1 = m := by omega
      rw [this, hβ]; exact ⟨le_rfl, hβ1'⟩
  have hCsz : Cz (T'.pl.P i).β k ≤ S := by
    rw [hh]
    have h1 : |Cz (2 ^ h * β) k| ≤ ∑ h ∈ Finset.range Hn, ∑ k ∈ Finset.range (K + 1),
        |Cz (2 ^ h * β) k| := by
      have hin : h ∈ Finset.range Hn := Finset.mem_range.2 (hHn ▸ hhH)
      have hkin : k ∈ Finset.range (K + 1) := Finset.mem_range.2 (by omega)
      refine le_trans ?_ (Finset.single_le_sum (f := fun h ↦ ∑ k ∈ Finset.range (K + 1),
        |Cz (2 ^ h * β) k|) (fun _ _ ↦ by positivity) hin)
      exact Finset.single_le_sum (f := fun k ↦ |Cz (2 ^ h * β) k|) (fun _ _ ↦ abs_nonneg _) hkin
    exact le_trans (le_abs_self _) (h1.trans hSge)
  have hi0 : i ≠ 0 := by omega
  have hNi' : T'.pl.N i = (T'.pl.P i).N := by simp [Tower.TowerData.N, hi0]
  have hpark : (T'.pl.P i).thetaPark = T'.pl.N i ^ (-1 + (T'.pl.P i).β) := by
    rw [Layer.LayerParams.thetaPark, hNi']
  have hnu : (T'.nbg i u).nu κc (T'.pl.N i) = T'.pl.N i * Real.sqrt (κc / (T'.nbg i u).Aflat) := rfl
  have hr0 : 0 ≤ Real.sqrt (κc / (T'.nbg i u).Aflat) := Real.sqrt_nonneg _
  have hrκ : Real.sqrt (κc / (T'.nbg i u).Aflat) ≤ Real.sqrt κc :=
    Real.sqrt_le_sqrt (div_le_self hκ.le hAf)
  obtain ⟨ha, hb⟩ := TowerEstimates.backgroundRows_above_aux_older β (T'.pl.P i).β
      (T'.pl.P (i + 1)).β L (T'.pl.N i)
    (Cz (T'.pl.P i).β k) (Real.sqrt (κc / (T'.nbg i u).Aflat)) S k hβ0' hββi
    (by linarith) hβn.1 hβn.2 hL2 hNe hNi (by exact_mod_cast hCsz) hS1 hr0
  rw [hpark] at hθ hω
  rw [hnu] at hω
  constructor
  · exact Analysis.abs_iterPartial_le_of_cnorm_le hY1
        (hθ.trans (ENNReal.ofReal_le_ofReal ha)) w hw x
  · refine Analysis.abs_iterPartial_le_of_cnorm_le hY2
        (hω.trans (ENNReal.ofReal_le_ofReal ?_)) w hw x
    refine hb.trans ?_
    gcongr

/-- The background swirl is smooth, supported in the core and has bounded derivatives up to order
`K`. -/
theorem backgroundRowsRing_above_s_unq_3_aux_GamBar (g : RingGeom) (b : RingBaseParams g) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ContDiff ℝ ∞ b.GamBar ∧ tsupport b.GamBar ⊆ Metric.closedBall (0 : R2) g.R₀ ∧
      HasCompactSupport b.GamBar ∧
      ∀ w : List (Fin 2), w.length ≤ K → ∀ y, |iteratedPartialDeriv w b.GamBar y| ≤ C := by
  have hR := g.R₀_pos
  have hsm : ContDiff ℝ ∞ b.GamBar := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · have hev : b.GamBar =ᶠ[𝓝 x] fun _ ↦ b.Gbar0 := by
        have hopen : IsOpen (Metric.ball (0 : R2) (g.R₀ / 2)) := Metric.isOpen_ball
        have hmem : x ∈ Metric.ball (0 : R2) (g.R₀ / 2) := by
          rw [hx]; exact Metric.mem_ball_self (by linarith)
        refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hopen.mem_nhds hmem, fun y hy ↦ ?_⟩
        rw [Metric.mem_ball, dist_zero_right] at hy
        change b.Gbar0 * b.η ‖y‖ = b.Gbar0
        rw [b.η_one _ hy.le, mul_one]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have h1 : ContDiffAt ℝ ∞ (fun y : R2 ↦ ‖y‖) x := contDiffAt_norm ℝ hx
      exact contDiffAt_const.mul (b.η_smooth.contDiffAt.comp x h1)
  have hsupp : tsupport b.GamBar ⊆ Metric.closedBall (0 : R2) g.R₀ := by
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    push Not at h
    exact hx (show b.Gbar0 * b.η ‖x‖ = 0 by rw [b.η_zero _ h.le, mul_zero])
  have hcs : HasCompactSupport b.GamBar :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) g.R₀) (isClosed_tsupport _) hsupp
  have hne : Analysis.cnorm K b.GamBar ≠ ⊤ :=
    (Analysis.cnorm_lt_top (contDiff_infty.1 hsm K) hcs).ne
  exact ⟨Analysis.cn K b.GamBar, Analysis.cn_nonneg _ _, hsm, hsupp, hcs, fun w hw y ↦
      Analysis.abs_iterPartial_le_cn hne w hw y⟩

/-- The background swirl seen from any centre is smooth, supported in the ball of radius
`R₀ + ‖x_c‖`, and has derivatives up to order `K` bounded by one constant. -/
theorem backgroundRowsRing_above_s_unq_3_aux_GamBarS (g : RingGeom)
    (b : RingBaseParams g) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ xc : R2,
      ContDiff ℝ ∞ (fun x ↦ b.GamBar (xc + x)) ∧
      tsupport (fun x ↦ b.GamBar (xc + x)) ⊆ Metric.closedBall (0 : R2) (g.R₀ + ‖xc‖) ∧
      ∀ w : List (Fin 2), w.length ≤ K →
      ∀ x, |iteratedPartialDeriv w (fun x ↦ b.GamBar (xc + x)) x| ≤ C := by
  obtain ⟨C, hC0, hsm, hsupp, -, hbd⟩ := backgroundRowsRing_above_s_unq_3_aux_GamBar g b K
  refine ⟨C, hC0, fun xc ↦ ⟨hsm.comp ((contDiff_const).add contDiff_id), ?_, fun w hw x ↦ ?_⟩⟩
  · refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmem : xc + x ∈ tsupport b.GamBar := subset_closure hx
    have h1 := hsupp hmem
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : ‖x‖ ≤ ‖xc + x‖ + ‖xc‖ := by
      calc ‖x‖ = ‖(xc + x) - xc‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖xc + x‖ + ‖xc‖ := norm_sub_le _ _
    linarith
  · rw [Layer.iteratedPartialDeriv_comp_const_add]
    exact hbd w hw (xc + x)

/-- Derivative bounds for a base wave packet `(a sin + d cos)(N₀(⟪ξ, x⟫ + c)) f((x_c + x)/ℓ)`: order
`k` derivatives are at most `2^k 2(|a| + |d|) max(1, |N₀| ‖ξ‖)^k` times the profile bound. -/
private theorem backgroundRowsRing_above_s_unq_3_aux_packet0 (f : R2 → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (Rf : ℝ)
    (hsuppf : tsupport f ⊆ Metric.closedBall (0 : R2) Rf) (K : ℕ) (Cf : ℝ) (hCf0 : 0 ≤ Cf)
    (hCf : ∀ w : List (Fin 2), w.length ≤ K → ∀ y, |iteratedPartialDeriv w f y| ≤ Cf)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (xc ξ : R2) (N0 c a d : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : R2 ↦
      (a * Real.sin (N0 * (inner ℝ ξ x + c)) + d * Real.cos (N0 * (inner ℝ ξ x + c))) *
        f (ℓ⁻¹ • (xc + x))) ∧
    tsupport (fun x : R2 ↦
      (a * Real.sin (N0 * (inner ℝ ξ x + c)) + d * Real.cos (N0 * (inner ℝ ξ x + c))) *
        f (ℓ⁻¹ • (xc + x))) ⊆
      Metric.closedBall (0 : R2) (ℓ * Rf + ‖xc‖) ∧
    ∀ k ≤ K, ∀ w : List (Fin 2), w.length ≤ k → ∀ x,
      |iteratedPartialDeriv w (fun x : R2 ↦
        (a * Real.sin (N0 * (inner ℝ ξ x + c)) + d * Real.cos (N0 * (inner ℝ ξ x + c))) *
          f (ℓ⁻¹ • (xc + x))) x| ≤
        2 ^ k * ((2 * (|a| + |d|)) * (max 1 (|N0| * ‖ξ‖)) ^ k) *
          (2 ^ K * (Cf * (max 1 ℓ⁻¹) ^ K)) := by
  set χ : R2 → ℝ := fun x ↦ f (ℓ⁻¹ • (xc + x))
  have hfs : ContDiff ℝ (⊤ : ℕ∞) (fun z : R2 ↦ f (ℓ⁻¹ • z)) := hf.comp (contDiff_const_smul ℓ⁻¹)
  have hχs : ContDiff ℝ (⊤ : ℕ∞) χ := hfs.comp (contDiff_const.add contDiff_id)
  have hm1 : 1 ≤ max 1 ℓ⁻¹ := le_max_left _ _
  have hχb : ∀ w : List (Fin 2), w.length ≤ K → ∀ y, |iteratedPartialDeriv w χ y| ≤
      Cf * (max 1 ℓ⁻¹) ^ K := by
    intro w hw y
    have e1 : iteratedPartialDeriv w χ y =
        iteratedPartialDeriv w (fun z : R2 ↦ f (ℓ⁻¹ • z)) (xc + y) :=
      Layer.iteratedPartialDeriv_comp_const_add (fun z : R2 ↦ f (ℓ⁻¹ • z)) xc w y
    rw [e1, PDE.iteratedPartialDeriv_comp_const_smul w hf ℓ⁻¹ (xc + y),
        abs_mul, abs_pow, abs_of_pos (inv_pos.2 hℓ)]
    have h1 : ℓ⁻¹ ^ w.length ≤ (max 1 ℓ⁻¹) ^ w.length :=
      pow_le_pow_left₀ (inv_pos.2 hℓ).le (le_max_right _ _) _
    calc ℓ⁻¹ ^ w.length * |iteratedPartialDeriv w f (ℓ⁻¹ • (xc + y))| ≤ (max 1 ℓ⁻¹) ^ K * Cf :=
          mul_le_mul (h1.trans (pow_le_pow_right₀ hm1 hw)) (hCf w hw _) (abs_nonneg _)
            (by positivity)
      _ = Cf * (max 1 ℓ⁻¹) ^ K := mul_comm _ _
  have hχsupp : tsupport χ ⊆ Metric.closedBall (0 : R2) (ℓ * Rf + ‖xc‖) := by
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmem : ℓ⁻¹ • (xc + x) ∈ tsupport f := subset_closure hx
    have h1 := hsuppf hmem
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hℓ)] at h1
    have h2 : ‖xc + x‖ ≤ ℓ * Rf := by
      rw [inv_mul_le_iff₀ hℓ] at h1; linarith
    calc ‖x‖ = ‖(xc + x) - xc‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖xc + x‖ + ‖xc‖ := norm_sub_le _ _
      _ ≤ ℓ * Rf + ‖xc‖ := by linarith
  set a' : ℝ := a * Real.cos (N0 * c) - d * Real.sin (N0 * c) with ha'
  set d' : ℝ := a * Real.sin (N0 * c) + d * Real.cos (N0 * c) with hd'
  have hfun : (fun x : R2 ↦
      (a * Real.sin (N0 * (inner ℝ ξ x + c)) + d * Real.cos (N0 * (inner ℝ ξ x + c))) *
        f (ℓ⁻¹ • (xc + x))) =
      fun x : R2 ↦ (a' * Real.sin (inner ℝ (N0 • ξ) x) + d' * Real.cos (inner ℝ (N0 • ξ) x)) *
        χ (Tower.rot 0 x) := by
    funext x
    have hrot : Tower.rot 0 x = x := by
      ext j; fin_cases j <;> simp [Tower.rot, e]
    rw [hrot, real_inner_smul_left, mul_add, Real.sin_add, Real.cos_add, ha', hd']
    ring
  have had : |a'| + |d'| ≤ 2 * (|a| + |d|) := by
    have hc1 := Real.abs_cos_le_one (N0 * c)
    have hs1 := Real.abs_sin_le_one (N0 * c)
    have h1 : |a'| ≤ |a| + |d| := by
      rw [ha']
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg a, abs_nonneg d]
    have h2 : |d'| ≤ |a| + |d| := by
      rw [hd']
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg a, abs_nonneg d]
    linarith
  have hnorm : ‖N0 • ξ‖ = |N0| * ‖ξ‖ := by rw [norm_smul, Real.norm_eq_abs]
  obtain ⟨hs, hsupp, -, hb⟩ :=
    TowerEstimates.backgroundRows_above_aux_packet χ hχs (ℓ * Rf + ‖xc‖) hχsupp K
      (Cf * (max 1 ℓ⁻¹) ^ K) hχb
    (N0 • ξ) a' d' 0
  rw [← hfun] at hs hsupp hb
  refine ⟨hs, hsupp, fun k hk w hw x ↦ (hb k hk w hw x).trans ?_⟩
  rw [hnorm]
  gcongr

/-- There is a smooth compactly supported function equal to `1/r` on the ball of radius `3R₀/4`. -/
private theorem backgroundRowsRing_above_s_unq_3_aux_rho (g : RingGeom) :
    ∃ ρ : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ HasCompactSupport ρ ∧
      ∀ y ∈ Metric.ball (0 : R2) (3 / 4 * g.R₀), ρ y = (g.rad y)⁻¹ := by
  have hR := g.R₀_pos
  have hRr := g.R₀_le
  let χ : ContDiffBump (0 : R2) := ⟨3 / 4 * g.R₀, 7 / 8 * g.R₀, by positivity, by linarith⟩
  have hrad_eq : (fun y : R2 ↦ g.rad y) = fun y : R2 ↦ g.r₀ + y 1 := by funext y; rfl
  have hrad : ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 ↦ g.rad y) := by
    rw [hrad_eq]; exact contDiff_const.add (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have hpos : ∀ y ∈ Metric.ball (0 : R2) g.R₀, 0 < g.rad y := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have h1 : |y 1| ≤ ‖y‖ := by have := PiLp.norm_apply_le y 1; rwa [Real.norm_eq_abs] at this
    have := abs_le.mp h1
    change 0 < g.r₀ + y 1
    linarith
  refine ⟨fun y ↦ χ y * (g.rad y)⁻¹, ?_, ?_, ?_⟩
  · refine Layer.contDiff_of_contDiffOn_tsupport_subset (U := Metric.ball (0 : R2) g.R₀)
        Metric.isOpen_ball ?_ ?_
    · exact χ.contDiff.contDiffOn.mul (hrad.contDiffOn.inv fun y hy ↦ (hpos y hy).ne')
    · refine (tsupport_mul_subset_left (f := fun y ↦ χ y) (g := fun y ↦ (g.rad y)⁻¹)).trans ?_
      rw [χ.tsupport_eq]
      exact Metric.closedBall_subset_ball (by change 7 / 8 * g.R₀ < g.R₀; linarith)
  · exact χ.hasCompactSupport.mul_right
  · intro y hy
    have h1 : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp only [h1, one_mul]

/-- `C^m` norm of a product: `‖ρ h‖ ≤ 2^m ‖ρ‖ ‖h‖`. -/
private theorem backgroundRowsRing_above_s_unq_3_aux_mulw {ρ h : R2 → ℝ}
    (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) {m : ℕ} {Cρ A : ℝ} (hCρ : 0 ≤ Cρ)
    (hρb : Analysis.cnorm m ρ ≤ ENNReal.ofReal Cρ) (hhb : Analysis.cnorm m h ≤ ENNReal.ofReal A) :
    Analysis.cnorm m (fun y ↦ ρ y * h y) ≤ ENNReal.ofReal (2 ^ m * Cρ * A) := by
  refine (Analysis.cnorm_mul_le (contDiff_infty.1 hρ m) (contDiff_infty.1 hh m)).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]
  gcongr

/-- Derivative bounds for the velocity and vorticity of a smooth stream function supported in the
core: with derivatives of `Ψ` up to order `k + 2` at most `B`, those of `vOfPsi Ψ` and of `-r⁻¹ L Ψ`
are at most `C_w B`. -/
theorem backgroundRowsRing_above_s_unq_3_aux_stream (g : RingGeom) (K : ℕ) :
    ∃ Cw : ℝ, 0 ≤ Cw ∧ ∀ (Ψ : R2 → ℝ), ContDiff ℝ (⊤ : ℕ∞) Ψ →
      tsupport Ψ ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2) →
      (∀ j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ vOfPsi g Ψ y j) ∧
        tsupport (fun y ↦ vOfPsi g Ψ y j) ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2)) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ -(g.rad y)⁻¹ * opL g Ψ y) ∧
        tsupport (fun y ↦ -(g.rad y)⁻¹ * opL g Ψ y) ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2)) ∧
      ∀ k ≤ K, ∀ B : ℝ, 0 ≤ B →
      (∀ w : List (Fin 2), w.length ≤ k + 2 → ∀ y, |iteratedPartialDeriv w Ψ y| ≤ B) →
        (∀ j : Fin 2, ∀ w : List (Fin 2), w.length ≤ k + 1 → ∀ y,
          |iteratedPartialDeriv w (fun y ↦ vOfPsi g Ψ y j) y| ≤ Cw * B) ∧
        (∀ w : List (Fin 2), w.length ≤ k → ∀ y,
          |iteratedPartialDeriv w (fun y ↦ -(g.rad y)⁻¹ * opL g Ψ y) y| ≤ Cw * B) := by
  have hR := g.R₀_pos
  obtain ⟨ρ, hρs, hρc, hρeq⟩ := backgroundRowsRing_above_s_unq_3_aux_rho g
  have hne : Analysis.cnorm (K + 2) ρ ≠ ⊤ :=
    (Analysis.cnorm_lt_top (contDiff_infty.1 hρs (K + 2)) hρc).ne
  set Cρ := Analysis.cn (K + 2) ρ
  have hCρ0 : 0 ≤ Cρ := Analysis.cn_nonneg _ _
  have hρb : ∀ m ≤ K + 2, Analysis.cnorm m ρ ≤ ENNReal.ofReal Cρ := fun m hm ↦
    Analysis.cnorm_le_of_forall_le fun w hw y ↦ Analysis.abs_iterPartial_le_cn hne w (hw.trans hm) y
  refine ⟨2 ^ (K + 1) * Cρ + 2 ^ K * Cρ * 2 + 2 ^ K * Cρ * (2 ^ (K + 1) * Cρ), by positivity, ?_⟩
  intro Ψ hΨ hsuppΨ
  have hpd : ∀ (i : Fin 2) (f : R2 → ℝ), pd i f = ∂[i] f := by
    intro i f; rw [show pd i f = iteratedPartialDeriv [i] f from rfl]; rfl
  have hsub : Metric.closedBall (0 : R2) (g.R₀ / 2) ⊆ Metric.ball (0 : R2) (3 / 4 * g.R₀) :=
    Metric.closedBall_subset_ball (by linarith)
  have hvan : ∀ w : List (Fin 2), ∀ y, y ∉ Metric.ball (0 : R2) (3 / 4 * g.R₀) →
      iteratedPartialDeriv w Ψ y = 0 := by
    intro w y hy
    exact image_eq_zero_of_notMem_tsupport fun h ↦
        hy (hsub (hsuppΨ ((tsupport_iteratedPartialDeriv_subset w _) h)))
  have hΨsm : ∀ w : List (Fin 2), ContDiff ℝ (⊤ : ℕ∞) (iteratedPartialDeriv w Ψ) := fun w ↦
    contDiff_top_iteratedPartialDeriv hΨ w
  have hprodS : ∀ (v : List (Fin 2)) (c : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ ρ y * (c * iteratedPartialDeriv v Ψ y)) ∧
      tsupport (fun y ↦ ρ y * (c * iteratedPartialDeriv v Ψ y)) ⊆
        Metric.closedBall (0 : R2) (g.R₀ / 2) := by
    intro v c
    have hcs : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ c * iteratedPartialDeriv v Ψ y) :=
      contDiff_const.mul (hΨsm v)
    refine ⟨hρs.mul hcs, ?_⟩
    refine (tsupport_mul_subset_right (f := ρ)
        (g := fun y ↦ c * iteratedPartialDeriv v Ψ y)).trans ?_
    refine (tsupport_mul_subset_right (f := fun _ ↦ c) (g := iteratedPartialDeriv v Ψ)).trans ?_
    exact (tsupport_iteratedPartialDeriv_subset v _).trans hsuppΨ
  have hprod : ∀ (k : ℕ) (B : ℝ), 0 ≤ B → k ≤ K →
      (∀ w : List (Fin 2), w.length ≤ k + 2 → ∀ y, |iteratedPartialDeriv w Ψ y| ≤ B) →
      ∀ (m : ℕ) (v : List (Fin 2)) (c : ℝ), |c| ≤ 1 → m + v.length ≤ k + 2 →
      ∀ w : List (Fin 2), w.length ≤ m → ∀ y,
        |iteratedPartialDeriv w (fun y ↦ ρ y * (c * iteratedPartialDeriv v Ψ y)) y| ≤
            2 ^ m * Cρ * B := by
    intro k B hB0 hkK hBd m v c hc hmv w hw y
    have hΨcn : Analysis.cnorm m (iteratedPartialDeriv v Ψ) ≤ ENNReal.ofReal B := by
      refine Analysis.cnorm_le_of_forall_le fun w hw y ↦ ?_
      rw [← Analysis.iterPartial_append]
      exact hBd (w ++ v) (by simp; omega) y
    have hcs : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ c * iteratedPartialDeriv v Ψ y) :=
      contDiff_const.mul (hΨsm v)
    have hcb : Analysis.cnorm m (fun y ↦ c * iteratedPartialDeriv v Ψ y) ≤ ENNReal.ofReal B := by
      refine Analysis.cnorm_le_of_forall_le fun w hw y ↦ ?_
      rw [Analysis.iterPartial_const_mul, abs_mul]
      have h1 := Analysis.abs_iterPartial_le_of_cnorm_le hB0 hΨcn w hw y
      calc |c| * |iteratedPartialDeriv w (iteratedPartialDeriv v Ψ) y| ≤ 1 * B := by gcongr
        _ = B := one_mul B
    exact Analysis.abs_iterPartial_le_of_cnorm_le (by positivity)
      (backgroundRowsRing_above_s_unq_3_aux_mulw hρs hcs hCρ0 (hρb m (by omega)) hcb) w hw y
  have hformv : ∀ j : Fin 2, ∃ (c : ℝ) (i : Fin 2), |c| ≤ 1 ∧
      (fun y ↦ vOfPsi g Ψ y j) = fun y ↦ ρ y * (c * iteratedPartialDeriv [i] Ψ y) := by
    intro j
    have key : ∀ (c : ℝ) (i : Fin 2), (∀ y, vOfPsi g Ψ y j = (g.rad y)⁻¹ * (c * pd i Ψ y)) →
        (fun y ↦ vOfPsi g Ψ y j) = fun y ↦ ρ y * (c * iteratedPartialDeriv [i] Ψ y) := by
      intro c i hc
      funext y
      rw [hc y]
      have e1 : pd i Ψ y = iteratedPartialDeriv [i] Ψ y := by rw [hpd]; rfl
      rw [e1]
      by_cases hy : y ∈ Metric.ball (0 : R2) (3 / 4 * g.R₀)
      · rw [hρeq y hy]
      · rw [hvan [i] y hy]; simp
    fin_cases j
    · refine ⟨1, 1, by norm_num, key 1 1 fun y ↦ ?_⟩
      simp [vOfPsi, Ring3D.streamVel, perpGrad, e, RingGeom.rad]
    · refine ⟨-1, 0, by norm_num, key (-1) 0 fun y ↦ ?_⟩
      simp [vOfPsi, Ring3D.streamVel, perpGrad, e, RingGeom.rad]
  set h₁ : R2 → ℝ := fun z ↦ ρ z * (1 * iteratedPartialDeriv [1] Ψ z) with hh₁
  have hformω : (fun y ↦ -(g.rad y)⁻¹ * opL g Ψ y) =
      fun y ↦ (ρ y * ((-1) * iteratedPartialDeriv [1, 1] Ψ y) +
        ρ y * ((-1) * iteratedPartialDeriv [0, 0] Ψ y)) +
        ρ y * h₁ y := by
    funext y
    have e11 : pd 1 (pd 1 Ψ) y = iteratedPartialDeriv [1, 1] Ψ y := by rw [hpd, hpd]; rfl
    have e00 : pd 0 (pd 0 Ψ) y = iteratedPartialDeriv [0, 0] Ψ y := by rw [hpd, hpd]; rfl
    have e1 : pd 1 Ψ y = iteratedPartialDeriv [1] Ψ y := by rw [hpd]; rfl
    simp only [hh₁, opL, Ring3D.Lop]
    rw [show Ring3D.rr g.r₀ y = g.rad y from rfl, e11, e00, e1]
    by_cases hy : y ∈ Metric.ball (0 : R2) (3 / 4 * g.R₀)
    · rw [hρeq y hy]; ring
    · rw [hvan [1] y hy, hvan [1, 1] y hy, hvan [0, 0] y hy]; ring
  obtain ⟨a1, a2⟩ := hprodS [1, 1] (-1)
  obtain ⟨b1, b2⟩ := hprodS [0, 0] (-1)
  obtain ⟨c1, c2⟩ := hprodS [1] 1
  have hs12 : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ ρ y * ((-1) * iteratedPartialDeriv [1, 1] Ψ y) +
      ρ y * ((-1) * iteratedPartialDeriv [0, 0] Ψ y)) := a1.add b1
  have hs3 : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ ρ y * h₁ y) := hρs.mul c1
  refine ⟨fun j ↦ ?_, ?_, fun k hk B hB0 hBd ↦ ⟨fun j w hw y ↦ ?_, fun w hw y ↦ ?_⟩⟩
  · obtain ⟨c, i, _, hfun⟩ := hformv j
    rw [hfun]; exact hprodS [i] c
  · rw [hformω]
    refine ⟨hs12.add hs3, ?_⟩
    refine TowerEstimates.backgroundRows_above_aux_tsupp_add _ _ _ Metric.isClosed_closedBall ?_
      ((tsupport_mul_subset_right (f := ρ) (g := h₁)).trans c2)
    exact TowerEstimates.backgroundRows_above_aux_tsupp_add _ _ _ Metric.isClosed_closedBall a2 b2
  · obtain ⟨c, i, hc, hfun⟩ := hformv j
    rw [hfun]
    refine (hprod k B hB0 hk hBd (k + 1) [i] c hc (by simp) w hw y).trans ?_
    have h2k : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (K + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : 0 ≤ (2 ^ K * Cρ * 2 + 2 ^ K * Cρ * (2 ^ (K + 1) * Cρ)) * B := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h2k (mul_nonneg hCρ0 hB0)]
  · rw [hformω]
    have t1 := hprod k B hB0 hk hBd k [1, 1] (-1) (by norm_num) (by simp) w hw y
    have t2 := hprod k B hB0 hk hBd k [0, 0] (-1) (by norm_num) (by simp) w hw y
    have hh₁cn : Analysis.cnorm k h₁ ≤ ENNReal.ofReal (2 ^ (k + 1) * Cρ * B) :=
      Analysis.cnorm_le_of_forall_le fun w' hw' y' ↦
        hprod k B hB0 hk hBd (k + 1) [1] 1 (by norm_num) (by simp) w' (by omega) y'
    have t3 : |iteratedPartialDeriv w (fun y ↦ ρ y * h₁ y) y| ≤
        2 ^ k * Cρ * (2 ^ (k + 1) * Cρ * B) :=
      Analysis.abs_iterPartial_le_of_cnorm_le (by positivity)
        (backgroundRowsRing_above_s_unq_3_aux_mulw hρs c1 hCρ0 (hρb k (by omega)) hh₁cn) w hw y
    rw [Analysis.iterPartial_add (contDiff_infty.1 hs12 w.length)
        (contDiff_infty.1 hs3 w.length) w le_rfl]
    dsimp only
    rw [Analysis.iterPartial_add (contDiff_infty.1 a1 w.length)
        (contDiff_infty.1 b1 w.length) w le_rfl]
    dsimp only
    have h2k : (2 : ℝ) ^ k ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hk
    have h2k' : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (K + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have u1 : 2 ^ k * Cρ * B ≤ 2 ^ K * Cρ * B := by gcongr
    have u3 : 2 ^ k * Cρ * (2 ^ (k + 1) * Cρ * B) ≤ 2 ^ K * Cρ * (2 ^ (K + 1) * Cρ * B) := by gcongr
    calc _ ≤ |iteratedPartialDeriv w (fun y ↦ ρ y * ((-1) * iteratedPartialDeriv [1, 1] Ψ y)) y +
            iteratedPartialDeriv w (fun y ↦ ρ y * ((-1) * iteratedPartialDeriv [0, 0] Ψ y)) y| +
          |iteratedPartialDeriv w (fun y ↦ ρ y * h₁ y) y| := abs_add_le _ _
      _ ≤ (2 ^ k * Cρ * B + 2 ^ k * Cρ * B) + 2 ^ k * Cρ * (2 ^ (k + 1) * Cρ * B) :=
          add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3
      _ ≤ (2 ^ (K + 1) * Cρ + 2 ^ K * Cρ * 2 + 2 ^ K * Cρ * (2 ^ (K + 1) * Cρ)) * B := by
          have hnn : 0 ≤ 2 ^ (K + 1) * Cρ * B := by positivity
          have e : (2 ^ (K + 1) * Cρ + 2 ^ K * Cρ * 2 + 2 ^ K * Cρ * (2 ^ (K + 1) * Cρ)) * B =
              2 ^ (K + 1) * Cρ * B + 2 * (2 ^ K * Cρ * B) +
                2 ^ K * Cρ * (2 ^ (K + 1) * Cρ * B) := by ring
          rw [e]; linarith [u1, u3, hnn]

/-- Derivative bounds for the base layer read around any centre: its swirl, velocity and vorticity
are smooth, supported near the core and have order `k` derivatives at most `C_b L^(k+3)`. -/
theorem backgroundRowsRing_above_s_unq_3_aux_base0 (g : RingGeom) (f : R2 → ℝ)
    (hf : Analysis.IsSeedProfile f) (ℓ0 : ℝ)
    (hℓ0 : 0 < ℓ0) (hℓ0R : ℓ0 ≤ g.R₀ / 4) (K : ℕ) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (xc ξ : R2) (N0 Θ0 Om0 c L : ℝ), ‖ξ‖ = 1 → 1 ≤ L → |N0| ≤ L → |Θ0| ≤ L →
      |Om0 / N0 ^ 2| ≤ 3.3 * L →
      let θ0 : R2 → ℝ := fun x ↦ Θ0 * Real.sin (N0 * (inner ℝ ξ x + c)) * f (ℓ0⁻¹ • (xc + x))
      let Ψ0 : R2 → ℝ := fun y ↦
          Om0 / N0 ^ 2 * g.r₀ * Real.cos (N0 * (inner ℝ ξ (y - xc) + c)) * f (ℓ0⁻¹ • y)
      (ContDiff ℝ (⊤ : ℕ∞) θ0 ∧ tsupport θ0 ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2 + ‖xc‖) ∧
        ∀ k ≤ K, ∀ w : List (Fin 2), w.length ≤ k → ∀ x, |iteratedPartialDeriv w θ0 x| ≤
          Cb * L ^ (k + 1)) ∧
      (∀ j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ vOfPsi g Ψ0 (xc + x) j) ∧
        tsupport (fun x ↦ vOfPsi g Ψ0 (xc + x) j) ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2 + ‖xc‖) ∧
        ∀ k ≤ K, ∀ w : List (Fin 2), w.length ≤ k → ∀ x,
          |iteratedPartialDeriv w (fun x ↦ vOfPsi g Ψ0 (xc + x) j) x| ≤ Cb * L ^ (k + 3)) ∧
      (ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ -(g.rad (xc + x))⁻¹ * opL g Ψ0 (xc + x)) ∧
        tsupport (fun x ↦ -(g.rad (xc + x))⁻¹ * opL g Ψ0 (xc + x)) ⊆
          Metric.closedBall (0 : R2) (g.R₀ / 2 + ‖xc‖) ∧
        ∀ k ≤ K, ∀ w : List (Fin 2), w.length ≤ k → ∀ x,
          |iteratedPartialDeriv w (fun x ↦ -(g.rad (xc + x))⁻¹ * opL g Ψ0 (xc + x)) x| ≤
              Cb * L ^ (k + 3)) := by
  have hr := g.r₀_pos
  have hfs : ContDiff ℝ (⊤ : ℕ∞) f := hf.smooth.smooth
  have hfc : HasCompactSupport f := hf.smooth.compact
  have hfsupp : tsupport f ⊆ Metric.closedBall (0 : R2) 1 :=
    hf.smooth.support_subset.trans Metric.ball_subset_closedBall
  have hne : Analysis.cnorm (K + 2) f ≠ ⊤ :=
    (Analysis.cnorm_lt_top (contDiff_infty.1 hfs (K + 2)) hfc).ne
  set Cf := Analysis.cn (K + 2) f
  have hCf0 : 0 ≤ Cf := Analysis.cn_nonneg _ _
  have hCf : ∀ w : List (Fin 2), w.length ≤ K + 2 → ∀ y, |iteratedPartialDeriv w f y| ≤ Cf :=
    fun w hw y ↦ Analysis.abs_iterPartial_le_cn hne w hw y
  have hCfK : ∀ w : List (Fin 2), w.length ≤ K → ∀ y, |iteratedPartialDeriv w f y| ≤ Cf :=
    fun w hw y ↦ hCf w (by omega) y
  obtain ⟨Cw, _, hstream⟩ := backgroundRowsRing_above_s_unq_3_aux_stream g K
  set A : ℝ := 2 ^ (K + 2) * (2 * (3.3 * g.r₀ + 1)) *
      (2 ^ (K + 2) * (Cf * (max 1 ℓ0⁻¹) ^ (K + 2))) with hAdef
  refine ⟨max A (Cw * A), by positivity, ?_⟩
  intro xc ξ N0 Θ0 Om0 c L hξ hL1 hN0 hΘ0 hOm θ0 Ψ0
  have hmax : max 1 (|N0| * ‖ξ‖) ≤ L := by rw [hξ, mul_one]; exact max_le hL1 hN0
  have hmax0 : 0 ≤ max 1 (|N0| * ‖ξ‖) := zero_le_one.trans (le_max_left _ _)
  have hmaxpow : ∀ n : ℕ, max 1 (|N0| * ‖ξ‖) ^ n ≤ L ^ n := fun n ↦ pow_le_pow_left₀ hmax0 hmax n
  have h2pow : ∀ {k : ℕ}, k ≤ K + 2 → (2 : ℝ) ^ k ≤ 2 ^ (K + 2) :=
    fun hk ↦ pow_le_pow_right₀ (by norm_num) hk
  have hℓinvK : (max 1 ℓ0⁻¹) ^ K ≤ (max 1 ℓ0⁻¹) ^ (K + 2) :=
    pow_le_pow_right₀ (le_max_left _ _) (by omega)
  obtain ⟨hθs, hθsupp, hθb⟩ :=
    backgroundRowsRing_above_s_unq_3_aux_packet0 f hfs 1 hfsupp K Cf hCf0 hCfK
    ℓ0 hℓ0 xc ξ N0 c Θ0 0
  have hθfun : θ0 = fun x : R2 ↦
      (Θ0 * Real.sin (N0 * (inner ℝ ξ x + c)) + 0 * Real.cos (N0 * (inner ℝ ξ x + c))) *
        f (ℓ0⁻¹ • (xc + x)) := by
    funext x; simp only [θ0]; ring
  obtain ⟨hΨs, hΨsupp, hΨb⟩ :=
    backgroundRowsRing_above_s_unq_3_aux_packet0 f hfs 1 hfsupp (K + 2) Cf hCf0
    hCf ℓ0 hℓ0 0 ξ N0 (c - inner ℝ ξ xc) 0 (Om0 / N0 ^ 2 * g.r₀)
  have hΨfun : Ψ0 = fun y : R2 ↦
      (0 * Real.sin (N0 * (inner ℝ ξ y + (c - inner ℝ ξ xc))) +
        Om0 / N0 ^ 2 * g.r₀ * Real.cos (N0 * (inner ℝ ξ y + (c - inner ℝ ξ xc)))) *
        f (ℓ0⁻¹ • ((0 : R2) + y)) := by
    funext y; simp only [Ψ0, inner_sub_right, zero_add]; ring_nf
  rw [← hΨfun] at hΨs hΨsupp hΨb
  have hΨsupp' : tsupport Ψ0 ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2) :=
    hΨsupp.trans (Metric.closedBall_subset_closedBall (by rw [norm_zero]; linarith))
  obtain ⟨hvS, hωS, hsz⟩ := hstream Ψ0 hΨs hΨsupp'
  have hd : |Om0 / N0 ^ 2 * g.r₀| ≤ 3.3 * g.r₀ * L := by
    rw [abs_mul, abs_of_pos hr]; nlinarith
  have hBΨ : ∀ k ≤ K, ∀ w : List (Fin 2), w.length ≤ k + 2 → ∀ y, |iteratedPartialDeriv w Ψ0 y| ≤
      A * L ^ (k + 3) := by
    intro k hk w hw y
    refine (hΨb (k + 2) (by omega) w hw y).trans ?_
    rw [abs_zero, zero_add]
    calc 2 ^ (k + 2) * (2 * |Om0 / N0 ^ 2 * g.r₀| * max 1 (|N0| * ‖ξ‖) ^ (k + 2)) * (2 ^ (K + 2) *
        (Cf * (max 1 ℓ0⁻¹) ^ (K + 2)))
        ≤ 2 ^ (K + 2) * (2 * (3.3 * g.r₀ * L) * L ^ (k + 2)) *
          (2 ^ (K + 2) * (Cf * (max 1 ℓ0⁻¹) ^ (K + 2))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (h2pow (by omega))
              (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num)) (hmaxpow (k + 2))
                (by positivity)
                (by positivity)) (by positivity) (by positivity)) (by positivity)
      _ ≤ 2 ^ (K + 2) * (2 * ((3.3 * g.r₀ + 1) * L) * L ^ (k + 2)) *
          (2 ^ (K + 2) * (Cf * (max 1 ℓ0⁻¹) ^ (K + 2))) := by
          have : 3.3 * g.r₀ * L ≤ (3.3 * g.r₀ + 1) * L := by nlinarith
          gcongr
      _ = A * L ^ (k + 3) := by rw [hAdef]; ring
  have hBθ : ∀ k ≤ K, ∀ w : List (Fin 2), w.length ≤ k → ∀ x, |iteratedPartialDeriv w θ0 x| ≤
      A * L ^ (k + 1) := by
    intro k hk w hw x
    rw [hθfun]
    refine (hθb k hk w hw x).trans ?_
    rw [abs_zero, add_zero]
    calc 2 ^ k * (2 * |Θ0| * max 1 (|N0| * ‖ξ‖) ^ k) * (2 ^ K * (Cf * (max 1 ℓ0⁻¹) ^ K))
        ≤ 2 ^ (K + 2) * (2 * L * L ^ k) * (2 ^ (K + 2) * (Cf * (max 1 ℓ0⁻¹) ^ (K + 2))) :=
          mul_le_mul
            (mul_le_mul (h2pow (by omega))
              (mul_le_mul (mul_le_mul_of_nonneg_left hΘ0 (by norm_num)) (hmaxpow k) (by positivity)
                (by positivity)) (by positivity) (by positivity))
            (mul_le_mul (h2pow (by omega)) (mul_le_mul_of_nonneg_left hℓinvK hCf0)
              (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ ≤ 2 ^ (K + 2) * (2 * ((3.3 * g.r₀ + 1) * L) * L ^ k) *
          (2 ^ (K + 2) * (Cf * (max 1 ℓ0⁻¹) ^ (K + 2))) := by
          have : L ≤ (3.3 * g.r₀ + 1) * L := by nlinarith
          gcongr
      _ = A * L ^ (k + 1) := by rw [hAdef]; ring
  have hmaxA : A ≤ max A (Cw * A) := le_max_left _ _
  have hmaxC : Cw * A ≤ max A (Cw * A) := le_max_right _ _
  refine ⟨⟨by rw [hθfun]; exact hθs, ?_, fun k hk w hw x ↦ (hBθ k hk w hw x).trans ?_⟩, fun j ↦
      ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [hθfun]
    exact hθsupp.trans (Metric.closedBall_subset_closedBall (by nlinarith))
  · exact mul_le_mul_of_nonneg_right hmaxA (by positivity)
  · exact (hvS j).1.comp (contDiff_const.add contDiff_id)
  · refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmem : xc + x ∈ tsupport (fun y ↦ vOfPsi g Ψ0 y j) := subset_closure hx
    have h1 := (hvS j).2 hmem
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    calc ‖x‖ = ‖(xc + x) - xc‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖xc + x‖ + ‖xc‖ := norm_sub_le _ _
      _ ≤ g.R₀ / 2 + ‖xc‖ := by linarith
  · intro k hk w hw x
    rw [Layer.iteratedPartialDeriv_comp_const_add (fun y ↦ vOfPsi g Ψ0 y j) xc w x]
    refine ((hsz k hk (A * L ^ (k + 3)) (by positivity) (hBΨ k hk)).1 j
        w (by omega) (xc + x)).trans ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hmaxC (by positivity)
  · exact hωS.1.comp (contDiff_const.add contDiff_id)
  · refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmem : xc + x ∈ tsupport (fun y ↦ -(g.rad y)⁻¹ * opL g Ψ0 y) := subset_closure hx
    have h1 := hωS.2 hmem
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    calc ‖x‖ = ‖(xc + x) - xc‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖xc + x‖ + ‖xc‖ := norm_sub_le _ _
      _ ≤ g.R₀ / 2 + ‖xc‖ := by linarith
  · intro k hk w hw x
    rw [Layer.iteratedPartialDeriv_comp_const_add (fun y ↦ -(g.rad y)⁻¹ * opL g Ψ0 y) xc w x]
    refine ((hsz k hk (A * L ^ (k + 3)) (by positivity) (hBΨ k hk)).2 w hw (xc + x)).trans ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hmaxC (by positivity)

/-- The node velocity of a path is bounded by its one-sided derivative. -/
theorem backgroundRowsRing_above_s_unq_3_aux_nodeVel_le (f : ℝ → R2) {a b u : ℝ}
    (hab : a < b) (ha : 0 ≤ a)
    (hu : u ∈ Icc a b) {V : R2} (hd : HasDerivWithinAt f V (Icc a b) u) : ‖nodeVel f u‖ ≤ ‖V‖ := by
  unfold nodeVel
  by_cases h : DifferentiableWithinAt ℝ f (Ici 0) u
  · have h1 : HasDerivWithinAt f (derivWithin f (Ici 0) u) (Icc a b) u :=
      h.hasDerivWithinAt.mono fun t ht ↦ ha.trans ht.1
    rw [(uniqueDiffOn_Icc hab u hu).eq_deriv _ h1 hd]
  · rw [derivWithin_zero_of_not_differentiableWithinAt h, norm_zero]
    exact norm_nonneg _

end Tower
end EulerBlowup.Ring
