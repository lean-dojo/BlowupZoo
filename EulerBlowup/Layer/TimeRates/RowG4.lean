/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Layer.Recipe.RowsG1G4.TransportTaylorFrozen
import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

import EulerBlowup.Layer.TimeRates.RowG4.BeyondFrozen
public import EulerBlowup.Layer.Recipe.QuadPres
public import EulerBlowup.Layer.TimeRates.JointSmooth
public import EulerBlowup.Layer.TimeRates.Weights.Radial

/-!
# Time row G4

The time version of row G4 of the source table (`trow_G4`): given time-dependent envelope bounds on
the pieces, the `n`-th time derivative of the frozen source of piece `j` satisfies the swirl time
row. The coefficients of row G4 are written through the beyond-frozen velocity slots of the
vorticity envelopes. The time rows of the beyond-frozen velocity coefficients are in
`EulerBlowup.Layer.TimeRates.RowG4.BeyondFrozen`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {g : RingGeom}

/-- Pointwise form of those time rows, for each component. -/
private theorem trow_G4_aux_wrows (rg : RingGeom) (jm imax : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ t ∈ Icc a b, rg.NodeOK (xc t)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ Ξc : ℝ),
      (∀ t ∈ Icc a b, PhaseRegimeRing rg (X t) M γ CX ℓ') →
      Layer.PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
      1 ≤ Ξc → (∀ n, 1 ≤ n → n ≤ jm →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) t‖ ≤ Ξc * Θ ^ n) →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      Layer.EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam → rg.r₀⁻¹ ≤ lam →
      (∀ (K : ℕ) (cp : Fin 2), Layer.EnvSmooth (Icc a b) (fun s x ↦
        wSRing rg (xc s) N l (X s) (g s) K x cp) ∧
        Layer.EnvSmooth (Icc a b) (fun s x ↦ wCRing rg (xc s) N l (X s) (g s) K x cp)) ∧
      ∀ c ≤ jm, ∀ t ∈ Icc a b, ∀ (K : ℕ) (w : List (Fin 2)), w.length + 2 * K + 2 ≤ imax →
      ∀ (cp : Fin 2) (y : R2),
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin c (fun s ↦
              wSRing rg (xc s) N l (X s) (g s) K x cp) (Icc a b) t) y| ≤
          C * (γ + CX + Ξ₀ + Ξc) ^ e *
            (Layer.phaseConv G (μ ^ 2 * Θ) c t / (N * l) * (ℓ' + lam / (N * l)) * lam ^ w.length) ∧
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin c (fun s ↦
              wCRing rg (xc s) N l (X s) (g s) K x cp) (Icc a b) t) y| ≤
          C * (γ + CX + Ξ₀ + Ξc) ^ e *
            (Layer.phaseConv G (μ ^ 2 * Θ) c t / (N * l) *
              (ℓ' + lam / (N * l)) * lam ^ w.length) := by
  obtain ⟨C, hC, e, hε⟩ := timeRows_wring_s_pot_5_aux_main rg jm imax
  refine ⟨C, hC, e, ?_⟩
  intro a b hab xc hok hxc X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hxcr N hN l hl g G lam hg hμlam hrlam
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨hWsm, hWrows⟩ := hε hab xc hok hxc X M γ CX ℓ' Ξ₀ μ Θ Ξc hX hXr hΞc hxcr N hN l hl g G
      lam hg hμlam hrlam
  refine ⟨hWsm, ?_⟩
  intro c hc t ht K w hwK cp y
  have h := hWrows c hc t ht w.length K hwK
  have hγ := (hX t ht).one_le_γ
  have hCX := (hX t ht).CX_pos
  have hℓ := (hX t ht).ℓ'_pos
  have hΞ := hXr.2.1
  have hμ1 := hXr.2.2.1
  have hΘ1 := hXr.2.2.2.1
  have hlam1 := (hg.2 0 (Nat.zero_le _) t ht).one_le_lam
  have hG0 : ∀ i ≤ c, 0 ≤ G i t := fun i hi ↦ (hg.2 i (hi.trans hc) t ht).G0_nonneg
  have hpc : 0 ≤ Layer.phaseConv G (μ ^ 2 * Θ) c t :=
    Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hG0 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (by positivity)
  have hB0 : 0 ≤ C * (γ + CX + Ξ₀ + Ξc) ^ e *
      (Layer.phaseConv G (μ ^ 2 * Θ) c t / (N * l) * (ℓ' + lam / (N * l)) * lam ^ w.length) := by
    positivity
  have hvecS : ∀ x, ContDiffWithinAt ℝ c (fun s ↦ wSRing rg (xc s) N l (X s) (g s) K x)
      (Icc a b) t := fun x ↦
    contDiffWithinAt_euclidean.2 fun c' ↦
      ((Layer.timeRows_mul_fun_aux_tslice hab _ (hWsm K c').1 x) t ht).of_le
        (by exact_mod_cast le_top)
  have hvecC : ∀ x, ContDiffWithinAt ℝ c (fun s ↦ wCRing rg (xc s) N l (X s) (g s) K x)
      (Icc a b) t := fun x ↦
    contDiffWithinAt_euclidean.2 fun c' ↦
      ((Layer.timeRows_mul_fun_aux_tslice hab _ (hWsm K c').2 x) t ht).of_le
        (by exact_mod_cast le_top)
  have hprojS :
      (fun x ↦ iteratedDerivWithin c (fun s ↦
        wSRing rg (xc s) N l (X s) (g s) K x cp) (Icc a b) t) =
      fun x ↦ (iteratedDerivWithin c (fun s ↦ wSRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t)
        cp := by
    funext x; exact Layer.timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) cp)
        (hvecS x) hU ht
  have hprojC :
      (fun x ↦ iteratedDerivWithin c (fun s ↦
        wCRing rg (xc s) N l (X s) (g s) K x cp) (Icc a b) t) =
      fun x ↦ (iteratedDerivWithin c (fun s ↦ wCRing rg (xc s) N l (X s) (g s) K x) (Icc a b) t)
        cp := by
    funext x; exact Layer.timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) cp)
        (hvecC x) hU ht
  have pick : ∀ (v : R2 → R2) {bd : ℝ≥0∞}, Layer.cnormV w.length v ≤ bd →
      Analysis.cnorm w.length (fun x ↦ v x cp) ≤ bd := by
    intro v bd hv
    obtain rfl | rfl : cp = 0 ∨ cp = 1 := by fin_cases cp <;> simp
    · exact (le_max_left _ _).trans hv
    · exact (le_max_right _ _).trans hv
  rw [hprojS, hprojC]
  exact ⟨Analysis.abs_iterPartial_le_of_cnorm_le hB0 (pick _ h.1) w le_rfl y,
    Analysis.abs_iterPartial_le_of_cnorm_le hB0 (pick _ h.2) w le_rfl y⟩

/-- The coefficients of row G4 written through the beyond-frozen velocity slots of the vorticity
envelopes of piece `j`. -/
private theorem trow_G4_aux_coef (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev : ℝ) (hM1 : 1 ≤ p.M) (j : ℕ) (t : ℝ) (l : ℕ) (s : Fin 2) :
    ((l = 0 ∨ ¬ l ≤ (piece Pr p R Nprev j).om.L) →
      ∀ x, (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j .G4).g l s t x = 0) ∧
    (1 ≤ l → l ≤ (piece Pr p R Nprev j).om.L → ∀ x,
      (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j .G4).g l s t x =
        B.G t 0 * (if s = 0 then
            wSRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l 0 t) p.M x 0 -
              wCRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l 1 t) p.M x 0
          else
            wCRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l 0 t) p.M x 0 +
              wSRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l 1 t) p.M x 0) +
        B.G t 1 * (if s = 0 then
            wSRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l 0 t) p.M x 1 -
              wCRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l 1 t) p.M x 1
          else
            wCRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l 0 t) p.M x 1 +
              wSRing g (B.xc t) p.N l (R.X t) ((piece Pr p R Nprev j).om.g l 1 t) p.M x 1)) := by
  have hZj : pieceFam Pr p R Nprev j j = piece Pr p R Nprev j := rfl
  set cc : Fin 2 → ℝ := fun i ↦
      Layer.perp ((l : ℝ) • R.xi p.N t) i / ‖(l : ℝ) • R.xi p.N t‖ ^ 2 with hcc
  have hF : ∀ (i : Fin 2) (x : R2),
      (Layer.uFrPres (R.xi p.N) (pieceFam Pr p R Nprev j j).om i).g l s t x =
      (pieceFam Pr p R Nprev j j).om.g l s t x * cc i := by
    intro i x
    change (∑ q : Fin 2, Layer.requad q ((pieceFam Pr p R Nprev j j).om.g l q t x *
        Layer.perp ((l : ℝ) • R.xi p.N t) i /
      ‖(l : ℝ) • R.xi p.N t‖ ^ 2) 0 s) = _
    rw [Fin.sum_univ_two, hcc]
    obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    · simp only [Layer.requad, Fin.isValue, ↓reduceIte, one_ne_zero]; ring
    · simp only [Layer.requad, Fin.isValue, ↓reduceIte, one_ne_zero]; ring
  have hU0 : ∀ (i : Fin 2), (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om i).g 0 s t =
      fun _ ↦ 0 :=
    fun i ↦ piece_bands_ring_s_cyl_8_aux_vM0 g B.xc p.M R.X p.N _ i s t
  have hcc0 : l = 0 → ∀ i, cc i = 0 := fun hl i ↦ by rw [hcc]; simp [hl, Layer.perp]
  have hshape : ∀ (ll : ℕ) (x : R2),
      (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j .G4).g ll s t x =
      (if ll ≤ max (pieceFam Pr p R Nprev j j).om.L (pieceFam Pr p R Nprev j j).om.L then
        B.G t 0 * ((if ll ≤ (pieceFam Pr p R Nprev j j).om.L then
            (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 0).g ll s t x else 0) +
          (if ll ≤ (pieceFam Pr p R Nprev j j).om.L then
            -((Layer.uFrPres (R.xi p.N) (pieceFam Pr p R Nprev j j).om 0).g ll s t x) else
                0)) else 0) +
      (if ll ≤ max (pieceFam Pr p R Nprev j j).om.L (pieceFam Pr p R Nprev j j).om.L then
        B.G t 1 * ((if ll ≤ (pieceFam Pr p R Nprev j j).om.L then
            (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om 1).g ll s t x else 0) +
          (if ll ≤ (pieceFam Pr p R Nprev j j).om.L then
            -((Layer.uFrPres (R.xi p.N) (pieceFam Pr p R Nprev j j).om 1).g ll s t x) else
                0)) else 0) :=
    fun ll x ↦ rfl
  refine ⟨fun hdeg x ↦ ?_, fun _ hlL x ↦ ?_⟩
  · rcases hdeg with rfl | hlL
    · rw [hshape 0 x, hF 0 x, hF 1 x, hU0 0, hU0 1, hcc0 rfl 0, hcc0 rfl 1]; simp
    · rw [← hZj] at hlL
      rw [hshape l x, max_self]
      simp only [ite_eq_right hlL, add_zero]
  · rw [← hZj] at hlL ⊢
    have hXi : (l : ℝ) • R.xi p.N t = (l : ℝ) • (p.N • Layer.gradV (R.X t) 0) := by
      rw [row_G4_aux_xi R hM1]
    rw [hshape l x, max_self]
    simp only [ite_eq_left hlL]
    rw [hF 0 x, hF 1 x]
    have hWeq : ∀ i : Fin 2,
        (s = 0 → (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om i).g l s t x -
            (pieceFam Pr p R Nprev j j).om.g l s t x * cc i =
          wSRing g (B.xc t) p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l 0 t) p.M x i -
            wCRing g (B.xc t) p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l 1 t) p.M x i) ∧
        (s = 1 → (vMpres g B.xc p.M R.X p.N (pieceFam Pr p R Nprev j j).om i).g l s t x -
            (pieceFam Pr p R Nprev j j).om.g l s t x * cc i =
          wCRing g (B.xc t) p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l 0 t) p.M x i +
            wSRing g (B.xc t) p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l 1 t) p.M x i) := by
      intro i
      constructor
      · rintro rfl
        rw [row_G4_aux_WS, hcc, hXi]
        simp only [wCRing]
        change (∑ q : Fin 2, Layer.requad q
            ((vSRing g (B.xc t) p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x) i)
          ((vCRing g (B.xc t) p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x) i)
            0) - _ = _
        rw [Fin.sum_univ_two]
        simp only [Layer.requad, Fin.isValue, ↓reduceIte, one_ne_zero]
        ring
      · rintro rfl
        rw [row_G4_aux_WS, hcc, hXi]
        simp only [wCRing]
        change (∑ q : Fin 2, Layer.requad q
            ((vSRing g (B.xc t) p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x) i)
          ((vCRing g (B.xc t) p.N l (R.X t) ((pieceFam Pr p R Nprev j j).om.g l q t) p.M x) i)
            1) - _ = _
        rw [Fin.sum_univ_two]
        simp only [Layer.requad, Fin.isValue, ↓reduceIte, one_ne_zero]
        ring
    obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    · have h0 := (hWeq 0).1 rfl
      have h1 := (hWeq 1).1 rfl
      simp only [Fin.isValue, ↓reduceIte]
      linear_combination (B.G t 0) * h0 + (B.G t 1) * h1
    · have h0 := (hWeq 0).2 rfl
      have h1 := (hWeq 1).2 rfl
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      linear_combination (B.G t 0) * h0 + (B.G t 1) * h1

/-- The envelopes of all pieces are supported in a closed ball of radius `ρ' < γ* ℓ`. -/
private theorem trow_G4_aux_suppClosed (g : RingGeom) (Pr : Layer.Profiles)
    (p : Layer.LayerParams) {κ : ℝ}
    {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev Cg : ℝ)
    (hH : RecipeHyp p R K Nprev Cg) :
    ∃ ρ' : ℝ, ρ' < p.gammaStar * p.ell ∧ ∀ t ∈ Icc B.tIn B.τ, ∀ j, 1 ≤ j → ∀ (l : ℕ) (q : Fin 2),
      tsupport ((piece Pr p R Nprev j).th.g l q t) ⊆ Metric.closedBall 0 ρ' ∧
      tsupport ((piece Pr p R Nprev j).om.g l q t) ⊆ Metric.closedBall 0 ρ' := by
  have hwf := hH.wf
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  obtain ⟨c, hc1, hc⟩ := exists_lt_subset_ball (isClosed_tsupport _) Pr.hf.smooth.support_subset
  have hell : 0 < p.ell := by
    unfold Layer.LayerParams.ell Layer.LayerParams.N
    exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hγ : 0 < p.gammaStar := by
    have h1 := hH.deform B.tIn htIn B.tIn htIn
    rw [R.flow.init B.tIn htIn, ContinuousLinearMap.norm_id] at h1
    linarith
  refine ⟨p.gammaStar * c * p.ell, by nlinarith [mul_pos hγ hell], fun t ht j hj l q ↦ ?_⟩
  have hr₀ := g.r₀_pos
  have hVopen : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) :=
    isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hV0 : (0 : R2) ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    change -(3 * g.r₀ / 4) < (0 : R2) 1; simp only [Fin.isValue, PiLp.zero_apply, Left.neg_neg_iff,
        Nat.ofNat_pos, div_pos_iff_of_pos_right, mul_pos_iff_of_pos_left]; positivity
  have hsub : Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
      {z : ℝ × R2 | z.1 ∈ Icc B.tIn B.τ ∧ z.2 ∈ halfPlaneN g (B.xc z.1)} := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hx : -(3 * g.r₀ / 4) < z.2 1 := hz.2
    have hok := hwf.node_ok z.1 hz.1
    unfold RingGeom.NodeOK at hok
    have h1 : |B.xc z.1 1| ≤ ‖B.xc z.1‖ := by
      have := PiLp.norm_apply_le (B.xc z.1) 1; rwa [Real.norm_eq_abs] at this
    have hR := g.R₀_le
    change 0 < g.radN (B.xc z.1) z.2
    have e : g.radN (B.xc z.1) z.2 = g.r₀ + B.xc z.1 1 + z.2 1 := by cas
    rw [e]
    linarith [neg_abs_le (B.xc z.1 1)]
  have hUslab : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) := by
    exact hwf.smoothU.mono hsub
  have hDc : ContinuousOn (fun t ↦ B.D t) (Icc B.tIn B.τ) :=
    continuousOn_D_of_contDiffOn B.toBackground hwf.tIn_lt hVopen hV0 hUslab
  obtain ⟨hrows, -⟩ := layer_tsupport_subset_seedSupp_ring Pr p R K Nprev Cg hH t ht
  have hseed : seedSupp Pr p R t ⊆ Metric.closedBall (0 : R2) (p.gammaStar * c * p.ell) := by
    intro x hx
    have hy : R.Phi B.tIn t x ∈ tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)) := hx
    have hy' : p.ell⁻¹ • R.Phi B.tIn t x ∈ tsupport Pr.f := by
      have hsub : tsupport (fun y : R2 ↦ Pr.f (p.ell⁻¹ • y)) ⊆
          (fun y : R2 ↦ p.ell⁻¹ • y) ⁻¹' tsupport Pr.f :=
        closure_minimal (fun y hy ↦ subset_closure (by simpa using hy))
          ((isClosed_tsupport _).preimage (continuous_const_smul _))
      exact hsub hy
    have hlt : ‖R.Phi B.tIn t x‖ ≤ c * p.ell := by
      have h1 := hc hy'
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos hell] at h1
      rw [inv_mul_lt_iff₀ hell] at h1
      linarith
    have hinv : R.Phi t B.tIn (R.Phi B.tIn t x) = x := by
      have h := Layer.linPropagator_inv (fun t ↦ B.D t) B.tIn B.τ hDc R.Phi R.flow B.tIn htIn t ht
      simpa using DFunLike.congr_fun h x
    rw [Metric.mem_closedBall, dist_zero_right, ← hinv]
    calc ‖R.Phi t B.tIn (R.Phi B.tIn t x)‖ ≤ ‖R.Phi t B.tIn‖ * ‖R.Phi B.tIn t x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ p.gammaStar * (c * p.ell) :=
          mul_le_mul (hH.deform B.tIn htIn t ht) hlt (norm_nonneg _) hγ.le
      _ = p.gammaStar * c * p.ell := by ring
  exact ⟨(hrows j hj l q).1.trans hseed, (hrows j hj l q).2.1.trans hseed⟩

/-- A time-dependent envelope bound with constant `C₀` also holds with `|C₀|`. -/
private theorem trow_G4_aux_etb (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ} {g : RingGeom}
    {B : NodeBackground g}
    (R : NodeRecipeKin κ p.M B) (Nprev C₀ Lr : ℝ) (hLr : 0 ≤ Lr) (hNpos : 0 < p.N)
    (hlog : 1 ≤ Real.log p.N)
    (hnu : 0 ≤ B.nu κ p.N) (i j' k : ℕ) (t : ℝ) (henv : 0 ≤ envScale p R i t)
    (h : EnvTimeBoundAtR p R (pieces Pr p R Nprev) (fun _ ↦ C₀) Lr i j' k t) :
    EnvTimeBoundAtR p R (pieces Pr p R Nprev) (fun _ ↦ |C₀|) Lr i j' k t := by
  have hC : C₀ * Real.log p.N ^ C₀ ≤ |C₀| * Real.log p.N ^ |C₀| := by
    rcases le_or_gt 0 C₀ with hc | hc
    · rw [abs_of_nonneg hc]
    · have h1 : C₀ * Real.log p.N ^ C₀ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc.le (Real.rpow_nonneg (by linarith) _)
      have h2 : 0 ≤ |C₀| * Real.log p.N ^ |C₀| :=
        mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)
      linarith
  have hlp : ∀ m : ℕ, 0 ≤ Layer.lamPow p m := fun m ↦ Real.rpow_nonneg hNpos.le _
  intro l q
  obtain ⟨h1, h2⟩ := h l q
  have hX : 0 ≤ Lr ^ j' * envScale p R i t * Layer.lamPow p (k + j') :=
    mul_nonneg (mul_nonneg (pow_nonneg hLr _) henv) (hlp _)
  have hmono : C₀ * Real.log p.N ^ C₀ * Lr ^ j' * envScale p R i t * Layer.lamPow p (k + j') ≤
      |C₀| * Real.log p.N ^ |C₀| * Lr ^ j' * envScale p R i t * Layer.lamPow p (k + j') := by
        nlinarith
  exact ⟨h1.trans (ENNReal.ofReal_le_ofReal hmono),
    h2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hmono (mul_nonneg hnu (Nat.cast_nonneg l))))⟩

set_option maxHeartbeats 800000 in
-- 296058 heartbeats: 18 `positivity`, 15 `linarith`, 14 `simp`; 427-line proof, 14-line statement
/-- Time row G4: given time-dependent envelope bounds on the pieces, the `n`-th time derivative of
the frozen source of piece `j` satisfies the swirl time row with exponent `-2β`. -/
theorem trow_G4 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m n j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (jt : ℕ) (L : ℝ), BgTimeDataRing κ p B K jt L → Nprev ≤ L → n ≤ jt →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ jt, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      j ≤ p.M →
      EnvTimeBoundUpToR p R (pieces Pr p R Nprev) (fun _ ↦ C₀) (L + bbar * B.sigma κ) j n
        (m + 2 * p.M + 3) →
      TimeRowHoldsGamma (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C
        (L + bbar * B.sigma κ) j n m .G4 (-(2 * p.β)) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun i n k _ C₀ ↦ ⟨0, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨cX, hcX1, Nα, hα2⟩ := timeRows_phaseFactors_ring g β Cg
  obtain ⟨Nb, hbr⟩ := envTimeRows_of_envTimeBound_ring g β Cg
  obtain ⟨N4, hN4⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by positivity)
  refine ⟨max 0 (max Nα (max Nb N4)), fun k n i hi C₀ ↦ ?_⟩
  obtain ⟨Cw, hCw, ew, hwr⟩ := trow_G4_aux_wrows g n (k + 2 * Mβ + 3)
  obtain ⟨Cb, hCbdef⟩ : ∃ Cb : ℝ, Cb = ∑ _k' ∈ Finset.range (k + 2 * Mβ + 3 + 1), |C₀| := ⟨_, rfl⟩
  have hCb0 : 0 ≤ Cb := by rw [hCbdef]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨num, hnum⟩ : ∃ num : ℝ, num = 16 * 2 ^ k * ((n : ℝ) + 1) ^ 2 * 2 ^ n := ⟨_, rfl⟩
  have hnum0 : 0 ≤ num := by rw [hnum]; positivity
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℝ, A₀ = num * 2 ^ (n + 1) * Cw * Layer.rowG cX (n + 1) ^ n * Cb *
      (2 + 2 * (cX + 1)) ^ ew := ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = |Cg| * ((2 * ew + 4 * n + 5 : ℕ) : ℝ) + Cb := ⟨_, rfl⟩
  have hrG1 : 1 ≤ Layer.rowG cX (n + 1) := one_le_pow₀ hcX1
  have hA00 : 0 ≤ A₀ := by rw [hA₀]; positivity
  refine ⟨max A₀ a₀ + |Cg|, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA j L hBT _ hnj bbar hb _ _ hEnv l s
  have hG := hH.gauge
  change Layer.EnvSmooth (Icc B.tIn B.τ)
      ((Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev i) i .G4).g l s) ∧
    ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
        (fun s' ↦ (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev i) i .G4).g l s s' x)
          (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal ((max A₀ a₀ + |Cg|) * Real.log p.N ^ (max A₀ a₀ + |Cg|) * B.sigma κ *
        (L + bbar * B.sigma κ) ^ n *
        envScale p R i t * Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β)))
  have hpNα : Nα ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hpN
  have hpNb : Nb ≤ p.N :=
    le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hpN
  have hpN4 : N4 ≤ p.N :=
    le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hpN
  have hpM : p.M = Mβ := by simp only [Layer.LayerParams.M, hpβ, hMβ]
  have hab := hH.wf.tIn_lt
  obtain ⟨hNpos, hN1', hlog1, hg1, hgpow, hνN, hν0, hγpos, _⟩ :=
    Layer.timeRows_rowTh_frozen_aux_facts p K Nprev Cg hG
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog1
  have hP : ∀ t ∈ Icc B.tIn B.τ,
      PhaseRegimeRing g (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) := hH.phase
  have hM1 : 1 ≤ p.M := by linarith
  have hP0 : 0 ≤ K.P := le_trans zero_le_one K.P_one
  have hP1 : 1 ≤ K.P := K.P_one
  have hPg : K.P ≤ p.gauge Cg := hG.P
  have hL1 : 1 ≤ L := K.P_one.trans hBT.planar.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hBTn : BgTimeDataRing κ p B K n L := bgTimeDataRing_mono hBT hnj
  have hMX := Xt_le_gauge_ring g Cg p R K Nprev hH
  have hPTR1 := hα2 p hpβ hpNα R K Nprev hH hA n L hBTn (p.gauge Cg ^ 2) hMX hL1
  have hPTR : Layer.PhaseTimeRows (Icc B.tIn B.τ) R.X (2 * (p.gammaStar * p.ell)) n
      (cX * (1 + |p.gauge Cg ^ 2|)) K.P
      (Layer.rowG cX (n + 1) * (L + K.P ^ 2)) :=
    ⟨hPTR1.1, hPTR1.2.1, hPTR1.2.2.1, hPTR1.2.2.2.1, fun n' h1 hn' ↦
      hPTR1.2.2.2.2 n' h1 (Nat.le_succ_of_le hn')⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = p.N ^ (2 * p.β) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; exact Real.rpow_pos_of_pos hNpos _
  have hPlam : K.P ≤ lam := by
    refine hPg.trans ?_
    have h := hN4 p.N hpN4
    rw [one_mul, ← hpβ] at h
    unfold Layer.LayerParams.gauge; rw [hlam]; exact h
  have hlam1 : 1 ≤ lam := hP1.trans hPlam
  obtain ⟨Lr, hLrdef⟩ : ∃ Lr : ℝ, Lr = L + bbar * B.sigma κ := ⟨_, rfl⟩
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbs : 0 ≤ bbar * B.sigma κ := mul_nonneg hb hσ0
  have hLr1 : 1 ≤ Lr := by rw [hLrdef]; linarith only [hL1, hbs]
  have hLr0 : 0 ≤ Lr := zero_le_one.trans hLr1
  have hLLr : L ≤ Lr := by rw [hLrdef]; linarith only [hbs]
  have henv0 : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i t := by
    intro t ht; unfold envScale
    have h2 : 0 < p.thetaSeed := p.thetaSeed_pos
    exact mul_nonneg (mul_nonneg (hA t ht).1 h2.le) (Real.rpow_nonneg hNpos.le _)
  have hEnv' : ∀ n' ≤ n, ∀ k' ≤ k + 2 * p.M + 3, ∀ t ∈ Icc B.tIn B.τ,
      EnvTimeBoundAtR p R (pieces Pr p R Nprev) (fun _ ↦ |C₀|) Lr i n' k' t :=
        fun n' hn' k' hk' t ht ↦ by
    rw [hLrdef]
    exact trow_G4_aux_etb Pr p R Nprev C₀ (L + bbar * B.sigma κ) (by rw [← hLrdef]; exact hLr0)
        hNpos hlog1 hν0
      i n' k' t (henv0 t ht) (hEnv i hi le_rfl n' hn' k' hk' t ht)
  obtain ⟨ρ', hρ', hsuppC⟩ := trow_G4_aux_suppClosed g Pr p R K Nprev Cg hH
  have hZs : ∀ (l : ℕ) (q : Fin 2),
      Layer.EnvSmooth (Icc B.tIn B.τ) (((pieces Pr p R Nprev) i).th.g l q) ∧
      Layer.EnvSmooth (Icc B.tIn B.τ) (((pieces Pr p R Nprev) i).om.g l q) := fun l q ↦
    ⟨(piece_jointSmooth_ring Pr β Cg p hpβ R K Nprev hH i hi l q).1,
      (piece_jointSmooth_ring Pr β Cg p hpβ R K Nprev hH i hi l q).2.1⟩
  have hZsupp : ∀ (l : ℕ) (q : Fin 2), ∀ t ∈ Icc B.tIn B.τ,
      tsupport (((pieces Pr p R Nprev) i).th.g l q t) ⊆ Metric.closedBall 0 ρ' ∧
      tsupport (((pieces Pr p R Nprev) i).om.g l q t) ⊆ Metric.closedBall 0 ρ' :=
        fun l q t ht ↦ hsuppC t ht i hi l q
  have hbridge := hbr p hpβ hpNb R K Nprev hH hA (pieces Pr p R Nprev) (fun _ ↦ |C₀|) Lr i n
      (k + 2 * p.M + 3) hi
    (fun _ ↦ abs_nonneg _) hLr0 hZs ρ' hρ' hZsupp hEnv'
  have hRHS0 : ∀ t ∈ Icc B.tIn B.τ, 0 ≤
      max A₀ a₀ * Real.log p.N ^ max A₀ a₀ * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
      Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β)) := by
    intro t ht
    have h1 : 0 ≤ max A₀ a₀ := hA00.trans (le_max_left _ _)
    have h2 : 0 ≤ Real.log p.N ^ max A₀ a₀ := Real.rpow_nonneg hlog0 _
    have h3 : 0 ≤ (L + bbar * B.sigma κ) ^ n := by rw [← hLrdef]; exact pow_nonneg hLr0 _
    have h4 := henv0 t ht
    have h5 : 0 ≤ Layer.lamPow p (k + n) := Real.rpow_nonneg hNpos.le _
    have h6 : 0 ≤ p.N ^ (-(2 * p.β)) := Real.rpow_nonneg hNpos.le _
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) h5) h6
  obtain ⟨-, hσ1⟩ := row_G1_aux_sigma p hG hlog1
  have hC0' : 0 ≤ max A₀ a₀ := hA00.trans (le_max_left _ _)
  have hσins : max A₀ a₀ * Real.log p.N ^ max A₀ a₀ ≤
      (max A₀ a₀ + |Cg|) * Real.log p.N ^ (max A₀ a₀ + |Cg|) * B.sigma κ := by
    have hLgpos : 0 < Real.log p.N := by linarith
    have h1 : Real.log p.N ^ max A₀ a₀ * Real.log p.N ^ (Cg / 2) ≤
        Real.log p.N ^ (max A₀ a₀ + |Cg|) := by
      rw [← Real.rpow_add hLgpos]
      exact Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith [le_abs_self Cg, abs_nonneg Cg])
    have h2 : max A₀ a₀ ≤ max A₀ a₀ + |Cg| := le_add_of_nonneg_right (abs_nonneg _)
    calc max A₀ a₀ * Real.log p.N ^ max A₀ a₀ =
          max A₀ a₀ * Real.log p.N ^ max A₀ a₀ * 1 := (mul_one _).symm
      _ ≤ max A₀ a₀ * Real.log p.N ^ max A₀ a₀ * (B.sigma κ * Real.log p.N ^ (Cg / 2)) :=
          mul_le_mul_of_nonneg_left hσ1 (mul_nonneg hC0' (Real.rpow_nonneg hLgpos.le _))
      _ = max A₀ a₀ * (Real.log p.N ^ max A₀ a₀ * Real.log p.N ^ (Cg / 2)) * B.sigma κ := by ring
      _ ≤ (max A₀ a₀ + |Cg|) * Real.log p.N ^ (max A₀ a₀ + |Cg|) * B.sigma κ := by
          have : 0 ≤ Real.log p.N ^ (max A₀ a₀ + |Cg|) := Real.rpow_nonneg hLgpos.le _
          gcongr
  have hconv : ∀ t ∈ Icc B.tIn B.τ,
      max A₀ a₀ * Real.log p.N ^ max A₀ a₀ * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
        Layer.lamPow p (k + n) *
        p.N ^ (-(2 * p.β)) ≤
      (max A₀ a₀ + |Cg|) * Real.log p.N ^ (max A₀ a₀ + |Cg|) * B.sigma κ *
        (L + bbar * B.sigma κ) ^ n *
        envScale p R i t * Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β)) := by
    intro t ht
    have hrest : 0 ≤ (L + bbar * B.sigma κ) ^ n * envScale p R i t * Layer.lamPow p (k + n) * p.N ^
        (-(2 * p.β)) := by
      rw [← hLrdef]; have := henv0 t ht; have : 0 ≤ Layer.lamPow p (k + n) :=
        Real.rpow_nonneg hNpos.le _
      have : 0 ≤ p.N ^ (-(2 * p.β)) := Real.rpow_nonneg hNpos.le _
      positivity
    calc max A₀ a₀ * Real.log p.N ^ max A₀ a₀ * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
          Layer.lamPow p (k + n) *
          p.N ^ (-(2 * p.β))
        = (max A₀ a₀ * Real.log p.N ^ max A₀ a₀) *
          ((L + bbar * B.sigma κ) ^ n * envScale p R i t * Layer.lamPow p (k + n) *
          p.N ^ (-(2 * p.β))) := by ring
      _ ≤ ((max A₀ a₀ + |Cg|) * Real.log p.N ^ (max A₀ a₀ + |Cg|) * B.sigma κ) *
          ((L + bbar * B.sigma κ) ^ n *
          envScale p R i t * Layer.lamPow p (k + n) * p.N ^
            (-(2 * p.β))) := mul_le_mul_of_nonneg_right hσins hrest
      _ = (max A₀ a₀ + |Cg|) * Real.log p.N ^ (max A₀ a₀ + |Cg|) * B.sigma κ *
          (L + bbar * B.sigma κ) ^ n *
          envScale p R i t * Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β)) := by ring
  have hdegen : (∀ s' ∈ Icc B.tIn B.τ, ∀ x,
      (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev i) i .G4).g l s s' x = 0) →
      Layer.EnvSmooth (Icc B.tIn B.τ)
        ((Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev i) i .G4).g l s) ∧
      ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
          (fun s' ↦ (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev i) i .G4).g l s s' x)
            (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (max A₀ a₀ * Real.log p.N ^ max A₀ a₀ * (L + bbar * B.sigma κ) ^ n *
          envScale p R i t *
          Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β))) := by
    intro hz
    refine ⟨(contDiffOn_const (c := (0 : ℝ))).congr fun z hz' ↦ hz z.1 hz'.1 z.2, fun t ht ↦ ?_⟩
    refine Analysis.cnorm_le_of_forall_le fun w _ y ↦ ?_
    have hfun :
        (fun x ↦ iteratedDerivWithin n (fun s' ↦
          (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev i) i .G4).g l s s' x)
        (Icc B.tIn B.τ) t) = fun _ ↦ iteratedDerivWithin n (fun _ ↦ (0 : ℝ)) (Icc B.tIn B.τ) t := by
      funext x
      exact iteratedDerivWithin_congr (f := fun s' ↦
          (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev i) i .G4).g l s s' x)
        (g := fun _ ↦ (0 : ℝ)) (fun s' hs' ↦ hz s' hs' x) ht
    have h0 : iteratedPartialDeriv w (fun _ ↦
        iteratedDerivWithin n (fun _ ↦ (0 : ℝ)) (Icc B.tIn B.τ) t) y = 0 := by
      have := Layer.timeRows_parA_aux_cmul (a := B.tIn)
          (b := B.τ) (0 : ℝ) (fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ)) n t w y
      simpa using this
    rw [hfun, h0, abs_zero]
    exact hRHS0 t ht
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · have h := hdegen fun s' _ x ↦ (trow_G4_aux_coef g Pr p R Nprev hM1 i s' 0 s).1 (Or.inl rfl) x
    exact ⟨h.1, fun t ht ↦ (h.2 t ht).trans (ENNReal.ofReal_le_ofReal (hconv t ht))⟩
  by_cases hlL : l ≤ (piece Pr p R Nprev i).om.L
  swap
  · have h := hdegen fun s' _ x ↦ (trow_G4_aux_coef g Pr p R Nprev hM1 i s' l s).1 (Or.inr hlL) x
    exact ⟨h.1, fun t ht ↦ (h.2 t ht).trans (ENNReal.ofReal_le_ofReal (hconv t ht))⟩
  have hl1r : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hl0 : (0 : ℝ) < l := zero_lt_one.trans_le hl1r
  have hCb' : ((k + 2 * p.M + 3 + 1 : ℕ) : ℝ) * |C₀| = Cb := by cas
  have hEω : ∀ q : Fin 2, Layer.EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i).om.g l q)
      (p.gammaStar * p.ell)
      (fun n' t' ↦ B.nu κ p.N * l *
        (Cb * Real.log p.N ^ Cb * Lr ^ n' * envScale p R i t' * Layer.lamPow p n'))
      lam (p.N * l) n (k + 2 * Mβ + 3) := by
    intro q
    have h := (hbridge l hl1 q).2
    simp only [pieces, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    rw [hCb'] at h
    rw [← hpM, hlam]
    exact h
  obtain ⟨Bx, hBx⟩ : ∃ Bx : ℝ, Bx = p.gammaStar + K.CX + cX * (1 + |p.gauge Cg ^ 2|) + K.P :=
    ⟨_, rfl⟩
  obtain ⟨Rr, hRr⟩ : ∃ Rr : ℝ, Rr = K.P ^ 2 * (Layer.rowG cX (n + 1) * (L + K.P ^ 2)) := ⟨_, rfl⟩
  obtain ⟨mix, hmix⟩ : ∃ mix : ℝ, mix = (p.gammaStar * p.ell) + lam / (p.N * l) := ⟨_, rfl⟩
  have hCX0 := (hP B.tIn (left_mem_Icc.2 hab.le)).CX_pos
  have hell0 := (hP B.tIn (left_mem_Icc.2 hab.le)).ℓ'_pos
  have hBx0 : 0 ≤ Bx := by rw [hBx]; positivity
  have hmix0 : 0 ≤ mix := by rw [hmix]; positivity
  have hRr0 : 0 ≤ Rr := by rw [hRr]; positivity
  have hLRr : L ≤ Rr := by
    rw [hRr]
    have h1 : L ≤ L + K.P ^ 2 := le_add_of_nonneg_right (by positivity)
    have h2 : L + K.P ^ 2 ≤ Layer.rowG cX (n + 1) * (L + K.P ^ 2) :=
      le_mul_of_one_le_left (by positivity) hrG1
    have h3 : Layer.rowG cX (n + 1) * (L + K.P ^ 2) ≤
        K.P ^ 2 * (Layer.rowG cX (n + 1) * (L + K.P ^ 2)) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hP1)
    linarith only [h1, h2, h3]
  obtain ⟨Cst, hCst⟩ : ∃ Cst : ℝ, Cst = Cw * Bx ^ ew * mix / (p.N * l) := ⟨_, rfl⟩
  have hCst0 : 0 ≤ Cst := by rw [hCst]; positivity
  have hΘ1 : 1 ≤ Layer.rowG cX (n + 1) * (L + K.P ^ 2) := by
    have : 1 ≤ L + K.P ^ 2 := by nlinarith [hL1, hP1]
    exact one_le_mul_of_one_le_of_one_le hrG1 this
  have hΘL : L ≤ Layer.rowG cX (n + 1) * (L + K.P ^ 2) := by
    have h1 : L ≤ L + K.P ^ 2 := le_add_of_nonneg_right (by positivity)
    exact h1.trans (le_mul_of_one_le_left (by positivity) hrG1)
  have hxcr : ∀ n', 1 ≤ n' → n' ≤ n → ∀ t ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin n' B.xc (Icc B.tIn B.τ) t‖ ≤
        K.P * (Layer.rowG cX (n + 1) * (L + K.P ^ 2)) ^ n' := by
    intro n' hn1 hn' t ht
    obtain ⟨i', rfl⟩ : ∃ i', n' = i' + 1 := ⟨n' - 1, by omega⟩
    have h := hBTn.dtXc i' (by omega) t ht
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hP0)
    calc L ^ i' ≤ (Layer.rowG cX (n + 1) * (L + K.P ^ 2)) ^ i' := pow_le_pow_left₀ hL0 hΘL _
      _ ≤ (Layer.rowG cX (n + 1) * (L + K.P ^ 2)) ^ (i' + 1) := pow_le_pow_right₀ hΘ1 (by omega)
  have hr0lam : g.r₀⁻¹ ≤ lam := by
    refine hH.r0_gauge.2.trans ?_
    have h := hN4 p.N hpN4
    rw [one_mul, ← hpβ] at h
    unfold Layer.LayerParams.gauge; rw [hlam]; exact h
  have hWall := hwr hab B.xc hH.wf.node_ok hH.wf.smoothxc R.X p.M p.gammaStar K.CX
      (p.gammaStar * p.ell)
    (cX * (1 + |p.gauge Cg ^ 2|)) K.P (Layer.rowG cX (n + 1) * (L + K.P ^ 2)) K.P hP hPTR hP1
      hxcr p.N hN1' l hl1
  have hW := fun q : Fin 2 ↦ (hWall ((piece Pr p R Nprev i).om.g l q) _ lam (hEω q) hPlam hr0lam).2
  have hwf := fun q : Fin 2 ↦ (hWall ((piece Pr p R Nprev i).om.g l q) _ lam (hEω q) hPlam hr0lam).1
  have hGr := fun i0 : Fin 2 ↦
      Layer.timeRows_rowTh_frozen_aux_Grows hab (fun s ↦ B.G s) hBT.planar.smoothG n
    (fun c ↦ 4 * K.P ^ 2 * L ^ c) (fun c hc t ht ↦ hBTn.planar.dtG' c hc t ht) i0
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = if s = 0 then -1 else 1 := ⟨_, rfl⟩
  have hσ : |σ| = 1 := by rw [hσdef]; split_ifs <;> simp
  obtain ⟨Af, hAf⟩ : ∃ Af : Fin 2 → ℝ → R2 → ℝ, Af = fun i0 s' x ↦ if s = 0 then
      wSRing g (B.xc s') p.N l (R.X s') ((piece Pr p R Nprev i).om.g l 0 s') p.M x i0 else
      wCRing g (B.xc s') p.N l (R.X s') ((piece Pr p R Nprev i).om.g l 0 s') p.M x i0 := ⟨_, rfl⟩
  obtain ⟨Bf, hBf⟩ : ∃ Bf : Fin 2 → ℝ → R2 → ℝ, Bf = fun i0 s' x ↦ if s = 0 then
      wCRing g (B.xc s') p.N l (R.X s') ((piece Pr p R Nprev i).om.g l 1 s') p.M x i0 else
      wSRing g (B.xc s') p.N l (R.X s') ((piece Pr p R Nprev i).om.g l 1 s') p.M x i0 := ⟨_, rfl⟩
  have hAfS : ∀ i0, Layer.EnvSmooth (Icc B.tIn B.τ) (Af i0) := by
    intro i0; by_cases hs0 : s = 0
    · rw [hAf]; simp only [hs0, Fin.isValue, ↓reduceIte]; exact ((hwf 0) p.M i0).1
    · rw [hAf]; simp only [hs0, Fin.isValue, ↓reduceIte]; exact ((hwf 0) p.M i0).2
  have hBfS : ∀ i0, Layer.EnvSmooth (Icc B.tIn B.τ) (Bf i0) := by
    intro i0; by_cases hs0 : s = 0
    · rw [hBf]; simp only [hs0, Fin.isValue, ↓reduceIte]; exact ((hwf 1) p.M i0).2
    · rw [hBf]; simp only [hs0, Fin.isValue, ↓reduceIte]; exact ((hwf 1) p.M i0).1
  have hcoefJ : ∀ s' ∈ Icc B.tIn B.τ, ∀ x,
      (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev i) i .G4).g l s s' x =
        (Af 0 s' x + σ * Bf 0 s' x) * B.G s' 0 + (Af 1 s' x + σ * Bf 1 s' x) * B.G s' 1 := by
    intro s' _ x
    have h := (trow_G4_aux_coef g Pr p R Nprev hM1 i s' l s).2 hl1 hlL x
    rw [h, hAf, hBf, hσdef]
    by_cases hs0 : s = 0
    · simp only [hs0, Fin.isValue, ↓reduceIte]; ring
    · simp only [hs0, Fin.isValue, ↓reduceIte]; ring
  have hAll : ∀ t ∈ Icc B.tIn B.τ,
      Layer.EnvSmooth (Icc B.tIn B.τ)
        ((Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev i) i .G4).g l s) ∧
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
          (fun s' ↦ (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev i) i .G4).g l s s' x)
            (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (max A₀ a₀ * Real.log p.N ^ max A₀ a₀ * (L + bbar * B.sigma κ) ^ n *
          envScale p R i t *
          Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β))) := by
    intro t ht
    have hGpt : ∀ c ≤ n, 0 ≤ B.nu κ p.N * l *
        (Cb * Real.log p.N ^ Cb * Lr ^ c * envScale p R i t * Layer.lamPow p c) := by
      intro c _
      have h1 := henv0 t ht
      have h2 : 0 ≤ Layer.lamPow p c := Real.rpow_nonneg hNpos.le _
      have h3 : 0 ≤ Real.log p.N ^ Cb := Real.rpow_nonneg hlog0 _
      positivity
    have hrowsAB : ∀ (q : Fin 2) (i0 : Fin 2), ∀ c ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin c
            (fun s' ↦ wSRing g (B.xc s') p.N l (R.X s')
              ((piece Pr p R Nprev i).om.g l q s') p.M x i0) (Icc B.tIn B.τ) t) y| ≤
          Cst * Layer.phaseConv (fun n' t' ↦
            B.nu κ p.N * l * (Cb * Real.log p.N ^ Cb * Lr ^ n' *
              envScale p R i t' * Layer.lamPow p n'))
            Rr c t * lam ^ w.length ∧
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin c
            (fun s' ↦ wCRing g (B.xc s') p.N l (R.X s')
              ((piece Pr p R Nprev i).om.g l q s') p.M x i0) (Icc B.tIn B.τ) t) y| ≤
          Cst * Layer.phaseConv (fun n' t' ↦
            B.nu κ p.N * l * (Cb * Real.log p.N ^ Cb * Lr ^ n' *
              envScale p R i t' * Layer.lamPow p n'))
            Rr c t * lam ^ w.length := by
      intro q i0 c hc w hw y
      have h := hW q c hc t ht p.M w (by rw [hpM]; omega) i0 y
      rw [← hBx, ← hRr, ← hmix] at h
      have e : Cw * Bx ^ ew * (Layer.phaseConv (fun n' t' ↦ B.nu κ p.N * l *
          (Cb * Real.log p.N ^ Cb * Lr ^ n' * envScale p R i t' * Layer.lamPow p n'))
            Rr c t / (p.N *
            l) * mix * lam ^ w.length) =
          Cst * Layer.phaseConv (fun n' t' ↦ B.nu κ p.N * l *
          (Cb * Real.log p.N ^ Cb * Lr ^ n' * envScale p R i t' * Layer.lamPow p n')) Rr c t *
            lam ^ w.length := by
        rw [hCst]; ring
      rw [e] at h
      exact h
    have hArows : ∀ i0 : Fin 2, ∀ c ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin c (fun s' ↦ Af i0 s' x) (Icc B.tIn B.τ) t) y| ≤
          Cst * Layer.phaseConv (fun n' t' ↦
            B.nu κ p.N * l * (Cb * Real.log p.N ^ Cb * Lr ^ n' *
              envScale p R i t' * Layer.lamPow p n'))
            Rr c t * lam ^ w.length := by
      intro i0 c hc w hw y; by_cases hs0 : s = 0
      · rw [hAf]; simp only [hs0, Fin.isValue, ↓reduceIte]; exact (hrowsAB 0 i0 c hc w hw y).1
      · rw [hAf]; simp only [hs0, Fin.isValue, ↓reduceIte]; exact (hrowsAB 0 i0 c hc w hw y).2
    have hBrows : ∀ i0 : Fin 2, ∀ c ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin c (fun s' ↦ Bf i0 s' x) (Icc B.tIn B.τ) t) y| ≤
          Cst * Layer.phaseConv (fun n' t' ↦
            B.nu κ p.N * l * (Cb * Real.log p.N ^ Cb * Lr ^ n' *
              envScale p R i t' * Layer.lamPow p n'))
            Rr c t * lam ^ w.length := by
      intro i0 c hc w hw y; by_cases hs0 : s = 0
      · rw [hBf]; simp only [hs0, Fin.isValue, ↓reduceIte]; exact (hrowsAB 1 i0 c hc w hw y).2
      · rw [hBf]; simp only [hs0, Fin.isValue, ↓reduceIte]; exact (hrowsAB 1 i0 c hc w hw y).1
    have hcore := Layer.timeRows_rowTh_frozen_aux_core hab Af Bf hAfS hBfS σ hσ (fun s ↦ B.G s)
        hBT.planar.smoothG K.P L Rr Cst lam hL0
      hLRr hCst0 hlam1 n k t ht
      (fun n' t' ↦ B.nu κ p.N * l *
        (Cb * Real.log p.N ^ Cb * Lr ^ n' * envScale p R i t' * Layer.lamPow p n'))
      hGpt (fun i0 c hc t' ht' ↦ (hGr i0).2 c hc t' ht') hArows hBrows _ hcoefJ
    refine ⟨hcore.1, hcore.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    obtain ⟨pcn, hpcn⟩ : ∃ pcn : ℝ, pcn = Layer.phaseConv (fun n' t' ↦ B.nu κ p.N * l *
        (Cb * Real.log p.N ^ Cb * Lr ^ n' * envScale p R i t' * Layer.lamPow p n')) Rr
          n t := ⟨_, rfl⟩
    rw [← hpcn]
    have hlp0 : ∀ m : ℕ, 0 ≤ Layer.lamPow p m := fun m ↦ Real.rpow_nonneg hNpos.le _
    have hlpmono : ∀ a ≤ n, Layer.lamPow p a ≤ Layer.lamPow p n := fun a ha ↦ by
      unfold Layer.lamPow
      refine Real.rpow_le_rpow_of_exponent_le hN1' ?_
      have hβ0 : 0 ≤ 2 * p.β := by have := p.β_pos; linarith only [this]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha) hβ0
    have hlamk : lam ^ k = Layer.lamPow p k := by
      rw [hlam, Layer.lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    have hlamadd : Layer.lamPow p k * Layer.lamPow p n = Layer.lamPow p (k + n) := by
      unfold Layer.lamPow; rw [← Real.rpow_add hNpos]; congr 1; push_cast; ring
    obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = B.nu κ p.N * l * Cb * Real.log p.N ^ Cb * envScale p R i t :=
      ⟨_, rfl⟩
    have hK00 : 0 ≤ K0 := by
      rw [hK0]; have := henv0 t ht; have : 0 ≤ Real.log p.N ^ Cb :=
        Real.rpow_nonneg hlog0 _; positivity
    have hRle : Rr ≤ (2 * K.P ^ 4 * Layer.rowG cX (n + 1)) * Lr := by
      rw [hRr]
      have hP2 : 1 ≤ K.P ^ 2 := one_le_pow₀ hP1
      have e1 : Lr ≤ K.P ^ 2 * Lr := le_mul_of_one_le_left hLr0 hP2
      have e2 : K.P ^ 2 ≤ K.P ^ 2 * Lr := le_mul_of_one_le_right (by positivity) hLr1
      have h1 : L + K.P ^ 2 ≤ 2 * K.P ^ 2 * Lr := by linarith only [hLLr, e1, e2]
      have h0 : 0 ≤ K.P ^ 2 * Layer.rowG cX (n + 1) := by positivity
      calc K.P ^ 2 * (Layer.rowG cX (n + 1) * (L + K.P ^ 2)) =
            (K.P ^ 2 * Layer.rowG cX (n + 1)) * (L + K.P ^ 2) := by ring
        _ ≤ (K.P ^ 2 * Layer.rowG cX (n + 1)) * (2 * K.P ^ 2 * Lr) :=
          mul_le_mul_of_nonneg_left h1 h0
        _ = (2 * K.P ^ 4 * Layer.rowG cX (n + 1)) * Lr := by ring
    have hRc1 : 1 ≤ 2 * K.P ^ 4 * Layer.rowG cX (n + 1) := by
      have h4 : 1 ≤ K.P ^ 4 := one_le_pow₀ hP1
      have h24 : (1 : ℝ) ≤ 2 * K.P ^ 4 := by linarith only [h4]
      exact one_le_mul_of_one_le_of_one_le h24 hrG1
    have hpcb := Layer.timeRows_rowTh_frozen_aux_pcb
      (fun n' t' ↦ B.nu κ p.N * l *
        (Cb * Real.log p.N ^ Cb * Lr ^ n' * envScale p R i t' * Layer.lamPow p n')) t n
      (K0 := K0) (Lr := Lr) (R := Rr)
        (Rc := 2 * K.P ^ 4 * Layer.rowG cX (n + 1)) (fun a ↦ Layer.lamPow p a)
      hK00 hLr1 hRr0 hRc1 hRle (fun a _ ↦ hlp0 a) hlpmono (fun a _ ↦ by rw [hK0]; ring)
    rw [← hpcn] at hpcb
    have hN4g : 0 ≤ p.N ^ (-(2 * p.β)) := Real.rpow_nonneg hNpos.le _
    have hmixle : mix ≤ 2 * p.gauge Cg ^ 2 * p.N ^ (-(2 * p.β)) := by
      rw [hmix, hlam]
      have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
      have hell : p.ell = p.N ^ (-(2 * p.β)) := rfl
      have h1 : p.gammaStar * p.ell ≤ p.gauge Cg ^ 2 * p.N ^ (-(2 * p.β)) := by
        rw [hell]
        have hg2 : p.gammaStar ≤ p.gauge Cg ^ 2 := hγg.trans (le_self_pow₀ hg1 two_ne_zero)
        exact mul_le_mul_of_nonneg_right hg2 hN4g
      have h2 : p.N ^ (2 * p.β) / (p.N * l) ≤ p.gauge Cg ^ 2 * p.N ^ (-(2 * p.β)) := by
        have hβ4 : 4 * p.β ≤ 1 := by have := p.β_le; linarith
        have hl1' : p.N * 1 ≤ p.N * l := mul_le_mul_of_nonneg_left hl1r hNpos.le
        calc p.N ^ (2 * p.β) / (p.N * l) ≤ p.N ^ (2 * p.β) / (p.N * 1) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hNpos.le _)
                (by rw [mul_one]; exact hNpos) hl1'
          _ = p.N ^ (2 * p.β - 1) := by rw [mul_one, Real.rpow_sub_one hNpos.ne']
          _ ≤ p.N ^ (-(2 * p.β)) := Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
          _ ≤ p.gauge Cg ^ 2 * p.N ^ (-(2 * p.β)) := le_mul_of_one_le_left hN4g (one_le_pow₀ hg1)
      linarith
    have hcX1' : 1 ≤ cX + 1 := by linarith
    have hBxg : Bx ≤ (2 + 2 * (cX + 1)) * p.gauge Cg ^ 2 := by
      rw [hBx, abs_of_nonneg (by positivity : (0 : ℝ) ≤ p.gauge Cg ^ 2)]
      have hg2 : p.gauge Cg ≤ p.gauge Cg ^ 2 := le_self_pow₀ hg1 two_ne_zero
      have hCXg : K.CX ≤ p.gauge Cg := hG.CX
      have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
      have h1g : 1 ≤ p.gauge Cg ^ 2 := one_le_pow₀ hg1
      have hc0 : 0 ≤ cX := zero_le_one.trans hcX1
      have h3 : cX * (1 + p.gauge Cg ^ 2) ≤ cX * (2 * p.gauge Cg ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [h1g]) hc0
      linarith only [hg2, hCXg, hγg, h3, hPg, h1g]
    have hfin := Layer.timeRows_rowTh_frozen_aux_final n k ew (Cg := Cg) hnum hCst hK0 hA₀ ha₀ hpcb
        hlamadd hNpos hl0 hCw hcX1' hCb0 hg1 hlog1
      hP0 hPg hBx0 hBxg hν0 hνN hmix0 hmixle hN4g (henv0 t ht) hLr0 (hlp0 k) (hlp0 n) hrG1 (hgpow _)
    rw [hlamk]
    calc _ ≤ max A₀ a₀ * Real.log p.N ^ (max A₀ a₀) * Lr ^ n * envScale p R i t *
          Layer.lamPow p (k + n) * p.N ^ (-(2 * p.β)) := hfin
      _ = _ := by rw [hLrdef]
  exact ⟨(hAll B.tIn (left_mem_Icc.2 hab.le)).1, fun t ht ↦
      (hAll t ht).2.trans (ENNReal.ofReal_le_ofReal (hconv t ht))⟩

end Layer
end Ring
end EulerBlowup
