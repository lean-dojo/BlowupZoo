/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Layer.TimeRates.Pieces.TemperatureRows

/-!
# Time rows of the frozen wave row

Bounds the time derivatives of the frozen wave row of the temperature error
(`timeRows_rowTh_frozen`), the time version of `cnorm_ftTh_frozen_le`. The coefficients `wS` and
`vC` of the local velocity minus its frozen plane wave velocity are jointly smooth
(`timeRows_rowTh_frozen_aux_wfam`), and the row is bounded as a field of the form
`(A₀ + σ B₀) G₀ + (A₁ + σ B₁) G₁` (`timeRows_rowTh_frozen_aux_core`). Also proves the closure
properties of envelope time rows under sums, signs and `omToTrig` used for the quadratic row.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- The coefficients `wS` and `vC`, the local velocity of a packet minus its frozen plane wave
velocity, are jointly smooth in time and space when the phase satisfies `PhaseHyp` at every time and
is jointly smooth, and the envelope `g` is jointly smooth with support in the ball of radius
`ℓ'`. -/
private theorem timeRows_rowTh_frozen_aux_wfam {a b : ℝ} (hab : a < b) (X : ℝ → R2 → ℝ)
    (M : ℕ) (γ CX ℓ' : ℝ)
    (hX : ∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') (hXs : EnvSmooth (Icc a b) X)
    (N : ℝ) (hN : 1 ≤ N) (l : ℕ) (hl : 1 ≤ l) (g : ℝ → R2 → ℝ) (hgS : EnvSmooth (Icc a b) g)
    (hgsupp : ∀ t ∈ Icc a b, tsupport (g t) ⊆ Metric.ball (0 : R2) ℓ') (K : ℕ) :
    (∀ c : Fin 2, EnvSmooth (Icc a b) (fun s y ↦ wS N l (X s) (g s) K y c)) ∧
    (∀ c : Fin 2, EnvSmooth (Icc a b) (fun s y ↦ vC N l (X s) (g s) K y c)) := by
  obtain ⟨q, hq, hqV, -, -⟩ := PhaseRows0.qfam X γ CX ℓ' (PhaseRows0.of_phaseHyp hab.le hX) hXs
  obtain ⟨hQS, hQC, hAre, hAim, -⟩ :=
    timeRows_frozen_aux_Qfam hab X M γ CX ℓ' hX hXs N hN l hl g hgS hgsupp K
  have hgsl : ∀ s ∈ Icc a b, ContDiff ℝ ∞ (g s) :=
    fun s hs ↦ timeRows_recip_aux_slice hab g hgS s hs
  have hid := fun s (hs : s ∈ Icc a b) ↦
    timeRows_frozen_aux_ident (X s) M γ CX ℓ' (hX s hs) N hN l hl (g s) (hgsl s hs) (hgsupp s hs) K
      (q s) (hqV s hs)
  have hM := fun (sg : ℝ) (i : Fin 2) ↦ timeRows_frozen_aux_Mfam X hXs q hq g hgS (N * l) sg i
  have hRre := fun (sg : ℝ) (i : Fin 2) ↦
    timeRows_frozen_aux_Rfam X hXs (fun k s y ↦ (parA N (phiL l (X s)) (g s) k y).re)
      hAre (N * l) sg i K
  have hRim := fun (sg : ℝ) (i : Fin 2) ↦
    timeRows_frozen_aux_Rfam X hXs (fun k s y ↦ (parA N (phiL l (X s)) (g s) k y).im)
      hAim (N * l) sg i K
  refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
  · fin_cases c
    · refine ((hM (-1) 1).add ((hRre (-1) 1).add (hQS 0))).congr ?_
      rintro ⟨s, y⟩ ⟨hs, -⟩; exact (hid s hs).1 y
    · refine ((hM 1 0).add ((hRre 1 0).add (hQS 1))).congr ?_
      rintro ⟨s, y⟩ ⟨hs, -⟩; exact (hid s hs).2.1 y
  · fin_cases c
    · refine ((hRim (-1) 1).add (hQC 0)).congr ?_
      rintro ⟨s, y⟩ ⟨hs, -⟩; exact (hid s hs).2.2.1 y
    · refine ((hRim 1 0).add (hQC 1)).congr ?_
      rintro ⟨s, y⟩ ⟨hs, -⟩; exact (hid s hs).2.2.2 y

/-- Leibniz rule in time for a field `v` times a function `u` of time alone. The product is jointly
smooth, and if the `c`-th time derivatives of `u` are at most `U c` and the space derivatives of
order at most `k` of those of `v` at most `W c λ^|w|`, then the space derivatives of the `n`-th time
derivative of `v u` are at most `2^|w| ∑_c C(n, c) W c U (n - c) λ^|w|`. -/
private theorem timeRows_rowTh_frozen_aux_scal {a b : ℝ} (hab : a < b) (u : ℝ → ℝ)
    (hu : ContDiffOn ℝ ∞ u (Icc a b))
    (v : ℝ → R2 → ℝ) (hv : EnvSmooth (Icc a b) v) (n k : ℕ) (U W : ℕ → ℝ) (lam : ℝ)
    (hU0 : ∀ c ≤ n, 0 ≤ U c) (hlam : 1 ≤ lam) (t : ℝ) (ht : t ∈ Icc a b)
    (hub : ∀ c ≤ n, |iteratedDerivWithin c u (Icc a b) t| ≤ U c)
    (hvb : ∀ c ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin c (fun s ↦ v s x) (Icc a b) t) y| ≤
          W c * lam ^ w.length) :
    EnvSmooth (Icc a b) (fun s x ↦ v s x * u s) ∧
    ∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun s ↦ v s x * u s) (Icc a b) t) y| ≤
        2 ^ w.length * (∑ c ∈ Finset.range (n + 1), (n.choose c : ℝ) * W c * U (n - c)) *
          lam ^ w.length := by
  have huS : EnvSmooth (Icc a b) (fun s (_ : R2) ↦ u s) :=
    hu.comp contDiffOn_fst fun z hz ↦ hz.1
  refine ⟨hv.mul huS, ?_⟩
  have hlam0 : 0 ≤ lam := by linarith
  have huB : ∀ c ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y ∈ (univ : Set R2),
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin c (fun s ↦ (fun s (_ : R2) ↦ u s) s x) (Icc a b) t) y| ≤
        U c * lam ^ w.length := by
    intro c hc w _ y _
    rcases w with _ | ⟨i, w'⟩
    · change |iteratedDerivWithin c (fun s ↦ u s) (Icc a b) t| ≤ U c * lam ^ 0
      rw [pow_zero, mul_one]; exact hub c hc
    · have hconst : (fun x : R2 ↦
          iteratedDerivWithin c (fun s ↦ (fun s (_ : R2) ↦ u s) s x) (Icc a b) t) =
          fun _ ↦ iteratedDerivWithin c u (Icc a b) t := rfl
      rw [hconst, Analysis.iterPartial_const _ (i :: w') (List.cons_ne_nil _ _)]
      have := hU0 c hc
      simp only [abs_zero]
      positivity
  have key := timeRows_quad_pres_aux_leib2 hab isOpen_univ v (fun s (_ : R2) ↦ u s) hv huS
      n k W U lam t ht
    (fun c hc w hw y _ ↦ hvb c hc w hw y) huB
  intro w hw y
  exact key w hw y (mem_univ _)

/-- The pointwise form of `timeRows_frozen`: for each `jm` and `imax` there are `C` and `e` such
that every space derivative `w` of the `c`-th time derivative of each component of `wS` and `vC` is
at most `C (γ + CX + Ξ₀)^e phaseConv G (μ² Θ) c t / (N l) (ℓ'² + λ / (N l)) λ^|w|`, for `c ≤ jm` and
`|w| + 2K + 2 ≤ imax`. -/
private theorem timeRows_rowTh_frozen_aux_wrows (jm imax : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ {a b : ℝ}, a < b → ∀ (X : ℝ → R2 → ℝ) (M : ℕ) (γ CX ℓ' Ξ₀ μ Θ : ℝ),
      (∀ t ∈ Icc a b, PhaseHyp (X t) M γ CX ℓ') → PhaseTimeRows (Icc a b) X (2 * ℓ') jm Ξ₀ μ Θ →
    ∀ (N : ℝ), 1 ≤ N → ∀ (l : ℕ), 1 ≤ l → ∀ (g : ℝ → R2 → ℝ) (G : ℕ → ℝ → ℝ) (lam : ℝ),
      EnvTimeRows (Icc a b) g ℓ' G lam (N * l) jm imax → μ ≤ lam →
      ∀ c ≤ jm, ∀ t ∈ Icc a b, ∀ (K : ℕ) (w : List (Fin 2)), w.length + 2 * K + 2 ≤ imax →
      ∀ (cp : Fin 2) (y : R2),
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin c (fun s ↦ wS N l (X s) (g s) K x cp) (Icc a b) t) y| ≤
          C * (γ + CX + Ξ₀) ^ e * (phaseConv G (μ ^ 2 * Θ) c t / (N * l) *
            (ℓ' ^ 2 + lam / (N * l)) * lam ^ w.length) ∧
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin c (fun s ↦ vC N l (X s) (g s) K x cp) (Icc a b) t) y| ≤
          C * (γ + CX + Ξ₀) ^ e * (phaseConv G (μ ^ 2 * Θ) c t / (N * l) *
            (ℓ' ^ 2 + lam / (N * l)) * lam ^ w.length) := by
  obtain ⟨C, hC, e, hε⟩ := timeRows_frozen jm imax
  refine ⟨C, hC, e, ?_⟩
  intro a b hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam c hc t ht K w hwK cp y
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hXs := hXr.1
  have hg0 : ∀ s ∈ Icc a b, (fun x ↦ iteratedDerivWithin 0 (fun s' ↦ g s' x) (Icc a b) s) = g s :=
    fun s _ ↦ by funext x; simp [iteratedDerivWithin_zero]
  have hgsupp : ∀ s ∈ Icc a b, tsupport (g s) ⊆ Metric.ball (0 : R2) ℓ' := fun s hs ↦ by
    have := (hg.2 0 (Nat.zero_le _) s hs).supp; rwa [hg0 s hs] at this
  obtain ⟨hWS, hWC⟩ := timeRows_rowTh_frozen_aux_wfam hab X M γ CX ℓ' hX hXs N hN l hl
      g hg.1 hgsupp K
  have h := hε hab X M γ CX ℓ' Ξ₀ μ Θ hX hXr N hN l hl g G lam hg hμlam c hc t ht w.length K hwK
  have hγ := (hX t ht).one_le_γ
  have hCX := (hX t ht).CX_pos
  have hℓ := (hX t ht).ℓ'_pos
  have hΞ := hXr.2.1
  have hμ1 := hXr.2.2.1
  have hΘ1 := hXr.2.2.2.1
  have hlam1 := (hg.2 0 (Nat.zero_le _) t ht).one_le_lam
  have hG0 : ∀ i ≤ c, 0 ≤ G i t := fun i hi ↦ (hg.2 i (hi.trans hc) t ht).G0_nonneg
  have hpc : 0 ≤ phaseConv G (μ ^ 2 * Θ) c t :=
    Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hG0 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (by positivity)
  have hB0 : 0 ≤ C * (γ + CX + Ξ₀) ^ e *
      (phaseConv G (μ ^ 2 * Θ) c t / (N * l) * (ℓ' ^ 2 + lam / (N * l)) * lam ^ w.length) := by
    positivity
  have hvecS : ∀ x, ContDiffWithinAt ℝ c (fun s ↦ wS N l (X s) (g s) K x) (Icc a b) t := fun x ↦
    contDiffWithinAt_euclidean.2 fun c' ↦
      ((timeRows_mul_fun_aux_tslice hab _ (hWS c') x) t ht).of_le (by exact_mod_cast le_top)
  have hvecC : ∀ x, ContDiffWithinAt ℝ c (fun s ↦ vC N l (X s) (g s) K x) (Icc a b) t := fun x ↦
    contDiffWithinAt_euclidean.2 fun c' ↦
      ((timeRows_mul_fun_aux_tslice hab _ (hWC c') x) t ht).of_le (by exact_mod_cast le_top)
  have hprojS : (fun x ↦ iteratedDerivWithin c (fun s ↦ wS N l (X s) (g s) K x cp) (Icc a b) t) =
      fun x ↦ (iteratedDerivWithin c (fun s ↦ wS N l (X s) (g s) K x) (Icc a b) t) cp := by
    funext x; exact timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) cp)
        (hvecS x) hU ht
  have hprojC : (fun x ↦ iteratedDerivWithin c (fun s ↦ vC N l (X s) (g s) K x cp) (Icc a b) t) =
      fun x ↦ (iteratedDerivWithin c (fun s ↦ vC N l (X s) (g s) K x) (Icc a b) t) cp := by
    funext x; exact timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) cp)
        (hvecC x) hU ht
  have pick : ∀ (v : R2 → R2) {bd : ℝ≥0∞}, cnormV w.length v ≤ bd →
      Analysis.cnorm w.length (fun x ↦ v x cp) ≤ bd := by
    intro v bd hv
    obtain rfl | rfl : cp = 0 ∨ cp = 1 := by fin_cases cp <;> simp
    · exact (le_max_left _ _).trans hv
    · exact (le_max_right _ _).trans hv
  rw [hprojS, hprojC]
  exact ⟨Analysis.abs_iterPartial_le_of_cnorm_le hB0 (pick _ h.1) w le_rfl y,
    Analysis.abs_iterPartial_le_of_cnorm_le hB0 (pick _ h.2) w le_rfl y⟩

/-- The coefficients of the frozen wave row `FtTh_frozen` of piece `i` at time `s'`, written out.
They vanish on harmonic zero and above the number of vorticity harmonics of the piece. On a harmonic
`1 ≤ l ≤ L` they are the background gradient `G(s')` against the velocity differences `wS` and `vC`
of the vorticity coefficients of slots 0 and 1, combined as `wS(g_0) - vC(g_1)` in the sine slot and
`vC(g_0) + wS(g_1)` in the cosine slot. -/
private theorem timeRows_rowTh_frozen_aux_coef (Pr : Profiles) (p : LayerParams) {κ : ℝ}
    {B : Background}
    (R : RecipeKin κ p.M B)
    (K : S4Const) (Nprev : ℝ) (hM1 : 1 ≤ p.M) (i : ℕ) (hi : 1 ≤ i) (s' : ℝ)
    (hP : PhaseHyp (R.X s') p.M p.gammaStar K.CX (p.gammaStar * p.ell)) (hN1 : 1 ≤ p.N)
    (l : ℕ) (s : Fin 2) :
    ((l = 0 ∨ ¬ l ≤ (piece Pr p R Nprev i).om.L) →
      ∀ x, (Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev i) i).g l s s' x = 0) ∧
    (1 ≤ l → l ≤ (piece Pr p R Nprev i).om.L →
      (∀ q : Fin 2, ContDiff ℝ ∞ ((piece Pr p R Nprev i).om.g l q s')) →
      (∀ q : Fin 2, tsupport ((piece Pr p R Nprev i).om.g l q s') ⊆
        Metric.ball (0 : R2) (p.gammaStar * p.ell)) → ∀ x,
      (Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev i) i).g l s s' x =
        B.G s' 0 * (if s = 0 then
            wS p.N l (R.X s') ((piece Pr p R Nprev i).om.g l 0 s') p.M x 0 -
              vC p.N l (R.X s') ((piece Pr p R Nprev i).om.g l 1 s') p.M x 0
          else
            vC p.N l (R.X s') ((piece Pr p R Nprev i).om.g l 0 s') p.M x 0 +
              wS p.N l (R.X s') ((piece Pr p R Nprev i).om.g l 1 s') p.M x 0) +
        B.G s' 1 * (if s = 0 then
            wS p.N l (R.X s') ((piece Pr p R Nprev i).om.g l 0 s') p.M x 1 -
              vC p.N l (R.X s') ((piece Pr p R Nprev i).om.g l 1 s') p.M x 1
          else
            vC p.N l (R.X s') ((piece Pr p R Nprev i).om.g l 0 s') p.M x 1 +
              wS p.N l (R.X s') ((piece Pr p R Nprev i).om.g l 1 s') p.M x 1)) := by
  have hZj : pieceFam Pr p R Nprev i i = piece Pr p R Nprev i :=
    (pieceFam_stable Pr p R Nprev i i).1 le_rfl
  set t := s'
  set cc : Fin 2 → ℝ := fun i' ↦
      perp ((l : ℝ) • R.xi p.N t) i' / ‖(l : ℝ) • R.xi p.N t‖ ^ 2 with hcc
  have hF : ∀ (i' : Fin 2) (x : R2),
      (uFrPres (R.xi p.N) (pieceFam Pr p R Nprev i i).om i').g l s t x =
      (pieceFam Pr p R Nprev i i).om.g l s t x * cc i' := by
    intro i' x
    change (∑ q : Fin 2, requad q ((pieceFam Pr p R Nprev i i).om.g l q t x *
        perp ((l : ℝ) • R.xi p.N t) i' /
      ‖(l : ℝ) • R.xi p.N t‖ ^ 2) 0 s) = _
    rw [Fin.sum_univ_two, hcc]
    obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    · simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]; ring
    · simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]; ring
  have hU0 : ∀ (i' : Fin 2), (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om i').g 0 s t =
      fun _ ↦ 0 :=
    fun i' ↦ piece_smooth_auxUM0 p.M R.X p.N _ i' s t
  have hZ0 : (pieceFam Pr p R Nprev i i).om.g 0 s t = fun _ ↦ 0 := by
    rw [hZj]; exact (piece_bands Pr p R Nprev i hi).2.2.2.2.2.1 s t
  have hshape : ∀ (ll : ℕ) (x : R2),
      (Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev i) i).g ll s t x =
      (if ll ≤ max (pieceFam Pr p R Nprev i i).om.L (pieceFam Pr p R Nprev i i).om.L then
        B.G t 0 *
            ((if ll ≤ (pieceFam Pr p R Nprev i i).om.L then
              (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om 0).g ll s t x else 0) +
          (if ll ≤ (pieceFam Pr p R Nprev i i).om.L then
            -((uFrPres (R.xi p.N) (pieceFam Pr p R Nprev i i).om 0).g ll s t x) else 0)) else 0) +
      (if ll ≤ max (pieceFam Pr p R Nprev i i).om.L (pieceFam Pr p R Nprev i i).om.L then
        B.G t 1 *
            ((if ll ≤ (pieceFam Pr p R Nprev i i).om.L then
              (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om 1).g ll s t x else 0) +
          (if ll ≤ (pieceFam Pr p R Nprev i i).om.L then
            -((uFrPres (R.xi p.N) (pieceFam Pr p R Nprev i i).om 1).g ll s t x) else 0)) else 0) :=
    fun ll x ↦ rfl
  refine ⟨fun hdeg x ↦ ?_, fun hl1 hlL hgs hgsupp x ↦ ?_⟩
  · rcases hdeg with rfl | hlL
    · rw [hshape 0 x, hF 0 x, hF 1 x, hU0 0, hU0 1, hZ0]; simp
    · rw [← hZj] at hlL
      rw [hshape l x, max_self]
      simp only [ite_eq_right hlL, add_zero]
  · rw [← hZj] at hlL hgs hgsupp ⊢
    have hVel := fun q : Fin 2 ↦
        uMpacket_eq_vParts (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) hP
      p.N hN1 l hl1 ((pieceFam Pr p R Nprev i i).om.g l q t) (hgs q) (hgsupp q)
    have hXi : (l : ℝ) • R.xi p.N t = (l : ℝ) • (p.N • gradV (R.X t) 0) := by
      rw [xi_eq_smul_gradV R hM1]
    rw [hshape l x, max_self]
    simp only [ite_eq_left hlL]
    rw [hF 0 x, hF 1 x]
    have hWeq : ∀ i' : Fin 2,
        (s = 0 → (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om i').g l s t x -
            (pieceFam Pr p R Nprev i i).om.g l s t x * cc i' =
          wS p.N l (R.X t) ((pieceFam Pr p R Nprev i i).om.g l 0 t) p.M x i' +
            -(vC p.N l (R.X t) ((pieceFam Pr p R Nprev i i).om.g l 1 t) p.M x i')) ∧
        (s = 1 → (uMpres p.M R.X p.N (pieceFam Pr p R Nprev i i).om i').g l s t x -
            (pieceFam Pr p R Nprev i i).om.g l s t x * cc i' =
          vC p.N l (R.X t) ((pieceFam Pr p R Nprev i i).om.g l 0 t) p.M x i' +
            wS p.N l (R.X t) ((pieceFam Pr p R Nprev i i).om.g l 1 t) p.M x i') := by
      intro i'
      constructor
      · rintro rfl
        rw [wS_apply, hcc, hXi]
        simp only [vC, vS, PiLp.add_apply]
        change (∑ q : Fin 2, requad q
            (uMpacket p.M p.N (fun y ↦ (l : ℝ) * R.X t y)
              ((pieceFam Pr p R Nprev i i).om.g l q t) i' x).1
          (uMpacket p.M p.N (fun y ↦ (l : ℝ) * R.X t y)
            ((pieceFam Pr p R Nprev i i).om.g l q t) i' x).2 0) - _ = _
        rw [Fin.sum_univ_two]
        simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]
        rw [show (fun y ↦ (l : ℝ) * R.X t y) = phiL l (R.X t) from rfl,
            ((hVel 0).2 i' x).1, ((hVel 1).2 i' x).2]
        ring
      · rintro rfl
        rw [wS_apply, hcc, hXi]
        simp only [vC, vS, PiLp.add_apply]
        change (∑ q : Fin 2, requad q
            (uMpacket p.M p.N (fun y ↦ (l : ℝ) * R.X t y)
              ((pieceFam Pr p R Nprev i i).om.g l q t) i' x).1
          (uMpacket p.M p.N (fun y ↦ (l : ℝ) * R.X t y)
            ((pieceFam Pr p R Nprev i i).om.g l q t) i' x).2 1) - _ = _
        rw [Fin.sum_univ_two]
        simp only [requad, Fin.isValue, ↓reduceIte, one_ne_zero]
        rw [show (fun y ↦ (l : ℝ) * R.X t y) = phiL l (R.X t) from rfl,
            ((hVel 0).2 i' x).2, ((hVel 1).2 i' x).1]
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

/-- Arithmetic bookkeeping of `timeRows_rowTh_frozen_aux_final`: once each factor is bounded by a
power of the gauge `g`, the product of the constants of the frozen row is at most one constant times
`g^(2 ew + 4n + 5)` times the envelope, rate, derivative cost and `N^(-4β)` factors. -/
private theorem timeRows_rowTh_frozen_aux_book (n ew : ℕ)
    {num Cw cX Cb g lgC P Bx νN mix envS Lrn lamkn N4g rG : ℝ}
    (hnum : 0 ≤ num) (hCw : 0 ≤ Cw) (hcX : 1 ≤ cX) (hCb : 0 ≤ Cb) (hg1 : 1 ≤ g) (hlgC : 0 ≤ lgC)
    (hP0 : 0 ≤ P) (hPg : P ≤ g) (hBx0 : 0 ≤ Bx) (hBxg : Bx ≤ (2 + 2 * cX) * g ^ 2)
    (hνN0 : 0 ≤ νN) (hνNg : νN ≤ g) (hmix0 : 0 ≤ mix) (hmixg : mix ≤ 2 * g ^ 2 * N4g)
    (hN4g : 0 ≤ N4g)
    (henv : 0 ≤ envS) (hLr : 0 ≤ Lrn) (hlam : 0 ≤ lamkn) (hrG1 : 1 ≤ rG) :
    num * Cw * Bx ^ ew * mix * P ^ 2 * (2 * P ^ 4 * rG) ^ n * νN * Cb * lgC * envS * Lrn * lamkn ≤
      (num * 2 ^ (n + 1) * Cw * rG ^ n * Cb * (2 + 2 * cX) ^ ew) * g ^ (2 * ew + 4 * n + 5) * lgC *
        (envS * Lrn * lamkn * N4g) := by
  have h1 : Bx ^ ew ≤ ((2 + 2 * cX) * g ^ 2) ^ ew := pow_le_pow_left₀ hBx0 hBxg _
  have h2 : P ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ hP0 hPg _
  have h3 : (2 * P ^ 4 * rG) ^ n ≤ (2 * g ^ 4 * rG) ^ n := by
    apply pow_le_pow_left₀ (by positivity)
    have : P ^ 4 ≤ g ^ 4 := pow_le_pow_left₀ hP0 hPg _
    nlinarith
  have hK : 0 ≤ num * Cw * Cb * lgC * envS * Lrn * lamkn := by positivity
  calc num * Cw * Bx ^ ew * mix * P ^ 2 * (2 * P ^ 4 * rG) ^ n * νN * Cb * lgC * envS * Lrn * lamkn
      = (num * Cw * Cb * lgC * envS * Lrn * lamkn) *
        (Bx ^ ew * mix * P ^ 2 * (2 * P ^ 4 * rG) ^ n * νN) := by ring
    _ ≤ (num * Cw * Cb * lgC * envS * Lrn * lamkn) *
          (((2 + 2 * cX) * g ^ 2) ^ ew * (2 * g ^ 2 * N4g) * g ^ 2 * (2 * g ^ 4 * rG) ^ n * g) := by
        apply mul_le_mul_of_nonneg_left _ hK
        have a4 : 0 ≤ (2 * P ^ 4 * rG) ^ n := pow_nonneg (by nlinarith [pow_nonneg hP0 4]) _
        exact mul_le_mul (mul_le_mul
            (mul_le_mul (mul_le_mul h1 hmixg hmix0 (by positivity)) h2 (by positivity)
          (by positivity)) h3 a4 (by positivity)) hνNg hνN0 (by positivity)
    _ = (num * 2 ^ (n + 1) * Cw * rG ^ n * Cb * (2 + 2 * cX) ^ ew) * g ^
        (2 * ew + 4 * n + 5) * lgC *
          (envS * Lrn * lamkn * N4g) := by cas

/-- A component of a smooth vector valued function of time is smooth and inherits the bounds on its
time derivatives. -/
theorem timeRows_rowTh_frozen_aux_Grows {a b : ℝ} (hab : a < b) (Gv : ℝ → R2)
    (hGs : ContDiffOn ℝ ∞ Gv (Icc a b))
    (n : ℕ) (Bd : ℕ → ℝ) (hG : ∀ c ≤ n, ∀ t ∈ Icc a b,
      ‖iteratedDerivWithin c Gv (Icc a b) t‖ ≤ Bd c)
    (i0 : Fin 2) : ContDiffOn ℝ ∞ (fun s ↦ Gv s i0) (Icc a b) ∧
    ∀ c ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin c (fun s ↦ Gv s i0) (Icc a b) t| ≤ Bd c := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i0).contDiff.comp_contDiffOn
      hGs, fun c hc t ht ↦ ?_⟩
  have h := timeRows_Xt_aux_clm (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i0)
      ((hGs t ht).of_le (by exact_mod_cast le_top))
    hU ht (n := c)
  have h' : iteratedDerivWithin c (fun s ↦ Gv s i0) (Icc a b) t =
      (iteratedDerivWithin c Gv (Icc a b) t) i0 := h
  rw [h', ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ i0).trans (hG c hc t ht)

/-- If two jointly smooth fields `A` and `B` have mixed derivatives at most `W c λ^|w|`, then
`A + σ B` with `|σ| = 1` is jointly smooth with mixed derivatives at most `2 W c λ^|w|`. -/
private theorem timeRows_rowTh_frozen_aux_W2 {a b : ℝ} (hab : a < b) (A Bf : ℝ → R2 → ℝ)
    (hA : EnvSmooth (Icc a b) A)
    (hB : EnvSmooth (Icc a b) Bf) (σ : ℝ) (hσ : |σ| = 1) (n k : ℕ) (Wc : ℕ → ℝ) (lam : ℝ) (t : ℝ)
    (ht : t ∈ Icc a b)
    (hAr : ∀ c ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin c (fun s ↦ A s x) (Icc a b) t) y| ≤
          Wc c * lam ^ w.length)
    (hBr : ∀ c ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin c (fun s ↦ Bf s x) (Icc a b) t) y| ≤
          Wc c * lam ^ w.length) :
    EnvSmooth (Icc a b) (fun s x ↦ A s x + σ * Bf s x) ∧
    ∀ c ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦
          iteratedDerivWithin c (fun s ↦ A s x + σ * Bf s x) (Icc a b) t) y| ≤
        2 * Wc c * lam ^ w.length := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hσB : EnvSmooth (Icc a b) (fun s x ↦ σ * Bf s x) := contDiffOn_const.mul hB
  refine ⟨hA.add hσB, fun c hc w hw y ↦ ?_⟩
  have hfun : (fun x ↦ iteratedDerivWithin c (fun s ↦ A s x + σ * Bf s x) (Icc a b) t) = fun x ↦
      iteratedDerivWithin c (fun s ↦ A s x) (Icc a b) t + iteratedDerivWithin c (fun s ↦ σ * Bf s x)
        (Icc a b) t := by
    funext x
    exact iteratedDerivWithin_fun_add ht hU
      (((timeRows_mul_fun_aux_tslice hab _ hA x) t ht).of_le (by exact_mod_cast le_top))
      (((timeRows_mul_fun_aux_tslice hab _ hσB x) t ht).of_le (by exact_mod_cast le_top))
  have c1 : ContDiff ℝ (w.length : ℕ) (fun x ↦ iteratedDerivWithin c (fun s ↦ A s x) (Icc a b) t) :=
    (timeRows_mul_fun_aux_xsmooth hab _ hA c t ht).of_le (by exact_mod_cast le_top)
  have c2 : ContDiff ℝ (w.length : ℕ) (fun x ↦
      iteratedDerivWithin c (fun s ↦ σ * Bf s x) (Icc a b) t) :=
    (timeRows_mul_fun_aux_xsmooth hab _ hσB c t ht).of_le (by exact_mod_cast le_top)
  rw [hfun, Analysis.iterPartial_add c1 c2 w le_rfl]
  refine (abs_add_le _ _).trans ?_
  rw [timeRows_parA_aux_cmul, abs_mul, hσ, one_mul]
  have h1 := hAr c hc w hw y
  have h2 := hBr c hc w hw y
  linarith

/-- Bound on the phase convolution `phaseConv G R n t` when `G a t = K0 Lr^a f a` with `f`
nonnegative and largest at `n`, and `R ≤ Rc Lr`: it is at most `(n + 1) K0 Rc^n Lr^n f n`. -/
theorem timeRows_rowTh_frozen_aux_pcb (G : ℕ → ℝ → ℝ) (t : ℝ) (n : ℕ) {K0 Lr R Rc : ℝ} (f : ℕ → ℝ)
    (hK0 : 0 ≤ K0) (hLr : 1 ≤ Lr) (hR0 : 0 ≤ R) (hRc : 1 ≤ Rc) (hRle : R ≤ Rc * Lr)
    (hf0 : ∀ a ≤ n, 0 ≤ f a) (hfmono : ∀ a ≤ n, f a ≤ f n)
    (hG : ∀ a ≤ n, G a t = K0 * Lr ^ a * f a) :
    phaseConv G R n t ≤ ((n : ℝ) + 1) * K0 * Rc ^ n * Lr ^ n * f n := by
  unfold phaseConv
  have hterm : ∀ a ∈ Finset.range (n + 1), G a t * R ^ (n - a) ≤ K0 * Rc ^ n * Lr ^ n * f n := by
    intro a ha
    have ha' : a ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    rw [hG a ha']
    have h1 : R ^ (n - a) ≤ (Rc * Lr) ^ (n - a) := pow_le_pow_left₀ hR0 hRle _
    have h2 : (Rc * Lr) ^ (n - a) = Rc ^ (n - a) * Lr ^ (n - a) := mul_pow _ _ _
    have h3 : Rc ^ (n - a) ≤ Rc ^ n := pow_le_pow_right₀ hRc (Nat.sub_le n a)
    have h4 : Lr ^ a * Lr ^ (n - a) = Lr ^ n := by rw [← pow_add, Nat.add_sub_cancel' ha']
    calc K0 * Lr ^ a * f a * R ^ (n - a) ≤ K0 * Lr ^ a * f n * (Rc ^ (n - a) * Lr ^ (n - a)) := by
          rw [← h2]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hfmono a ha') (by positivity)) h1
              (by positivity)
            (by have := hf0 n le_rfl; positivity)
      _ = K0 * Rc ^ (n - a) * (Lr ^ a * Lr ^ (n - a)) * f n := by ring
      _ ≤ K0 * Rc ^ n * (Lr ^ a * Lr ^ (n - a)) * f n := by
          have := hf0 n le_rfl
          gcongr
      _ = K0 * Rc ^ n * Lr ^ n * f n := by rw [h4]
  calc ∑ a ∈ Finset.range (n + 1), G a t * R ^ (n - a) ≤ ∑ _ ∈ Finset.range (n + 1),
        K0 * Rc ^ n * Lr ^ n * f n :=
        Finset.sum_le_sum hterm
    _ = ((n : ℝ) + 1) * K0 * Rc ^ n * Lr ^ n * f n := by cas

/-- Consequences of the gauge hypotheses used in the frozen row: `N ≥ 1`, `log N ≥ 1`, the gauge is
at least one and its powers are powers of `log N`, `ν / N` is at most the gauge, `γ* > 0`, and
`(γ* ℓ)² + N^(2β) / (N l) ≤ 2 gauge² N^(-4β)` for every harmonic `l ≥ 1`. -/
theorem timeRows_rowTh_frozen_aux_facts (p : LayerParams) {κ : ℝ} {B : Background}
    (K : S4Const) (Nprev Cg : ℝ)
    (hG : GaugeHyp κ p B K Nprev Cg) :
    0 < p.N ∧ 1 ≤ p.N ∧ 1 ≤ Real.log p.N ∧ 1 ≤ p.gauge Cg ∧
    (∀ e : ℕ, p.gauge Cg ^ e ≤ Real.log p.N ^ (|Cg| * e)) ∧
    B.nu κ p.N / p.N ≤ p.gauge Cg ∧ 0 ≤ B.nu κ p.N ∧ 0 < p.gammaStar ∧
    (∀ l : ℕ, 1 ≤ l → (p.gammaStar * p.ell) ^ 2 + p.N ^ (2 * p.β) / (p.N * l) ≤
      2 * p.gauge Cg ^ 2 * p.N ^ (-(4 * p.β))) := by
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) hNe
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := (Real.le_log_iff_exp_le hNpos).2 hNe
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hg1 : 1 ≤ p.gauge Cg := by
    obtain ⟨hk0, hk1, hk2⟩ := hG.kappa
    by_contra hlt
    push Not at hlt
    have hgpos : 0 < p.gauge Cg := Real.rpow_pos_of_pos (by linarith) _
    have : 1 < (p.gauge Cg)⁻¹ := (one_lt_inv₀ hgpos).mpr hlt
    linarith [hk2.trans hk1]
  have hg0 : 0 ≤ p.gauge Cg := by linarith
  have hgpow : ∀ e : ℕ, p.gauge Cg ^ e ≤ Real.log p.N ^ (|Cg| * e) := by
    intro e
    unfold LayerParams.gauge
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
    exact Real.rpow_le_rpow_of_exponent_le hlog1
        (by nlinarith [le_abs_self Cg, (Nat.cast_nonneg e : (0 : ℝ) ≤ e)])
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Background.nu; positivity
  have hνN : B.nu κ p.N / p.N ≤ p.gauge Cg := by
    have eν : B.nu κ p.N / p.N = Real.sqrt (κ / B.Aflat) := by unfold Background.nu; field_simp
    rw [eν]
    obtain ⟨hk0, hk1, -⟩ := hG.kappa
    have hA1 := hG.Aflat.1
    have h1 : κ / B.Aflat ≤ p.gauge Cg := (div_le_self hk0.le hA1).trans hk1
    calc Real.sqrt (κ / B.Aflat) ≤ Real.sqrt (p.gauge Cg) := Real.sqrt_le_sqrt h1
      _ ≤ p.gauge Cg := (Real.sqrt_le_left hg0).mpr (le_self_pow₀ hg1 two_ne_zero)
  have hγ : 0 < p.gammaStar := by unfold LayerParams.gammaStar; have := hG.psi0_pos; positivity
  have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
  have hN4g : 0 ≤ p.N ^ (-(4 * p.β)) := Real.rpow_nonneg hNpos.le _
  have hell2 : p.ell ^ 2 = p.N ^ (-(4 * p.β)) := by
    unfold LayerParams.ell
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
  refine ⟨hNpos, hN1', hlog1, hg1, hgpow, hνN, hν0, hγ, fun l hl ↦ ?_⟩
  have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlam0 : 0 < p.N ^ (2 * p.β) := Real.rpow_pos_of_pos hNpos _
  have h1 : p.N ^ (2 * p.β) / (p.N * l) ≤ p.N ^ (2 * p.β) / p.N :=
    div_le_div_of_nonneg_left hlam0.le hNpos (le_mul_of_one_le_right hNpos.le hl1')
  have h2 : p.N ^ (2 * p.β) / p.N = p.N ^ (2 * p.β - 1) := by cas
  have h3 : p.N ^ (2 * p.β - 1) ≤ p.N ^ (-(4 * p.β)) :=
    Real.rpow_le_rpow_of_exponent_le hN1' (by linarith [p.β_le])
  have h4 : (p.gammaStar * p.ell) ^ 2 ≤ p.gauge Cg ^ 2 * p.N ^ (-(4 * p.β)) := by
    rw [mul_pow, hell2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ.le hγg _) hN4g
  have h5 : p.N ^ (-(4 * p.β)) ≤ p.gauge Cg ^ 2 * p.N ^ (-(4 * p.β)) :=
    le_mul_of_one_le_left hN4g (one_le_pow₀ hg1)
  linarith

/-- Time rows of a field of the form `(A₀ + σ B₀) G₀ + (A₁ + σ B₁) G₁` with `|σ| = 1`, where `G(t)`
is the background gradient with time derivatives at most `4 P² L^c` and the mixed derivatives of the
`A` and `B` are at most `Cst phaseConv Gp Rr c t λ^|w|`. The `n`-th time derivative has `C^k` norm
at most `2 · 2^k (n + 1) 2^n (2 Cst) (4 P²) phaseConv Gp Rr n t λ^k`, for `L ≤ Rr`. This is the
shape of the frozen row. -/
theorem timeRows_rowTh_frozen_aux_core {a b : ℝ} (hab : a < b) (Af Bf : Fin 2 → ℝ → R2 → ℝ)
    (hAfS : ∀ i0, EnvSmooth (Icc a b) (Af i0)) (hBfS : ∀ i0, EnvSmooth (Icc a b) (Bf i0))
    (σ : ℝ) (hσ : |σ| = 1)
    (Gv : ℝ → R2) (hGs : ContDiffOn ℝ ∞ Gv (Icc a b)) (P L Rr Cst lam : ℝ) (hL : 0 ≤ L)
    (hLRr : L ≤ Rr) (hCst : 0 ≤ Cst) (hlam : 1 ≤ lam) (n k : ℕ) (t : ℝ)
    (ht : t ∈ Icc a b)
    (Gp : ℕ → ℝ → ℝ) (hGp : ∀ c ≤ n, 0 ≤ Gp c t)
    (hGrow : ∀ i0 : Fin 2, ∀ c ≤ n, ∀ t' ∈ Icc a b,
      |iteratedDerivWithin c (fun s ↦ Gv s i0) (Icc a b) t'| ≤ 4 * P ^ 2 * L ^ c)
    (hAr : ∀ i0 : Fin 2, ∀ c ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin c (fun s ↦ Af i0 s x) (Icc a b) t) y| ≤
        Cst * phaseConv Gp Rr c t * lam ^ w.length)
    (hBr : ∀ i0 : Fin 2, ∀ c ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin c (fun s ↦ Bf i0 s x) (Icc a b) t) y| ≤
        Cst * phaseConv Gp Rr c t * lam ^ w.length)
    (F : ℝ → R2 → ℝ)
    (hF : ∀ s' ∈ Icc a b, ∀ x, F s' x = (Af 0 s' x + σ * Bf 0 s' x) * Gv s' 0 +
          (Af 1 s' x + σ * Bf 1 s' x) * Gv s' 1) :
    EnvSmooth (Icc a b) F ∧
    Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s' ↦ F s' x) (Icc a b) t) ≤
      ENNReal.ofReal
          (2 * (2 ^ k * (((n : ℝ) + 1) * 2 ^ n * (2 * Cst) * (4 * P ^ 2) * phaseConv Gp Rr n t) *
            lam ^ k)) := by
  have hRr0 : 0 ≤ Rr := by linarith
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hpc0 : ∀ c ≤ n, 0 ≤ phaseConv Gp Rr c t := fun c hc ↦
    Finset.sum_nonneg fun a' ha' ↦
      mul_nonneg (hGp a' ((Nat.lt_succ_iff.1 (Finset.mem_range.1 ha')).trans hc))
      (pow_nonneg hRr0 _)
  have hGc : ∀ i0 : Fin 2, ContDiffOn ℝ ∞ (fun s ↦ Gv s i0) (Icc a b) := fun i0 ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i0).contDiff.comp_contDiffOn hGs
  have hW2 := fun i0 : Fin 2 ↦
      timeRows_rowTh_frozen_aux_W2 hab (Af i0) (Bf i0) (hAfS i0) (hBfS i0) σ hσ n k
    (fun c ↦ Cst * phaseConv Gp Rr c t) lam t ht (hAr i0) (hBr i0)
  have hSC := fun i0 : Fin 2 ↦
      timeRows_rowTh_frozen_aux_scal hab (fun s' ↦ Gv s' i0) (hGc i0) _ (hW2 i0).1 n k
    (fun c ↦ 4 * P ^ 2 * L ^ c) (fun c ↦ 2 * (Cst * phaseConv Gp Rr c t)) lam
      (fun c _ ↦ by positivity)
    hlam t ht (fun c hc ↦ hGrow i0 c hc t ht) (hW2 i0).2
  have hsc : ∀ i0 : Fin 2, EnvSmooth (Icc a b) (fun s' x ↦
      (Af i0 s' x + σ * Bf i0 s' x) * Gv s' i0) := fun i0 ↦ (hSC i0).1
  refine ⟨((hsc 0).add (hsc 1)).congr fun z hz ↦ hF z.1 hz.1 z.2, ?_⟩
  have hconv := timeRows_parA_aux_convGeo n (fun c ↦ 2 * (Cst * phaseConv Gp Rr c t))
      (fun c ↦ 4 * P ^ 2 * L ^ c)
    Gp (2 * Cst) (4 * P ^ 2) Rr t hGp (by positivity) (by positivity) hRr0
    (fun c _ ↦ le_of_eq (by ring))
    (fun c _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hLRr _) (by positivity))
    (fun c hc ↦ by have := hpc0 c hc; positivity) (fun c _ ↦ by positivity)
  refine Analysis.cnorm_le_of_forall_le fun w hw y ↦ ?_
  have hfun : (fun x ↦ iteratedDerivWithin n (fun s' ↦ F s' x) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin n (fun s' ↦ (Af 0 s' x + σ * Bf 0 s' x) * Gv s' 0) (Icc a b) t +
        iteratedDerivWithin n (fun s' ↦ (Af 1 s' x + σ * Bf 1 s' x) * Gv s' 1) (Icc a b) t := by
    funext x
    rw [iteratedDerivWithin_congr (f := fun s' ↦ F s' x)
      (g := fun s' ↦ (Af 0 s' x + σ * Bf 0 s' x) * Gv s' 0 + (Af 1 s' x + σ * Bf 1 s' x) * Gv s' 1)
      (fun s' hs' ↦ hF s' hs' x) ht]
    exact iteratedDerivWithin_fun_add ht hU
      (((timeRows_mul_fun_aux_tslice hab _ (hsc 0) x) t ht).of_le (by exact_mod_cast le_top))
      (((timeRows_mul_fun_aux_tslice hab _ (hsc 1) x) t ht).of_le (by exact_mod_cast le_top))
  have c0 : ContDiff ℝ (w.length : ℕ) (fun x ↦
      iteratedDerivWithin n (fun s' ↦ (Af 0 s' x + σ * Bf 0 s' x) * Gv s' 0) (Icc a b) t) :=
    (timeRows_mul_fun_aux_xsmooth hab _ (hsc 0) n t ht).of_le (by exact_mod_cast le_top)
  have c1 : ContDiff ℝ (w.length : ℕ) (fun x ↦
      iteratedDerivWithin n (fun s' ↦ (Af 1 s' x + σ * Bf 1 s' x) * Gv s' 1) (Icc a b) t) :=
    (timeRows_mul_fun_aux_xsmooth hab _ (hsc 1) n t ht).of_le (by exact_mod_cast le_top)
  rw [hfun, Analysis.iterPartial_add c0 c1 w le_rfl]
  refine (abs_add_le _ _).trans ?_
  have hterm : ∀ i0 : Fin 2, |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
      (fun s' ↦ (Af i0 s' x + σ * Bf i0 s' x) * Gv s' i0) (Icc a b) t) y| ≤
      2 ^ k * (((n : ℝ) + 1) * 2 ^ n * (2 * Cst) * (4 * P ^ 2) * phaseConv Gp Rr n t) *
        lam ^ k := by
    intro i0
    refine ((hSC i0).2 w hw y).trans ?_
    have h2w : (2 : ℝ) ^ w.length ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hw
    have hlw : lam ^ w.length ≤ lam ^ k := pow_le_pow_right₀ hlam hw
    have hS0 : 0 ≤ ∑ c ∈ Finset.range (n + 1),
        (n.choose c : ℝ) * (2 * (Cst * phaseConv Gp Rr c t)) * (4 * P ^ 2 * L ^ (n - c)) :=
      Finset.sum_nonneg fun c hc ↦ by
        have := hpc0 c (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)); positivity
    have hB0 : 0 ≤ ((n : ℝ) + 1) * 2 ^ n * (2 * Cst) * (4 * P ^ 2) * phaseConv Gp Rr n t := by
      linarith
    exact mul_le_mul (mul_le_mul h2w hconv hS0 (by positivity)) hlw (by positivity) (by positivity)
  have h0 := hterm 0
  have h1 := hterm 1
  linarith

/-- The arithmetic that collapses the bound of `timeRows_rowTh_frozen_aux_core`, with `Cst` from
`timeRows_rowTh_frozen_aux_wrows` and the phase convolution bounded by
`timeRows_rowTh_frozen_aux_pcb`, into the final shape `C (log N)^C Lr^n envScale lamPow N^(-4β)` of
`timeRows_rowTh_frozen`, with `C = max A₀ a₀`. -/
theorem timeRows_rowTh_frozen_aux_final (n k ew : ℕ)
    {num Cw cX Cb g lg P Bx ν N l mix envS Lr lamk lamn lamkn N4g rG Cst pcn K0 A₀ a₀ Cg : ℝ}
    (hnum : num = 16 * 2 ^ k * ((n : ℝ) + 1) ^ 2 * 2 ^ n)
    (hCst : Cst = Cw * Bx ^ ew * mix / (N * l))
    (hK0 : K0 = ν * l * Cb * lg ^ Cb * envS)
    (hA₀ : A₀ = num * 2 ^ (n + 1) * Cw * rG ^ n * Cb * (2 + 2 * cX) ^ ew)
    (ha₀ : a₀ = |Cg| * ((2 * ew + 4 * n + 5 : ℕ) : ℝ) + Cb)
    (hpcb : pcn ≤ ((n : ℝ) + 1) * K0 * (2 * P ^ 4 * rG) ^ n * Lr ^ n * lamn)
    (hlamkn : lamk * lamn = lamkn)
    (hN : 0 < N) (hl : 0 < l) (hCw : 0 ≤ Cw) (hcX : 1 ≤ cX) (hCb : 0 ≤ Cb) (hg1 : 1 ≤ g)
    (hlg1 : 1 ≤ lg)
    (hP0 : 0 ≤ P) (hPg : P ≤ g) (hBx0 : 0 ≤ Bx) (hBxg : Bx ≤ (2 + 2 * cX) * g ^ 2) (hν0 : 0 ≤ ν)
    (hνN : ν / N ≤ g)
    (hmix0 : 0 ≤ mix) (hmixg : mix ≤ 2 * g ^ 2 * N4g) (hN4g : 0 ≤ N4g)
    (henv : 0 ≤ envS) (hLr : 0 ≤ Lr)
    (hlamk : 0 ≤ lamk) (hlamn : 0 ≤ lamn) (hrG1 : 1 ≤ rG)
    (hgpow : g ^ (2 * ew + 4 * n + 5) ≤ lg ^ (|Cg| * ((2 * ew + 4 * n + 5 : ℕ) : ℝ))) :
    2 * (2 ^ k * (((n : ℝ) + 1) * 2 ^ n * (2 * Cst) * (4 * P ^ 2) * pcn) * lamk) ≤
      max A₀ a₀ * lg ^ (max A₀ a₀) * Lr ^ n * envS * lamkn * N4g := by
  have hlg0 : 0 ≤ lg := zero_le_one.trans hlg1
  have hlgC : 0 ≤ lg ^ Cb := Real.rpow_nonneg hlg0 _
  have hnum0 : 0 ≤ num := by rw [hnum]; positivity
  have hA00 : 0 ≤ A₀ := by rw [hA₀]; positivity
  have hCst0 : 0 ≤ Cst := by rw [hCst]; positivity
  have hlamkn0 : 0 ≤ lamkn := by rw [← hlamkn]; positivity
  have heq : 2 * (2 ^ k * (((n : ℝ) + 1) * 2 ^ n * (2 * Cst) * (4 * P ^ 2) * (((n : ℝ) + 1) * K0 *
      (2 * P ^ 4 * rG) ^ n * Lr ^ n * lamn)) * lamk) =
      num * Cw * Bx ^ ew * mix * P ^ 2 * (2 * P ^ 4 * rG) ^ n * (ν / N) * Cb * lg ^ Cb * envS * Lr ^
        n * lamkn := by
    grind
  have hbook := timeRows_rowTh_frozen_aux_book n ew (num := num) (Cw := Cw) (cX := cX)
      (Cb := Cb) (g := g)
    (lgC := lg ^ Cb) (P := P) (Bx := Bx) (νN := ν / N) (mix := mix) (envS := envS) (Lrn := Lr ^ n)
    (lamkn := lamkn) (N4g := N4g)
      (rG := rG) hnum0 hCw hcX hCb hg1 hlgC hP0 hPg hBx0 hBxg (div_nonneg hν0 hN.le) hνN
    hmix0 hmixg hN4g henv (pow_nonneg hLr _) hlamkn0 hrG1
  rw [← hA₀] at hbook
  have hLa : g ^ (2 * ew + 4 * n + 5) * lg ^ Cb ≤ lg ^ a₀ := by
    calc g ^ (2 * ew + 4 * n + 5) * lg ^ Cb ≤
          lg ^ (|Cg| * ((2 * ew + 4 * n + 5 : ℕ) : ℝ)) * lg ^ Cb :=
          mul_le_mul_of_nonneg_right hgpow hlgC
      _ = lg ^ a₀ := by rw [← Real.rpow_add (zero_lt_one.trans_le hlg1), ha₀]
  have hA0C : A₀ ≤ max A₀ a₀ := le_max_left _ _
  have haC : lg ^ a₀ ≤ lg ^ (max A₀ a₀) := Real.rpow_le_rpow_of_exponent_le hlg1 (le_max_right _ _)
  have hX0 : 0 ≤ envS * Lr ^ n * lamkn * N4g := by positivity
  have step0 : 2 * (2 ^ k * (((n : ℝ) + 1) * 2 ^ n * (2 * Cst) * (4 * P ^ 2) * pcn) * lamk) ≤
      2 * (2 ^ k * (((n : ℝ) + 1) * 2 ^ n * (2 * Cst) * (4 * P ^ 2) * (((n : ℝ) + 1) * K0 *
        (2 * P ^ 4 * rG) ^ n * Lr ^ n * lamn)) * lamk) := by
    have h0 : 0 ≤ ((n : ℝ) + 1) * 2 ^ n * (2 * Cst) * (4 * P ^ 2) := by positivity
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_right _ hlamk
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hpcb h0
  refine step0.trans ?_
  rw [heq]
  refine hbook.trans ?_
  calc A₀ * g ^ (2 * ew + 4 * n + 5) * lg ^ Cb * (envS * Lr ^ n * lamkn * N4g)
      = A₀ * (g ^ (2 * ew + 4 * n + 5) * lg ^ Cb) * (envS * Lr ^ n * lamkn * N4g) := by ring
    _ ≤ max A₀ a₀ * lg ^ (max A₀ a₀) * (envS * Lr ^ n * lamkn * N4g) := by
        apply mul_le_mul_of_nonneg_right _ hX0
        exact mul_le_mul hA0C (hLa.trans haC) (by positivity) (hA00.trans hA0C)
    _ = max A₀ a₀ * lg ^ (max A₀ a₀) * Lr ^ n * envS * lamkn * N4g := by ring

/-- Time rows of the frozen wave row of the temperature error, the time version of
`cnorm_ftTh_frozen_le`. Above a threshold, for every piece `1 ≤ i ≤ M` and orders `n ≤ j` and `k`,
take background time data of order `j` with rate `L ≥ Nprev`, amplitude generator time derivatives
`‖∂_t^a ampGen‖ ≤ bbar L^a`, and the time envelope bounds `EnvTimeBoundAt` with constant `C₀` and
rate `L + bbar σ` for pieces `1` to `i`, up to `n` time and `k + 2M + 3` space derivatives. Then
every coefficient of `FtTh_frozen` of piece `i` is jointly smooth, and its `n`-th time derivative is
at most `C (log N)^C (L + bbar σ)^n envScale_i(t) N^(2β(k + n)) N^(-4β)` in `C^k`. -/
theorem timeRows_rowTh_frozen (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (i n k : ℕ), 1 ≤ i → ∀ (C₀ : ℝ), ∃ C : ℝ, ∀ (p : LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeData κ p B K j L → Nprev ≤ L → n ≤ j →
      ∀ (bbar : ℝ), 0 ≤ bbar → (∀ a ≤ j, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      i ≤ p.M →
      (∀ (i' : ℕ), 1 ≤ i' → i' ≤ i → ∀ n' ≤ n, ∀ k' ≤ k + 2 * p.M + 3, ∀ t ∈ Icc B.tIn B.τ,
        EnvTimeBoundAt Pr p R Nprev (fun _ ↦ C₀) (L + bbar * B.sigma κ) i' n' k' t) →
      ∀ (l : ℕ) (s : Fin 2),
        EnvSmooth (Icc B.tIn B.τ) ((Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev i) i).g l s) ∧
        ∀ t ∈ Icc B.tIn B.τ,
          Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
              (fun s' ↦ (Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
                (Icc B.tIn B.τ) t) ≤
            ENNReal.ofReal (C * Real.log p.N ^ C * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
              lamPow p (k + n) *
              p.N ^ (-(4 * p.β))) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun i n k _ C₀ ↦ ⟨0, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨N1, hN1⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨cX, hcX1, Nα, hα2⟩ := timeRows_phaseFactors β Cg
  obtain ⟨Nb, hbr⟩ := envTimeRows_of_envTimeBound Pr β Cg
  obtain ⟨N4, hN4⟩ := polylog_absorb 1 Cg (2 * β) (by positivity)
  refine ⟨max N1 (max Nα (max Nb N4)), fun i n k hi C₀ ↦ ?_⟩
  obtain ⟨Cw, hCw, ew, hwr⟩ := timeRows_rowTh_frozen_aux_wrows n (k + 2 * Mβ + 3)
  obtain ⟨Cb, hCbdef⟩ : ∃ Cb : ℝ, Cb = ∑ _k' ∈ Finset.range (k + 2 * Mβ + 3 + 1), |C₀| := ⟨_, rfl⟩
  have hCb0 : 0 ≤ Cb := by rw [hCbdef]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨num, hnum⟩ : ∃ num : ℝ, num = 16 * 2 ^ k * ((n : ℝ) + 1) ^ 2 * 2 ^ n := ⟨_, rfl⟩
  have hnum0 : 0 ≤ num := by rw [hnum]; positivity
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℝ, A₀ = num * 2 ^ (n + 1) * Cw * rowG cX (n + 1) ^ n * Cb *
      (2 + 2 * cX) ^ ew := ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = |Cg| * ((2 * ew + 4 * n + 5 : ℕ) : ℝ) + Cb := ⟨_, rfl⟩
  have hrG1 : 1 ≤ rowG cX (n + 1) := one_le_pow₀ hcX1
  have hA00 : 0 ≤ A₀ := by rw [hA₀]; positivity
  refine ⟨max A₀ a₀, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA j L hBT _ hnj bbar hb _ _ hEnv l s
  have hpN1 : N1 ≤ p.N := le_trans (le_max_left _ _) hpN
  have hpNα : Nα ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hpN
  have hpNb : Nb ≤ p.N :=
    le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hpN
  have hpN4 : N4 ≤ p.N :=
    le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hpN
  have hpM : p.M = Mβ := by simp only [LayerParams.M, hpβ, hMβ]
  have hab := hH.wf.tIn_lt
  obtain ⟨hNpos, hN1', hlog1, hg1, hgpow, hνN, hν0, hγpos, hmixl⟩ :=
    timeRows_rowTh_frozen_aux_facts p K Nprev Cg hG
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog1
  have hP : ∀ t ∈ Icc B.tIn B.τ, PhaseHyp (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) :=
    fun t ht ↦ hN1 p hpβ hpN1 R K Nprev hG hH t ht
  have hM1 : 1 ≤ p.M := by linarith
  have hP0 : 0 ≤ K.P := le_trans zero_le_one K.P_one
  have hP1 : 1 ≤ K.P := K.P_one
  have hPg : K.P ≤ p.gauge Cg := hG.P
  have hL1 : 1 ≤ L := K.P_one.trans hBT.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hBTn : BgTimeData κ p B K n L := bgTimeData_mono hBT hnj
  have hMX := Xt_le_gauge p R K hH hG
  have hPTR1 := hα2 p hpβ hpNα R K Nprev hG hH hA n L hBTn (p.gauge Cg ^ 2) hMX hL1
  have hPTR : PhaseTimeRows (Icc B.tIn B.τ) R.X (2 * (p.gammaStar * p.ell)) n
      (cX * (1 + |p.gauge Cg ^ 2|)) K.P
      (rowG cX (n + 1) * (L + K.P ^ 2)) :=
    ⟨hPTR1.1, hPTR1.2.1, hPTR1.2.2.1, hPTR1.2.2.2.1, fun n' h1 hn' ↦
      hPTR1.2.2.2.2 n' h1 (Nat.le_succ_of_le hn')⟩
  have hXs : EnvSmooth (Icc B.tIn B.τ) R.X := hPTR.1
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = p.N ^ (2 * p.β) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; exact Real.rpow_pos_of_pos hNpos _
  have hPlam : K.P ≤ lam := by
    refine hPg.trans ?_
    have h := hN4 p.N hpN4
    rw [one_mul, ← hpβ] at h
    unfold LayerParams.gauge; rw [hlam]; exact h
  have hlam1 : 1 ≤ lam := hP1.trans hPlam
  obtain ⟨Lr, hLrdef⟩ : ∃ Lr : ℝ, Lr = L + bbar * B.sigma κ := ⟨_, rfl⟩
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbs : 0 ≤ bbar * B.sigma κ := mul_nonneg hb hσ0
  have hLr1 : 1 ≤ Lr := by rw [hLrdef]; linarith only [hL1, hbs]
  have hLr0 : 0 ≤ Lr := zero_le_one.trans hLr1
  have hLLr : L ≤ Lr := by rw [hLrdef]; linarith only [hbs]
  have henv0 : ∀ t ∈ Icc B.tIn B.τ, 0 ≤ envScale p R i t := by
    intro t ht; unfold envScale
    have h1 := (hA t ht).1
    have h2 : 0 < p.thetaSeed := p.thetaSeed_pos
    have h3 : 0 ≤ p.N ^ (-(2 * p.β * ((i : ℝ) - 1))) := Real.rpow_nonneg hNpos.le _
    exact mul_nonneg (mul_nonneg h1 h2.le) h3
  have hEnv' : ∀ n' ≤ n, ∀ k' ≤ k + 2 * p.M + 3, ∀ t ∈ Icc B.tIn B.τ,
      EnvTimeBoundAt Pr p R Nprev (fun _ ↦ |C₀|) Lr i n' k' t := fun n' hn' k' hk' t ht ↦ by
    rw [hLrdef]
    exact timeRows_rowTh_quad_aux_etbMono Pr p R Nprev hlog1 (abs_nonneg _) (le_abs_self _)
      (by rw [← hLrdef]; exact hLr0) (henv0 t ht) hν0 (hEnv i hi le_rfl n' hn' k' hk' t ht)
  have hbridge := hbr p hpβ hpNb R K Nprev hG hH hA (fun _ ↦ |C₀|) Lr i n (k + 2 * p.M + 3) hi
    (fun _ ↦ abs_nonneg _) hLr0 hEnv'
  have hRHS0 : ∀ t ∈ Icc B.tIn B.τ, 0 ≤
      max A₀ a₀ * Real.log p.N ^ max A₀ a₀ * (L + bbar * B.sigma κ) ^ n * envScale p R i t *
      lamPow p (k + n) * p.N ^ (-(4 * p.β)) := by
    intro t ht
    have h1 : 0 ≤ max A₀ a₀ := hA00.trans (le_max_left _ _)
    have h2 : 0 ≤ Real.log p.N ^ max A₀ a₀ := Real.rpow_nonneg hlog0 _
    have h3 : 0 ≤ (L + bbar * B.sigma κ) ^ n := by rw [← hLrdef]; exact pow_nonneg hLr0 _
    have h4 := henv0 t ht
    have h5 : 0 ≤ lamPow p (k + n) := Real.rpow_nonneg hNpos.le _
    have h6 : 0 ≤ p.N ^ (-(4 * p.β)) := Real.rpow_nonneg hNpos.le _
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4) h5) h6
  have hdegen : (∀ s' ∈ Icc B.tIn B.τ, ∀ x,
      (Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev i) i).g l s s' x = 0) →
      EnvSmooth (Icc B.tIn B.τ) ((Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev i) i).g l s) ∧
      ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
          (fun s' ↦ (Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
            (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (max A₀ a₀ * Real.log p.N ^ max A₀ a₀ * (L + bbar * B.sigma κ) ^ n *
          envScale p R i t *
          lamPow p (k + n) * p.N ^ (-(4 * p.β))) := by
    intro hz
    refine ⟨(contDiffOn_const (c := (0 : ℝ))).congr fun z hz' ↦ hz z.1 hz'.1 z.2, fun t ht ↦ ?_⟩
    refine Analysis.cnorm_le_of_forall_le fun w _ y ↦ ?_
    have hfun :
        (fun x ↦ iteratedDerivWithin n (fun s' ↦
          (Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
        (Icc B.tIn B.τ) t) = fun _ ↦ iteratedDerivWithin n (fun _ ↦ (0 : ℝ)) (Icc B.tIn B.τ) t := by
      funext x
      exact iteratedDerivWithin_congr (f := fun s' ↦
          (Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
        (g := fun _ ↦ (0 : ℝ)) (fun s' hs' ↦ hz s' hs' x) ht
    have h0 : iteratedPartialDeriv w (fun _ ↦
        iteratedDerivWithin n (fun _ ↦ (0 : ℝ)) (Icc B.tIn B.τ) t) y = 0 := by
      have := timeRows_parA_aux_cmul (a := B.tIn)
          (b := B.τ) (0 : ℝ) (fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ)) n t w y
      simpa using this
    rw [hfun, h0, abs_zero]
    exact hRHS0 t ht
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · exact hdegen fun s' hs' x ↦
        (timeRows_rowTh_frozen_aux_coef Pr p R K Nprev hM1 i hi s' (hP s' hs') hN1' 0 s).1
        (Or.inl rfl) x
  by_cases hlL : l ≤ (piece Pr p R Nprev i).om.L
  swap
  · exact hdegen fun s' hs' x ↦
        (timeRows_rowTh_frozen_aux_coef Pr p R K Nprev hM1 i hi s' (hP s' hs') hN1' l s).1
        (Or.inr hlL) x
  have hl1r : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hl0 : (0 : ℝ) < l := zero_lt_one.trans_le hl1r
  have hCb' : ((k + 2 * p.M + 3 + 1 : ℕ) : ℝ) * |C₀| = Cb := by cas
  have hEω : ∀ q : Fin 2, EnvTimeRows (Icc B.tIn B.τ) ((piece Pr p R Nprev i).om.g l q)
      (p.gammaStar * p.ell)
      (fun n' t' ↦ B.nu κ p.N * l *
        (Cb * Real.log p.N ^ Cb * Lr ^ n' * envScale p R i t' * lamPow p n'))
      lam (p.N * l) n (k + 2 * Mβ + 3) := by
    intro q
    have h := (hbridge l hl1 q).2
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    rw [hCb'] at h
    rw [← hpM, hlam]
    exact h
  have hgslice : ∀ q : Fin 2, ∀ s' ∈ Icc B.tIn B.τ,
      ContDiff ℝ ∞ ((piece Pr p R Nprev i).om.g l q s') :=
    fun q s' hs' ↦ timeRows_recip_aux_slice hab _ (hEω q).1 s' hs'
  have hgsupp : ∀ q : Fin 2, ∀ s' ∈ Icc B.tIn B.τ, tsupport ((piece Pr p R Nprev i).om.g l q s') ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    intro q s' hs'
    have h := ((hEω q).2 0 (Nat.zero_le _) s' hs').supp
    have e :
        (fun x ↦ iteratedDerivWithin 0 (fun s ↦
          (piece Pr p R Nprev i).om.g l q s x) (Icc B.tIn B.τ) s') =
        (piece Pr p R Nprev i).om.g l q s' := by funext x; simp [iteratedDerivWithin_zero]
    rwa [e] at h
  obtain ⟨Bx, hBx⟩ : ∃ Bx : ℝ, Bx = p.gammaStar + K.CX + cX * (1 + |p.gauge Cg ^ 2|) := ⟨_, rfl⟩
  obtain ⟨Rr, hRr⟩ : ∃ Rr : ℝ, Rr = K.P ^ 2 * (rowG cX (n + 1) * (L + K.P ^ 2)) := ⟨_, rfl⟩
  obtain ⟨mix, hmix⟩ : ∃ mix : ℝ, mix = (p.gammaStar * p.ell) ^ 2 + lam / (p.N * l) := ⟨_, rfl⟩
  have hCX0 := (hP B.tIn (left_mem_Icc.2 hab.le)).CX_pos
  have hell0 := (hP B.tIn (left_mem_Icc.2 hab.le)).ℓ'_pos
  have hBx0 : 0 ≤ Bx := by rw [hBx]; positivity
  have hmix0 : 0 ≤ mix := by rw [hmix]; positivity
  have hRr0 : 0 ≤ Rr := by rw [hRr]; positivity
  have hLRr : L ≤ Rr := by
    rw [hRr]
    have h1 : L ≤ L + K.P ^ 2 := le_add_of_nonneg_right (by positivity)
    have h2 : L + K.P ^ 2 ≤ rowG cX (n + 1) * (L + K.P ^ 2) :=
      le_mul_of_one_le_left (by positivity) hrG1
    have h3 : rowG cX (n + 1) * (L + K.P ^ 2) ≤ K.P ^ 2 * (rowG cX (n + 1) * (L + K.P ^ 2)) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hP1)
    linarith only [h1, h2, h3]
  obtain ⟨Cst, hCst⟩ : ∃ Cst : ℝ, Cst = Cw * Bx ^ ew * mix / (p.N * l) := ⟨_, rfl⟩
  have hCst0 : 0 ≤ Cst := by rw [hCst]; positivity
  have hW := fun q : Fin 2 ↦
      hwr hab R.X p.M p.gammaStar K.CX (p.gammaStar * p.ell) (cX * (1 + |p.gauge Cg ^ 2|)) K.P
    (rowG cX (n + 1) * (L + K.P ^ 2)) hP hPTR p.N hN1' l hl1 ((piece Pr p R Nprev i).om.g l q) _
      lam (hEω q) hPlam
  have hGr := fun i0 : Fin 2 ↦ timeRows_rowTh_frozen_aux_Grows hab (fun s ↦ B.G s) hBT.smoothG n
    (fun c ↦ 4 * K.P ^ 2 * L ^ c) (fun c hc t ht ↦ hBTn.dtG' c hc t ht) i0
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = if s = 0 then -1 else 1 := ⟨_, rfl⟩
  have hσ : |σ| = 1 := by rw [hσdef]; split_ifs <;> simp
  obtain ⟨Af, hAf⟩ : ∃ Af : Fin 2 → ℝ → R2 → ℝ, Af = fun i0 s' x ↦ if s = 0 then
      wS p.N l (R.X s') ((piece Pr p R Nprev i).om.g l 0 s') p.M x i0 else
      vC p.N l (R.X s') ((piece Pr p R Nprev i).om.g l 0 s') p.M x i0 := ⟨_, rfl⟩
  obtain ⟨Bf, hBf⟩ : ∃ Bf : Fin 2 → ℝ → R2 → ℝ, Bf = fun i0 s' x ↦ if s = 0 then
      vC p.N l (R.X s') ((piece Pr p R Nprev i).om.g l 1 s') p.M x i0 else
      wS p.N l (R.X s') ((piece Pr p R Nprev i).om.g l 1 s') p.M x i0 := ⟨_, rfl⟩
  have hwf := fun q : Fin 2 ↦
      timeRows_rowTh_frozen_aux_wfam hab R.X p.M p.gammaStar K.CX (p.gammaStar * p.ell) hP hXs
    p.N hN1' l hl1 ((piece Pr p R Nprev i).om.g l q) (hEω q).1 (hgsupp q) p.M
  have hAfS : ∀ i0, EnvSmooth (Icc B.tIn B.τ) (Af i0) := by
    intro i0; by_cases hs0 : s = 0
    · rw [hAf]; simp only [hs0, Fin.isValue, ↓reduceIte]; exact (hwf 0).1 i0
    · rw [hAf]; simp only [hs0, Fin.isValue, ↓reduceIte]; exact (hwf 0).2 i0
  have hBfS : ∀ i0, EnvSmooth (Icc B.tIn B.τ) (Bf i0) := by
    intro i0; by_cases hs0 : s = 0
    · rw [hBf]; simp only [hs0, Fin.isValue, ↓reduceIte]; exact (hwf 1).2 i0
    · rw [hBf]; simp only [hs0, Fin.isValue, ↓reduceIte]; exact (hwf 1).1 i0
  have hcoefJ : ∀ s' ∈ Icc B.tIn B.τ, ∀ x,
      (Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev i) i).g l s s' x =
        (Af 0 s' x + σ * Bf 0 s' x) * B.G s' 0 + (Af 1 s' x + σ * Bf 1 s' x) * B.G s' 1 := by
    intro s' hs' x
    have h :=
      (timeRows_rowTh_frozen_aux_coef Pr p R K Nprev hM1 i hi s' (hP s' hs') hN1' l s).2 hl1 hlL
      (fun q ↦ hgslice q s' hs') (fun q ↦ hgsupp q s' hs') x
    rw [h, hAf, hBf, hσdef]
    by_cases hs0 : s = 0
    · simp only [hs0, Fin.isValue, ↓reduceIte]; ring
    · simp only [hs0, Fin.isValue, ↓reduceIte]; ring
  have hAll : ∀ t ∈ Icc B.tIn B.τ,
      EnvSmooth (Icc B.tIn B.τ) ((Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev i) i).g l s) ∧
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n
          (fun s' ↦ (Def46.FtTh_frozen R p.N (pieceFam Pr p R Nprev i) i).g l s s' x)
            (Icc B.tIn B.τ) t) ≤
        ENNReal.ofReal (max A₀ a₀ * Real.log p.N ^ max A₀ a₀ * (L + bbar * B.sigma κ) ^ n *
          envScale p R i t *
          lamPow p (k + n) * p.N ^ (-(4 * p.β))) := by
    intro t ht
    have hGpt : ∀ c ≤ n, 0 ≤ B.nu κ p.N * l *
        (Cb * Real.log p.N ^ Cb * Lr ^ c * envScale p R i t * lamPow p c) := by
      intro c _
      have h1 := henv0 t ht
      have h2 : 0 ≤ lamPow p c := Real.rpow_nonneg hNpos.le _
      have h3 : 0 ≤ Real.log p.N ^ Cb := Real.rpow_nonneg hlog0 _
      positivity
    have hrowsAB : ∀ (q : Fin 2) (i0 : Fin 2), ∀ c ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin c
            (fun s' ↦ wS p.N l (R.X s') ((piece Pr p R Nprev i).om.g l q s') p.M x i0)
              (Icc B.tIn B.τ) t) y| ≤
          Cst * phaseConv (fun n' t' ↦
            B.nu κ p.N * l * (Cb * Real.log p.N ^ Cb * Lr ^ n' * envScale p R i t' * lamPow p n'))
            Rr c t * lam ^ w.length ∧
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin c
            (fun s' ↦ vC p.N l (R.X s') ((piece Pr p R Nprev i).om.g l q s') p.M x i0)
              (Icc B.tIn B.τ) t) y| ≤
          Cst * phaseConv (fun n' t' ↦
            B.nu κ p.N * l * (Cb * Real.log p.N ^ Cb * Lr ^ n' * envScale p R i t' * lamPow p n'))
            Rr c t * lam ^ w.length := by
      intro q i0 c hc w hw y
      have h := hW q c hc t ht p.M w (by rw [hpM]; omega) i0 y
      rw [← hBx, ← hRr, ← hmix] at h
      have e : Cw * Bx ^ ew * (phaseConv (fun n' t' ↦ B.nu κ p.N * l *
          (Cb * Real.log p.N ^ Cb * Lr ^ n' * envScale p R i t' * lamPow p n')) Rr c t / (p.N * l) *
            mix * lam ^ w.length) =
          Cst * phaseConv (fun n' t' ↦ B.nu κ p.N * l *
          (Cb * Real.log p.N ^ Cb * Lr ^ n' * envScale p R i t' * lamPow p n')) Rr c t *
            lam ^ w.length := by
        rw [hCst]; ring
      rw [e] at h
      exact h
    have hArows : ∀ i0 : Fin 2, ∀ c ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin c (fun s' ↦ Af i0 s' x) (Icc B.tIn B.τ) t) y| ≤
          Cst * phaseConv (fun n' t' ↦
            B.nu κ p.N * l * (Cb * Real.log p.N ^ Cb * Lr ^ n' * envScale p R i t' * lamPow p n'))
            Rr c t * lam ^ w.length := by
      intro i0 c hc w hw y; by_cases hs0 : s = 0
      · rw [hAf]; simp only [hs0, Fin.isValue, ↓reduceIte]; exact (hrowsAB 0 i0 c hc w hw y).1
      · rw [hAf]; simp only [hs0, Fin.isValue, ↓reduceIte]; exact (hrowsAB 0 i0 c hc w hw y).2
    have hBrows : ∀ i0 : Fin 2, ∀ c ≤ n, ∀ w : List (Fin 2), w.length ≤ k → ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦
            iteratedDerivWithin c (fun s' ↦ Bf i0 s' x) (Icc B.tIn B.τ) t) y| ≤
          Cst * phaseConv (fun n' t' ↦
            B.nu κ p.N * l * (Cb * Real.log p.N ^ Cb * Lr ^ n' * envScale p R i t' * lamPow p n'))
            Rr c t * lam ^ w.length := by
      intro i0 c hc w hw y; by_cases hs0 : s = 0
      · rw [hBf]; simp only [hs0, Fin.isValue, ↓reduceIte]; exact (hrowsAB 1 i0 c hc w hw y).2
      · rw [hBf]; simp only [hs0, Fin.isValue, ↓reduceIte]; exact (hrowsAB 1 i0 c hc w hw y).1
    have hcore := timeRows_rowTh_frozen_aux_core hab Af Bf hAfS hBfS σ hσ (fun s ↦ B.G s)
        hBT.smoothG K.P L Rr Cst lam hL0
      hLRr hCst0 hlam1 n k t ht
      (fun n' t' ↦ B.nu κ p.N * l *
        (Cb * Real.log p.N ^ Cb * Lr ^ n' * envScale p R i t' * lamPow p n'))
      hGpt (fun i0 c hc t' ht' ↦ (hGr i0).2 c hc t' ht') hArows hBrows _ hcoefJ
    refine ⟨hcore.1, hcore.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    obtain ⟨pcn, hpcn⟩ : ∃ pcn : ℝ, pcn = phaseConv (fun n' t' ↦ B.nu κ p.N * l *
        (Cb * Real.log p.N ^ Cb * Lr ^ n' * envScale p R i t' * lamPow p n')) Rr n t := ⟨_, rfl⟩
    rw [← hpcn]
    have hlp0 : ∀ m : ℕ, 0 ≤ lamPow p m := fun m ↦ Real.rpow_nonneg hNpos.le _
    have hlpmono : ∀ a ≤ n, lamPow p a ≤ lamPow p n := fun a ha ↦ by
      unfold lamPow
      refine Real.rpow_le_rpow_of_exponent_le hN1' ?_
      have hβ0 : 0 ≤ 2 * p.β := by have := p.β_pos; linarith only [this]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha) hβ0
    have hlamk : lam ^ k = lamPow p k := by
      rw [hlam, lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    have hlamadd : lamPow p k * lamPow p n = lamPow p (k + n) := by
      unfold lamPow; rw [← Real.rpow_add hNpos]; congr 1; push_cast; ring
    obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = B.nu κ p.N * l * Cb * Real.log p.N ^ Cb * envScale p R i t :=
      ⟨_, rfl⟩
    have hK00 : 0 ≤ K0 := by
      rw [hK0]; have := henv0 t ht; have : 0 ≤ Real.log p.N ^ Cb :=
        Real.rpow_nonneg hlog0 _; positivity
    have hRle : Rr ≤ (2 * K.P ^ 4 * rowG cX (n + 1)) * Lr := by
      rw [hRr]
      have hP2 : 1 ≤ K.P ^ 2 := one_le_pow₀ hP1
      have e1 : Lr ≤ K.P ^ 2 * Lr := le_mul_of_one_le_left hLr0 hP2
      have e2 : K.P ^ 2 ≤ K.P ^ 2 * Lr := le_mul_of_one_le_right (by positivity) hLr1
      have h1 : L + K.P ^ 2 ≤ 2 * K.P ^ 2 * Lr := by linarith only [hLLr, e1, e2]
      have h0 : 0 ≤ K.P ^ 2 * rowG cX (n + 1) := by positivity
      calc K.P ^ 2 * (rowG cX (n + 1) * (L + K.P ^ 2)) =
            (K.P ^ 2 * rowG cX (n + 1)) * (L + K.P ^ 2) := by ring
        _ ≤ (K.P ^ 2 * rowG cX (n + 1)) * (2 * K.P ^ 2 * Lr) := mul_le_mul_of_nonneg_left h1 h0
        _ = (2 * K.P ^ 4 * rowG cX (n + 1)) * Lr := by ring
    have hRc1 : 1 ≤ 2 * K.P ^ 4 * rowG cX (n + 1) := by
      have h4 : 1 ≤ K.P ^ 4 := one_le_pow₀ hP1
      have h24 : (1 : ℝ) ≤ 2 * K.P ^ 4 := by linarith only [h4]
      exact one_le_mul_of_one_le_of_one_le h24 hrG1
    have hpcb := timeRows_rowTh_frozen_aux_pcb
      (fun n' t' ↦ B.nu κ p.N * l *
        (Cb * Real.log p.N ^ Cb * Lr ^ n' * envScale p R i t' * lamPow p n')) t n
      (K0 := K0) (Lr := Lr) (R := Rr) (Rc := 2 * K.P ^ 4 * rowG cX (n + 1)) (fun a ↦ lamPow p a)
      hK00 hLr1 hRr0 hRc1 hRle (fun a _ ↦ hlp0 a) hlpmono (fun a _ ↦ by rw [hK0]; ring)
    rw [← hpcn] at hpcb
    have hN4g : 0 ≤ p.N ^ (-(4 * p.β)) := Real.rpow_nonneg hNpos.le _
    have hmixle : mix ≤ 2 * p.gauge Cg ^ 2 * p.N ^ (-(4 * p.β)) := by
      rw [hmix, hlam]; exact hmixl l hl1
    have hBxg : Bx ≤ (2 + 2 * cX) * p.gauge Cg ^ 2 := by
      rw [hBx, abs_of_nonneg (by positivity : (0 : ℝ) ≤ p.gauge Cg ^ 2)]
      have hg2 : p.gauge Cg ≤ p.gauge Cg ^ 2 := le_self_pow₀ hg1 two_ne_zero
      have hCXg : K.CX ≤ p.gauge Cg := hG.CX
      have hγg : p.gammaStar ≤ p.gauge Cg := hG.gammaStar
      have h1g : 1 ≤ p.gauge Cg ^ 2 := one_le_pow₀ hg1
      have hc0 : 0 ≤ cX := zero_le_one.trans hcX1
      have h3 : cX * (1 + p.gauge Cg ^ 2) ≤ cX * (2 * p.gauge Cg ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [h1g]) hc0
      linarith only [hg2, hCXg, hγg, h3]
    have hfin := timeRows_rowTh_frozen_aux_final n k ew (Cg := Cg) hnum hCst hK0 hA₀ ha₀ hpcb
        hlamadd hNpos hl0 hCw hcX1 hCb0 hg1 hlog1
      hP0 hPg hBx0 hBxg hν0 hνN hmix0 hmixle hN4g (henv0 t ht) hLr0 (hlp0 k) (hlp0 n) hrG1 (hgpow _)
    rw [hlamk]
    calc _ ≤ max A₀ a₀ * Real.log p.N ^ (max A₀ a₀) * Lr ^ n * envScale p R i t * lamPow p (k + n) *
          p.N ^ (-(4 * p.β)) := hfin
      _ = _ := by rw [hLrdef]
  exact ⟨(hAll B.tIn (left_mem_Icc.2 hab.le)).1, fun t ht ↦ (hAll t ht).2⟩

/-- Envelope time rows stay true for larger bounds `G'` and fewer space derivatives `imax'`. -/
theorem timeRows_rowOm_quad_auxTmono {J : Set ℝ} {g : ℝ → R2 → ℝ} {ℓ' lam Nl : ℝ} {G G' : ℕ → ℝ → ℝ}
    {jm imax imax' : ℕ} (h : EnvTimeRows J g ℓ' G lam Nl jm imax)
    (hG : ∀ n ≤ jm, ∀ t ∈ J, G n t ≤ G' n t)
    (hi : imax' ≤ imax) : EnvTimeRows J g ℓ' G' lam Nl jm imax' :=
  ⟨h.1, fun n hn t ht ↦ envHyp_mono (h.2 n hn t ht) (hG n hn t ht) hi⟩

/-- The zero envelope has time rows with zero bounds, for any parameters that some envelope
satisfies. -/
theorem timeRows_rowOm_quad_auxTzero {a b : ℝ} {g : ℝ → R2 → ℝ} {ℓ' lam Nl : ℝ}
    {G : ℕ → ℝ → ℝ} {jm imax : ℕ}
    (h : EnvTimeRows (Icc a b) g ℓ' G lam Nl jm imax) :
    EnvTimeRows (Icc a b) (fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ)) ℓ' (fun _ _ ↦ 0) lam Nl jm imax := by
  refine ⟨contDiffOn_const, fun n hn t ht ↦ ?_⟩
  have e : (fun _ : R2 ↦ iteratedDerivWithin n (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) t) = fun _ ↦ 0 := by
    norm_num
  rw [e]
  exact envHyp_zero (h.2 n hn t ht)

/-- Envelope time rows are unchanged by a sign. -/
private theorem timeRows_rowOm_quad_auxTneg {a b : ℝ} {g : ℝ → R2 → ℝ} {ℓ' lam Nl : ℝ}
    {G : ℕ → ℝ → ℝ} {jm imax : ℕ}
    (h : EnvTimeRows (Icc a b) g ℓ' G lam Nl jm imax) :
    EnvTimeRows (Icc a b) (fun t x ↦ -g t x) ℓ' G lam Nl jm imax := by
  refine ⟨h.1.neg, fun n hn t ht ↦ ?_⟩
  have e : (fun x : R2 ↦ iteratedDerivWithin n (fun s ↦ -g s x) (Icc a b) t) =
      fun x ↦ -iteratedDerivWithin n (fun s ↦ g s x) (Icc a b) t := by
    funext x; rw [iteratedDerivWithin_fun_neg]
  rw [e]
  exact envHyp_neg (h.2 n hn t ht)

/-- Envelope time rows of a sum: the bounds add. -/
private theorem timeRows_rowOm_quad_auxTadd {a b : ℝ} (hab : a < b) {f g : ℝ → R2 → ℝ}
    {ℓ' lam Nl : ℝ}
    {Gf Gg : ℕ → ℝ → ℝ} {jm imax : ℕ} (hf : EnvTimeRows (Icc a b) f ℓ' Gf lam Nl jm imax)
    (hg : EnvTimeRows (Icc a b) g ℓ' Gg lam Nl jm imax) :
    EnvTimeRows (Icc a b) (fun t x ↦ f t x + g t x) ℓ' (fun n t ↦ Gf n t + Gg n t) lam
      Nl jm imax := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨hf.1.add hg.1, fun n hn t ht ↦ ?_⟩
  have e : (fun x : R2 ↦ iteratedDerivWithin n (fun s ↦ f s x + g s x) (Icc a b) t) =
      fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) (Icc a b) t +
        iteratedDerivWithin n (fun s ↦ g s x) (Icc a b) t := by
    funext x
    exact iteratedDerivWithin_fun_add ht hU
      (((timeRows_mul_fun_aux_tslice hab f hf.1 x) t ht).of_le (by exact_mod_cast le_top))
      (((timeRows_mul_fun_aux_tslice hab g hg.1 x) t ht).of_le (by exact_mod_cast le_top))
  rw [e]
  exact envHyp_add (hf.2 n hn t ht) (hg.2 n hn t ht)

/-- The coefficient `P.coef l s`, which is `P.g l s` up to the number of harmonics and zero above,
has the time rows of `P.g l s`. -/
private theorem timeRows_rowOm_quad_auxTcoef {a b : ℝ} (P : Analysis.Pres) (l : ℕ) (s : Fin 2)
    {ℓ' lam Nl : ℝ}
    {G : ℕ → ℝ → ℝ} {jm imax : ℕ} (h : EnvTimeRows (Icc a b) (P.g l s) ℓ' G lam Nl jm imax) :
    EnvTimeRows (Icc a b) (P.coef l s) ℓ' G lam Nl jm imax := by
  by_cases hl : l ≤ P.L
  · have e : P.coef l s = P.g l s := by funext t x; simp [Analysis.Pres.coef, hl]
    rw [e]; exact h
  · have e : P.coef l s = fun _ _ ↦ 0 := by funext t x; simp [Analysis.Pres.coef, hl]
    rw [e]
    exact timeRows_rowOm_quad_auxTmono (timeRows_rowOm_quad_auxTzero h)
      (fun n hn t ht ↦ (h.2 n hn t ht).G0_nonneg) le_rfl

/-- Envelope time rows of the vorticity coefficients of the sum `F 0 + ... + F (n - 1)` of
presentations: the bounds of the summands add, by induction on `n`. The envelope `g0` only supplies
the side conditions of the zero envelope. -/
theorem timeRows_rowOm_quad_auxTsum {a b : ℝ} (hab : a < b) (F : ℕ → Pres2) (l : ℕ) (s : Fin 2)
    {ℓ' lam Nl : ℝ}
    {jm imax : ℕ} (Gf : ℕ → ℕ → ℝ → ℝ) {g0 : ℝ → R2 → ℝ} {G0 : ℕ → ℝ → ℝ}
    (h0 : EnvTimeRows (Icc a b) g0 ℓ' G0 lam Nl jm imax)
    (hF : ∀ i, EnvTimeRows (Icc a b) ((F i).om.g l s) ℓ' (Gf i) lam Nl jm imax) :
    ∀ n, EnvTimeRows (Icc a b) ((Pres2.sum F n).om.g l s) ℓ' (fun k t ↦
      ∑ i ∈ Finset.range n, Gf i k t) lam Nl jm imax
  | 0 => by
      have e : (Pres2.sum F 0).om.g l s = fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ) := rfl
      rw [e]
      simp only [Finset.range_zero, Finset.sum_empty]
      exact timeRows_rowOm_quad_auxTzero h0
  | n + 1 => by
      have ih := timeRows_rowOm_quad_auxTsum hab F l s Gf h0 hF n
      have e : (Pres2.sum F (n + 1)).om.g l s =
          fun t x ↦ (Pres2.sum F n).om.coef l s t x + (F n).om.coef l s t x := rfl
      rw [e]
      simp only [Finset.sum_range_succ]
      exact timeRows_rowOm_quad_auxTadd hab (timeRows_rowOm_quad_auxTcoef _ l s ih)
        (timeRows_rowOm_quad_auxTcoef _ l s (hF n))

/-- Rewriting a vorticity presentation in the sine form with `omToTrig` keeps the envelope time rows
of its coefficients. -/
theorem timeRows_rowOm_quad_auxTomTrig {a b : ℝ} (S : Analysis.Pres) (l : ℕ) {ℓ' lam Nl : ℝ}
    {G : ℕ → ℝ → ℝ}
    {jm imax : ℕ} (h : ∀ s : Fin 2, EnvTimeRows (Icc a b) (S.g l s) ℓ' G lam Nl jm imax) :
    ∀ s : Fin 2, EnvTimeRows (Icc a b) ((omToTrig S).g l s) ℓ' G lam Nl jm imax := by
  intro s
  by_cases hs : s = 0
  · have e : (omToTrig S).g l s = fun t x ↦ -S.g l 1 t x := by funext t x; simp [omToTrig, hs]
    rw [e]; exact timeRows_rowOm_quad_auxTneg (h 1)
  · have e : (omToTrig S).g l s = S.g l 0 := by funext t x; simp [omToTrig, hs]
    rw [e]; exact h 0

/-- Bound on the double phase convolution `phaseConv2 G1 G2 ρ n t` when `G_k i t ≤ a_k Lr^i lam i`
with `lam` nonnegative, increasing and `lam i lam i' ≤ lam (i + i')`, and `ρ ≤ ρ₀ Lr`: it is at most
`(n + 1)² a1 a2 ρ₀^n Lr^n lam n`. -/
theorem timeRows_rowOm_quad_auxPc2 (G1 G2 : ℕ → ℝ → ℝ) (ρ ρ₀ Lr a1 a2 : ℝ) (lam : ℕ → ℝ)
    (n : ℕ) (t : ℝ)
    (hρ : 0 ≤ ρ) (hρle : ρ ≤ ρ₀ * Lr) (hρ₀ : 1 ≤ ρ₀) (hLr : 1 ≤ Lr) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hlam0 : ∀ i, 0 ≤ lam i) (hlam : ∀ i i', i ≤ i' → lam i ≤ lam i')
    (hlamadd : ∀ i i', lam i * lam i' ≤ lam (i + i'))
    (hG2 : ∀ i, 0 ≤ G2 i t)
    (h1 : ∀ i ≤ n, G1 i t ≤ a1 * Lr ^ i * lam i) (h2 : ∀ i ≤ n, G2 i t ≤ a2 * Lr ^ i * lam i) :
    phaseConv2 G1 G2 ρ n t ≤ ((n : ℝ) + 1) ^ 2 * (a1 * a2 * ρ₀ ^ n * Lr ^ n * lam n) := by
  set M := a1 * a2 * ρ₀ ^ n * Lr ^ n * lam n with hM
  have hM0 : 0 ≤ M := by have := hlam0 n; simp only [hM]; positivity
  have hLr0 : 0 ≤ Lr := by linarith
  have hterm : ∀ i ∈ Finset.range (n + 1), ∀ i' ∈ Finset.range (n + 1 - i),
      G1 i t * G2 i' t * ρ ^ (n - i - i') ≤ M := by
    intro i hi i' hi'
    have hi1 : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi2 : i + i' ≤ n := by have := Finset.mem_range.mp hi'; omega
    have e3 : ρ ^ (n - i - i') ≤ ρ₀ ^ n * Lr ^ (n - i - i') := by
      calc ρ ^ (n - i - i') ≤ (ρ₀ * Lr) ^ (n - i - i') := pow_le_pow_left₀ hρ hρle _
        _ = ρ₀ ^ (n - i - i') * Lr ^ (n - i - i') := mul_pow _ _ _
        _ ≤ ρ₀ ^ n * Lr ^ (n - i - i') :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hρ₀ (by omega)) (pow_nonneg hLr0 _)
    have e4 : lam i * lam i' ≤ lam n := (hlamadd i i').trans (hlam _ _ hi2)
    calc G1 i t * G2 i' t * ρ ^ (n - i - i')
        ≤ (a1 * Lr ^ i * lam i) * (a2 * Lr ^ i' * lam i') * (ρ₀ ^ n * Lr ^ (n - i - i')) :=
          mul_le_mul (mul_le_mul (h1 i hi1) (h2 i' (by omega)) (hG2 i')
            (by have := hlam0 i; positivity)) e3
            (pow_nonneg hρ _) (by have := hlam0 i; have := hlam0 i'; positivity)
      _ = a1 * a2 * ρ₀ ^ n * (Lr ^ i * Lr ^ i' * Lr ^ (n - i - i')) * (lam i * lam i') := by ring
      _ = a1 * a2 * ρ₀ ^ n * Lr ^ n * (lam i * lam i') := by
          rw [← pow_add, ← pow_add, show i + i' + (n - i - i') = n by omega]
      _ ≤ M := by
          simp only [hM]
          exact mul_le_mul_of_nonneg_left e4 (by positivity)
  unfold phaseConv2
  calc ∑ i ∈ Finset.range (n + 1), ∑ i' ∈ Finset.range (n + 1 - i),
        G1 i t * G2 i' t * ρ ^ (n - i - i')
      ≤ ∑ i ∈ Finset.range (n + 1), ∑ _ ∈ Finset.range (n + 1 - i), M :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun i' hi' ↦ hterm i hi i' hi'
    _ ≤ ∑ i ∈ Finset.range (n + 1), ∑ _ ∈ Finset.range (n + 1), M :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) (fun _ _ _ ↦ hM0)
    _ = ((n : ℝ) + 1) ^ 2 * M := by simp [Finset.sum_const, Finset.card_range]; ring

/-- The coefficient `P.coef l q` is jointly smooth when `P.g l q` is, and every `C^k` bound on a
time derivative of `P.g l q` holds for it. -/
theorem timeRows_rowOm_quad_auxTcoefRow {a b : ℝ} (P : Analysis.Pres) (l : ℕ) (q : Fin 2)
    (hP : EnvSmooth (Icc a b) (P.g l q)) :
    EnvSmooth (Icc a b) (P.coef l q) ∧
    ∀ (n k : ℕ) (t : ℝ) (A : ℝ), 0 ≤ A →
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦ P.g l q s x) (Icc a b) t) ≤
        ENNReal.ofReal A →
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin n (fun s ↦ P.coef l q s x) (Icc a b) t) ≤
        ENNReal.ofReal A := by
  by_cases hl : l ≤ P.L
  · have hfun : P.coef l q = P.g l q := by funext t x; simp [Analysis.Pres.coef, hl]
    rw [hfun]; exact ⟨hP, fun n k t A _ h ↦ h⟩
  · have hfun : P.coef l q = fun _ _ ↦ 0 := by funext t x; simp [Analysis.Pres.coef, hl]
    rw [hfun]
    exact ⟨contDiffOn_const, fun n k t A _ _ ↦ timeRows_neg_Ppos_aux_zero _ n k t A⟩

end Layer
end BoussinesqBlowup
