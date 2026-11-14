/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.SolutionConstruction.LayerRows.SiteGradDisp.Brackets

/-!
# The base fields and the structured gauge of the layers

One constant bounds the time rows of the cut-off base fields `θL 0`, `omL 0` and `uL 0` for orders
`p ≤ n + 1` and `k' ≤ n + 3` (`baseLayer_dtj_cnorm_le_uniform_ring`). From the layer step bounds of
every layer, the layers have the structured gauge `LayersStructGaugeRing`
(`layersStructGauge_of_step_ring`). The time rates of the site gradient displacement are in
`EulerBlowup.SolutionConstruction.LayerRows.SiteGradDisp.DisplacedSite`, and the envelopes and
bracket bounds for the fan bridge in
`EulerBlowup.SolutionConstruction.LayerRows.SiteGradDisp.Brackets`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- One constant bounds the time rows of the cut-off base fields `θL 0`, `omL 0` and `uL 0` for
orders `p ≤ n + 1` and `k' ≤ n + 3`. -/
theorem baseLayer_dtj_cnorm_le_uniform_ring (T : Tower.TowerData g κc Pr) (n : ℕ)
    (hbase : ∀ j' ≤ n + 1, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal C) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ p ≤ n + 1, ∀ k' ≤ n + 3, ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k' (SolutionConstruction.Designed.dtj p (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal Cb ∧
      Analysis.cnorm k' (SolutionConstruction.Designed.dtj p (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal Cb ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k'
        (SolutionConstruction.Designed.dtj p (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal Cb := by
  classical
  have hb' : ∀ p k' : ℕ, ∃ C : ℝ, 0 ≤ C ∧ (p ≤ n + 1 → ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k' (SolutionConstruction.Designed.dtj p (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k' (SolutionConstruction.Designed.dtj p (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k'
        (SolutionConstruction.Designed.dtj p (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal C) := by
    intro p k'
    by_cases hp : p ≤ n + 1
    · obtain ⟨C, hC0, hC⟩ := hbase p hp k'
      exact ⟨C, hC0, fun _ ↦ hC⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hp⟩
  choose Cf hCf0 hCf using hb'
  refine ⟨∑ p ∈ Finset.range (n + 2), ∑ k' ∈ Finset.range (n + 4), Cf p k',
    Finset.sum_nonneg (fun p _ ↦ Finset.sum_nonneg (fun k _ ↦ hCf0 p k)), ?_⟩
  intro p hp k' hk' t ht
  have h1 : Cf p k' ≤ ∑ k'' ∈ Finset.range (n + 4), Cf p k'' :=
    Finset.single_le_sum (fun k _ ↦ hCf0 p k) (Finset.mem_range.2 (by omega))
  have hle :=
    ENNReal.ofReal_le_ofReal (h1.trans
        (Finset.single_le_sum (f := fun q ↦ ∑ k'' ∈ Finset.range (n + 4), Cf q k'')
    (fun q _ ↦ Finset.sum_nonneg (fun k _ ↦ hCf0 q k)) (Finset.mem_range.2 (by omega : p < n + 2))))
  obtain ⟨hθ, hω, hu⟩ := hCf p k' hp t ht
  exact ⟨hθ.trans hle, hω.trans hle, fun i ↦ (hu i).trans hle⟩

/-- From the layer step bounds of every layer, the layers have the structured gauge
`LayersStructGaugeRing`. -/
theorem layersStructGauge_of_step_ring (Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (T : Tower.TowerData g κc Pr) (n : ℕ)
    (S V V' J : ℕ → ℝ) (K' K'' : ℝ)
    (hK'' : 1 ≤ K'')
    (hU0 : ∀ m, 1 ≤ m → 0 ≤ envU Cg T n m) (hS0 : ∀ m, 1 ≤ m → 0 ≤ S m) (hV0 : ∀ m, 1 ≤ m → 0 ≤ V m)
    (hV'0 : ∀ m, 1 ≤ m → 0 ≤ V' m) (hJ0 : ∀ m, 0 ≤ J m)
    (hJev : ∃ m₂ : ℕ, ∀ m, m₂ ≤ m → J m ≤ 1)
    (hSV : ∀ m, 1 ≤ m → S m = T.pl.psi0 (m + 1) * T.pl.sigmaFlat m ∧
      V m = LvPin Cg T m ∧ V' m = LvGrow Cg T m)
    (hstep : ∀ (m : ℕ), 1 ≤ m → ∀ (K₀ : ℝ), 1 ≤ K₀ →
      (∀ l, 1 ≤ l → l < m → ∃ L Ls Ls' Lv Lv' : ℝ, SolutionConstruction.Reg.rate T.pl Cg l ≤ L ∧
        L ≤ K₀ * envU Cg T n l ∧
        LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n l L Ls Ls' Lv Lv') →
      ∃ L Ls Ls' Lv Lv' : ℝ, SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧ 0 ≤ Ls ∧ 0 ≤ Ls' ∧
      0 ≤ Lv ∧ 0 ≤ Lv' ∧
        L ≤ (1 / 2) * max K₀ K' * ((1 + J m) * envU Cg T n m) ∧
        Ls ≤ K'' * (max K₀ K' * ((1 + J m) * envU Cg T n m) + S m) ∧
        Ls' ≤ K'' * (max K₀ K' * ((1 + J m) * envU Cg T n m) + S m) * T.pl.N m ^
          (3 / 4 * (T.pl.P m).β) ∧ Lv ≤ K'' * V m ∧ Lv' ≤ K'' * V' m ∧
        LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n m L Ls Ls' Lv Lv') :
    LayersStructGaugeRing Cr Cg K hK χ₀ hχ T n := by
  have hP0 : ∀ m, 1 ≤ m → 0 ≤ T.pl.N m ^ (3 / 4 * (T.pl.P m).β) := by
    intro m hm
    have : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    rw [this]; exact Real.rpow_nonneg (Real.exp_pos _).le _
  let Good : ℝ → ℕ → Prop := fun K₁ m ↦ ∃ L Ls Ls' Lv Lv' : ℝ,
       SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧ 0 ≤ Ls ∧
      0 ≤ Ls' ∧ 0 ≤ Lv ∧ 0 ≤ Lv' ∧
    L ≤ K₁ * envU Cg T n m ∧
    Ls ≤ 2 * K'' * K₁ * (envU Cg T n m + S m) ∧
      Ls' ≤ 2 * K'' * K₁ * (envU Cg T n m + S m) * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) ∧
    Lv ≤ K'' * V m ∧ Lv' ≤ K'' * V' m ∧ LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n m L Ls Ls' Lv Lv'
  have hK''0 : 0 ≤ K'' := by linarith
  have good_mono : ∀ K₁ K₂ m, 1 ≤ m → 0 ≤ K₁ → K₁ ≤ K₂ → Good K₁ m → Good K₂ m := by
    intro K₁ K₂ m hm _ hK ⟨L, Ls, Ls', Lv, Lv', h1, h1', h1s, h1'', h1v, h2, h3, h3s, h3', h3v, h4⟩
    have hUS : 0 ≤ envU Cg T n m + S m := add_nonneg (hU0 m hm) (hS0 m hm)
    refine ⟨L, Ls, Ls', Lv, Lv', h1, h1', h1s, h1'', h1v, h2.trans ?_, h3.trans ?_,
        h3s.trans ?_, h3', h3v, h4⟩
    · exact mul_le_mul_of_nonneg_right hK (hU0 m hm)
    · exact mul_le_mul_of_nonneg_right (by nlinarith) hUS
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) hUS) (hP0 m hm)
  have hstep1 : ∀ m, 1 ≤ m → ∀ K₁ : ℝ, 1 ≤ K₁ → K' ≤ K₁ → (∀ l, 1 ≤ l → l < m → Good K₁ l) →
      Good (K₁ * (1 + J m)) m := by
    intro m hm K₁ hK1 hKK holder
    have hmax : max K₁ K' = K₁ := max_eq_left hKK
    obtain ⟨L, Ls, Ls', Lv, Lv', h1, h1', h1s, h1'', h1v, h2, h3, h3s, h3', h3v, h4⟩ :=
      hstep m hm K₁ hK1 fun l hl hlm ↦ by
      grind
    rw [hmax] at h2 h3 h3s
    have hK0 : 0 ≤ K₁ := by linarith
    have hJ := hJ0 m
    have hUm := hU0 m hm
    have hSm := hS0 m hm
    have eLs : K'' * (K₁ * ((1 + J m) * envU Cg T n m) + S m) ≤
        2 * K'' * (K₁ * (1 + J m)) * (envU Cg T n m + S m) := by
      have e1 : K'' * (K₁ * ((1 + J m) * envU Cg T n m) + S m) ≤
          K'' * (K₁ * (1 + J m) * (envU Cg T n m + S m)) := by
        apply mul_le_mul_of_nonneg_left _ hK''0
        nlinarith [mul_nonneg hK0 hSm, mul_nonneg (mul_nonneg hK0 hSm) hJ]
      have e2 : K'' * (K₁ * (1 + J m) * (envU Cg T n m + S m)) ≤
          2 * K'' * (K₁ * (1 + J m)) * (envU Cg T n m + S m) := by
        linarith
      exact e1.trans e2
    refine ⟨L, Ls, Ls', Lv, Lv', h1, h1', h1s, h1'', h1v, h2.trans ?_, h3.trans eLs,
        h3s.trans ?_, h3', h3v, h4⟩
    · nlinarith [mul_nonneg hK0 hUm, mul_nonneg (mul_nonneg hK0 hUm) hJ]
    · exact mul_le_mul_of_nonneg_right eLs (hP0 m hm)
  have hprefix : ∀ m : ℕ, ∃ Km : ℝ, max 1 K' ≤ Km ∧ ∀ l, 1 ≤ l → l ≤ m → Good Km l := by
    intro m
    induction m with
    | zero => exact ⟨max 1 K', le_rfl, fun l hl hl0 ↦ by omega⟩
    | succ m ih =>
      obtain ⟨Km, hKm, hgood⟩ := ih
      have hKm1 : 1 ≤ Km := (le_max_left _ _).trans hKm
      have hKmK : K' ≤ Km := (le_max_right _ _).trans hKm
      have hnew := hstep1 (m + 1) (by omega) Km hKm1 hKmK fun l hl hlm ↦ hgood l hl (by omega)
      have hle : Km ≤ Km * (1 + J (m + 1)) := by
        have := hJ0 (m + 1); nlinarith
      refine ⟨Km * (1 + J (m + 1)), hKm.trans hle, fun l hl hlm ↦ ?_⟩
      rcases Nat.lt_or_ge l (m + 1) with h | h
      · exact good_mono _ _ l hl (by linarith) hle (hgood l hl (by omega))
      · obtain rfl : l = m + 1 := by omega
        exact hnew
  obtain ⟨m₂, hm₂⟩ := hJev
  obtain ⟨K₁, hKge, hpre⟩ := hprefix m₂
  have hK1 : 1 ≤ K₁ := (le_max_left _ _).trans hKge
  have hKK : K' ≤ K₁ := (le_max_right _ _).trans hKge
  have hK0 : 0 ≤ K₁ := by linarith
  have hall : ∀ m, 1 ≤ m → Good K₁ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      rcases Nat.lt_or_ge m (m₂ + 1) with h | h
      · exact hpre m hm (by omega)
      · have hJ1 := hm₂ m (by omega)
        obtain ⟨L, Ls, Ls', Lv, Lv', h1, h1', h1s, h1'', h1v, h2, h3, h3s, h3', h3v, h4⟩ :=
          hstep m hm K₁ hK1 fun l hl hlm ↦ by
          obtain ⟨L, Ls, Ls', Lv, Lv', a1, -, -, -, -, a2, -, -, -, -, a4⟩ := ih l hlm hl
          exact ⟨L, Ls, Ls', Lv, Lv', a1, a2, a4⟩
        rw [max_eq_left hKK] at h2 h3 h3s
        have hUm := hU0 m hm
        have hSm := hS0 m hm
        have eLs : K'' * (K₁ * ((1 + J m) * envU Cg T n m) + S m) ≤
            2 * K'' * K₁ * (envU Cg T n m + S m) := by
          have : K₁ * ((1 + J m) * envU Cg T n m) + S m ≤ 2 * K₁ * (envU Cg T n m + S m) := by
            nlinarith [mul_nonneg hK0 hUm, mul_nonneg hK0 hSm]
          nlinarith [mul_le_mul_of_nonneg_left this hK''0]
        refine ⟨L, Ls, Ls', Lv, Lv', h1, h1', h1s, h1'', h1v, h2.trans ?_, h3.trans eLs,
            h3s.trans ?_, h3', h3v, h4⟩
        · nlinarith [mul_nonneg hK0 hUm]
        · exact mul_le_mul_of_nonneg_right eLs (hP0 m hm)
  refine ⟨2 * K'' * K₁, by nlinarith, fun m hm ↦ ?_⟩
  obtain ⟨L, Ls, Ls', Lv, Lv', h1, h1', h1s, h1'', h1v, h2, h3, h3s, h3', h3v, h4⟩ := hall m hm
  obtain ⟨hS, hV, hV'⟩ := hSV m hm
  have hRG : RndGrow Cg T n m = (envU Cg T n m + S m) * T.pl.N m ^ (3 / 4 * (T.pl.P m).β) := by
    rw [hS]; rfl
  refine ⟨L, Ls, Ls', Lv, Lv', h1, h1', h1s, h1'', h1v, h2.trans ?_, ?_, ?_, ?_, ?_, h4⟩
  · have hUm := hU0 m hm
    nlinarith [mul_nonneg hK0 hUm]
  · rw [← hS]; exact h3
  · rw [hRG, ← mul_assoc]; exact h3s
  · rw [← hV]
    have hVm := hV0 m hm
    refine h3'.trans ?_
    nlinarith [mul_nonneg hK''0 hVm, mul_nonneg (mul_nonneg hK''0 hVm) hK0]
  · rw [← hV']
    have hVm := hV'0 m hm
    refine h3v.trans ?_
    nlinarith [mul_nonneg hK''0 hVm, mul_nonneg (mul_nonneg hK''0 hVm) hK0]

end SolutionConstruction
end Ring
end EulerBlowup
