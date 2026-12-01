/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes

public import EulerBlowup.TowerData.ReducedLayer.NodeBackground

/-!
# The reduced layer and the inputs of Theorem R

The reduced quantities of a layer satisfy their transport and amplitude equations: the wave vectors
are dual transported by the background velocity gradient (`K1_xiN_transport_ring`), the amplitudes
and coefficients are continuous (`K2_amp_ode_ring`), and after the ramp the reduced equations hold
exactly (`reduced_exact_ring`). We also read the gradients and the flat amplitude of the node
background, bound the schedule sizes and the site error (`schedule_sizes_ring`,
`K13_siteErr_le_ring`), and give the site coefficients of a dressed recipe
(`dressed_site_coefficients`). The node background `nbg`, the condition `IsKinOnRing` and the inputs
`RInputsRing` are in `EulerBlowup.TowerData.ReducedLayer.NodeBackground`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

/-- Slack conversion: `(1 + η_rel) S ≤ X (1 + 10⁻⁵)` gives `(1 + 1.1·10⁻⁵) S ≤ X (1 + 1.1·10⁻⁵)`. -/
private theorem schedule_sizes_ring_aux_eta (S X : ℝ)
    (h : (1 + Tower.TowerData.ηrel) * S ≤ X * (1 + 1e-5)) :
    (1 + 1.1e-5) * S ≤ X * (1 + 1.1e-5) := by
  unfold Tower.TowerData.ηrel at h
  nlinarith

/-- Slack conversion: `(1 + η_rel) S ≤ 3.05` gives `(1 + 1.1·10⁻⁵) S ≤ 3.06`. -/
private theorem schedule_sizes_ring_aux_eta3 (S : ℝ) (h : (1 + Tower.TowerData.ηrel) * S ≤ 3.05) :
    (1 + 1.1e-5) * S ≤ 3.06 := by
  unfold Tower.TowerData.ηrel at h
  nlinarith

/-- Schedule sizes in a ring state through stage `k`: `0 < ψ₀(m) ≤ 0.0069`, bounds on the increments
of clock, gradient, amplitude and strain with the ring slack, `ρ_m ≥ 2.8·10²³`, and stage lengths
`ς_k > 0` with `σ_{k-1} ς_k ≤ 1.2` and `σ_k ς_k ≤ 1.2 ρ_k^(1/2)`. -/
theorem schedule_sizes_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (pde : PDEIface g κc Pr)
    (T : Tower.TowerData g κc Pr)
    (Cg : ℝ → ℝ) (k : ℕ) (hS : T.State pde Cg k) :
    (∀ m, 1 ≤ m → m ≤ k → 0 < T.pl.psi0 m ∧ T.pl.psi0 m ≤ 0.0069 ∧
      Real.exp (-0.042) * T.pl.psi0Sched m ≤ T.pl.psi0 m ∧
      T.pl.psi0 m ≤ Real.exp 4e-7 * T.pl.psi0Sched m) ∧
    (∀ m, 1 ≤ m → m ≤ k + 1 → 0 < T.pl.psi0Sched m ∧ T.pl.psi0Sched m ≤ 0.0069) ∧
    (∀ m, 1 ≤ m → m ≤ k → T.pl.psi0Sched (m + 1) ≤ 4.65e-4 * T.pl.psi0Sched m) ∧
    ((T.pl.P (k + 1)).steer = T.pl.steerSched (k + 1) → (T.pl.P (k + 1)).aPrev = T.pl.frakAman k →
      Real.exp (-(1e-6 : ℝ)) * T.pl.frakA k ≤ T.pl.frakAman k →
      T.pl.frakAman k ≤ Real.exp 0.123 * T.pl.frakA k →
      0 < T.pl.psi0 (k + 1) ∧ Real.exp (-0.042) * T.pl.psi0Sched (k + 1) ≤ T.pl.psi0 (k + 1) ∧
        T.pl.psi0 (k + 1) ≤ Real.exp 4e-7 * T.pl.psi0Sched (k + 1)) ∧
    (∀ m, m + 1 ≤ k →
      (1 + 1.1e-5) * ∑ k' ∈ Finset.Ico (m + 1) (k + 1), T.pl.incrC m k' ≤ 0.003 * (1 + 1.1e-5)) ∧
    (∀ m, 1 ≤ m → m ≤ k →
      (1 + 1.1e-5) * ∑ k' ∈ Finset.Ico m (k + 1), T.pl.incrA m k' ≤ 0.008 * (1 + 1.1e-5)) ∧
    (∀ m, m + 1 ≤ k →
      (1 + 1.1e-5) * ∑ k' ∈ Finset.Ico (m + 1) (k + 1), T.pl.incrDelta m k' ≤
        0.008 * (1 + 1.1e-5)) ∧
    (∀ m, m ≤ k →
      2 * ∑ k' ∈ Finset.Ico m (k + 1), T.pl.incrTheta m k' ≤ 1e-8 * (1 + 1e-5)) ∧
    (∀ m, 1 ≤ m → m ≤ k →
      (1 + 1.1e-5) * ∑ k' ∈ Finset.Ico m (k + 1), T.pl.incrLambda m k' ≤ 3.06) ∧
    (∀ m, 1 ≤ m → m ≤ k → (2.8e23 : ℝ) ≤ T.pl.rho m) ∧
    (∀ k', 1 ≤ k' → k' ≤ k → 0 < T.pl.varsigma k' ∧
      T.pl.sigmaFlat (k' - 1) * T.pl.varsigma k' ≤ 1.2 ∧ T.pl.sigmaFlat k' * T.pl.varsigma k' ≤
        1.2 * T.pl.rho k' ^ (1 / 2 : ℝ)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    TowerEstimates.TowerData.schedule_sizes_of_grad T.pl k
    TowerData.ηrelR hS.1.toStateCore (by unfold TowerData.ηrelR; norm_num) hS.1.S4_grad
  exact ⟨h1, h2, h3, h4, fun m hm ↦ schedule_sizes_ring_aux_eta _ _ (h5 m hm),
    fun m hm hmk ↦ schedule_sizes_ring_aux_eta _ _ (h6 m hm hmk),
    fun m hm ↦ schedule_sizes_ring_aux_eta _ _ (h7 m hm), h8,
    fun m hm hmk ↦ schedule_sizes_ring_aux_eta3 _ (h9 m hm hmk), h10, h11⟩

section KLayer
variable {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}

/-- For a recipe with the tower kinematics, the wave vector of layer `m` is `R.xi N_m`. -/
theorem K0b_xi_eq (T : Tower.TowerData g κc Pr) (m : ℕ) (τ' : ℝ)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ')) (hK : T.IsKinOnRing m τ' R) :
    ∀ t' ∈ Icc (T.pl.tIn m) τ', T.pl.xi m t' = R.xi (T.pl.N m) t' := by
  intro t' ht'
  rw [Tower.TowerData.xi, Layer.NodeRecipeKin.xi, hK.xiN_eq t' ht']

/-- The velocity gradient `D` and swirl gradient `G` of a node background at time `u ≤ τ'` do not
depend on the horizon `τ'`. -/
theorem K0c_nbg_clamp (T : Tower.TowerData g κc Pr) (m : ℕ) (τ' u : ℝ) (hu : u ≤ τ') :
    (T.nbg m τ').D u = (T.nbg m u).D u ∧ (T.nbg m τ').G u = (T.nbg m u).G u := by
  constructor
  · simp only [Tower.TowerData.nbg, Layer.Background.D, min_eq_left hu, min_self, fderiv_sub_const]
  · simp only [Tower.TowerData.nbg, Layer.Background.G, min_eq_left hu, min_self]

/-- The swirl gradient of the node background is the planar `Glt` up to `S_Γ ‖x_m - x_c‖`, when the
Hessian of `GamFlat m` is at most `S_Γ` on the segment from the centre to the node. -/
theorem K0d_nbg_G (T : Tower.TowerData g κc Pr) (m : ℕ) (τ' u : ℝ)
    (hl : T.pl.tIn m ≤ u) (hu : u ≤ τ')
    (hcore : fderiv ℝ T.GamBar (T.xc u) = 0) (hGam : DifferentiableAt ℝ T.GamBar (T.xc u))
    (hdiff : ∀ i < m, DifferentiableAt ℝ (T.pl.θL i u) 0)
    (SΓ : ℝ) (hC2 : ∀ x ∈ segment ℝ (0 : R2) (T.nodeRel m u),
      DifferentiableAt ℝ (T.GamFlat m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.GamFlat m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.GamFlat m u)) x‖ ≤ SΓ) :
    ∃ E : R2, (T.nbg m τ').G u = T.pl.Glt m u + E ∧ ‖E‖ ≤ SΓ * ‖T.nodeRel m u‖ := by
  set p := T.nodeRel m u with hp
  have hseg : Convex ℝ (segment ℝ (0 : R2) p) := convex_segment _ _
  have h0s : (0 : R2) ∈ segment ℝ (0 : R2) p := left_mem_segment _ _ _
  have hps : p ∈ segment ℝ (0 : R2) p := right_mem_segment _ _ _
  have hdθ : ∀ i ∈ Finset.range m, DifferentiableAt ℝ (T.pl.θL i u) 0 :=
    fun i hi ↦ hdiff i (Finset.mem_range.mp hi)
  have hGS : DifferentiableAt ℝ (T.GamBarS u) 0 ∧ fderiv ℝ (T.GamBarS u) 0 = 0 := by
    have hcomp : T.GamBarS u = T.GamBar ∘ fun x ↦ T.xc u + x := by rfl
    have hsh : HasFDerivAt (fun x : R2 ↦ T.xc u + x) (ContinuousLinearMap.id ℝ R2) 0 :=
      ((hasFDerivAt_const (T.xc u) 0).add (hasFDerivAt_id 0)).congr_fderiv (by simp)
    have hg' : HasFDerivAt T.GamBar (fderiv ℝ T.GamBar (T.xc u)) ((fun x : R2 ↦ T.xc u + x) 0) := by
      simp only [add_zero]; exact hGam.hasFDerivAt
    have hd : HasFDerivAt (T.GamBarS u)
        ((fderiv ℝ T.GamBar (T.xc u)).comp (ContinuousLinearMap.id ℝ R2)) 0 := by
      rw [hcomp]; exact hg'.comp 0 hsh
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.fderiv, hcore, ContinuousLinearMap.zero_comp]
  have hF0 : fderiv ℝ (T.GamFlat m u) 0 = ∑ i ∈ Finset.range m, fderiv ℝ (T.pl.θL i u) 0 := by
    have hTh : T.GamFlat m u = fun x ↦ T.GamBarS u x + ∑ i ∈ Finset.range m, T.pl.θL i u x := by
      rfl
    rw [hTh, fderiv_fun_add hGS.1 (DifferentiableAt.fun_sum hdθ),
        fderiv_fun_sum hdθ, hGS.2, zero_add]
  have hGlt : T.pl.Glt m u = (fderiv ℝ (T.GamFlat m u) 0 (e 0)) • e 0 +
      (fderiv ℝ (T.GamFlat m u) 0 (e 1)) • e 1 := by
    have hThl : (T.pl.bg m u).Th u = fun x ↦ ∑ i ∈ Finset.range m, T.pl.θL i u x := by
      funext x; simp [Tower.TowerData.bg, Tower.TowerData.Thlt]
    have hpdl : ∀ j : Fin 2, pd j ((T.pl.bg m u).Th u) 0 = fderiv ℝ (T.GamFlat m u) 0 (e j) := by
      intro j
      simp only [pd, hThl]
      rw [fderiv_fun_sum hdθ, hF0]
    change Layer.Background.G (T.pl.bg m u) u = _
    rw [Layer.Background.G, hpdl 0, hpdl 1]
  have hGn : (T.nbg m τ').G u = (fderiv ℝ (T.GamFlat m u) p (e 0)) • e 0 +
      (fderiv ℝ (T.GamFlat m u) p (e 1)) • e 1 := by
    have hTh : (T.nbg m τ').Th u = fun x ↦ T.GamFlat m u (p + x) := by
      funext x; simp only [Tower.TowerData.nbg, min_eq_left hu, max_eq_left hl, hp]
    have hpd : ∀ j : Fin 2, pd j ((T.nbg m τ').Th u) 0 = fderiv ℝ (T.GamFlat m u) p (e j) := by
      intro j
      simp only [pd, hTh]
      rw [fderiv_comp_add_left, add_zero]
    change Layer.Background.G (T.nbg m τ').toBackground u = _
    rw [Layer.Background.G, hpd 0, hpd 1]
  set L := fderiv ℝ (T.GamFlat m u) p - fderiv ℝ (T.GamFlat m u) 0 with hL
  refine ⟨(L (e 0)) • e 0 + (L (e 1)) • e 1, ?_, ?_⟩
  · rw [hGn, hGlt, hL]
    simp only [sub_apply, sub_smul]
    abel
  · have hLb : ‖L‖ ≤ SΓ * ‖p‖ := by
      have h := hseg.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ (T.GamFlat m u))
        (fun x hx ↦ (hC2 x hx).2.1) (fun x hx ↦ (hC2 x hx).2.2) h0s hps
      simpa [hL] using h
    set v : R2 := (L (e 0)) • e 0 + (L (e 1)) • e 1 with hv
    have hv0 : v 0 = L (e 0) := by simp [hv, e]
    have hv1 : v 1 = L (e 1) := by simp [hv, e]
    have hLv : L v = ‖v‖ ^ 2 := by
      have hdec : v = (v 0) • e 0 + (v 1) • e 1 := by rw [hv0, hv1]
      conv_lhs => rw [hdec]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hv0, ← hv1,
        EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
          Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    have hvn : ‖v‖ ≤ ‖L‖ := by
      by_cases hv0' : v = 0
      · rw [hv0', norm_zero]; exact norm_nonneg _
      · have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv0'
        have h1 : ‖v‖ ^ 2 ≤ ‖L‖ * ‖v‖ := by
          rw [← hLv]; exact (le_abs_self _).trans (by simpa using L.le_opNorm v)
        nlinarith
    exact hvn.trans hLb

/-- For a node born at the centre, the node background of layer `m` has flat amplitude `A_flat4(m)`,
rate `σ = √(κ_c A_flat4(m))` and `ν(N) = N √(κ_c / A_flat4(m))`. -/
theorem K0e_nbg_Aflat (T : Tower.TowerData g κc Pr) (m : ℕ) (τ' : ℝ) (hτ : T.pl.tIn m ≤ τ')
    (hcore : fderiv ℝ T.GamBar (T.xc (T.pl.tIn m)) = 0)
    (hGam : DifferentiableAt ℝ T.GamBar (T.xc (T.pl.tIn m)))
    (hdiff : ∀ i < m, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn m)) 0)
    (hins : T.node m (T.pl.tIn m) = T.xc (T.pl.tIn m)) :
    (T.nbg m τ').Aflat = T.pl.Aflat4 m ∧
    (T.nbg m τ').sigma κc = Real.sqrt (κc * T.pl.Aflat4 m) ∧
    (∀ N, (T.nbg m τ').nu κc N = N * Real.sqrt (κc / T.pl.Aflat4 m)) := by
  have hrel : T.nodeRel m (T.pl.tIn m) = 0 := by rw [Tower.TowerData.nodeRel, hins, sub_self]
  have hdθ : ∀ i ∈ Finset.range m, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn m)) 0 :=
    fun i hi ↦ hdiff i (Finset.mem_range.mp hi)
  have hGS : DifferentiableAt ℝ (T.GamBarS (T.pl.tIn m)) 0 ∧
      ∀ j : Fin 2, pd j (T.GamBarS (T.pl.tIn m)) 0 = 0 := by
    have hcomp : T.GamBarS (T.pl.tIn m) = T.GamBar ∘ fun x ↦ T.xc (T.pl.tIn m) + x := by rfl
    have hsh : HasFDerivAt (fun x : R2 ↦ T.xc (T.pl.tIn m) + x) (ContinuousLinearMap.id ℝ R2) 0 :=
      ((hasFDerivAt_const (T.xc (T.pl.tIn m)) 0).add (hasFDerivAt_id 0)).congr_fderiv (by simp)
    have hg' : HasFDerivAt T.GamBar (fderiv ℝ T.GamBar (T.xc (T.pl.tIn m)))
        ((fun x : R2 ↦ T.xc (T.pl.tIn m) + x) 0) := by
      simp only [add_zero]; exact hGam.hasFDerivAt
    have hd : HasFDerivAt (T.GamBarS (T.pl.tIn m))
        ((fderiv ℝ T.GamBar (T.xc (T.pl.tIn m))).comp (ContinuousLinearMap.id ℝ R2)) 0 := by
      rw [hcomp]; exact hg'.comp 0 hsh
    refine ⟨hd.differentiableAt, fun j ↦ ?_⟩
    simp only [pd, hd.fderiv, hcore, ContinuousLinearMap.zero_comp, zero_apply]
  have hTh : (T.nbg m τ').Th (T.pl.tIn m) = fun x ↦ T.GamBarS (T.pl.tIn m) x + ∑ i ∈ Finset.range m,
      T.pl.θL i (T.pl.tIn m) x := by
    funext x; simp [Tower.TowerData.nbg, Tower.TowerData.GamFlat, min_eq_left hτ, hrel]
  have hpd : ∀ j : Fin 2, pd j ((T.nbg m τ').Th (T.pl.tIn m)) 0 = ∑ i ∈ Finset.range m,
      pd j (T.pl.θL i (T.pl.tIn m)) 0 := by
    intro j
    simp only [pd, hTh]
    rw [fderiv_fun_add hGS.1 (DifferentiableAt.fun_sum hdθ), fderiv_fun_sum hdθ, add_apply,
      sum_apply]
    have := hGS.2 j
    simp only [pd] at this
    rw [this, zero_add]
  have hThl : (T.pl.bg m (T.pl.tIn m)).Th (T.pl.tIn m) = fun x ↦ ∑ i ∈ Finset.range m,
      T.pl.θL i (T.pl.tIn m) x := by
    funext x; simp [Tower.TowerData.bg, Tower.TowerData.Thlt]
  have hpdl : ∀ j : Fin 2, pd j ((T.pl.bg m (T.pl.tIn m)).Th (T.pl.tIn m)) 0 =
      ∑ i ∈ Finset.range m, pd j (T.pl.θL i (T.pl.tIn m)) 0 := by
    intro j
    simp only [pd, hThl]
    rw [fderiv_fun_sum hdθ, sum_apply]
  have hG : Layer.Background.G (T.nbg m τ').toBackground (T.pl.tIn m) =
      Layer.Background.G (T.pl.bg m (T.pl.tIn m)) (T.pl.tIn m) := by
    rw [Layer.Background.G, Layer.Background.G, hpd 0, hpd 1, hpdl 0, hpdl 1]
  have hA : (T.nbg m τ').Aflat = T.pl.Aflat4 m := by
    change ‖Layer.Background.G (T.nbg m τ').toBackground (T.nbg m τ').tIn‖ =
        ‖T.pl.Glt m (T.pl.tIn m)‖
    have htIn : (T.nbg m τ').tIn = T.pl.tIn m := rfl
    rw [htIn]
    exact congrArg _ hG
  refine ⟨hA, ?_, fun N ↦ ?_⟩
  · change Real.sqrt (κc * (T.nbg m τ').Aflat) = _; rw [hA]
  · change N * Real.sqrt (κc / (T.nbg m τ').Aflat) = _; rw [hA]

/-- The velocity gradient of the node background is the gradient of the steering plus the older
layer gradients at the centre, up to `S_d ‖x_m - x_c‖`. -/
theorem K0f_nbg_D_split (T : Tower.TowerData g κc Pr) (m : ℕ) (τ' u : ℝ)
    (hl : T.pl.tIn m ≤ u) (hu : u ≤ τ')
    (hst : DifferentiableAt ℝ (T.vStS u) 0) (hdiff : ∀ i < m, DifferentiableAt ℝ (T.pl.uL i u) 0)
    (Sd : ℝ) (hC2 : ∀ x ∈ segment ℝ (0 : R2) (T.nodeRel m u),
      DifferentiableAt ℝ (T.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.Vlt m u)) x‖ ≤ Sd) :
    ∃ E : R2 →L[ℝ] R2, (T.nbg m τ').D u = fderiv ℝ (T.vStS u) 0 + ∑ i ∈ Finset.range m,
      fderiv ℝ (T.pl.uL i u) 0 + E ∧
      ‖E‖ ≤ Sd * ‖T.nodeRel m u‖ := by
  set p := T.nodeRel m u
  have hseg : Convex ℝ (segment ℝ (0 : R2) p) := convex_segment _ _
  have h0s : (0 : R2) ∈ segment ℝ (0 : R2) p := left_mem_segment _ _ _
  have hps : p ∈ segment ℝ (0 : R2) p := right_mem_segment _ _ _
  have hdu : ∀ i ∈ Finset.range m, DifferentiableAt ℝ (T.pl.uL i u) 0 :=
    fun i hi ↦ hdiff i (Finset.mem_range.mp hi)
  have hVt : T.Vlt m u = fun x ↦ T.vStS u x + ∑ i ∈ Finset.range m, T.pl.uL i u x := by rfl
  have hV0 : fderiv ℝ (T.Vlt m u) 0 = fderiv ℝ (T.vStS u) 0 + ∑ i ∈ Finset.range m,
      fderiv ℝ (T.pl.uL i u) 0 := by
    rw [hVt, fderiv_fun_add hst (DifferentiableAt.fun_sum hdu), fderiv_fun_sum hdu]
  have hnb : (T.nbg m τ').D u = fderiv ℝ (T.Vlt m u) p := by
    simp only [Tower.TowerData.nbg, Layer.Background.D, min_eq_left hu, max_eq_left hl]
    rw [fderiv_sub_const, fderiv_comp_add_left, add_zero]
  refine ⟨fderiv ℝ (T.Vlt m u) p - fderiv ℝ (T.Vlt m u) 0, ?_, ?_⟩
  · rw [hnb, ← hV0]; abel
  · have h := hseg.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ (T.Vlt m u))
      (fun x hx ↦ (hC2 x hx).2.1) (fun x hx ↦ (hC2 x hx).2.2) h0s hps
    simpa using h

/-- The velocity gradient of the node background is the planar `Dlt` up to `S_d ‖x_m - x_c‖`, when
the steering gradient at the centre is `ψ' J`. -/
theorem K0f'_nbg_D_eq_Dlt (T : Tower.TowerData g κc Pr) (m : ℕ) (τ' u : ℝ)
    (hl : T.pl.tIn m ≤ u) (hu : u ≤ τ')
    (steerJet : HasFDerivAt (T.vStS u) ((deriv T.pl.ψ u) • Tower.Jop) 0)
    (hdiff : ∀ i < m, DifferentiableAt ℝ (T.pl.uL i u) 0)
    (Sd : ℝ) (hC2 : ∀ x ∈ segment ℝ (0 : R2) (T.nodeRel m u),
      DifferentiableAt ℝ (T.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt m u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.Vlt m u)) x‖ ≤ Sd) :
    ∃ E : R2 →L[ℝ] R2, (T.nbg m τ').D u = T.pl.Dlt m u + E ∧ ‖E‖ ≤ Sd * ‖T.nodeRel m u‖ := by
  obtain ⟨E, hE, hEb⟩ := K0f_nbg_D_split T m τ' u hl hu steerJet.differentiableAt hdiff Sd hC2
  have hdu : ∀ i ∈ Finset.range m, DifferentiableAt ℝ (T.pl.uL i u) 0 :=
    fun i hi ↦ hdiff i (Finset.mem_range.mp hi)
  have hev : T.pl.uSt u =ᶠ[nhds 0] ⇑((deriv T.pl.ψ u) • Tower.Jop) := by
    filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
    rw [smul_apply, Tower.TowerData.uSt,
      TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
  have hdSt : DifferentiableAt ℝ (T.pl.uSt u) 0 :=
    ((deriv T.pl.ψ u) • Tower.Jop).differentiableAt.congr_of_eventuallyEq hev
  have hU : (T.pl.bg m u).U u = fun x ↦ T.pl.uSt u x + ∑ i ∈ Finset.range m, T.pl.uL i u x := by
    funext x; simp [Tower.TowerData.bg, Tower.TowerData.Ult]
  have hD : T.pl.Dlt m u = (deriv T.pl.ψ u) • Tower.Jop + ∑ i ∈ Finset.range m,
      fderiv ℝ (T.pl.uL i u) 0 := by
    rw [Tower.TowerData.Dlt, Layer.Background.D, hU,
        fderiv_fun_add hdSt (DifferentiableAt.fun_sum hdu),
      fderiv_fun_sum hdu, TowerEstimates.TowerData.steering_site_gradient T.pl u]
  refine ⟨E, ?_, hEb⟩
  rw [hE, steerJet.fderiv, hD]

/-- For a well-formed node background, the trace of its velocity gradient is `-μ`. -/
theorem K0g_nbg_trace (T : Tower.TowerData g κc Pr) (m : ℕ) (τ' : ℝ)
    (hwf : (T.nbg m τ').WellFormed) :
    ∀ u ∈ Icc (T.pl.tIn m) τ', Tower.tr2 ((T.nbg m τ').D u) = -(T.nbg m τ').mu u := by
  intro u hu
  have hIcc : Icc (T.nbg m τ').tIn (T.nbg m τ').τ = Icc (T.pl.tIn m) τ' := rfl
  have hu' : u ∈ Icc (T.nbg m τ').tIn (T.nbg m τ').τ := by rw [hIcc]; exact hu
  rw [← hwf.trD u hu']
  have hU : DifferentiableAt ℝ ((T.nbg m τ').U u) 0 := by
    (have hHo : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) := by
       unfold Ring3D.halfPlane; exact isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)
     have h0 : (0 : R2) ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
       change -(3 * g.r₀ / 4) < (0 : R2) 1
       have hr := g.r₀_pos
       simp only [PiLp.zero_apply]
       linarith
     have hsub : Icc (T.nbg m τ').tIn (T.nbg m τ').τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4) ⊆
         {z : ℝ × R2 | z.1 ∈ Icc (T.nbg m τ').tIn (T.nbg m τ').τ ∧
           z.2 ∈ Layer.halfPlaneN g ((T.nbg m τ').xc z.1)} := by
       rintro ⟨t, x⟩ ⟨ht, hx⟩
       refine ⟨ht, ?_⟩
       have hn : ‖(T.nbg m τ').xc t‖ ≤ g.R₀ / 2 := hwf.node_ok t ht
       have hR := g.R₀_le
       have hr := g.r₀_pos
       have h1 : |((T.nbg m τ').xc t) 1| ≤ ‖(T.nbg m τ').xc t‖ := by
         have h := PiLp.norm_apply_le ((T.nbg m τ').xc t) 1
         rwa [Real.norm_eq_abs] at h
       have hx' : -(3 * g.r₀ / 4) < x 1 := hx
       change 0 < Ring3D.rr g.r₀ ((T.nbg m τ').xc t + x)
       unfold Ring3D.rr
       rw [PiLp.add_apply]
       have h2 := neg_abs_le (((T.nbg m τ').xc t) 1)
       linarith
     have hd : DifferentiableWithinAt ℝ (fun z : ℝ × R2 ↦ (T.nbg m τ').U z.1 z.2)
         (Icc (T.nbg m τ').tIn (T.nbg m τ').τ ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) (u, 0) :=
       ((hwf.smoothU.mono hsub).differentiableOn (by simp)) (u, 0) ⟨hu', h0⟩
     have h := hd.hasFDerivWithinAt.comp (0 : R2)
       ((hasFDerivAt_prodMk_right u (0 : R2)).hasFDerivWithinAt
           (s := Ring3D.halfPlane (3 * g.r₀ / 4)))
       (fun y hy ↦ ⟨hu', hy⟩)
     exact (h.hasFDerivAt (hHo.mem_nhds h0)).differentiableAt)
  have hcoord : ∀ i : Fin 2, pd i (fun y ↦ ((T.nbg m τ').U u y) i) 0 = ((T.nbg m τ').D u) (e i) i :=
    fun i ↦ by
    have hc : HasFDerivAt (fun y ↦ ((T.nbg m τ').U u y) i)
        ((EuclideanSpace.proj i : R2 →L[ℝ] ℝ).comp (fderiv ℝ ((T.nbg m τ').U u) 0)) 0 :=
      (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt.comp 0 hU.hasFDerivAt
    unfold pd
    rw [hc.fderiv]
    rfl
  unfold Tower.tr2 div2
  rw [hcoord 0, hcoord 1]

/-- The effective buoyancy of the node background is `2 GamFlat l (x_l - x_c) / r(x_l)³`. -/
theorem nbg_kappaC_close_ring_aux_read (T : Tower.TowerData g κc Pr) (l : ℕ) (t₁ u : ℝ)
    (hu : u ∈ Icc (T.pl.tIn l) t₁) :
    (T.nbg l t₁).kappaC u = 2 * T.GamFlat l u (T.nodeRel l u) / (g.r₀ + (T.node l u) 1) ^ 3 := by
  have hmin : min u t₁ = u := min_eq_left hu.2
  have hcl : max (min u t₁) (T.pl.tIn l) = u := by rw [hmin, max_eq_left hu.1]
  have hG : (T.nbg l t₁).GamC u = T.GamFlat l u (T.nodeRel l u) := by
    change T.GamFlat l (min u t₁) (T.nodeRel l (max (min u t₁) (T.pl.tIn l)) + 0) = _
    rw [hcl, hmin, add_zero]
  have hxc : (T.nbg l t₁).xc u = T.node l u := by
    change T.node l (max (min u t₁) (T.pl.tIn l)) + (u - max (min u t₁) (T.pl.tIn l)) • _ =
        T.node l u
    rw [hcl, sub_self, zero_smul, add_zero]
  change 2 * (T.nbg l t₁).GamC u / (T.nbg l t₁).rc u ^ 3 = _
  rw [hG]
  change 2 * T.GamFlat l u (T.nodeRel l u) / (g.r₀ + ((T.nbg l t₁).xc u) 1) ^ 3 = _
  rw [hxc]

/-- Scalar step of the buoyancy bound: `|a| ≤ A`, `|s| ≤ S`, `|c| ≤ 10⁻⁷` and `6S + A ≤ 5·10⁻⁷` give
`|(1 + a)(1 + s)⁻³ e^c - 1| ≤ 10⁻⁶`. -/
theorem nbg_kappaC_close_ring_aux_scalar (a s c : ℝ) (A S : ℝ) (ha : |a| ≤ A) (hs : |s| ≤ S)
    (hc : |c| ≤ 1e-7)
    (hAS : 6 * S + A ≤ 5e-7) (hA0 : 0 ≤ A) (hS0 : 0 ≤ S) :
    |(1 + a) * ((1 + s) ^ 3)⁻¹ * Real.exp c - 1| ≤ 1e-6 := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  have hspos : 0 < 1 + s := by linarith
  have hcube_pos : 0 < (1 + s) ^ 3 := pow_pos hspos 3
  have he_lo : 1 - 1e-7 ≤ Real.exp c := by cega
  have he_hi : Real.exp c ≤ 1 + 1.1e-7 := by cega
  have he_pos : 0 < Real.exp c := Real.exp_pos c
  have hcube_hi : (1 + s) ^ 3 ≤ 1 + 3.1 * S := by nlinarith [sq_nonneg s, mul_nonneg hS0 hS0]
  have hcube_lo : 1 - 3.1 * S ≤ (1 + s) ^ 3 := by nlinarith [sq_nonneg s, mul_nonneg hS0 hS0]
  set P := (1 + a) * ((1 + s) ^ 3)⁻¹ * Real.exp c with hP
  have hPq : P * (1 + s) ^ 3 = (1 + a) * Real.exp c := by cas
  have hP_hi : P ≤ 1 + 1e-6 := by
    by_contra h
    push Not at h
    have h1 : (1 + 1e-6) * (1 - 3.1 * S) < P * (1 + s) ^ 3 := by
      calc (1 + 1e-6) * (1 - 3.1 * S) ≤ (1 + 1e-6) * (1 + s) ^ 3 :=
            mul_le_mul_of_nonneg_left hcube_lo (by norm_num)
        _ < P * (1 + s) ^ 3 := mul_lt_mul_of_pos_right h hcube_pos
    rw [hPq] at h1
    have h2 : (1 + a) * Real.exp c ≤ (1 + A) * (1 + 1.1e-7) :=
      mul_le_mul (by linarith) he_hi he_pos.le (by linarith)
    nlinarith
  have hP_lo : 1 - 1e-6 ≤ P := by
    by_contra h
    push Not at h
    have h1 : P * (1 + s) ^ 3 < (1 - 1e-6) * (1 + 3.1 * S) := by
      calc P * (1 + s) ^ 3 < (1 - 1e-6) * (1 + s) ^ 3 := mul_lt_mul_of_pos_right h hcube_pos
        _ ≤ (1 - 1e-6) * (1 + 3.1 * S) := mul_le_mul_of_nonneg_left hcube_hi (by norm_num)
    rw [hPq] at h1
    have h2 : (1 - A) * (1 - 1e-7) ≤ (1 + a) * Real.exp c :=
      mul_le_mul (by linarith) he_lo (by norm_num) (by linarith)
    nlinarith
  rw [abs_le]; constructor <;> linarith

/-- The primitive of a smooth function on `[a, b]` is smooth there. -/
theorem nbg_kappaC_close_ring_aux_primitive (f : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hf : ContDiffOn ℝ ∞ f (Icc a b)) :
    ContDiffOn ℝ ∞ (fun t ↦ ∫ s in a..t, f s) (Icc a b) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hfc : ContinuousOn f (Icc a b) := hf.continuousOn
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt (fun u ↦ ∫ s in a..u, f s) (f t) (Icc a b) t := by
    intro t ht
    have : Fact (t ∈ Icc a b) := ⟨ht⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hfc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (hfc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hfc.continuousWithinAt ht)
  refine (contDiffOn_infty_iff_derivWithin hU).2 ⟨fun t ht ↦
      (hderiv t ht).differentiableWithinAt, ?_⟩
  exact hf.congr fun t ht ↦ (hderiv t ht).derivWithin (hU t ht)

/-- For a recipe with the tower kinematics, the growth and drive of layer `m` are those of the
recipe. -/
theorem K0h_growth_eq (T : Tower.TowerData g κc Pr) (m : ℕ) (τ' : ℝ)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ')) (hK : T.IsKinOnRing m τ' R) :
    ∀ t' ∈ Icc (T.pl.tIn m) τ', T.pl.growth m t' = R.growth t' ∧ T.pl.whatD m t' = R.whatDc t' := by
  intro t' ht'
  have htIn : T.pl.tIn m ∈ Icc (T.pl.tIn m) τ' := ⟨le_rfl, ht'.1.trans ht'.2⟩
  have hR := hK.Rtil_eq (T.pl.tIn m) htIn t' ht'
  have hgrow : T.pl.growth m t' = T.pl.Rhat m t' (T.pl.tIn m) (e 0) 0 := rfl
  have hwhat : T.pl.whatD m t' = T.pl.Rhat m t' (T.pl.tIn m) (e 0) 1 := rfl
  have hRg : R.growth t' = R.Rhat t' (T.pl.tIn m) (e 0) 0 := rfl
  have hRw : R.whatDc t' = Real.exp (-(T.nbg m τ').imu t') * R.Rhat t' (T.pl.tIn m) (e 0) 1 := rfl
  rw [hgrow, hwhat, hRg, hRw, ← hR]
  constructor
  · simp [Layer.NodeRecipeKin.Rtil, e]
  · simp [Layer.NodeRecipeKin.Rtil, e]
    ring

/-- For `i ≥ 1` the ring jet tolerance is the planar `epsJ`. -/
theorem K0i_epsJRing_succ (T : Tower.TowerData g κc Pr) (Cε : ℝ → ℝ) (i : ℕ) (hi : 1 ≤ i) :
    T.epsJRing Cε i = T.pl.epsJ Cε i := by
  have hi0 : i ≠ 0 := by omega
  have hN : T.pl.N i = (T.pl.P i).N := by unfold Tower.TowerData.N; rw [ite_eq_right hi0]
  unfold Tower.TowerData.epsJRing Tower.TowerData.gaugeL Layer.LayerParams.gauge
      Tower.TowerData.epsJ
      Tower.TowerData.gaugeJ
  rw [ite_eq_right hi0, ite_eq_right hi0, hN]

/-- A transported phase on a well-formed node background has nonzero normalised wave vector. -/
theorem K1_xiN_transport_ring_s_asm_6_aux_ne_zero {g : RingGeom}
    (B : Layer.NodeBackground g) (hB : B.WellFormed)
    (M : ℕ) (hM : 1 ≤ M) (Xt : ℝ → Analysis.Poly M)
    (hX : Layer.IsTransportedPhase B.toBackground M Xt) :
    ∀ t ∈ Icc B.tIn B.τ, Layer.xiN Xt t ≠ 0 := by
  intro t₁ ht₁ hzero
  have ht0 : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hB.tIn_lt.le⟩
  have hu : Analysis.JetsContinuousOn 1 B.U (Icc B.tIn B.τ) :=
    Layer.NodeBackground.WellFormed.jetsContinuousOn hB 1
  have hθ := Analysis.LA6_linVec M M hM hM B.U (Icc B.tIn B.τ) hB.restU Xt hX.solves
  have hz : ∀ J : Matrix (Fin 2) (Fin 2) ℝ, Analysis.linField J 0 = 0 := by
    intro J; ext i; fin_cases i <;> simp [Analysis.linField]
  have hθ' : ∀ t ∈ Icc B.tIn B.τ, HasDerivWithinAt (fun _ : ℝ ↦ (0 : R2))
      (Analysis.linField (Analysis.jacobianAtZero (B.U t)) ((fun _ : ℝ ↦ (0 : R2)) t))
        (Icc B.tIn B.τ) t := by
    intro t _; rw [hz]; exact hasDerivWithinAt_const _ _ _
  have hall := Analysis.E26_unique B.U B.tIn B.τ t₁ ht₁ hu (fun s ↦ (Xt s).linVec)
      (fun _ ↦ 0) hθ hθ' hzero
  have hinit : Layer.xiN Xt B.tIn = B.seedDir := Layer.xiN_tIn_eq_seedDir B M hM Xt hX
  have hsd : B.seedDir = 0 := by rw [← hinit]; exact hall B.tIn ht0
  have hnorm : ‖B.seedDir‖ ^ 2 = 1 + B.Xin ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)),
      Fin.sum_univ_two]
    simp [Layer.Background.seedDir, Layer.Background.e1', Layer.Background.e2',
        Layer.frameE1, Layer.frameE2, e]
    nlinarith [Real.sin_sq_add_cos_sq B.frame]
  rw [hsd, norm_zero] at hnorm
  nlinarith [sq_nonneg B.Xin]

/-- On a well-formed node background, the normalised and the full wave vectors of layer `m` are dual
transported by the background velocity gradient, and the normalised one never vanishes. -/
theorem K1_xiN_transport_ring (T : Tower.TowerData g κc Pr) (m : ℕ) (τ' : ℝ)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ')) (hK : T.IsKinOnRing m τ' R)
    (hwf : (T.nbg m τ').WellFormed) :
    Tower.IsDualTransported (fun u ↦ (T.nbg m u).D u) (Icc (T.pl.tIn m) τ') (T.pl.xiN m) ∧
    Tower.IsDualTransported (fun u ↦ (T.nbg m u).D u) (Icc (T.pl.tIn m) τ') (T.pl.xi m) ∧
    ∀ u ∈ Icc (T.pl.tIn m) τ', T.pl.xiN m u ≠ 0 := by
  have hM : 1 ≤ (T.pl.P m).M := by
    unfold Layer.LayerParams.M; exact Nat.one_le_ceil_iff.2
        (by have := (T.pl.P m).β_pos; positivity)
  have hIcc : Icc (T.nbg m τ').tIn (T.nbg m τ').τ = Icc (T.pl.tIn m) τ' := rfl
  have heq := hK.xiN_eq
  have hD : ∀ u ∈ Icc (T.pl.tIn m) τ', (T.nbg m τ').D u = (T.nbg m u).D u :=
    fun u hu ↦ (K0c_nbg_clamp T m τ' u hu.2).1
  have h1 : Tower.IsDualTransported (fun u ↦ (T.nbg m u).D u) (Icc (T.pl.tIn m) τ')
      (T.pl.xiN m) := by
    intro u hu
    have h := Layer.hasDerivWithinAt_xiN (T.nbg m τ') hwf (T.pl.P m).M hM R.Xt R.phase u (hIcc ▸ hu)
    rw [hIcc, hD u hu] at h
    have h' : HasDerivWithinAt (fun s ↦ Layer.xiN R.Xt s)
        (-(ContinuousLinearMap.adjoint ((T.nbg m u).D u) (T.pl.xiN m u)))
        (Icc (T.pl.tIn m) τ') u := by
      rw [heq u hu]; exact h
    exact h'.congr_of_mem (fun y hy ↦ (heq y hy).trans rfl) hu
  refine ⟨h1, ?_, ?_⟩
  · intro u hu
    have h := (h1 u hu).const_smul (T.pl.N m)
    have hfun : (T.pl.N m • T.pl.xiN m) = T.pl.xi m := by funext y; rfl
    rw [hfun] at h
    refine h.congr_deriv ?_
    simp only [Tower.TowerData.xi, map_smul, smul_neg]
  · intro u hu
    rw [heq u hu]
    exact K1_xiN_transport_ring_s_asm_6_aux_ne_zero (T.nbg m τ') hwf (T.pl.P m).M hM R.Xt
        R.phase u (hIcc ▸ hu)

/-- Continuity of the reduced quantities of layer `m`: wave vector, its length, gradient, amplitude
`Θ`, shear `Ω` and the propagator `Φ` are continuous on the window. -/
theorem K3_reduced_continuity_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (m : ℕ) (hm : 1 ≤ m) (τ' : ℝ)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ')) (hK : T.IsKinOnRing m τ' R)
    (hwf : (T.nbg m τ').WellFormed)
    (hμ : ContinuousOn (T.nbg m τ').mu (Icc (T.pl.tIn m) τ')) :
    ContinuousOn (T.pl.xiN m) (Icc (T.pl.tIn m) τ') ∧
    ContinuousOn (fun u ↦ ‖T.pl.xi m u‖) (Icc (T.pl.tIn m) τ') ∧
    ContinuousOn (T.pl.Agrad m) (Icc (T.pl.tIn m) τ') ∧
    ContinuousOn (T.pl.Theta m) (Icc (T.pl.tIn m) τ') ∧
    ContinuousOn (T.pl.Omega m) (Icc (T.pl.tIn m) τ') ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ T.pl.Phi m p.1 p.2)
      (Icc (T.pl.tIn m) τ' ×ˢ Icc (T.pl.tIn m) τ') := by
  have hm0 : m ≠ 0 := by omega
  have hIcc : Icc (T.nbg m τ').tIn (T.nbg m τ').τ = Icc (T.pl.tIn m) τ' := rfl
  have hτ : T.pl.tIn m < τ' := hwf.tIn_lt
  have hsJ : T.pl.tIn m ∈ Icc (T.pl.tIn m) τ' := ⟨le_rfl, hτ.le⟩
  obtain ⟨hT, -, -⟩ := K1_xiN_transport_ring T m τ' R hK hwf
  have hξ : ContinuousOn (T.pl.xiN m) (Icc (T.pl.tIn m) τ') :=
    fun u hu ↦ (hT u hu).continuousWithinAt
  have hnorm : ContinuousOn (fun u ↦ ‖T.pl.xi m u‖) (Icc (T.pl.tIn m) τ') := by
    have h : ContinuousOn (T.pl.xi m) (Icc (T.pl.tIn m) τ') := by
      have hfun : T.pl.xi m = fun u ↦ T.pl.N m • T.pl.xiN m u := rfl
      rw [hfun]; exact (continuousOn_const (c := T.pl.N m)).smul hξ
    exact h.norm
  have hRhat : ∀ (v : R2) (i : Fin 2),
      ContinuousOn (fun t' ↦ R.Rhat t' (T.pl.tIn m) v i) (Icc (T.pl.tIn m) τ') := by
    intro v i
    have hc : ContinuousOn (fun t' ↦ R.Rhat t' (T.pl.tIn m)) (Icc (T.pl.tIn m) τ') := fun t' ht' ↦
      (R.prop.eqn (T.pl.tIn m) (hIcc ▸ hsJ) t' (hIcc ▸ ht')).continuousWithinAt
    exact (PiLp.continuous_apply 2 _ i).comp_continuousOn (hc.clm_apply continuousOn_const)
  have hgrowth : ContinuousOn (T.pl.growth m) (Icc (T.pl.tIn m) τ') :=
    (hRhat (e 0) 0).congr fun t' ht' ↦ (K0h_growth_eq T m τ' R hK t' ht').1
  have himu : ContinuousOn (T.nbg m τ').imu (Icc (T.pl.tIn m) τ') := fun t _ ↦
    (Layer.Rtil_prop_aux_imu (T.nbg m τ') (hIcc.symm ▸ hμ) t).continuousWithinAt.mono
      (le_of_eq hIcc.symm)
  have hwhatD : ContinuousOn (T.pl.whatD m) (Icc (T.pl.tIn m) τ') := by
    have h : ContinuousOn (fun t' ↦
        Real.exp (-(T.nbg m τ').imu t') * R.Rhat t' (T.pl.tIn m) (e 0) 1)
        (Icc (T.pl.tIn m) τ') := (Real.continuous_exp.comp_continuousOn himu.neg).mul
          (hRhat (e 0) 1)
    exact h.congr fun t' ht' ↦ (K0h_growth_eq T m τ' R hK t' ht').2
  have hramp : Continuous (T.pl.ramp m) := by
    unfold Tower.TowerData.ramp
    exact Pr.hw.smooth.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hΘ : ContinuousOn (T.pl.Theta m) (Icc (T.pl.tIn m) τ') := by
    have hfun : T.pl.Theta m = fun t' ↦
        Tower.TowerData.sgnAmp * (T.pl.ramp m t' * (T.pl.P m).thetaSeed * T.pl.growth m t') := by
      funext t'; simp only [Tower.TowerData.Theta, ite_eq_right hm0]
    rw [hfun]
    exact continuousOn_const.mul ((hramp.continuousOn.mul continuousOn_const).mul hgrowth)
  have hΩ : ContinuousOn (T.pl.Omega m) (Icc (T.pl.tIn m) τ') := by
    have hfun : T.pl.Omega m =
        fun t' ↦ Tower.TowerData.sgnAmp *
          (T.pl.nu m * (T.pl.ramp m t' * (T.pl.P m).thetaSeed * T.pl.whatD m t')) := by
      funext t'; simp only [Tower.TowerData.Omega, ite_eq_right hm0]
    rw [hfun]
    exact continuousOn_const.mul (continuousOn_const.mul
      ((hramp.continuousOn.mul continuousOn_const).mul hwhatD))
  have hA : ContinuousOn (T.pl.Agrad m) (Icc (T.pl.tIn m) τ') := by
    have hfun : T.pl.Agrad m = fun u ↦ |T.pl.Theta m u| * ‖T.pl.xi m u‖ := rfl
    rw [hfun]
    exact (continuous_abs.comp_continuousOn hΘ).mul hnorm
  refine ⟨hξ, hnorm, hA, hΘ, hΩ, ?_⟩
  have hD : ContinuousOn (fun t ↦ (T.nbg m τ').D t) (Icc (T.pl.tIn m) τ') := by
    have h := Layer.NodeBackground.WellFormed.continuousOn_D hwf
    rw [hIcc] at h; exact h
  have hflow : Layer.IsLinPropagator (fun t ↦ (T.nbg m τ').D t) (Icc (T.pl.tIn m) τ') R.Phi := by
    have h := R.flow; rw [hIcc] at h; exact h
  have hj := Layer.linPropagator_jointly_continuous _ _ _ hD R.Phi hflow
  refine hj.congr fun p hp ↦ ?_
  obtain ⟨h1, h2⟩ := Set.mem_prod.1 hp
  simp only [hK.Phi_eq p.2 h2 p.1 h1]

/-- The stretching rate of a well-formed node background is continuous. -/
theorem K2_amp_ode_ring_aux_mu_cont {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (m : ℕ) (τ' : ℝ)
    (hwf : (T.nbg m τ').WellFormed) : ContinuousOn (T.nbg m τ').mu (Icc (T.pl.tIn m) τ') := by
  have hIcc : Icc (T.nbg m τ').tIn (T.nbg m τ').τ = Icc (T.pl.tIn m) τ' := rfl
  have hD := Layer.NodeBackground.WellFormed.continuousOn_D hwf
  rw [hIcc] at hD
  have htr := K0g_nbg_trace T m τ' hwf
  have h0 : ContinuousOn (fun u ↦ (T.nbg m τ').D u (e 0) 0) (Icc (T.pl.tIn m) τ') :=
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn (hD.clm_apply continuousOn_const)
  have h1 : ContinuousOn (fun u ↦ (T.nbg m τ').D u (e 1) 1) (Icc (T.pl.tIn m) τ') :=
    (PiLp.continuous_apply 2 _ 1).comp_continuousOn (hD.clm_apply continuousOn_const)
  refine ((h0.add h1).neg).congr fun u hu ↦ ?_
  have h := htr u hu
  unfold Tower.tr2 at h
  change (T.nbg m τ').mu u = -((T.nbg m τ').D u (e 0) 0 + (T.nbg m τ').D u (e 1) 1)
  rw [h, neg_neg]

/-- With continuous dressed coefficients, the amplitude `Θ`, shear `Ω` and the coefficients `a_c`,
`b_c` of layer `m` are continuous on the window. -/
theorem K2_amp_ode_ring (T : Tower.TowerData g κc Pr) (m : ℕ) (hm : 1 ≤ m) (τ' : ℝ)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ')) (hK : T.IsKinOnRing m τ' R)
    (hwf : (T.nbg m τ').WellFormed)
    (hcoef : ContinuousOn R.ad (Icc (T.pl.tIn m) τ') ∧ ContinuousOn R.bd (Icc (T.pl.tIn m) τ')) :
    ContinuousOn (T.pl.Theta m) (Icc (T.pl.tIn m) τ') ∧
    ContinuousOn (T.pl.Omega m) (Icc (T.pl.tIn m) τ') ∧
    ContinuousOn R.ac (Icc (T.pl.tIn m) τ') ∧ ContinuousOn R.bc (Icc (T.pl.tIn m) τ') := by
  have hIcc : Icc (T.nbg m τ').tIn (T.nbg m τ').τ = Icc (T.pl.tIn m) τ' := rfl
  have hm0 : m ≠ 0 := by omega
  have hμ := K2_amp_ode_ring_aux_mu_cont T m τ' hwf
  have himu : ContinuousOn (T.nbg m τ').imu (Icc (T.pl.tIn m) τ') := fun u _ ↦ by
    have h := Layer.Rtil_prop_aux_imu (T.nbg m τ') (by rw [hIcc]; exact hμ) u
    rw [hIcc] at h
    exact h.continuousWithinAt
  have hac : ContinuousOn R.ac (Icc (T.pl.tIn m) τ') := hcoef.1.mul himu.rexp
  have hbc : ContinuousOn R.bc (Icc (T.pl.tIn m) τ') := hcoef.2.mul himu.neg.rexp
  have hprop := R.prop
  rw [hIcc] at hprop
  have htIn : T.pl.tIn m ∈ Icc (T.pl.tIn m) τ' := ⟨le_rfl, hwf.tIn_lt.le⟩
  have hRc : ContinuousOn (fun v ↦ R.Rhat v (T.pl.tIn m)) (Icc (T.pl.tIn m) τ') :=
    fun v hv ↦ (hprop.eqn _ htIn v hv).continuousWithinAt
  have hg : ContinuousOn (T.pl.growth m) (Icc (T.pl.tIn m) τ') := by
    have h : ContinuousOn (fun v ↦ R.Rhat v (T.pl.tIn m) (e 0) 0) (Icc (T.pl.tIn m) τ') :=
      (PiLp.continuous_apply 2 _ 0).comp_continuousOn (hRc.clm_apply continuousOn_const)
    exact h.congr fun v hv ↦ (K0h_growth_eq T m τ' R hK v hv).1
  have hW : ContinuousOn (T.pl.whatD m) (Icc (T.pl.tIn m) τ') := by
    have h : ContinuousOn (fun v ↦ Real.exp (-(T.nbg m τ').imu v) * R.Rhat v (T.pl.tIn m) (e 0) 1)
        (Icc (T.pl.tIn m) τ') :=
      himu.neg.rexp.mul ((PiLp.continuous_apply 2 _ 1).comp_continuousOn
        (hRc.clm_apply continuousOn_const))
    exact h.congr fun v hv ↦ (K0h_growth_eq T m τ' R hK v hv).2
  have hramp : ContinuousOn (T.pl.ramp m) (Icc (T.pl.tIn m) τ') := by
    have h : Continuous fun v ↦ Pr.wb (T.pl.N (m - 1) * (v - T.pl.tIn m)) :=
      Pr.hw.smooth.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))
    exact h.continuousOn
  have hΘ : ContinuousOn (T.pl.Theta m) (Icc (T.pl.tIn m) τ') := by
    have h : ContinuousOn (fun v ↦
        Tower.TowerData.sgnAmp * (T.pl.ramp m v * (T.pl.P m).thetaSeed * T.pl.growth m v))
        (Icc (T.pl.tIn m) τ') := continuousOn_const.mul ((hramp.mul continuousOn_const).mul hg)
    refine h.congr fun v _ ↦ ?_
    unfold Tower.TowerData.Theta; rw [ite_eq_right hm0]
  have hΩ : ContinuousOn (T.pl.Omega m) (Icc (T.pl.tIn m) τ') := by
    have h : ContinuousOn (fun v ↦
        Tower.TowerData.sgnAmp * (T.pl.nu m *
          (T.pl.ramp m v * (T.pl.P m).thetaSeed * T.pl.whatD m v)))
        (Icc (T.pl.tIn m) τ') :=
          continuousOn_const.mul (continuousOn_const.mul ((hramp.mul continuousOn_const).mul hW))
    refine h.congr fun v _ ↦ ?_
    unfold Tower.TowerData.Omega; rw [ite_eq_right hm0]
  exact ⟨hΘ, hΩ, hac, hbc⟩

/-- The kinematic propagator of layer `m` is the linear propagator of the node background velocity
gradients. -/
theorem K7_phi_isLinPropagator_ring (T : Tower.TowerData g κc Pr) (m : ℕ) (τ' : ℝ)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ')) (hK : T.IsKinOnRing m τ' R) :
    Layer.IsLinPropagator (fun u ↦ (T.nbg m u).D u) (Icc (T.pl.tIn m) τ') (T.pl.Phi m) := by
  refine ⟨fun s hs ↦ ?_, fun s hs t ht ↦ ?_⟩
  · rw [← hK.Phi_eq s hs s hs]; exact R.flow.init s hs
  · have h := R.flow.eqn s hs t ht
    simp only [hK.Phi_eq s hs t ht] at h
    rw [(K0c_nbg_clamp T m τ' t ht.2).1] at h
    exact h.congr_of_mem (fun y hy ↦ (hK.Phi_eq s hs y hy).symm) ht

/-- The steering velocity has gradient `ψ' J` at the centre. -/
private theorem K8_parent_isDualTransported_ring_aux_uSt (T : Tower.TowerData g κc Pr) (u : ℝ) :
    DifferentiableAt ℝ (T.pl.uSt u) 0 ∧ fderiv ℝ (T.pl.uSt u) 0 = (deriv T.pl.ψ u) • Tower.Jop := by
  have hev : T.pl.uSt u =ᶠ[nhds 0] ⇑((deriv T.pl.ψ u) • Tower.Jop) := by
    filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
    rw [smul_apply, Tower.TowerData.uSt,
      TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
  exact ⟨((deriv T.pl.ψ u) • Tower.Jop).differentiableAt.congr_of_eventuallyEq hev,
    TowerEstimates.TowerData.steering_site_gradient T.pl u⟩

/-- The velocity gradient of node background `m` is that of background `m - 1` plus the gradient of
layer `m - 1` at the centre, up to `S_d ‖x_m - x_{m-1}‖ + S_u ‖x_m - x_c‖`. -/
private theorem K8_parent_isDualTransported_ring_aux_split (T : Tower.TowerData g κc Pr) (m : ℕ)
    (hm : 1 ≤ m) (u Sd Su : ℝ)
    (hu : T.pl.tIn m ≤ u) (hu' : T.pl.tIn (m - 1) ≤ u)
    (hC2 : ∀ x ∈ segment ℝ (T.nodeRel (m - 1) u) (T.nodeRel m u),
      DifferentiableAt ℝ (T.Vlt (m - 1) u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt (m - 1) u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.Vlt (m - 1) u)) x‖ ≤ Sd)
    (hC2u : ∀ x ∈ segment ℝ (0 : R2) (T.nodeRel m u),
      DifferentiableAt ℝ (T.pl.uL (m - 1) u) x ∧
      DifferentiableAt ℝ (fderiv ℝ (T.pl.uL (m - 1) u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.pl.uL (m - 1) u)) x‖ ≤ Su) :
    ∃ E : R2 →L[ℝ] R2,
      (T.nbg m u).D u = (T.nbg (m - 1) u).D u + fderiv ℝ (T.pl.uL (m - 1) u) 0 + E ∧
      ‖E‖ ≤ Sd * ‖T.sepVec (m - 1) u‖ + Su * ‖T.nodeRel m u‖ := by
  set p := T.nodeRel m u with hp
  set q := T.nodeRel (m - 1) u with hq
  have hps : p ∈ segment ℝ q p := right_mem_segment _ _ _
  have hqs : q ∈ segment ℝ q p := left_mem_segment _ _ _
  have hp0 : p ∈ segment ℝ (0 : R2) p := right_mem_segment _ _ _
  have h00 : (0 : R2) ∈ segment ℝ (0 : R2) p := left_mem_segment _ _ _
  have hDm : (T.nbg m u).D u = fderiv ℝ (T.Vlt m u) p := by
    have h1 : (T.nbg m u).D u =
        fderiv ℝ (fun x ↦ T.Vlt m u (p + x) - derivWithin (T.node m) (Icc (T.pl.tIn m) u) u) 0 := by
      simp only [Tower.TowerData.nbg, Layer.Background.D, min_self, max_eq_left hu, hp]
    rw [h1, fderiv_sub_const, fderiv_comp_add_left, add_zero]
  have hDm1 : (T.nbg (m - 1) u).D u = fderiv ℝ (T.Vlt (m - 1) u) q := by
    have h1 : (T.nbg (m - 1) u).D u =
        fderiv ℝ (fun x ↦ T.Vlt (m - 1) u (q + x) -
          derivWithin (T.node (m - 1)) (Icc (T.pl.tIn (m - 1)) u) u) 0 := by
      simp only [Tower.TowerData.nbg, Layer.Background.D, min_self, max_eq_left hu', hq]
    rw [h1, fderiv_sub_const, fderiv_comp_add_left, add_zero]
  have hVt : T.Vlt m u = fun x ↦ T.Vlt (m - 1) u x + T.pl.uL (m - 1) u x := by
    funext x
    simp only [Tower.TowerData.Vlt]
    rw [show Finset.range m = Finset.range (m - 1 + 1) by rw [Nat.sub_add_cancel hm],
        Finset.sum_range_succ]
    abel
  have hdV : DifferentiableAt ℝ (T.Vlt (m - 1) u) p := (hC2 p hps).1
  have hdu : DifferentiableAt ℝ (T.pl.uL (m - 1) u) p := (hC2u p hp0).1
  have hsum : fderiv ℝ (T.Vlt m u) p = fderiv ℝ (T.Vlt (m - 1) u) p +
      fderiv ℝ (T.pl.uL (m - 1) u) p := by
    rw [hVt]; exact fderiv_fun_add hdV hdu
  refine ⟨(fderiv ℝ (T.Vlt (m - 1) u) p - fderiv ℝ (T.Vlt (m - 1) u) q) +
      (fderiv ℝ (T.pl.uL (m - 1) u) p - fderiv ℝ (T.pl.uL (m - 1) u) 0), ?_, ?_⟩
  · rw [hDm, hDm1, hsum]; abel
  · have h1 := (convex_segment q p).norm_image_sub_le_of_norm_fderiv_le
        (f := fderiv ℝ (T.Vlt (m - 1) u))
      (fun x hx ↦ (hC2 x hx).2.1) (fun x hx ↦ (hC2 x hx).2.2) hqs hps
    have h2 := (convex_segment (0 : R2) p).norm_image_sub_le_of_norm_fderiv_le
        (f := fderiv ℝ (T.pl.uL (m - 1) u))
      (fun x hx ↦ (hC2u x hx).2.1) (fun x hx ↦ (hC2u x hx).2.2) h00 hp0
    have hpq : p - q = T.sepVec (m - 1) u := by
      rw [hp, hq]; simp only [Tower.TowerData.nodeRel, Tower.TowerData.sepVec,
          Nat.sub_add_cancel hm]; abel
    rw [hpq] at h1
    rw [sub_zero] at h2
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- The parent wave vector `ξ_{m-1}` is dual transported by the gradients of its own node
background, and the gradient of background `m` splits as in
`K8_parent_isDualTransported_ring_aux_split`. For `m = 1` it is transported by `Dlt` minus the base
layer gradient. -/
theorem K8_parent_isDualTransported_ring {b : RingBaseParams g} (Cg : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr) (m : ℕ) (hm : 1 ≤ m)
    (τ' : ℝ) (hτ : T.pl.tIn m ≤ τ')
    (hwf : (T.nbg m τ').WellFormed) (hwf' : 2 ≤ m → (T.nbg (m - 1) τ').WellFormed)
    (hmono : 2 ≤ m → T.pl.tIn (m - 1) ≤ T.pl.tIn m)
    (hkin' : 2 ≤ m → ∃ R' : Layer.NodeRecipeKin κc (T.pl.P (m - 1)).M (T.nbg (m - 1) τ'),
      T.IsKinOnRing (m - 1) τ' R')
    (hbase : m = 1 → T.BaseOKRing Cg b ∧ ∀ u ∈ Icc (T.pl.tIn m) τ',
      HasDerivWithinAt T.pl.ψ (deriv T.pl.ψ u) (Icc (T.pl.tIn m) τ') u)
    (hdiffAll : ∀ u ∈ Icc (T.pl.tIn m) τ', ∀ i < m, DifferentiableAt ℝ (T.pl.uL i u) 0)
    (steerJet : ∀ u ∈ Icc (T.pl.tIn m) τ', HasFDerivAt (T.vStS u) ((deriv T.pl.ψ u) • Tower.Jop) 0)
    (Sd Su : ℝ)
    (hC2 : 2 ≤ m → ∀ u ∈ Icc (T.pl.tIn m) τ', ∀ x ∈ segment ℝ (T.nodeRel (m - 1) u) (T.nodeRel m u),
      DifferentiableAt ℝ (T.Vlt (m - 1) u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T.Vlt (m - 1) u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.Vlt (m - 1) u)) x‖ ≤ Sd)
    (hC2u : ∀ u ∈ Icc (T.pl.tIn m) τ', ∀ x ∈ segment ℝ (0 : R2) (T.nodeRel m u),
      DifferentiableAt ℝ (T.pl.uL (m - 1) u) x ∧
      DifferentiableAt ℝ (fderiv ℝ (T.pl.uL (m - 1) u)) x ∧
      ‖fderiv ℝ (fderiv ℝ (T.pl.uL (m - 1) u)) x‖ ≤ Su) :
    (2 ≤ m → Tower.IsDualTransported (fun u ↦ (T.nbg (m - 1) u).D u) (Icc (T.pl.tIn m) τ')
      (T.pl.xi (m - 1)) ∧
      ∀ u ∈ Icc (T.pl.tIn m) τ', ∃ E : R2 →L[ℝ] R2,
        (T.nbg m u).D u = (T.nbg (m - 1) u).D u + fderiv ℝ (T.pl.uL (m - 1) u) 0 + E ∧
        ‖E‖ ≤ Sd * ‖T.sepVec (m - 1) u‖ + Su * ‖T.nodeRel m u‖) ∧
    (m = 1 → Tower.IsDualTransported (fun u ↦ T.pl.Dlt m u - fderiv ℝ (T.pl.uL (m - 1) u) 0)
      (Icc (T.pl.tIn m) τ') (T.pl.xi (m - 1))) := by
  refine ⟨fun h2 ↦ ⟨?_, fun u hu ↦ ?_⟩, fun h1 ↦ ?_⟩
  · obtain ⟨R', hK'⟩ := hkin' h2
    have hsub : Icc (T.pl.tIn m) τ' ⊆ Icc (T.pl.tIn (m - 1)) τ' := Icc_subset_Icc (hmono h2) le_rfl
    obtain ⟨-, htr, -⟩ := K1_xiN_transport_ring T (m - 1) τ' R' hK' (hwf' h2)
    intro u hu
    exact (htr u (hsub hu)).mono hsub
  · exact K8_parent_isDualTransported_ring_aux_split T m hm u Sd Su hu.1 ((hmono h2).trans hu.1)
        (hC2 h2 u hu) (hC2u u hu)
  · subst h1
    intro u hu
    obtain ⟨-, hψd⟩ := hbase rfl
    obtain ⟨hst, hfst⟩ := K8_parent_isDualTransported_ring_aux_uSt T u
    have hD : T.pl.Dlt 1 u - fderiv ℝ (T.pl.uL (1 - 1) u) 0 = deriv T.pl.ψ u • Tower.Jop := by
      have h0 : T.pl.Dlt 1 u = fderiv ℝ (T.pl.Ult 1 u) 0 := by
        have h : T.pl.Dlt 1 u = fderiv ℝ (fun x ↦ T.pl.Ult 1 (min u u) x) 0 := rfl
        rw [h, min_self]
      have hsplit : T.pl.Ult 1 u = fun x ↦ T.pl.uSt u x + T.pl.uL 0 u x := by
        funext x; simp [Tower.TowerData.Ult]
      rw [h0, hsplit, fderiv_fun_add hst (hdiffAll u hu 0 (by omega)), hfst]
      simp
    obtain ⟨hder, hadj, -⟩ := TowerEstimates.TowerData.xiN_base_hasDeriv T.pl (hψd u hu)
    have h := hder.const_smul (T.pl.N 0)
    have hfun : (T.pl.N 0 • T.pl.xiN 0) = T.pl.xi 0 := by funext y; rfl
    rw [hfun] at h
    change HasDerivWithinAt (T.pl.xi (1 - 1))
      (-(ContinuousLinearMap.adjoint (T.pl.Dlt 1 u - fderiv ℝ (T.pl.uL (1 - 1) u) 0))
        (T.pl.xi (1 - 1) u))
      (Icc (T.pl.tIn 1) τ') u
    rw [hD]
    refine h.congr_deriv ?_
    rw [hadj, smul_neg, ← map_smul]
    rfl

/-- From the ring jet bounds, the velocity gradient of layer `i` at the centre is the unscaled shear
`Ω ξ̂^⊥⟨ξ̂, ·⟩` up to `eps_i σ_i + (e^(10⁻⁷) - 1) |Ω|`. -/
private theorem K13b_site_coefficients_perturbed_ring_s_asm_6_aux_velb {g : RingGeom} {κc : ℝ}
    {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (eps : ℕ → ℝ) (i : ℕ) (t' : ℝ)
    (h : SiteJetBoundsRing T eps i t') :
    ‖fderiv ℝ (T.pl.uL i t') 0 -
      (T.pl.Omega i t') • ContinuousLinearMap.smulRight
        (innerSL ℝ (‖T.pl.xi i t'‖⁻¹ • T.pl.xi i t'))
        (Layer.perp (‖T.pl.xi i t'‖⁻¹ • T.pl.xi i t'))‖ ≤
      eps i * T.pl.sigmaFlat i + (Real.exp 1e-7 - 1) * |T.pl.Omega i t'| := by
  obtain ⟨hc1, hc2⟩ := h.conj
  have hv := h.vel
  set c := T.conjFactor i t'
  set v := ‖T.pl.xi i t'‖⁻¹ • T.pl.xi i t' with hvdef
  set P := ContinuousLinearMap.smulRight (innerSL ℝ v) (Layer.perp v) with hP
  have hvn : ‖v‖ ≤ 1 := by
    rw [hvdef, norm_smul, norm_inv, norm_norm]
    by_cases h0 : ‖T.pl.xi i t'‖ = 0
    · rw [h0]; simp
    · rw [inv_mul_cancel₀ h0]
  have hPn : ‖P‖ ≤ 1 := by
    rw [hP, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm,
        Tower.frame2D_facts_aux_norm_perp]
    nlinarith [norm_nonneg v]
  have hcm : |c - 1| ≤ Real.exp 1e-7 - 1 := by
    have hprod : Real.exp (-1e-7) * Real.exp 1e-7 = 1 := by rw [← Real.exp_add]; norm_num
    have hge : (1 : ℝ) ≤ Real.exp 1e-7 := Real.one_le_exp (by norm_num)
    have hlow : 2 - Real.exp 1e-7 ≤ Real.exp (-1e-7) := by
      nlinarith [Real.exp_pos (-1e-7), Real.exp_pos (1e-7 : ℝ)]
    rw [abs_le]; constructor <;> linarith
  have hsplit : fderiv ℝ (T.pl.uL i t') 0 - T.pl.Omega i t' • P =
      (fderiv ℝ (T.pl.uL i t') 0 - (c * T.pl.Omega i t') • P) +
        ((c - 1) * T.pl.Omega i t') • P := by
    rw [sub_mul, one_mul, sub_smul]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add hv ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  calc |c - 1| * |T.pl.Omega i t'| * ‖P‖ ≤ |c - 1| * |T.pl.Omega i t'| * 1 :=
        mul_le_mul_of_nonneg_left hPn (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ (Real.exp 1e-7 - 1) * |T.pl.Omega i t'| := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_right hcm (abs_nonneg _)

/-- With ring jet bounds for the layers `i' < i`, the planar site gradients `Dlt` and `Glt` differ
from the model values `DM`, `GM` by sums of the jet errors and the conjugation errors
`(e^(10⁻⁷) - 1)|Ω|`. -/
theorem K13b_site_coefficients_perturbed_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (eps : ℕ → ℝ) (i : ℕ) (t' : ℝ)
    (h : ∀ i' < i, SiteJetBoundsRing T eps i' t') :
    ‖T.pl.Dlt i t' - TowerEstimates.TowerData.DM T.pl i t'‖ ≤
        ∑ i' ∈ Finset.range i, (eps i' * T.pl.sigmaFlat i' +
          (Real.exp 1e-7 - 1) * |T.pl.Omega i' t'|) ∧
      ‖T.pl.Glt i t' - TowerEstimates.TowerData.GM T.pl i t'‖ ≤ ∑ i' ∈ Finset.range i,
        eps i' * T.pl.Agrad i' t' := by
  have hmem : ∀ i' ∈ Finset.range i, i' < i := fun i' hi' ↦ Finset.mem_range.mp hi'
  have hev : T.pl.uSt t' =ᶠ[nhds 0] ⇑((deriv T.pl.ψ t') • Tower.Jop) := by
    filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
    rw [smul_apply, Tower.TowerData.uSt,
      TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
  have hdSt : DifferentiableAt ℝ (T.pl.uSt t') 0 :=
    ((deriv T.pl.ψ t') • Tower.Jop).differentiableAt.congr_of_eventuallyEq hev
  have hfSt : fderiv ℝ (T.pl.uSt t') 0 = (deriv T.pl.ψ t') • Tower.Jop :=
    TowerEstimates.TowerData.steering_site_gradient T.pl t'
  have hdu : ∀ i' ∈ Finset.range i, DifferentiableAt ℝ (T.pl.uL i' t') 0 :=
    fun i' hi' ↦ (h i' (hmem i' hi')).diffu
  have hdθ : ∀ i' ∈ Finset.range i, DifferentiableAt ℝ (T.pl.θL i' t') 0 :=
    fun i' hi' ↦ (h i' (hmem i' hi')).diffθ
  constructor
  · have hU : (T.pl.bg i t').U t' = fun x ↦ T.pl.uSt t' x + ∑ i' ∈ Finset.range i,
        T.pl.uL i' t' x := by
      funext x; simp [Tower.TowerData.bg, Tower.TowerData.Ult]
    have hD : T.pl.Dlt i t' = fderiv ℝ (T.pl.uSt t') 0 + ∑ i' ∈ Finset.range i,
        fderiv ℝ (T.pl.uL i' t') 0 := by
      rw [Tower.TowerData.Dlt, Layer.Background.D, hU,
          fderiv_fun_add hdSt (DifferentiableAt.fun_sum hdu),
        fderiv_fun_sum hdu]
    rw [hD, hfSt, TowerEstimates.TowerData.DM, Tower.classMGradient]
    simp only [TowerEstimates.TowerData.OmegaS]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' hi' ↦ ?_)
    have := K13b_site_coefficients_perturbed_ring_s_asm_6_aux_velb T eps i' t' (h i' (hmem i' hi'))
    simpa [Tower.unitVec, one_div] using this
  · have hTh : (T.pl.bg i t').Th t' = fun x ↦ ∑ i' ∈ Finset.range i, T.pl.θL i' t' x := by
      funext x; simp [Tower.TowerData.bg, Tower.TowerData.Thlt]
    have hpd : ∀ j : Fin 2, pd j ((T.pl.bg i t').Th t') 0 = ∑ i' ∈ Finset.range i,
        pd j (T.pl.θL i' t') 0 := by
      intro j
      simp only [pd, hTh]
      rw [fderiv_fun_sum hdθ, sum_apply]
    have hG : T.pl.Glt i t' =
        ∑ i' ∈ Finset.range i, ((pd 0 (T.pl.θL i' t') 0) • e 0 +
          (pd 1 (T.pl.θL i' t') 0) • e 1) := by
      rw [Tower.TowerData.Glt, Layer.Background.G, hpd 0, hpd 1, Finset.sum_smul, Finset.sum_smul,
        ← Finset.sum_add_distrib]
    rw [hG, TowerEstimates.TowerData.GM]
    simp only [TowerEstimates.TowerData.ThetaS]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' hi' ↦ ?_)
    exact (h i' (hmem i' hi')).theta

/-- Site errors of the ring tower: `‖Dlt - DM‖ ≤ 1.84 eps σ_{i-1} + (e^(10⁻⁷) - 1) ∑|Ω|` and
`‖Glt - GM‖ ≤ 1.84 eps Λ`, with `eps = epsUpTo eps i`. -/
theorem K13_siteErr_le_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (eps : ℕ → ℝ) (i : ℕ) (t' Λ : ℝ)
    (h : ∀ i' < i, SiteJetBoundsRing T eps i' t') (heps : ∀ i' < i, 0 ≤ eps i')
    (hσ : ∀ i' < i, T.pl.sigmaFlat i' ≤ T.pl.sigmaFlat (i - 1))
    (hA : ∀ i' < i, T.pl.Agrad i' t' ≤ Λ) :
    ‖T.pl.Dlt i t' - TowerEstimates.TowerData.DM T.pl i t'‖ ≤
      1.84 * TowerEstimates.epsUpTo eps i * T.pl.sigmaFlat (i - 1) +
        (Real.exp 1e-7 - 1) * ∑ i' ∈ Finset.range i, |T.pl.Omega i' t'| ∧
      ‖T.pl.Glt i t' - TowerEstimates.TowerData.GM T.pl i t'‖ ≤
        1.84 * TowerEstimates.epsUpTo eps i * Λ := by
  obtain ⟨hD, hG⟩ := K13b_site_coefficients_perturbed_ring T eps i t' h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hD
  have hsum : ∑ i' ∈ Finset.range i, eps i' = 1.84 * TowerEstimates.epsUpTo eps i := by
    unfold TowerEstimates.epsUpTo
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp
  have hmem : ∀ i' ∈ Finset.range i, i' < i := fun i' h ↦ Finset.mem_range.1 h
  constructor
  · refine hD.trans (add_le_add ?_ le_rfl)
    calc ∑ i' ∈ Finset.range i, eps i' * T.pl.sigmaFlat i'
        ≤ ∑ i' ∈ Finset.range i, eps i' * T.pl.sigmaFlat (i - 1) :=
          Finset.sum_le_sum fun i' hi' ↦
            mul_le_mul_of_nonneg_left (hσ i' (hmem i' hi')) (heps i' (hmem i' hi'))
      _ = 1.84 * TowerEstimates.epsUpTo eps i * T.pl.sigmaFlat (i - 1) := by
        rw [← Finset.sum_mul, hsum]
  · refine hG.trans ?_
    calc ∑ i' ∈ Finset.range i, eps i' * T.pl.Agrad i' t'
        ≤ ∑ i' ∈ Finset.range i, eps i' * Λ :=
          Finset.sum_le_sum fun i' hi' ↦
            mul_le_mul_of_nonneg_left (hA i' (hmem i' hi')) (heps i' (hmem i' hi'))
      _ = 1.84 * TowerEstimates.epsUpTo eps i * Λ := by rw [← Finset.sum_mul, hsum]

end KLayer

/-- The reduced equations of layer `m` hold exactly after its ramp: `Θ' = (σ a_c / ν) Ω` and
`Ω' = ν σ b_c Θ` on `(t_in + N_{m-1}⁻¹, τ')`, for a recipe with the tower kinematics and a node born
at the centre. -/
theorem reduced_exact_ring {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr)
    (m : ℕ) (hm : 1 ≤ m)
    (hκ : 0 < κc) (hA4 : 0 < T.pl.Aflat4 m) (τ' : ℝ)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ')) (hK : T.IsKinOnRing m τ' R)
    (hμ : ContinuousOn (T.nbg m τ').mu (Icc (T.pl.tIn m) τ'))
    (hN : 0 < T.pl.N (m - 1)) (hxi : ∀ t' ∈ Icc (T.pl.tIn m) τ', T.pl.xi m t' ≠ 0)
    (hcore : ∀ t' ∈ Icc (T.pl.tIn m) τ', HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.node m t'))
    (hnode : T.node m (T.pl.tIn m) = T.xc (T.pl.tIn m)) :
    ∀ t' ∈ Ioo (T.pl.tIn m + (T.pl.N (m - 1))⁻¹) τ',
      HasDerivAt (T.pl.Theta m)
        ((T.nbg m τ').sigma κc * R.ac t' / (T.nbg m τ').nu κc (T.pl.N m) * T.pl.Omega m t') t' ∧
      HasDerivAt (T.pl.Omega m)
        ((T.nbg m τ').nu κc (T.pl.N m) * (T.nbg m τ').sigma κc * R.bc t' * T.pl.Theta m t') t' := by
  intro t' ht'
  obtain ⟨ht1, ht2⟩ := ht'
  have hm0 : m ≠ 0 := by omega
  have hNinv : 0 < (T.pl.N (m - 1))⁻¹ := inv_pos.2 hN
  have hst : T.pl.tIn m < t' := by linarith
  have hsτ : T.pl.tIn m ≤ τ' := by linarith
  have ht'J : t' ∈ Icc (T.pl.tIn m) τ' := ⟨hst.le, ht2.le⟩
  have hsJ : T.pl.tIn m ∈ Icc (T.pl.tIn m) τ' := ⟨le_rfl, hsτ⟩
  have hJ : Icc (T.pl.tIn m) τ' ∈ nhds t' := Icc_mem_nhds hst ht2
  have hkey : ∀ j : Fin 2, pd j (T.GamFlat m (T.pl.tIn m)) 0 =
      pd j (T.pl.Thlt m (T.pl.tIn m)) 0 := by
    intro j
    have h0 : (fun x : R2 ↦ T.xc (T.pl.tIn m) + x) 0 = T.xc (T.pl.tIn m) := by simp
    have hg : HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) ((fun x : R2 ↦ T.xc (T.pl.tIn m) + x) 0) := by
      rw [h0, ← hnode]; exact hcore _ hsJ
    have hf : HasFDerivAt (fun x : R2 ↦ T.GamBar (T.xc (T.pl.tIn m) + x)) (0 : R2 →L[ℝ] ℝ) 0 := by
      have h := hg.comp (0 : R2) ((hasFDerivAt_id (0 : R2)).const_add (T.xc (T.pl.tIn m)))
      simpa [Function.comp_def] using h
    have hsum : T.GamFlat m (T.pl.tIn m)
        = (fun x : R2 ↦ T.GamBar (T.xc (T.pl.tIn m) + x)) + T.pl.Thlt m (T.pl.tIn m) := by rfl
    have hfd : fderiv ℝ (T.GamFlat m (T.pl.tIn m)) 0 = fderiv ℝ (T.pl.Thlt m (T.pl.tIn m)) 0 := by
      rw [hsum]
      by_cases hS : DifferentiableAt ℝ (T.pl.Thlt m (T.pl.tIn m)) 0
      · rw [fderiv_add hf.differentiableAt hS, hf.fderiv, zero_add]
      · have hnd : ¬ DifferentiableAt ℝ
            ((fun x : R2 ↦ T.GamBar (T.xc (T.pl.tIn m) + x)) + T.pl.Thlt m (T.pl.tIn m)) 0 := by
          intro h
          apply hS
          have h2 := h.sub hf.differentiableAt
          rwa [add_sub_cancel_left] at h2
        rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hS]
    simp only [pd, hfd]
  have hnr : T.nodeRel m (T.pl.tIn m) = 0 := by
    unfold TowerData.nodeRel; rw [hnode, sub_self]
  have hAeq : (T.nbg m τ').Aflat = T.pl.Aflat4 m := by
    simp only [Layer.Background.Aflat, Layer.Background.G, Tower.TowerData.Aflat4,
        Tower.TowerData.Glt,
        Tower.TowerData.bg,
      TowerData.nbg, min_self, min_eq_left hsτ, max_self, hnr, zero_add, hkey]
  have hramp : ∀ᶠ τ in nhds t', T.pl.ramp m τ = 1 := by
    filter_upwards [Ioi_mem_nhds ht1] with τ hτ
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    have h1 : (T.pl.N (m - 1))⁻¹ < τ - T.pl.tIn m := by grind
    have h2 := mul_lt_mul_of_pos_left h1 hN
    rw [mul_inv_cancel₀ hN.ne'] at h2
    exact h2.le
  have hprop := (Layer.Rtil_prop R hμ).eqn (T.pl.tIn m) hsJ t' ht'J
  have hRT : HasDerivWithinAt (fun τ ↦ T.pl.Rhat m τ (T.pl.tIn m))
      (((T.nbg m τ').sigma κc • Layer.ampGen (R.ac t') (R.bc t')).comp (R.Rtil t' (T.pl.tIn m)))
      (Icc (T.pl.tIn m) τ') t' :=
    hprop.congr_of_mem (fun τ hτ ↦ (hK.Rtil_eq (T.pl.tIn m) hsJ τ hτ).symm) ht'J
  have hRY : T.pl.Rhat m t' (T.pl.tIn m) = R.Rtil t' (T.pl.tIn m) := (hK.Rtil_eq _ hsJ _ ht'J).symm
  have hvec : HasDerivWithinAt (fun τ ↦ T.pl.Rhat m τ (T.pl.tIn m) (e 0))
      ((((T.nbg m τ').sigma κc • Layer.ampGen (R.ac t') (R.bc t')).comp
        (R.Rtil t' (T.pl.tIn m))) (e 0))
      (Icc (T.pl.tIn m) τ') t' := by
    simpa using hRT.clm_apply (hasDerivWithinAt_const t' (Icc (T.pl.tIn m) τ') (e 0))
  have hamp : ∀ (a b : ℝ) (Y : R2), Layer.ampGen a b Y 0 = a * Y 1 ∧
      Layer.ampGen a b Y 1 = b * Y 0 := by
    intro a b Y
    constructor <;> simp [Layer.ampGen, e] <;> ring
  have hgrowth : HasDerivWithinAt (T.pl.growth m)
      ((T.nbg m τ').sigma κc * (R.ac t' * T.pl.whatD m t')) (Icc (T.pl.tIn m) τ') t' := by
    have hg := Tower.hasDerivWithinAt_apply_coord hvec 0
    have hfun : T.pl.growth m = fun τ ↦ T.pl.Rhat m τ (T.pl.tIn m) (e 0) 0 := rfl
    rw [hfun]
    refine hg.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
      (hamp _ _ _).1, ← hRY]
    rfl
  have hwhat : HasDerivWithinAt (T.pl.whatD m)
      ((T.nbg m τ').sigma κc * (R.bc t' * T.pl.growth m t')) (Icc (T.pl.tIn m) τ') t' := by
    have hg := Tower.hasDerivWithinAt_apply_coord hvec 1
    have hfun : T.pl.whatD m = fun τ ↦ T.pl.Rhat m τ (T.pl.tIn m) (e 0) 1 := rfl
    rw [hfun]
    refine hg.congr_deriv ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, PiLp.smul_apply, smul_eq_mul,
      (hamp _ _ _).2, ← hRY]
    rfl
  have hTheta_ev : T.pl.Theta m =ᶠ[nhds t'] fun τ ↦
      Tower.TowerData.sgnAmp * (1 * (T.pl.P m).thetaSeed * T.pl.growth m τ) := by
    filter_upwards [hramp] with τ hτ
    rw [Tower.TowerData.Theta, ite_eq_right hm0, hτ]
  have hOmega_ev : T.pl.Omega m =ᶠ[nhds t']
      fun τ ↦ Tower.TowerData.sgnAmp *
        (T.pl.nu m * (1 * (T.pl.P m).thetaSeed * T.pl.whatD m τ)) := by
    filter_upwards [hramp] with τ hτ
    rw [Tower.TowerData.Omega, ite_eq_right hm0, hτ]
  have hThAt : HasDerivAt (T.pl.Theta m)
      (Tower.TowerData.sgnAmp * (1 * (T.pl.P m).thetaSeed *
        ((T.nbg m τ').sigma κc * (R.ac t' * T.pl.whatD m t')))) t' :=
    (((hgrowth.hasDerivAt hJ).const_mul (1 * (T.pl.P m).thetaSeed)).const_mul
      Tower.TowerData.sgnAmp).congr_of_eventuallyEq
      hTheta_ev
  have hOmAt : HasDerivAt (T.pl.Omega m)
      (Tower.TowerData.sgnAmp * (T.pl.nu m * (1 * (T.pl.P m).thetaSeed *
        ((T.nbg m τ').sigma κc * (R.bc t' * T.pl.growth m t'))))) t' :=
    ((((hwhat.hasDerivAt hJ).const_mul (1 * (T.pl.P m).thetaSeed)).const_mul (T.pl.nu m)).const_mul
      Tower.TowerData.sgnAmp).congr_of_eventuallyEq hOmega_ev
  have hΘt : T.pl.Theta m t' =
      Tower.TowerData.sgnAmp * (1 * (T.pl.P m).thetaSeed * T.pl.growth m t') :=
        hTheta_ev.self_of_nhds
  have hΩt : T.pl.Omega m t' =
      Tower.TowerData.sgnAmp * (T.pl.nu m * (1 * (T.pl.P m).thetaSeed * T.pl.whatD m t')) :=
    hOmega_ev.self_of_nhds
  have hν : (T.nbg m τ').nu κc (T.pl.N m) = T.pl.nu m := by
    change T.pl.N m * Real.sqrt (κc / (T.nbg m τ').Aflat) =
        T.pl.N m * Real.sqrt (κc / T.pl.Aflat4 m)
    rw [hAeq]
  have hν0 : T.pl.nu m ≠ 0 := by
    change T.pl.N m * Real.sqrt (κc / T.pl.Aflat4 m) ≠ 0
    have hNm : T.pl.N m ≠ 0 := by
      intro h; apply hxi t' ht'J
      change T.pl.N m • T.pl.xiN m t' = 0
      rw [h, zero_smul]
    exact mul_ne_zero hNm (Real.sqrt_ne_zero'.2 (div_pos hκ hA4))
  refine ⟨hThAt.congr_deriv ?_, hOmAt.congr_deriv ?_⟩
  · rw [hΩt, hν]
    field_simp
  · rw [hΘt, hν]
    ring

/-- The site coefficients of a dressed recipe: `|∫μ| ≤ 10⁻⁷`, and the coefficients `σ a_c/ν` and
`ν σ b_c` are the planar `pCoef` and `qCoef` times `(1 + ε)` with `|ε| ≤ ε_ring`, and times
`e^(±∫μ)`. -/
theorem dressed_site_coefficients {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (m : ℕ) (τ' εring : ℝ)
    (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m τ')) (hd : Layer.DressHyp R εring)
    (hκ : 0 < κc) (hA : 0 < (T.nbg m τ').Aflat) (hN : 0 < T.pl.N m) :
    ∀ t' ∈ Icc (T.pl.tIn m) τ', R.xiN t' ≠ 0 →
      |(T.nbg m τ').imu t'| ≤ (1e-7 : ℝ) ∧
      ∃ εa εb : ℝ, |εa| ≤ εring ∧ |εb| ≤ εring ∧
        (T.nbg m τ').sigma κc * R.ac t' / (T.nbg m τ').nu κc (T.pl.N m) =
          Layer.pCoef 1 (R.xi (T.pl.N m) t') ((T.nbg m τ').G t') * (1 + εa) *
            Real.exp ((T.nbg m τ').imu t') ∧
        (T.nbg m τ').nu κc (T.pl.N m) * (T.nbg m τ').sigma κc * R.bc t' =
          Layer.qCoef κc 1 (R.xi (T.pl.N m) t') * (1 + εb) * Real.exp (-(T.nbg m τ').imu t') := by
  intro t' ht' hξ
  have hle : T.pl.tIn m ≤ t' := ht'.1
  have hτ : t' ≤ τ' := ht'.2
  have hI : IntervalIntegrable (fun t ↦ |(T.nbg m τ').mu t|) volume (T.pl.tIn m) τ' := hd.mu_int.abs
  have himu : |(T.nbg m τ').imu t'| ≤ 1e-7 := by
    have h1 : |(T.nbg m τ').imu t'| ≤ ∫ s in (T.pl.tIn m)..t', |(T.nbg m τ').mu s| :=
      intervalIntegral.abs_integral_le_integral_abs hle
    have h2 : (∫ s in (T.pl.tIn m)..t', |(T.nbg m τ').mu s|) ≤ ∫ s in (T.pl.tIn m)..τ',
        |(T.nbg m τ').mu s| :=
      intervalIntegral.integral_mono_interval le_rfl hle hτ
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hI
    have h3 : (∫ s in (T.pl.tIn m)..τ', |(T.nbg m τ').mu s|) ≤ 1e-7 := hd.mu_small
    linarith
  refine ⟨himu, ?_⟩
  obtain ⟨εa, hεa, ha⟩ := hd.dress_a t' ht'
  obtain ⟨εb, hεb, hb⟩ := hd.dress_b t' ht'
  have hchk := Layer.amp_check R hκ hA (T.pl.N m) hN 1 le_rfl t' hξ
  simp only [Nat.cast_one, mul_one] at hchk
  have hν : (T.nbg m τ').nu κc (T.pl.N m) ≠ 0 := by
    unfold Layer.Background.nu
    exact mul_ne_zero hN.ne' (Real.sqrt_ne_zero'.2 (div_pos hκ hA))
  refine ⟨εa, εb, hεa, hεb, ?_, ?_⟩
  · have hac : R.ac t' = R.a0 t' * (1 + εa) * Real.exp ((T.nbg m τ').imu t') := by
      unfold Layer.NodeRecipeKin.ac
      have : R.ad t' = R.a t' := rfl
      rw [this, ha]
    rw [hac]
    have h1 : (T.nbg m τ').sigma κc * (R.a0 t' * (1 + εa) * Real.exp ((T.nbg m τ').imu t'))
        / (T.nbg m τ').nu κc (T.pl.N m)
        = Layer.pCoef 1 (R.xi (T.pl.N m) t') ((T.nbg m τ').G t') * (T.nbg m τ').nu κc (T.pl.N m)
          * (1 + εa) * Real.exp ((T.nbg m τ').imu t') / (T.nbg m τ').nu κc (T.pl.N m) := by grind
    rw [h1]
    field_simp
  · have hbc : R.bc t' = R.b0 t' * (1 + εb) * Real.exp (-(T.nbg m τ').imu t') := by
      unfold Layer.NodeRecipeKin.bc
      have : R.bd t' = R.b t' := rfl
      rw [this, hb]
    rw [hbc]
    have hq : Layer.qCoef κc 1 (R.xi (T.pl.N m) t')
        = (T.nbg m τ').sigma κc * R.b0 t' * (T.nbg m τ').nu κc (T.pl.N m) :=
          (div_eq_iff hν).1 hchk.2
    rw [hq]
    ring

/-- In a reduced ring state the flat amplitudes grow by at least `10¹⁰` per stage and the flat rates
increase. -/
theorem rInputsRing_of_run_aux_aflat {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : Tower.TowerData g κc Pr) (Cg : ℝ → ℝ)
    (k : ℕ) (hS : T.StateRed Cg k) :
    (∀ i j, i ≤ j → j ≤ k → T.pl.Aflat i * (1e10 : ℝ) ^ (j - i) ≤ T.pl.Aflat j) ∧
    (∀ i j, i ≤ j → j ≤ k → T.pl.sigmaFlat i ≤ T.pl.sigmaFlat j) := by
  obtain ⟨h1, h2, -⟩ := TowerEstimates.TowerData.aflat_chain T.pl k hS.toStateCore
  exact ⟨h1, h2⟩

/-- In a reduced ring state through stage `k` the flat rates up to stage `k` are at least `316`:
the first by the base bound `S7_base`, and the flat rates increase. -/
theorem TowerData.StateRed.sigmaFlat_ge_316 {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {T : Tower.TowerData g κc Pr} {Cg : ℝ → ℝ} {k : ℕ} (hS : T.StateRed Cg k) :
    ∀ m, m ≤ k → 316 ≤ T.pl.sigmaFlat m := by
  intro m hmk
  have hmono := (rInputsRing_of_run_aux_aflat T Cg k hS).2 0 m (Nat.zero_le _) hmk
  have h0 : 316 ≤ T.pl.sigmaFlat 0 := by
    unfold Tower.TowerData.sigmaFlat; rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0]
    have h5 := hS.S7_base
    rw [show (316 : ℝ) = Real.sqrt (316 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [h5])
  linarith

/-- In a reduced ring state through stage `k` the flat rates up to stage `k` are at least `1`. -/
theorem TowerData.StateRed.one_le_sigmaFlat {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    {T : Tower.TowerData g κc Pr} {Cg : ℝ → ℝ} {k : ℕ} (hS : T.StateRed Cg k) :
    ∀ m, m ≤ k → 1 ≤ T.pl.sigmaFlat m :=
  fun m hm ↦ le_trans (by norm_num) (hS.sigmaFlat_ge_316 m hm)

/-- In a ring state, a landed layer with `growth θ_seed ≤ 64 θ_park` has `ρ_n ≤ 364.8 N_n^β/ψ₀(n)`
and `ψ₀(n) > 0`. -/
theorem rInputsRing_of_run_aux_rho {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (pde : PDEIface g κc Pr)
    (T : Tower.TowerData g κc Pr) (Cg : ℝ → ℝ) (k : ℕ) (hS : T.State pde Cg k)
    (n : ℕ) (hn : 1 ≤ n)
    (hnk : n ≤ k) (hNe : Real.exp 1 ≤ T.pl.N n) (hg0 : 0 ≤ T.pl.growth n (T.pl.t n))
    (hup : T.pl.growth n (T.pl.t n) * (T.pl.P n).thetaSeed ≤ 64 * (T.pl.P n).thetaPark) :
    T.pl.rho n ≤ 364.8 * T.pl.N n ^ (T.pl.P n).β / T.pl.psi0 n ∧ 0 < T.pl.psi0 n := by
  have hSR := hS.1
  set p := T.pl.P n
  have hNeq : T.pl.N n = p.N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hψeq : T.pl.psi0 n = p.psi0 := rfl
  have hW3 := hSR.W3_stretch n hn hnk
  have hψpos : 0 < p.psi0 := by
    rw [← hψeq]
    by_contra h0
    push Not at h0
    have h1 := hW3.1
    nlinarith [norm_nonneg (T.pl.xiN n (T.pl.t n))]
  have hNpos : 0 < p.N := lt_of_lt_of_le (Real.exp_pos 1) (hNeq ▸ hNe)
  have hramp1 : T.pl.ramp n (T.pl.t n) = 1 := by
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    have hN : 0 < T.pl.N (n - 1) := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl _
    have h1 := hSR.ramp_end n hn hnk
    have h2 : (T.pl.N (n - 1))⁻¹ ≤ T.pl.t n - T.pl.tIn n := by linarith
    have := mul_le_mul_of_nonneg_left h2 hN.le
    rwa [mul_inv_cancel₀ hN.ne'] at this
  have hseed : 0 < p.thetaSeed := p.thetaSeed_pos
  have hpark : p.thetaPark = p.N ^ (p.β - 1) := by unfold Layer.LayerParams.thetaPark; congr 1; ring
  have hAflat : T.pl.Aflat n ≤ 64 * p.N ^ p.β * ‖T.pl.xiN n (T.pl.t n)‖ := by
    change T.pl.Agrad n (T.pl.t n) ≤ _
    unfold Tower.TowerData.Agrad Tower.TowerData.Theta Tower.TowerData.xi Tower.TowerData.sgnAmp
    rw [ite_eq_right (by omega), hramp1, one_mul, norm_smul, Real.norm_eq_abs,
        hNeq, abs_of_pos hNpos]
    have habs : |(-1 : ℝ) * (p.thetaSeed * T.pl.growth n (T.pl.t n))| ≤ 64 * p.N ^ (p.β - 1) := by
      grind
    have hx0 : 0 ≤ p.N * ‖T.pl.xiN n (T.pl.t n)‖ := by positivity
    calc |(-1 : ℝ) * (p.thetaSeed * T.pl.growth n (T.pl.t n))| * (p.N * ‖T.pl.xiN n (T.pl.t n)‖)
        ≤ 64 * p.N ^ (p.β - 1) * (p.N * ‖T.pl.xiN n (T.pl.t n)‖) :=
          mul_le_mul_of_nonneg_right habs hx0
      _ = 64 * (p.N ^ (p.β - 1) * p.N) * ‖T.pl.xiN n (T.pl.t n)‖ := by ring
      _ = 64 * p.N ^ p.β * ‖T.pl.xiN n (T.pl.t n)‖ := by
        rw [← Real.rpow_add_one hNpos.ne', sub_add_cancel]
  have hW := hW3.2
  have hAprev : 1 ≤ T.pl.Aflat (n - 1) := by
    obtain ⟨hmono, -⟩ := rInputsRing_of_run_aux_aflat T Cg k hSR
    have h0 := hmono 0 (n - 1) (by omega) (by omega)
    have hA0 : T.pl.Aflat 0 = T.pl.base.A0 :=
      TowerEstimates.TowerData.schedule_prefix_aux_aflat0 T.pl
    have h10 : (1 : ℝ) ≤ (1e10 : ℝ) ^ (n - 1 - 0) := one_le_pow₀ (by norm_num)
    have := T.pl.base.A0_ge
    nlinarith [hSR.Aflat_pos 0 (by omega)]
  refine ⟨?_, hψpos⟩
  unfold Tower.TowerData.rho
  have hAn : 0 < T.pl.Aflat (n - 1) := by linarith
  rw [hψeq, div_le_div_iff₀ hAn hψpos, hNeq]
  have hNβ : 0 ≤ p.N ^ p.β := (Real.rpow_pos_of_pos hNpos _).le
  have h1 : 64 * p.N ^ p.β * ‖T.pl.xiN n (T.pl.t n)‖ * T.pl.psi0 n ≤ 364.8 * p.N ^ p.β := by
    nlinarith
  rw [← hψeq] at *
  nlinarith [mul_le_mul_of_nonneg_right hAflat hψpos.le]

end Tower
end EulerBlowup.Ring
