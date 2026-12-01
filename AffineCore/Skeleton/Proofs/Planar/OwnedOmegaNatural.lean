/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Planar
import AffineCore.Skeleton.Proofs.TwoScale.MaterialDerivLift
import AffineCore.Skeleton.Proofs.TwoScale.LaplacianLift
import PDE.FDeriv.PartialDeriv
import AffineCore.Framework.ODE.Along

/-!
# Proposition 2.7, vorticity part: the owned vorticity residual of a layer

A layer with temperature lift `V` and stream lift `Ψ` sits on an affine background whose temperature
is `⟪G, y⟫`, whose velocity is `Dp y` and whose vorticity is constant on an open set `O`
(`OwnedData`). The part of the vorticity residual that the layer owns, `ownedOmega`, is the residual
of background plus layer minus the residual of the background. In natural coordinates it is
`Eomega`: the time derivative of the transported Laplacian `DeltaNMAt`, its bracket with `Ψ`, and
the buoyancy term `-∂₀` of the layer temperature (`OwnedOmegaNaturalStatement.proof`). The layer
velocity does not advect the constant background vorticity.

The helpers repeat the chain rules of Lemma 2.3 for `HasDerivAt` and supply the smoothness needed to
differentiate `DeltaNMAt` in time.
-/

public section

namespace AffineCore.Planar

open BoussinesqBlowup TwoScale InnerProductSpace Laplacian Filter Topology Set
open AffineCore.CascadeClasses (dd dirA natural dperp Js brA)

namespace OwnedOmegaNaturalStatement

/-- The map `y ↦ (τ, N ⟪ζ, y⟫, M⁻¹ y)` into natural coordinates is smooth of every order. -/
private theorem contDiff_lift (N : ℝ) (ζ : R2) (Mi : Mat2) (τ : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun y : R2 ↦ ((τ, N * inner ℝ ζ y, Mi y) : ℝ × ℝ × R2)) := by
  refine contDiff_const.prodMk (ContDiff.prodMk ?_ Mi.contDiff)
  exact (N • innerSL ℝ ζ : R2 →L[ℝ] ℝ).contDiff

/-- A lift `y ↦ Φ (τ, N ⟪ζ, y⟫, M⁻¹ y)` is `C^n` at `y` when `Φ` is `C^n` on an open set containing
the natural point of `y`. -/
private theorem contDiffAt_natural (N : ℝ) (ζ : R2) (Mi : Mat2) (U : Set (ℝ × ℝ × R2))
    (Φ : ℝ × ℝ × R2 → ℝ) (τ : ℝ) (y : R2) (n : WithTop ℕ∞)
    (hU : IsOpen U) (hy : (τ, N * inner ℝ ζ y, Mi y) ∈ U) (hΦ : ContDiffOn ℝ n Φ U) :
    ContDiffAt ℝ n (fun y' : R2 ↦ Φ (τ, N * inner ℝ ζ y', Mi y')) y :=
  (hΦ.contDiffAt (hU.mem_nhds hy)).comp y (contDiff_lift N ζ Mi τ n).contDiffAt

/-- Chain rule for a lift at a fixed time, assuming only that `Φ` is differentiable at the natural
point: the derivative in direction `v` is `N ⟪ζ, v⟫ ∂_S Φ + ∑ₖ (M⁻¹ v)ₖ ∂_{A k} Φ`. -/
theorem fderiv_natural_apply (N : ℝ) (ζ : R2) (Mi : Mat2) (Φ : ℝ × ℝ × R2 → ℝ) (τ : ℝ)
    (x v : R2) (hd : DifferentiableAt ℝ Φ (τ, N * inner ℝ ζ x, Mi x)) :
    fderiv ℝ (fun y ↦ Φ (τ, N * inner ℝ ζ y, Mi y)) x v
      = N * inner ℝ ζ v * dS Φ (τ, N * inner ℝ ζ x, Mi x)
        + ∑ k : Fin 2, (Mi v) k * dA k Φ (τ, N * inner ℝ ζ x, Mi x) := by
  have hc := hd.hasFDerivAt.comp x (TwoScale.MaterialDerivLiftStatement.hasFDerivAt_lift N ζ Mi τ x)
  have hfun : (fun y ↦ Φ (τ, N * inner ℝ ζ y, Mi y))
      = Φ ∘ (fun y : R2 ↦ ((τ, N * inner ℝ ζ y, Mi y) : ℝ × ℝ × R2)) := rfl
  rw [hfun, hc.fderiv, ContinuousLinearMap.comp_apply]
  have hL : ((0 : R2 →L[ℝ] ℝ).prod ((N • innerSL ℝ ζ).prod Mi)) v
      = (((0 : ℝ), N * inner ℝ ζ v, Mi v) : ℝ × ℝ × R2) := by rfl
  rw [hL, TwoScale.MaterialDerivLiftStatement.triple_decomp, map_add, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, dS, dA, dd]

/-- If `M⁻¹` has derivative `M'` at `t`, the natural coordinates of a fixed point `x` move with
velocity `(1, N ⟪p, M' x⟫, M' x)`. -/
private theorem hasDerivAt_curve (Minv : ℝ → Mat2) (M' : Mat2) (p : R2) (N : ℝ) (t : ℝ) (x : R2)
    (h : HasDerivAt Minv M' t) :
    HasDerivAt (fun τ ↦ ((τ, N * inner ℝ (covec (Minv τ) p) x, Minv τ x) : ℝ × ℝ × R2))
      (((1 : ℝ), N * inner ℝ p (M' x), M' x) : ℝ × ℝ × R2) t :=
  hasDerivWithinAt_univ.mp
    (TwoScale.MaterialDerivLiftStatement.hasDerivWithinAt_curve Set.univ Minv M' p N t
      x h.hasDerivWithinAt)

/-- Time chain rule for a lift at a fixed point, in `HasDerivAt` form: the derivative is
`∂_T Φ + N ⟪p, M' x⟫ ∂_S Φ + ∑ₖ (M' x)ₖ ∂_{A k} Φ` at the natural point. -/
private theorem hasDerivAt_natural (Minv : ℝ → Mat2) (M' : Mat2) (p : R2) (N : ℝ)
    (Φ : ℝ × ℝ × R2 → ℝ) (t : ℝ) (x : R2) (h : HasDerivAt Minv M' t)
    (hd : DifferentiableAt ℝ Φ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)) :
    HasDerivAt (fun τ ↦ Φ (τ, N * inner ℝ (covec (Minv τ) p) x, Minv τ x))
      (dT Φ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
        + N * inner ℝ p (M' x) * dS Φ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
        + ∑ k : Fin 2, (M' x) k * dA k Φ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)) t := by
  have hc := hd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_curve Minv M' p N t x h)
  have hfun : (fun τ ↦ Φ (τ, N * inner ℝ (covec (Minv τ) p) x, Minv τ x))
      = Φ ∘ (fun τ ↦ ((τ, N * inner ℝ (covec (Minv τ) p) x, Minv τ x) : ℝ × ℝ × R2)) := rfl
  rw [hfun]
  refine hc.congr_deriv ?_
  rw [TwoScale.MaterialDerivLiftStatement.triple_decomp_one, map_add, map_add, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, dT, dS, dA, dd]

/-- A directional derivative `dd v Φ` of a `C^(n+1)` function on an open set is `C^n` there. -/
private theorem contDiffOn_dirDeriv (v : ℝ × ℝ × R2) (Φ : ℝ × ℝ × R2 → ℝ) (U : Set (ℝ × ℝ × R2))
    (n : WithTop ℕ∞) (hU : IsOpen U) (hΦ : ContDiffOn ℝ (n + 1) Φ U) :
    ContDiffOn ℝ n (dd v Φ) U := by
  unfold dd
  exact (hΦ.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const

/-- The derivative along `p^⊥` in the envelope variable is `-p₁ ∂_{A 0} Φ + p₀ ∂_{A 1} Φ`. -/
theorem dperp_eq (p : R2) (Φ : ℝ × ℝ × R2 → ℝ) (z : ℝ × ℝ × R2) :
    dperp p Φ z = -(p 1) * dA 0 Φ z + p 0 * dA 1 Φ z := by
  have h : dirA (Mat2.perp p) = (-(p 1)) • dirA (e 0) + (p 0) • dirA (e 1) := by
    simp [dirA, Mat2.perp]
  simp only [dperp, dA, dd, h, map_add, map_smul, smul_eq_mul]

/-- The determinant of a composition of planar linear maps is the product of the determinants. -/
theorem det_comp_planar (A B : Mat2) : Mat2.det (A ∘L B) = Mat2.det A * Mat2.det B := by
  simp only [Mat2.det, Mat2.entry_comp]
  ring

/-- The two-sided inverse of a matrix of determinant one has determinant one. -/
theorem det_inv_eq_one (M Mi : Mat2) (h : IsTwoSidedInv M Mi) (hdet : Mat2.det M = 1) :
    Mat2.det Mi = 1 := by
  have h1 : Mat2.det (M ∘L Mi) = 1 := by
    rw [h.2]
    exact Mat2.det_id
  rw [det_comp_planar, hdet, one_mul] at h1
  exact h1

/-- Coordinate `i` of the covector `M⁻ᵀ p` is `M⁻¹(e_i)₀ p₀ + M⁻¹(e_i)₁ p₁`. -/
theorem covec_coord (Mi : Mat2) (p : R2) (i : Fin 2) :
    covec Mi p i = Mi (e i) 0 * p 0 + Mi (e i) 1 * p 1 := by
  have h := Mat2.apply_coord (Mat2.transpose Mi) p i
  rw [Mat2.entry_transpose, Mat2.entry_transpose] at h
  exact h

/-- When `M⁻¹` is differentiable in time and `Ψ` is `C^3` near `z`, the transported Laplacian
`w ↦ DeltaNMAt N (M⁻¹ w.1) p Ψ w` is differentiable at `z`, so its time derivative in `Eomega` makes
sense. -/
private theorem differentiableAt_DeltaNM (N : ℝ) (Minv : ℝ → Mat2) (M' : Mat2) (p : R2)
    (Ψ : ℝ × ℝ × R2 → ℝ) (U : Set (ℝ × ℝ × R2)) (z : ℝ × ℝ × R2)
    (hMinv : HasDerivAt Minv M' z.1) (hU : IsOpen U) (hz : z ∈ U) (hΨ : ContDiffOn ℝ 3 Ψ U) :
    DifferentiableAt ℝ (fun w : ℝ × ℝ × R2 ↦ DeltaNMAt N (Minv w.1) p Ψ w) z := by
  have hm : ∀ i j : Fin 2,
      DifferentiableAt ℝ (fun w : ℝ × ℝ × R2 ↦ (Minv w.1) (e i) j) z := by
    intro i j
    have h1 : DifferentiableAt ℝ (fun w : ℝ × ℝ × R2 ↦ Minv w.1) z :=
      hMinv.differentiableAt.comp z differentiableAt_fst
    exact ((EuclideanSpace.proj j).comp
        (ContinuousLinearMap.apply ℝ R2 (e i))).differentiableAt.comp
      z h1
  have hdd : ∀ v w : ℝ × ℝ × R2, DifferentiableAt ℝ (dd v (dd w Ψ)) z := by
    intro v w
    have h : ContDiffOn ℝ 1 (dd v (dd w Ψ)) U :=
      contDiffOn_dirDeriv v _ U 1 hU (contDiffOn_dirDeriv w Ψ U (1 + 1) hU (hΨ.of_le (by norm_num)))
    exact (h.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have h11 := hm 1 1
  have hA11 := hdd (dirA (e 1)) (dirA (e 1))
  simp only [DeltaNMAt, kappaOf, D1At, DeltaMAt, normSq_coord, covec_coord,
    TwoScale.LaplacianLiftStatement.metricC_apply_covec, Fin.sum_univ_two, dS, dA] at *
  fun_prop

end OwnedOmegaNaturalStatement

open Planar.OwnedOmegaNaturalStatement in
/-- Proposition 2.7, vorticity part, from Lemma 2.3 (I3). Under `OwnedData`, the owned vorticity
residual of the lifted layer at `x` equals `Eomega N M⁻¹ p V Ψ` at the natural point, and the layer
velocity does not advect the background vorticity, which is constant on `O`. -/
theorem OwnedOmegaNaturalStatement.proof : OwnedOmegaNaturalStatement := by
  intro J Dp M Minv G N p Θb Ψb V Ψ U O t x hD
  obtain ⟨hJ, hJ0, ht, hinv, hdet, _, _, hMinv, _, hO, hx, haff, hconst, hreg, hvort,
    hU, hz, hV, hΨ⟩ := hD
  have ht0 : Ici (0 : ℝ) ∈ 𝓝 t :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds (hJ0 ht)) Ioi_subset_Ici_self
  have hcurve := hasDerivAt_curve Minv (-(Minv t ∘L Dp t)) p N t x hMinv
  have hUt : ∀ᶠ τ in 𝓝 t, ((τ, N * inner ℝ (covec (Minv τ) p) x, Minv τ x) : ℝ × ℝ × R2) ∈ U :=
    hcurve.continuousAt.preimage_mem_nhds (hU.mem_nhds hz)
  have hnear_t : ∀ᶠ τ in 𝓝 t,
      τ ∈ J ∧ ((τ, N * inner ℝ (covec (Minv τ) p) x, Minv τ x) : ℝ × ℝ × R2) ∈ U :=
    (hJ.eventually_mem ht).and hUt
  have hUx : ∀ᶠ y in 𝓝 x, ((t, N * inner ℝ (covec (Minv t) p) y, Minv t y) : ℝ × ℝ × R2) ∈ U :=
    (TwoScale.MaterialDerivLiftStatement.hasFDerivAt_lift N
      (covec (Minv t) p) (Minv t) t x).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hz)
  have hnear_x : ∀ᶠ y in 𝓝 x,
      y ∈ O ∧ ((t, N * inner ℝ (covec (Minv t) p) y, Minv t y) : ℝ × ℝ × R2) ∈ U :=
    (hO.eventually_mem hx).and hUx
  have hΨbC : ∀ τ ∈ J, ∀ y ∈ O, ContDiffAt ℝ 3 (Ψb τ) y :=
    fun τ hτ y hy ↦ (hreg τ hτ).1.contDiffAt (hO.mem_nhds hy)
  have hψC : ∀ (τ : ℝ) (y : R2),
      ((τ, N * inner ℝ (covec (Minv τ) p) y, Minv τ y) : ℝ × ℝ × R2) ∈ U →
      ContDiffAt ℝ 3 (fun y' ↦ Ψ (τ, N * inner ℝ (covec (Minv τ) p) y', Minv τ y')) y :=
    fun τ y h ↦ contDiffAt_natural N (covec (Minv τ) p) (Minv τ) U Ψ τ y 3 hU h hΨ
  have hΛd := differentiableAt_DeltaNM N Minv (-(Minv t ∘L Dp t)) p Ψ U
    (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) hMinv hU hz hΨ
  have hΨd : DifferentiableAt ℝ Ψ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) :=
    (hΨ.contDiffAt (hU.mem_nhds hz)).differentiableAt three_ne_zero
  have hVd : DifferentiableAt ℝ V (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) :=
    (hV.contDiffAt (hU.mem_nhds hz)).differentiableAt three_ne_zero
  have hψd : DifferentiableAt ℝ (fun y ↦ Ψ (t, N * inner ℝ (covec (Minv t) p) y, Minv t y)) x :=
    hΨd.comp x (TwoScale.MaterialDerivLiftStatement.hasFDerivAt_lift N
      (covec (Minv t) p) (Minv t) t x).differentiableAt
  have hθd : DifferentiableAt ℝ (fun y ↦ V (t, N * inner ℝ (covec (Minv t) p) y, Minv t y)) x :=
    hVd.comp x (TwoScale.MaterialDerivLiftStatement.hasFDerivAt_lift N
      (covec (Minv t) p) (Minv t) t x).differentiableAt
  have hΘd : DifferentiableAt ℝ (Θb t) x := (hreg t ht).2.differentiableAt (hO.mem_nhds hx)
  have hΨbd : DifferentiableAt ℝ (Ψb t) x := (hΨbC t ht x hx).differentiableAt three_ne_zero
  have hΔψ : ∀ τ ∈ J, ∀ y : R2,
      ((τ, N * inner ℝ (covec (Minv τ) p) y, Minv τ y) : ℝ × ℝ × R2) ∈ U →
      Δ (fun y' ↦ Ψ (τ, N * inner ℝ (covec (Minv τ) p) y', Minv τ y')) y
        = DeltaNMAt N (Minv τ) p Ψ (τ, N * inner ℝ (covec (Minv τ) p) y, Minv τ y) := by
    intro τ hτ y hy
    have h := LaplacianLiftStatement.proof (M τ) (Minv τ) p N U Ψ τ y
      ⟨hinv τ hτ, hdet τ hτ, hU, hy⟩ (hΨ.of_le (by norm_num))
    simp only [natural] at h
    exact h
  have hΔsum_t : (fun τ ↦ Δ (fun y ↦ Ψb τ y
        + Ψ (τ, N * inner ℝ (covec (Minv τ) p) y, Minv τ y)) x)
      =ᶠ[𝓝 t] (fun τ ↦ Δ (Ψb τ) x) + fun τ ↦
        (fun w : ℝ × ℝ × R2 ↦ DeltaNMAt N (Minv w.1) p Ψ w)
          (τ, N * inner ℝ (covec (Minv τ) p) x, Minv τ x) := by
    refine hnear_t.mono (fun τ hτ ↦ ?_)
    obtain ⟨hτ, hτU⟩ := hτ
    have h := ((hΨbC τ hτ x hx).of_le (by norm_num)).laplacian_add
      ((hψC τ x hτU).of_le (by norm_num))
    rw [hΔψ τ hτ x hτU] at h
    exact h
  have hΛt := hasDerivAt_natural Minv (-(Minv t ∘L Dp t)) p N
    (fun w : ℝ × ℝ × R2 ↦ DeltaNMAt N (Minv w.1) p Ψ w) t x hMinv hΛd
  have hsum := (hvort.hasDerivAt.add hΛt).congr_of_eventuallyEq hΔsum_t
  have hT : pdt (fun τ y ↦ Δ (fun y ↦ Ψb τ y
        + Ψ (τ, N * inner ℝ (covec (Minv τ) p) y, Minv τ y)) y) t x
      - pdt (fun τ y ↦ Δ (Ψb τ) y) t x
      = dT (fun w : ℝ × ℝ × R2 ↦ DeltaNMAt N (Minv w.1) p Ψ w)
            (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
        + N * inner ℝ p ((-(Minv t ∘L Dp t)) x)
            * dS (fun w : ℝ × ℝ × R2 ↦ DeltaNMAt N (Minv w.1) p Ψ w)
              (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
        + ∑ k : Fin 2, ((-(Minv t ∘L Dp t)) x) k
            * dA k (fun w : ℝ × ℝ × R2 ↦ DeltaNMAt N (Minv w.1) p Ψ w)
              (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) := by
    simp only [pdt, derivWithin_of_mem_nhds ht0, hsum.deriv]
    ring
  have hω : (fun y ↦ Δ (Ψb t) y) =ᶠ[𝓝 x] fun _ ↦ Δ (Ψb t) x :=
    Filter.eventually_of_mem (hO.mem_nhds hx) (fun y hy ↦ hconst t ht y hy x hx)
  have hpdω : ∀ i : Fin 2, pd i (fun y ↦ Δ (Ψb t) y) x = 0 := by
    intro i
    rw [pd, hω.fderiv_eq, (hasFDerivAt_const (Δ (Ψb t) x) x).fderiv]
    rfl
  have hΔsum_x : (fun y ↦ Δ (fun y' ↦ Ψb t y'
        + Ψ (t, N * inner ℝ (covec (Minv t) p) y', Minv t y')) y)
      =ᶠ[𝓝 x] fun y ↦ Δ (Ψb t) x
        + (fun w : ℝ × ℝ × R2 ↦ DeltaNMAt N (Minv w.1) p Ψ w)
            (t, N * inner ℝ (covec (Minv t) p) y, Minv t y) := by
    refine hnear_x.mono (fun y hy ↦ ?_)
    obtain ⟨hy, hyU⟩ := hy
    have h := ((hΨbC t ht y hy).of_le (by norm_num)).laplacian_add
      ((hψC t y hyU).of_le (by norm_num))
    rw [hΔψ t ht y hyU, hconst t ht y hy x hx] at h
    exact h
  have hpdΔ : ∀ i : Fin 2, pd i (fun y ↦ Δ (fun y' ↦ Ψb t y'
        + Ψ (t, N * inner ℝ (covec (Minv t) p) y', Minv t y')) y) x
      = N * (covec (Minv t) p) i
          * dS (fun w : ℝ × ℝ × R2 ↦ DeltaNMAt N (Minv w.1) p Ψ w)
              (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
        + ∑ k : Fin 2, (Minv t (e i)) k
          * dA k (fun w : ℝ × ℝ × R2 ↦ DeltaNMAt N (Minv w.1) p Ψ w)
              (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) := by
    intro i
    rw [pd, hΔsum_x.fderiv_eq, fderiv_const_add,
      fderiv_natural_apply N (covec (Minv t) p) (Minv t) _ t x (e i) hΛd,
        _root_.BoussinesqBlowup.inner_e_right]
  have hpdψ : ∀ i : Fin 2,
      pd i (fun y ↦ Ψ (t, N * inner ℝ (covec (Minv t) p) y, Minv t y)) x
      = N * (covec (Minv t) p) i * dS Ψ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
        + ∑ k : Fin 2, (Minv t (e i)) k *
          dA k Ψ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) := by
    intro i
    rw [pd, fderiv_natural_apply N (covec (Minv t) p) (Minv t) Ψ t x (e i) hΨd,
        _root_.BoussinesqBlowup.inner_e_right]
  have hpdθ : pd 0 (fun y ↦ Θb t y + V (t, N * inner ℝ (covec (Minv t) p) y, Minv t y)) x
      - pd 0 (Θb t) x
      = N * (covec (Minv t) p) 0 * dS V (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
        + ∑ k : Fin 2, (Minv t (e 0)) k *
          dA k V (t, N * inner ℝ (covec (Minv t) p) x, Minv t x) := by
    rw [pd_add hΘd hθd 0, add_sub_cancel_left, pd,
      fderiv_natural_apply N (covec (Minv t) p) (Minv t) V t x (e 0) hVd,
        _root_.BoussinesqBlowup.inner_e_right]
  have hpdΨb := perpGrad_apply (Ψb t) x
  rw [(haff t ht x hx).2] at hpdΨb
  have hpg := perpGrad_apply (fun y ↦ Ψb t y
    + Ψ (t, N * inner ℝ (covec (Minv t) p) y, Minv t y)) x
  rw [pd_add hΨbd hψd 0, pd_add hΨbd hψd 1] at hpg
  have hb1 : pd 1 (Ψb t) x = -((Dp t x) 0) := by linarith [hpdΨb.1]
  have hb0 : pd 0 (Ψb t) x = (Dp t x) 1 := hpdΨb.2.symm
  have hdet1 := det_inv_eq_one (M t) (Minv t) (hinv t ht) (hdet t ht)
  simp only [Mat2.det, Mat2.entry] at hdet1
  have hMD : ∀ k : Fin 2, ((-(Minv t ∘L Dp t)) x) k
      = -((Minv t (e 0)) k * (Dp t x) 0 + (Minv t (e 1)) k * (Dp t x) 1) := by
    intro k
    have h := Mat2.apply_coord (Minv t) (Dp t x) k
    simp only [Mat2.entry] at h
    simp only [neg_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, PiLp.neg_apply, h]
  have hpD : inner ℝ p ((-(Minv t ∘L Dp t)) x)
      = -(p 0 * ((Minv t (e 0)) 0 * (Dp t x) 0 + (Minv t (e 1)) 0 * (Dp t x) 1)
        + p 1 * ((Minv t (e 0)) 1 * (Dp t x) 0 + (Minv t (e 1)) 1 * (Dp t x) 1)) := by
    rw [inner_coord, hMD 0, hMD 1]
    ring
  have hζ0 := covec_coord (Minv t) p 0
  have hζ1 := covec_coord (Minv t) p 1
  simp only [Fin.sum_univ_two] at hT hpdθ hpdΔ hpdψ
  rw [hpD, hMD 0, hMD 1] at hT
  rw [hζ0] at hpdθ
  simp only [ownedOmega, Romega, Eomega, natural]
  refine ⟨?_, ?_⟩
  · simp only [advect, hpg.1, hpg.2, hb1, hb0, hpdΔ, hpdω, hpdψ, brN, Js, brA,
        dd_s_eq_dS, dd_a_eq_dA,
      dperp_eq, eTilde, hζ0, hζ1, Fin.sum_univ_two, mul_zero, add_zero]
    linear_combination hT - hpdθ
      + (N * dS Ψ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
            * (-(p 1) * dA 0 (fun w : ℝ × ℝ × R2 ↦ DeltaNMAt N (Minv w.1) p Ψ w)
                (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
              + p 0 * dA 1 (fun w : ℝ × ℝ × R2 ↦ DeltaNMAt N (Minv w.1) p Ψ w)
                (t, N * inner ℝ (covec (Minv t) p) x, Minv t x))
          - N * dS (fun w : ℝ × ℝ × R2 ↦ DeltaNMAt N (Minv w.1) p Ψ w)
                (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
            * (-(p 1) * dA 0 Ψ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
              + p 0 * dA 1 Ψ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x))
          + (dA 0 Ψ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
              * dA 1 (fun w : ℝ × ℝ × R2 ↦ DeltaNMAt N (Minv w.1) p Ψ w)
                (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
            - dA 1 Ψ (t, N * inner ℝ (covec (Minv t) p) x, Minv t x)
              * dA 0 (fun w : ℝ × ℝ × R2 ↦ DeltaNMAt N (Minv w.1) p Ψ w)
                (t, N * inner ℝ (covec (Minv t) p) x, Minv t x))) * hdet1
  · simp only [advect, hpdω, mul_zero, add_zero]

end AffineCore.Planar
