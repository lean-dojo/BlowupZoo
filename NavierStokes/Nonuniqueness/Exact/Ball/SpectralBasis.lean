/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.BesselEigenpairs
public import NavierStokes.Nonuniqueness.Exact.Cert.Tail
public import Upstream.PDEAtlas.Fluid.Stokes.Ball.BasisSector
public import NavierStokes.Nonuniqueness.Ball.MassMatrix
public import NavierStokes.Nonuniqueness.Ball.RootBasisParameters
public import Upstream.PDEAtlas.Analysis.Variational.EigenProjection

/-!
# The spectral basis on the ball of radius 32: (6.5), the tails and (4.73)

## Motivation

Section 6.2 of Hou, Wang and Yang (arXiv:2509.25116v3, pp. 62-63) keeps the eigenfunctions of
the ball `Ω = B(0, 32)` whose root is below `100`, `N = 1257` of them in the symmetry sector of
`U` and `N = 1260` in the sector of `v`, and projects onto their span with `I_N` of (6.5). What
does a field lose under this projection? The answer is the number in (4.73), which enters the
constant `K₅` of the finite-rank estimate.

## The idea

In each sector the basis functions are eigenfunctions of `⟨∇·, ∇·⟩` on the admissible space,
with eigenvalues `(α/32)²`, and they are orthogonal in `L²(Ω)`. So the `L²` projection onto
their span is also the projection for `⟨∇·, ∇·⟩ + η ⟨·, ·⟩`: what is left, `ψ - I_N ψ`, is
orthogonal to every basis function in both inner products, and both norms can only decrease.
A field orthogonal to all of them only sees the eigenvalues that were left out, and these are at
least `(100/32)²`, because every root below `100` was kept. Hence
`‖u‖² ≤ (‖∇u‖² + η ‖u‖²) / (η + (100/32)²)`, and for `η₂ = 0.005` the factor is `0.10234…`.

That every root below `100` was kept is the root certificate of level 8. It also counts them.

## Main results

* `ncard_retained_false`, `ncard_retained_true` (one example each: the cutoff `100`): `1257`
  even labels and `1259` odd labels with a root in `(0, 100)`; with `e_z` the odd count is `1260`.
* `SpectralData`, `evenSpectralData`, `oddSpectralData`, `spectralData`: the basis of a sector
  with the four properties above, and its two instances.
* `SpectralData.projection`, `SpectralData.projection_eq_eigenProjection`,
  `SpectralData.projection_mem`: `I_N` of (6.5), as printed.
* `SpectralData.inner_sub_projection`, `SpectralData.energy_sub_projection` (both sectors, all
  fields): `I_N` is the `L²` and the `H¹` projection onto `V_N`.
* `SpectralData.tail_one`, `SpectralData.tail_two` (both sectors, all fields): the two tail
  inequalities of p. 63.
* `SpectralData.norm_sq_le_of_inner_eq_zero` (both sectors, all fields): the bound on the
  `L²`-orthogonal complement of `V_N`, for every `η > 0`. Its case `η₂ = 0.005` is (4.73).

## Relations

The basis functions are level 8's `evenBasisField` and `oddBasisField`, that is `besselBasis 32`
at the exact roots `evenRoot` and `oddRoot`; by `isWeakEigen_meridional` and `isWeakEigen_azimuthal`
they are the printed eigenfunctions. The tail hypothesis of `SpectralData` is level 8's
`even_tail_bound` and `odd_tail_bound`, which rest on LeanPDE's `tail_bound` and on the completeness
of the root list (`exists_evenRoot_eq`, `exists_oddRoot_eq`). The projection is `eigenProjection` of
`Upstream/PDEAtlas/Analysis/Variational/EigenProjection.lean`, and the eigenvalue equations and
the orthogonality come from `Upstream/PDEAtlas/Fluid/Stokes/Ball/BasisSector.lean`.
(4.73) itself is `NavierStokes.Nonuniqueness.Exact.spectralTail_le_even` and `spectralTail_le_odd`
of `Exact/Cert/Tail.lean`; the `example` at the end of this module derives their statement from
`SpectralData.norm_sq_le_of_inner_eq_zero`.

## What stays open

* The bound holds on the admissible space of each sector. Without the divergence condition it
  fails: the paper's (4.17) and (4.73) are read on the divergence-free fields of the sector.
* The order of the basis functions is level 8's (by family and degree), not the order of the
  eigenvalues. Nothing here depends on the order.
* The root list is certified by level 8, on the gaps between consecutive zeros of `j_l`, with
  `γ` for (6.4), which are the intervals of Lemma 5. That certificate does not use the theorem
  `existsUnique_root_mem_Ioo_succ` (`RootTable`).

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): (4.12), (4.17), (4.18), pp. 31-32;
  (4.73), p. 43; Remark 11, (6.5) and the tails, pp. 62-63.
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE.Fluid.Stokes.Ball PDE.CoordinateSystems PDE.Analysis.Variational
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.Ball

/-! ### The retained roots and their number -/

/-- The roots retained in a symmetry sector (v3, p. 63: "We retain all unscaled Bessel parameters
`α < 100`"): the labels `(i, l, α)` with `l ≥ 1`, `α` a positive root below `100` of (6.4) for
`i = Y` or of (6.3) for `i = Z`, and a mode of the parity of the sector (`odd = false` for `U`,
`odd = true` for `v`). -/
def retained (odd : Bool) : Set (ModeKind × ℕ × ℝ) :=
  {p | 1 ≤ p.2.1 ∧ IsRoot p.1 p.2.1 p.2.2 ∧ p.2.2 < 100 ∧ modeParity p.1 p.2.1 = sectorSign odd}

/-- The even labels of level 8 are exactly the retained roots of the even sector. -/
theorem range_evenLabel :
    range (fun i : Fin 1257 ↦ ((evenMode i).kind, (evenMode i).degree, evenRoot i)) =
      retained false := by
  ext ⟨k, l, α⟩
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ (Prod.mk.injEq .. ▸ hi)
    exact ⟨admissible_evenMode i, isRoot_iff.mpr ⟨evenRoot_pos i, (evenRoot_spec i).2⟩,
      (exactRoot_mem_Ioo (evenMode_inBlocks i).2 (evenMode_ne_zeroModePosition i)).2,
      (modeParity_evenMode i).trans (by simp [sectorSign])⟩
  · rintro ⟨hl, hroot, h100, hpar⟩
    obtain ⟨i, hk, hd, hα⟩ := exists_evenRoot_eq (isRoot_iff.mp hroot).2 hroot.1 h100 hl
      (hpar.trans (by simp [sectorSign]))
    exact ⟨i, Prod.ext hk (Prod.ext hd hα)⟩

/-- The odd labels of level 8 other than the first are exactly the retained roots of the odd
sector. -/
theorem image_oddLabel :
    (fun i : Fin 1260 ↦ ((oddMode i).kind, (oddMode i).degree, oddRoot i)) '' {i | i ≠ 0} =
      retained true := by
  ext ⟨k, l, α⟩
  constructor
  · rintro ⟨i, hi0, hi⟩
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ (Prod.mk.injEq .. ▸ hi)
    exact ⟨admissible_oddMode i, isRoot_iff.mpr ⟨oddRoot_pos hi0, (oddRoot_spec hi0).2⟩,
      (exactRoot_mem_Ioo (oddMode_inBlocks i).2 (oddMode_ne_zeroModePosition hi0)).2,
      (modeParity_oddMode i).trans (by simp [sectorSign])⟩
  · rintro ⟨hl, hroot, h100, hpar⟩
    obtain ⟨i, hi0, hk, hd, hα⟩ := exists_oddRoot_eq (isRoot_iff.mp hroot).2 hroot.1 h100 hl
      (hpar.trans (by simp [sectorSign]))
    exact ⟨i, hi0, Prod.ext hk (Prod.ext hd hα)⟩

/-- **`N = 1257` for `U`** (v3, p. 63): there are exactly `1257` labels `(i, l, α)` with `l ≥ 1`,
`α` a root in `(0, 100)` of (6.3) or (6.4), and even parity. The count rests on level 8's root
certificate (`exists_evenRoot_eq`, `evenRoot_injective`), which locates one root in each gap
between consecutive zeros of `j_l`, with `γ` for (6.4); these are the intervals of Lemma 5. -/
theorem ncard_retained_false : (retained false).ncard = 1257 := by
  rw [← range_evenLabel, ncard_range_of_injective evenRoot_injective, Nat.card_fin]

/-- **`N = 1260` for `v`** (v3, p. 63): there are exactly `1259` labels `(i, l, α)` with `l ≥ 1`,
`α` a root in `(0, 100)` of (6.3) or (6.4), and odd parity; with the zero mode `e_z`, which is
"included first in the odd sector", this gives `1260`. The count rests on level 8's root
certificate (`exists_oddRoot_eq`, `oddRoot_injective`). -/
theorem ncard_retained_true : (retained true).ncard + 1 = 1260 := by
  rw [← image_oddLabel, ncard_image_of_injective _ oddRoot_injective,
    show {i : Fin 1260 | i ≠ 0} = univ \ {0} by ext; simp,
    ncard_sdiff_singleton_of_mem (mem_univ _), ncard_univ, Nat.card_fin]

/-! ### The spectral basis of a sector -/

/-- The spectral basis of one symmetry sector on `Ω = B(0, 32)` (v3, pp. 62-63): `N` fields
`ψ_k` of the admissible space `V` (divergence free, axisymmetric, of the parity of the sector,
in `H¹(Ω)`), with numbers `λ_k ≥ 0`, such that

* `ψ_k` is an eigenfunction: `⟨∇f, ∇ψ_k⟩ + η ⟨f, ψ_k⟩ = (λ_k + η) ⟨f, ψ_k⟩` for every `f ∈ V`;
* the `ψ_k` are nonzero and pairwise orthogonal in `L²(Ω)`;
* every `f ∈ V` that is orthogonal to all `ψ_k` for the form `⟨∇·, ∇·⟩ + η ⟨·, ·⟩` satisfies
  `‖f‖² ≤ (η + (100/32)²)⁻¹ (‖∇f‖² + η ‖f‖²)`: the eigenvalues that are left out are at least
  `(100/32)²`.

`evenSpectralData` (for `U`, `N = 1257`) and `oddSpectralData` (for `v`, `N = 1260`) are the two
instances. -/
structure SpectralData (odd : Bool) where
  /-- The number `N` of basis functions. -/
  N : ℕ
  /-- The basis functions `ψ_k`, not normalized. -/
  field : Fin N → sectorSubmodule 32 odd
  /-- The eigenvalues `λ_k`. -/
  eigenvalue : Fin N → ℝ
  eigenvalue_nonneg : ∀ k, 0 ≤ eigenvalue k
  weak : ∀ (η : ℝ) (k : Fin N) (f : sectorSubmodule 32 odd),
    sectorEnergyForm 32 η odd f (field k) =
      (eigenvalue k + η) * ⟪sectorValue 32 odd f, sectorValue 32 odd (field k)⟫
  orth : ∀ i k, i ≠ k → ⟪sectorValue 32 odd (field i), sectorValue 32 odd (field k)⟫ = 0
  ne_zero : ∀ k, sectorValue 32 odd (field k) ≠ 0
  tail : ∀ {η : ℝ}, 0 < η → ∀ f : sectorSubmodule 32 odd,
    (∀ k, sectorEnergyForm 32 η odd f (field k) = 0) →
    ‖sectorValue 32 odd f‖ ^ 2 ≤ (η + (100 / 32) ^ 2)⁻¹ * sectorEnergyForm 32 η odd f f

/-- The `L²` inner product of two even trial fields of level 8 is the integral of the basis
functions. -/
theorem inner_evenBasisField (i k : Fin 1257) :
    ⟪sectorValue 32 false (evenBasisField i), sectorValue 32 false (evenBasisField k)⟫ =
      ∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪evenBasisFunction i (evenRoot i) x, evenBasisFunction k (evenRoot k) x⟫ := by
  rw [sectorValue_apply, sectorValue_apply]
  unfold evenBasisField
  exact inner_ballValueCLM_smoothSectorField_smoothSectorField _ _ _ _ _ _ _ _

/-- The `L²` inner product of two odd trial fields of level 8 is the integral of the basis
functions. -/
theorem inner_oddBasisField (i k : Fin 1260) :
    ⟪sectorValue 32 true (oddBasisField i), sectorValue 32 true (oddBasisField k)⟫ =
      ∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪oddBasisFunction i (oddRoot i) x, oddBasisFunction k (oddRoot k) x⟫ := by
  rw [sectorValue_apply, sectorValue_apply]
  unfold oddBasisField
  exact inner_ballValueCLM_smoothSectorField_smoothSectorField _ _ _ _ _ _ _ _

/-- Every odd label of level 8 is a root of its boundary function; the first is the root `0` of
the meridional function of degree one, the zero mode. Level 8 proves the same statement in
`Ball/OddCapture.lean`, a module that imports its capture certificates; the six lines are
repeated here to keep the spectral basis independent of those certificates. -/
theorem boundaryFunction_oddRoot (i : Fin 1260) :
    boundaryFunction (oddMode i).kind (oddMode i).degree (oddRoot i) = 0 := by
  by_cases hi : i = 0
  · subst hi
    rw [oddRoot_zero, oddMode_zero]
    exact boundaryFunction_meridional_one_zero
  · exact (oddRoot_spec hi).2

/-- **The spectral basis of the even sector, for `U`**: the `1257` basis functions
`besselBasis 32` at the even roots below `100`. -/
def evenSpectralData : SpectralData false where
  N := 1257
  field := evenBasisField
  eigenvalue i := (evenRoot i / 32) ^ 2
  eigenvalue_nonneg _ := sq_nonneg _
  weak _ i f :=
    sectorEnergyForm_smoothSectorField_besselBasis (by norm_num) (evenRoot_spec i).2 _ f
  orth i k hik := by
    rw [inner_evenBasisField]
    exact integral_inner_besselBasis_eq_zero (by norm_num) (basisParameters_evenRoot i)
      (basisParameters_evenRoot k) (evenRoot_spec i).2 (evenRoot_spec k).2 (evenRoot_pos i).le
      (evenRoot_pos k).le (fun h ↦ hik (evenRoot_injective h))
  ne_zero i h := by
    have hself := inner_evenBasisField i i
    have hpos := integral_norm_sq_besselBasis_pos (R := 32) (by norm_num) (admissible_evenMode i)
      (evenRoot_pos i) fun hk ↦
        exactRoot_sq_ne (evenMode_inBlocks i).2 (evenMode_ne_zeroModePosition i) hk
    rw [h, inner_zero_left] at hself
    simp only [real_inner_self_eq_norm_sq] at hself
    exact hpos.ne hself
  tail hη f horth := even_tail_bound hη f horth

/-- **The spectral basis of the odd sector, for `v`**: the zero mode `e_z` first, then the `1259`
basis functions `besselBasis 32` at the odd roots below `100`. -/
def oddSpectralData : SpectralData true where
  N := 1260
  field := oddBasisField
  eigenvalue i := (oddRoot i / 32) ^ 2
  eigenvalue_nonneg _ := sq_nonneg _
  weak _ i f :=
    sectorEnergyForm_smoothSectorField_besselBasis (by norm_num) (boundaryFunction_oddRoot i) _ f
  orth i k hik := by
    have hnonneg (j : Fin 1260) : 0 ≤ oddRoot j := by
      by_cases hj : j = 0
      · rw [hj, oddRoot_zero]
      · exact (oddRoot_pos hj).le
    rw [inner_oddBasisField]
    exact integral_inner_besselBasis_eq_zero (by norm_num) (basisParameters_oddRoot i)
      (basisParameters_oddRoot k) (boundaryFunction_oddRoot i) (boundaryFunction_oddRoot k)
      (hnonneg i) (hnonneg k) (fun h ↦ hik (oddRoot_injective h))
  ne_zero i h := by
    have hself := inner_oddBasisField i i
    rw [h, inner_zero_left] at hself
    simp only [real_inner_self_eq_norm_sq] at hself
    by_cases hi : i = 0
    · subst hi
      rw [oddRoot_zero, oddBasisFunction_zero] at hself
      have hvol : (0 : ℝ) < volume.real (Metric.ball (0 : ℝ^3) 32) :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume _ (by norm_num)).ne'
          measure_ball_lt_top.ne
      have hint : ∫ x in Metric.ball (0 : ℝ^3) 32, ‖zeroMode x‖ ^ 2 =
          volume.real (Metric.ball (0 : ℝ^3) 32) := by
        simp [zeroMode]
      rw [hint] at hself
      exact hvol.ne hself
    · exact (integral_norm_sq_besselBasis_pos (R := 32) (by norm_num) (admissible_oddMode i)
        (oddRoot_pos hi) fun hk ↦
          exactRoot_sq_ne (oddMode_inBlocks i).2 (oddMode_ne_zeroModePosition hi) hk).ne hself
  tail hη f horth := odd_tail_bound hη f horth

/-- The spectral basis of a sector: `evenSpectralData` for `U` (`odd = false`) and
`oddSpectralData` for `v` (`odd = true`). -/
def spectralData : (odd : Bool) → SpectralData odd
  | false => evenSpectralData
  | true => oddSpectralData

/-- **The dimensions** (v3, p. 63): `N = 1257` for `U` and `N = 1260` for `v`. -/
theorem spectralData_N : (spectralData false).N = 1257 ∧ (spectralData true).N = 1260 :=
  ⟨rfl, rfl⟩

/-! ### The projection (6.5) and the tails, for either sector -/

namespace SpectralData

variable {odd : Bool} (D : SpectralData odd)

/-- The spectral space `V^i_N` (v3, p. 62): the span of the basis functions of the sector. -/
def space : Submodule ℝ (sectorSubmodule 32 odd) :=
  Submodule.span ℝ (range D.field)

/-- The basis function `ψ^{s,i}_k` normalized in `L²(Ω)` (v3, p. 62: "we normalize each
`ψ^{s,i}_k` in `L²(Ω)`, retaining the same notation"). -/
def basis (k : Fin D.N) : sectorSubmodule 32 odd :=
  ‖sectorValue 32 odd (D.field k)‖⁻¹ • D.field k

/-- **The projection `I^i_N` of (6.5)** (v3, p. 62): `I_N ψ = ∑_{k=1}^N ⟨ψ, ψ_k⟩_Ω ψ_k` with the
`L²(Ω)`-normalized basis functions `ψ_k`. -/
def projection (u : sectorSubmodule 32 odd) : sectorSubmodule 32 odd :=
  ∑ k, ⟪sectorValue 32 odd u, sectorValue 32 odd (D.basis k)⟫ • D.basis k

/-- The normalized basis functions have `L²(Ω)` norm one. -/
theorem norm_basis (k : Fin D.N) : ‖sectorValue 32 odd (D.basis k)‖ = 1 := by
  rw [basis, map_smul, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (D.ne_zero k))]

/-- (6.5) is the projection onto finitely many eigenfunctions of the abstract theory. -/
theorem projection_eq_eigenProjection (u : sectorSubmodule 32 odd) :
    D.projection u = eigenProjection (sectorValue 32 odd) D.field Finset.univ u := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [basis, map_smul, inner_smul_right, smul_smul, real_inner_comm]
  congr 1
  rw [div_eq_mul_inv, pow_two, mul_inv]
  ring

/-- The projection takes values in the spectral space `V^i_N`. -/
theorem projection_mem (u : sectorSubmodule 32 odd) : D.projection u ∈ D.space := by
  rw [projection_eq_eigenProjection, space, ← image_univ, ← Finset.coe_univ]
  exact eigenProjection_mem_span _ _ _ u

/-- The eigenvalue equations of the basis functions in the form of the abstract theory. -/
theorem weak' (η : ℝ) (k : Fin D.N) (v : sectorSubmodule 32 odd) :
    sectorEnergyForm 32 η odd (D.field k) v =
      (D.eigenvalue k + η) * ⟪sectorValue 32 odd (D.field k), sectorValue 32 odd v⟫ := by
  rw [sectorEnergyForm_symm, D.weak, real_inner_comm]

/-- **"It is … the `L²` … projection onto `V^i_N`"** (v3, p. 63): `ψ - I_N ψ` is orthogonal in
`L²(Ω)` to every basis function. -/
theorem inner_sub_projection (k : Fin D.N) (u : sectorSubmodule 32 odd) :
    ⟪sectorValue 32 odd (D.field k), sectorValue 32 odd (u - D.projection u)⟫ = 0 := by
  rw [projection_eq_eigenProjection]
  exact inner_map_sub_eigenProjection (fun i _ k _ h ↦ D.orth i k h) (fun i _ ↦ D.ne_zero i)
    (Finset.mem_univ k) u

/-- **"It is both the `L²` and `H¹` projection onto `V^i_N`"** (v3, p. 63): `ψ - I_N ψ` is
orthogonal to every basis function also for `⟨∇·, ∇·⟩ + η ⟨·, ·⟩`, the inner product of
`H¹(Ω), η`, for every `η`. -/
theorem energy_sub_projection (η : ℝ) (k : Fin D.N) (u : sectorSubmodule 32 odd) :
    sectorEnergyForm 32 η odd (u - D.projection u) (D.field k) = 0 := by
  rw [D.weak, real_inner_comm, D.inner_sub_projection, mul_zero]

/-- **The first tail inequality** (v3, p. 63), squared:
`‖ψ - I_N ψ‖²_{L²(Ω)} ≤ ‖ψ‖²_{H¹(Ω),η} / (η + (100/32)²)`, where `(100/32)²` bounds the first
eigenvalue `λ^{s,i}_{N+1}` that is left out. -/
theorem tail_one {η : ℝ} (hη : 0 < η) (u : sectorSubmodule 32 odd) :
    ‖sectorValue 32 odd (u - D.projection u)‖ ^ 2 ≤
      (η + (100 / 32) ^ 2)⁻¹ * sectorEnergyForm 32 η odd u u := by
  refine (D.tail hη _ fun k ↦ D.energy_sub_projection η k u).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [projection_eq_eigenProjection]
  exact apply_sub_eigenProjection_self_le sectorEnergyForm_symm (fun i _ v ↦ D.weak' η i v)
    (fun i _ k _ h ↦ D.orth i k h) (fun i _ ↦ D.ne_zero i)
    (fun i _ ↦ add_nonneg (D.eigenvalue_nonneg i) hη.le) u

/-- **The second tail inequality** (v3, p. 63): `‖ψ - I_N ψ‖_{L²(Ω)} ≤ ‖ψ‖_{L²(Ω)}`. -/
theorem tail_two (u : sectorSubmodule 32 odd) :
    ‖sectorValue 32 odd (u - D.projection u)‖ ≤ ‖sectorValue 32 odd u‖ := by
  rw [projection_eq_eigenProjection]
  exact norm_map_sub_eigenProjection_le (fun i _ k _ h ↦ D.orth i k h) (fun i _ ↦ D.ne_zero i) u

/-- **The Rayleigh quotient on the `L²`-orthogonal complement of `V^i_N`.** A field of the
sector that is orthogonal in `L²(Ω)` to every basis function satisfies
`‖u‖²_{L²(Ω)} ≤ ‖u‖²_{H¹(Ω),η} / (η + (100/32)²)`, for every `η > 0`. -/
theorem norm_sq_le_of_inner_eq_zero {η : ℝ} (hη : 0 < η) (u : sectorSubmodule 32 odd)
    (h : ∀ k, ⟪sectorValue 32 odd u, sectorValue 32 odd (D.field k)⟫ = 0) :
    ‖sectorValue 32 odd u‖ ^ 2 ≤ (η + (100 / 32) ^ 2)⁻¹ * sectorEnergyForm 32 η odd u u :=
  D.tail hη u fun k ↦ by rw [D.weak, h, mul_zero]

end SpectralData

/-- **Equation (4.73)** (v3, p. 43) is `NavierStokes.Nonuniqueness.Exact.spectralTail_le_even` and
`spectralTail_le_odd` of `Exact/Cert/Tail.lean`. For either sector it is the case `η = η₂ = 0.005`
of `SpectralData.norm_sq_le_of_inner_eq_zero`, with `1 / (0.005 + (100/32)²) ≤ 0.1024`. -/
example (odd : Bool) (f : sectorSubmodule 32 odd)
    (horth : ∀ k, ⟪sectorValue 32 odd f, sectorValue 32 odd ((spectralData odd).field k)⟫ = 0) :
    ‖ballValueCLM 32 (f : BallH1Field 32)‖ ^ 2 ≤ 1024 / 10000 *
      (‖ballGradientCLM 32 (f : BallH1Field 32)‖ ^ 2 +
        eta2 * ‖ballValueCLM 32 (f : BallH1Field 32)‖ ^ 2) := by
  have h := (spectralData odd).norm_sq_le_of_inner_eq_zero (η := eta2) (by norm_num [eta2]) f
    horth
  rw [sectorEnergyForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact h.trans (mul_le_mul_of_nonneg_right tail_constant_le
    (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num [eta2]) (sq_nonneg _))))

end NavierStokes.Nonuniqueness.Exact.Ball
