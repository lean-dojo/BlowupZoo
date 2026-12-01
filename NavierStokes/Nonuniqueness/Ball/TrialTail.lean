/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RootEnclosures
public import NavierStokes.Nonuniqueness.Ball.ApproximateEigenfunctions
public import PDE.Fluid.Stokes.Ball.TailBound
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.RootEnclosureData

/-!
# The tail bound for the trial families of the capture problem

The trial families of the capture problem are the basis functions `besselBasis 32` at the
exact roots: `evenBasisFunction i (evenRoot i)` for the `1257` even coordinates and
`oddBasisFunction i (oddRoot i)` for the `1260` odd ones, the first of which is `e_z`. Each is a
nonzero multiple of its mode (`evenBasisFunction_evenRoot`, `evenBasisScale_ne_zero`, and the
odd versions): the azimuthal factor is positive, and the meridional factor
`c_Y ∝ α² - γ_l²`, `γ_l² = l (l - 1) (l + 2)`, vanishes only at `α = γ_l`, which no root below
`100` attains. The check `meridionalGammaCheck` places `γ_l²` outside the square of every
meridional root enclosure (the closest root is `0.0072` from `γ_l`, the enclosures have width
`33 / 2 ^ 40`).

`evenBasisField i` and `oddBasisField i` are the trial functions as elements of the sector
subspaces `sectorSubmodule 32 false` and `sectorSubmodule 32 true` of `H¹(B(0, 32))³`, and the
energy form `sectorEnergyForm 32 η` against them is the multiple of the energy pairing with the
mode (`sectorEnergyForm_evenBasisField`). Here `E` is the energy on the ball `B(0, 32)` and the
Hilbert space is the sector subspace on `B(0, 32)`, not `evenSector ρ`. Orthogonality to the
trial family gives the tail bound `‖f‖² ≤ (η + (100 / 32)²)⁻¹ E(f, f)` of the capture lemma
(`even_tail_bound`, `odd_tail_bound`), from `tail_bound` and the completeness of the roots below
`100`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Remark 11: the tail bound behind `K₅` of equations (4.17) and (4.18).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open MeasureTheory PDE.Fluid.Stokes.Ball PDE.CoordinateSystems SobolevSpace.GraphSpace
open scoped RealInnerProductSpace Sobolev

/-! ### The meridional factor at the roots -/

/-- `γ_l² = l (l - 1) (l + 2)` lies outside `(lo², hi²)` (in units of `2 ^ (-80)`) for every
meridional root enclosure `(lo, hi) / 2 ^ 40` of degree `l`. -/
def meridionalGammaCheck (l : ℕ) : Bool :=
  (meridionalRootEnclosures l).all fun e ↦
    decide (l * (l - 1) * (l + 2) * 2 ^ 80 ≤ e.1 ^ 2 ∨ e.2 ^ 2 ≤ l * (l - 1) * (l + 2) * 2 ^ 80)

/-- The check holds in every degree below `100`. -/
theorem meridionalGammaCheck_eq_true : ∀ i : Fin 100, meridionalGammaCheck i = true := by
  cega [fast, batch := 10]

/-- No exact meridional root of a stored position is `γ_l`: `α² ≠ l (l - 1) (l + 2)`. -/
theorem exactRoot_sq_ne {p : ModePosition} (hp : p.column < rootCount p.kind p.degree)
    (hz : p ≠ zeroModePosition) (hk : p.kind = .meridional) :
    exactRoot p ^ 2 ≠ p.degree * (p.degree - 1) * (p.degree + 2) := by
  obtain ⟨hl1, hl, hi, -⟩ := positionIndex_lt hp hz
  obtain ⟨hlo, hhi⟩ := (exactRoot_spec hp hz).1
  set e := positionEnclosure p with he
  have hmem : e ∈ meridionalRootEnclosures p.degree := by
    have h := List.getElem_mem hi
    rw [← List.getD_eq_getElem _ (0, 0) hi] at h
    rw [he, positionEnclosure]
    rw [hk] at h ⊢
    exact h
  have hcheck := meridionalGammaCheck_eq_true ⟨p.degree, hl⟩
  simp only [meridionalGammaCheck, List.all_eq_true, decide_eq_true_eq] at hcheck
  have hc := hcheck e hmem
  have hγ : ((p.degree * (p.degree - 1) * (p.degree + 2) : ℕ) : ℝ) =
      p.degree * (p.degree - 1) * (p.degree + 2) := by
    push_cast [Nat.cast_sub hl1]
    ring
  have hlo0 : (0 : ℝ) ≤ e.1 / 2 ^ 40 := by positivity
  have hα0 : 0 < exactRoot p := hlo0.trans_lt hlo
  rw [← hγ]
  intro hsq
  rcases hc with h | h
  · have h' : ((p.degree * (p.degree - 1) * (p.degree + 2) : ℕ) : ℝ) * 2 ^ 80 ≤
        (e.1 : ℝ) ^ 2 := by exact_mod_cast h
    have hlt : (e.1 / 2 ^ 40 : ℝ) ^ 2 < exactRoot p ^ 2 := by
      have := hlo
      rw [positionLo, ← he] at this
      exact pow_lt_pow_left₀ this hlo0 two_ne_zero
    rw [div_pow, ← pow_mul] at hlt
    norm_num at hlt
    rw [hsq] at hlt
    rw [div_lt_iff₀ (by positivity)] at hlt
    linarith
  · have h' : (e.2 : ℝ) ^ 2 ≤
        ((p.degree * (p.degree - 1) * (p.degree + 2) : ℕ) : ℝ) * 2 ^ 80 := by exact_mod_cast h
    have hlt : exactRoot p ^ 2 < (e.2 / 2 ^ 40 : ℝ) ^ 2 := by
      have := hhi
      rw [positionHi, ← he] at this
      exact pow_lt_pow_left₀ this hα0.le two_ne_zero
    rw [div_pow, ← pow_mul] at hlt
    norm_num at hlt
    rw [hsq] at hlt
    rw [lt_div_iff₀ (by positivity)] at hlt
    linarith

/-! ### The trial functions as multiples of the modes -/

/-- The factor `c_i` of the even trial function over its mode. -/
def evenBasisScale (i : Fin 1257) : ℝ :=
  besselBasisScale 32 (evenMode i).kind (evenMode i).degree (evenRoot i)

/-- The factor `c_i` of the odd trial function over its mode (for `i ≠ 0`; the first odd trial
function is `e_z`). -/
def oddBasisScale (i : Fin 1260) : ℝ :=
  besselBasisScale 32 (oddMode i).kind (oddMode i).degree (oddRoot i)

/-- The even trial function is `c_i` times its mode. -/
theorem evenBasisFunction_evenRoot (i : Fin 1257) :
    evenBasisFunction i (evenRoot i) =
      evenBasisScale i • mode 32 (evenMode i).kind (evenMode i).degree (evenRoot i) :=
  besselBasis_eq_besselBasisScale_smul 32 (Or.inr (evenRoot_pos i).ne')

/-- The odd trial functions other than `e_z` are `c_i` times their modes. -/
theorem oddBasisFunction_oddRoot {i : Fin 1260} (hi : i ≠ 0) :
    oddBasisFunction i (oddRoot i) =
      oddBasisScale i • mode 32 (oddMode i).kind (oddMode i).degree (oddRoot i) :=
  besselBasis_eq_besselBasisScale_smul 32 (Or.inr (oddRoot_pos hi).ne')

/-- The factor of a trial function at a stored position other than `e_z` is nonzero. -/
theorem besselBasisScale_exactRoot_ne_zero {p : ModePosition}
    (hp : p.column < rootCount p.kind p.degree) (hz : p ≠ zeroModePosition) :
    besselBasisScale 32 p.kind p.degree (exactRoot p) ≠ 0 := by
  have hα : 0 < exactRoot p := (exactRoot_mem_Ioo hp hz).1
  cases hk : p.kind with
  | meridional =>
    exact besselBasisScale_meridional_ne_zero (by norm_num) (positionIndex_lt hp hz).1 hα.ne'
      (exactRoot_sq_ne hp hz hk)
  | azimuthal => exact (besselBasisScale_azimuthal_pos (by norm_num) hα _).ne'

/-- The even trial functions are nonzero multiples of their modes. -/
theorem evenBasisScale_ne_zero (i : Fin 1257) : evenBasisScale i ≠ 0 :=
  besselBasisScale_exactRoot_ne_zero (evenMode_inBlocks i).2 (evenMode_ne_zeroModePosition i)

/-- The odd trial functions other than `e_z` are nonzero multiples of their modes. -/
theorem oddBasisScale_ne_zero {i : Fin 1260} (hi : i ≠ 0) : oddBasisScale i ≠ 0 :=
  besselBasisScale_exactRoot_ne_zero (oddMode_inBlocks i).2 (oddMode_ne_zeroModePosition hi)

/-! ### The trial functions in the sector subspaces of `H¹(B(0, 32))³` -/

/-- The even trial function `evenBasisFunction i (evenRoot i)` as an element of the even sector
subspace `sectorSubmodule 32 false` of `H¹(B(0, 32))³`. -/
def evenBasisField (i : Fin 1257) : sectorSubmodule 32 false :=
  smoothSectorField 32 false
    (besselBasis_contDiff 32 (evenMode i).kind (evenMode i).degree (evenRoot i))
    (besselBasis_divergence_eq_zero 32 (evenMode i).kind (evenMode i).degree (evenRoot i))
    (besselBasis_isEquivariantUnderAxisRotation _ _ _ _)
    (fun x ↦ by
      rw [sectorSign, ite_eq_right Bool.false_ne_true, one_smul]
      exact evenBasisFunction_equatorialReflection i (evenRoot_pos i).ne' x)

/-- The odd trial function `oddBasisFunction i (oddRoot i)` as an element of the odd sector
subspace `sectorSubmodule 32 true` of `H¹(B(0, 32))³`; for `i = 0` it is `e_z`. -/
def oddBasisField (i : Fin 1260) : sectorSubmodule 32 true :=
  smoothSectorField 32 true
    (besselBasis_contDiff 32 (oddMode i).kind (oddMode i).degree (oddRoot i))
    (besselBasis_divergence_eq_zero 32 (oddMode i).kind (oddMode i).degree (oddRoot i))
    (besselBasis_isEquivariantUnderAxisRotation _ _ _ _)
    (fun x ↦ by
      rw [sectorSign, ite_eq_left rfl, neg_one_smul]
      exact oddBasisFunction_equatorialReflection i _ x)

/-- The energy form on `B(0, 32)` against an even trial function is `c_i` times the energy
pairing with its mode. -/
theorem sectorEnergyForm_evenBasisField {η : ℝ} (f : sectorSubmodule 32 false) (i : Fin 1257) :
    sectorEnergyForm 32 η false f (evenBasisField i) = evenBasisScale i *
      energyPairing 32 η (ballFieldsCLM 32 f)
        (mode 32 (evenMode i).kind (evenMode i).degree (evenRoot i)) := by
  rw [evenBasisField, sectorEnergyForm_smoothSectorField]
  change energyPairing 32 η (ballFieldsCLM 32 f) (evenBasisFunction i (evenRoot i)) = _
  rw [evenBasisFunction_evenRoot, energyPairing_smul]

/-- The energy form on `B(0, 32)` against an odd trial function other than `e_z` is `c_i` times
the energy pairing with its mode. -/
theorem sectorEnergyForm_oddBasisField {η : ℝ} (f : sectorSubmodule 32 true) {i : Fin 1260}
    (hi : i ≠ 0) :
    sectorEnergyForm 32 η true f (oddBasisField i) = oddBasisScale i *
      energyPairing 32 η (ballFieldsCLM 32 f)
        (mode 32 (oddMode i).kind (oddMode i).degree (oddRoot i)) := by
  rw [oddBasisField, sectorEnergyForm_smoothSectorField]
  change energyPairing 32 η (ballFieldsCLM 32 f) (oddBasisFunction i (oddRoot i)) = _
  rw [oddBasisFunction_oddRoot hi, energyPairing_smul]

/-- The energy form on `B(0, 32)` against the first odd trial function is the energy pairing
with `e_z`. -/
theorem sectorEnergyForm_oddBasisField_zero {η : ℝ} (f : sectorSubmodule 32 true) :
    sectorEnergyForm 32 η true f (oddBasisField 0) =
      energyPairing 32 η (ballFieldsCLM 32 f) zeroMode := by
  rw [oddBasisField, sectorEnergyForm_smoothSectorField]
  change energyPairing 32 η (ballFieldsCLM 32 f) (oddBasisFunction 0 (oddRoot 0)) = _
  rw [oddRoot_zero, oddBasisFunction_zero]

/-! ### The tail bounds -/

/-- **The even tail bound of the capture problem.** On `H = sectorSubmodule 32 false` with the
energy `E = sectorEnergyForm 32 η false` on the ball `B(0, 32)` (not on `evenSector ρ`), a field
`E`-orthogonal to the `1257` even trial functions satisfies
`‖f‖² ≤ (η + (100 / 32)²)⁻¹ E(f, f)`, the norm being that of `L²(B(0, 32); ℝ³)`. -/
theorem even_tail_bound {η : ℝ} (hη : 0 < η) (f : sectorSubmodule 32 false)
    (horth : ∀ i, sectorEnergyForm 32 η false f (evenBasisField i) = 0) :
    ‖ballValueCLM 32 f‖ ^ 2 ≤ (η + (100 / 32) ^ 2)⁻¹ * sectorEnergyForm 32 η false f f := by
  classical
  obtain ⟨hdiv, hsec⟩ := mem_sectorSubmodule_iff.mp f.2
  have key := tail_bound (R := 32) (cut := 100) hη (by norm_num) false
    (Finset.univ.image fun i : Fin 1257 ↦ ((evenMode i).kind, (evenMode i).degree, evenRoot i))
    ?_ (ballFieldsCLM 32 f) hdiv hsec ?_ (by simp)
  · rw [L2.integral_norm_sq_eq_norm_sq] at key
    rw [sectorEnergyForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ballValueCLM_apply, ballGradientCLM_apply]
    exact key
  · intro k l α hroot hα h100 hl hpar
    obtain ⟨i, hk, hd, hα'⟩ :=
      exists_evenRoot_eq hroot hα h100 hl (by simpa [sectorSign] using hpar)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [hk, hd, hα']⟩
  · intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
    have h := horth i
    rw [sectorEnergyForm_evenBasisField] at h
    exact (mul_eq_zero.mp h).resolve_left (evenBasisScale_ne_zero i)

/-- **The odd tail bound of the capture problem.** On `H = sectorSubmodule 32 true` with the
energy `E = sectorEnergyForm 32 η true` on the ball `B(0, 32)`, a field `E`-orthogonal to the
`1260` odd trial functions (`e_z` and the `1259` modes below `100`) satisfies
`‖f‖² ≤ (η + (100 / 32)²)⁻¹ E(f, f)`. -/
theorem odd_tail_bound {η : ℝ} (hη : 0 < η) (f : sectorSubmodule 32 true)
    (horth : ∀ i, sectorEnergyForm 32 η true f (oddBasisField i) = 0) :
    ‖ballValueCLM 32 f‖ ^ 2 ≤ (η + (100 / 32) ^ 2)⁻¹ * sectorEnergyForm 32 η true f f := by
  classical
  obtain ⟨hdiv, hsec⟩ := mem_sectorSubmodule_iff.mp f.2
  have key := tail_bound (R := 32) (cut := 100) hη (by norm_num) true
    ((Finset.univ.filter (· ≠ 0)).image fun i : Fin 1260 ↦
      ((oddMode i).kind, (oddMode i).degree, oddRoot i)) ?_ (ballFieldsCLM 32 f) hdiv hsec ?_
    fun _ ↦ by rw [← sectorEnergyForm_oddBasisField_zero]; exact horth 0
  · rw [L2.integral_norm_sq_eq_norm_sq] at key
    rw [sectorEnergyForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      ballValueCLM_apply, ballGradientCLM_apply]
    exact key
  · intro k l α hroot hα h100 hl hpar
    obtain ⟨i, hi, hk, hd, hα'⟩ :=
      exists_oddRoot_eq hroot hα h100 hl (by simpa [sectorSign] using hpar)
    exact Finset.mem_image.mpr ⟨i, by simpa using hi, by rw [hk, hd, hα']⟩
  · intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
    have hi' : i ≠ 0 := by simpa using hi
    have h := horth i
    rw [sectorEnergyForm_oddBasisField _ hi'] at h
    exact (mul_eq_zero.mp h).resolve_left (oddBasisScale_ne_zero hi')

end NavierStokes.Nonuniqueness.Ball
