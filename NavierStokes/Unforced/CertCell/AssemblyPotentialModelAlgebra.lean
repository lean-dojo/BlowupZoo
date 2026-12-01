/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialParts
public import NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrame
public import NavierStokes.Unforced.CertCell.StretchTripleBound
public import NavierStokes.Unforced.Cert.CoerciveSmoothMuDecay

/-!
# Algebra for the model stage: the stretch form as a matrix, polynomial spans, torus means

We collect three pieces of algebra for the model stage: the stretch form as a matrix, spans of
monomials `r^i z^j`, and means over time and angle. For the first,
`Breakdown.CertCell.Assembly.Internal.ModelPart.sesq_tripleMatrix` says that the sesquilinear form
of `tripleMatrix S Gω` is `modelTriple S Gω` at the parts of the second vector and the conjugate
parts of the first. The other modules of the model stage use these lemmas, among them
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelCharges`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelOrthogonal` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelPoint`.

## Motivation

The model stage treats the stretch form of a mode of the given field as a matrix of size
twelve, uses that the profiles of a cell state are polynomials, and takes means over time
and angle. This module supplies the algebra for these three points. It serves the cell layer
(question `unforced`), in the model stage of the potential stage.

## The idea

The form `modelTriple S Gω` is bilinear and symmetric in two pairs of a velocity vector and
a gradient matrix, and linear in the strain matrix `S` and the vorticity gradient matrix
`Gω`: it is `∑ S_{ij} coefS_{ij} + ∑ Gω_{jl} coefG_{jl}` with coefficients that are bilinear
in the two pairs. Its matrix in the twelve entries of a mode is `tripleMatrix S Gω`. The
space `lowSpan a b` is the span of the monomials `r^i z^j` with `i ≤ a`, `j ≤ b`; products
add the degrees and conjugation keeps the space. The mean over a period of time and over the
angle (`torusMean`) is linear on integrable functions, and the phases of distinct labels are
orthonormal for it: the mean of `|∑ phase_ι c_ι|²` is `∑ |c_ι|²`.

## Main results

* **definition** `Breakdown.CertCell.Assembly.Internal.ModelPart.tripleMatrix`: the matrix
  with entries `modelTriple S Gω` at the unit vectors of the twelve entries of a mode.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.ModelPart.sesq_tripleMatrix`: the
  sesquilinear form of `tripleMatrix S Gω` at `U`, `U'` is `modelTriple S Gω` at the velocity
  and gradient parts of `U'` and the conjugates of those of `U`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.ModelPart.modelTriple_eq_coef`:
  `modelTriple S Gω = ∑ S_{ij} coefS_{ij} + ∑ Gω_{jl} coefG_{jl}`, with the coefficient
  functions `coefS`, `coefG` of this module.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.ModelPart.modelTriple_eq_stretchTriple`,
  `Breakdown.CertCell.Assembly.Internal.ModelPart.curlGradOfSecondDeriv_preimage`: every
  matrix `Gω` is the vorticity gradient of the array `curlGradPreimage Gω`, so `modelTriple`
  is a value of the stretch form `stretchTriple`.
* **definition** `Breakdown.CertCell.Assembly.Internal.ModelPart.lowSpan`,
  `Breakdown.CertCell.Assembly.Internal.ModelPart.monoFn`: the monomial `r^i z^j` and the
  span of the monomials with `i ≤ a`, `j ≤ b`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.ModelPart.mul_mem_lowSpan`,
  `Breakdown.CertCell.Assembly.Internal.ModelPart.star_mem_lowSpan`,
  `Breakdown.CertCell.Assembly.Internal.ModelPart.basisFn_mem_lowSpan`: products lie in the
  span with the sums of the degrees, conjugates stay in the span, and the basis function
  `(j, l)` of a cell lies in `lowSpan j l`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.ModelPart.torusMean_wave_normSq`: given
  `TorusFacts` and `m ≥ 1`, the mean of `|∑ ι ∈ S, labelPhase m ι * c ι|²` is `∑ |c ι|²`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.ModelPart.torusMean_finsum`,
  `Breakdown.CertCell.Assembly.Internal.isTorusIntegrable_sum` (in
  `NavierStokes.Unforced.CertCell.AssemblyPotentialModelTorusMean`): finite sums of integrable
  functions on the torus are integrable, and the mean of the sum is the sum of the means.

There are 33 further declarations: additivity and homogeneity of `coefS` and `coefG`, the
bilinear map `tripleBil`, the expansion of a mode in unit vectors, rules for the phases
`labelPhase`, and further closure properties of integrability on the torus.

* **general lemma** `Breakdown.CertCell.Assembly.Internal.ModelPart.long_entry_integrable`, in the
  last section of the file: basic facts that several modules use. Each has its own docstring.

## Relations

The module uses `Breakdown.CertCell.Assembly.modelTriple`,
`Breakdown.CertCell.Bridge.stretchTriple` and the torus definitions of
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelTorusMean`, which it gets through
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelFrame`. Its declarations are used by
the other modules of the model stage, among them
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelCharges`,
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelOrthogonal` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelPoint`.

## What stays open

Nothing: these are lemmas of algebra and integration. The lemmas on means take the
proposition `TorusFacts` as a hypothesis; it is proved in
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelTorusMeanFacts`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

namespace ModelPart

open Bridge

def curlGradPreimage (Gω : Fin 3 → Fin 3 → ℂ) : Fin 3 × Fin 3 × Fin 3 → ℂ :=
  fun mlj => (1 / 2 : ℂ) * ∑ i : Fin 3, (alternatingSymbol i mlj.2.2 mlj.1 : ℂ) * Gω i mlj.2.1

theorem curlGradOfSecondDeriv_preimage (Gω : Fin 3 → Fin 3 → ℂ) (j l : Fin 3) :
    curlGradOfSecondDeriv (curlGradPreimage Gω) (j, l) = Gω j l := by
  fin_cases j <;> simp [curlGradOfSecondDeriv, curlGradPreimage, Fin.sum_univ_three, alternatingSymbol] <;> norm_num <;> ring

theorem modelTriple_eq_stretchTriple (S Gω : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ)
    (a' : Fin 3 → ℂ) (g' : Fin 3 × Fin 3 → ℂ) :
    modelTriple S Gω a g a' g' = stretchTriple (fun ij => S ij.1 ij.2) (curlGradPreimage Gω) a g a' g' := by
  have hc : ∀ j l, curlGradOfSecondDeriv (curlGradPreimage Gω) (j, l) = Gω j l := curlGradOfSecondDeriv_preimage Gω
  simp only [modelTriple, stretchTriple, modelBilin, stretchBilin, hc]
  simp only [Fin.sum_univ_three]
  ring


def monoFn (i j : ℕ) : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) ^ i * (p.2 : ℂ) ^ j

def lowSpan (a b : ℕ) : Submodule ℂ (ℝ × ℝ → ℂ) :=
  Submodule.span ℂ {h | ∃ i ≤ a, ∃ j ≤ b, h = monoFn i j}

theorem monoFn_mem_lowSpan {a b i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) : monoFn i j ∈ lowSpan a b :=
  Submodule.subset_span ⟨i, hi, j, hj, rfl⟩

theorem lowSpan_mono {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : lowSpan a b ≤ lowSpan a' b' := by
  apply Submodule.span_mono
  rintro h ⟨i, hi, j, hj, rfl⟩
  exact ⟨i, hi.trans ha, j, hj.trans hb, rfl⟩

theorem monoFn_mul (i j i' j' : ℕ) : monoFn i j * monoFn i' j' = monoFn (i + i') (j + j') := by
  funext p
  simp only [monoFn, Pi.mul_apply, pow_add]
  ring

theorem mul_mem_lowSpan {a b a' b' : ℕ} {g g' : ℝ × ℝ → ℂ} (hg : g ∈ lowSpan a b) (hg' : g' ∈ lowSpan a' b') :
    g * g' ∈ lowSpan (a + a') (b + b') := by
  have h := Submodule.mul_mem_mul hg hg'
  rw [lowSpan, lowSpan, Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro h ⟨x, ⟨i, hi, j, hj, rfl⟩, y, ⟨i', hi', j', hj', rfl⟩, rfl⟩
  simp only [monoFn_mul]
  exact monoFn_mem_lowSpan (Nat.add_le_add hi hi') (Nat.add_le_add hj hj')

theorem star_mem_lowSpan {a b : ℕ} {g : ℝ × ℝ → ℂ} (hg : g ∈ lowSpan a b) :
    (fun p => star (g p)) ∈ lowSpan a b := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, j, hj, rfl⟩ := hx
    have e : (fun p => star (monoFn i j p)) = monoFn i j := by
      funext p
      simp [monoFn]
    rw [e]
    exact monoFn_mem_lowSpan hi hj
  | zero =>
    have e : (fun p : ℝ × ℝ => star ((0 : ℝ × ℝ → ℂ) p)) = 0 := by
      funext p
      simp
    rw [e]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have e : (fun p => star ((x + y) p)) = (fun p => star (x p)) + (fun p => star (y p)) := by
      funext p
      simp
    rw [e]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have e : (fun p => star ((c • x) p)) = (star c) • (fun p => star (x p)) := by
      funext p
      simp
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem radialPoly_mem_lowSpan (B : CellCert.CellAnalysis.CellBases) (j : ℕ) :
    (fun p : ℝ × ℝ => ((B.radialPoly j p.1 : ℝ) : ℂ)) ∈ lowSpan j 0 := by
  have e : (fun p : ℝ × ℝ => ((B.radialPoly j p.1 : ℝ) : ℂ))
      = ∑ i ∈ Finset.range (j + 1), ((B.radialCoef j i : ℝ) : ℂ) • monoFn i 0 := by
    funext p
    simp [CellCert.CellAnalysis.CellBases.radialPoly, monoFn, Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (monoFn_mem_lowSpan ?_ le_rfl)
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)

theorem heightPoly_mem_lowSpan (B : CellCert.CellAnalysis.CellBases) (l : ℕ) :
    (fun p : ℝ × ℝ => ((B.heightPoly l p.2 : ℝ) : ℂ)) ∈ lowSpan 0 l := by
  have e : (fun p : ℝ × ℝ => ((B.heightPoly l p.2 : ℝ) : ℂ))
      = ∑ i ∈ Finset.range (l + 1), ((B.heightCoef l i : ℝ) : ℂ) • monoFn 0 i := by
    funext p
    simp [CellCert.CellAnalysis.CellBases.heightPoly, monoFn, Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (monoFn_mem_lowSpan le_rfl ?_)
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)

theorem basisFn_mem_lowSpan (B : CellCert.CellAnalysis.CellBases) (j l : ℕ) :
    (fun p : ℝ × ℝ => ((CellCert.CellEnergy.basisFn B j l p : ℝ) : ℂ)) ∈ lowSpan j l := by
  have h := mul_mem_lowSpan (radialPoly_mem_lowSpan B j) (heightPoly_mem_lowSpan B l)
  simp only [Nat.add_zero, Nat.zero_add] at h
  convert h using 1
  funext p
  simp [CellCert.CellEnergy.basisFn]


def coefS (_a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (_a' : Fin 3 → ℂ) (g' : Fin 3 × Fin 3 → ℂ) (i j : Fin 3) : ℂ :=
  -(curlOfGrad g i * curlOfGrad g' j + curlOfGrad g' i * curlOfGrad g j) / 2

def coefG (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (a' : Fin 3 → ℂ) (g' : Fin 3 × Fin 3 → ℂ) (j l : Fin 3) : ℂ :=
  (a l * curlOfGrad g' j + a' l * curlOfGrad g j) / 2
    + (1 / 4 : ℂ) * ∑ i : Fin 3, ∑ n : Fin 3, (alternatingSymbol i l n : ℂ) * (g (i, j) * a' n + g' (i, j) * a n)

/-- The form `modelTriple S Gω a g a' g'` is linear in `S` and `Gω`: it equals `∑ S_{ij} coefS_{ij}`
plus `∑ Gω_{jl} coefG_{jl}`. The coefficients `coefS a g a' g'` and `coefG a g a' g'` depend on the
amplitudes alone. -/
theorem modelTriple_eq_coef (S Gω : Fin 3 → Fin 3 → ℂ) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ)
    (a' : Fin 3 → ℂ) (g' : Fin 3 × Fin 3 → ℂ) :
    modelTriple S Gω a g a' g'
      = ∑ i : Fin 3, ∑ j : Fin 3, S i j * coefS a g a' g' i j + ∑ j : Fin 3, ∑ l : Fin 3, Gω j l * coefG a g a' g' j l := by
  simp only [modelTriple, modelBilin, coefS, coefG, Fin.sum_univ_three]
  ring



theorem coefS_add_left (a a' : Fin 3 → ℂ) (g g' : Fin 3 × Fin 3 → ℂ) (b : Fin 3 → ℂ) (h : Fin 3 × Fin 3 → ℂ) (i j : Fin 3) :
    coefS (a + a') (g + g') b h i j = coefS a g b h i j + coefS a' g' b h i j := by
  simp only [coefS, curlOfGrad_add]
  ring

theorem coefS_add_right (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (b b' : Fin 3 → ℂ) (h h' : Fin 3 × Fin 3 → ℂ) (i j : Fin 3) :
    coefS a g (b + b') (h + h') i j = coefS a g b h i j + coefS a g b' h' i j := by
  simp only [coefS, curlOfGrad_add]
  ring

theorem coefS_smul_left (c : ℂ) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (b : Fin 3 → ℂ) (h : Fin 3 × Fin 3 → ℂ) (i j : Fin 3) :
    coefS (c • a) (c • g) b h i j = c * coefS a g b h i j := by
  simp only [coefS, curlOfGrad_smul]
  ring

theorem coefS_smul_right (c : ℂ) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (b : Fin 3 → ℂ) (h : Fin 3 × Fin 3 → ℂ) (i j : Fin 3) :
    coefS a g (c • b) (c • h) i j = c * coefS a g b h i j := by
  simp only [coefS, curlOfGrad_smul]
  ring

theorem coefG_add_left (a a' : Fin 3 → ℂ) (g g' : Fin 3 × Fin 3 → ℂ) (b : Fin 3 → ℂ) (h : Fin 3 × Fin 3 → ℂ) (j l : Fin 3) :
    coefG (a + a') (g + g') b h j l = coefG a g b h j l + coefG a' g' b h j l := by
  simp only [coefG, curlOfGrad_add, Pi.add_apply, Fin.sum_univ_three]
  ring

theorem coefG_add_right (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (b b' : Fin 3 → ℂ) (h h' : Fin 3 × Fin 3 → ℂ) (j l : Fin 3) :
    coefG a g (b + b') (h + h') j l = coefG a g b h j l + coefG a g b' h' j l := by
  simp only [coefG, curlOfGrad_add, Pi.add_apply, Fin.sum_univ_three]
  ring

theorem coefG_smul_left (c : ℂ) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (b : Fin 3 → ℂ) (h : Fin 3 × Fin 3 → ℂ) (j l : Fin 3) :
    coefG (c • a) (c • g) b h j l = c * coefG a g b h j l := by
  simp only [coefG, curlOfGrad_smul, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

theorem coefG_smul_right (c : ℂ) (a : Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (b : Fin 3 → ℂ) (h : Fin 3 × Fin 3 → ℂ) (j l : Fin 3) :
    coefG a g (c • b) (c • h) j l = c * coefG a g b h j l := by
  simp only [coefG, curlOfGrad_smul, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

def tripleBil (S Gω : Fin 3 → Fin 3 → ℂ) :
    ((Fin 3 → ℂ) × (Fin 3 × Fin 3 → ℂ)) →ₗ[ℂ] ((Fin 3 → ℂ) × (Fin 3 × Fin 3 → ℂ)) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => modelTriple S Gω x.1 x.2 y.1 y.2)
    (fun x x' y => by
      simp only [modelTriple_eq_coef, Prod.fst_add, Prod.snd_add, coefS_add_left, coefG_add_left, mul_add]
      simp only [Finset.sum_add_distrib]
      ring)
    (fun c x y => by
      simp only [modelTriple_eq_coef, Prod.smul_fst, Prod.smul_snd, coefS_smul_left, coefG_smul_left, smul_eq_mul]
      simp only [mul_add, Finset.mul_sum, mul_left_comm c])
    (fun x y y' => by
      simp only [modelTriple_eq_coef, Prod.fst_add, Prod.snd_add, coefS_add_right, coefG_add_right, mul_add]
      simp only [Finset.sum_add_distrib]
      ring)
    (fun c x y => by
      simp only [modelTriple_eq_coef, Prod.smul_fst, Prod.smul_snd, coefS_smul_right, coefG_smul_right, smul_eq_mul]
      simp only [mul_add, Finset.mul_sum, mul_left_comm c])

theorem tripleBil_apply (S Gω : Fin 3 → Fin 3 → ℂ) (x y : (Fin 3 → ℂ) × (Fin 3 × Fin 3 → ℂ)) :
    tripleBil S Gω x y = modelTriple S Gω x.1 x.2 y.1 y.2 := rfl


/-- The matrix with entries `modelTriple S Gω` at the unit vectors of the twelve entries of a mode.
-/
def tripleMatrix (S Gω : Fin 3 → Fin 3 → ℂ) : Matrix (Fin 12) (Fin 12) ℂ :=
  fun i j => modelTriple S Gω (velOf (Pi.single j 1)) (gradOf (Pi.single j 1)) (star (velOf (Pi.single i 1)))
    (star (gradOf (Pi.single i 1)))

def vgOf (U : Fin 12 → ℂ) : (Fin 3 → ℂ) × (Fin 3 × Fin 3 → ℂ) := (velOf U, gradOf U)

def svgOf (U : Fin 12 → ℂ) : (Fin 3 → ℂ) × (Fin 3 × Fin 3 → ℂ) := (star (velOf U), star (gradOf U))

theorem vgOf_eq_sum (U : Fin 12 → ℂ) : vgOf U = ∑ j, U j • vgOf (Pi.single j 1) := by
  refine Prod.ext ?_ ?_
  · funext a
    simp [vgOf, velOf, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · funext ab
    simp [vgOf, gradOf, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem svgOf_eq_sum (U : Fin 12 → ℂ) : svgOf U = ∑ i, (starRingEnd ℂ) (U i) • svgOf (Pi.single i 1) := by
  refine Prod.ext ?_ ?_
  · funext a
    simp [svgOf, velOf, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · funext ab
    simp [svgOf, gradOf, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

/-- The form `modelTriple S Gω` has the matrix `tripleMatrix S Gω` in the twelve entries of a mode.
For all `U`, `U'`, the sesquilinear form `matrixSesq (tripleMatrix S Gω) U U'` equals
`modelTriple S Gω` at the velocity and gradient parts of `U'` and the conjugates of those of `U`.
The proof expands `U'` and the conjugate of `U` in the unit vectors and uses that `modelTriple S Gω`
is bilinear, in the form of `Breakdown.CertCell.Assembly.Internal.ModelPart.tripleBil`. -/
theorem sesq_tripleMatrix (S Gω : Fin 3 → Fin 3 → ℂ) (U U' : Fin 12 → ℂ) :
    CellCert.CellEnergy.matrixSesq (tripleMatrix S Gω) U U'
      = modelTriple S Gω (velOf U') (gradOf U') (star (velOf U)) (star (gradOf U)) := by
  have h : modelTriple S Gω (velOf U') (gradOf U') (star (velOf U)) (star (gradOf U))
      = tripleBil S Gω (vgOf U') (svgOf U) := rfl
  rw [h, vgOf_eq_sum U', svgOf_eq_sum U]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  simp only [CellCert.CellEnergy.matrixSesq, tripleMatrix]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [tripleBil_apply]
  simp only [vgOf, svgOf]
  ring


section Torus

open Bridge.Internal.MeanStretch Coercive.Internal.ModeRotation

theorem conj_mul_labelPhase (m : ℕ) (ι ι' : ℤ × ℤ) (τ φ : ℝ) :
    (starRingEnd ℂ) (labelPhase m ι τ φ) * labelPhase m ι' τ φ = (starRingEnd ℂ) (labelPhase m (ι - ι') τ φ) := by
  unfold labelPhase labelTime labelAzimuth
  rw [← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

theorem torusMean_zero : torusMean (fun _ _ => (0 : ℂ)) = 0 := by
  simp [torusMean]

theorem torusIntegrable_sub {f g : ℝ → ℝ → ℂ} (hf : IsTorusIntegrable f) (hg : IsTorusIntegrable g) :
    IsTorusIntegrable (fun τ φ => f τ φ - g τ φ) := Integrable.sub hf hg

theorem torusIntegrable_const_mul (c : ℂ) {f : ℝ → ℝ → ℂ} (hf : IsTorusIntegrable f) :
    IsTorusIntegrable (fun τ φ => c * f τ φ) := Integrable.const_mul hf c

theorem torusMean_finsum (hT : TorusFacts) {σ : Type*} (S : Finset σ) (f : σ → ℝ → ℝ → ℂ)
    (hf : ∀ s ∈ S, IsTorusIntegrable (f s)) :
    torusMean (fun τ φ => ∑ s ∈ S, f s τ φ) = ∑ s ∈ S, torusMean (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [torusMean_zero]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hT.add _ _ (hf a (Finset.mem_insert_self a S))
      (isTorusIntegrable_sum S f fun s hs => hf s (Finset.mem_insert_of_mem hs))]
    rw [ih fun s hs => hf s (Finset.mem_insert_of_mem hs)]

theorem torusIntegrable_of_continuous (hT : TorusFacts) {f : ℝ → ℝ → ℂ} (hf : Continuous (fun z : ℝ × ℝ => f z.1 z.2))
    (C : ℝ) (hC : ∀ τ φ, ‖f τ φ‖ ≤ C) : IsTorusIntegrable f :=
  hT.bounded f hf.aestronglyMeasurable ⟨C, fun τ φ _ _ _ _ => hC τ φ⟩

/-- If `TorusFacts` holds and `m ≥ 1`, the mean over time and angle of
`|∑ ι ∈ S, labelPhase m ι τ φ * c ι|²` is `∑ ι ∈ S, |c ι|²`. Here `S` is a finite set of labels, the
mean is `torusMean`, and `TorusFacts` is a structure of seven propositions on that mean. -/
theorem torusMean_wave_normSq (hT : TorusFacts) {m : ℕ} (hm : 1 ≤ m) (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) :
    torusMean (fun τ φ => (((‖∑ ι ∈ S, labelPhase m ι τ φ * c ι‖ ^ 2 : ℝ)) : ℂ)) = ∑ ι ∈ S, ((‖c ι‖ ^ 2 : ℝ) : ℂ) := by
  classical
  have hpt : ∀ τ φ, (((‖∑ ι ∈ S, labelPhase m ι τ φ * c ι‖ ^ 2 : ℝ)) : ℂ)
      = ∑ ι ∈ S, ∑ ι' ∈ S, ((starRingEnd ℂ) (c ι) * c ι') * (starRingEnd ℂ) (labelPhase m (ι - ι') τ φ) := by
    intro τ φ
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ι _ => Finset.sum_congr rfl fun ι' _ => ?_
    rw [← conj_mul_labelPhase, map_mul]
    ring
  simp only [hpt]
  have hint : ∀ ι ι' : ℤ × ℤ, IsTorusIntegrable
      (fun τ φ => ((starRingEnd ℂ) (c ι) * c ι') * (starRingEnd ℂ) (labelPhase m (ι - ι') τ φ)) := by
    intro ι ι'
    refine torusIntegrable_of_continuous hT ?_ (‖c ι‖ * ‖c ι'‖) fun τ φ => ?_
    · exact continuous_const.mul (Complex.continuous_conj.comp (labelPhase_continuous m (ι - ι')))
    · rw [norm_mul, Complex.norm_conj, norm_labelPhase, mul_one, norm_mul, Complex.norm_conj]
  rw [torusMean_finsum hT S _ fun ι _ => isTorusIntegrable_sum S _ fun ι' _ => hint ι ι']
  refine Finset.sum_congr rfl fun ι hι => ?_
  rw [torusMean_finsum hT S _ fun ι' _ => hint ι ι']
  simp only [torusMean_const_mul, hT.label_mean m hm]
  rw [Finset.sum_eq_single ι]
  · simp [sub_self, Complex.conj_mul']
  · intro ι' _ hne
    have : ι - ι' ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    simp [this]
  · intro h
    exact absurd hι h

end Torus

end ModelPart

end Internal

end Assembly

end CertCell

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell.Assembly.Internal.ModelPart

open MeasureTheory in
/-- Let `S`, `Gω : ℝ → ℝ → Fin 3 → Fin 3 → ℂ` have torus-integrable entries (`IsTorusIntegrable`).
Then each entry `(τ, φ) ↦ tripleMatrix (S τ φ) (Gω τ φ) i j` of the `12 × 12` matrix is torus
integrable. The entry is a finite sum of entries of `S` and of `Gω` times constants. -/
theorem long_entry_integrable (S Gω : ℝ → ℝ → Fin 3 → Fin 3 → ℂ)
    (hS : ∀ a b, IsTorusIntegrable (fun τ φ => S τ φ a b)) (hG : ∀ a b, IsTorusIntegrable (fun τ φ => Gω τ φ a b))
    (i j : Fin 12) : IsTorusIntegrable (fun τ φ => tripleMatrix (S τ φ) (Gω τ φ) i j) := by
  simp only [tripleMatrix, modelTriple_eq_coef]
  refine Internal.torusIntegrable_add (isTorusIntegrable_sum _ _ fun a _ => isTorusIntegrable_sum _ _ fun b _ => ?_)
    (isTorusIntegrable_sum _ _ fun a _ => isTorusIntegrable_sum _ _ fun b _ => ?_)
  · exact Integrable.mul_const (hS a b) _
  · exact Integrable.mul_const (hG a b) _

end Breakdown.CertCell.Assembly.Internal.ModelPart
