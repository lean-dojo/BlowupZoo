/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.EnergyRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.RowData

/-!
# The energy rows of odd fields as programs of two stages

At a `β` node each of the twelve weighted tables of the mass and gradient pairings of an odd field
is, up to a factor `±1/s` or `±1/(2s)`, a combination `∑_{(v, f)} ∑_l H^{(v)}_l(β) K^{(f)}_l` of
nine first-stage vectors and eight families of angular rows (`energyCore`):

* the first-stage vectors `v = 3 src + tr` pair a source (radial, polar stencil, swirl, read in the
  odd cosines with `cFormOf`) with a transform (`cosMode`, `cosModeTan`, twice
  `cosModeWeighted`): `energyStageOne`;
* the families are the angular rows of
  `NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.AngularLaurent`, the polar ones divided by
  `-2μ_l`: `energyFamily`;
* the terms of each table are `energyTerms`.

`massLaurent_eq_energyCore` and `gradientLaurent_eq_energyCore` identify these programs with the
rows of `NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.RowForms`, so the mass and gradient node
sums are sums over the `β` nodes of Gram values of `energyCore` with the weights `energyWeight`
(`massNodeSum_eq_energyCore`, `gradientNodeSum_eq_energyCore`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis Finset FiniteRank FiniteRank.OddCoefficients
open CAS.Analysis

variable {M L : ℕ}

/-- `μ_l = (2l+1)(2l+2)`. -/
def angularMu (l : ℕ) : ℝ := (2 * (l : ℝ) + 1) * (2 * (l : ℝ) + 2)

/-- The transforms of the first stage: the modes, `tan β` times the modes, twice the weighted
transform. -/
def energyTransform : ℕ → ℕ → ℝ → ℝ
  | 0 => cosMode
  | 1 => cosModeTan
  | _ => fun m β ↦ 2 * cosModeWeighted m β

/-- The nine first-stage vectors `v = 3 src + tr` at `β`. -/
def energyStageOne (B : OddCoefficients M L) (v : ℕ) (l : Fin L) (β : ℝ) : ℝ :=
  match v / 3 with
  | 0 => ∑ m ∈ range (M + 1), cFormOf l (fun k ↦ B.radial k l) m * energyTransform (v % 3) m β
  | 1 => ∑ m ∈ range (M + 2), cFormOf l (fun k : Fin (M + 1) ↦
      polarStencil l (fun k ↦ B.radial k l) k) m * energyTransform (v % 3) m β
  | _ => ∑ m ∈ range (M + 1), cFormOf 1 (fun k ↦ B.swirl k l) m * energyTransform (v % 3) m β

/-- The eight families of angular rows. -/
def energyFamily (L f : ℕ) (l : Fin L) : ℕ → ℝ :=
  match f with
  | 0 => scalarLaurent L l
  | 1 => polarLaurent L l
  | 2 => fun t ↦ -(2 * angularMu l)⁻¹ * polarLaurent L l t
  | 3 => fun t ↦ -(2 * angularMu l)⁻¹ * polarDerivLaurent L l t
  | 4 => fun t ↦ -(2 * angularMu l)⁻¹ * polarQuotientLaurent L l t
  | 5 => swirlLaurent L l
  | 6 => swirlDerivLaurent L l
  | _ => swirlQuotientLaurent L l

/-- The terms `(v, f)` of the twelve tables: the three weighted velocities, then the weighted
derivatives in the order `(0,0), (1,0), (2,0), (0,1), (0,2), (1,1), (2,1), (1,2), (2,2)`. -/
def energyTerms : ℕ → List (ℕ × ℕ)
  | 0 => [(1, 0)]
  | 1 => [(4, 2)]
  | 2 => [(7, 5)]
  | 3 => [(2, 0)]
  | 4 => [(5, 2)]
  | 5 => [(8, 5)]
  | 6 => [(0, 1), (3, 2)]
  | 7 => [(6, 5)]
  | 8 => [(3, 3), (0, 0)]
  | 9 => [(6, 6)]
  | 10 => [(6, 7)]
  | _ => [(0, 0), (3, 4)]

/-- The row of table `c` at `β`. -/
def energyCore (B : OddCoefficients M L) (c : ℕ) (β : ℝ) (t : ℕ) : ℝ :=
  ((energyTerms c).map fun x ↦ ∑ l : Fin L,
    energyStageOne B x.1 l β * energyFamily L x.2 l t).sum

/-- The factor relating table `c` of the gradient pairing to its program. -/
def energyFactor (s : ℝ) (c : ℕ) : ℝ :=
  match c with
  | 3 => 1 / (2 * s)
  | 4 => 1 / (2 * s)
  | 5 => 1 / (2 * s)
  | 6 => -(1 / s)
  | 7 => -(1 / s)
  | 8 => 1 / s
  | 9 => 1 / s
  | 10 => -(1 / s)
  | _ => 1 / s

/-- The program index of the weighted derivative table `(i, j)`. -/
def gradientIndex : Fin 3 → Fin 3 → ℕ
  | 0, 0 => 3
  | 1, 0 => 4
  | 2, 0 => 5
  | 0, 1 => 6
  | 0, 2 => 7
  | 1, 1 => 8
  | 2, 1 => 9
  | 1, 2 => 10
  | 2, 2 => 11

section

variable (B : OddCoefficients M L)

private theorem energyStageOne_radial (tr : ℕ) (htr : tr < 3) (l : Fin L) (β : ℝ) :
    energyStageOne B tr l β = B.radialRowOf (energyTransform tr) l β := by
  rw [radialRowOf_eq_cForm, energyStageOne, Nat.div_eq_of_lt htr, Nat.mod_eq_of_lt htr]
  rfl

private theorem energyStageOne_polar (tr : ℕ) (htr : tr < 3) (l : Fin L) (β : ℝ) :
    energyStageOne B (3 + tr) l β = -(2 * angularMu l) * B.polarRowOf (energyTransform tr) l β := by
  rw [polarRowOf_eq_cForm, energyStageOne, show (3 + tr) / 3 = 1 by omega,
    show (3 + tr) % 3 = tr by omega, angularMu]
  have h : (2 * ((2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2))) ≠ 0 := by positivity
  field_simp

private theorem energyStageOne_swirl (tr : ℕ) (htr : tr < 3) (l : Fin L) (β : ℝ) :
    energyStageOne B (6 + tr) l β = B.swirlRowOf (energyTransform tr) l β := by
  rw [swirlRowOf_eq_cForm, energyStageOne, show (6 + tr) / 3 = 2 by omega,
    show (6 + tr) % 3 = tr by omega]
  rfl

private theorem radialRowOf_two_mul (l : Fin L) (β : ℝ) :
    B.radialRowOf (energyTransform 2) l β = 2 * B.radialRowOf cosModeWeighted l β := by
  simp only [radialRowOf, energyTransform, oddModeOf, mul_sum]
  exact sum_congr rfl fun m _ ↦ by split_ifs <;> ring

private theorem polarRowOf_two_mul (l : Fin L) (β : ℝ) :
    B.polarRowOf (energyTransform 2) l β = 2 * B.polarRowOf cosModeWeighted l β := by
  simp only [polarRowOf, energyTransform, oddModeOf, mul_sum]
  exact sum_congr rfl fun m _ ↦ by split_ifs <;> ring

private theorem swirlRowOf_two_mul (l : Fin L) (β : ℝ) :
    B.swirlRowOf (energyTransform 2) l β = 2 * B.swirlRowOf cosModeWeighted l β := by
  simp only [swirlRowOf, energyTransform, oddModeOf, mul_sum]
  exact sum_congr rfl fun m _ ↦ by split_ifs <;> ring

private theorem polar_family (l : Fin L) (x : ℝ) (row : ℕ → ℝ) (t : ℕ) :
    -(2 * angularMu l) * x * (-(2 * angularMu l)⁻¹ * row t) = x * row t := by
  have h : 2 * angularMu l ≠ 0 := by unfold angularMu; positivity
  rw [show -(2 * angularMu l) * x * (-(2 * angularMu l)⁻¹ * row t) =
    (2 * angularMu l) * (2 * angularMu l)⁻¹ * (x * row t) by ring, mul_inv_cancel₀ h, one_mul]

/-- The weighted velocity rows are the programs `0, 1, 2`. -/
theorem massLaurent_eq_energyCore (k : Fin 3) (β : ℝ) :
    B.massLaurent k β = energyCore B k β := by
  funext t
  fin_cases k
  · simp only [massLaurent, energyCore, energyTerms, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, rowCombination, energyFamily]
    exact sum_congr rfl fun l _ ↦ by rw [energyStageOne_radial B 1 (by norm_num)]; rfl
  · simp only [massLaurent, energyCore, energyTerms, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, rowCombination, energyFamily]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [show (4 : ℕ) = 3 + 1 from rfl, energyStageOne_polar B 1 (by norm_num), polar_family]
    rfl
  · simp only [massLaurent, energyCore, energyTerms,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, rowCombination,
      energyFamily]
    exact sum_congr rfl fun l _ ↦ by
      rw [show (7 : ℕ) = 6 + 1 from rfl, energyStageOne_swirl B 1 (by norm_num)]; rfl

/-- The polar terms with their family factor. -/
private theorem energyStageOne_polar_mul (tr : ℕ) (htr : tr < 3) (l : Fin L) (β y : ℝ) :
    energyStageOne B (3 + tr) l β * (-(2 * angularMu l)⁻¹ * y) =
      B.polarRowOf (energyTransform tr) l β * y := by
  rw [energyStageOne_polar B tr htr]
  exact polar_family l _ (fun _ ↦ y) 0

/-- The weighted derivative rows are the programs `3, …, 11` times their factors. -/
theorem gradientLaurent_eq_energyCore (i j : Fin 3) (β : ℝ) :
    B.gradientLaurent i j β = fun t ↦
      energyFactor B.scale (gradientIndex i j) * energyCore B (gradientIndex i j) β t := by
  funext t
  have e0 := energyStageOne_radial B 0 (by norm_num)
  have e2 := energyStageOne_radial B 2 (by norm_num)
  have e6 := energyStageOne_swirl B 0 (by norm_num)
  have e8 := energyStageOne_swirl B 2 (by norm_num)
  have p0 := energyStageOne_polar_mul B 0 (by norm_num)
  have p2 := energyStageOne_polar_mul B 2 (by norm_num)
  simp only [Nat.add_zero, show 6 + 2 = 8 from rfl, show 3 + 2 = 5 from rfl]
    at e0 e2 e6 e8 p0 p2
  fin_cases i <;> fin_cases j <;>
    simp only [gradientLaurent, gradientIndex, energyFactor, energyCore, energyTerms,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, rowCombination,
      energyFamily, Pi.add_apply, mul_sum, ← sum_add_distrib, mul_add] <;>
    refine sum_congr rfl fun l _ ↦ ?_ <;>
    simp only [e0, e2, e6, e8, p0, p2] <;>
    (try simp only [radialRowOf_two_mul, polarRowOf_two_mul, swirlRowOf_two_mul]) <;>
    (try simp only [energyTransform]) <;>
    ring

end

/-- Scaling the two Laurent coefficient rows scales their sine-rule moment pairing by the product of
the scalars, for either trigonometric type. -/
theorem laurentGram_smul (isCos : Bool) (T : ℕ) (a b : ℝ) (φ ψ : ℕ → ℝ) :
    laurentGram isCos T (fun t ↦ a * φ t) (fun t ↦ b * ψ t) = a * b * laurentGram isCos T φ ψ := by
  unfold laurentGram
  rw [mul_left_comm]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

/-- The mass node sum as Gram values of the programs `0, 1, 2`. -/
theorem massNodeSum_eq_energyCore (B B' : OddCoefficients M L) {N P : ℕ} (hP : 0 < P)
    (hLP : 2 * L ≤ P) :
    B.massNodeSum B' N P = ∑ j : Fin (N + 1), quarterTrapezoidWeight N j *
      ∑ k : Fin 3, laurentGram (massIsCos k) (2 * L) (energyCore B k (j * Real.pi / (2 * N)))
        (energyCore B' k (j * Real.pi / (2 * N))) := by
  rw [B.massNodeSum_eq_laurentGram B' hP hLP]
  simp only [massLaurent_eq_energyCore]

/-- The gradient node sum as Gram values of the programs `3, …, 11` with the weights
`energyFactor s c ^ 2`, for fields of one scale. -/
theorem gradientNodeSum_eq_energyCore (B B' : OddCoefficients M L) (hss : B'.scale = B.scale)
    {N P : ℕ} (hP : 0 < P) (hLP : 2 * L ≤ P) :
    B.gradientNodeSum B' N P = ∑ j : Fin (N + 1), quarterTrapezoidWeight N j *
      ∑ c : Fin 3 × Fin 3, energyFactor B.scale (gradientIndex c.1 c.2) ^ 2 *
        laurentGram (gradientIsCos c.1 c.2) (2 * L)
          (energyCore B (gradientIndex c.1 c.2) (j * Real.pi / (2 * N)))
          (energyCore B' (gradientIndex c.1 c.2) (j * Real.pi / (2 * N))) := by
  rw [B.gradientNodeSum_eq_laurentGram B' hP hLP]
  simp only [gradientLaurent_eq_energyCore, laurentGram_smul, hss, sq]

end NavierStokes.Nonuniqueness.Determinant
