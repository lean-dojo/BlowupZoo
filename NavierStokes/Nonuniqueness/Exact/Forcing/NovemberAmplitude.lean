/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.NovemberFieldRows
public import NavierStokes.Nonuniqueness.Ball.QGram.GramAmplitude
import FloatLib.Tactic.Interval

/-!
# The amplitudes and the rates of the fields of a sector, with the November data

## Motivation

An entry `∫_Ω ⟪Q ψ̄_a, Q ψ̄_b⟫` of the Gram matrix behind (4.84) of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, p. 43) is computed by a radial rule. The remainder of the
rule is `2π A_a A_b c`, where `A_a` is the amplitude of the combination `ψ̄_a` of ball modes and
the constant `c` needs a bound of the rates of the modes. How large are the amplitudes of the
retained eigenfunctions of `eig.mat`, and the rates of the modes they are made of?

## The idea

Level 8 bounds the amplitude of a combination `∑_k C_k ψ_k` by `∑_k |C_k| T_k`, where `T_k` is
the sum of the amplitudes of the radial factors of mode `k` times `√(l_k + 1)`. For a mode that
passes level 8's check, `T_k ≤ √(2/π) (1 + 2⁻⁶³) W_k A_k (l_k + 1) / 2⁸⁴` with the stored weight
`W_k` and the stored amplitude bound `A_k` of the mode. A coordinate within `δ` of a numerator
`N_k` over `2⁹⁶` has `|C_k| ≤ |N_k| / 2⁹⁶ + δ`. So the amplitude is at most

`√(2/π) (1 + 2⁻⁶³) (s₂ + δ s₃)`,

when `s₂ · 2¹⁸⁰` bounds `∑_k |N_k| W_k A_k (l_k + 1)` and `s₃ · 2⁸⁴` bounds
`∑_k W_k A_k (l_k + 1)`. These are the second and the third sum that the kernel has checked for
the rows of the fields, so nothing new is computed.

The rate `(l + |α|) / 32` of a mode needs no table: the check of a mode has `l ≤ 96` and a stored
root at most `100`, and the exact root is within `2⁻⁶⁴` of the stored one, so the rate is at most
`25/4`.

The statements about Bessel fields take the kinds, the degrees and the roots of the modes as
three functions next to the sector, with equations to the stored modes. The reason is level 8's
tables. The kind of a stored mode is read from a packed table, and `BasisParameters` and the
Bessel fields are defined by cases on the kind. A statement such as
`BasisParameters (𝒮.mode k).kind …` for level 8's stored table can be proved but not used: for a
variable `k`, reducing it to weak head normal form evaluates the lookup and runs out of
recursion depth. Level 8's own tables `evenMode`, `oddMode` of kinds and degrees do not have
this defect, and its statements about Bessel fields are written with them. The instances here
are written with them too.

## Main results

* `RowSector.combinationFrame_eq` (scope: all sectors, all tables of kinds, degrees and roots
  that agree with the sector, all tables of coordinates): the frame components
  `RowSector.frame` are level 8's `combinationFrame`.
* `radialModeCheck_numerator_le`, `basisRadialRate_le_of_check` (scope: all stored modes that
  pass the check, all roots within `2⁻⁶⁴` of the stored one): the stored root is at most `100`
  and the rate is at most `25/4`.
* `RowSector.Valid.rate_le`, `RowSector.Valid.rate_add_le` (scope: all valid sectors): the rate
  of every mode is at most `25/4`, and the rates of two modes add up to at most `25/2`.
  `RowSector.Valid.rate_le_of`, `RowSector.Valid.rate_add_le_of`: the same for tables of
  degrees and roots that agree with the sector.
* `RowSector.Valid.modeAmplitude_le` (scope: all valid sectors, all tables that agree with
  them): the bound of `T_k`.
* `sum_abs_mul_amplitude_le` (scope: all families of real numbers): the arithmetic of the sum.
* `RowSector.Valid.fieldAmplitude_le` (scope: all valid sectors, all tables of kinds, degrees
  and roots that agree with them and are parameters of Bessel fields, all tables of numerators,
  all coordinates within `δ` of them, all bounds of the two sums): the amplitude of a field.
* `evenRows_mode`, `evenRows_root`, `evenRows_kind`, `evenRows_degree` and their odd twins (two
  examples): level 8's two sectors agree with its tables `evenMode`, `evenRoot`, `oddMode`,
  `oddRoot`.
* `evenMode_rate_add_le`, `oddMode_rate_add_le` (two examples): the rates of two modes of level
  8's sectors add up to at most `25/2`.
* `evenPsiFun_eq`, `oddPsiFun_eq` (one example each): the smooth functions of the retained
  eigenfunctions of the November data as combinations of Bessel fields.
* `evenPsi_combinationFrame_eq`, `oddPsi_combinationFrame_eq` (one example each): their frame
  components `evenRows.frame evenCoeff`, `oddRows.frame oddCoeff` are level 8's
  `combinationFrame` with level 8's tables.
* `evenPsi_gramAmplitude_le`, `oddPsi_gramAmplitude_le` (one example each): the amplitudes of
  the retained eigenfunctions of the November data are at most `4500` (even) and `1030` (odd).

## Relations

`gramAmplitude`, `gramAmplitude_le`, `combinationFrame` are level 8's
(`Ball/QGram/GramIntegrand.lean`), and so is the bound of one mode, `radialModeAmplitude_le`
(`Ball/QGram/GramAmplitude.lean`). Level 8's `evenGramAmplitude_le` and `oddGramAmplitude_le`
there are the same argument for its own eigenvectors, which are exact on the grid (`δ = 0`) and
carry the factor `(4π)^(-1/2)`; they are not derived from `fieldAmplitude_le` here. The
parameters of the Bessel fields of the two sectors are level 8's `basisParameters_evenRoot`,
`basisParameters_oddRoot` (`Ball/RootBasisParameters.lean`), and `evenRadialMode_spec`,
`oddRadialMode_spec` (`Ball/RadialModeIndex.lean`) link its two tables of the modes. Level 8's
`evenRate_le`, `oddRate_le` (`Ball/QMatrix/Even.lean`, `Odd.lean`) are the rate bound of one
mode of its two sectors, from another check of its mode tables; `rate_le` does not use them, so
this module does not import level 8's modules of the matrix entries. The sums are
`evenPsiSums_check`, `evenPsiWeight_check` and their odd twins
(`ExactCert/Forcing/PsiData/Sums.lean`), and the numerators and coordinates are those of
`NovemberFieldRows.lean`. The radial rule of `Forcing/GramRemainder.lean` and
`Forcing/GramNodeWeights.lean` takes `BasisParameters`, a bound of the sum of two rates and the
two amplitudes as inputs; this module supplies them for the two sectors.

## What stays open

* `BasisParameters` is a hypothesis of `fieldAmplitude_le`: a valid sector does not say that its
  roots are zeros of the boundary functions.
* One bound `25/4` serves all modes. The classes of smaller rates of
  `Ball/Pairing/RateClass.lean` are not used.
* `RowSector.frame` is written with the kinds of the stored modes. For level 8's sectors it has
  to stay folded; `evenPsi_combinationFrame_eq` and `oddPsi_combinationFrame_eq` pass to
  `combinationFrame` with level 8's tables.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.Forcing

open Real Finset CAS.Numerics PDE.Analysis PDE.Analysis.SpecialFunctions
open CAS.Analysis.SpecialFunctions
open PDE.Fluid.Stokes.Ball
open NavierStokes.Nonuniqueness.Ball

/-! ### The frame of a combination -/

/-- **The frame components of a field of a sector are level 8's `combinationFrame`.** For
tables of kinds, degrees and roots that agree with the stored modes and the roots of the sector,
`combinationFrame` with the weights `k ↦ C k a` is `RowSector.frame C a`: both are the same
sum. So the statements of level 8 and of the radial rule about `combinationFrame` apply to the
fields of a sector, in the terms of tables that are safe to reduce. -/
theorem RowSector.combinationFrame_eq {N m : ℕ} (𝒮 : RowSector N) {kind : Fin N → ModeKind}
    {degree : Fin N → ℕ} {root : Fin N → ℝ} (hkind : ∀ k : Fin N, kind k = (𝒮.mode k).kind)
    (hdeg : ∀ k : Fin N, degree k = (𝒮.mode k).degree) (hroot : ∀ k : Fin N, root k = 𝒮.root k)
    (C : Fin N → Fin m → ℝ) (a : Fin m) :
    combinationFrame kind degree root (fun k ↦ C k a) = 𝒮.frame C a := by
  obtain rfl : kind = fun k : Fin N ↦ (𝒮.mode k).kind := funext hkind
  obtain rfl : degree = fun k : Fin N ↦ (𝒮.mode k).degree := funext hdeg
  obtain rfl : root = 𝒮.root := funext hroot
  rfl

/-! ### The rate of a mode -/

/-- The stored numerator of a mode that passes level 8's check is at most `100 · 2 ^ 64`: the
stored root is at most `100`. -/
theorem radialModeCheck_numerator_le {md : RadialMode}
    (h : radialModeCheck radialRootExponent radialTailBits radialTermsMax radialPowerCount md =
      true) : md.numerator ≤ 100 * 2 ^ 64 := by
  unfold radialModeCheck at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  have h2 := h.2
  by_cases h0 : md.numerator = 0
  · exact le_of_eq_of_le h0 (Nat.zero_le _)
  · rw [ite_eq_right h0] at h2
    simp only [Bool.and_eq_true, Nat.ble_eq] at h2
    exact h2.1.1.1.1.1.1.2

/-- **The rate of a checked mode is at most `25/4`.** For a mode that passes level 8's check and
an exact root `α` within `2 ^ (-64)` of the stored one (`α = 0` for the zero mode), the rate
`(l + |α|) / 32` of the radial factors is at most `25/4`: the check has `l ≤ 96` and a stored
root at most `100`, so `l + |α| ≤ 197`. The radial rule for the Gram integrand asks for this
bound. -/
theorem basisRadialRate_le_of_check {md : RadialMode}
    (hmd : radialModeCheck radialRootExponent radialTailBits radialTermsMax radialPowerCount md =
      true) {α : ℝ} (hroot : md.numerator ≠ 0 → |α - md.root radialRootExponent| < radialRootError)
    (hzero : md.numerator = 0 → α = 0) : basisRadialRate 32 md.degree α ≤ 25 / 4 := by
  obtain ⟨-, -, -, hl⟩ := radialModeCheck_numerator hmd
  have hl' : (md.degree : ℝ) ≤ 96 := by exact_mod_cast hl
  have hn : (md.numerator : ℝ) / 2 ^ 64 ≤ 100 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast radialModeCheck_numerator_le hmd
  have hα : |α| ≤ 101 := by
    by_cases h0 : md.numerator = 0
    · rw [hzero h0, abs_zero]
      norm_num
    · have h1 := hroot h0
      rw [show md.root radialRootExponent = (md.numerator : ℝ) / 2 ^ 64 from rfl,
        show radialRootError = 1 / 2 ^ 64 from rfl] at h1
      have h2 := abs_sub_abs_le_abs_sub α ((md.numerator : ℝ) / 2 ^ 64)
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (md.numerator : ℝ) / 2 ^ 64)] at h2
      linarith
  unfold basisRadialRate
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-! ### The arithmetic of the amplitude -/

/-- **The arithmetic of the amplitude of a field.** Let `|x_k| ≤ V_k / 2 ^ 96 + δ` and
`0 ≤ T_k ≤ c G_k / 2 ^ 84` for natural numbers `V_k`, `G_k`, with `∑ V_k G_k ≤ s₂ · 2 ^ 180` and
`∑ G_k ≤ s₃ · 2 ^ 84`. Then `∑ |x_k| T_k ≤ c (s₂ + δ s₃)`. -/
theorem sum_abs_mul_amplitude_le {N : ℕ} {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (x T : Fin N → ℝ) (V G : ℕ → ℕ) (hT0 : ∀ k, 0 ≤ T k)
    (hx : ∀ k : Fin N, |x k| ≤ (V k : ℝ) / 2 ^ 96 + δ)
    (hT : ∀ k : Fin N, T k ≤ c * ((G k : ℕ) : ℝ) / 2 ^ 84) {s2 s3 : ℕ}
    (hs2 : ∑ k ∈ range N, V k * G k ≤ s2 * 2 ^ 180)
    (hs3 : ∑ k ∈ range N, G k ≤ s3 * 2 ^ 84) :
    ∑ k : Fin N, |x k| * T k ≤ c * (s2 + δ * s3) := by
  have h2 : ((∑ k ∈ range N, V k * G k : ℕ) : ℝ) ≤ (s2 : ℝ) * 2 ^ 180 := by exact_mod_cast hs2
  have h3 : ((∑ k ∈ range N, G k : ℕ) : ℝ) ≤ (s3 : ℝ) * 2 ^ 84 := by exact_mod_cast hs3
  have hterm : ∀ k : Fin N, |x k| * T k ≤
      c / 2 ^ 180 * ((V k * G k : ℕ) : ℝ) + δ * c / 2 ^ 84 * ((G k : ℕ) : ℝ) := by
    intro k
    refine (mul_le_mul (hx k) (hT k) (hT0 k) ((abs_nonneg _).trans (hx k))).trans (le_of_eq ?_)
    push_cast
    ring
  calc ∑ k : Fin N, |x k| * T k
      ≤ ∑ k : Fin N,
          (c / 2 ^ 180 * ((V k * G k : ℕ) : ℝ) + δ * c / 2 ^ 84 * ((G k : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ∑ k ∈ range N,
          (c / 2 ^ 180 * ((V k * G k : ℕ) : ℝ) + δ * c / 2 ^ 84 * ((G k : ℕ) : ℝ)) :=
        Fin.sum_univ_eq_sum_range
          (fun k ↦ c / 2 ^ 180 * ((V k * G k : ℕ) : ℝ) + δ * c / 2 ^ 84 * ((G k : ℕ) : ℝ)) N
    _ = c / 2 ^ 180 * ((∑ k ∈ range N, V k * G k : ℕ) : ℝ) +
          δ * c / 2 ^ 84 * ((∑ k ∈ range N, G k : ℕ) : ℝ) := by
        simp only [Nat.cast_sum, Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ c / 2 ^ 180 * ((s2 : ℝ) * 2 ^ 180) + δ * c / 2 ^ 84 * ((s3 : ℝ) * 2 ^ 84) :=
        add_le_add
          (mul_le_mul_of_nonneg_left h2 (div_nonneg hc (by positivity : (0 : ℝ) ≤ 2 ^ 180)))
          (mul_le_mul_of_nonneg_left h3
            (div_nonneg (mul_nonneg hδ hc) (by positivity : (0 : ℝ) ≤ 2 ^ 84)))
    _ = c * (s2 + δ * s3) := by ring

namespace RowSector.Valid

variable {N : ℕ} {𝒮 : RowSector N} {S F m : ℕ}

/-! ### The rates and the amplitudes of a valid sector -/

/-- **The rate of every mode of a valid sector is at most `25/4`**, the bound of the rate of
one mode in the radial rule for the Gram integrand. -/
theorem rate_le (h𝒮 : 𝒮.Valid S F) (k : Fin N) :
    basisRadialRate 32 (𝒮.mode k).degree (𝒮.root k) ≤ 25 / 4 := by
  have h := basisRadialRate_le_of_check (h𝒮.check k k.isLt) (h𝒮.root_near k k.isLt)
    (h𝒮.root_zero k k.isLt).mp
  simp only [Fin.eta] at h
  exact h

/-- The rates of two modes of a valid sector add up to at most `25/2`, the bound `R` of the
budgets of the radial rule for the Gram integrand. -/
theorem rate_add_le (h𝒮 : 𝒮.Valid S F) (k k' : Fin N) :
    basisRadialRate 32 (𝒮.mode k).degree (𝒮.root k) +
      basisRadialRate 32 (𝒮.mode k').degree (𝒮.root k') ≤ 25 / 2 := by
  linarith [h𝒮.rate_le k, h𝒮.rate_le k']

/-- The rate bound `25/4` of a mode of a valid sector, for a table of degrees and a table of
roots that agree with the sector. -/
theorem rate_le_of (h𝒮 : 𝒮.Valid S F) {degree : Fin N → ℕ} {root : Fin N → ℝ}
    (hdeg : ∀ k : Fin N, degree k = (𝒮.mode k).degree) (hroot : ∀ k : Fin N, root k = 𝒮.root k)
    (k : Fin N) : basisRadialRate 32 (degree k) (root k) ≤ 25 / 4 := by
  rw [hdeg k, hroot k]
  exact h𝒮.rate_le k

/-- The bound `25/2` of the rates of two modes of a valid sector, for a table of degrees and a
table of roots that agree with the sector. -/
theorem rate_add_le_of (h𝒮 : 𝒮.Valid S F) {degree : Fin N → ℕ} {root : Fin N → ℝ}
    (hdeg : ∀ k : Fin N, degree k = (𝒮.mode k).degree) (hroot : ∀ k : Fin N, root k = 𝒮.root k)
    (k k' : Fin N) :
    basisRadialRate 32 (degree k) (root k) + basisRadialRate 32 (degree k') (root k') ≤
      25 / 2 := by
  linarith [h𝒮.rate_le_of hdeg hroot k, h𝒮.rate_le_of hdeg hroot k']

/-- **The amplitude of one mode of a valid sector.** For tables of kinds, degrees and roots
that agree with the sector, the sum of the amplitudes of the radial factors of mode `k`, times
`√(l + 1)`, is at most `√(2/π) (1 + 2 ^ (-63)) W A (l + 1) / 2 ^ 84` with the stored weight `W`,
the stored amplitude bound `A` and the degree `l` of the mode. It is level 8's
`radialModeAmplitude_le` for the coefficient `1`. -/
theorem modeAmplitude_le (h𝒮 : 𝒮.Valid S F) {kind : Fin N → ModeKind} {degree : Fin N → ℕ}
    {root : Fin N → ℝ} (hkind : ∀ k : Fin N, kind k = (𝒮.mode k).kind)
    (hdeg : ∀ k : Fin N, degree k = (𝒮.mode k).degree) (hroot : ∀ k : Fin N, root k = 𝒮.root k)
    (k : Fin N) :
    (∑ j, basisRadialAmplitude (kind k) (degree k) (root k) j) * √((degree k : ℝ) + 1) ≤
      √(2 / π) * (1 + 1 / 2 ^ 63) *
        ((𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1) : ℕ) : ℝ) / 2 ^ 84 := by
  rw [hkind k, hdeg k, hroot k]
  have h := radialModeAmplitude_le (h𝒮.check k k.isLt) (h𝒮.root_near k k.isLt)
    (h𝒮.root_zero k k.isLt).mp (h𝒮.one_lt k k.isLt) (h𝒮.amp_le k k.isLt)
    (h𝒮.weight_le k k.isLt) (N := 1) (C := 1) (V := 2 ^ 96) zero_le_one (by norm_num)
  simp only [Fin.eta, one_mul, abs_one] at h
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

/-- **The amplitude of a field of a sector.** Let tables of kinds, degrees and roots agree with
a valid sector and be parameters of Bessel fields, let the numerators `num` be within `δ` of the
coordinates `C` on the grid `2 ^ (-96)`, and for field `a` let `s2 · 2 ^ 180` bound
`∑ₖ |num k a| W_k A_k (l_k + 1)` and `s3 · 2 ^ 84` bound `∑ₖ W_k A_k (l_k + 1)`, the second and
the third sum of the test of the rows of the fields. Then the amplitude of the combination
`∑ₖ C k a ψ_k`, which enters the remainder of the radial rule for the Gram integrand, is at most
`√(2/π) (1 + 2 ^ (-63)) (s2 + δ s3)`. Level 8's bound of the amplitude by the modes and the
bound of one mode give a sum over the modes, and the two sums of natural numbers bound it. -/
theorem fieldAmplitude_le (h𝒮 : 𝒮.Valid S F) {kind : Fin N → ModeKind} {degree : Fin N → ℕ}
    {root : Fin N → ℝ} (hkind : ∀ k : Fin N, kind k = (𝒮.mode k).kind)
    (hdeg : ∀ k : Fin N, degree k = (𝒮.mode k).degree) (hroot : ∀ k : Fin N, root k = 𝒮.root k)
    (hP : ∀ k : Fin N, BasisParameters (kind k) (degree k) (root k))
    {num : ℕ → ℕ → ℤ} {C : Fin N → Fin m → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hnum : ∀ k (hk : k < N) (a : Fin m), |(num k a : ℝ) / 2 ^ 96 - C ⟨k, hk⟩ a| ≤ δ)
    (a : Fin m) {s2 s3 : ℕ}
    (hs2 : ∑ k ∈ range N,
      (num k a).natAbs * (𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1)) ≤ s2 * 2 ^ 180)
    (hs3 : ∑ k ∈ range N, 𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1) ≤ s3 * 2 ^ 84) :
    gramAmplitude kind degree root (fun k ↦ C k a) ≤
      √(2 / π) * (1 + 1 / 2 ^ 63) * (s2 + δ * s3) := by
  have hx : ∀ k : Fin N, |C k a| ≤ ((num k a).natAbs : ℝ) / 2 ^ 96 + δ := by
    intro k
    have hd := hnum k k.isLt a
    simp only [Fin.eta] at hd
    have h := abs_sub_abs_le_abs_sub (C k a) ((num k a : ℝ) / 2 ^ 96)
    rw [abs_sub_comm, abs_intCast_div] at h
    linarith
  refine (NavierStokes.Nonuniqueness.Ball.gramAmplitude_le hP fun k ↦ C k a).trans ?_
  exact sum_abs_mul_amplitude_le (c := √(2 / π) * (1 + 1 / 2 ^ 63)) (by positivity) hδ
    (fun k ↦ C k a)
    (fun k ↦ (∑ j, basisRadialAmplitude (kind k) (degree k) (root k) j) *
      √((degree k : ℝ) + 1))
    (fun k ↦ (num k a).natAbs) (fun k ↦ 𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1))
    (fun k ↦ mul_nonneg (Finset.sum_nonneg fun j _ ↦ basisRadialAmplitude_nonneg _ _ _ _)
      (Real.sqrt_nonneg _))
    hx (h𝒮.modeAmplitude_le hkind hdeg hroot) hs2 hs3

end RowSector.Valid

/-! ### Level 8's two sectors -/

/-- The mode table of the even sector is level 8's. A rewrite with this equation replaces one
by the other, so that the unifier never compares the two forms. -/
theorem evenRows_mode : evenRows.mode = evenRadialMode := rfl

/-- The roots of the even sector are level 8's. -/
theorem evenRows_root : evenRows.root = evenRoot := rfl

/-- The mode table of the odd sector is level 8's. -/
theorem oddRows_mode : oddRows.mode = oddRadialMode := rfl

/-- The roots of the odd sector are level 8's. -/
theorem oddRows_root : oddRows.root = oddRoot := rfl

/-- The kind of mode `k` of the even sector is the kind in level 8's table `evenMode`, which is
safe to reduce: level 8's `evenRadialMode_spec`. -/
theorem evenRows_kind (k : Fin 1257) : (evenMode k).kind = (evenRows.mode k).kind := by
  rw [evenRows_mode]
  exact (evenRadialMode_spec k).1.symm

/-- The degree of mode `k` of the even sector is the degree in level 8's table `evenMode`. -/
theorem evenRows_degree (k : Fin 1257) : (evenMode k).degree = (evenRows.mode k).degree := by
  rw [evenRows_mode]
  exact (evenRadialMode_spec k).2.1.symm

/-- The kind of mode `k` of the odd sector is the kind in level 8's table `oddMode`: level 8's
`oddRadialMode_spec`. -/
theorem oddRows_kind (k : Fin 1260) : (oddMode k).kind = (oddRows.mode k).kind := by
  rw [oddRows_mode]
  exact (oddRadialMode_spec k).1.symm

/-- The degree of mode `k` of the odd sector is the degree in level 8's table `oddMode`. -/
theorem oddRows_degree (k : Fin 1260) : (oddMode k).degree = (oddRows.mode k).degree := by
  rw [oddRows_mode]
  exact (oddRadialMode_spec k).2.1.symm

/-- **The rates of two even modes add up to at most `25/2`**, in the terms of level 8's tables
`evenMode` and `evenRoot`: the bound of the rates in the radial rule for the Gram integrand of
two even fields. -/
theorem evenMode_rate_add_le (k k' : Fin 1257) :
    basisRadialRate 32 (evenMode k).degree (evenRoot k) +
      basisRadialRate 32 (evenMode k').degree (evenRoot k') ≤ 25 / 2 :=
  evenRows_valid.rate_add_le_of (degree := fun k : Fin 1257 ↦ (evenMode k).degree)
    (root := evenRoot) evenRows_degree (fun k ↦ (congrFun evenRows_root k).symm) k k'

/-- **The rates of two odd modes add up to at most `25/2`**, in the terms of level 8's tables
`oddMode` and `oddRoot`. -/
theorem oddMode_rate_add_le (k k' : Fin 1260) :
    basisRadialRate 32 (oddMode k).degree (oddRoot k) +
      basisRadialRate 32 (oddMode k').degree (oddRoot k') ≤ 25 / 2 :=
  oddRows_valid.rate_add_le_of (degree := fun k : Fin 1260 ↦ (oddMode k).degree)
    (root := oddRoot) oddRows_degree (fun k ↦ (congrFun oddRows_root k).symm) k k'

end NavierStokes.Nonuniqueness.Exact.Forcing

namespace NavierStokes.Nonuniqueness.Exact.November

open Real Finset CAS.Numerics MeasureTheory
open PDE.Fluid.Stokes.Ball PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball
open NavierStokes.Nonuniqueness.Exact.Ball.Capture NavierStokes.Nonuniqueness.Exact.Forcing
open scoped ENNReal RealInnerProductSpace

/-! ### The retained eigenfunctions as combinations of level 8's Bessel fields -/

/-- **The smooth function of a retained even eigenfunction as a combination of Bessel fields**:
`evenPsiFun j x = ∑ₖ evenCoeff k j • ψ_k(x)` with the kind and the degree of level 8's table
`evenMode` and the root `evenRoot k`. This is the form in which the radial rule for the Gram
integrand takes a field, with the weights `k ↦ evenCoeff k j`. It is the definition, unfolded. -/
theorem evenPsiFun_eq (j : Fin 18) (x : ℝ^3) :
    evenPsiFun j x = ∑ k : Fin 1257, evenCoeff k j •
      besselBasis 32 (evenMode k).kind (evenMode k).degree (evenRoot k) x := by
  unfold evenPsiFun evenBasisFunction
  rfl

/-- **The smooth function of a retained odd eigenfunction as a combination of Bessel fields**:
`oddPsiFun j x = ∑ₖ oddCoeff k j • ψ_k(x)` with the kind and the degree of level 8's table
`oddMode` and the root `oddRoot k`. -/
theorem oddPsiFun_eq (j : Fin 25) (x : ℝ^3) :
    oddPsiFun j x = ∑ k : Fin 1260, oddCoeff k j •
      besselBasis 32 (oddMode k).kind (oddMode k).degree (oddRoot k) x := by
  unfold oddPsiFun oddBasisFunction
  rfl

/-- **The frame components of a retained even eigenfunction are level 8's `combinationFrame`**
for its tables `evenMode`, `evenRoot` and the weights `k ↦ evenCoeff k a`. The rows of the
kernel are stated against `evenRows.frame evenCoeff a`, and the radial rule for the Gram
integrand against this `combinationFrame`. -/
theorem evenPsi_combinationFrame_eq (a : Fin 18) :
    combinationFrame (fun k : Fin 1257 ↦ (evenMode k).kind)
      (fun k : Fin 1257 ↦ (evenMode k).degree) evenRoot (fun k ↦ evenCoeff k a) =
        evenRows.frame evenCoeff a :=
  evenRows.combinationFrame_eq (kind := fun k : Fin 1257 ↦ (evenMode k).kind)
    (degree := fun k : Fin 1257 ↦ (evenMode k).degree) (root := evenRoot) evenRows_kind
    evenRows_degree (fun k ↦ (congrFun evenRows_root k).symm) evenCoeff a

/-- **The frame components of a retained odd eigenfunction are level 8's `combinationFrame`**
for its tables `oddMode`, `oddRoot` and the weights `k ↦ oddCoeff k a`. -/
theorem oddPsi_combinationFrame_eq (a : Fin 25) :
    combinationFrame (fun k : Fin 1260 ↦ (oddMode k).kind)
      (fun k : Fin 1260 ↦ (oddMode k).degree) oddRoot (fun k ↦ oddCoeff k a) =
        oddRows.frame oddCoeff a :=
  oddRows.combinationFrame_eq (kind := fun k : Fin 1260 ↦ (oddMode k).kind)
    (degree := fun k : Fin 1260 ↦ (oddMode k).degree) (root := oddRoot) oddRows_kind
    oddRows_degree (fun k ↦ (congrFun oddRows_root k).symm) oddCoeff a

/-! ### The amplitudes -/

/-- **The amplitude of a retained even eigenfunction of the November data is at most `4500`.**
The bound of `RowSector.Valid.fieldAmplitude_le` with the kernel-checked sums `5555` and
`78961541` and the rounding `2 ^ (-97)` of the numerators is
`√(2/π) (1 + 2 ^ (-63)) (5555 + 78961541 · 2 ^ (-97))`, about `4432.25`. It is the amplitude
`A_a` in the remainder of the radial rule for the Gram matrix of the fields `Q ψ̄_a^U`. -/
theorem evenPsi_gramAmplitude_le (a : Fin 18) :
    gramAmplitude (fun k : Fin 1257 ↦ (evenMode k).kind)
      (fun k : Fin 1257 ↦ (evenMode k).degree) evenRoot (fun k ↦ evenCoeff k a) ≤ 4500 := by
  have h := evenRows_valid.fieldAmplitude_le (kind := fun k : Fin 1257 ↦ (evenMode k).kind)
    (degree := fun k : Fin 1257 ↦ (evenMode k).degree) (root := evenRoot) evenRows_kind
    evenRows_degree (fun k ↦ (congrFun evenRows_root k).symm) basisParameters_evenRoot
    (C := evenCoeff) (δ := 1 / 2 ^ 97) (by positivity) abs_evenPsiNum_sub_le a
    (sums_le_of_fieldSumsOk (evenPsiSums_check a)).2 (sum_le_of_weightSumOk evenPsiWeight_check)
  refine h.trans ?_
  push_cast
  interval

/-- **The amplitude of a retained odd eigenfunction of the November data is at most `1030`.**
The bound of `RowSector.Valid.fieldAmplitude_le` with the kernel-checked sums `1287` and
`79892509` and the rounding `2 ^ (-97)` of the numerators is
`√(2/π) (1 + 2 ^ (-63)) (1287 + 79892509 · 2 ^ (-97))`, about `1026.88`. -/
theorem oddPsi_gramAmplitude_le (a : Fin 25) :
    gramAmplitude (fun k : Fin 1260 ↦ (oddMode k).kind)
      (fun k : Fin 1260 ↦ (oddMode k).degree) oddRoot (fun k ↦ oddCoeff k a) ≤ 1030 := by
  have h := oddRows_valid.fieldAmplitude_le (kind := fun k : Fin 1260 ↦ (oddMode k).kind)
    (degree := fun k : Fin 1260 ↦ (oddMode k).degree) (root := oddRoot) oddRows_kind
    oddRows_degree (fun k ↦ (congrFun oddRows_root k).symm) basisParameters_oddRoot
    (C := oddCoeff) (δ := 1 / 2 ^ 97) (by positivity) abs_oddPsiNum_sub_le a
    (sums_le_of_fieldSumsOk (oddPsiSums_check a)).2 (sum_le_of_weightSumOk oddPsiWeight_check)
  refine h.trans ?_
  push_cast
  interval

end NavierStokes.Nonuniqueness.Exact.November
