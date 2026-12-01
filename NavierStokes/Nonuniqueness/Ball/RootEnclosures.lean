/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Rows00
public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Rows03
public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Rows06
public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Rows09
public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Rows12
public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Rows15
public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Rows18
public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Rows21
public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Rows24
public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Rows28
public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Rows32
public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Rows36
public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Rows41
public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Rows46
public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Rows52
public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Rows59
public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Rows68
public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Rows83
public import NavierStokes.Nonuniqueness.Ball.RootCertificates.Stored
public import PDE.Fluid.Stokes.Ball.RootCertificateSound
public import PDE.Fluid.Stokes.Ball.MeridionalCertificate

/-!
# The roots of the ball modes below `100`

HWY Lemma 5 and the tables of `bessel_zeros.mat` give every Neumann-type Stokes mode of the
unit ball with root `α < 100`. The certificates of the modules
`NavierStokes.Nonuniqueness.Ball.RootCertificates.*` prove:

* `jZeroEnclosures_besselZeroEnclosures`: for `l ≤ 99` the intervals of
  `besselZeroEnclosures l` hold the zeros of `j_l` in `(0, 100]`, one each (induction on `l`
  from the zeros `k π` of `j_0`);
* `mem_rootEnclosure_of_root`, `roots_of_rootEnclosureList`: every root `α ∈ (0, 100)` of an
  admissible boundary function lies in an interval of `rootEnclosureList`, each of which holds
  exactly one root;
* `exactRoot p`: the root of a stored position `p` of `NavierStokes.Nonuniqueness.Ball.ModeIndex`
  in its enclosure, `0` for `e_z` and in `(0, 100)` for the other positions
  (`exactRoot_mem_Ioo`); `evenRoot`, `oddRoot` for the coordinates of `evenMode`, `oddMode`,
  positive apart from `e_z` (`evenRoot_pos`, `oddRoot_pos`) and distinct as modes
  (`evenRoot_injective`, `oddRoot_injective`);
* `exists_evenRoot_eq`, `exists_oddRoot_eq`: completeness by parity, every root `α ∈ (0, 100)`
  of an admissible boundary function is the exact root of an even coordinate of its family and
  degree, or for odd parity of an odd coordinate other than `e_z`. With the injectivity, the
  `1257` even coordinates and the `1259` odd coordinates other than `e_z` list the modes
  `(k, l, α)` with `0 < α < 100` of their sector, each once.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3).
  Lemma 5 (proved in Appendix E), for the roots below `100`.
* T. Y. Hou, Y. Wang and C. Yang, numerical data and original computer-assisted proof,
  [HouGroup2026/3d-navier-stokes-nonuniqueness](https://github.com/HouGroup2026/3d-navier-stokes-nonuniqueness/tree/615ee6f3eca3abad7b5814fe9334bcd80bea0328),
  file `data/bessel_zeros.mat`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open PDE.Fluid.Stokes.Ball PDE.Analysis.SpecialFunctions

/-- A range certificate gives the row check at each degree of the range. -/
theorem ballRootRowCheck_of_rows {s c : ℕ} (H : ∀ i : Fin c, ballRootRowCheck (s + i) = true)
    {l : ℕ} (h₁ : s ≤ l) (h₂ : l < s + c) : ballRootRowCheck l = true := by
  have h := H ⟨l - s, by omega⟩
  rwa [show s + (l - s) = l by omega] at h

/-- The root checks hold at every degree `l < 100`. -/
theorem ballRootRowCheck_of_lt {l : ℕ} (hl : l < 100) : ballRootRowCheck l = true := by
  by_cases h0 : l < 3
  · exact ballRootRowCheck_of_rows ballRootRowCheck_rows00 (by omega) h0
  by_cases h3 : l < 6
  · exact ballRootRowCheck_of_rows ballRootRowCheck_rows03 (by omega) h3
  by_cases h6 : l < 9
  · exact ballRootRowCheck_of_rows ballRootRowCheck_rows06 (by omega) h6
  by_cases h9 : l < 12
  · exact ballRootRowCheck_of_rows ballRootRowCheck_rows09 (by omega) h9
  by_cases h12 : l < 15
  · exact ballRootRowCheck_of_rows ballRootRowCheck_rows12 (by omega) h12
  by_cases h15 : l < 18
  · exact ballRootRowCheck_of_rows ballRootRowCheck_rows15 (by omega) h15
  by_cases h18 : l < 21
  · exact ballRootRowCheck_of_rows ballRootRowCheck_rows18 (by omega) h18
  by_cases h21 : l < 24
  · exact ballRootRowCheck_of_rows ballRootRowCheck_rows21 (by omega) h21
  by_cases h24 : l < 28
  · exact ballRootRowCheck_of_rows ballRootRowCheck_rows24 (by omega) h24
  by_cases h28 : l < 32
  · exact ballRootRowCheck_of_rows ballRootRowCheck_rows28 (by omega) h28
  by_cases h32 : l < 36
  · exact ballRootRowCheck_of_rows ballRootRowCheck_rows32 (by omega) h32
  by_cases h36 : l < 41
  · exact ballRootRowCheck_of_rows ballRootRowCheck_rows36 (by omega) h36
  by_cases h41 : l < 46
  · exact ballRootRowCheck_of_rows ballRootRowCheck_rows41 (by omega) h41
  by_cases h46 : l < 52
  · exact ballRootRowCheck_of_rows ballRootRowCheck_rows46 (by omega) h46
  by_cases h52 : l < 59
  · exact ballRootRowCheck_of_rows ballRootRowCheck_rows52 (by omega) h52
  by_cases h59 : l < 68
  · exact ballRootRowCheck_of_rows ballRootRowCheck_rows59 (by omega) h59
  by_cases h68 : l < 83
  · exact ballRootRowCheck_of_rows ballRootRowCheck_rows68 (by omega) h68
  exact ballRootRowCheck_of_rows ballRootRowCheck_rows83 (by omega) (by omega)

/-- For `l ≤ 99` the intervals of `besselZeroEnclosures l` hold the zeros of `j_l` in
`(0, 100]`, one each: the zeros `k π` of `j_0`, then `chainCheck` from degree to degree. -/
theorem jZeroEnclosures_besselZeroEnclosures :
    ∀ l ≤ 99, JZeroEnclosures l (besselZeroEnclosures l)
  | 0, _ => jZeroEnclosures_zero_of_pi (by decide +kernel) (by decide +kernel) (by decide +kernel)
  | l + 1, hl => by
    have h := ballRootRowCheck_of_lt (l := l) (by omega)
    unfold ballRootRowCheck at h
    exact (jZeroEnclosures_besselZeroEnclosures l (by omega)).succ (Bool.and_eq_true_iff.mp h).1

/-- A boundary function of degree at least `100` has no root in `(0, 100)`. -/
theorem degree_lt_hundred_of_root {k : ModeKind} {l : ℕ} {α : ℝ}
    (hroot : boundaryFunction k l α = 0) (hα : 0 < α) (h100 : α < 100) : l < 100 := by
  by_contra h
  push Not at h
  cases k
  · exact boundaryFunction_meridional_ne_zero_of_hundred_le h hα h100 hroot
  · exact boundaryFunction_azimuthal_ne_zero_of_hundred_le h hα h100 hroot

/-- The certificates of degree `1 ≤ l ≤ 99` for the family `k`: every root in `(0, 100)` lies in
an interval of `rootEnclosureList k l`, and each interval holds exactly one root. -/
theorem roots_of_rootEnclosureList (k : ModeKind) {l : ℕ} (hl1 : 1 ≤ l) (hl : l < 100) :
    (∀ α ∈ Set.Ioo (0 : ℝ) 100, boundaryFunction k l α = 0 →
      ∃ i < (rootEnclosureList k l).length, α ∈ Set.Ioo (enclosureLo (rootEnclosureList k l) i)
        (enclosureHi (rootEnclosureList k l) i)) ∧
      ∀ i < (rootEnclosureList k l).length, ∃! α,
        α ∈ Set.Ioo (enclosureLo (rootEnclosureList k l) i)
          (enclosureHi (rootEnclosureList k l) i) ∧ boundaryFunction k l α = 0 := by
  have hE := jZeroEnclosures_besselZeroEnclosures l (by omega)
  have hc := ballRootRowCheck_of_lt hl
  unfold ballRootRowCheck at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  have hc2 := hc.2.resolve_left (by omega)
  cases k
  · exact meridional_roots_of_check hl1 hE hc2.2
  · exact azimuthal_roots_of_check hE hc2.1

/-- Every root `α ∈ (0, 100)` of an admissible boundary function lies in an interval of
`rootEnclosureList`. -/
theorem mem_rootEnclosure_of_root {k : ModeKind} {l : ℕ} {α : ℝ}
    (hroot : boundaryFunction k l α = 0) (hα : 0 < α) (h100 : α < 100) (hl : Admissible k l) :
    ∃ i < (rootEnclosureList k l).length,
      α ∈ Set.Ioo (enclosureLo (rootEnclosureList k l) i) (enclosureHi (rootEnclosureList k l) i) :=
  (roots_of_rootEnclosureList k hl (degree_lt_hundred_of_root hroot hα h100)).1 α ⟨hα, h100⟩ hroot

/-- The position `(meridional, 1, 0)` of the zero root of `e_z`. -/
def zeroModePosition : ModePosition := ⟨.meridional, 1, 0⟩

/-- The enclosure of a stored position other than `zeroModePosition`. -/
def positionEnclosure (p : ModePosition) : ℕ × ℕ :=
  (rootEnclosureList p.kind p.degree).getD (p.column - unenclosedCount p.kind p.degree) (0, 0)

/-- The left end of the enclosure of a stored position. -/
noncomputable def positionLo (p : ModePosition) : ℝ := (positionEnclosure p).1 / 2 ^ 40

/-- The right end of the enclosure of a stored position. -/
noncomputable def positionHi (p : ModePosition) : ℝ := (positionEnclosure p).2 / 2 ^ 40

/-- The exact root of a stored position: the root of its boundary function in its enclosure,
and `0` for the position of `e_z`. -/
noncomputable def exactRoot (p : ModePosition) : ℝ :=
  if p = zeroModePosition then 0 else
    Classical.epsilon fun α ↦
      α ∈ Set.Ioo (positionLo p) (positionHi p) ∧ boundaryFunction p.kind p.degree α = 0

/-- A stored position other than that of `e_z` has an enclosure of degree `1 ≤ l ≤ 96`. -/
theorem positionIndex_lt {p : ModePosition} (hp : p.column < rootCount p.kind p.degree)
    (hz : p ≠ zeroModePosition) :
    1 ≤ p.degree ∧ p.degree < 100 ∧
      p.column - unenclosedCount p.kind p.degree < (rootEnclosureList p.kind p.degree).length ∧
      p.column - unenclosedCount p.kind p.degree + unenclosedCount p.kind p.degree = p.column := by
  obtain ⟨k, l, j⟩ := p
  dsimp only at hp ⊢
  have hpos : 0 < rootCount k l := by omega
  have hdeg : 1 ≤ l ∧ l ≤ 96 := by
    cases k
    · simp only [rootCount] at hpos
      split_ifs at hpos with h
      · exact ⟨h.1, h.2⟩
      · omega
    · simp only [rootCount] at hpos
      split_ifs at hpos with h
      · exact ⟨h.1, by omega⟩
      · omega
  have hcheck : storedRootCheck k l = true := by
    cases k
    · exact storedRootCheck_meridional ⟨l, by omega⟩
    · exact storedRootCheck_azimuthal ⟨l, by omega⟩
  unfold storedRootCheck at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  have hlen := hcheck.1
  have hu : unenclosedCount k l ≤ j := by
    unfold unenclosedCount
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact absurd rfl hz
      · omega
    · omega
  refine ⟨hdeg.1, by omega, by omega, by omega⟩

/-- The exact root of a stored position other than that of `e_z` is the unique root in its
enclosure. -/
theorem exactRoot_spec {p : ModePosition} (hp : p.column < rootCount p.kind p.degree)
    (hz : p ≠ zeroModePosition) :
    exactRoot p ∈ Set.Ioo (positionLo p) (positionHi p) ∧
      boundaryFunction p.kind p.degree (exactRoot p) = 0 ∧
      ∀ α ∈ Set.Ioo (positionLo p) (positionHi p), boundaryFunction p.kind p.degree α = 0 →
        α = exactRoot p := by
  obtain ⟨hl1, hl, hi, -⟩ := positionIndex_lt hp hz
  obtain ⟨α, ⟨hαmem, hαroot⟩, huniq⟩ :=
    (roots_of_rootEnclosureList p.kind hl1 hl).2 _ hi
  have hspec : ∃ α, α ∈ Set.Ioo (positionLo p) (positionHi p) ∧
      boundaryFunction p.kind p.degree α = 0 := ⟨α, hαmem, hαroot⟩
  have he := Classical.epsilon_spec hspec
  have hdef : exactRoot p = Classical.epsilon fun α ↦
      α ∈ Set.Ioo (positionLo p) (positionHi p) ∧ boundaryFunction p.kind p.degree α = 0 := by
    unfold exactRoot
    simp only [hz, ↓reduceIte]
  rw [← hdef] at he
  refine ⟨he.1, he.2, fun β hβ hβroot ↦ ?_⟩
  rw [huniq β ⟨hβ, hβroot⟩, huniq _ he]

/-- The coordinates of the even eigenvectors are not the position of `e_z`. -/
theorem evenMode_ne_zeroModePosition (i : Fin 1257) : evenMode i ≠ zeroModePosition := by
  intro h
  have hpar := modeParity_evenMode i
  rw [h] at hpar
  norm_num [zeroModePosition, modeParity] at hpar

/-- The odd coordinates other than the first are not the position of `e_z`. -/
theorem oddMode_ne_zeroModePosition {i : Fin 1260} (hi : i ≠ 0) :
    oddMode i ≠ zeroModePosition := by
  intro h
  apply hi
  apply oddMode_injective
  rw [h, oddMode_zero]
  rfl

/-- The exact root of the even coordinate `i`: the root of `evenMode i` in its enclosure. -/
noncomputable def evenRoot (i : Fin 1257) : ℝ := exactRoot (evenMode i)

/-- The exact root of the odd coordinate `i`; `0` for `e_z`. -/
noncomputable def oddRoot (i : Fin 1260) : ℝ := exactRoot (oddMode i)

/-- The exact root of an even coordinate is a root of its boundary function in its
enclosure. -/
theorem evenRoot_spec (i : Fin 1257) :
    evenRoot i ∈ Set.Ioo (positionLo (evenMode i)) (positionHi (evenMode i)) ∧
      boundaryFunction (evenMode i).kind (evenMode i).degree (evenRoot i) = 0 :=
  let h := exactRoot_spec (evenMode_inBlocks i).2 (evenMode_ne_zeroModePosition i)
  ⟨h.1, h.2.1⟩

/-- The exact root of an odd coordinate other than `e_z` is a root of its boundary function in
its enclosure. -/
theorem oddRoot_spec {i : Fin 1260} (hi : i ≠ 0) :
    oddRoot i ∈ Set.Ioo (positionLo (oddMode i)) (positionHi (oddMode i)) ∧
      boundaryFunction (oddMode i).kind (oddMode i).degree (oddRoot i) = 0 :=
  let h := exactRoot_spec (oddMode_inBlocks i).2 (oddMode_ne_zeroModePosition hi)
  ⟨h.1, h.2.1⟩

/-- The root of `e_z` is zero. -/
theorem oddRoot_zero : oddRoot 0 = 0 := by
  have h : oddMode 0 = zeroModePosition := by rw [oddMode_zero]; rfl
  unfold oddRoot exactRoot
  simp only [h, ↓reduceIte]

/-- A root in `(0, 100)` of an admissible boundary function is the exact root of a stored
position of its family and degree, other than that of `e_z`. -/
theorem exists_position_of_root {k : ModeKind} {l : ℕ} {α : ℝ}
    (hroot : boundaryFunction k l α = 0) (hα : 0 < α) (h100 : α < 100) (hl : Admissible k l) :
    ∃ j, j < rootCount k l ∧ (⟨k, l, j⟩ : ModePosition) ≠ zeroModePosition ∧
      exactRoot ⟨k, l, j⟩ = α := by
  obtain ⟨i, hi, hmem⟩ := mem_rootEnclosure_of_root hroot hα h100 hl
  have hl100 := degree_lt_hundred_of_root hroot hα h100
  have hcheck : storedRootCheck k l = true := by
    cases k
    · exact storedRootCheck_meridional ⟨l, hl100⟩
    · exact storedRootCheck_azimuthal ⟨l, hl100⟩
  unfold storedRootCheck at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  have hlen := hcheck.1
  have hz : (⟨k, l, i + unenclosedCount k l⟩ : ModePosition) ≠ zeroModePosition := by
    intro h
    simp only [zeroModePosition, ModePosition.mk.injEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    simp [unenclosedCount] at h
  have hcol : i + unenclosedCount k l < rootCount k l := by omega
  refine ⟨i + unenclosedCount k l, hcol, hz, ?_⟩
  have hidx : (⟨k, l, i + unenclosedCount k l⟩ : ModePosition).column -
      unenclosedCount k l = i := by simp
  have hmem' : α ∈ Set.Ioo (positionLo ⟨k, l, i + unenclosedCount k l⟩)
      (positionHi ⟨k, l, i + unenclosedCount k l⟩) := by
    unfold positionLo positionHi positionEnclosure
    simp only [Nat.add_sub_cancel]
    exact hmem
  exact ((exactRoot_spec hcol hz).2.2 α hmem' hroot).symm

/-- The degree of a stored position is at most `96`. -/
theorem degree_le_of_lt_rootCount {k : ModeKind} {l j : ℕ} (hj : j < rootCount k l) :
    1 ≤ l ∧ l ≤ 96 ∧ (k = .azimuthal → l ≤ 95) := by
  cases k
  · simp only [rootCount] at hj
    split_ifs at hj with h
    · exact ⟨h.1, h.2, fun h' ↦ by cases h'⟩
    · omega
  · simp only [rootCount] at hj
    split_ifs at hj with h
    · exact ⟨h.1, by omega, fun _ ↦ h.2⟩
    · omega

/-- **Completeness, even sector.** Every root `α ∈ (0, 100)` of an admissible boundary function
of even parity is the exact root of an even coordinate of its family and degree. -/
theorem exists_evenRoot_eq {k : ModeKind} {l : ℕ} {α : ℝ}
    (hroot : boundaryFunction k l α = 0) (hα : 0 < α) (h100 : α < 100) (hl : Admissible k l)
    (hpar : modeParity k l = 1) :
    ∃ i : Fin 1257, (evenMode i).kind = k ∧ (evenMode i).degree = l ∧ evenRoot i = α := by
  obtain ⟨j, hj, -, hroot'⟩ := exists_position_of_root hroot hα h100 hl
  obtain ⟨hl1, hl96, hl95⟩ := degree_le_of_lt_rootCount hj
  have hblocks : (⟨k, l, j⟩ : ModePosition).InBlocks evenBlocks := by
    change (k, l) ∈ evenBlocks ∧ j < rootCount k l
    refine ⟨mem_evenBlocks.mpr ?_, hj⟩
    cases k
    · refine Or.inl ⟨rfl, ?_⟩
      rcases Nat.even_or_odd l with ⟨m, hm⟩ | ho
      · exact ⟨m - 1, by omega, by omega⟩
      · exfalso
        simp only [modeParity, ho.neg_one_pow] at hpar
        norm_num at hpar
    · refine Or.inr ⟨rfl, ?_⟩
      rcases Nat.even_or_odd l with he | ⟨m, hm⟩
      · exfalso
        simp only [modeParity, (he.add_one).neg_one_pow] at hpar
        norm_num at hpar
      · exact ⟨m, by have := hl95 rfl; omega, hm⟩
  obtain ⟨i, hi⟩ := exists_evenMode_eq hblocks
  exact ⟨i, by rw [hi], by rw [hi], by rw [evenRoot, hi, hroot']⟩

/-- **Completeness, odd sector.** Every root `α ∈ (0, 100)` of an admissible boundary function
of odd parity is the exact root of an odd coordinate other than `e_z`. -/
theorem exists_oddRoot_eq {k : ModeKind} {l : ℕ} {α : ℝ}
    (hroot : boundaryFunction k l α = 0) (hα : 0 < α) (h100 : α < 100) (hl : Admissible k l)
    (hpar : modeParity k l = -1) :
    ∃ i : Fin 1260, i ≠ 0 ∧ (oddMode i).kind = k ∧ (oddMode i).degree = l ∧ oddRoot i = α := by
  obtain ⟨j, hj, hz, hroot'⟩ := exists_position_of_root hroot hα h100 hl
  obtain ⟨hl1, hl96, hl95⟩ := degree_le_of_lt_rootCount hj
  have hblocks : (⟨k, l, j⟩ : ModePosition).InBlocks oddBlocks := by
    change (k, l) ∈ oddBlocks ∧ j < rootCount k l
    refine ⟨mem_oddBlocks.mpr ?_, hj⟩
    cases k
    · refine Or.inl ⟨rfl, ?_⟩
      rcases Nat.even_or_odd l with he | ⟨m, hm⟩
      · exfalso
        simp only [modeParity, he.neg_one_pow] at hpar
        norm_num at hpar
      · exact ⟨m, by omega, hm⟩
    · refine Or.inr ⟨rfl, ?_⟩
      rcases Nat.even_or_odd l with ⟨m, hm⟩ | ho
      · have := hl95 rfl
        exact ⟨m - 1, by omega, by omega⟩
      · exfalso
        simp only [modeParity, (ho.add_one).neg_one_pow] at hpar
        norm_num at hpar
  obtain ⟨i, hi⟩ := exists_oddMode_eq hblocks
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact hz (by rw [← hi, oddMode_zero]; rfl)
  exact ⟨i, hi0, by rw [hi], by rw [hi], by rw [oddRoot, hi, hroot']⟩

/-- The enclosure lists of the degrees `1 ≤ l < 100` are sorted. -/
theorem enclosuresSorted_rootEnclosureList (k : ModeKind) {l : ℕ} (hl1 : 1 ≤ l) (hl : l < 100) :
    enclosuresSorted (rootEnclosureList k l) = true := by
  have hc := ballRootRowCheck_of_lt hl
  unfold ballRootRowCheck at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  have hc2 := hc.2.resolve_left (by omega)
  cases k
  · exact (meridionalCheck_spec hc2.2).1
  · obtain ⟨⟨a, b, y, z⟩, hC⟩ : ∃ C, cutSigns l = C := ⟨_, rfl⟩
    exact (azimuthalCheck_spec hc2.1 hC).1

/-- The exact root of a stored position other than that of `e_z` lies in `(0, 100)`. -/
theorem exactRoot_mem_Ioo {p : ModePosition} (hp : p.column < rootCount p.kind p.degree)
    (hz : p ≠ zeroModePosition) : exactRoot p ∈ Set.Ioo (0 : ℝ) 100 := by
  have h := (exactRoot_spec hp hz).1
  obtain ⟨hl1, hl, hi, -⟩ := positionIndex_lt hp hz
  have hs := enclosuresSorted_rootEnclosureList p.kind hl1 hl
  have h₀ : (0 : ℝ) < positionLo p := enclosureLo_pos hs hi
  have h₁ : positionHi p < 100 := enclosureHi_lt_hundred hs hi
  exact ⟨h₀.trans h.1, h.2.trans h₁⟩

/-- The exact roots of the even coordinates are positive. -/
theorem evenRoot_pos (i : Fin 1257) : 0 < evenRoot i :=
  (exactRoot_mem_Ioo (evenMode_inBlocks i).2 (evenMode_ne_zeroModePosition i)).1

/-- The exact roots of the odd coordinates other than `e_z` are positive. -/
theorem oddRoot_pos {i : Fin 1260} (hi : i ≠ 0) : 0 < oddRoot i :=
  (exactRoot_mem_Ioo (oddMode_inBlocks i).2 (oddMode_ne_zeroModePosition hi)).1

/-- Two stored positions of the same family and degree with the same exact root coincide. -/
theorem eq_of_exactRoot_eq {p q : ModePosition} (hp : p.column < rootCount p.kind p.degree)
    (hq : q.column < rootCount q.kind q.degree) (hpz : p ≠ zeroModePosition)
    (hqz : q ≠ zeroModePosition) (hk : p.kind = q.kind) (hd : p.degree = q.degree)
    (hr : exactRoot p = exactRoot q) : p = q := by
  obtain ⟨hl1, hl, hip, hcp⟩ := positionIndex_lt hp hpz
  obtain ⟨-, -, hiq, hcq⟩ := positionIndex_lt hq hqz
  have hs := enclosuresSorted_rootEnclosureList p.kind hl1 hl
  have h₁ := (exactRoot_spec hp hpz).1
  have h₂ := (exactRoot_spec hq hqz).1
  rw [← hr] at h₂
  obtain ⟨k, l, j⟩ := p
  obtain ⟨k', l', j'⟩ := q
  dsimp only at hk hd
  subst hk hd
  have heq := eq_of_mem_enclosure hs hip hiq h₁ h₂
  dsimp only at hcp hcq heq
  congr 1
  omega

/-- Distinct even coordinates are distinct modes: the family, the degree and the exact root
determine the coordinate. -/
theorem evenRoot_injective :
    Function.Injective fun i : Fin 1257 ↦ ((evenMode i).kind, (evenMode i).degree, evenRoot i) := by
  intro i j hij
  simp only [Prod.mk.injEq] at hij
  obtain ⟨hk, hd, hr⟩ := hij
  exact evenMode_injective (eq_of_exactRoot_eq (evenMode_inBlocks i).2 (evenMode_inBlocks j).2
    (evenMode_ne_zeroModePosition i) (evenMode_ne_zeroModePosition j) hk hd hr)

/-- Distinct odd coordinates are distinct modes; `e_z` is the only one with root `0`. -/
theorem oddRoot_injective :
    Function.Injective fun i : Fin 1260 ↦ ((oddMode i).kind, (oddMode i).degree, oddRoot i) := by
  intro i j hij
  simp only [Prod.mk.injEq] at hij
  obtain ⟨hk, hd, hr⟩ := hij
  by_cases hi : i = 0
  · by_contra hne
    have hj : j ≠ 0 := fun h ↦ hne (by rw [hi, h])
    have := oddRoot_pos hj
    rw [← hr, hi, oddRoot_zero] at this
    exact lt_irrefl 0 this
  by_cases hj : j = 0
  · have := oddRoot_pos hi
    rw [hr, hj, oddRoot_zero] at this
    exact absurd this (lt_irrefl 0)
  exact oddMode_injective (eq_of_exactRoot_eq (oddMode_inBlocks i).2 (oddMode_inBlocks j).2
    (oddMode_ne_zeroModePosition hi) (oddMode_ne_zeroModePosition hj) hk hd hr)

end NavierStokes.Nonuniqueness.Ball
