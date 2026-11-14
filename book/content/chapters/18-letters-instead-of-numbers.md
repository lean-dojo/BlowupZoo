---
number: 18
slug: letters-instead-of-numbers
title: Letters instead of numbers
summary: The proof of the third theorem names its constants instead of computing them. Each constant is a letter, a field of a Lean structure, and each group of letters comes with a range, a proposition that lists what the argument needs of them. One explicit witness shows that all the ranges can be met at once. The thresholds on the first frequency exist because every condition on it holds eventually, and the bounds that carry each stage through its ordinary differential equation are boxes whose edges are letters too. The proof is cut into leaves, each stated once and proved once, and a single proof assembles them into the affine-core theorem.
phases: [affine-letters]
---

::: plain
A proof about a fluid needs constants: how large a frequency must be, how small an error may be, how far a quantity may drift. The proofs of the first two theorems compute many of these on a computer and have Lean check the arithmetic. The third proof gives every constant a name instead, writes down what the argument needs of it, and shows once, with one explicit example, that all the requirements can be met together.
:::

The original planar proof of [The Boussinesq proof in one pass](#/chapter/the-boussinesq-proof-in-one-pass) rests on windows that are numbers, and [Certificates checked by the kernel](#/chapter/certificates-checked-by-the-kernel) shows how Lean checks them: integers over $2^{60}$, polynomial tubes, and leaves that the kernel evaluates one by one. The proof of [[AffineCore.External.Theorem1]] has no certificate. [An exactly affine core](#/chapter/an-exactly-affine-core) explains why it can do without one. On the core every field is exactly affine, each stage is a closed matrix ordinary differential equation, and every estimate about that equation can be proved with its constants left as symbols.

Those symbols are the {{c18.letter}}s of the proof. A letter is a field of a Lean structure, such as the tilt `sStar` of a design or the upper window `zetaHi` for the length of a covector. Next to each structure of letters stands a structure of type `Prop`, its {{c18.range}}, whose fields are the inequalities the argument uses. Every lemma quantifies over all letters in range and uses nothing about them beyond those inequalities.

A range could be empty, and a lemma over an empty range says nothing. So each range comes with a proposition whose name ends in `Inhabited`, and its proof exhibits an {{c18.inhabitant}}, one explicit choice of every letter. The proof of the affine-core theorem takes these propositions among its inputs, and the numbers of the witness enter the proof there and nowhere else.

Some numbers stay fixed. The exponents of the schedule are fixed, and the ranges contain numerals of their own, such as $3/2<\bar v$ for the windows and $200\le q_0$ for the design. What becomes a letter is every constant that a paper proof would settle by saying that it is large enough or small enough.

## The design letters

::: plain
A design fixes the shapes the construction uses: the profile that replaces the sine, the bump that cuts a layer off, the smooth steps that switch each stage on, and a few sizes. Each is a letter. The proof asks each letter for a short list of properties and never looks at it again.
:::

[[AffineCore.DesignParams]] has nineteen fields, and none of them carries a value.

```lean
-- from AffineCore.Design.Statement.Schedule
structure DesignParams where
  A0 : ℝ
  chi0 : R2 → ℝ
  R0 : ℝ
  s0 : ℝ
  F : ℝ → ℝ
  fBump : R2 → ℝ
  H : R2 → ℝ
  RH : ℝ
  eta : ℝ → ℝ
  eta2 : ℝ → ℝ
  phi0 : R2 → ℝ
  Cell : ℝ
  sStar : ℝ
  q0 : ℕ
  H2 : ℝ
  H1p : ℝ
  H2p : ℝ
  cLam : ℝ
  Lambda1 : ℝ
```

The first two letters are the datum of (17.1), the amplitude $A_0$ and the cutoff $\chi_0$, with $R_0$ a radius that holds the support of $\chi_0$. Then come the profile $F$, linear on $|s|\le s_0$, the envelope bump `fBump`, and the stream function $H$ of the stirring with its support radius $R_H$. The smooth step $\eta$ switches a stage on, the bump $\eta_2$ shapes the kick, and $\phi_0$ is a radial bump of mass one that the force formulas use. $C_{\mathrm{cell}}$ sets the first tube, $s_*$ is the first tilt, $q_0$ starts the tower exponents $Q_m=q_0+m$, and $H_2$, $H_1'$ and $H_2'$ bound $\eta_2$, $\eta'$ and $\eta_2'$. The last two letters size the kick. The largest kick searched in the first stage is $\lambda_{\max}=c_\Lambda\Lambda_1\sin s_*$, from [[AffineCore.steerRange]].

The range [[AffineCore.DesignParams.Admissible]] has forty-one clauses. Most say that a profile is smooth, radial, supported in a ball or equal to something simple near the origin. A few of them carry the weight of [An exactly affine core](#/chapter/an-exactly-affine-core).

```lean
-- from AffineCore.Design.Statement.Schedule
  F_linear : ∀ s : ℝ, |s| ≤ P.s0 → P.F s = s
...
  H_core : ∀ x : R2, ‖x‖ < P.R0 + 1 → P.H x = ‖x‖ ^ 2 / 2
...
  eta2_integral : ∫ y : ℝ, P.eta2 y = 1
...
  eta2_bound : ∀ y : ℝ, |P.eta2 y| ≤ P.H2
...
  four_le_Cell : 4 ≤ P.Cell
...
  q0_large : 200 ≤ P.q0
```

`F_linear` makes the base exactly linear in its strip, and `H_core` makes the stirring a rigid rotation on the ball of radius $R_0+1$. `eta2_integral` fixes the total push of the kick. With `q0_large` and the witness value $q_0=200$, the exponent $Q_3=q_0+3$ of the first largeness condition is $203$.

The exponents that are not letters sit next to the structure, one definition each.

```lean
-- from AffineCore.Design.Statement.Schedule
@[expose]
def beta : ℝ := 1 / 8

@[expose]
def suppExp : ℝ := 3

@[expose]
def gaugeExpN : ℕ := 4

@[expose]
def gaugeExpLog : ℕ := 10

@[expose]
def seedSlack : ℝ := 6

@[expose]
def thetaStarExp : ℝ := 7 / 8

@[expose]
def levelGainExp : ℕ := 5
```

They are the $\beta=1/8$ of the gradient scale $N_m^{1/8}$, the $N_m^{-3}$ of the core radius, the gauge $\Pi_m=N_{m-1}^4(\log N_m)^{10}$ of Theorem A, the seed amplitude $N_m^{-(k_m+6)}$ of a new layer, its target $C_\Theta N_m^{-7/8}$, and the level gain $\Pi_m^5N_m^{-7/8}$. The rest of the design is free.

## An inhabitant of the design range

::: plain
To show the design range is not empty, the proof builds one design by hand. Every profile in it is made from a single smooth step that Mathlib already has. Most sizes are small whole numbers, and the few that are not are formulas in one of them.
:::

[[AffineCore.DesignParams.AdmissibleInhabited]] asks for a design in range, and its proof gives [[AffineCore.DesignParams.AdmissibleInhabited.designW]]. Every profile of the witness is built from $\eta_{\mathrm{st}}$, Mathlib's `Real.smoothTransition`, which is $0$ below $0$, $1$ above $1$ and smooth in between. The kick bump is the product of a rising and a falling step, divided by its mass.

```lean
-- from AffineCore.Design.Proofs.DesignParams.AdmissibleInhabited
def eta2Raw (y : ℝ) : ℝ := Real.smoothTransition (4 * y - 1) * Real.smoothTransition (3 - 4 * y)
...
def eta2Mass : ℝ := ∫ y, eta2Raw y
...
def eta2W (y : ℝ) : ℝ := eta2Mass⁻¹ * eta2Raw y
```

The raw bump vanishes outside $[1/4,3/4]$. On $[1/4,1/2]$ the second factor is $1$, because $3-4y\ge1$ there, and on $[1/2,3/4]$ the first factor is $1$. So the mass is twice $\int_{1/4}^{1/2}\eta_{\mathrm{st}}(4y-1)\,dy$, which is $\tfrac12\int_0^1\eta_{\mathrm{st}}$. The smooth step satisfies $\eta_{\mathrm{st}}(u)+\eta_{\mathrm{st}}(1-u)=1$, so its integral over $[0,1]$ is $1/2$ and the mass is exactly $1/4$. Lean never computes this. It proves only that the mass is positive and that the raw bump is at most $1$. The design reads the bound $H_2$ off the mass without evaluating it, and the whole design is written in terms of that one letter.

```lean
-- from AffineCore.Design.Proofs.DesignParams.AdmissibleInhabited
def H2W : ℝ := eta2Mass⁻¹ + 2

theorem two_le_H2W : 2 ≤ H2W := by
  have h0 : 0 ≤ eta2Mass⁻¹ := inv_nonneg.2 eta2Mass_pos.le
  unfold H2W; linarith

@[expose]
def designW : DesignParams where
  A0 := 1
  chi0 := chi0W
  R0 := 4
  s0 := 1 / 2
  sStar := 1 / (100 * H2W ^ 2)
  F := FW
  fBump := fBumpW
  H := HW
  RH := 7
  eta := Real.smoothTransition
  eta2 := eta2W
  phi0 := phi0W
  Cell := 4
  q0 := 200
  H2 := H2W
  H1p := H1pW
  H2p := H2pW
  cLam := 3
  Lambda1 := 6 * H2W
```

With the mass equal to $1/4$, $H_2=6$, $s_*=1/3600$ and $\Lambda_1=36$. The bound `eta2_bound` needs $|\eta_2|\le H_2$, and the witness proves it from $\eta_{2,\mathrm{raw}}\le1$ alone.

```lean
-- from AffineCore.Design.Proofs.DesignParams.AdmissibleInhabited
  eta2_bound := fun y ↦ by
    change |eta2Mass⁻¹ * eta2Raw y| ≤ eta2Mass⁻¹ + 2
    have h0 : 0 ≤ eta2Mass⁻¹ := inv_nonneg.2 eta2Mass_pos.le
    have h1 := eta2Raw_le_one y
    rw [abs_of_nonneg (mul_nonneg h0 (eta2Raw_nonneg y))]
    nlinarith
```

The true maximum of $\eta_2$ is $4$, at $y=1/2$, so the $+2$ is slack that makes $H_2\ge2$ without a computation. The derivative bounds are suprema, $H_1'$ of $|\eta_{\mathrm{st}}'|$ over $[0,1]$ and $H_2'$ of $|\eta_2'|$ over $[1/4,3/4]$. Lean proves that they bound the derivatives and nothing about their size. Numerically $\eta_{\mathrm{st}}'$ peaks at $u=1/2$ with value $2$, so $H_1'=2$ and $H_2'=4\cdot4\cdot2=32$.

The spatial profiles are steps of $|x|^2$. The cutoff is $\eta_{\mathrm{st}}(9-|x|^2)$, which is $1$ for $|x|\le\sqrt8=2.83$ and $0$ for $|x|\ge3$, so it is a valid radial cutoff with support inside $R_0=4$. The stream function is $\tfrac12|x|^2\,\eta_{\mathrm{st}}(37-|x|^2)$, equal to $|x|^2/2$ for $|x|\le6$ and zero beyond $\sqrt{37}=6.08<R_H=7$. `H_core` asks for $|x|<R_0+1=5$, so one unit of room is spare. The envelope $\eta_{\mathrm{st}}\big((15/16-|x|^2)\cdot16/11\big)$ is $1$ exactly on $|x|\le1/2$ and vanishes from $|x|=\sqrt{15/16}=0.968$ on.

![The letters of the three ranges, their ranges in Lean and the witness values](assets/ch18-letters.png "The design letters, the window letters and the Theorem A letters, each with its range as Lean states it and the value of the witness. A dagger marks a value defined through an integral or a supremum, which Lean bounds but never evaluates. The shaded row is one of the ranges the witness meets with equality.")

[Figure 18.1](#/chapter/letters-instead-of-numbers/figure-ch18-letters) collects the three groups of letters. The design table is the one just built. Its shaded row is $\Lambda_1\ge2c_\Lambda H_2$, which the witness meets with equality, $2\cdot3\cdot6=36$.

## Windows and compatibility

::: plain
Lemma S describes where each stage lands: how long the new covector is, how much the layer grows, how strong the kick must be. These landing zones are windows, and their edges are letters too. A short list of inequalities ties the windows to the design, and the same witness satisfies them for every starting temperature.
:::

The analysis of one stage, Lemma S, is stated for windows [[AffineCore.LemmaSWindows]], twenty-two real letters. Among them, $\zeta_{\mathrm{lo}}\le|\zeta_j|\le\zeta_{\mathrm{hi}}$ bounds the covector of every landed layer, $[G_{\mathrm{lo}},G_{\mathrm{hi}}]$ holds the log gain of a stage, and $\bar v$ bounds the kick strength in units of the log gain times the sine of the tilt. Their range [[AffineCore.LemmaSWindows.Valid]] has twenty-two clauses of which these are typical.

```lean
-- from AffineCore.Design.Statement.Windows
  vbar_gt : 3 / 2 < W.vbar
...
  zetaHi_gt : 3 / 2 < W.zetaHi
...
  Glo_lt : W.Glo < 1 + I0
...
  Ghi_gt : 1 + W.vbar < W.Ghi
...
  CTheta_gt : (1 + W.COmHat) * Real.exp W.Ghi < W.CTheta
```

Each clause makes a window wide enough to hold what Lemma S proves. For stages after the first, the log gain is shown to lie in $[1+I_0-\varepsilon,\,1+\bar v+\varepsilon]$, with

$$
I_0=\int_0^1\frac{d\tau}{(1+\tau^2/2)^2\,(1+\tau)} ,
$$

[[AffineCore.I0]], and the window $[G_{\mathrm{lo}},G_{\mathrm{hi}}]$ must contain that interval for small $\varepsilon$. That is `Glo_lt` and `Ghi_gt`.

The windows and the design meet in [[AffineCore.DesignParams.Compatible]], ten clauses that no range can state alone.

```lean
-- from AffineCore.Design.Statement.LemmaS
structure Compatible (P : DesignParams) (W : LemmaSWindows) : Prop where
  vbar_lt_cLam : W.vbar < P.cLam
  Lambda1_ge : 2 * P.cLam * P.H2 ≤ P.Lambda1
  sStar_le : P.sStar ≤ 1 / 8
  zPlus_le : P.zPlus ≤ 1 / 4
  Cphi_gt : P.cLam * P.H2 < W.Cphi
  CWall_gt : 1 + P.cLam < W.CWall
  cv_gt : max W.vbar (P.cLam - 1 / 2) < W.cv
  COmHat_gt : max W.cv P.cv1 < W.COmHat
  Cst_gt : 4 + P.cLam + P.Lambda1⁻¹ < W.Cst
  Ch_gt : P.sStar < W.Ch
```

The letter $z_+=c_\Lambda\Lambda_1H_2\sin s_*$ is [[AffineCore.DesignParams.zPlus]], the largest first-stage kick times the bound of its bump. `zPlus_le` keeps it below $1/4$. [[AffineCore.DesignParams.CompatibleInhabited]] asks for a design and windows that are admissible, valid and compatible together. Its proof keeps `designW` and adds [[AffineCore.DesignParams.CompatibleInhabited.windowsW]].

```lean
-- from AffineCore.Design.Proofs.DesignParams.CompatibleInhabited
def windowsW : LemmaSWindows where
  vbar := 9 / 4
  cv := 3
  cW := 1 / 4
  CW := 5
  CWall := 5
  zetaLo := 3 / 4
  zetaHi := 2
  zeta2Lo := 3 / 8
  cvth := 1 / 2
  Cvth := 2
  Cphi := 7 * DesignParams.AdmissibleInhabited.H2W
  CS := 2
  Glo := 1 / 2
  Ghi := 4
  GallLo := 1 / 2
  GallHi := 4
  cA := 1 / 2
  Ctl := 1
  Cst := 9
  Ch := 1
  COmHat := 13
  CTheta := 15 * Real.exp 4
```

Most clauses then close by `norm_num` on these fractions. The others need a short argument, and each avoids computing something. Two of them show how. The integral $I_0$ is $0.5565$, and the lower window $1/2$ is far below $1+I_0$, so the proof uses only $I_0\ge0$.

```lean
-- from AffineCore.Design.Proofs.DesignParams.CompatibleInhabited
theorem I0_nonneg : 0 ≤ I0 := by
  unfold I0
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro τ hτ
  obtain ⟨h0, _⟩ := hτ
  positivity
...
  Glo_lt := by
    change (1 / 2 : ℝ) < 1 + I0
    linarith [I0_nonneg]
```

The other is $z_+\le1/4$. With the witness, $z_+=3\cdot6H_2\cdot H_2\cdot\sin\!\big(1/(100H_2^2)\big)$. The proof bounds $\sin x\le x$ and the $H_2$ cancel, leaving $18/100$ whatever $H_2$ is.

```lean
-- from AffineCore.Design.Proofs.DesignParams.CompatibleInhabited
    calc 3 * (6 * DesignParams.AdmissibleInhabited.H2W) * DesignParams.AdmissibleInhabited.H2W *
          Real.sin (1 / (100 * DesignParams.AdmissibleInhabited.H2W ^ 2))
        ≤ 3 * (6 * DesignParams.AdmissibleInhabited.H2W) * DesignParams.AdmissibleInhabited.H2W *
          (1 / (100 * DesignParams.AdmissibleInhabited.H2W ^ 2)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 18 / 100 := by field_simp; ring
      _ ≤ 1 / 4 := by norm_num
```

This is why $s_*$ and $\Lambda_1$ are formulas in $H_2$ and not numbers. At $H_2=6$ the true value is $z_+=0.17999999769$, a hair below $18/100$ because $\sin x<x$.

[Figure 18.2](#/chapter/letters-instead-of-numbers/figure-ch18-compatible-region) holds every other letter at its witness value and imposes the ten clauses one at a time on the pair $(c_\Lambda,\Lambda_1)$. Five of them cut the plane, and they leave $9/4<c_\Lambda<13/4$ with $12c_\Lambda\le\Lambda_1$ and $c_\Lambda\Lambda_1\le1/(24\sin(1/3600))=150.0$, a region with room in it and the witness $(3,36)$ on its lower edge.

![An animation of a plane with axes cLam and Λ1, in which a green allowed region is cut down by one inequality after another, each cut shown in orange before it turns grey, while the view zooms in. At the end a four-sided region bounded by two vertical lines, a rising line and a hyperbola is left, with the witness point (3, 36) on the rising line. A list of the ten clauses beside it marks each one as cutting the region, already holding there, or not involving these two letters.](assets/ch18-compatible-region.gif "The ten clauses of Compatible imposed in Lean's order on the plane of cLam and Λ1, with every other letter at the witness designW and windowsW, so H2 = 6 and s* = 1/3600. Orange marks what a clause removes, grey what earlier clauses removed, and the view zooms to what is left after each cut. Five clauses cut, three already hold on what remains and two do not involve these letters. The region left is 9/4 < cLam < 13/4 and 12 cLam ≤ Λ1 ≤ 150.0/cLam, and the witness (3, 36) lies on its lower edge, where Lambda1_ge holds with equality.")

The witness has $A_0=1$ and one particular cutoff, but [[AffineCore.External.Theorem1]] is about every $A_0\ge1$ and every radial cutoff. [[AffineCore.DesignParams.DesignForInhabited]] asks for a compatible pair with any prescribed $A_0$ and $\chi_0$, and its proof rescales. It takes the pair from `CompatibleInhabited.proof`, finds a radius $R$ whose ball holds the support of $\chi_0$, and replaces five letters.

```lean
-- from AffineCore.Design.Proofs.DesignParams.DesignForInhabited
  obtain ⟨P, W, hP, hW, hC⟩ := CompatibleInhabited.proof
  obtain ⟨R, hR⟩ := (hχ.2.1 : IsCompact (tsupport χ₀)).isBounded.subset_ball 0
  set R₀ : ℝ := max P.R0 R
  set c : ℝ := (R₀ + 1) / (P.R0 + 1) with hc
...
  let P' : DesignParams :=
    { P with
      A0 := A₀, chi0 := χ₀, R0 := R₀, RH := c * P.RH + 1
      H := fun x ↦ c ^ 2 * P.H (c⁻¹ • x) }
```

If the radius found for $\chi_0$ is $R=10$, then $R_0=10$ and $c=11/5$. The new stream function $c^2H(x/c)$ equals $|x|^2/2$ wherever $|x/c|<5$, that is on $|x|<11=R_0+1$, and $R_H$ grows from $7$ to $16.4$. The windows stay as they were. No clause of `Compatible` mentions $A_0$, $\chi_0$, $R_0$, $H$ or $R_H$, so the proof ends by handing the ten compatibility facts on unchanged. One set of windows serves every datum.

## The Theorem A letters

::: plain
Theorem A controls how fast everything in a stage changes in time. Its constants form a third small group of letters. Their witness is short, but one of them is enormous, and it decides how small the error allowance of the whole proof has to be.
:::

Theorem A, [[AffineCore.TheoremA.ThmAClosed]], bounds time derivatives of the skeleton by powers of the gauge, as [An exactly affine core](#/chapter/an-exactly-affine-core) described. Its constants are six letters, [[AffineCore.TheoremA.Letters]]. [[AffineCore.TheoremA.Letters.Valid]] asks each to be positive, and [[AffineCore.TheoremA.Letters.Order]] asks the rest, for a given error $\varepsilon$.

```lean
-- from AffineCore.Gauge.Statement.TheoremA.Letters
structure Order (A : Letters) (W : LemmaSWindows) (P : DesignParams) (eps : ℝ) : Prop where

  cUnit_lower : 1 + 2 * eps ≤ A.cUnit

  cUnit_upper : 1 ≤ (1 - eps) * A.cUnit

  cCross_ge : 4 ≤ A.cCross

  cross_unit : 3 - eps ≤ (1 - eps) * (A.cCross * A.cUnit)

  cQ_ge_two : 2 ≤ A.cQ

  cQ_ge_sum : 2 * ((P.q0 : ℝ) + 3) ^ 12 * W.zetaHi * Real.exp (W.Ghi - W.Glo / 2) +
    P.cLam * P.Lambda1 * P.sStar + 3 ≤ A.cQ
```

[[AffineCore.TheoremA.LettersForInhabited]] asks, for every valid window and every design, for letters that satisfy `Order` at every $\varepsilon\in[0,1/4]$. The witness [[AffineCore.TheoremA.LettersForInhabited.lettersForInhabitedWitness]] sets $c_{\mathrm{unit}}=2$, $c_{\mathrm{cross}}=4$, three letters to $1$, and $c_Q$ to the maximum of $2$ and the sum that `cQ_ge_sum` asks for, so the last two clauses hold by construction.

```lean
-- from AffineCore.Gauge.Proofs.TheoremA.LettersForInhabited
def lettersForInhabitedWitness (W : LemmaSWindows) (P : DesignParams) : Letters where
  cTheta0 := 1
  cUnit := 2
  cQ := max 2 (2 * ((P.q0 : ℝ) + 3) ^ 12 * W.zetaHi * Real.exp (W.Ghi - W.Glo / 2) +
    P.cLam * P.Lambda1 * P.sStar + 3)
  cDbelow := 1
  cZetaDer := 1
  cCross := 4
```

With $c_{\mathrm{unit}}=2$ the first two clauses hold for $\varepsilon\le1/2$, and `cross_unit` reads $3-\varepsilon\le8(1-\varepsilon)$, true for $\varepsilon\le5/7$. The statement asks only for $\varepsilon\le1/4$. The sum in $c_Q$ is large. For the witness design and windows it is $2\cdot203^{12}\cdot2\cdot e^{3.75}+0.03+3$, and with $203^{12}=4.90\times10^{27}$ that gives $c_Q=8.33\times10^{29}$.

The error allowance has to be small against every letter at once. [[AffineCore.TheoremA.EpsSmall]] says so through one gauge, a sum of squares of letters from all three groups.

```lean
-- from AffineCore.Gauge.Statement.TheoremA.Letters
@[expose]
def letterGauge (W : LemmaSWindows) (A : Letters) (P : DesignParams) : ℝ :=
  2 + W.CW ^ 2 + W.Cvth ^ 2 + W.Cphi ^ 2 + W.zetaHi ^ 2 +
    (W.zetaLo⁻¹) ^ 2 + W.COmHat ^ 2 + W.rhoPlus ^ 2 + W.CWall ^ 2 +
      A.cUnit ^ 2 + A.cQ ^ 2 + A.cZetaDer ^ 2 + A.cCross ^ 2 +
      P.cLam ^ 2 + (P.cLam⁻¹) ^ 2 + P.zPlus ^ 2 + P.psiPlus ^ 2 + P.sStar ^ 2 + P.Lambda1 ^ 2 + P.H2 ^ 2

@[expose]
def EpsSmall (W : LemmaSWindows) (A : Letters) (P : DesignParams) (eps : ℝ) : Prop :=
  0 ≤ eps ∧ eps * letterGauge W A P ^ 8 ≤ 1
```

The $c_Q^2$ term dominates, and the gauge is $6.94\times10^{59}$. Its eighth power is $5.37\times10^{478}$, so `EpsSmall` needs $\varepsilon\le1.86\times10^{-479}$. Nobody would choose such a number by hand. The proof never writes it down. It asks for $\varepsilon\cdot g^8\le1$ and later sets $\varepsilon$ to a minimum that includes $1/(g^8+1)$.

Two more groups follow the same pattern. [[AffineCore.ProfileBounds]] holds bounds on the derivatives of every order of the six profiles. [[AffineCore.ProfileBounds.HoldsInhabited]] is proved from smoothness and the shape of each profile alone: each derivative is continuous and either has compact support, is periodic (for $F$) or is constant on each side of $[0,1]$ (for $\eta$), and so is bounded, and partial sums of the bounds make them increasing in the order. No bound is ever computed. The cascade has one letter, $c_K\ge1$ ([[AffineCore.Cascade.CascadeLetters.CascadeLettersInhabited]]). The assembly picks it as $\max(1,2^{10}C_\Theta^2)$ in [[AffineCore.Assembly.XClassBlowupOfPartsStatement.t1pCascadeLetters]], which is $6.87\times10^{8}$ for $C_\Theta=15e^4=819$.

## Thresholds without values

::: plain
The proof needs the first frequency to be large, and it lists every condition that large means. Each condition only asks that some slowly growing function of the frequency beat a constant. So each holds from some point on, and Lean proves that one point works for all of them together without ever saying where it is.
:::

The hypothesis [[AffineCore.Interface.Largeness]] on $N_1$ has eleven clauses, and two of them show their shape.

```lean
-- from AffineCore.Interface.Statement.Threshold
@[expose]
def LargenessN1 (P : DesignParams) (N1 : ℝ) : Prop :=
  (Q P 3 : ℝ) ^ 3 ≤ Real.log N1

@[expose]
def LargenessN2 (W : LemmaSWindows) (ε N1 : ℝ) : Prop :=
  max (max ε⁻¹ W.CK) 2 ≤ (5 + beta) * Real.log N1
```

Each clause compares something built from the letters with a function of $N_1$ that tends to infinity, at the first stage or along the whole tower. [[AffineCore.Interface.ThresholdExists]] asks for a threshold $N_*$ beyond which all of them hold. Its proof turns each clause into a statement that holds eventually along `atTop` and intersects them.

```lean
-- from AffineCore.Interface.Proofs.ThresholdExists
theorem ThresholdExists.proof : ThresholdExists := by
  intro W _ P hP ε hε K
...
  have f0 : ∀ᶠ N1 : ℝ in atTop, Real.exp 1 < N1 := eventually_gt_atTop _
  have f1 : ∀ᶠ N1 : ℝ in atTop, 1 < N1 := eventually_gt_atTop 1
  have f2 : ∀ᶠ N1 : ℝ in atTop, 1 ≤ Real.log N1 :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)
  have f3 : ∀ᶠ N1 : ℝ in atTop, (Q P 3 : ℝ) ^ 3 ≤ Real.log N1 :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
...
  obtain ⟨Nstar, hN⟩ := Filter.eventually_atTop.mp hall
  exact ⟨Nstar, hN⟩
```

A finite intersection of eventually true statements is eventually true, and `Filter.eventually_atTop` turns that into a number $N_*$ with nothing known about its size. Forty-two such facts go in.

The numbers hidden in $N_*$ can be computed for the witness. [[AffineCore.Interface.LargenessN1]] asks $\log N_1\ge203^3=8{,}365{,}427$, the floor from which the tower of [An exactly affine core](#/chapter/an-exactly-affine-core) was drawn. The second half of [[AffineCore.Interface.LargenessN3]] asks $4\log C_\Sigma\le\log\log N_1$, with $C_\Sigma=\zeta_{\mathrm{hi}}e^{G_{\mathrm{hi}}}=2e^4=109.2$, so $\log N_1\ge C_\Sigma^4=1.42\times10^8$, seventeen times that floor. [[AffineCore.Interface.LargenessN2]] holds $\varepsilon^{-1}$ against $5.125\log N_1$, and with $\varepsilon\le1.86\times10^{-479}$ that means $\log N_1\ge1.05\times10^{478}$. $N_1$ then has more than $4.5\times10^{477}$ decimal digits.

The order in which the proof makes its choices matters, because each threshold may depend on everything chosen before it. The assembly fixes the design and windows first, then the profile bounds, the Theorem A letters and the constants $C_n$, then the cap $\varepsilon_0$ of Lemma S, then $\varepsilon$, and only then the thresholds.

```lean
-- from AffineCore.Assembly.Proofs.XClassBlowupOfParts
  obtain ⟨P, W, hP, hPA, hPχ, hW, hC⟩ := hD A₀ hA₀ χ₀ hχ₀
  obtain ⟨B, hB⟩ := hH P hP
  obtain ⟨A, hAv, hAo⟩ := hL W hW P
  obtain ⟨C, hCc, hC0, hCm, hAε⟩ := hA W A P B hW hAv hP hC hB
  obtain ⟨ε₀, hε₀, hε₀le, hSε⟩ := hS W hW P hP hC

  set g : ℝ := TheoremA.letterGauge W A P ^ 8 with hg
  set ε : ℝ := min ε₀ (min (t1pEpsH5 W) (1 / (g + 1)))
...
  obtain ⟨NA, hNA⟩ := hAε _ hOrd hSmall
  obtain ⟨NS, hNS⟩ := hSε _ hεpos hεle₀
  obtain ⟨NT, hNT⟩ := hT W hW P hP _ hεpos
    (masterK (t1pCascadeLetters W).cK (CRcOf P) (Cbar C) rfrak LC)
  set N1 : ℝ := max (max (max NS NA) NT) (max Ncasc N57)
```

The middle term of the minimum is $\log\big(C_\Theta/((1+\widehat C_\Omega)e^{G_{\mathrm{hi}}})\big)$, which is $\log(15/14)=0.069$ for the witness, since `CTheta_gt` holds with $15e^4>14e^4$. The same $\varepsilon$ goes into `EpsSmall`, into Lemma S and into the largeness conditions, and $N_1$ is the largest of the thresholds that come out. [[AffineCore.Interface.OrderOfChoice]] then lets the proof choose the number of derivatives $k_m$ from $N_1$. It is the largest $j\le Q_m/120$ whose master threshold $K_j$ lies below $\log N_m$.

## Boxes as propositions

::: plain
Inside a stage the proof keeps many quantities in bands: the covector length between one half and two, an amplitude below a cap, an angle near its target. It assumes each quantity stays in a band, proves that it then stays in a narrower band, and concludes that it never leaves. The bands are written with letters, and so is the gap between the wide band and the narrow one.
:::

The original planar proof checks its bootstrap boxes by interval arithmetic. Here a box is a Lean structure. [[AffineCore.Protocol.StageSetup.Boxes]] is a list of $n$ observables $f_i$ on the stage state, each with an assumed band $[\mathrm{lo}_i,\mathrm{hi}_i]$ and a recovered band $[\mathrm{lo}'_i,\mathrm{hi}'_i]$, together with a compact set $C$. A single entry is a {{c18.boxspec}}, [[AffineCore.Protocol.StageSetup.Boxes.BoxSpec]].

```lean
-- from AffineCore.Skeleton.Framework.RunBoxes
@[expose]
def InAssumed {m : ℕ} (B : Boxes m) (x : StageState (m + 1)) : Prop :=
  ∀ i, B.lo i ≤ B.f i x ∧ B.f i x ≤ B.hi i

@[expose]
def InRecovered {m : ℕ} (B : Boxes m) (x : StageState (m + 1)) : Prop :=
  x ∈ B.C ∧ ∀ i, B.lo' i ≤ B.f i x ∧ B.f i x ≤ B.hi' i

structure WellFormed {m : ℕ} (B : Boxes m) (U : Set (StageState (m + 1))) : Prop where
  cont : ∀ i, ContinuousOn (B.f i) U
  lo_strict : ∀ i, B.lo i < B.lo' i
  hi_strict : ∀ i, B.hi' i < B.hi i
  compact : IsCompact B.C
  subset : B.C ⊆ U
```

A box is well formed when the recovered band lies strictly inside the assumed one. Its recovery is a proposition about every solution. [[AffineCore.Protocol.StageSetup.Boxes.RecoverLower]] says that any solution of the stage field that starts at the planted state and stays in the assumed bands up to a time $c$ keeps observable $i$ above its recovered lower edge up to $c$.

```lean
-- from AffineCore.Skeleton.Framework.RunBoxes
def RecoverLower {m : ℕ} (B : Boxes m) (v : ℝ → StageState (m + 1) → StageState (m + 1))
    (U : Set (StageState (m + 1))) (t0 tend : ℝ) (x0 : StageState (m + 1)) (i : Fin B.n) : Prop :=
  ∀ c ∈ Icc t0 tend, ∀ x : ℝ → StageState (m + 1), ODE.SolvesOn v U t0 c x → x t0 = x0 →
    (∀ t ∈ Icc t0 c, B.InAssumed (x t)) → ∀ t ∈ Icc t0 c, B.lo' i ≤ B.f i (x t)
```

The growth phase of a stage carries nine boxes and more for the older layers. [[AffineCore.Skeleton.StageAux.BoxesGrowth.specs]] lists them, and the fifth is the length of the covector of the newest layer.

```lean
-- from AffineCore.Skeleton.Framework.StageAux.BoxesGrowth
def boxZetaLenTop (c : Consts) {n : ℕ} (P : Planting (n + 1)) : BoxSpec n :=
  ⟨fun x ↦ ‖Readings.zeta P x (Fin.last n)‖, c.chiLoA, c.chiHiA, c.chiLoR, c.chiHiR⟩
```

Its four edges come from [[AffineCore.Skeleton.StageAux.BoxesGrowth.Consts.ofLetters]], which fills every box constant of the growth phase from the windows, the stage letters, the design and two error sizes $\varepsilon$ and $\varepsilon_s$.

```lean
-- from AffineCore.Skeleton.Leaves.ConstsOfLetters
  chiLoA := 1 / 2
  chiLoR := 1 - L.kGrowthDrift * εs
  chiHiR := 1 + 2 * (L.kGrowthDrift * εs)
  chiHiA := 2
```

The covector length is assumed to stay in $[1/2,2]$ and recovered in $[1-k\varepsilon_s,\,1+2k\varepsilon_s]$, with $k$ the letter `kGrowthDrift`. Its bands are strictly nested when $2k\varepsilon_s<1$, and that is a clause of the smallness range, used as it stands.

```lean
-- from AffineCore.Skeleton.Leaves.ConstsOfLetters
  chiLo := by
    change (1 : ℝ) / 2 < 1 - L.kGrowthDrift * εs
    have h := hsmall.growthDrift_half
    linarith
```

The stage letters are the largest group. [[AffineCore.LemmaS.StageLetters]] has sixty-five of them, [[AffineCore.LemmaS.StageLetters.Dominates]] ties them to the windows and the design in 103 clauses, and [[AffineCore.LemmaS.SmallEnough]] lists 163 conditions on $\varepsilon_s$. One of the domination clauses asks $k\ge88\,C_W C_{\vartheta}^2C_S$, which is $88\cdot5\cdot4\cdot2=3520$ for the witness windows, so $\varepsilon_s<1/7040$. With $k=3520$ and $\varepsilon_s=10^{-5}$ the recovered band would be $[0.9648,1.0704]$, well inside $[1/2,2]$. [[AffineCore.LemmaS.SmallEnoughInhabited]] gives a cap $\varepsilon_{s,0}$ below which all 163 hold, with no value attached. The stage letters themselves come from [[AffineCore.LemmaS.ModelLinksInhabited]], which produces them together with their domination from the bounds on the reduced steering model that it takes as hypotheses, such as [[AffineCore.LemmaS.ReducedRampVorticityLowerStatement]].

## The stage schema

::: plain
Every stage of the protocol has the same shape: grow, blend, steer, kick and land. The proof states once, for an abstract stage, what must be checked about the boxes of each phase, and proves once that these checks give the stage its conclusions. Each concrete stage then only fills in its boxes.
:::

A stage is packaged as [[AffineCore.Protocol.StageSetup]], and what the proof must check about it is the structure [[AffineCore.Protocol.StageSetup.StageLeaves]], twenty fields. Each phase contributes three: its boxes are well formed, its starting state lies in its recovered bands, and the recovery holds. For the growth phase the recovery is this field.

```lean
-- from AffineCore.Skeleton.Framework.StageSchema
  recoverG : ∀ c ∈ Icc S.tin (S.thor), ∀ x : ℝ → StageState (m + 1),
    ODE.SolvesOn (StageField.growthField pr S.P) (S.U th) S.tin c x → x S.tin = S.x0 →
    (∀ t ∈ Icc S.tin c, D.G.Assumed (x t)) → ∀ t ∈ Icc S.tin c, D.G.Recovered (x t)
```

One field carries the structure of [An exactly affine core](#/chapter/an-exactly-affine-core) into the schema. The stage field is affine in the kick strength $\lambda$, with a smooth coefficient.

```lean
-- from AffineCore.Skeleton.Framework.StageSchema
  affine : ∃ f1 : ℝ → StageState (m + 1) → StageState (m + 1),
    ContDiffOn ℝ 1 (fun p : ℝ × StageState (m + 1) ↦ f1 p.1 p.2) (univ ×ˢ S.U th) ∧
    ∀ l t x, S.fieldAt pr th l t x = S.fieldAt pr th 0 t x + l • f1 t x
```

The field `signs` asks that the landing function be negative at $\lambda=0$ and nonnegative at $\lambda_{\max}$. The conclusions [[AffineCore.Protocol.StageSetup.StageConclusions]] include that the landing root $\lambda$ lies in $(0,\lambda_{\max}]$, that the landing function vanishes there and is negative below it, and that the stage trajectory is the one with that kick. The schema [[AffineCore.Protocol.StageSetup.StageLeaves.conclusions]] says that the leaves give the conclusions, for every stage.

```lean
-- from AffineCore.Skeleton.Framework.StageSchema
theorem conclusions {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ} {S : StageSetup m} {D : StageRunData m}
    (L : StageLeaves pr th S D) : StageConclusions pr th S D := by
```

Its proof has four ingredients. The bootstrap [[AffineCore.ODE.closed_open_of_contDiffOn]] runs once for each of growth, blend and steer. [[AffineCore.ODE.hitTime_spec]] finds the time at which growth reaches its target, [[AffineCore.ODE.continuousOn_param_observable]] makes the landing function continuous in $\lambda$, which is where `affine` enters, and [[AffineCore.ODE.leastRoot_spec]] picks the least root. The bootstrap is the heart of it.

```lean
-- from AffineCore.Framework.ODE.FieldData
    (ht : t0 ≤ t1) (hO : IsOpen O) (hv : ContDiffOn ℝ 1 (fun p : ℝ × E ↦ v p.1 p.2) O)
    (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U) (hUO : Icc t0 t1 ×ˢ U ⊆ O)
    (hg : ∀ i, ContinuousOn (g i) U) (hlt : ∀ i, bnd' i < bnd i)
    (hx0 : x0 ∈ C) (hg0 : ∀ i, g i x0 ≤ bnd' i)
    (recover : ∀ c ∈ Icc t0 t1, ∀ x : ℝ → E, SolvesOn v U t0 c x → x t0 = x0 →
      (∀ t ∈ Icc t0 c, ∀ i, g i (x t) ≤ bnd i) → ∀ t ∈ Icc t0 c, x t ∈ C ∧ ∀ i, g i (x t) ≤ bnd' i) :
    Solvable v U t0 x0 t1 ∧
      ∀ t ∈ Icc t0 t1, flow v U t0 x0 t ∈ C ∧ ∀ i, g i (flow v U t0 x0 t) ≤ bnd' i := by
```

A smooth field has a local solution. As long as it stays in the assumed bands it stays in the strictly narrower recovered bands and in a compact set, so it can neither leave the bands nor blow up, and it exists on the whole interval. Every two-sided box becomes two one-sided constraints $g_i\le\mathrm{bnd}_i$ through [[AffineCore.Protocol.StageSetup.Boxes.toRunData]]. Each concrete stage then reaches its conclusions in one line, [[AffineCore.Skeleton.Step.conclusions_at]], which applies the schema to the leaves that [[AffineCore.Leaves.stageLeaves_of_genHeads]] builds for it.

## Leaves and proof directories

::: plain
The proof is cut into many small statements, each written down once and proved once. A statement lives in one place and its proof in another. The proofs are grouped into directories, and each proof is named after its statement, so a reader can find the proof of any statement by its name.
:::

A {{c18.leaf}} is one proposition of the cut. The box lists of every phase and every stage are one function, [[AffineCore.Leaves.recordOf]], and the leaves are statements about it. Each leaf is stated once for a stage $j$. The lower recovery of the $n$-th growth box is this one.

```lean
-- from AffineCore.Skeleton.Leaves.R05
def AtStage.RecoverGLower (R : LeafData → StageBoxLists) (n : ℕ) (d : LeafData) (j : ℕ) : Prop :=
  let pd := d.pd
  let Sset := Readout.stageSetup pd j
  ∀ hn : n < ((R d).growth pd j).length,
  ∀ c ∈ Icc Sset.tin Sset.thor, ∀ x : ℝ → StageState (j + 1),
    ODE.SolvesOn (StageField.growthField pd.pr Sset.P) (Sset.U pd.th) Sset.tin c x → x Sset.tin = Sset.x0 →
    (∀ t ∈ Icc Sset.tin c, ((R d).gBoxes pd j).InAssumed (x t)) →
    ∀ t ∈ Icc Sset.tin c, (((R d).growth pd j).get ⟨n, hn⟩).lo' ≤ (((R d).growth pd j).get ⟨n, hn⟩).f (x t)
```

The generic leaf takes it at the stage of the datum, and the leaf of stage one takes it at $j=0$ under the standing assumptions of that stage.

```lean
-- from AffineCore.Skeleton.Leaves.R05
def LemSGenRecoverGLower (R : LeafData → StageBoxLists) (n : ℕ) : Prop :=
  ∀ d : LeafData, GenStanding d → AtStage.RecoverGLower R n d d.j
```

[[AffineCore.Leaves.LeafData]] bundles the letters, the error sizes, $N_1$, $k$, the box constants and the stage index, and [[AffineCore.Leaves.GenStanding]] collects the standing assumptions on them. It asks that the letters be in range, that $\varepsilon\le\min(1/4,s_*,C_{\mathrm{tl}})$, that `SmallEnough` hold, and that the growth constants be `GrowthBoxConsts.ofLetters`. [[AffineCore.Leaves.GrowthTopLengthLowerStatement]] is the leaf for index $4$, the covector box of the previous section. The convention is uniform. A statement module defines a proposition `X`, and a proof module under `AffineCore/Proofs` proves a theorem named `X.proof`. The proof of this leaf reads the box off the list and quotes a window lemma.

```lean
-- from AffineCore.Skeleton.Proofs.Leaves.LemSGenRecoverGLowerRecN4
  intro hn c hc x hx hx0 hIn t ht
  have hw := zetaLenTop_window_of _ hst hcb hchi hc ⟨hx, hx0, hIn⟩ ht
  change (specChi cG (protocolData W.CS P N1 k) (j + 1)).lo' ≤
    (specChi cG (protocolData W.CS P N1 k) (j + 1)).f (x t)
  exact hw.1
```

The leaves of one family meet in a structure. [[AffineCore.Leaves.GenHeads]] asks for twenty-one families of leaves about a box record, with each recovery split into lower edges, upper edges and the compact set, and [[AffineCore.Leaves.stageLeaves_of_genHeads]] turns them into `StageLeaves` for every stage in standing. [[AffineCore.Leaves.GenHeadsRec]] is the proposition that `recordOf` has all its heads, and its proof is a list of other `.proof` theorems.

```lean
-- from AffineCore.Skeleton.Proofs.Leaves.GenHeadsRec
theorem GenHeadsRec.proof : GenHeadsRec :=
  ⟨LemSGenRegularInputs.proof,
    LemSGenLengths.proof,
    LemSGenFitRec.proof,
    LemSGenWfGRec.proof,
    LemSGenWfBRec.proof,
    LemSGenWfSRec.proof,
    LemSGenInitGRec.proof,
    family_of_fixed_and_from 9
      (by
        intro n hn
        interval_cases n
        · exact GrowthPrevTiltLowerStatement.proof
```

The first nine growth boxes each get a leaf of their own, and the boxes for the older layers share one leaf, [[AffineCore.Leaves.LemSGenRecoverGLowerFromRec]].

A {{c18.proofdir}} is the directory `Proofs` of one of the six steps of `AffineCore`, such as `AffineCore/Skeleton/Proofs` or `AffineCore/Cascade/Proofs`, or the directory `AffineCore/Proofs/External`. The seven hold 407 proof modules and 398 `.proof` theorems between them. Most proof modules import statements only, and the others mostly borrow a helper lemma from another proof module. Outside the gauge and interface steps, a proof that needs another result takes it as a hypothesis, and the hypothesis is filled in only when the parts are assembled, in the closing theorem of a step or in the outline. The proofs of the gauge and interface steps import the modules that prove their parts and use those proofs.

![The proof directories of AffineCore and the inputs of the assembled theorem](assets/ch18-rounds.png "Left: the number of proof modules in the proof directory of each step of AffineCore, in step order, and in Proofs/External, and in orange those that import another proof module. The leaf statement modules of the Leaves directories are counted apart. Right: the 20 parts of XClassBlowupOfPartsStatement, grouped by the directory that proves them.")

[Figure 18.3](#/chapter/letters-instead-of-numbers/figure-ch18-rounds) shows the shape. The proof directory of the skeleton is the largest, and 136 of its 234 modules are in `Skeleton/Proofs/Leaves`, 106 of which each prove one generic leaf. In all, 170 proof modules import another proof module, most of them only to reuse a helper lemma. Ten use what another proof module proves. Four, like `GenHeadsRec`, collect leaves or closed statements, one assembles Theorem A, and one, in `Proofs/External`, puts the affine-core theorem together. The other four use a result proved in the same directory, as the polar rates [[AffineCore.LemmaS.TiltRatesStatement.proof]] use the covector law [[AffineCore.LemmaS.CovectorTransportStatement.proof]].

## Assembling the theorem

::: plain
At the end every piece is a proven proposition, and one statement says that the pieces together give the theorem. Applying that statement to the pieces is one long proof. A last step translates the result into the words of the published statement.
:::

The assembly is a proposition. [[AffineCore.Assembly.XClassBlowupOfPartsStatement]] says that twenty parts give [[AffineCore.Assembly.XClassBlowupStatement]].

```lean
-- from AffineCore.Assembly.Statement.Main
def XClassBlowupOfPartsStatement : Prop :=
  LemmaS.LemS → TheoremA.LettersForInhabited → TheoremA.ThmAClosed →
  Cascade.CascadeLemmaClosed → Cascade.LevelStructureStatement →
  Cascade.MasterKIndependent → Cascade.OrderChoiceStatement →
  Interface.DeliveredHypsStatement → Interface.ThresholdExists → Interface.OrderOfChoice →
  DesignParams.DesignForInhabited → ProfileBounds.HoldsInhabited → Fields.IsAssembledInhabitedClosed →
  AssemblyFactsStatement → AssembledDataClassStatement → LipschitzClassBelowStatement →
  ReadoutInitialClosed → BlowupReadoutStatement → ClassicalInXClassStatement → XClassUniquenessStatement →
    XClassBlowupStatement
```

The parts are the analysis of a stage, the three letter ranges of this chapter, the cascade, the thresholds and the order of choice, and the propositions about the assembled solution, from its fields and forces to its readouts and its uniqueness. `XClassBlowupStatement` is [[AffineCore.StaircaseBlowupStatement]] with one more clause. It adds uniqueness in a class [[AffineCore.Assembly.InXClass]] of locally Lipschitz, divergence-free fields with bounded energy and gradient, for the weak formulation [[AffineCore.Assembly.SolvesX]] with some pressure distribution. [[AffineCore.Assembly.XClassBlowupOfPartsStatement.proof]] proves the assembly proposition, choosing each constant after the ones it depends on. The theorem that discharges every hypothesis is [[AffineCore.StaircaseBlowupStatement.xClassBlowupStatement]], in the module `AffineCore.Outline`, and it takes one line per step of the proof. Each of the first five steps closes with one theorem: `AffineCore.Design.closed`, `AffineCore.Skeleton.closed`, `AffineCore.Gauge.closed`, `AffineCore.Cascade.closed` and `AffineCore.Interface.closed`. The last step, `AffineCore.Assembly.xClassBlowupStatement_of_steps`, takes their results as hypotheses.

```lean
-- from AffineCore.Outline
theorem StaircaseBlowupStatement.xClassBlowupStatement : Assembly.XClassBlowupStatement := by
  obtain ⟨hDesign, hProfiles⟩ := Design.closed
  have hS := Skeleton.closed
  obtain ⟨hLet, hA⟩ := Gauge.closed
  obtain ⟨hCascade, hLevels, hMaster, hOrderChoice⟩ := Cascade.closed
  obtain ⟨hDelivered, hThreshold, hOrder⟩ := Interface.closed
  exact Assembly.xClassBlowupStatement_of_steps hDesign hProfiles hS hLet hA hCascade hLevels
    hMaster hOrderChoice hDelivered hThreshold hOrder
...
theorem StaircaseBlowupStatement.proof : StaircaseBlowupStatement :=
  Assembly.StaircaseBlowupOfXClassStatement.proof StaircaseBlowupStatement.xClassBlowupStatement
```

In each closing theorem every part is its `.proof` theorem applied to the leaves it needs, and a part or leaf used more than once is named once with a `have`. The gauge and interface steps are the exception: their proofs use the proofs of their parts, `AffineCore.Gauge.closed` is the pair of `LettersForInhabited.proof` and `ThmAClosed.proof`, and `AffineCore.Interface.closed` is the triple of `DeliveredHypsStatement.proof`, `ThresholdExists.proof` and `OrderOfChoice.proof`. The theorem of the last step proves the parts of the assembly in this way and applies `XClassBlowupOfPartsStatement.proof` to the results of the other steps and to them.

```lean
-- from AffineCore.Assembly
  have cascadeFacts := Assembly.CascadeFactsClosed.proof
  have substForces := Planar.SubstForcesStatement.proof rotatedBogovskii rotatedBogovskiiTime
...
  exact Assembly.XClassBlowupOfPartsStatement.proof hS hLet hA hCascade hLevels hMaster
    hOrderChoice hDelivered hThreshold hOrder hDesign hProfiles
...
    Assembly.ClassicalInXClassStatement.proof xClassUniqueness
```

[[AffineCore.Assembly.StaircaseBlowupOfXClassStatement]] drops the extra clause. The result is [[AffineCore.StaircaseBlowupStatement]], which still speaks of the internal staircase, a stage map $S$ whose half amplitudes $A_{S(\tau)}/2$ bound the gradient from below and tend to infinity. [[AffineCore.BlowupStatement]] is the same statement without the staircase and its two clauses, and [[AffineCore.BlowupStatement.proof]] forgets them. The last step, [[AffineCore.External.Theorem1.proof]], restates the result in the vocabulary of the published statement. `AffineCore.External.Theorem1.of_blowupStatement` turns any proof of `BlowupStatement` into the published statement, and `Theorem1.proof` applies it to `BlowupStatement.proof StaircaseBlowupStatement.proof`.

```lean
-- from AffineCore.Proofs.External.Theorem1
theorem Theorem1.of_blowupStatement (hB : AffineCore.BlowupStatement) : Theorem1 := by
  intro A₀ hA χ₀ hχ
  obtain ⟨T, hT, θ, p, fθ, u, fu, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄,
    h₁₅, h₁₆, h₁₇⟩ := hB A₀ hA χ₀ hχ
  exact ⟨T, hT, θ, p, fθ, u, fu, classicalBoussinesq_iff.2 h₁, h₂, h₃,
    fun T' hT' hT'₀ ↦ inLipschitzClass_iff.2 (h₄ T' hT' hT'₀), h₅, h₆, h₇, h₈,
    smoothForce_iff.2 h₉, fun i ↦ smoothForce_iff.2 (h₁₀ i), h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆,
    fun T' hT' hT'₀ θ' u' h ↦ h₁₇ T' hT' hT'₀ θ' u' (inLipschitzClass_iff.1 h)⟩
...
theorem Theorem1.proof : Theorem1 :=
  Theorem1.of_blowupStatement (BlowupStatement.proof StaircaseBlowupStatement.proof)
```

The seventeen clauses pass through unchanged, except that five are rewritten by three bridge lemmas. These equate the classical solution, the smooth force and the Lipschitz class of the library with the definitions the published statement uses. The published datum and the planar operators need no bridge. They unfold to the same terms as the library's own definitions, so the kernel accepts a statement about one as a statement about the other, and nothing is reinterpreted on the way out.

The chain from a letter to the theorem is now complete. The witnesses fix the design at $H_2=6$, the windows at fractions and the Theorem A letters at $c_Q=8.33\times10^{29}$. Every lemma between them and the affine-core theorem holds for any letters in range. Changing a witness value moves only its witness module and the proofs of its range, and the formulas in the assembly follow the new windows by themselves. [Reading the Lean proof](#/chapter/reading-the-lean-proof) explains how the modules are laid out and how the published statement is checked against a separate copy of it.
