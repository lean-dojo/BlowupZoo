---
number: 6
slug: certificates-checked-by-the-kernel
title: Certificates checked by the kernel
summary: How the windows of the reduced equation are proved. Numbers become fixed-point intervals with 60 binary digits, formulas are evaluated by two interpreters proved sound, and every trajectory is trapped in a tube whose walls the field crosses only inward. The smooth step is bounded by a table of 128 cells, the box of starting points is cut into eight sub-boxes, and in the original planar proof 1,897 piece certificates in 664 files are checked by the Lean kernel. The default library keeps the 374 pieces in 126 files that the forced Euler proof reads. The last section follows one error of the partial differential equation into a certificate and on to the landing root.
phases: [certificates]
---

::: plain
The windows of the previous chapter are claims about equations nobody can solve by hand, and they must hold for every starting point in a box and every small error. They are proved by arithmetic on ranges: each number is replaced by a range that surely contains it, and a calculation on ranges gives a range that surely contains the answer. The calculations are huge, so they are written down in advance as certificates, and Lean's kernel redoes each one and checks that it comes out right. How the certificates were found does not matter, only that they check.
:::

[One stage as an ordinary differential equation](#/chapter/one-stage-as-an-ordinary-differential-equation) ended with a list of windows: the crossing time lies in $[1.90026,1.90748]$, the landing root in $[1.47,1.60]$, the landing value of $C$ in $[3.94,4.06]$, and so on. In the construction of Alpöge and Buckmaster [@fluid_lean] these are the facts about the reduced equation that the rest of the proof reads. Each is a statement about every solution that starts in a box of parameters, and the dressed forms are statements about every perturbation in a box of perturbations as well. Nobody can write the solutions down, so the windows are proved with interval arithmetic, and every step of it is a theorem.

A small library, the checker, defines intervals, a language of formulas, and Boolean functions that test a proposed enclosure of a solution. Each Boolean function comes with a soundness theorem: if it returns `true`, the enclosure is correct. The enclosures of the original proof live in 664 certificate files. Those files are data, long lists of integers, and the programs that generated them are not in the repository. That is not a gap. Whatever produced the numbers, the kernel evaluates the Boolean test on them, and by the soundness theorem a test on numbers that do not describe a true enclosure cannot come out `true`. The trust rests on the checker and the kernel, never on the generator.

The certificates described here are those of the original planar proof of the Boussinesq theorem, kept as the library `BoussinesqBlowupOriginal` in `BoussinesqBlowup/Original/`. The default proof of that theorem reads no certificate ([The Boussinesq proof in one pass](#/chapter/the-boussinesq-proof-in-one-pass)). The forced Euler proof reads the dressed windows on the first cell of the box ([The ring tower](#/chapter/the-ring-tower)), so the default library keeps the part of the checker that those windows use and their certificates, 126 files with 374 pieces under `BoussinesqBlowup/Num/Cert/`. The undressed windows, the cells 1 to 7 and the checks of five window clauses that the forced Euler proof does not read are in the original library only. That library has 663 certificate files under `BoussinesqBlowup/Original/Num/Cert/`, which with the parameter file `SubBox0/DPreParams.lean` that the two libraries share make the 664. A declaration of the original library is named below with its file, and a linked declaration is in the default library.

## Fixed-point intervals

::: plain
A real number is stored as two whole numbers, a floor and a ceiling for it counted in units of two to the minus sixty. Adding or multiplying such pairs gives a pair that still brackets the true answer, because every rounding is pushed outward. The whole-number arithmetic underneath is the kind the kernel does fastest.
:::

A {{c06.fixed-point-interval}} is a pair of integers read on the scale $2^{-60}$. The source calls it `FixedInterval`, and membership is the only thing it means:

$$
x\in I\iff I.{\rm lo}\le x\cdot2^{60}\le I.{\rm hi}. \tag{6.1}
$$

So the pair $(\lfloor 2^{60}x\rfloor,\lceil 2^{60}x\rceil)$ pins a real number $x$ to within about $8.7\times10^{-19}$. A rational constant $q=a/b$ becomes the floor and the ceiling of $2^{60}a/b$. A sum adds ends. A difference subtracts the other interval's opposite end. A product forms the four products of ends, takes the smallest and the largest, and shifts them back by 60 bits, rounding the minimum down and the maximum up.

```lean
-- from BoussinesqBlowup.Num.Kernel
structure FixedInterval where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

@[expose]
def FixedInterval.mem (x : ℝ) (I : FixedInterval) : Prop := (I.lo : ℝ) ≤ x * 2 ^ 60 ∧ x * 2 ^ 60 ≤ (I.hi : ℝ)
...
@[expose]
def FixedInterval.const (q : ℚ) : FixedInterval := ⟨fl (q.num * ONE) (q.den : ℤ), cl (q.num * ONE) (q.den : ℤ)⟩

@[expose]
def FixedInterval.add (x y : FixedInterval) : FixedInterval := ⟨iadd x.lo y.lo, iadd x.hi y.hi⟩

@[expose]
def FixedInterval.sub (x y : FixedInterval) : FixedInterval := ⟨isub x.lo y.hi, isub x.hi y.lo⟩

@[expose]
def FixedInterval.neg (x : FixedInterval) : FixedInterval := ⟨ineg x.hi, ineg x.lo⟩

def FixedInterval.mul4 (x y : FixedInterval) : FixedInterval :=
  let p₁ := x.lo * y.lo
  let p₂ := x.lo * y.hi
  let p₃ := x.hi * y.lo
  let p₄ := x.hi * y.hi
  ⟨shr (imin (imin p₁ p₂) (imin p₃ p₄)), shrUp (imax (imax p₁ p₂) (imax p₃ p₄))⟩
```

Here `ONE` is $2^{60}$, `fl` and `cl` are floor and ceiling division, and `shr` and `shrUp` shift right by 60 bits after adding $0$ or $2^{60}-1$.

The odd-looking names `iadd`, `isub` and `ineg` are there for the kernel. When the kernel checks a proof it may have to evaluate a Boolean expression, and for natural numbers it has a shortcut: a numeral like `1152921504606846976` is stored as a big integer, and addition, multiplication, comparison and shifts on such numerals run on a big-integer library instead of being unfolded into successors. Integers have no such shortcut. An integer is either `Int.ofNat n` or `Int.negSucc n`, and the checker's integer operations match on these two constructors and finish in natural-number operations. Comparison is the simplest example.

```lean
-- from BoussinesqBlowup.Num.Kernel
def ible (a b : ℤ) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.ble m n
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => true
  | Int.negSucc m, Int.negSucc n => Nat.ble n m
```

Multiplication gets the same treatment. [[BoussinesqBlowup.Num.FixedInterval.mul]] looks at the signs of the four ends and, in each of nine sign patterns, forms only the products that can be extreme, with the shifts done on natural numbers. Every other case falls back to `FixedInterval.mul4`. The soundness proof first shows that `FixedInterval.mul` equals `FixedInterval.mul4` and then proves the four-product rule:

```lean
-- from BoussinesqBlowup.Num.Kernel
theorem FixedInterval.mem_mul {x y : ℝ} {I J : FixedInterval} (hx : FixedInterval.mem x I) (hy : FixedInterval.mem y J) :
    FixedInterval.mem (x * y) (FixedInterval.mul I J) := by
  rw [FixedInterval.mul_eq_mul4]
```

The other rules have the same shape: [[BoussinesqBlowup.Num.FixedInterval.mem_const]], [[BoussinesqBlowup.Num.FixedInterval.mem_add]], [[BoussinesqBlowup.Num.FixedInterval.mem_sub]], [[BoussinesqBlowup.Num.FixedInterval.mem_neg]] and [[BoussinesqBlowup.Num.FixedInterval.mem_sqr]] need nothing, [[BoussinesqBlowup.Num.FixedInterval.mem_div]] needs the divisor's lower end to be positive, and [[BoussinesqBlowup.Num.FixedInterval.mem_sqrt]] needs the argument's lower end to be nonnegative. These eight lemmas are the whole foundation. Everything above them is bookkeeping that moves intervals around.

## Expressions and two evaluators

::: plain
The right-hand sides of the equations are written in a tiny language of sums, products, quotients and square roots. One interpreter turns a formula into a range for its value. A second turns it into ranges for its value and for its rate of change along a path. Both are proved to return ranges that contain the truth.
:::

The fields of chapter 05 contain sines, cosines and the smooth step, and none of them is a rational function. The checker writes the right-hand sides in a small language whose variables include, besides the unknowns and the parameters, a few auxiliary quantities that are supplied with their own proved ranges. The language itself has nine constructors:

```lean
-- from BoussinesqBlowup.Num.Expr
inductive Expr where
  | var (i : ℕ)
  | const (q : ℚ)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  | sqr (a : Expr)
  | div (a b : Expr)
  | sqrt (a : Expr)
deriving DecidableEq, Repr, Inhabited
```

There are three readings of a formula. [[BoussinesqBlowup.Num.evalR]] is its meaning over the reals, given real values of the variables. [[BoussinesqBlowup.Num.evalI]] is an {{c06.evaluator}} on intervals: given an interval for each variable it returns an interval, or `none` when it would divide by an interval that is not strictly positive or take the square root of one that is not nonnegative. A `none` makes every check that depends on it return `false`, so an unsafe division cannot slip through. The soundness theorem says that the interval contains the real value whenever each variable's value lies in its interval:

```lean
-- from BoussinesqBlowup.Num.Expr
theorem evalI_sound (e : Expr) {ρ : ℕ → ℝ} {σ : ℕ → FixedInterval} (hρ : ∀ i, FixedInterval.mem (ρ i) (σ i))
    {I : FixedInterval} (h : evalI e σ = some I) : FixedInterval.mem (evalR e ρ) I := by
```

The proof is an induction on the formula that calls the eight rules of the previous section.

[[BoussinesqBlowup.Num.evalD]] carries a pair of intervals through the formula, one for the value and one for a derivative. It is forward-mode differentiation done on intervals, and the product case is the product rule:

$$
(V_1,D_1)\cdot(V_2,D_2)=(V_1V_2,\;D_1V_2+V_1D_2). \tag{6.2}
$$

[[BoussinesqBlowup.Num.evalD_sound]] says what this buys. If each variable is a differentiable function $f_i$ of one real variable, with $f_i(\zeta)$ in the first interval and $f_i'(\zeta)$ in the second, then the formula composed with the $f_i$ has a derivative at $\zeta$, and value and derivative lie in the two returned intervals. A third theorem, [[BoussinesqBlowup.Num.evalD_slope_sound]], reads the same computation as a statement about differences: if two environments $\rho_1,\rho_2$ lie in the value intervals and their difference lies in the second intervals, then the formula's difference $e(\rho_2)-e(\rho_1)$ lies in the second returned interval. It is how perturbations enter the checks later on.

## Tubes and inflow

::: plain
A certificate for a stretch of time is a tube: for each unknown, a lower wall and an upper wall that the solution has to stay between. To prove that it stays inside, it is enough to show that wherever the solution touches a wall, it is heading back in. The checker proves this for every point of every wall at once, using the two interpreters.
:::

A {{c06.tube}} for a system with $n$ unknowns is a pair of curves for each unknown. The certificates make the curves polynomials in local time. A {{c06.piece}} is one such tube over one interval of time:

```lean
-- from BoussinesqBlowup.Num.Check
structure PieceCert where
  u0 : ℤ
  len : ℤ
  lo : Array IPoly
  hi : Array IPoly
  cuts : List ℤ
```

An `IPoly` is a list of integer coefficients read on the scale $2^{-60}$, so the piece claims, for $t=u-u_0\in[0,\ell]$ and each unknown $x_i$,

$$
{\rm lo}_i(t)=\sum_j\frac{a_{ij}}{2^{60}}t^j\;\le\;x_i(u_0+t)\;\le\;\sum_j\frac{b_{ij}}{2^{60}}t^j={\rm hi}_i(t). \tag{6.3}
$$

Each wall is a {{c06.barrier}}, a curve that the solution can touch but not cross. The theorem that makes this precise is [[BoussinesqBlowup.Num.tube_invariant_piece]]:

```lean
-- from BoussinesqBlowup.Num.Tube
theorem tube_invariant_piece {n : ℕ} {x v lo hi lo' hi' : Fin n → ℝ → ℝ} {a b : ℝ}
    (hxc : ∀ i, ContinuousOn (x i) (Icc a b))
    (hxd : ∀ i, ∀ s ∈ Ioo a b, HasDerivAt (x i) (v i s) s)
    (hlo : ∀ i, ∀ s ∈ Icc a b, HasDerivAt (lo i) (lo' i s) s)
    (hhi : ∀ i, ∀ s ∈ Icc a b, HasDerivAt (hi i) (hi' i s) s)
    (hinit : ∀ i, lo i a < x i a ∧ x i a < hi i a)
    (hfaces : ∀ s ∈ Ioo a b, (∀ j, lo j s ≤ x j s ∧ x j s ≤ hi j s) →
      ∀ i, (x i s = hi i s → v i s < hi' i s) ∧ (x i s = lo i s → lo' i s < v i s)) :
    ∀ s ∈ Icc a b, ∀ i, lo i s ≤ x i s ∧ x i s ≤ hi i s := by
```

The hypothesis `hfaces` is the {{c06.inflow}}. Whenever the state is in the closed tube and one component sits on a wall, that component moves strictly slower than an upper wall and strictly faster than a lower one, so the wall pulls away from it:

$$
x_i=\mathrm{hi}_i\;\Rightarrow\;x_i'<\mathrm{hi}_i',\qquad x_i=\mathrm{lo}_i\;\Rightarrow\;\mathrm{lo}_i'<x_i'. \tag{6.4}
$$

The proof is the classical first-exit argument. If the solution ever left the tube, there would be a last time $s^*$ up to which it was inside. At $s^*$ some component is on a wall, and (6.4) says that just after $s^*$ it is strictly inside again, which contradicts the choice of $s^*$. The start must be strictly inside, which is `hinit`. No Lipschitz constant, no uniqueness theorem and no error estimate for a numerical method appear.

The checker's job is to prove (6.4) on every wall over a whole piece. It does so leaf by leaf. The list `cuts` splits $[0,\ell]$ into leaves $[t_1,t_2]$, and on each leaf `BoussinesqBlowup.Num.leafOK` (`BoussinesqBlowup/Original/Num/Check.lean`) works with the interval $T=[t_1,t_2]$, its midpoint $m$ and its half-width $\rho$. The block below shows how it begins and how it ends.

```lean
-- from BoussinesqBlowup.Original.Num.Check
def leafOK (F : FieldData) (P : Array FixedInterval) (pc : PieceCert) (t1 t2 : ℤ) : Bool :=
  let T : FixedInterval := ⟨t1, t2⟩
  let M : FixedInterval := ⟨(t1 + t2) / 2, -((-(t1 + t2)) / 2)⟩
  let R : FixedInterval := let r : ℤ := -((-(t2 - t1)) / 2); ⟨-r, r⟩
...
    (List.finRange n).all fun i ↦
      match evalD (F.rhs i) (envD i true), evalI (F.rhs i) (envM i true),
            evalD (F.rhs i) (envD i false), evalI (F.rhs i) (envM i false) with
      | some (_, FdHi), some FvHi, some (_, FdLo), some FvLo =>
        let hE := hiE.getD i.val zenc
        let lE := loE.getD i.val zenc
        let Ahi := FixedInterval.sub hE.e1 FvHi
        let Bhi := FixedInterval.sub hE.r2 FdHi
        let Alo := FixedInterval.sub FvLo lE.e1
        let Blo := FixedInterval.sub FdLo lE.r2
        decide (0 < (FixedInterval.add Ahi (FixedInterval.mul Bhi R)).lo) && decide (0 < (FixedInterval.add Alo (FixedInterval.mul Blo R)).lo)
      | _, _, _, _ => false
  | _, _ => false
```

The elided middle encloses each wall polynomial on the leaf: its value and first derivative at the midpoint, and its value and first two derivatives over all of $T$. The four evaluations then read the field $F_i$ on the upper wall of component $i$ (`true`) and on the lower wall (`false`). On the wall of component $i$ that component is set to the wall, and every other component $j$ ranges over the hull of its own two walls.

The idea behind the last line is a centred form along a path. Fix numbers $\theta_j\in[0,1]$ for $j\ne i$ and follow the path $x^\theta(t)$ that runs along the upper wall of component $i$, with $x^\theta_j(t)=\mathrm{lo}_j(t)+\theta_j(\mathrm{hi}_j(t)-\mathrm{lo}_j(t))$ for the others. Every point of the wall at a time $t$ in the leaf lies on such a path. Along it the margin $g_\theta(t)=\mathrm{hi}_i'(t)-F_i(t,x^\theta(t))$ is a function of one variable, and the mean value theorem gives

$$
g_\theta(t)\in g_\theta(m)+[-\rho,\rho]\cdot g_\theta'(T)\subseteq A+[-\rho,\rho]\cdot B. \tag{6.5}
$$

Here $A$ is `Ahi`, the enclosure of $\mathrm{hi}_i'(m)$ minus that of the field at the midpoint, from `evalI`. $B$ is `Bhi`, the enclosure of $\mathrm{hi}_i''$ over the leaf minus the enclosure of the rate of change of $F_i$ along the path, from `evalD`, where the path's derivative in component $j$ lies between $\mathrm{lo}_j'$ and $\mathrm{hi}_j'$. If the lower end of $A+[-\rho,\rho]B$ is positive, the upper wall is inflowing on the whole leaf, for every parameter in the box `P`. The lower wall is the mirror image. The centred form matters because the margin is small compared with the field, and its error term shrinks with the leaf.

`BoussinesqBlowup.Num.checkPiece` (`BoussinesqBlowup/Original/Num/Check.lean`) checks the sizes, checks that the cuts start at $0$, increase strictly and end at $\ell$, and runs `leafOK` on each leaf.

```lean
-- from BoussinesqBlowup.Original.Num.Check
def checkPiece (F : FieldData) (P : Array FixedInterval) (pc : PieceCert) : Bool :=
  decide (pc.lo.size = F.nState ∧ pc.hi.size = F.nState ∧ P.size = F.nParam ∧ 0 < pc.len) &&
  (match pc.cuts with
   | [] => false
   | c0 :: cs => decide (c0 = 0) && (go c0 cs))
where
  go : ℤ → List ℤ → Bool
  | c, [] => decide (c = pc.len)
  | c, c' :: cs => decide (c < c') && leafOK F P pc c c' && go c' cs
```

`BoussinesqBlowup.Num.checkPiece_sound` (`BoussinesqBlowup/Original/Num/Check.lean`) turns `checkPiece F P pc = true` into the conclusion of `tube_invariant_piece`. For every parameter vector in `P` that satisfies the field's side conditions, every solution of the real field that starts strictly inside the piece stays inside it for the whole piece. The real field is tied to the formulas by a `FieldSem`, which also carries the proofs that the auxiliary quantities lie in the intervals the checker gives them.

![Top: the band of r against slow time from 1/2 to 1.92, wide at the left and quickly pinched to a thin ribbon that rises to about 0.30, with four trajectories inside. Bottom left: the first four pieces with arrows on both walls pointing inward. Bottom right: the widths of the C, Phi and r tubes on a logarithmic axis.](assets/ch06-tube.png "The certified tube of sub-box SB0 (0 ≤ ψ₀c₀ ≤ 1/800), decoded from its certificates. Top: the r tube of phase B, 19 pieces, with four trajectories integrated from the Lean definitions. Bottom left: the first four pieces and the r row of the certificate field on both walls, at ψ₀ = 1/100. Bottom right: the widths of the three tubes.")

[Figure 6.1](#/chapter/certificates-checked-by-the-kernel/figure-ch06-tube) shows a real tube. At $u=\tfrac12$ the tube for $r$ is wide, because the start box allows every $r$ between $0$ and $0.0732$. The equation for $r$ contracts strongly there, and within a tenth of a unit of time the tube has pinched to a ribbon a few thousandths wide around the trajectories. The first pieces are short, because there the tube is changing fast, so the grey lines between pieces bunch up on the left. The arrows in the lower left panel are the inflow condition made visible: on the upper wall the field points down, on the lower wall up. The arrows are drawn at one parameter, and the checker proves the same inequality for every $C$ and $\Phi$ in their tubes and every $\psi_0^2$ in $[0,10^{-4}]$ at once.

## One certificate

::: plain
Here is one piece in full. It covers the first twentieth of the ramp for one slice of starting points and has two unknowns, with two walls each. Decoded, it says that the turn of the new stripes stays in a band just wider than its starting range, and that the growth of the old layer's swirl stays within a hair of zero. The line after it asks the kernel to check this.
:::

The first piece of sub-box SB0 is the head of the list `preA_p0`. Its field is phase A of the pre-crossing run: two unknowns $C$ and $\Phi$ with $C'=\Phi$ and $\Phi'=S$, where $S$ is an auxiliary standing for $\sin(\psi_0\,{\rm flatStep}(u))/\psi_0$, and one parameter $e=\psi_0^2$ in $[0,10^{-4}]$.

```lean
-- from BoussinesqBlowup.Original.Num.Cert.SubBox0.PreA_p0
def preA_p0 : List PieceCert := [
  { u0 := 0, len := 57646075230342352,
    lo := #[[(-115292176), (-5188262109750), (-2594061984503), (-1074488716), 46689654780, (-942203803072), 7149530866492],
           [(-115302476), (-5188168976005), 5422635340, (-513198183561), 22400745588198, (-454272932823406), 3465561290911226]],
    hi := #[[1441151996050881, 5188262015869, 2594084858620, (-1075502790), 46726113086, (-942931543452), 7156469333563],
           [115368954, 5188124708341, 5414784222, (-512370577204), 22361912212710, (-453458751664455), 3459462078089746]],
    cuts := [0, 57646075230342352] },
...
theorem preA_p0_ok : preA_p0.all (checkPiece (preFieldA hTab) preP) = true := by
  decide +kernel
```

Divide by $2^{60}$ and it reads as follows. The piece starts at $u_0=0$ and has length $0.05$. It has one leaf, the whole piece. Its walls are polynomials of degree six in $t=u$:

- $C$ lies between $-10^{-10}-4.5001\times10^{-6}t-2.25\times10^{-6}t^2+\dots$ and $0.00125+10^{-10}+4.5001\times10^{-6}t+2.25\times10^{-6}t^2+\dots$,
- $\Phi$ lies between $-10^{-10}-4.5\times10^{-6}t+\dots$ and $10^{-10}+4.5\times10^{-6}t+\dots$.

At $t=0$ the walls of $C$ sit $10^{-10}$ outside $[0,0.00125]=[0,1/800]$, the start range of this cell, and the walls of $\Phi$ sit $10^{-10}$ on either side of $\Phi(0)=0$. That is the strict start of `tube_invariant_piece`. The inflow is just as easy to see. On the upper wall of $C$ the field is $C'=\Phi$, which is at most the upper wall of $\Phi$, about $10^{-10}+4.5\times10^{-6}t$. The wall itself rises at about $4.5001\times10^{-6}+4.5\times10^{-6}t$, faster by about $4.5\times10^{-6}$ throughout. On the upper wall of $\Phi$ the field is $S$, and during the first twentieth of the ramp the smooth step is below $2.4\times10^{-10}$, so the wall's slope of $4.5\times10^{-6}$ wins easily. The higher coefficients are corrections of order $10^{-8}$ and smaller over the piece.

The theorem `preA_p0_ok` is the certificate for this piece and the three after it. The tactic `decide +kernel` asks the kernel itself to reduce the Boolean `preA_p0.all (checkPiece (preFieldA hTab) preP)` to `true`. It does this by evaluating the definitions. For the first piece it encloses the smooth step on $[0,0.05]$ from the table of the next section, evaluates the two formulas on both walls, and compares four lower ends with zero. The {{c06.decide-kernel}} tactic produces an ordinary proof term, and the resulting theorem depends only on the usual axioms. The alternative, `native_decide`, would compile the Boolean to machine code, run it and trust the answer, which adds the compiler and an extra axiom to what must be trusted. It appears in no file of the project.

## The smooth step and the trigonometry

::: plain
The ramp of the control is a smooth step built from an integral that has no formula, and the equations contain the sine and cosine of the lean. Neither fits the little language. The sine and cosine are replaced by short Taylor bounds, which are very tight because the lean is at most a hundredth of a radian. The smooth step is replaced by a table of 128 cells, and the table has its own certificate.
:::

Before the crossing the control is $p={\rm flatStep}(u)$ and the field needs $S=\sin(\psi_0p)/\psi_0$ and $K=\cos(\psi_0p)$. The checker supplies both as auxiliaries through [[BoussinesqBlowup.Num.preAux]]. With $e=\psi_0^2$ and $y$ the value of the smooth step, it uses

$$
\frac{\sin(\sqrt e\,y)}{\sqrt e}\in y\cdot\Bigl[1-\frac{e\,y^2}{6},\,1\Bigr],\qquad \cos(\sqrt e\,y)\in\Bigl[1-\frac{e\,y^2}{2},\,1\Bigr], \tag{6.6}
$$

which are the alternating Taylor bounds $x-x^3/6\le\sin x\le x$ and $1-x^2/2\le\cos x\le1$ for $x\ge0$. In the source they are three lines, with `H0` the enclosure of the smooth step and `E` that of $e$:

```lean
-- from BoussinesqBlowup.Num.PreCrossingCert
    let eH2 := FixedInterval.mul E (FixedInterval.sqr H0)
    let fS := FixedInterval.hull (FixedInterval.sub one (FixedInterval.mul eH2 (FixedInterval.const (1 / 6)))) one
    let fK := FixedInterval.hull (FixedInterval.sub one (FixedInterval.mul eH2 (FixedInterval.const (1 / 2)))) one
```

[[BoussinesqBlowup.Num.preAux_sound]] proves them for $0<e\le\tfrac1{10000}$, which is $\psi_0\le\tfrac1{100}$. Since $e\,y^2\le10^{-4}$, the factors are within $1.7\times10^{-5}$ and $5\times10^{-5}$ of $1$. After the crossing the field also needs $\tan\psi_0/\psi_0$, and the checker takes it in $[1,\,1+\tfrac1{30000}+1.4\times10^{-9}]$, the upper end being [[BoussinesqBlowup.Num.ThiM]]. At $\psi_0=\tfrac1{100}$ the true value exceeds $1$ by $3.3334667\times10^{-5}$, and the bound by $3.3334733\times10^{-5}$.

The smooth step is harder. It is ${\rm flatStep}(y)=Z^{-1}\int_0^yg$ with the bump $g(t)=e^{-1/(t(1-t))}$ and $Z=\int_0^1g$, and it has no closed form. The checker splits $[0,1]$ into 128 cells of width $\tfrac1{128}$. Cell $k$ carries three polynomials in $y-k/128$ and three radii, and the claim for the cell is that flatStep, its derivative and its second derivative lie within the radii of the polynomials:

```lean
-- from BoussinesqBlowup.Num.FlatStepTable
@[expose]
def CellOK (ck : HCell) (k : ℕ) (y : ℝ) : Prop :=
  |flatStep y - pevalM ck.p0 (y - (k : ℝ) / 128)| ≤ ((erat ck.e0 : ℚ) : ℝ) ∧
  |deriv flatStep y - pevalM ck.p1 (y - (k : ℝ) / 128)| ≤ ((erat ck.e1 : ℚ) : ℝ) ∧
  |iteratedDeriv 2 flatStep y - pevalM ck.p2 (y - (k : ℝ) / 128)| ≤ ((erat ck.e2 : ℚ) : ℝ)

@[expose]
def TableSound (tab : List HCell) : Prop :=
  ∀ k : ℕ, k < 128 → ∀ y ∈ Icc ((k : ℝ) / 128) (((k : ℝ) + 1) / 128), CellOK (tab.getD k HCell.dflt) k y
```

The table is itself certified. [[BoussinesqBlowup.Num.tableCertOK]] marches from the midpoint $y=\tfrac12$, where the bump is $e^{-4}$, outward to both ends, treating cell $k$ together with its mirror $127-k$ because the bump is symmetric. On each cell the certificate supplies rational polynomials below and above the bump, and the checker proves they are below and above by a comparison argument for the bump's own differential equation $y^2(1-y)^2g'=(1-2y)g$. It accumulates bounds for $\int g$ as it goes and checks each cell's polynomials and radii against them. The five outermost cells at each end, where the bump is below $e^{-25}$, are checked by a cruder tail bound, and their polynomials are constants. At the end the march has bounds for $Z$ itself. [[BoussinesqBlowup.Num.tableCertOK_sound]] turns a `true` into `TableSound` together with those bounds, and the data file does the rest:

```lean
-- from BoussinesqBlowup.Num.FlatStepTableData
theorem hTab_cert : tableCertOK flatKA flatZlo flatZhi gData hTab = true := by
  unfold tableCertOK
  rw [hTab_cert_aux8]
...
theorem hTab_sound : TableSound hTab := by
  exact (tableCertOK_sound _ _ _ _ _ hTab_cert).1
```

The bounds on $Z$ that come out are $0.00702985840660\le Z\le0.00702985840682$, an interval of width $2.1\times10^{-13}$. They are much sharper than the interval $[0.0070298584058,0.0070298584238]$ of [[BoussinesqBlowup.Lit.flatZ_mem]] that chapter 05 quoted, which is proved separately.

![Top: the smooth step, its first derivative and its second derivative over y from 0 to 1, each drawn as 128 polynomial segments on the exact curve. Bottom: the error radii per cell on a logarithmic axis from 1e-13 to 1e-6.](assets/ch06-flatstep-table.png "The table that bounds the smooth step. Top: the three polynomials of each of the 128 cells for flatStep, flatStep′/3 and flatStep″/12, over the exact curves computed by quadrature of the Lean integral. Bottom: the three error radii per cell, too small to draw as boxes.")

[Figure 6.2](#/chapter/certificates-checked-by-the-kernel/figure-ch06-flatstep-table) shows the table. In the top panel the polynomials and the exact curves are indistinguishable. The bottom panel explains why. For the value, the radii are about $2.3\times10^{-11}$ over most of the interval and fall to $8.8\times10^{-13}$ at the middle. For the first derivative they reach down to $1.5\times10^{-13}$, and for the second derivative they range from $2.5\times10^{-11}$ to about $8\times10^{-9}$ inside and $4.1\times10^{-7}$ in the constant tail cells. In the tails the bump is so flat that a constant is enough.

## Chains and crossing rows

::: plain
One piece covers a short stretch of time, so pieces are laid end to end. A chain check makes each piece end strictly inside the start of the next one. Once the tube reaches past the crossing, a few more comparisons read the crossing time and the state there off the walls.
:::

A {{c06.chain}} is a list of pieces in which each starts where the previous one ends, and the previous piece's walls at its end sit strictly inside each piece's walls at its start. That second condition is the strict start that `tube_invariant_piece` needs for the next piece. The check is [[BoussinesqBlowup.Num.chainOK]]:

```lean
-- from BoussinesqBlowup.Num.Check
  | pc, pc' :: rest =>
    decide (pc'.u0 = pc.u0 + pc.len ∧ pc'.lo.size = F.nState ∧ pc'.hi.size = F.nState ∧ 0 < pc'.len) &&
    ((List.finRange F.nState).all fun i ↦
      decide ((pc'.lo.getD i.val []).c0 < ((pc.lo.getD i.val []).evalI ⟨pc.len, pc.len⟩).lo ∧
              ((pc.hi.getD i.val []).evalI ⟨pc.len, pc.len⟩).hi < (pc'.hi.getD i.val []).c0)) &&
    go pc' rest
```

The constant coefficient `c0` of a polynomial is its value at local time $0$, and the previous wall is evaluated at its own end, $t=\ell$. `BoussinesqBlowup.Num.chainOK_sound` (`BoussinesqBlowup/Original/Num/Check.lean`) combines this with `checkPiece_sound`, piece by piece, and with a start box for the first piece. The conclusion is that a solution starting in the box stays in the tube of the chain for as long as the chain lasts.

For sub-box SB0 the pre-crossing run is two chains. Phase A has 8 pieces on $[0,\tfrac12]$ and follows only $C$ and $\Phi$. Phase B has 19 pieces from $\tfrac12$ to past the crossing and follows $C$, $\Phi$ and $r=V/\Theta$. The equation for $r$ divides by $\psi_0^2+C^2$, and in the first cell both $\psi_0^2$ and $C$ may start at $0$, so the interval of the divisor would contain $0$ and `evalI` would refuse. On $[0,\tfrac12]$ the value of $r$ is bounded instead by an analytic argument, `BoussinesqBlowup.Num.preRun_half` (`BoussinesqBlowup/Original/Num/PreCrossing.lean`), and `BoussinesqBlowup.Num.initBOK` (`BoussinesqBlowup/Original/Num/PreCrossingCert.lean`) checks that phase B starts in a box containing everything phase A and that argument allow. For SB0 that box is $C\in[0.0047782,0.0060339]$, $\Phi\in[0.0568663,0.0568710]$, $r\in[0,0.0732]$. The phase B field is

$$
C'=\Phi,\qquad \Phi'=S,\qquad r'=K-C\,S-\frac{r^2}{\psi_0^2+C^2},
$$

the Riccati equation (5.6) with the torque written as $K-CS$.

The crossing clause and W6 are then read off the walls of phase B by `BoussinesqBlowup.Num.preRowsOK` (`BoussinesqBlowup/Original/Num/PreCrossingCert.lean`):

```lean
-- from BoussinesqBlowup.Original.Num.PreCrossingCert
def preRowsOK (A B : List PieceCert) (sLo sHi Thi : ℤ) : Bool :=
  let half : ℤ := ONE / 2
  let c (q : ℚ) : FixedInterval := FixedInterval.const q
  headIs A 0 && covers A 0 half && headIs B half && covers B half sHi && decide (ONE ≤ sLo ∧ sLo ≤ sHi) &&
  (match supHi B 0 ONE sLo, infLo B 0 sHi sHi, infLo B 1 sLo sHi, supHi B 1 sLo sHi, infLo B 2 sLo sHi, supHi B 2 sLo sHi,
         supHi B 2 half sHi with
   | some hC, some lC, some lΦ, some hΦ, some lr, some hr, some hr6 =>
     decide (hC * Thi < ONE * ONE) && decide (ONE * ONE ≤ lC * ONE) &&
     decide ((c 1.90026).hi ≤ sLo ∧ sHi ≤ (c 1.90748).lo) &&
     decide ((c 1.40024).hi ≤ lΦ ∧ hΦ * Thi ≤ (c 1.40752).lo * ONE) &&
     decide ((c 0.29240).hi ≤ lr ∧ hr ≤ (c 0.29652).lo) &&
     decide (hr6 ≤ (c 0.32).lo)
   | _, _, _, _, _, _, _ => false)
```

The crossing is the moment the over-tilt $C\tan\psi_0/\psi_0$ reaches $1$. The first two tests say that the upper wall of $C$ times the upper bound for $\tan\psi_0/\psi_0$ stays below $1$ from $u=1$ to $s_{\rm lo}$, and that the lower wall of $C$ is at least $1$ at $s_{\rm hi}$, so the crossing lies in $[s_{\rm lo},s_{\rm hi}]$. For SB0 these are $1.9065094$ and $1.9074583$, inside the window $[1.90026,1.90748]$. The next tests bound $\Phi$ and $r$ over $[s_{\rm lo},s_{\rm hi}]$ by the window's ranges for $\sigma$ and $r(s_v)$, and the last one is W6, $r\le0.32$ on $[\tfrac12,s_{\rm hi}]$. The integers `sLo` and `sHi` are part of the certificate. The kernel only checks that they work.

![An animation in four panels. Upper left, one piece of the r tube drawn about its midline, filling leaf by leaf around four trajectories, with the current leaf in red. Upper right, the whole r tube growing from u = 1/2 to 1.92. Lower left, six horizontal bars for the rows of the current leaf, all to the right of a red line at zero. Lower right, the lower ends of all rows so far on a logarithmic axis, all positive, with black diamonds for the chain gaps between 10⁻¹⁵ and 10⁻¹².](assets/ch06-leaf-check.gif "The checks of SB0, phase B, redone in exact integer arithmetic: 19 pieces, 839 leaves and six rows per leaf, for every ψ₀² in [0, 10⁻⁴]. Each row is the interval A + [−ρ, ρ]·B of (6.5), drawn as a fraction of its upper end, and it passes when it lies to the right of 0. All 5034 lower ends are positive, the smallest 1.2 × 10⁻⁸, and the smallest gap at each junction of the chain lies between 3.5 × 10⁻¹⁵ and 1.0 × 10⁻¹². The last frame marks the crossing bracket [1.90650, 1.90746].")

[Figure 6.3](#/chapter/certificates-checked-by-the-kernel/figure-ch06-leaf-check) runs these checks for SB0 one leaf at a time. The rows of $r$ pass with the least room: the median lower end is below one percent of the upper end, so the margin of (6.5) is small next to the width that the other unknowns, $\psi_0^2$ and the auxiliaries give $A$ by ranging over their intervals.

## Families and covers

::: plain
The undressed windows are needed only for a start with no initial tilt, and one slice of starting points carries them. The dressed windows hold on the whole box of starting points, which is too big for one tube, so it is cut into eight slices, each with its own certificates. The later parts of the stage are shared between slices wherever one set of tubes is wide enough for several. Short checks prove that the slices leave no gap, and one theorem collects everything into the windows.
:::

The box `BoussinesqBlowup.InBox` of the original proof (`BoussinesqBlowup/Original/Reduced.lean`) has $0<\psi_0\le\tfrac1{100}$ and $c_0\in[0,1]$, and the reduced equation sees the start mainly through $C_0=\psi_0c_0\in[0,\tfrac1{100}]$ and $e=\psi_0^2$. The certificates cut the $C_0$ axis into eight cells of width $\tfrac1{800}$, SB0 to SB7 (the directories `SubBox0` to `SubBox7` of `Num/Cert`). The undressed windows are stated for $c_0=0$ only, so they need one {{c06.sub-box}}: SB0, the cell $[0,\tfrac1{800}]$, with its own undressed pre-crossing tubes for the whole range of $e$. It is the list `subBoxes`, and one Boolean proves that some sub-box of the list contains $C_0=0$:

```lean
-- from BoussinesqBlowup.Original.Num.UndressedRows
def subBoxesCover (l : List SubBoxCert) : Bool :=
  l.any fun S => decide (S.pre.Clo ≤ 0 ∧ 0 ≤ S.pre.Chi)
```

Here `Clo` and `Chi` are the ends of the sub-box's start range for $C$, so the test says that this range contains $0$.

After the crossing the state has forgotten most of where it started. The crossing state of SB0 lies in the launch box $C\in[0.99997,1]$, $\Phi\in[1.40024,1.40747]$, $r\in[0.29314,0.29577]$, `BoussinesqBlowup.Num.Cert.OT3H.ot3h_init` (`BoussinesqBlowup/Original/Num/Cert/OT3H/OT3_Params.lean`), and the undressed over-tilt window is certified from there by its own {{c06.family}}, OT3H. Its tubes follow $(C,\Phi,r)$ under the window field `BoussinesqBlowup.Num.otField3F` (`BoussinesqBlowup/Original/Num/OverTiltCertF.lean`), with parameters $e$, $\tan\psi_0/\psi_0$, $\sigma$ and the hump length $D$, and with the hump's two smooth edges as auxiliaries read from the same table. A chunk, `BoussinesqBlowup.Num.OTChunk` (`BoussinesqBlowup/Original/Num/OverTiltRows.lean`), is a range of $D$ with its chain of pieces. The chunk lists, their covers of the right ranges of $D$ and each chunk's launch from the crossing box are decided in SB0, and the pieces themselves in the OT3H files.

```lean
-- from BoussinesqBlowup.Original.Num.Cert.SubBox0.All
theorem theta_cov : chunksCover thetaChunks 0.0005 1.55 = true := by decide +kernel
theorem pos_cov : chunksCover posChunks 0.0005 1.51 = true := by decide +kernel
theorem land_cov : chunksCover landChunks 1.51 1.55 = true := by decide +kernel
```

The first cover proves $\Theta>0$ throughout the window for $D\le1.55$, by a lower barrier on $r$. The second proves $r(s_v+D)>0$ for $D\in[0.0005,1.51]$. The landing chunks on $[1.51,1.55]$ carry the landing windows: `BoussinesqBlowup.Num.OTChunk.landOK` (`BoussinesqBlowup/Original/Num/OverTiltRows.lean`) checks $C\in[3.94,4.06]$, $\Phi\in[2.12,2.42]$ and $\beta-1\le0.35$ there. One more chunk proves $r<0$ at $D=1.55$ itself. So the undressed landing root lies in $(1.51,1.55)$, well inside W7.

The dressed windows follow the same plan with perturbations added, on all eight cells. A dressed cell, `BoussinesqBlowup.Num.DSubBoxCert` (`BoussinesqBlowup/Original/Num/DressedAssembly.lean`), carries dressed pre-crossing tubes for the Big, Small and realized boxes and the over-tilt chunks for the Big and Small boxes, together with the branch constants of the landing bracket. The dressed over-tilt tubes are wider, so they are shared by groups of cells: HB01234 serves cells 0 to 4 and HB567 cells 5 to 7 for the Big box, and HS123, HS45 and HS67 serve the Small box, while cell 0 has its own. The dressed covers start at $D=0.27$. Shorter humps are handled analytically, by a barrier for the Prüfer angle, in [[BoussinesqBlowup.Num.theta_pos_smallD_dressed]] and [[BoussinesqBlowup.Num.slope_pos_smallD_dressed]]. The dressed cells are checked to form a {{c06.cover}} of the axis, each cell starting where the one before ends:

```lean
-- from BoussinesqBlowup.Original.Num.DressedAssembly
def dCellsCover (l : List DSubBoxCert) : Bool :=
  match l with
  | [] => false
  | S :: rest => decide (S.a ≤ 0) && go S rest
where
  go : DSubBoxCert → List DSubBoxCert → Bool
  | S, [] => decide ((1 : ℚ) / 100 ≤ S.b)
  | S, S' :: rest => decide (S'.a = S.b) && go S' rest
```

![Two bar charts with one row per family, SubBox0 to SubBox7, the dressed hulls and OT3H. Left: files per family, from 31 to 115. Right: piece certificates per family, from 57 to 333.](assets/ch06-families.png "The certificate families of the original planar proof by number of files (left) and piece certificates (right): 664 files, 1897 piece certificates and 1333 calls to decide +kernel. The default library keeps SubBox0 without its undressed files and HB01234.")

[Figure 6.4](#/chapter/certificates-checked-by-the-kernel/figure-ch06-families) counts the families. SB0, the cell that reaches $C_0=0$ and the only one with undressed tubes, is by far the largest sub-box, with 115 files and 333 pieces. The other sub-boxes have about 58 dressed pieces each, OT3H has 50 files and 86 pieces, and the dressed hulls between 165 and 255 pieces each.

![The C0 axis from 0 to 8/800 with rows of bars: the undressed windows on the first cell, the eight sub-boxes, the dressed Big hulls, the dressed Small hulls and the landing bracket constants. The first cell is shaded and labelled later stages live here.](assets/ch06-partition.png "How the families cover the C0 = ψ₀c₀ axis. The undressed windows use SB0 and OT3H alone. Each sub-box SB0 to SB7 is one cell of width 1/800. The dressed hulls group the cells, and the landing bracket constants change at the same cell boundaries. The tower's stages all have ψ₀c₀ ≤ 1/800 and live in the first cell.")

[Figure 6.5](#/chapter/certificates-checked-by-the-kernel/figure-ch06-partition) shows how the groups line up. The Big landing bracket is $[1.50597,1.55397]$ on cells 0 to 4 and $[1.50997,1.55797]$ on cells 5 to 7. In the original library `BoussinesqBlowup.rbZlo` and `BoussinesqBlowup.rbZhi` (`BoussinesqBlowup/Original/ReducedSystem/LandingWindows/Basic.lean`) take the ends of the bracket of the cell of $C_0$, and the Small bracket has its own steps, `BoussinesqBlowup.rsZlo` and `BoussinesqBlowup.rsZhi`. The default library keeps the first cell only, and there [[BoussinesqBlowup.rbZlo]], [[BoussinesqBlowup.rbZhi]], [[BoussinesqBlowup.rsZlo]] and [[BoussinesqBlowup.rsZhi]] are the four constants of that cell. The dressed certificates of the original proof cover the whole axis because the dressed windows are stated for every point of the box, while the tower's stages only ever read the first cell.

The default library states the dressed windows for the first cell only, since its box [[BoussinesqBlowup.InBox]] has the clause $\psi_0c_0\le\tfrac1{800}$. Its list [[BoussinesqBlowup.Num.Cert.dSubBoxes]] holds one dressed cell, that of SB0, its [[BoussinesqBlowup.Num.dCellsCover]] asks the cells to cover $[0,\tfrac1{800}]$, and its [[BoussinesqBlowup.Num.DSubBoxCert]] carries no data for the five clauses that the forced Euler proof does not read. Two families remain under `BoussinesqBlowup/Num/Cert/`: `SubBox0` with 79 files and 209 pieces and the Big hull `HB01234` with 45 files and 165 pieces. With `DAll.lean` and `Final01.lean` beside them that is 126 files, 374 pieces and 196 calls to `decide +kernel`.

Everything is collected by one theorem. `BoussinesqBlowup.Num.landingWindowsODE_of_certs` (`BoussinesqBlowup/Original/Num/Final.lean`) takes a sound table, a list of sub-boxes that are each correct and one of which contains $C_0=0$, and a list of dressed cells that are each correct and cover the axis, and returns all the windows. `BoussinesqBlowup.Num.flatWindowsUndressedODE_of_certs` (`BoussinesqBlowup/Original/Num/UndressedRows.lean`) and `BoussinesqBlowup.Num.dressedGroups_of_certs` (`BoussinesqBlowup/Original/Num/DressedAssembly.lean`) do the undressed and dressed halves. The default library has the dressed half alone, as [[BoussinesqBlowup.Num.dressedGroups_of_certs]] and [[BoussinesqBlowup.Num.landingWindowsW_of_dcerts]], which the forced Euler proof calls.

```lean
-- from BoussinesqBlowup.Original.Num.Final
theorem landingWindowsODE_of_certs (tab : List HCell) (hs : TableSound tab)
    (lU : List SubBoxCert) (hlU : ∀ S ∈ lU, S.Valid tab) (hcovU : subBoxesCover lU = true)
    (lD : List DSubBoxCert) (hlD : ∀ S ∈ lD, S.Valid tab) (hcovD : dCellsCover lD = true) :
    LandingWindowsODE := by
```

Its conclusion mentions no certificate. `BoussinesqBlowup.LandingWindowsODE` (`BoussinesqBlowup/Original/ReducedSystem/LandingWindows/Basic.lean`) is a proposition about real solutions of real differential equations. `BoussinesqBlowup.Num.gradientBlowup_of_certs` (`BoussinesqBlowup/Original/Outline.lean`) takes the same arguments, applies this theorem and hands the windows to the rest of the proof. The final file of the original library passes it the data and proves `BoussinesqBlowup.Num.Cert.gradientBlowup` (`BoussinesqBlowup/Original/Num/Cert/Final01.lean`), the blowup theorem [[BoussinesqBlowup.GradientBlowup]] itself:

```lean
-- from BoussinesqBlowup.Original.Num.Cert.Final01
theorem gradientBlowup : GradientBlowup :=
  gradientBlowup_of_certs hTab hTab_sound subBoxes subBoxes_ok subBoxes_cover
    dSubBoxes dSubBoxes_ok dSubBoxes_cover
```

## One error from the equation to the root

::: plain
The real flow never follows the reduced equations exactly, and every deviation must fit inside the boxes the certificates were checked for. One deviation, the slow drift in the strength of the old layer, can be followed from the fluid equations to a number inside a certificate and back out to the choice of the landing time. It passes through three parts of the proof on the way.
:::

The landing parameter of each stage is the first root of a landing function, and the root is only known to exist because the windows hold under every dressing the tower can produce. [Figure 6.6](#/chapter/certificates-checked-by-the-kernel/figure-ch06-error-trace) draws the chain for one term, $\varepsilon_1$.

The term comes from the second equation of (5.1). The old layer's vorticity is fed by buoyancy at a rate proportional to its gradient amplitude $A_k(t)$, while slow time was scaled by the value $A_k(t_{\rm ms})$ at the start of the manoeuvre. So the true equation reads $\Phi'=(1+\varepsilon_1)\sin(\psi_0p)/\psi_0$ with $1+\varepsilon_1=A_k(t)/A_k(t_{\rm ms})$, and the whole question is how much $A_k$ can drift during one manoeuvre.

The tower answers with a rate. `BoussinesqBlowup.TowerEstimates.TowerData.logAgrad_rate_bounds` (`BoussinesqBlowup/Original/TowerEstimates/TheoremR/Rates.lean`) bounds the derivative of $\log A_k$ by three terms: the relative rate of change of the layer's temperature amplitude, the turning of its wave vector by the shears of the older layers, and $1.84$ times the older layers' jet errors. `BoussinesqBlowup.Tower.ManoeuvreFan` (`BoussinesqBlowup/Original/StageStep/Landing/Prefix/LeverTilt.lean`) asks that a bound for this rate times the length of the manoeuvre be small:

```lean
-- from BoussinesqBlowup.Original.StageStep.Landing.Prefix.LeverTilt
    (‖T'.Glt k u‖ * |T'.Omega k u| / T'.Agrad k u +
        (∑ i ∈ Finset.range k, T'.Omega i u * Real.sin (T'.phiAng i u - T'.phiAng k u)) +
        1.84 * TowerEstimates.epsUpTo (T'.epsJ Cε) k * T'.sigmaFlat (k - 1)) * (t₁ - ms)
      ≤ (if k = 1 then 0.0013 else 0.0007)
```

`BoussinesqBlowup.Tower.chain_drive_man_budget` (`BoussinesqBlowup/Original/StageStep/TheoremH/ManoeuvreBudget.lean`) proves this bound on every initial part of the manoeuvre in which the elapsed slow time is at most $3.8$, which is window W4. The windows are used here to bound the errors that the windows assume. The argument is a bootstrap over initial parts of the manoeuvre, so it is not circular.

From the rate to the size of $\varepsilon_1$ is one line. With $B=0.0013$ the logarithm of $A_k(u)/A_k(t_{\rm ms})$ stays within $\pm B$, so the ratio minus one lies between $e^{-B}-1$ and $e^B-1$, and $e^B\le1/(1-B)$ gives $e^B-1\le B/(1-B)=0.0013017$. `BoussinesqBlowup.Tower.reduced_dressed_prefix_aux_eps1` (`BoussinesqBlowup/Original/StageStep/Landing/Prefix/DressingBounds.lean`) records $|A_k(u)/A_k(t_{\rm ms})-1|\le0.0014$ at stage $k=1$ and $\le7.36\times10^{-4}$ at later stages, where $B=0.0007$ gives $0.0007005$.

`BoussinesqBlowup.Tower.reduced_dressed_prefix` (`BoussinesqBlowup/Original/StageStep/Landing/Prefix.lean`) then builds the dressing. It sets $\varepsilon_1$ to the ratio minus one in slow time on the manoeuvre, and extends it to the whole line as a $C^1$ function by [[BoussinesqBlowup.Tower.contDiff_one_extend_Icc]], which moves the values outside the interval by at most a chosen $\mu>0$. The margin between the estimate and the box pays for $\mu$: $0.0015-0.0014$ at $k=1$ and $0.0008-0.000736$ later. The result lies in the realized Big box at $k=1$ and the realized Small box afterwards. The fold of chapter 05, [[BoussinesqBlowup.fold_mem_box]] with $|C|\le6$, leaves $\varepsilon_1$ alone and moves $\Lambda C$ into $\eta$, so the folded dressing lies in the additive box Dressed Big, $|\varepsilon_i|\le0.0015$ and $|\eta|\le0.002$.

In the certificates $\varepsilon_1$ is a variable. The dressed phase A field has $\eta$, $\Lambda$ and $\varepsilon_1$ as variables 5, 6 and 7, and $\varepsilon_1$ multiplies $S$ in the row for $\Phi$:

```lean
-- from BoussinesqBlowup.Num.PreCrossingP
def preRhsAP : Fin 2 → Expr := fun i ↦
  [Expr.add (Expr.add (Expr.var 1) (Expr.mul (Expr.var 6) (Expr.var 0))) (Expr.var 5),
   Expr.add (Expr.var 3) (Expr.mul (Expr.var 7) (Expr.var 3))].getD i.val (Expr.const 0)
```

The perturbation box of the Big pre-crossing certificates is the same for every sub-box, so it is defined once, in SB0. It is three intervals, and a kernel check confirms that they contain $|\eta|\le0.002$, $\Lambda=0$ and $|\varepsilon_1|\le0.0015$:

```lean
-- from BoussinesqBlowup.Num.Cert.SubBox0.DPreBig_Om
def dpreB_OmA : Array FixedInterval := #[⟨(-2305843009213695), 2305843009213695⟩, ⟨0, 0⟩, ⟨(-1729382256910272), 1729382256910272⟩]
```

The integers are $0.002\cdot2^{60}$ and $0.0015\cdot2^{60}$, rounded outward with one unit to spare. A dressed piece is checked by [[BoussinesqBlowup.Num.pLeafOK]], which is `leafOK` with one more evaluation. It runs `evalD` with the perturbation slots as the direction of differentiation, so by `evalD_slope_sound` the result `PertHi` encloses the change of the field between no perturbation and any perturbation in the box. The inflow test must survive that change:

```lean
-- from BoussinesqBlowup.Num.CheckP
        decide (0 < (FixedInterval.sub (FixedInterval.add Ahi (FixedInterval.mul Bhi R)) PertHi).lo) && decide (0 < (FixedInterval.add (FixedInterval.add Alo (FixedInterval.mul Blo R)) PertLo).lo)
```

The perturbation functions are arbitrary within their bounds, so the walls hold for every dressing at once. The dressed over-tilt chunks of HB01234 and HB567 do the same after the crossing, and together they prove the sign clause of the dressed Big windows:

```lean
-- from BoussinesqBlowup.Original.ReducedSystem.LandingWindows.Basic
  signs : ∀ ψ₀ c₀ Θ₀ w, IsBoxPoint ψ₀ c₀ Θ₀ w → ∀ d : Dressing, d.IsC1 → d.InAdditiveBox 0.0015 0.002 →
    ∀ R : DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d,
      (∀ D ∈ Ioc 0 (rbZlo (ψ₀ * c₀)), ∀ r, FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv)
          D r → 0 < r) ∧
      (∀ r, FlatLandingSlope ψ₀ (dressedCoastSigma ψ₀ d R.sv (R.x R.sv)) R.sv d (R.x R.sv)
          (rbZhi (ψ₀ * c₀)) r → r < 0)
```

For every dressing in the box the landing slope is positive for every hump length up to `rbZlo` and negative at `rbZhi`. Back in the tower, `BoussinesqBlowup.Tower.hii_of_W` (`BoussinesqBlowup/Original/StageStep/Landing/PreCrossing.lean`) applies this to the run of stage $k+1$. At every stage of the tower $C_0=\psi_0c_0\le\tfrac1{800}$, so only the first cell's constants are read. At $k=1$ the landing function is $\le0$ at $D=6674268347/2^{32}=1.55397$ and $\ge0$ at $D=6468109919/2^{32}=1.50597$. At later stages the Small box gives $1.53597$ and $1.51997$. All four lie in $[1.47,1.60]$. `BoussinesqBlowup.Tower.theoremH` (`BoussinesqBlowup/Original/StageStep/TheoremH/Statement.lean`) then picks the first root in that interval by the intermediate value theorem, as [Climbing the staircase](#/chapter/climbing-the-staircase) explains.

![A vertical chain of nine boxes, each tagged PDE tower, dressed ODE or certificates, from ManoeuvreFan at the top to Theorem H at the bottom, each with its key numbers.](assets/ch06-error-trace.png "One error term, ε₁, followed from the tower to the landing root. The tags name the part of the proof each step lives in, and every number is read from the source.")

Read [Figure 6.6](#/chapter/certificates-checked-by-the-kernel/figure-ch06-error-trace) from the top. The first three boxes turn a property of the fluid, how fast the old layer's gradient can change, into the size of one dressing function. The fourth puts it in the shape the certificates use, and the next two are the certificates, where $\varepsilon_1$ becomes an interval of integers. The last three come back out: a sign change of the landing slope, a sign change of the tower's landing function, and the root that fixes the next stage. The budget $0.0013$ becomes $0.0014$ after the exponential and $0.0015$ after the $C^1$ extension, which is the size of the box the certificates were built for.

::: details The Lean declarations

- Intervals: [[BoussinesqBlowup.Num.FixedInterval]], [[BoussinesqBlowup.Num.FixedInterval.mem]], [[BoussinesqBlowup.Num.FixedInterval.const]], [[BoussinesqBlowup.Num.FixedInterval.add]], [[BoussinesqBlowup.Num.FixedInterval.sub]], [[BoussinesqBlowup.Num.FixedInterval.mul]], [[BoussinesqBlowup.Num.FixedInterval.mul4]], [[BoussinesqBlowup.Num.FixedInterval.div]], [[BoussinesqBlowup.Num.FixedInterval.sqrt]], [[BoussinesqBlowup.Num.ible]], [[BoussinesqBlowup.Num.shr]], [[BoussinesqBlowup.Num.shrUp]], and the rules [[BoussinesqBlowup.Num.FixedInterval.mem_mul]], [[BoussinesqBlowup.Num.FixedInterval.mem_div]], [[BoussinesqBlowup.Num.FixedInterval.mem_sqrt]].
- Formulas: [[BoussinesqBlowup.Num.Expr]], [[BoussinesqBlowup.Num.evalR]], [[BoussinesqBlowup.Num.evalI]], [[BoussinesqBlowup.Num.evalD]], [[BoussinesqBlowup.Num.evalI_sound]], [[BoussinesqBlowup.Num.evalD_sound]], [[BoussinesqBlowup.Num.evalD_slope_sound]].
- Tubes: [[BoussinesqBlowup.Num.IPoly]], [[BoussinesqBlowup.Num.PieceCert]], [[BoussinesqBlowup.Num.FieldData]], [[BoussinesqBlowup.Num.FieldSem]], `BoussinesqBlowup.Num.leafOK`, `BoussinesqBlowup.Num.checkPiece`, `BoussinesqBlowup.Num.checkPiece_sound` (all in `BoussinesqBlowup/Original/Num/Check.lean`), [[BoussinesqBlowup.Num.chainOK]], `BoussinesqBlowup.Num.chainOK_sound` (`BoussinesqBlowup/Original/Num/Check.lean`), [[BoussinesqBlowup.Num.tube_invariant_piece]].
- The example: `BoussinesqBlowup.Num.Cert.SubBox0.preA_p0`, `BoussinesqBlowup.Num.Cert.SubBox0.preA_p0_ok` (both in `BoussinesqBlowup/Original/Num/Cert/SubBox0/PreA_p0.lean`), `BoussinesqBlowup.Num.preRhsA`, `BoussinesqBlowup.Num.preRhsB`, `BoussinesqBlowup.Num.preRowsOK` (all in `BoussinesqBlowup/Original/Num/PreCrossingCert.lean`), `BoussinesqBlowup.Num.PreCert` (`BoussinesqBlowup/Original/Num/OverTiltRows.lean`).
- Trigonometry and the table: [[BoussinesqBlowup.Num.preAux]], [[BoussinesqBlowup.Num.preAux_sound]], [[BoussinesqBlowup.Num.HCell]], [[BoussinesqBlowup.Num.CellOK]], [[BoussinesqBlowup.Num.TableSound]], [[BoussinesqBlowup.Num.tableCertOK]], [[BoussinesqBlowup.Num.tableCertOK_sound]], [[BoussinesqBlowup.Num.hTab]], [[BoussinesqBlowup.Num.hTab_cert]], [[BoussinesqBlowup.Num.hTab_sound]].
- Covers and assembly: `BoussinesqBlowup.Num.SubBoxCert`, `BoussinesqBlowup.Num.SubBoxCert.Valid`, `BoussinesqBlowup.Num.subBoxesCover` (all in `BoussinesqBlowup/Original/Num/UndressedRows.lean`), `BoussinesqBlowup.Num.chunksCover` (`BoussinesqBlowup/Original/Num/OverTiltRows.lean`), `BoussinesqBlowup.Num.Cert.SubBox0.theta_cov` (`BoussinesqBlowup/Original/Num/Cert/SubBox0/All.lean`), `BoussinesqBlowup.Num.DSubBoxCert`, `BoussinesqBlowup.Num.dCellsCover` (both in `BoussinesqBlowup/Original/Num/DressedAssembly.lean`), `BoussinesqBlowup.Num.Cert.subBoxes_cover` (`BoussinesqBlowup/Original/Num/Cert/All.lean`), `BoussinesqBlowup.Num.landingWindowsODE_of_certs` (`BoussinesqBlowup/Original/Num/Final.lean`), `BoussinesqBlowup.Num.gradientBlowup_of_certs` (`BoussinesqBlowup/Original/Outline.lean`), `BoussinesqBlowup.Num.Cert.gradientBlowup` (`BoussinesqBlowup/Original/Num/Cert/Final01.lean`).
- The default library, for the forced Euler proof: [[BoussinesqBlowup.Num.DSubBoxCert]], [[BoussinesqBlowup.Num.dCellsCover]], [[BoussinesqBlowup.Num.Cert.dSubBoxes]], [[BoussinesqBlowup.Num.dressedGroups_of_certs]], [[BoussinesqBlowup.Num.landingWindowsW_of_dcerts]].
- Perturbations: [[BoussinesqBlowup.Num.preRhsAP]], [[BoussinesqBlowup.Num.Cert.SubBox0.dpreB_OmA]], [[BoussinesqBlowup.Num.Cert.SubBox0.dpreB_OmA_ok]], [[BoussinesqBlowup.Num.omPOKA_sound]], [[BoussinesqBlowup.Num.pCheckPiece_sound]], [[BoussinesqBlowup.FlatWindowsDressedBig.signs]].
:::
