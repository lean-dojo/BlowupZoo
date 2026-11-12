---
number: 13
slug: the-analysis-underneath
title: The analysis underneath
summary: The classical analysis of the plane under the blowup proof. Five facts of potential theory and a Bogovskii operator on annuli are stated once as propositions and proved in a separate layer. The Bogovskii proof runs through a small Calderón-Zygmund theory, a few constants are certified by exact arithmetic, and two toolkits supply smoothness norms, Taylor jets, sums of oscillating bands and existence theorems for ordinary and Volterra equations.
phases: [library]
---

::: plain
The blowup proof leans on facts about the plane that textbooks prove in a chapter or two: how to invert the Laplacian, why a weakly harmonic function is smooth, how smoothness passes from a source to its potential, how to invert the divergence without leaving a domain. The proof states them once, as two propositions, and takes them as hypotheses. A separate layer proves both, and one of the proofs needs a small theory of singular integrals built from the ground up. Two toolkits beside it supply norms, Taylor jets and existence theorems for differential equations.
:::

The construction in the earlier chapters works with explicit objects: a stage, a layer, a tower of layers, a readout at the blowup time. Around these objects the proof keeps asking the same few analytic questions. What velocity does a vorticity produce? Can a field with a prescribed curl be supported in a disc? If a function is harmonic in the weak sense, is it harmonic? A paper answers each of these with a citation. In Lean each answer is a theorem, and the proof is arranged so that each one is paid for once.

The arrangement has two halves. [[BoussinesqBlowup.PotentialTheoryR2]] is a structure with five fields, and [[BoussinesqBlowup.BogovskiiAnnulusR2]] is one statement about annuli. Both are propositions. The modules that the two proofs build on, the Biot and Savart law, the Leray kernel and the curl inversion, take them as hypotheses, called `hB` and `hP` in the proofs. Every other step imports the proofs and starts with `have hP := Lit.potential_theory_R2`, and a step that needs a fact reads it off, as in `hP.newtonian` or `hP.weyl`. The uniqueness theorem, which the affine-core proof calls, and the force of the forced Euler proof are steps of this kind. The original planar proof of the Boussinesq theorem, kept as the library `BoussinesqBlowupOriginal` ([The Boussinesq proof in one pass](#/chapter/the-boussinesq-proof-in-one-pass)), carries the two propositions further up: its blowup theorem `BoussinesqBlowup.gradientBlowup_of_windows` (`BoussinesqBlowup/Original/Outline.lean`) takes them as its first two hypotheses, and the top of that development supplies them:

```lean
-- from BoussinesqBlowup.Original.Outline
theorem theorem01' (hW : LandingWindowsW) (hU : FlatWindowsUndressed) : GradientBlowup := by
  exact gradientBlowup_of_windows Lit.bogovskii_annulus_R2 Lit.potential_theory_R2 hW hU
```

The other two hypotheses of that theorem are window bounds on the landing manoeuvre, treated in other chapters. The two propositions are proved in the literature layer, whose declarations carry the prefix `Lit` and which knows nothing about the Boussinesq system. Each result there is stated in textbook form, with explicit hypotheses and constants that are shown to exist but not computed.

Part of the general calculus comes from [LeanPDE](https://github.com/Robertboy18/PDEAtlas), a Lean library for partial differential equations. Its partial derivative `∂[i] f` is the same function as `pd i f` here, and its iterated derivative `iteratedPartialDeriv w f` along a word $w$ of coordinates is the one used throughout, so rules such as the derivative of a product, the symmetry of second derivatives and the support of a derivative are cited from it rather than proved again.

## Five facts about the plane

::: plain
The first proposition bundles the Newtonian potential, the Schauder estimate, interior bounds for harmonic functions, Weyl's lemma and a Sobolev embedding. Each field is proved in its own module, and the proposition is assembled in one line. Most of the proof reads only the Newtonian potential, through the Biot and Savart law, while the curl inversion reads almost everything.
:::

The fundamental solution of the planar Laplacian and the potential it generates are

$$
G(z)=\frac1{2\pi}\log|z|,\qquad NF(x)=\int_{\mathbb R^2}G(x-y)\,F(y)\,dy, \tag{13.1}
$$

[[BoussinesqBlowup.Gfun]] and [[BoussinesqBlowup.newtonPotential]] in the source. Three of the five fields are shown below, with `pd i` the partial derivative in $x_i$, `Δ` the Laplacian, `iteratedPartialDeriv w` the iterated derivative along a word $w$ of coordinates, and `gradG` the gradient $z/(2\pi|z|^2)$ of $G$.

```lean
-- from BoussinesqBlowup.Hypotheses.BiotSavart
structure PotentialTheoryR2 : Prop where
  newtonian : ∀ F : R2 → ℝ, ContDiff ℝ ∞ F → HasCompactSupport F →
    ContDiff ℝ ∞ (newtonPotential F) ∧
    (∀ x, Δ (newtonPotential F) x = F x) ∧
    (∀ x, ∀ i : Fin 2, pd i (newtonPotential F) x = ∫ y, (gradG (x - y)) i * F y)
...
  harmonicInterior : ∀ (u : R2 → ℝ) (Ω Ω' : Set R2) (d M : ℝ), 0 < d → IsOpen Ω →
    HarmonicOnNhd u Ω → (∀ x ∈ Ω', closedBall x d ⊆ Ω) → (∀ x ∈ Ω, |u x| ≤ M) →
    ∀ (w : List (Fin 2)) (x : R2), x ∈ Ω' →
      |iteratedPartialDeriv w u x| ≤ (2 * (w.length : ℝ) / d) ^ w.length * M
  weyl : ∀ v : R2 → ℝ, LocallyIntegrable v volume →
    (∀ φ : R2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, v x * Δ φ x = 0) →
    ∃ h : R2 → ℝ, HarmonicOnNhd h univ ∧ v =ᵐ[volume] h
```

The two fields left out are `schauder`, which bounds Hölder norms of $\nabla NF$ by those of $F$, and `sobolevEmbedding`, which bounds Hölder norms of a function by $L^2$ norms of its derivatives. The proposition is assembled by one anonymous constructor:

```lean
-- from BoussinesqBlowup.Lit.PotentialTheory
theorem potential_theory_R2 : PotentialTheoryR2 := by
  exact ⟨newtonian, schauder, harmonicInterior, weyl, sobolevEmbedding⟩
```

Its five components are theorems of the literature layer, one module each: [[BoussinesqBlowup.Lit.newtonian]], [[BoussinesqBlowup.Lit.schauder]], [[BoussinesqBlowup.Lit.harmonicInterior]], [[BoussinesqBlowup.Lit.weyl]] and [[BoussinesqBlowup.Lit.sobolevEmbedding]]. The Bogovskii proposition is proved by [[BoussinesqBlowup.Lit.bogovskii_annulus_R2]].

Figure 13.1 follows the facts into the proof. The Biot and Savart law, which recovers a velocity from its vorticity, reads only the Newtonian potential. The kernel of the Leray splitting in [Uniqueness without the pressure](#/chapter/uniqueness-without-the-pressure) reads only Weyl's lemma. The curl inversion `BoussinesqBlowup.CurlInversion.exists_odd_curl_inverse` (`BoussinesqBlowup/Original/CurlInversion/Basic.lean`) of [A force that stays smooth](#/chapter/a-force-that-stays-smooth) reads the Bogovskii proposition and every field except Weyl's lemma. Further on, the Biot and Savart law reaches almost every part of the construction, and the curl inversion is used by the force of each stage and by the Euler ring.

![Three columns of boxes joined by arrows. Six boxes with coloured edges on the left, three grey boxes in the middle, six grey boxes on the right, with small coloured dots on four of the right-hand boxes.](assets/ch13-library.png "Left, the five fields of the potential theory proposition and the Bogovskii proposition, all proved in the literature layer. Middle, the three steps that read them: the Biot and Savart law, the kernel of the Leray splitting and the curl inversion. Right, the parts of the proof that use those steps. An arrow means that a declaration of the step mentions the fact, or that a module of the part mentions the step. A coloured dot marks a part that also reads a fact directly. The planar parts are those of the original planar proof of the Boussinesq theorem, read from BoussinesqBlowup/Original/ where the default library changed or dropped a module: the blowup readout and the classical solution exist only there, and so does the use of the curl inversion in the force of each stage.")

## The Newtonian potential

::: plain
For a smooth compactly supported source $F$ the potential $NF$ is smooth, solves $\Delta NF=F$, and has its gradient given by the integrable kernel $\nabla G$. The proof moves derivatives onto $F$, takes the equation $\Delta NF=F$ from LeanPDE, and smooths the logarithm to justify the gradient formula. The rotated gradient of $NF$ is the Biot and Savart velocity of the vorticity $F$.
:::

The {{c13.newtonian}} is a convolution, and derivatives of a convolution may fall on either factor. Here $G$ is locally integrable and $F$ is smooth with compact support, so they fall on $F$. [[BoussinesqBlowup.Lit.iterPartial_newtonPotential]] gives $\partial^wNF=N(\partial^wF)$ for every word $w$, which makes $NF$ smooth and gives $\Delta NF=N(\Delta F)$. The equation $\Delta NF=F$ then comes down to the identity $N(\Delta\psi)=\psi$ for smooth compactly supported $\psi$.

That identity is a computation in polar coordinates around the point $x$. Let $m(r)$ be the mean of $\psi$ over the circle of radius $r$ about $x$. The mean of $\Delta\psi$ over the same circle is $r^{-1}(rm')'$, and two integrations by parts give

$$
\int G(y)\,\Delta\psi(x-y)\,dy=\int_0^\infty\log r\,\big(r\,m'(r)\big)'\,dr=-\int_0^\infty m'(r)\,dr=m(0)=\psi(x). \tag{13.2}
$$

The boundary terms vanish because $m'$ is zero for large $r$ and $r\log r\to0$ as $r\to0$.

LeanPDE proves the same equation for its planar fundamental solution $\Phi=-G$, which is normalised for $-\Delta$. Its theorem `PoissonEquation.negative_laplacian_fundamentalSolutionConvolution_two` says that $-\Delta(\Phi*F)=F$ for every compactly supported $C^2$ function $F$, and [[BoussinesqBlowup.Lit.laplacian_newtonPotential_eq]] turns it into $\Delta NF=F$ by a change of sign. The polar computation stays as [[BoussinesqBlowup.Lit.newton_pairing]], because the affine core uses the identity $N(\Delta\psi)=\psi$ itself.

The gradient formula needs one more idea. Moving a derivative from $F$ back onto $G$ is an integration by parts across the singularity of $G$ at the origin. The source replaces $G$ by the smooth kernel $G_\delta(z)=(4\pi)^{-1}\log(|z|^2+\delta^2)$, integrates by parts with nothing in the way ([[BoussinesqBlowup.Lit.Greg_ibp]]) and lets $\delta\to0$ ([[BoussinesqBlowup.Lit.Greg_tendsto]]). The limit exists because $\nabla G(z)=z/(2\pi|z|^2)$ has size $1/(2\pi|z|)$, which is integrable near the origin of the plane.

The field `newtonian` is what connects the potential theory to fluids. With $\nabla^\perp\psi=(-\partial_1\psi,\partial_0\psi)$ and $z^\perp=(-z_1,z_0)$, the velocity of a planar flow with vorticity $\omega$ is

$$
u=\nabla^\perp N\omega,\qquad u(x)=\frac1{2\pi}\int\frac{(x-y)^\perp}{|x-y|^2}\,\omega(y)\,dy. \tag{13.3}
$$

The first form is the definition [[BoussinesqBlowup.biotSavart]], and the second is the gradient formula of `newtonian`, rotated. The velocity bounds of the construction go through (13.3). A typical one is `BoussinesqBlowup.Kit.biotSavart_cnorm_global` (`BoussinesqBlowup/Original/Kit/BiotSavartGlobal.lean`): for a vorticity supported in a disc of radius $R$, the $C^k$ norm of the velocity is at most a constant times the $C^{k+1}$ norm of the vorticity, with the constant computed from the kernel bound $1/(2\pi|z|)$.

## Weyl's lemma with one mollifier

::: plain
Weyl's lemma says that a locally integrable function which is harmonic against test functions agrees almost everywhere with a smooth harmonic function. The proof comes from LeanPDE. It smooths the function at shrinking scales, and the mean value property shows that near each point the smoothed functions stop changing.
:::

The hypothesis of {{c13.weyl}} is $\int v\,\Delta\varphi=0$ for every smooth compactly supported $\varphi$. LeanPDE proves the lemma on any open set in any dimension, as `LaplacianEquation.exists_isHarmonicPDE_ae_eq_of_integral_laplacian_eq_zero`, and [[BoussinesqBlowup.Lit.weyl]] applies it to the whole plane.

The proof works near one point at a time. Take a cutoff $\chi$ supported in the domain and equal to one on a ball of radius $3R$, and smooth $\chi v$ with a radial bump $\rho_\varepsilon$ of mass one and radius $\varepsilon<R/4$. On the ball of radius $2R$ the smooth function $h_\varepsilon=(\chi v)*\rho_\varepsilon$ is harmonic. Its Laplacian at $x$ is the integral of $v$ against $\Delta\rho_\varepsilon(x-\cdot)$, since $\chi=1$ where that function lives, and the hypothesis makes the integral zero. A harmonic function equals its own average against a radial bump, by the mean value property, and two smoothings can be done in either order, so on the ball of radius $R$

$$
h_\varepsilon=h_\varepsilon*\rho_\delta=h_\delta*\rho_\varepsilon=h_\delta.
$$

All the smoothings agree there with one harmonic function. As $\varepsilon\to0$ they converge to $\chi v$ in $L^1$, so that function is $v$ almost everywhere on the ball. Two such functions on overlapping balls are both equal to $v$ almost everywhere on the overlap, and being continuous they are equal there, so they glue to one harmonic function on the whole domain.

In [Uniqueness without the pressure](#/chapter/uniqueness-without-the-pressure) this is the step that turns a square integrable field, orthogonal to all gradients and rotated gradients, into a harmonic one, which an $L^2$ Liouville theorem then shows to be zero.

## Harmonic bounds and the Schauder estimate

::: plain
A harmonic function bounded by $M$ has derivatives of order $k$ bounded by $(2k/d)^kM$ at distance $d$ from the edge of its domain. The Schauder estimate says that the potential gains two derivatives over its source in Hölder norms, which sup norms cannot do. The first comes from LeanPDE, through the Poisson integral on a ball, and the second through smoothed second derivatives of $G$.
:::

The {{c13.harmonic}} comes from LeanPDE, which proves it in every dimension $n$. Inside a ball of radius $r$ about $c$ a harmonic function $u$ is the Poisson integral of its values on the boundary sphere. Differentiating the Poisson kernel at the centre writes the derivative of $u$ at $c$ in the direction of a unit vector $e$ as $n/(|S^{n-1}|\,r)$ times the integral of $u(c+r\omega)\,\langle e,\omega\rangle$ over the unit sphere. Since $|\langle e,\omega\rangle|\le1$,

$$
|\nabla u(c)|\le\frac nr\,\sup_{|x-c|=r}|u(x)|, \tag{13.4}
$$

which is `IsHarmonicPDE.norm_fderiv_le`. A derivative of a harmonic function is harmonic, so (13.4) can be applied again. For a derivative of order $k$ at a point at distance $d$ from the boundary, `IsHarmonicPDE.norm_iteratedFDeriv_le` nests $k$ balls of radius $d/k$ and pays a factor $nk/d$ on each. In the plane $n=2$, and [[BoussinesqBlowup.Lit.harmonicInterior]] bounds each iterated partial derivative by the full derivative of the same order, which gives the bound $(2k/d)^kM$ of the field `harmonicInterior`. The curl inversion applies it to the gradient of $NF$ on the annulus $R<|x|<3R$, where a source supported in the disc of radius $R$ leaves its potential harmonic.

The {{c13.schauder}} is the field `schauder`. For $F$ smooth and supported in the disc of radius $R$ and $0<\alpha<1$, the gradient $\nabla NF$ is bounded in $C^{k+1,\alpha}$ on the disc of radius $2R$ by a constant times the $C^{k,\alpha}$ norm of $F$. The Hölder exponent cannot be dropped. The second derivatives $\partial_i\partial_jNF$ are singular integrals of $F$ against $\partial_i\partial_jG$, a kernel of size $|z|^{-2}$ that is not integrable at the origin, and such an operator is bounded on Hölder spaces but not on bounded functions.

[[BoussinesqBlowup.Lit.real_schauder]] proves the estimate with smoothed kernels. Replace $G$ by $G_\delta$ once more. Its second derivatives are smooth, and its Laplacian is

$$
\Delta G_\delta(z)=\rho_\delta(z)=\frac1\pi\,\frac{\delta^2}{(|z|^2+\delta^2)^2},
$$

a bump of mass one that concentrates at the origin as $\delta\to0$. Subtracting half of it from each diagonal second derivative leaves the kernel $k_\delta=\partial_i\partial_jG_\delta-\tfrac12\delta_{ij}\rho_\delta$, whose integral over every disc centred at the origin is zero. This cancellation is what a Hölder estimate needs. The operator with kernel $k_\delta$ is bounded on $C^\alpha$ uniformly in $\delta$, by the usual split of a difference $S_\delta h(x)-S_\delta h(x')$ into a near part, within a few multiples of $|x-x'|$, and a far part. The diagonal term $\tfrac12\rho_\delta*h$ is an average of $h$ and costs nothing. Letting $\delta\to0$ gives the bound for $\partial_i\partial_jNF$, and the lower derivatives are easier.

## Sobolev embedding through the Fourier transform

::: plain
In the plane, two square integrable derivatives bound a function and its Hölder seminorm of any exponent below one. The source proves this with the Fourier transform and the Cauchy-Schwarz inequality, and the constant it gets does not depend on how many derivatives are counted. At the exponent one half the constant is about 25.8.
:::

The {{c13.sobolev}} of the field `sobolevEmbedding` bounds the $C^{k,\alpha}$ norm of a smooth compactly supported $f$ by $C\|f\|_{H^{k+2}}$. Here [[BoussinesqBlowup.sobolevNorm]] $\|f\|_{H^m}$ is the sum over $j\le m$ of the $L^2$ norms of the $j$-th derivatives. The curl inversion needs it because the Bogovskii operator of the next section gains a derivative in Sobolev norms, while the rest of the construction counts Hölder norms.

The proof writes $f$ as the inverse Fourier transform of $\hat f$, so that $|f(x)|\le\int|\hat f|$, and applies the Cauchy-Schwarz inequality against the weight $1+|\xi|^2$:

$$
|f(x)|\le\Big(\int_{\mathbb R^2}\frac{d\xi}{(1+|\xi|^2)^2}\Big)^{1/2}\Big(\int_{\mathbb R^2}(1+|\xi|^2)^2\,|\hat f(\xi)|^2\,d\xi\Big)^{1/2}.
$$

The first integral is $\pi$. The square root of the second is at most twice $\|f\|_{H^2}$, because multiplying $\hat f$ by $|\xi|^2$ corresponds to taking two derivatives of $f$. The constant that comes out is $K_0=2\sqrt\pi\approx3.545$. For the Hölder seminorm, the bound $|e^{2\pi ia}-e^{2\pi ib}|\le2\,(2\pi|a-b|)^\alpha$ with $a-b=\langle x-y,\xi\rangle$ brings in a factor $|\xi|^\alpha|x-y|^\alpha$, and the same Cauchy-Schwarz step runs with the weight $|\xi|^{2\alpha}/(1+|\xi|^2)^2$. Its integral

$$
\int_{\mathbb R^2}\frac{|\xi|^{2\alpha}}{(1+|\xi|^2)^2}\,d\xi=2\pi\int_0^\infty\frac{r^{2\alpha+1}}{(1+r^2)^2}\,dr \tag{13.5}
$$

is finite exactly when $\alpha<1$. At $\alpha=1$ it diverges like $\log r$, which is the Fourier side of the fact that two derivatives in $L^2$ fall just short of a Lipschitz bound in the plane. The seminorm constant is $K_\alpha=4(2\pi)^\alpha$ times the square root of (13.5). At $\alpha=\frac12$ the integral is $\pi^2/2$, so $K_{1/2}=4\pi\sqrt\pi\approx22.27$. The embedding constant is $K_0+K_\alpha$, about $25.82$ at $\alpha=\frac12$, and it is the same for every $k$.

## Inverting the divergence on an annulus

::: plain
The curl inversion cuts off a potential and has to repair the cut without leaving an annulus. The repair is a Bogovskii operator, a linear right inverse of the divergence that keeps supports and gains one derivative. Bogovskii's formula works on domains that are star-shaped with respect to a disc, which an annulus is not, so the source cuts the annulus into pieces and passes the mean of the data from piece to piece.
:::

The curl inversion wants a field supported in a disc whose curl is a given $F$, where $F$ is even, has mean zero and is supported in the disc of radius $R$. Rotating $\nabla NF$ by a quarter turn gives a field with curl $F$, but $NF$ does not have compact support. Cut it off with a smooth $\chi$ that equals one on the disc of radius $13R/8$ and vanishes beyond $27R/16$:

$$
\nabla\cdot(\chi\nabla NF)=\chi F+\nabla\chi\cdot\nabla NF=F+\nabla\chi\cdot\nabla NF.
$$

The error $e=\nabla\chi\cdot\nabla NF$ lives where $\nabla\chi\ne0$, inside the annulus $5R/4<|x|<15R/8$. The divergence of a compactly supported field integrates to zero, so $\int e=-\int F=0$. A {{c13.bogovskii}} $B$ on that annulus then gives the field $v=\chi\nabla NF-Be$, which is [[BoussinesqBlowup.CurlInversion.recOp]]. It is supported in the disc of radius $15R/8$ and has $\nabla\cdot v=F$, and a quarter turn turns the divergence into a curl. [A force that stays smooth](#/chapter/a-force-that-stays-smooth) shows how `BoussinesqBlowup.CurlInversion.exists_odd_curl_inverse` (`BoussinesqBlowup/Original/CurlInversion/Basic.lean`) turns this into the forces of the construction.

The proposition `BogovskiiAnnulusR2` asks, for every annulus $r_1<|x|<r_2$, for an operator $B$ that is linear on smooth mean zero data supported in the annulus, with $Bg$ supported in the annulus, $\nabla\cdot Bg=g$, and $\|Bg\|_{H^{m+1}}\le C_m\|g\|_{H^m}$ for every $m$.

Bogovskii's formula takes a smooth $\varphi$ of integral one and a domain $D$ that is star-shaped with respect to every point of the support of $\varphi$. For $g$ supported in $D$ it sets

$$
B_\varphi g(x)=\int_{\mathbb R^2}g(x-z)\,z\int_0^\infty\varphi(x+tz)\,(1+t)\,dt\,dz. \tag{13.6}
$$

Where the integrand is not zero, $y=x-z$ lies in the support of $g$ and $p=x+tz$ in the support of $\varphi$, and $x$ lies on the segment from $y$ to $p$. Star-shapedness puts $x$ in $D$, so $B_\varphi g$ is supported in $D$. A computation, [[BoussinesqBlowup.Lit.div_bogPiece]], gives

$$
\nabla\cdot B_\varphi g=\Big(\int\varphi\Big)g-\Big(\int g\Big)\varphi,
$$

which is $g$ when $g$ has mean zero. The source calls (13.6) [[BoussinesqBlowup.Lit.bogPiece]] and proves it equal to the planar case of the general operator [[BoussinesqBlowup.Lit.CalderonZygmund.bogOp]] of the next section. Derivatives commute with it up to a change of weight: $\partial_jB_\varphi g$ is $B_\varphi(\partial_jg)$ plus the same formula with $\partial_j\varphi$ in place of $\varphi$. [[BoussinesqBlowup.Lit.bogPiece_sobolev]] uses this to prove the Sobolev gain by induction on $m$, letting $\varphi$ vary along the way. The base case, a bound on first derivatives in $L^2$, is where singular integrals come in.

An annulus is not star-shaped with respect to any disc, so the source cuts it into $N$ pieces

$$
D_k=\{x:\ r_1<|x|<r_2,\ \langle x,u_k\rangle>c\},\qquad u_k=\big(\cos(2\pi k/N),\sin(2\pi k/N)\big),
$$

each star-shaped with respect to a small disc of radius $\varepsilon$ about $tu_k$. [[BoussinesqBlowup.Lit.AnnulusData]] collects the pieces together with the bumps and the partition of unity described below. The inner disc is the only obstacle to star-shapedness, since the outer disc and the half plane are convex. [[BoussinesqBlowup.Lit.segment_norm_gt]] says that the segment from $p$ to $x$ stays outside the circle of radius $r$ whenever both endpoints do and $r^2\le\langle p,x\rangle$. For $p$ within $\varepsilon$ of $tu_k$ and $x$ in $D_k$, $\langle p,x\rangle>tc-\varepsilon r_2$, so the inequality $r_1^2+\varepsilon r_2\le tc$ is what the proof needs.

The data $g$ splits along a smooth partition of unity $\sum_k\chi_k=1$ with $\chi_k$ supported in $D_k$, but a piece $\chi_kg$ has no reason to have mean zero. The source moves the excess mass along a chain. It places a bump $\theta_k$ of mass one in the overlap $D_k\cap D_{k+1}$, on the disc of radius $\varepsilon$ about the point at radius $t$ halfway in angle between $u_k$ and $u_{k+1}$. It forms the running sums $c_k=\sum_{j\le k}\int\chi_jg$ ([[BoussinesqBlowup.Lit.splitCoeff]]), and sets

$$
g_k=\chi_kg-c_k\theta_k+c_{k-1}\theta_{k-1},\qquad c_{-1}=0. \tag{13.7}
$$

Each $g_k$ has integral $\int\chi_kg-c_k+c_{k-1}=0$ and is supported in $D_k$. The sum over $k$ telescopes to $g-c_{N-1}\theta_{N-1}$, and $c_{N-1}=\int g=0$. So $Bg=\sum_kB_{\varphi_k}g_k$, with $\varphi_k$ a bump of mass one on the small disc about $tu_k$, does everything the proposition asks. Each $c_k$ is bounded by the $L^1$ norm of $g$, which on a bounded annulus is bounded by its $L^2$ norm, so the Sobolev bounds pass from the pieces to the sum.

[[BoussinesqBlowup.Lit.exists_parameters]] chooses the numbers. With $s=2r_1/(r_1+r_2)<1$ and $t=(r_1+r_2)/2$, so that $ts=r_1$, it takes any $N$ with $\kappa=\cos(\pi/N)>s$ and sets

$$
c=\frac{r_1(2s+\kappa)}3,\qquad c'=\frac{r_1(s+2\kappa)}3,\qquad
\varepsilon=\min\Big(\frac{r_2-r_1}4,\ \frac{tr_1(\kappa-s)}{3r_2},\ \frac{t\kappa-c'}2\Big).
$$

These satisfy $c<c'<r_1\kappa$, $r_1<t-\varepsilon$, $t+\varepsilon<r_2$, $r_1^2+\varepsilon r_2\le tc$ and $c'<t\kappa-\varepsilon$. Every point of the closed annulus is within an angle $\pi/N$ of some $u_k$, so $\langle x,u_k\rangle\ge r_1\kappa>c'$ for that $k$. So the half planes $\langle x,u_k\rangle>c'$ already cover the closed annulus, and inside the annulus they cut out thinner pieces, with $c'$ in place of $c$. The partition of unity is built on that cover, and each thin piece sits inside $D_k$. The last inequality puts the disc that carries $\theta_k$ inside both neighbouring thin pieces, since every point $p$ of it has $\langle p,u_k\rangle\ge t\cos(\pi/N)-\varepsilon>c'$, and the same holds for $u_{k+1}$.

For the annulus of the curl inversion, $r_1=5R/4$ and $r_2=15R/8$, so $s=4/5$. Four pieces are not enough, since $\cos(\pi/4)\approx0.707$ is below $s$, and five are, since $\cos(\pi/5)\approx0.809$ is above it. Lean never computes $N$ and takes one from the limit $\cos(\pi/N)\to1$. With $N=5$ the recipe gives $\varepsilon\approx0.0031R$, so each piece is star-shaped with respect to a disc a third of a percent of $R$ in radius. The inner disc leaves very little room, and the proof only needs some. Figure 13.2 tries three, four and five pieces on this annulus.

![An annulus cut by straight chords, beside a plot. A point runs along the inner circle, joined by a segment to the nearest dot. With three and four pieces some corners of the annulus are shaded and the plotted curve dips below a horizontal line at 0.8. With five pieces nothing is shaded and the curve stays above the line. The plot then zooms in on the dip, where three more horizontal lines sit between 0.8 and the bottom of the dip.](assets/ch13-annulus-pieces.gif "The annulus 5/4 < |x| < 15/8 of the curl inversion at R = 1, with the chords ⟨x, uₖ⟩ = r₁s = 1 for N = 3, 4 and 5. A point x runs along the inner circle, and the segment from the nearest bump centre t·uₖ is green when ⟨t·uₖ, x⟩ ≥ r₁² and vermilion when not. On the right the largest ⟨x, uₖ⟩/r₁ dips to cos(π/N), which is 0.500 and 0.707 for three and four pieces, below s = 0.8, and 0.809 for five. The zoom at the end shows c/r₁ = 0.8030 and c′/r₁ = 0.8060 cutting the gap from s to cos(π/5) into three equal steps of 0.0030, which leaves ε = 0.0031.")

## A small Calderón-Zygmund theory

::: plain
The first derivatives of a Bogovskii field are a singular integral of the data whose kernel also depends on the point. Bounding them needs a piece of Calderón-Zygmund theory, and the source builds it in every dimension. The steps are the Cotlar-Stein lemma, dyadic cubes and weak type (1,1), Marcinkiewicz interpolation and duality, and finally kernels that vary with the point.
:::

Differentiate (13.6) in $x$. A first derivative of a component of $B_\varphi g$ splits into three parts: a principal value integral $\mathrm{p.v.}\int N(x,z)\,g(x-z)\,dz$, an integral against a weakly singular kernel, and a smooth multiple of $g(x)$. Only the first is hard. For each $x$ the kernel $N(x,\cdot)$ is homogeneous of degree $-n$ and has mean zero on spheres, and it depends smoothly on $x$. [[BoussinesqBlowup.Lit.CalderonZygmund.VarKernel]] records these properties, together with vanishing for large $|x|$ and bounds on up to $n+1$ derivatives in $x$. This part lives in its own namespace, `BoussinesqBlowup.Lit.CalderonZygmund`, and works in every dimension $n$.

The theory starts with kernels that do not depend on $x$. [[BoussinesqBlowup.Lit.CalderonZygmund.homKer]] is $\Omega(z/|z|)\,|z|^{-n}$ for an angular part $\Omega$ that is bounded and $C^1$ with mean zero ([[BoussinesqBlowup.Lit.CalderonZygmund.AngularPart]]). Convolution with it is a {{c13.czoperator}}. The kernel is integrable neither near zero nor at infinity, so the theory works with the truncated kernels [[BoussinesqBlowup.Lit.CalderonZygmund.truncate]], which keep $\varepsilon<|z|<R$, and proves every bound with a constant that does not depend on $\varepsilon$ or $R$. The $L^2$ bound, [[BoussinesqBlowup.Lit.CalderonZygmund.truncated_L2_uniform]], comes from cutting the kernel into dyadic shells $2^i\le|z|<2^{i+1}$. Each shell gives a bounded convolution $T_i$, and for shells far apart the products $T_i^*T_j$ are small, because the mean zero of $\Omega$ lets one shell average out over the scale of the other. The {{c13.cotlarstein}} turns this almost orthogonality into a bound that does not depend on the number of shells:

$$
\|T_i^*T_j\|\le\gamma_{ij}^2,\quad\|T_iT_j^*\|\le\gamma_{ij}^2,\quad\sum_j\gamma_{ij}\le S,\quad\sum_i\gamma_{ij}\le S\quad\Longrightarrow\quad\Big\|\sum_iT_i\Big\|\le S. \tag{13.8}
$$

[[BoussinesqBlowup.Lit.CalderonZygmund.cotlarStein]] proves it for finite families on a complex Hilbert space, through a version in any C*-algebra, [[BoussinesqBlowup.Lit.CalderonZygmund.cstar_cotlarStein]]. The proof is the classical one: expand $(T^*T)^m$ for $T=\sum_iT_i$, bound each product of $2m$ factors by the geometric mean of two pairings, and let $m$ grow so that the number of pieces disappears under the $2m$-th root.

From $L^2$ the theory moves to $L^p$. [[BoussinesqBlowup.Lit.CalderonZygmund.HormanderKernel]] is Hörmander's condition,

$$
\int_{|x|>2|y|}|K(x-y)-K(x)|\,dx\le A\qquad\text{for all }y, \tag{13.9}
$$

and together with an $L^2$ bound it gives weak type $(1,1)$, a bound $C\|f\|_1/t$ on the measure of the set where $|Tf|>t$. [[BoussinesqBlowup.Lit.CalderonZygmund.weak11_of_CZPair]] proves this for any linear operator that is bounded on $L^2$ and is given by a kernel satisfying (13.9) away from the support of $f$. The proof is the Calderón-Zygmund decomposition at height $t$. The maximal dyadic cubes on which the average of $|f|$ exceeds $t$ ([[BoussinesqBlowup.Lit.CalderonZygmund.czCubes]]) split $f$ into a good part bounded by a multiple of $t$ ([[BoussinesqBlowup.Lit.CalderonZygmund.czGood]]), which the $L^2$ bound handles, and a bad part made of mean zero pieces on those cubes, which (13.9) controls away from the doubled cubes.

The {{c13.marcinkiewicz}} then fills in $1<p<2$. [[BoussinesqBlowup.Lit.CalderonZygmund.marcinkiewicz_weak11_strong]] carries an explicit constant. For a sublinear operator of weak type $(1,1)$ with constant $A_1$ and bounded on $L^r$ with constant $A_r$, the $L^p$ bound for $1<p<r$ is

$$
C_p=\Big(p\Big(\frac{2A_1}{p-1}+\frac{(2A_r)^r}{r-p}\Big)\Big)^{1/p}.
$$

For $r=2$, $p=3/2$ and $A_1=A_2=1$ this is $18^{2/3}\approx6.87$, and it blows up as $p$ approaches either end. For $p>2$ the source argues by duality, since the adjoint of such an operator is again one. [[BoussinesqBlowup.Lit.CalderonZygmund.Lp_of_L2]] packages both ranges, and [[BoussinesqBlowup.Lit.CalderonZygmund.truncated_Lp_uniform]] gives $L^p$ bounds for every $1<p<\infty$, uniform in the truncation, for the truncated homogeneous kernels. [[BoussinesqBlowup.Lit.CalderonZygmund.smoothTruncate_Lp_uniform]] does the same when the sharp cutoff is replaced by a smooth one.

Kernels that vary with $x$ come last. [[BoussinesqBlowup.Lit.CalderonZygmund.varKernel_Lp]] takes the Fourier transform of $N(x,z)$ in $x$. Each frequency $\xi$ gives a kernel in $z$ alone, of the kind already handled, and because $n+1$ derivatives in $x$ are bounded and $N$ vanishes for large $|x|$, its size decays like $(1+|\xi|)^{-(n+1)}$, which is integrable in dimension $n$. The operator with the varying kernel is thus an integral of fixed-kernel operators, each multiplied by a character in $x$, with integrable weights. The Bogovskii bounds follow: [[BoussinesqBlowup.Lit.CalderonZygmund.eLpNorm_fderiv_bogOp_le]] bounds the first derivatives of a Bogovskii field in $L^p$, and the planar proof uses it at $p=2$ as the base case of its induction.

## Certified constants

::: plain
A few constants of the construction are integrals that no rule of calculus evaluates. The literature layer brackets them with rational arithmetic that the Lean kernel checks, and a soundness theorem turns a successful check into real inequalities. The main one is the normalizing constant of the smooth step used when a stage lands.
:::

The construction ramps between regimes with a smooth step,

$$
\operatorname{step}(x)=\frac1Z\int_0^{x}e^{-1/(y(1-y))}\,dy\quad(0\le x\le1),\qquad Z=\int_0^1e^{-1/(y(1-y))}\,dy,
$$

and its windows need to know $Z$. The window W5, which bounds the second derivative of the control, also needs a bound on the second derivative of the step. [[BoussinesqBlowup.Lit.flatZ_mem]] puts $Z$ in $[0.0070298584058,\,0.0070298584238]$. The value is about $0.0070298584066$. [[BoussinesqBlowup.Lit.flatStep_rampCost]] bounds $|\operatorname{step}''|$ by $11.7$ everywhere. The second derivative is the derivative of the bump divided by $Z$, and a cruder certificate bounds the first by $0.0815$ and $Z$ below by $0.00702$. Their ratio is about $11.61$. The true maximum is about $11.04$, so the bound gives away little.

The certificate cuts $[a,\tfrac12]$ into cells, starting at $y=\tfrac12$, where the bump equals $e^{-4}$ and two rationals with nineteen decimal places bracket it. Each cell carries two polynomials with rational coefficients that bound the bump from below and from above. The bump solves $y^2(1-y)^2G'=(1-2y)G$, and a polynomial is certified as a bound on a cell by the sign of its residual in that equation there, a polynomial inequality that exact rational arithmetic checks. The polynomials are then integrated exactly. The bump is symmetric about $\tfrac12$ and increases on $[0,\tfrac12]$, so the leftover interval $[0,a]$ costs at most $a$ times its value at $a$. [[BoussinesqBlowup.Lit.certOK_sound]] is the soundness theorem: if the checker returns true for a list of cells, then twice the lower integral bounds $Z$ from below, twice the sum of the upper integral and the tail bounds it from above, and the derivative of the bump stays below the stated constant on $[a,\tfrac12]$. Kernel evaluation of the checker, with `decide`, supplies the true. [Certificates checked by the kernel](#/chapter/certificates-checked-by-the-kernel) describes the same technique at a much larger scale.

## The Cm24 library

::: plain
A second library, Cm24, carries the vocabulary of the layers: smoothness norms, Taylor polynomials at the origin, jets, sums of oscillating bands and seed profiles. It lives beside the proof with its own namespace and its own numbering of results. The main tree measures smoothness with its norms.
:::

The $C^j$ norm of [[BoussinesqBlowup.Analysis.cnorm]] is the supremum of $|\partial^wg(x)|$ over words $w$ of length at most $j$ and points $x$, with `iteratedPartialDeriv` the iterated derivative. It takes values in the extended nonnegative reals, so every function has one. [[BoussinesqBlowup.Analysis.cnormOn]] takes the same supremum over the points of a set, in any dimension, and the main tree's [[BoussinesqBlowup.cnorm]] is that norm on the whole plane, equal to [[BoussinesqBlowup.Analysis.cnorm]] by [[BoussinesqBlowup.Analysis.cnormOn_univ]].

The layers of [A layer on a background](#/chapter/a-layer-on-a-background) are built near the origin from Taylor data. [[BoussinesqBlowup.Analysis.taylorTrunc]] is the Taylor polynomial of degree $k$ at the origin,

$$
T_kg(x)=\sum_{i\le k}\sum_{j\le i}\frac{x_0^j\,x_1^{i-j}}{j!\,(i-j)!}\,\partial_0^j\partial_1^{i-j}g(0),
$$

and [[BoussinesqBlowup.Analysis.jet]] collects the same derivatives as the coefficients of a [[BoussinesqBlowup.Analysis.Poly]]. Transporting a polynomial by a flow and discarding every term above degree $l$ is an ordinary differential equation for finitely many coefficients, and [[BoussinesqBlowup.Analysis.SolvesTrunc]] says that a curve of polynomials solves it. A seed profile is the envelope a layer starts from:

```lean
-- from BoussinesqBlowup.Analysis.SeedProfiles
structure IsSeedProfile (f : ℝ^2 → ℝ) : Prop where
  smooth : SmoothCompactSupportInBall f
  range : ∀ x, 0 ≤ f x ∧ f x ≤ 1
  eq_one : ∀ x : ℝ^2, ‖x‖ ≤ 1/2 → f x = 1
  even1 : ∀ x : ℝ^2, f (!₂[-(x 0), x 1]) = f x
  even2 : ∀ x : ℝ^2, f (!₂[x 0, -(x 1)]) = f x
```

It is smooth with support in the unit disc, takes values in $[0,1]$, equals one on the disc of radius one half, and is even in each coordinate separately.

A layer oscillates at a large frequency $N$. [[BoussinesqBlowup.Analysis.Pres]] is a presentation of such a function: a number $L$ and amplitudes $g_{l,s}(t,x)$ for $l\le L$ and $s\in\{0,1\}$, standing for

$$
\sum_{l\le L}\ \sum_{s\in\{0,1\}}g_{l,s}(t,x)\,\sin\!\big(NlX(t,x)+s\pi/2\big),
$$

with $X$ the phase. The slot $s=1$ turns the sine into a cosine ([[BoussinesqBlowup.Analysis.slotPhase]]). Presentations add, negate and multiply by functions, and the estimates are stated for the amplitudes, which vary on scales much longer than $1/N$. The planar construction proves an iteration lemma for its layers and takes from the library the calculus such a proof runs on: the chain rule bound $(2K)^{|w|}M$ for a function composed with a linear map ([[BoussinesqBlowup.Analysis.abs_iteratedPartialDeriv_comp_clm_le]]), the scaling rule for derivatives of $U(\lambda y)$ ([[BoussinesqBlowup.Analysis.iteratedPartialDeriv_comp_smul]]), differentiation under a time integral ([[BoussinesqBlowup.Analysis.iteratedPartialDeriv_intervalIntegral]]), and the bookkeeping of band coefficients. The force, iteration, stage and time rate modules use them, in the plane and on the Euler ring.

## Ordinary differential equations and a bootstrap

::: plain
A second toolkit, Kit, collects the facts about ordinary differential equations that the stages need. It has global existence under an a priori bound, smooth dependence, comparison, a Volterra equation with memory, and two principles for pushing a statement along an interval. None of them is deep, and each would be a footnote in a paper.
:::

[[BoussinesqBlowup.Kit.ode_exists_global]] solves $x'=v(t,x)$ on a whole interval $[a,b]$. The field must be Lipschitz in $x$ with constant $K$ and bounded by $L$ on a set $S$, and every solution that starts from $x_0$ must stay, as long as it exists, in a set $S_0$ whose $R$-neighbourhood lies in $S$. The proof starts the Picard iteration at any point of $S_0$ and gets a solution on a step of length $R/(L+1)$, the same length from every starting point, so finitely many glued steps cover $[a,b]$. [[BoussinesqBlowup.Kit.ode_unique_of_eq_left]] gives uniqueness, [[BoussinesqBlowup.Kit.ode_contDiffOn]] smoothness on a closed interval for a smooth field, and [[BoussinesqBlowup.Kit.contDiffOn_of_matching_jets]] glues two smooth pieces whose derivatives all match at the seam. `BoussinesqBlowup.Kit.scalar_comparison` (`BoussinesqBlowup/Original/Kit/ODE.lean`) is the comparison principle: a subsolution and a supersolution of a scalar equation with Lipschitz right side stay ordered if they start ordered. [One stage as an ordinary differential equation](#/chapter/one-stage-as-an-ordinary-differential-equation) uses the existence theorem for its stage equation.

A {{c13.volterra}} lets the right side depend on the whole past. [[BoussinesqBlowup.Kit.volterra_exists_local]] starts from a history $h$ on $[a,t_0]$ and a right side $G(t,x)$ that is bounded by $M$ and Lipschitz with constant $L$ in the supremum of the difference of two pasts. It produces a solution on $[t_0,T]$ inside the ball of radius $r$ about $h(t_0)$ as soon as

$$
M(T-t_0)\le r\qquad\text{and}\qquad L(T-t_0)<1,
$$

the first to keep the solution in the ball and the second to make the Picard map a contraction. The stage laws of [The tower as one system](#/chapter/the-tower-as-one-system) call it, in the plane and on the ring.

Two small principles carry statements along an interval. [[BoussinesqBlowup.Kit.continuity_induction]] is induction over the reals: if a property holds at $a$, if the set of times up to which it has held throughout is closed, and if it always extends a little beyond such a time, then it holds on all of $[a,b]$. The proof of Theorem H in [Climbing the staircase](#/chapter/climbing-the-staircase) runs its bootstrap this way. [[BoussinesqBlowup.Kit.first_root_of_sign_change]] finds the first zero of a continuous function that is positive near the left end and not positive somewhere to the right, and states that the function is positive before it. The base run uses it to find the first time a quantity reaches a level. The rest of the toolkit shows that the Biot and Savart law and other linear operators depend smoothly on a time parameter ([[BoussinesqBlowup.Kit.biotSavart_contDiffOn_Icc]]).

## The same facts elsewhere

::: plain
The other two theorems of the development draw on the same layer. The affine core reuses the planar results through imports. The Euler ring reads some of them and adds a three dimensional potential theory of its own.
:::

[An exactly affine core](#/chapter/an-exactly-affine-core) states its theorem in a vocabulary of its own. It repeats the planar definitions its statement needs, such as the Lipschitz class [[ChainPlanar.InLipschitzClass]], word for word, and proves the basic ones equivalent to their twins in the main tree, as [[ChainPlanar.smoothForce_iff]] does for smooth forces. Its proofs then use the same Lit and Kit results as the blowup proof. [[AffineCore.Assembly.XClassBlowupOfPartsStatement]] obtains its uniqueness clause from the planar uniqueness theorem with buoyancy constant one and `potential_theory_R2` as the potential theory.

The Euler ring of [The ring tower](#/chapter/the-ring-tower) reads the curl inversion, the Biot and Savart law and the Bogovskii proposition of the plane. In three dimensions it needs a Newtonian potential in space, with decay bounds on the potential and its first two derivatives, and a combined Weyl and Liouville statement for its uniqueness clause: a square integrable function that is harmonic against test functions vanishes almost everywhere. These are the fields of [[EulerBlowup.Ring3D.PotentialTheoryR3]], proved by [[EulerBlowup.Ring3D.Lit3.potential_theory_R3]] in a literature layer of the same shape, and [Into three dimensions](#/chapter/into-three-dimensions) describes where they enter.
