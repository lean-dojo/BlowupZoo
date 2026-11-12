---
number: 26
slug: closing-the-iteration
title: Closing the iteration
summary: One full cycle of wave and mean corrections raises every residual order by 1/10 in powers of ε. The finite stages live on one domain with stage-independent derivative losses, and summing their potentials with shrinking cutoffs gives a local field whose residual vanishes to infinite order at the singularity.
phases: [ns-iteration]
---

::: plain
Chapters 23 to 25 built four tools, and each removes one kind of error from the equation. Here they run in a loop. One pass leaves an error smaller by a fixed extra power of the small parameter. That factor is so close to one that thousands of passes are needed before it matters, but the gain never shrinks from pass to pass, and that is enough. At the end the passes are glued together with cutoffs into one smooth field whose error, near the singular point, vanishes faster than any power of the concentration scale $q$.
:::

Chapters 23 to 25 built the individual correction operators. The {{c26.pulseinverse}} removes a supported nonzero {{c26.harmonic}}. The signed amplitude map changes the covariance of the primary waves. The temporal mean inverse removes the part of the mean residual with zero auxiliary average, and the five-equation system clears three integral {{c26.defects}} while keeping two moments exact. Proposition 9.6 says that one pass through the four operations, in that order, improves every residual class by $1/10$ in powers of $\varepsilon=Q^h$, with a margin. Proposition 9.9 sums the stages with the lemma of [Chapter 22](#/chapter/correcting-to-every-order) into one smooth field, the local field of Theorem 3.1 ([[NavierStokes.LocalPaper.local_theorem]]). [Chapter 27](#/chapter/whole-space-and-torus-breakdown) cuts that field off and turns it into the breakdown theorems. The argument is OpenAI's, from Section 9 of the Navier–Stokes paper.

Throughout, $\kappa_s=10^{-5}$, which is [[NavierStokes.ChartScales.kappa]] in Lean. Each radial derivative $D_r$ in chart units can cost a factor $\varepsilon^{-\kappa_s}$ through the auxiliary torus coordinate, and the construction takes only a bounded number of such derivatives per step. So every such loss is a small multiple of $10^{-5}$, far below the margins of order $1/10$ that the proof needs. The classes {{c26.wclass}} (waves), {{c26.mclass}} (means) and {{c26.sclass}} (defects) are those of Section 6.4: a coefficient belongs to the class with exponent $\alpha$ if it and all its amplitude derivatives are bounded by $C\varepsilon^\alpha$ times polynomial factors in $S_*$ and the appropriate edge weights. I estimate normalized chart coefficients. Physical velocity, pressure and residual are recovered by the factors $Q^{-A}$, $Q^{-2A}$ and $Q^{-2A-1/2}$, so the physical residual $\mathcal R(u,p)=\partial_tu+(u\cdot\nabla)u-\Delta u+\nabla p$ has normalized form $\mathcal R_*=Q^{2A+1/2}\mathcal R$. Here $A=1/2+h$ and $0<h<1/100$.

For scale I use the illustrative value $h=1/200$ throughout. At band $\ell=10$ one has $Q=2^{-10}$, so $\varepsilon=Q^h=2^{-0.05}\approx0.966$, and a gain of $1/10$ in powers of $\varepsilon$ is a factor $\varepsilon^{1/10}\approx0.9965$.

## 9.1 Residual estimates for velocities constructed by curls

::: plain
Every new wave is written as the curl of a potential, so it is exactly divergence-free whatever its amplitude does. One wave correction leaves errors from the terms of the linearized equation that the pulse inverse leaves out, and from the products of the new wave with the mean flow and with other waves. The cycle of Section 9.3 pays from this list.
:::

Every wave increment is a curl. For a transverse amplitude $t_m$ in a fixed label with harmonic $m\neq0$, the potential and its curl are

$$
C_m=\frac{i\,n_\Phi\times t_m}{km|n_\Phi|^2},\qquad \operatorname{curl}_*\bigl(C_me^{ikm\Phi}\bigr)=(t_m+r_m)e^{ikm\Phi},
$$

with {{c26.nphi}} the phase normal of (7.4). The curl correction $r_m$ is smaller: $t_m\in W_\alpha$ gives $r_m\in W_{\alpha+1/2-\kappa_s}$ by Lemma 7.7. It comes from the derivatives that fall on the slowly varying amplitude instead of the phase. Each of those misses a factor $k\sim\varepsilon^{-1/2}$, which is where the gain $1/2$ comes from, and a radial one also costs $\kappa_s$. The full amplitude $a_m=t_m+r_m$ is exactly divergence-free, and that is the field which advects in every quadratic term.

::: details Why the potential has this form

If $\operatorname{curl}_*$ acted only on the fast phase, it would multiply by $ikm\,n_\Phi\times$, and $n_\Phi\times(n_\Phi\times t_m)=-|n_\Phi|^2t_m$ for $t_m$ perpendicular to $n_\Phi$. Dividing by $ikm|n_\Phi|^2$ and fixing the sign with the factor $i$ returns exactly $t_m$.

:::

### The principal operator and the remainder

The amplitude equation of Proposition 7.2 inverts the principal operator

$$
L_m(a,\pi)=Q^{1+h}N_{\mathrm{abs}}a+Ka+\varepsilon k^2m^2|n_\Phi|^2a+ikm\,n_\Phi\pi .
\tag{9.1}
$$

It produces $(t_m,\pi_m)$ with $L_m(t_m,\pi_m)=-f_m$ and $n_\Phi\cdot t_m=0$. The four terms are the fast time derivative along the pulse path, the linear stretching and connection matrix $K$ from the background, viscosity evaluated on the phase alone ($\varepsilon k^2=O(1)$, so this term is of the same size as the others), and the pressure gradient falling on the phase. These are exactly the terms of the linearized equation that are of the same order as the source. Everything else carries either a slow derivative or a smaller coefficient, and those go into the remainder (9.2).

::: details The remainder (9.2) and its gains

The linearization of $\mathcal R$ about the base $(b,V,G)$ contains more than $L_m$. The remainder (9.2) collects slow transport $(-\varepsilon\partial_T+bD_r+GD_z)a$, the phase transport defect $ikmE_{ik}a$, base derivatives and cylindrical connections, the gradient of the pressure amplitude, the viscous amplitude derivatives, the mixed phase and amplitude derivatives, and the angular connection of the vector Laplacian. Each term gains a fixed amount over the source order $\alpha$:

| term in (9.2) | gain over $\alpha$ |
|---|---|
| slow transport | $1-\kappa_s$ |
| phase transport defect | $1/2$ |
| base derivatives and connections | $1$ |
| pressure-amplitude gradient | $1/2-\kappa_s$ |
| viscous amplitude derivatives | $1-2\kappa_s$ |
| mixed derivatives and phase divergence | $1/2-\kappa_s$ |
| viscous angular connection | $1/2$ |

The smallest gain in the table is $1/2-\kappa_s$. The potential formula and the chain-rule operators (6.6) cost at most two more factors $\varepsilon^{-\kappa_s}$, and the paper records the common lower bound $\alpha+1/2-3\kappa_s$ at every derivative order.

:::

The resulting estimate is Proposition 9.1. The source $f_m\in W_\alpha$, after cancellation by the pulse inverse and curl, leaves a linear residual in $W_{\alpha+1/2-3\kappa_s}$, and the pressure amplitude lies in $W_{\alpha+1/2}$. The pulse cutoff is applied to the potential and pressure before the curl, which keeps the corrected wave divergence-free: the curl of a cut potential is still a curl. The uncancelled part $(1-\psi)f$ and the cutoff derivative $\psi't$ are supported where the pulse weight $P_v\le e^{-cS_*}$. Since $S_*=\ell^2$ and $Q=2^{-\ell}$, every bound $CQ^{-M}S_*^Pe^{-cS_*}$ is {{c26.flat}} as $q\downarrow0$. Such tails are kept in an additive residual and are never fed to a later pulse inverse. In Lean the linearized wave residual is [[NavierStokes.LinearWaveResidual.linearResidual]], and [[NavierStokes.LinearWaveResidual.linearResidual_mode_split]] separates it harmonic by harmonic.

::: details Why the tails are flat

In base 2, $Q^{-M}e^{-cS_*}=2^{M\ell-c\ell^2/\ln2}$, while $q^N\asymp Q^N=2^{-N\ell}$. The exponent $-c\ell^2/\ln2$ beats $M\ell+N\ell$ for every fixed $M$ and $N$ once $\ell$ is large, and the powers of $S_*=\ell^2$ only add a logarithm. So these tails are smaller than any power of $q$, which is the definition of flat.

:::

### Nonlinear interactions

Lemma 9.2 bounds the quadratic terms. Let $w\in W_\alpha$ be a wave and $v$ a mean field with tangential components in $M_\mu$ and radial component in $M_{\mu+1}$. Then

$$
(w\cdot\nabla_*)v+(v\cdot\nabla_*)w\ \in\ W_{\alpha+\mu-1/2}.
$$

A product of classes $W_\alpha$ and $M_\mu$ would naively sit in $W_{\alpha+\mu}$, since the bounds multiply. The half loss comes from mean transport of the phase: $\nabla\Phi$ costs $k=O(\varepsilon^{-1/2})$. Radial mean transport is cheaper because $v_r$ is one order smaller, and axial transport gains through $D_z$. In the cycle this lemma is applied with $\mu=0.9$, the floor of the accumulated mean correction, so a new wave of order $B$ meets the means at order $B+0.9-1/2=B+0.4$. That is the origin of the $0.4$ that appears repeatedly in Section 9.3. In Lean, [[NavierStokes.LocalizedMeanInteraction.local_mean_advects_wave]] is the localized version of this estimate.

For two curl-generated waves $w\in W_\alpha$, $w'\in W_{\alpha'}$ in the same label, the product $(w\cdot\nabla_*)w'+(w'\cdot\nabla_*)w$ has nonzero harmonics in $W_{\alpha+\alpha'-\kappa_s}$ and zero harmonic in $M_{\alpha+\alpha'-\kappa_s}$. The phase derivative in the transport of $a'e^{ikm'\Phi}$ by $ae^{ikm\Phi}$ produces $ikm'(a\cdot n_\Phi)a'$. Without further structure this would cost $k$. The longitudinal estimate (7.39), which is incompressibility of the complete amplitude, makes $a\cdot n_\Phi$ smaller by exactly that half power. This is where writing waves as curls pays off. If the amplitude were only approximately transverse, this cancellation would fail and every wave-wave product would lose half an order, which would break the closing inequalities below. Two waves with different labels have disjoint closed supports (Lemma 6.1), so their product is zero.

## 9.2 Sources and errors retained during iteration

::: plain
For the loop to run, the error left after each pass must have the shape the tools accept. It splits into a supported part, which the pulse inverse and the mean inverses can act on again, and a flat part, smaller than every power of $q$, which is never corrected and never added up over stages.
:::

Proposition 9.3 states the invariant. For a state $(u^{[j]},p^{[j]})$ built from the base and primary waves by a finite sequence of the operators above, with pressure reconstructed after each update and all products taken with the complete fields, there is a decomposition

$$
\mathcal R(u^{[j]},p^{[j]})=\mathcal G^{[j]}+\mathcal F^{[j]} .
\tag{9.3}
$$

The split is by kind, not by size: a term goes into $\mathcal F$ because it is already flat, so correcting it would gain nothing.

### Supported sources

On the coarsest common auxiliary torus, the nonzero angular harmonics of $\mathcal G^{[j]}_*$ are finite sums

$$
\mathcal G_*^{[j]}-\langle\mathcal G_*^{[j]}\rangle_\theta=\sum_{\gamma\in\Gamma}\sum_{m\in H_j}f^{[j]}_{\gamma,m}e^{ik_\gamma m\Phi_\gamma},\qquad H_j\subset\mathbb Z\setminus\{0\},\ |H_j|<\infty .
\tag{9.4}
$$

The harmonic set $H_j$ depends on the construction but not on the band, because a quadratic term can at most double the current range and every inverse preserves the integer. Each harmonic lives where its wave lives and fades out smoothly at the edges, so it is a legal input for the pulse inverse.

::: details Finiteness, supports and edge weights

The primary waves carry finitely many harmonics, say with $|m|\le M_0$. A product of two harmonics $m$ and $m'$ of one label has harmonic $m+m'$, so each quadratic step at most doubles the range. A stage uses finitely many quadratic steps, so $H_j$ is finite, though it may grow with $j$. The pulse inverse and the curl act harmonic by harmonic and never change $m$, and the mean operations act only on $m=0$.

Each $f^{[j]}_{\gamma,m}$ is smooth on the enlarged domain $E^+_\gamma$, supported in $\Omega_\gamma$, and extends by zero across the slow, transverse and torus-rectangle boundaries. Mean operations can enlarge the auxiliary support of a mean, but they cannot create a nonzero harmonic, and any later nonzero harmonic contains a wave factor that carries the wave's support and envelope. For the stress correction, the source is first corrected by a supported profile with the same weighted radial moment, and the edge weight $\zeta=e^{-a/s^2}$ survives the radial integral by the bound $\int_0^\delta s^{-M}e^{-a/s^2}ds\le C\delta^{3-M}e^{-a/\delta^2}$.

:::

### Flat remainder and exact means

The term $\mathcal F^{[j]}$ collects the base error, pulse cutoff tails and the cutoff remainders of the modified radial integrals. At each fixed stage there are finitely many kinds, and each is {{c26.flat}}:

$$
|\mathcal F^{[j]}|_m\le C_{j,m,N}\,q^N\qquad\text{for every }N .
\tag{9.5}
$$

The bound is uniform over bands, labels and points. The constant depends on $j$, and nothing controls how $C_{j,m,N}$ grows with $j$: each stage may use more derivatives and larger polynomial factors. A sum $\sum_jC_{j,m,N}q^N$ could diverge for every $q$, so I never sum these remainders over $j$.

The mean part is kept as an exact conservative balance. With $W_{ab}=\langle w_aw_b\rangle_\theta$, the radial integral defect $P^{[j]}=\int\langle g_r^{[j]}\rangle_YdR$ and the reconstructed mean pressure $p_m^{[j]}=T_0(g_r^{[j]}-\rho P^{[j]})$,

$$
\langle\mathcal G_*^{[j]}+\mathcal F_*^{[j]}-E_{B,*}\rangle_\theta=\bigl(D_rp_m^{[j]}-g_r^{[j]},\ E_\theta^{[j]},\ E_z^{[j]}\bigr),
\tag{9.6}
$$

where $g_r,E_\theta,E_z$ are the mean balances (8.3) of Chapter 25 evaluated on the current tuple. Identity (9.6) is exact, not an estimate. The choice $p_m=T_0(g_r-\rho P)$ reduces the radial component to $-\rho P$ plus flat terms, and the two tangential residuals are the quantities the mean inverses act on. This is why the whole mean residual is described by the two functions $E_\theta,E_z$ and the three numbers per slow point $(P,J_\theta,J_z)$.

## 9.3 Initialization and a full correction cycle

::: plain
A state at stage $j$ is a list of promises about the error: the wave part has one order, the mean part and the defects a higher one, and both orders rise by one tenth per stage. The proof is an induction. Proposition 9.5 builds a state at stage zero, and Proposition 9.6 shows that one cycle of four corrections turns a state at stage $j$ into a state at the next stage.
:::

### The state

A finite state has normalized velocity and pressure

$$
u_*=(b+\beta,\ V+v,\ G+\gamma)+w,\qquad p_*=p_{B,*}+p_m+p_w,\qquad\langle w\rangle_\theta=\langle p_w\rangle_\theta=0 .
\tag{9.7}
$$

The velocity is the base $(b,V,G)$ plus a mean correction $(\beta,v,\gamma)$ plus the wave part $w$ with zero angular mean, and the pressure splits the same way.

Definition 9.4 calls this a state at stage $j$ when the supported wave residual, the tangential mean residuals and the three defects obey

$$
\mathcal G^{[j]}_{\mathrm{wave}}\in W_{B_j},\qquad E_\theta,E_z\in M_{C_j^*},\qquad (P,J_\theta,J_z)\in S_{C_j^*},
\qquad B_j=\tfrac12+\sigma_j,\quad C_j^*=1+\sigma_j,\quad \sigma_j=\tfrac15+\tfrac{j}{10},
\tag{9.8}
$$

the accumulated corrections obey the floors

$$
w\in W_{1/2},\qquad w-w_0^{\tan}\in W_{0.68},\qquad v,\gamma,p_m\in M_{0.9},\qquad \beta\in M_{1.9},
\tag{9.9}
$$

and the angular-momentum and axial-flux moments are exact:

$$
\int_0^\infty R^2\langle v\rangle_Y\,dR=0,\qquad \int_0^\infty R\langle\gamma\rangle_Y\,dR=0 .
\tag{9.10}
$$

Here $w_0^{\tan}$ is the assembled primary transverse field of (7.35). The {{c26.floors}} (9.9) matter because later increments interact with the total correction, not only with the latest one. They do not move with $j$. The two moments in (9.10) carry the weights $R^2$ and $R$ of the angular-momentum and axial-flux identities of Chapter 25, and keeping them zero is what lets the five-equation system work with compactly supported corrections.

The mean order sits exactly $1/2$ above the wave order, $C_j^*=B_j+1/2$. That offset matches Lemma 9.2 and the covariance computation: a wave of order $B$ produces, through its covariance with the primary waves of order $1/2$, a mean error of order $B+1/2$. The starting value $\sigma_0=1/5$ is what the initialization reaches, and the step $1/10$ is below every margin of the cycle, the smallest being $0.17$. Panel (a) of [Figure 26.1](#/chapter/closing-the-iteration/figure-ch26-exponent-ledger) shows the two staircases {{c26.bj}}, {{c26.cj}} against the three floors. The floors are bounds on accumulated corrections, not on residuals, so the staircases may cross them.

::: details The Lean declarations

In Lean the ledger is arithmetic on reals. [[NavierStokes.ExponentLedger.stageParameter]] is $\sigma_n=1/5+n/10$, [[NavierStokes.ExponentLedger.waveExponent]] is $1/2+\sigma$, [[NavierStokes.ExponentLedger.meanExponent]] is $1+\sigma$, and [[NavierStokes.ExponentLedger.stage_parameter_succ]] records the step of $1/10$. The iteration uses the same numbers through [[NavierStokes.SelectedIterationLedger.sigma]] and [[NavierStokes.SelectedIterationLedger.sigma_succ]]. The state itself is [[NavierStokes.CorrectionState.State]], and the data carried from cycle to cycle is [[NavierStokes.CorrectionStep.CycleParameters]].

:::

![Two staircases of residual orders rising by 1/10 per stage above three dashed floors, and a bar chart of the nine gains in the closing inequalities of Proposition 9.6 at stage zero, all to the right of a vertical line at 1/10.](assets/ch26-exponent-ledger.png "The exponent ledger. (a) The wave order $B_j=1/2+\sigma_j$ and mean order $C_j^*=1+\sigma_j$ of (9.8), with the floors $W_{0.68}$, $M_{0.9}$, $M_{1.9}$ of (9.9). (b) The gains that close Proposition 9.6, computed at $j=0$ with $B=0.7$, $C^*=1.2$, $\kappa_s=10^{-5}$.")

### Initialization (Proposition 9.5)

The start is the corrected background plus the primary waves. Their covariance was chosen in Chapter 24 to cancel the leading stress exactly, so the full means start at $H_0=1-\kappa_s$. One temporal update and one five-equation correction then give a state at stage zero with $B_0=0.7$ and $C_0^*=1.2$, and every floor holds. In Lean the stage-zero state is [[NavierStokes.SelectedInitialization.initialState]], packaged for iteration as [[NavierStokes.SelectedInitialization.initialCycleState]], and [[NavierStokes.SelectedInitialCoherence.initialized]] is "the initialized state of Proposition 9.5, with pressure reconstructed after the last update".

::: details Proof of Proposition 9.5

The primary transverse amplitudes have exponent $1/2$. Their curl correction is in $W_{1-\kappa_s}$, their supported linear residual in $W_{1-3\kappa_s}$ and their self-interaction in $W_{1-\kappa_s}$. The primary covariance of Proposition 7.5 was chosen to cancel the leading auxiliary radial-tangential stress exactly, including derivatives of the slow partition, since the squared partition functions sum to one. What remains in the auxiliary averages (9.11) contains a curl correction or a higher-order stress, so $\langle E_\theta\rangle_Y,\langle E_z\rangle_Y\in M_{1.49}$. The full means are only at $H_0=1-\kappa_s$.

The temporal update (8.20) at order $H_0$ removes the part of $E_\theta,E_z$ with zero auxiliary average. Its increment is in $M_{H_0}$ and every residual change it causes gains at least $1-2\kappa_s$. The five-equation correction (8.25) then removes the defects at order $H_0$. Its non-linear leftovers gain more than $0.8$, so the defects end above $1.8-\kappa_s$. This gives $B_0=0.7$ and $C_0^*=1.2$, the floors (9.9) hold because $1-\kappa_s>0.68$ and $H_0>0.9$, and the first two rows of the correction system enforce (9.10).

So stage zero is reached with room to spare: the wave residual is at least $\min(1-3\kappa_s,1-\kappa_s)=0.99997$, and the stated values $0.7$ and $1.2$ are chosen to start the ledger (9.8), not the best available.

:::

### One cycle (Proposition 9.6)

Fix a state at stage $j$ and abbreviate $B=1/2+\sigma_j$, $C^*=B+1/2=1+\sigma_j$. The cycle applies four corrections in order, reconstructing pressure after each by $P_{\mathrm{new}}=\int\langle g_{r,\mathrm{new}}\rangle_YdR$ and $p_{m,\mathrm{new}}=T_0(g_{r,\mathrm{new}}-\rho P_{\mathrm{new}})$. The claim is $B_{j+1}=B_j+1/10$ and $C^*_{j+1}=C^*_j+1/10$.

The order of the four steps matters, because each step only creates errors of kinds that a later step handles, or errors already high enough. Waves go first, since their covariance feeds the means. The averaged stress goes second because the signed amplitude map produces new waves, and those must come before the mean steps. The temporal inverse and the five-equation system act only on means and produce no nonzero harmonics above the level already required.

### Step 1: cancel the supported harmonics

The pulse inverse is applied to every supported source, and the increment, which is in $W_B$, is added as a curl. By Proposition 9.1 and Lemma 9.2 its new wave errors are at least $0.4$ above $B$. Its covariance with the primary waves is of order $B+1/2=C^*$, which is exactly the current mean order. So step 1 does not improve the means. It only must not make them worse by more than $\kappa_s$.

::: details The errors of step 1

Apply the pulse inverse to every supported source $f_m$ and realize the increment by its potential:

$$
\Delta w_m=\operatorname{curl}_*\Bigl(\frac{i\,n_\Phi\times(\psi t_m)}{km|n_\Phi|^2}e^{ikm\Phi}\Bigr),\qquad \Delta p_{w,m}=\psi\pi_me^{ikm\Phi},\qquad L_m(t_m,\pi_m)=-f_m .
$$

The new nonzero harmonic errors are

| error | order |
|---|---|
| linear | $B+1/2-3\kappa_s$ |
| cross with old exact waves ($\alpha'=1/2$) | $B+1/2-\kappa_s$ |
| self-interaction | $2B-\kappa_s$ |
| cross with total mean correction ($\mu=0.9$) | $B+0.4$ |

The covariance changes are of order $C^*$, and a radial divergence costs {{c26.kappa}}, so $E_\theta,E_z,\Delta g_r,\Delta p_m\in M_{C^*-\kappa_s}$ and the defects sit in $S_{C^*-\kappa_s}$. The weighted moments $\int R^2\langle E_\theta\rangle_Y$ and $\int R\langle E_z\rangle_Y$ gain one more power by the exact identities (8.16), which is (9.12).

:::

### Step 2: correct the averaged stress

The part of $E_\theta,E_z$ that survives the auxiliary average is a radial divergence of a stress. I integrate it radially to find that stress, then change the amplitudes of the primary waves so that their cross covariance with $w_0^{\tan}$ equals it. The increment may have either sign, because it divides by the fixed primary amplitude $\sqrt{2y_\sigma}$. The result is

$$
\langle E_\theta\rangle_Y,\langle E_z\rangle_Y\in M_{C^*+0.17},\qquad E_\theta,E_z\in M_H,\qquad (P,J_\theta,J_z)\in S_H,\qquad H=C^*-2\kappa_s .
\tag{9.14}
$$

The floor $0.68$ in (9.9) is chosen for this step. A weaker bound on the accumulated waves would leave a cross term too large to gain one tenth.

::: details The construction and the errors of step 2

Work in physical variables so that the construction agrees across charts: $F_2=Q^{-2A-1/2}\langle E_\theta\rangle_Y$ and $F_1=Q^{-2A-1/2}\langle E_z\rangle_Y$. For $e\in\{1,2\}$ pick a fixed interior profile $\hat b_e$ with $\int x^e\hat b_e=1$, put $b_e(r,z,t)=q^{-(e+1)/2}\hat b_e(r/\sqrt q)$, and set

$$
M_e=\int_0^\infty r^eF_e\,dr,\qquad \sigma_e(r)=-r^{-e}\int_0^r(r')^e\bigl(F_e(r')-b_e(r')M_e\bigr)dr' .
$$

Since $\int r^e(F_e-b_eM_e)dr=0$, $\sigma_e$ vanishes beyond the annulus, and $(\partial_r+e/r)\sigma_e=-F_e+b_eM_e$. The pair $\Sigma=Q^{2A}(\sigma_2,\sigma_1)$ lies in $M_{C^*-\kappa_s}$. The amplitude-correction operator of (7.35) turns $\Sigma$ into a signed increment $s=t_s+r_s\in W_{B-\kappa_s}$ whose symmetrized cross covariance with $w_0^{\tan}$ is exactly $\Sigma$. It divides by the fixed primary amplitude $\sqrt{2y_\sigma}$, so increments of either sign are allowed.

The new wave errors are $B+1/2-4\kappa_s$ (linear), $B+0.4-\kappa_s$ (means), $B+1/2-2\kappa_s$ (old waves) and $2B-3\kappa_s$ (self). For the mean, write $\mathcal B(a,b)=\langle\langle a\otimes b+b\otimes a\rangle_\theta\rangle_Y$. The covariance change is

$$
\langle\Delta W\rangle_Y=\mathcal B(w_0^{\tan},t_s)+\mathcal B(w-w_0^{\tan},t_s)+\mathcal B(w,r_s)+\langle\langle s\otimes s\rangle_\theta\rangle_Y .
\tag{9.13}
$$

The radial-tangential part of the first term is $\Sigma$, and its divergence cancels $F_e-b_eM_e$. The other three tensors have orders $C^*+0.18-\kappa_s$ (using $w-w_0^{\tan}\in W_{0.68}$), $C^*+1/2-2\kappa_s$ and $C^*+\sigma_j-2\kappa_s$. These are sums of two wave orders. For $\mathcal B(w-w_0^{\tan},t_s)$ the sum is $0.68+(B-\kappa_s)$, and since $B=C^*-1/2$ this is $C^*+0.18-\kappa_s$. For $\mathcal B(w,r_s)$ it is $1/2+(B-\kappa_s+1/2-\kappa_s)=C^*+1/2-2\kappa_s$, using the curl gain of $r_s$. For $s\otimes s$ it is $2(B-\kappa_s)=C^*+\sigma_j-2\kappa_s$, since $2B=1+2\sigma_j$. One more $\kappa_s$ for the divergence, and $0.18-2\kappa_s>0.17$, $\sigma_j-3\kappa_s>0.17$, give (9.14).

With only $w-w_0^{\tan}\in W_{1/2}$, the tensor $\mathcal B(w-w_0^{\tan},t_s)$ would be of order $1/2+B-\kappa_s=C^*-\kappa_s$, below the required $C^*+1/10$. Any floor above $0.6+2\kappa_s$ would give a gain above $1/10$ here, and $0.68$ leaves the margin $0.07$.

:::

### Step 3: remove the nonconstant auxiliary means

What is left of $E_\theta,E_z$ has zero auxiliary average. The temporal inverse of Lemma 8.6 cancels it exactly by inverting the fast auxiliary-time derivative on functions of zero auxiliary mean, which is why the averaged part had to be removed first, in step 2. All leftovers involve a slow derivative, so they gain a full order minus at most $2\kappa_s$, and the full means end in $M_{C^*+0.17}$.

::: details The update and its leftovers

Set $E_a^\circ=E_a-\langle E_a\rangle_Y$. The temporal inverse of Lemma 8.6 prescribes

$$
\Delta v=-c_{i_0}^{-1}N_{i_0}^{-1}E_\theta^\circ,\qquad \gamma_d=-c_{i_0}^{-1}N_{i_0}^{-1}E_z^\circ,
$$

with $\Delta v,\gamma_d\in M_H$ and induced radial increment in $M_{H+1}$. The fast-time part cancels $E^\circ$ exactly. Subtracting the two versions of (8.3), the leftover terms are

| term | slow time | radial flux | axial flux | viscosity |
|---|---|---|---|---|
| order | $H+1$ | $H+1-\kappa_s$ | $H+1$ | $H+1-2\kappa_s$ |

The radial flux contains $b=O(\varepsilon)$ or a radial mean, which is why it gains a full power despite $D_r$. Hence $E_\theta,E_z\in M_{\min(C^*+0.17,\,H+1-2\kappa_s)}=M_{C^*+0.17}$. The axial reconstruction remainder $F_{\mathrm{ax}}$ from Lemma 8.6 is flat and joins $\mathcal F$. [[NavierStokes.ExponentLedger.meanUpdateExponent]] is $H=C-2\kappa$ in Lean.

:::

### Step 4: enforce the compatibility conditions

The defects are still at order $H$. The five-equation correction (8.25) at order $H$ keeps (9.10) through its first two rows and cancels the linear contribution $2V\Delta v/R$ to the three defect changes through the last three. Only products of small increments and terms with a slow derivative, a radial mean or viscosity remain, so the defects improve by almost $0.9$.

::: details The leftovers of step 4

What is left contains slow-time derivatives of the radial increment, radial fluxes with $b$ or a radial mean, axial derivatives, products of $\Delta v$ with means, or radial viscosity:

$$
(P,J_\theta,J_z)\in S_{H+0.9-2\kappa_s}=S_{C^*+0.9-4\kappa_s}.
$$

The $0.9$ in this exponent matches the mean floor: the products of the new increment with the accumulated means $v,\gamma\in M_{0.9}$ gain at least $0.9$, while the leftovers with a slow derivative, a radial mean or viscosity gain about a full order, up to multiples of $\kappa_s$.

:::

### The closing inequalities

The cycle closes with

$$
\begin{aligned}
&\min\{\tfrac12-3\kappa_s,\ \tfrac12-\kappa_s,\ B-\kappa_s,\ 0.4\}\ \ge\ 0.4,\\
&\min\{\tfrac12-4\kappa_s,\ 0.4-\kappa_s,\ \tfrac12-2\kappa_s,\ B-3\kappa_s\}\ \ge\ 0.4-\kappa_s,\\
&H-B=\tfrac12-2\kappa_s>0.1,\qquad \min\{0.17,\ 1-4\kappa_s\}=0.17>0.1,\qquad 0.9-4\kappa_s>0.1 .
\end{aligned}
$$

Each line lists gains over the old order $B$ (for waves) or $C^*$ (for means and defects). The first line lists the four wave errors of step 1, the second the four wave errors of step 2, and the third the wave change caused by the mean update of step 3, the averaged and full means, and the defects. The first line uses $B\ge0.7$. Waves improve by at least $0.4-\kappa_s$, full tangential means by $0.17$, and defects by $0.9-4\kappa_s$, all above $1/10$. The smallest signed increment order is $B-\kappa_s\ge0.69999>0.68$, particular increments start at $B\ge0.7$, and every mean increment is above $0.9$ with radial part above $1.9$. So finite summation keeps (9.9), and the induction closes.

None of the gains depends on $j$ except through $B\ge0.7$ and $\sigma_j\ge1/5$, and those only grow. So the same inequalities hold at every stage, which is what makes a single induction step enough.

### Worked example: stage zero

Take $j=0$: $B=0.7$, $C^*=1.2$, $\kappa_s=10^{-5}$, $H=1.19998$. After steps 1 and 2 the wave errors are all at least $1.09999$, above $B_1=0.8$. The tensor remainders of step 2 are at $1.37999$, $1.69998$ and $1.39998$, so after their divergence $\langle E\rangle_Y\in M_{1.37}$. Step 3 gives $E\in M_{\min(1.37,\,2.19996)}=M_{1.37}$, inside the required class $M_{C_1^*}=M_{1.3}$. Step 4 leaves the defects in $S_{2.09996}$. The binding constraint is the full mean, with margin $1.37-1.3=0.07$ in the exponent. In panel (b) of [Figure 26.1](#/chapter/closing-the-iteration/figure-ch26-exponent-ledger) this is the shortest bar, at $0.17$, and every other gain is at least $0.39999$.

::: details The Lean declarations

In Lean the margins are proved once for every stage. [[NavierStokes.SelectedIterationLedger.gain_le_wave]], [[NavierStokes.SelectedIterationLedger.gain_le_wavePressure]] and [[NavierStokes.SelectedIterationLedger.gain_le_mean]] show that the gain is dominated by the wave, wave pressure and mean update exponents. The iteration itself is [[NavierStokes.SelectedCandidateConstruction.cycle]], which iterates [[NavierStokes.CorrectionStep.CycleState]] from the initialized state.

:::

## 9.4 A common domain and physical derivative estimates

Summing infinitely many stages needs two uniformities. Every finite state must be defined on one fixed neighbourhood of the singular point, or the domains could shrink to nothing. And the per-stage gains must survive physical differentiation with a loss independent of the stage, or the losses could outgrow the gains.

### One threshold (Lemma 9.7)

There is $q_{\mathrm{big}}>0$, independent of the stage and of the derivative order, such that every finite partial sum is defined on $0<q<q_{\mathrm{big}}$. The threshold is fixed once by the pulse estimates, the lower bound on $|n_\Phi|$, the primary covariance and the supports of the mean profiles. After that, every operation in the cycle is linear with fixed coefficients: the propagator of any harmonic is the fundamental propagator times a damping factor of size at most one (7.18), the signed update divides by the original $\sqrt{2y_\sigma}$, and the five-equation system uses a fixed matrix (Lemma 8.7). None of them needs a smaller $q$ for a larger source.

The signed update is where this could have failed: a square root of the current covariance would need the covariance to stay positive, and a larger source would then force a smaller $q$. Dividing by the fixed primary amplitude keeps the operation linear in the source.

::: details Counting derivatives

The derivative count is a finite graph computation. Regard the stage-$j$ construction as a directed acyclic graph whose vertices are intermediate expressions. If vertex $v$ needs $d_{v,w}$ extra derivatives of its input $w$, then

$$
D_{v,a}(m)=\max_{w\to v}D_{w,a}(m+d_{v,w}),\qquad D_{a,a}(m)=m,\quad D_{b,a}(m)=0\ (b\neq a),
$$

bounds how many derivatives of source $a$ control $m$ derivatives at $v$. The graph is finite at each stage, so every count is finite. The counts can grow with $j$. The exponent losses cannot, and that is the content of the next lemma.

:::

::: details The Lean declarations

In Lean the common threshold is [[NavierStokes.SelectedCandidateConstruction.qbig]], defined as `ChartScales.Q (firstBand B N0)` with [[NavierStokes.ChartScales.Q]] $n=2^{-n}$. [[NavierStokes.SelectedCandidateConstruction.firstBand]] is at least 4 by [[NavierStokes.SelectedCandidateConstruction.four_le_firstBand]], so $q_{\mathrm{big}}\le1/16$.

:::

### Increments

The summation lemma multiplies each stage's change by a cutoff, so I write the change as the curl of a potential plus an azimuthal field and a pressure increment. Group the base and initialization as $U_0=(u^{[0]},p^{[0]})$. For $j\ge1$ let $A^w_j$ be the physical wave potentials added in cycle $j$, $\Psi_j$ the azimuthal potential coefficient and $b_j$ the direct azimuthal velocity. Then

$$
A_j=A_j^w+\Psi_je_\theta,\qquad \mathbf B_j=b_je_\theta,\qquad \Delta u_j=\operatorname{curl}A_j+\mathbf B_j=u^{[j]}-u^{[j-1]},
\qquad (u^{[J]},p^{[J]})=U_0+\sum_{j=1}^J(\Delta u_j,p_j),
\tag{9.15}
$$

with $Z_j=(A_j,\mathbf B_j,p_j)$. The pressure increment is explicit because $T_0$ is linear:

$$
Q^{2A}p_j=p_w^{[j]}-p_w^{[j-1]}+T_0\bigl(g_r^{[j]}-g_r^{[j-1]}-\rho(P^{[j]}-P^{[j-1]})\bigr).
\tag{9.16}
$$

The azimuthal field $\mathbf B_j=b_je_\theta$ needs no potential. The meridional part of the mean correction and all waves go through a potential, because a cutoff of a meridional field would break incompressibility.

### Physical derivative losses (Lemma 9.8)

For every Cartesian space-time order $m$,

$$
|Z_j|_m+|\Delta u_j|_m\le C_{j,m}\,q^{g_j-\ell_m}(1+|\log q|)^{P_{j,m}},\qquad g_j=\frac{hj}{10}\to\infty,
\tag{9.17}
$$

$$
|\mathcal R(u^{[j]},p^{[j]})|_m\le C_{j,m}\,q^{h\sigma_j-K_m}(1+|\log q|)^{P_{j,m}}+E_{j,m},\qquad E_{j,m}\le C_{j,m,N}q^N,
\tag{9.18}
$$

with {{c26.ellm}} and {{c26.km}} independent of $j$. The exponents are the chart exponents converted to powers of $q$. On the supports $q\asymp Q$, so $\varepsilon^\alpha=Q^{h\alpha}\asymp q^{h\alpha}$. The increment of cycle $j$ gains $j/10$ in powers of $\varepsilon$ over the initialization, which is $g_j=hj/10$ in powers of $q$. The residual of the $j$-th state has order $\sigma_j$ above the base scale, which gives $h\sigma_j$. The logarithmic factors are the powers of $S_*=\ell^2$ with $\ell\asymp|\log_2q|$.

::: details Where the losses come from

On the perturbation supports $r\asymp\sqrt Q$ and $q\asymp Q$. The graph operators (6.6) lose, per derivative,

$$
\text{radial }1/2+h\kappa_s,\qquad \text{axial }D=1/2-h,\qquad \text{time }1+h,\qquad \text{frame }1/2
\tag{9.19}
$$

powers of $Q$. The phase is more expensive: $|\nabla_x^a\partial_t^b\Phi_\gamma|\le C_{a,b}Q^{-a/2-b(1+h)}S_*^{P}$, and since $k\le2Q^{-h/2}$ each time derivative of $e^{ikm\Phi}$ costs at most $s_t=1+3h/2$. Space derivatives cost less. The physical prefactors $Q^{-A}$, $Q^{-2A}$, $Q^{1/2-A}$ are all at most $Q^{-2A}$, and one more derivative recovers a velocity from a potential. A common choice is

$$
\ell_m=2A+(m+1)\bigl(1+\tfrac{3h}{2}\bigr).
$$

It adds the worst prefactor $2A$ and $m+1$ copies of the worst derivative cost, one of them for the curl that turns a potential into a velocity. With $h=1/200$, $s_t=1.0075$.

:::

::: details The Lean declarations

Lean does not fix this common value. It keeps one stage-independent loss per component: [[NavierStokes.PhysicalStageBounds.potentialLoss]], [[NavierStokes.PhysicalStageBounds.directLoss]] and [[NavierStokes.PhysicalStageBounds.pressureLoss]], each the larger of a wave loss and a mean loss at jet order $m$. The gain $g_j$ is [[NavierStokes.SelectedIterationLedger.gain]]. The bound (9.17) is the `raw_bound` field of [[NavierStokes.MixedCandidateAssembly.StageEstimates]]: for $j\ge1$ the $m$-th Fréchet derivatives of the potential, direct and pressure increments of stage $j$ are at most $C\cdot q^{g_j-\ell_m}(1+|\log q|)^P$ on a common sublevel set. [[NavierStokes.GluedStageEstimates.gluedStageEstimates]] proves these bounds for the constructed stages, with no derivative estimate among its premises.

:::

For a sense of scale, take $h=1/200$, so $A=0.505$. Then $\ell_0=1.01+1.0075=2.0175$, and $g_j>\ell_0$ needs $j>10\ell_0/h=4035$. So the bound (9.17) at $m=0$ says nothing useful for the first four thousand increments. Each extra derivative postpones the useful range by about $2015$ stages, and for every fixed $m$ the range still begins at a finite stage. That is all the summation needs, since it asks for each fixed $m$ separately and uses only the tail.

## 9.5 Realization of the local field

::: plain
The summation lemma of Chapter 22 multiplies the change made at stage $j$ by a cutoff that is switched on only very close to the singular point, closer for larger $j$, and adds everything up. The result is one smooth, divergence-free local field with the properties of Theorem 3.1.
:::

Proposition 9.9 applies the summation lemma, Lemma 5.4, with $F(u,p)=\mathcal R(u,p)$, $q_*=q_{\mathrm{big}}$ and $\rho_j=h\sigma_j\to\infty$. The conclusion is a pair $(u_{\mathrm{loc}},p_{\mathrm{loc}})$ with $\operatorname{div}u_{\mathrm{loc}}=0$ and every property of Theorem 3.1. The same lemma summed the expansion in powers of $q^{2h}$ in Chapter 22. Here it sums the correction stages instead, in the manner of Borel's lemma: a sequence of terms, each smaller at the origin than the last, is summed with cutoffs at shrinking scales so that near the origin each partial sum is exact up to its own order.

### Step 1: the summation hypotheses

Lemma 5.4 asks for a starting field, divergence-free increments on a common domain, stage bounds and residual bounds. Lemma 9.7 gives the common domain, Lemma 9.8 gives (5.30) with $g_j=hj/10$, and (9.18) is the residual hypothesis (5.33).

::: details Checking the hypotheses

$U_0$ is the slow base and the finite initialization block, cut once inside $q<q_{\mathrm{big}}$ if needed, with the cutoff equal to one near $q=0$. For $j\ge1$ the representatives are the $Z_j$ of (9.15). The mean potential gives $\operatorname{curl}(\Psi_je_\theta)=(-\partial_z\Psi_j,0,(\partial_r+r^{-1})\Psi_j)$, and since $\partial_\theta b_j=0$, multiplying $\mathbf B_j$ by a function of $q(z,t)$ keeps it divergence-free. All representatives vanish near the axis at each $t<1$. Outside a fixed $X$-interval containing all slow and annular supports, every finite state equals the exact heat exterior with its centrifugal pressure, and its residual is zero.

:::

### Step 2: the summed fields

Lemma 5.4 chooses integer scales {{c26.aj}} and defines

$$
A=A_0+\sum_{j\ge1}\chi(a_jq)A_j,\qquad \mathcal Be_\theta=\mathcal B_0e_\theta+\sum_{j\ge1}\chi(a_jq)\mathbf B_j,\qquad p_{\mathrm{loc}}=p_0+\sum_{j\ge1}\chi(a_jq)p_j,
\tag{9.21}
$$

with $u_{\mathrm{loc}}=\operatorname{curl}A+\mathcal Be_\theta$. The sum is {{c26.locfinite}} for $q>0$. It satisfies

$$
\forall m,N:\qquad |\mathcal R(u_{\mathrm{loc}},p_{\mathrm{loc}})|_m=O(q^N)\qquad (q\downarrow0).
\tag{9.20}
$$

The cutoff $\chi(a_jq)$ is one for $q\le1/(2a_j)$ and zero for $q\ge1/a_j$. Because the cutoff is applied to the potential $A_j$ and not to the velocity, $u_{\mathrm{loc}}=\operatorname{curl}A+\mathcal Be_\theta$ is divergence-free exactly, with no correction needed. The proof of (9.20) does not sum the flat remainders $E_{j,m}$. On the window $1/(2a_{J+1})<q\le1/(2a_J)$ the summed field differs from the $J$-th partial sum only by the tail $\sum_{j>J}\chi(a_jq)Z_j$, and the residual there is bounded by the $J$-th stage bound plus a tail that the choice of $a_j$ makes small.

::: details Why the summed residual is flat

On this window every cutoff with $j\le J$ equals one, since $q\le1/(2a_J)\le1/(2a_j)$, so those increments are present in full and the field agrees with $(u^{[J]},p^{[J]})$ plus the tail. The terms of the tail with $a_jq\ge1$ vanish, and the ones that remain have $q<1/a_j$, where (9.17) and the scale rule make them summable, of size about $2^{-j}$ times the reserved power $q^{g_j/2}$. The residual of $(u^{[J]},p^{[J]})$ is bounded by (9.18) at stage $J$, and the flat term $E_{J,m}$ enters for this one $J$ only. Since $J\to\infty$ as $q\downarrow0$, for any given $N$ the exponent $h\sigma_J-K_m$ eventually exceeds $N$.

:::

[[NavierStokes.SmoothCutoffs.cutoff]] is the function $\chi$, equal to one on $[0,1/2]$ and zero on $[1,\infty)$. [Figure 26.2](#/chapter/closing-the-iteration/figure-ch26-nested-domains) shows the transition bands of $\chi(a_jq)$ in the $(z,\tau)$ plane. They shrink to the singular point $(z,\tau)=(0,0)$, and inside all of them every increment is switched on. The real scales of Lemma 5.4 are far larger, so the bands used in the proof are invisibly thin.

![Nested parabolic regions in the z tau plane, bounded by level sets of q, shrinking toward the origin as j grows, and beside it the smooth cutoff chi as a function of a_j q with its transition band shaded.](assets/ch26-nested-domains.png "Where the summation cutoffs act. (a) Level sets of $q$ in the $(z,\tau)$ plane, from (3.2) in the form $\tau=c-z^2c^{2h}$ with $h=1/200$, starting from the common threshold $q_{\mathrm{big}}=1/16$ with schematic scales $a_j=2^j/q_{\mathrm{big}}$. The coloured band $j$ is where $\chi(a_jq)$ switches from one to zero. (b) The cutoff $\chi$, one on $[0,1/2]$ and zero on $[1,\infty)$.")

### Worked example: how large the scales are

The scale rule of (5.37) asks for $a_{J}\ge2a_{J-1}$ and $C_Jq^{g_J/2}\le2^{-J}$ for $q\le1/a_J$. In the logarithmic variable $L=\log_2(1/q)$ this reads

$$
\log_2a_J=\max\Bigl(\log_2a_{J-1}+1,\ \frac{2(\log_2C_J+J)}{g_J}\Bigr).
$$

The first entry keeps the scales doubling, so the windows do not overlap. The second is the condition $C_Jq^{g_J/2}\le2^{-J}$ solved for $L$. The exponent $g_J/2$ keeps half of the gain in reserve, which the summation lemma uses to control derivatives of the tail.

Take $h=1/200$ and the model constants $C_J=J!$. For $J=1$, $g_1=1/2000$ and the second entry is $2(0+1)\cdot2000=4000$, so $a_1=2^{4000}$. In this model the second entry wins for every $J\le5766$. From $J=5767$ on the doubling bound is the larger one and each window has width exactly one unit of $L$. [Figure 26.3](#/chapter/closing-the-iteration/figure-ch26-flat-envelope) plots the resulting residual bound in the coordinates $(L,\log_2|\mathcal R|)$. Each stage bound $C_Jq^{h\sigma_J}$ is a straight line of slope $-h\sigma_J$, and the envelope of the summed field follows the $J$-th line on the $J$-th window. Since $h\sigma_J\to\infty$, it eventually lies below every line $q^N$: it crosses $q^1$ near $L\approx45.6$ thousand and $q^4$ near $56.6$ thousand.

![In log log coordinates, straight stage bounds of increasing slope, reference lines q to the powers 1, 2 and 4, and the residual envelope of the summed field bending below all of them.](assets/ch26-flat-envelope.png "Summation turns finite orders into flatness. The horizontal axis is $\log_2(1/q)$, the vertical axis $\log_2$ of the residual bound, both in thousands. The orange line is the stage-$J$ bound $C_Jq^{h\sigma_J}$ and the blue curve is the envelope of the summed field, which on each window follows the current stage. The shaded strip at the right is the window of the last stage. Model constants $C_J=J!$, $h=1/200$. The frame shown is $J=20000$.")

![Animation of the residual envelope as J increases from 1 to 20000, with the active window shaded and the stage line rotating to steeper slopes.](assets/ch26-flat-envelope.gif "Animation of Figure 26.3. The stage $J$ runs from $1$ to $20000$ on a logarithmic schedule. The light blue vertical line marks where the window of stage $J$ begins, the window on which the summed field agrees with the $J$-th partial sum up to the tail. Most windows are narrower than a pixel.")

::: details The Lean declarations

In Lean the choice of scales is [[NavierStokes.DiagonalScale.exists_diagonal_scales]], built on the doubling rule [[NavierStokes.DiagonalScale.doublingEnvelope]]. The per-stage inputs are the fields of [[NavierStokes.MixedCandidateAssembly.StageEstimates]], which share one gain function and carry separate losses and constants per component. [[NavierStokes.GermCandidateAssembly.exists_candidate_witness_of_finite_stages]] takes the stage estimates, supports, endpoint data and axis germs and returns a schedule, one-sided extensions of the sums and a force for which the activated periodic fields form a [[NavierStokes.CandidateConsequences.PeriodicCandidate]]. [[NavierStokes.SelectedCandidateAssembly.witness]] applies it to the concrete stages and builds [[NavierStokes.SelectedCandidateAssembly.Witness]] from its fields, and [[NavierStokes.SelectedCandidateAssembly.selected_witness]] fixes the budget and threshold.

:::

### Step 3: one-sided regularity away from the singular point

Away from the singular point $q$ stays bounded below, so only finitely many terms of either cutoff sum are present, and each of them is smooth up to the terminal time. So the local field and all its derivatives have limits at the terminal time everywhere except at the singular point. This is Theorem 3.1(ii).

::: details Proof of Theorem 3.1(ii)

On a neighborhood of $c\le q\le c'$ with $0<c<c'<q_*$, only finitely many terms of both cutoff sequences, the expansion in $q^{2h}$ of Chapter 22 and the correction stages, are nonzero, because both scale sequences tend to infinity. On a compact set there are also finitely many bands and labels. The base profiles are bounded with all derivatives on $-1\le\eta\le1$, the geometry fixes its labels and rounded frequencies from the closed range $\tau\ge0$, and the pulse inverse is a linear ODE along paths with slow variables fixed. So every derivative of the finite sum is bounded up to $\tau=0$. One more time derivative and the fundamental theorem of calculus give uniform one-sided limits, compatible between orders.

:::

### Step 4: the exterior and the flat residual

Beyond the annulus every correction vanishes, and the field is exactly the heat swirl of the exterior with its centrifugal pressure, so the residual there is zero. With (9.20) inside, this is Theorem 3.1(iii).

::: details Proof of Theorem 3.1(iii)

Beyond $X_b$ all annular potentials, means and pressures vanish. The zero axial moments of every coefficient make their Stokes streamfunctions vanish too. So for a fixed $X_{\mathrm{ext}}$, $A=0$ and $\mathcal B=K$, where

$$
H_{\mathrm{ext}}(s)=2^Ac_\infty H(4s),\qquad K(r,\tau)=r^{-1-2h}H_{\mathrm{ext}}(\tau/r^2),\qquad \sup_{s\ge0}|H_{\mathrm{ext}}^{(m)}(s)|\le2^Ac_\infty4^m(h)_m(1+h)_m .
$$

Here $(b)_m$ is the rising factorial, and the bound comes from the integral formula (A.34) because $(1+Zv)^{-h-m}\le1$. $K$ solves the radial heat equation, its centrifugal pressure $-\int_r^\infty K(\rho,\tau)^2d\rho/\rho$ balances it, and the residual is zero there.

:::

### Step 5: the inner growth

Fix $X_{\mathrm{in}}\in(0,X_a)$ where $e_0=E_0(X_{\mathrm{in}},0)>0$. No annular correction reaches this point. At $z=0$ one has $\eta=0$ and $q=\tau$, and the expansion gives

$$
u_{\theta,\mathrm{loc}}\bigl(\sqrt{2X_{\mathrm{in}}\tau},0,0,1-\tau\bigr)=\tau^{-A}\bigl(e_0+O(\tau^{2h})\bigr).
$$

This is Theorem 3.1(iv). The ray $r=\sqrt{2X_{\mathrm{in}}\tau}$ is a circle whose radius shrinks like the square root of the time left, the parabolic rate. Along it the swirl is $\tau^{-A}$ times a quantity tending to $e_0>0$, and since $A=1/2+h>1/2$, the velocity is unbounded as $\tau\downarrow0$.

::: details The Lean statement of Theorem 3.1

In Lean, Theorem 3.1 is [[NavierStokes.LocalPaper.local_theorem]], an existential over $h$, $q_*$, $X_a$, $X_{\mathrm{ext}}$, a heat normalization and fields $A,D,u,p$ satisfying [[NavierStokes.LocalPaper.Properties]]. Its proof takes the schedule from [[NavierStokes.LocalResidualFlatness.selected_schedule]] and applies [[NavierStokes.LocalPaper.properties_of_schedule]]. The fields of `Properties` follow the paper: `exponent_small` ($0<h<1/100$), the decomposition $u=\operatorname{curl}A+D$, `divergence_free`, one-sided `AwayExtensions` for the potential, direct field and pressure, `residual_flatness` ($\|\partial^mR\|\le Cq^r$ for $q<\delta$ and $X$ bounded), `exterior` ($A=0$, $D$ the heat velocity, $p$ its pressure, residual zero) and `angular_growth`, $|\tau^Au(1-\tau,\mathrm{ray}\,X_{\mathrm{in}}\,\tau)_1-e_0|\le C\tau^{2h}$. The exponent is chosen, not written as a number. [[NavierStokes.LocalAngularGrowth.selected_exponent_small]] shows that the selected $h$ satisfies $0<h<1/100$. The Lean smoothness field holds on all of $t<1$.

:::
