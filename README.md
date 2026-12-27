# Macroscopic Feynman Cycles with Canceling Windings in a Compressible Two-Dimensional Boson Model

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Module inventory](docs/Modules.md) ·
[Verification](docs/Verification.md)

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization constructs a
finite-range, single-component two-dimensional lattice boson model with a single
charged orbital per site (occupancy $`0 \le n_x \le 21`$) and proves **forty-three
theorems** in the **same unconditioned grand canonical thermal trace**
$`Z_L(\beta, \mu) = \mathrm{Tr}(e^{-\beta K_L(\mu)})`$ at unit hopping ($J = 1$),
chemical potential $\mu \in (1/2, 2/3)$ (with representative point $\mu = 3/5$),
and cubic cooling $`\beta = L_{\mathrm{phys}}^3`$. No direct pairwise exchange
term and no auxiliary charged species are added: every single spin flip moves
exactly one physical boson across one bond while flipping the four-spin bond
parity, so the total winding of every admissible closed history vanishes identically, yet
a different physical boson from a multiply occupied orbital can execute the
return hop, producing full Poisson–Dirichlet $`\mathrm{PD}(1)`$ macroscopic
Feynman exchange cycles together with macroscopic oppositely winding cycles
that cancel pathwise.

## Microscopic model

Let $`L_{\mathrm{phys}} = L + 5 \ge 5`$ ($`L \in \mathbb{N}`$), covering all odd
and even integer periods, with periodic square torus
$`\Lambda_L = (\mathbb{Z} / L_{\mathrm{phys}} \mathbb{Z})^2`$ of area
$`V = L_{\mathrm{phys}}^2`$ and inverse temperature $`\beta = L_{\mathrm{phys}}^3`$.
Each site $`x \in \Lambda_L`$ carries:

* one charged bosonic orbital with occupation $`n_x \in \lbrace 0, 1, \dots, 21 \rbrace`$,
* classical diagonal neutral fields $`A_x, B_x \in \lbrace 0, 1, 2, 3 \rbrace`$
  and $`C_{0, x}, C_{1, x}, C_{2, x} \in \lbrace -1, 0, 1 \rbrace`$, and
* four two-state spins $`\eta_{(e, c)} \in \lbrace \pm 1 \rbrace`$ ($`c \in \mathrm{Fin}\, 4`$)
  on each of the two positively oriented outgoing edges $e = (x, a)$
  ($`a \in \lbrace \mathrm{east}, \mathrm{north} \rbrace`$).

The finite configuration space `State L` has cardinality
$`d_{\mathrm{cell}}^V`$ with $`d_{\mathrm{cell}} = 4^2 \cdot 3^3 \cdot 22 \cdot 2^8 = 2{,}433{,}024`$.
For each directed bond $e = (x, a)$, define the bond parity
$`g_e(\eta) \in \lbrace 0, 1 \rbrace`$ (equal to $1$ when $`\prod_{c=0}^3 \eta_{(e,c)} = +1`$
and $0$ otherwise), the lattice divergence
$`(\partial g)_x = \sum_{a} [g_{(x, a)} - g_{(x - \hat{a}, a)}]`$, the local
conserved charge $`q_x = n_x + (\partial g)_x - 4`$, and total particle number
$`N = \sum_x n_x = 4 V + \sum_x q_x`$. With forward differences $`D_1, D_2`$,
define the neutral residue, target filling, mismatch, and defect penalty:

$$
R_x = A_x - B_x - (D_1^2 C_0 + D_1 D_2 C_1 + D_2^2 C_2)_x,
\qquad
f_x = A_x + B_x + A_x B_x,
$$

$$
\mathcal{W}(s) = \sum_{x \in \Lambda_L} \bigl(\lvert D_2 A_x \rvert + \lvert D_1 B_x \rvert + R_x^2 + \lvert q_x - f_x \rvert\bigr),
\qquad
B_\mu(s) = \sum_{x \in \Lambda_L} A_x B_x + 64\,\mathcal{W}(s) - \mu N(s).
$$

The grand canonical Hamiltonian `K L r` (at chemical potential $r = \mu$) has
diagonal $`B_\mu(s) - \sum_{e, c} \eta_{(e, c)} \eta_{(e + \hat{a}_e, c)}`$ and
off-diagonal matrix element $-1$ whenever a single bit flip $b = (e, c)$
changes $`n_x`$ by $`-\mathrm{inc}(x, e)(1 - 2 g_e(\eta))`$ within the cutoff
$`0 \le n_x \le 21`$ (the relation `Hop s t b`). Every single hop conserves
$`q_x`$ at every site and total particle number $N$, while changing $`g_e`$ by
$`1 - 2 g_e`$ ([`Cycles.one_move`](Challenge.lean#L450)). In every zero-penalty
sector ($`\mathcal{W} = 0`$), $`0 \le f_x \le 15`$ and $`\lvert (\partial g)_x \rvert \le 2`$
guarantee $`2 \le n_x \le 21`$ for all spin words, so no hop is blocked by the
orbital cutoff and the Hamiltonian splits into $`B_\mu`$ plus $`8 L_{\mathrm{phys}}`$
independent critical periodic transverse-field Ising chains of length
$`L_{\mathrm{phys}}`$. Every defective sector ($`\mathcal{W} > 0`$) and the vacuum
($N = 0$) remain in the full trace $`Z_L(t, \mu) = \mathrm{Tr}(e^{-t K_L(\mu)})`$.

## Summary of proved results

The joint theorem [`Cycles.coexistence`](Challenge.lean#L854) combines all four
phenomena along either coordinate axis $`a \in \lbrace \mathrm{false}, \mathrm{true} \rbrace`$
at $\mu = 3/5$, and the accompanying forty-two theorems cover the entire open
interval $\mu \in (1/2, 2/3)$, the explicit path-space probability measure,
the positive Matsubara integral identity, and all fixed-order bare reduced
density matrices:

**1. Compressible thermodynamics, charge selection, and absence of bare condensation.**
Throughout $\mu \in (1/2, 2/3)$ at $`\beta = L_{\mathrm{phys}}^3`$, the
full-trace pressure $`p_L(\mu) = (\beta V)^{-1} \log Z_L(\beta, \mu)`$ converges to

$$
p(\mu) = \frac{32}{\pi} + 4\mu + \frac{\mu^2}{1 - \mu},
\qquad
\rho(\mu) = p'(\mu) = 3 + \frac{1}{(1 - \mu)^2},
\qquad
\kappa(\mu) = p''(\mu) = \frac{2}{(1 - \mu)^3} > 0,
$$

giving $\rho(3/5) = 37/4$ and $\kappa(3/5) = 125/4$ (both as exact derivatives
of $p$ and as two-sided centered difference limits;
[`Cycles.absolute_pressure`](Challenge.lean#L655),
[`Cycles.pressure_at_mu`](Challenge.lean#L663),
[`Cycles.compressibility`](Challenge.lean#L982)). The empirical particle density
on the physical path measure converges in mean absolute deviation:
$`\mathbb{E}\lvert N/V - \rho(\mu) \rvert \to 0`$
([`Cycles.number_law`](Challenge.lean#L994)). For every finite box, temperature,
and chemical potential, any two local operators $O, P$ changing total particle
number by $\pm k$ ($k \ne 0$) and modifying occupations and outgoing spins only
on supports $D, E$ whose one-step positive halos are disjoint satisfy
$`\langle O P \rangle_{L, t, \mu} = 0`$ identically
([`Cycles.local_selection`](Challenge.lean#L552)). For every fixed integer
$`q \in \mathbb{N}`$, the bare $q$-body reduced density matrix
$`R_{I, J} = \langle b_I^\dagger b_J \rangle`$ vanishes whenever the site
multisets of $`I, J : \mathrm{Fin}\, q \to \Lambda_L`$ differ
([`Cycles.bare_blocks`](Challenge.lean#L953)), every normalized $q$-body mode
satisfies $`\lvert \sum_{I, J} \overline{u_I} R_{I, J} u_J \rvert \le q!\, 21^q`$
(and $\le 21$ for one-body modes;
[`Cycles.mode_bound`](Challenge.lean#L561),
[`Cycles.bare_modes`](Challenge.lean#L961)), and the per-area occupation of any
sequence of normalized $q$-body wavefunctions vanishes as $L \to \infty$
([`Cycles.no_condensate`](Challenge.lean#L970)).

**2. Vanishing static helicity modulus, vanishing Drude weight, and linear infrared optical response.**
Attaching arbitrary static Peierls phases $`\phi_e \in \mathbb{R}`$ on bonds
yields a diagonal gauge transform of $`K_L(\mu)`$, so the twisted partition
function is identically field-independent, $`Z_L(t, \mu; \phi) = Z_L(t, \mu)`$,
and the static helicity modulus vanishes on both axes at every finite box and
temperature: $`\Upsilon_{L, a}(t, \mu) = 0`$
([`Cycles.gauge_trace`](Challenge.lean#L527),
[`Cycles.static_zero`](Challenge.lean#L534)). Differentiating the uniform
per-link Peierls source defines the physical current $`j_a = \mathrm{i}[K, \Pi_a]`$
and diamagnetic contact $`T_a = [\Pi_a, [K, \Pi_a]]`$
([`Cycles.sources`](Challenge.lean#L542)). In every real orthonormal energy
eigenbasis, the finite-volume Matsubara kernel $`F_{L, a}(t, \mu; \nu)`$ is
basis-independent, nonnegative, and agrees with the positive Lehmann sum
([`Cycles.probe_entries`](Challenge.lean#L768),
[`Cycles.kubo_formula`](Challenge.lean#L782)) as well as the imaginary-time
current-current plus contact integral at every positive Matsubara frequency
$\nu t = 2 \pi n$ ($`n \in \mathbb{N}`$;
[`Cycles.matsubara`](Challenge.lean#L940)). Fixing $\nu > 0$ first and taking
$L \to \infty$ at $`\beta = L_{\mathrm{phys}}^3`$, $`F_{L, a}(\beta, \mu; \nu)`$
converges to a limit $F(\nu)$ independent of axis $a$ and $\mu \in (1/2, 2/3)$
([`Cycles.optical_limit`](Challenge.lean#L794)) satisfying

$$
D_a = \lim_{\nu \downarrow 0} F_a(\nu) = 0,
\qquad
0 < c \le \frac{F_a(\nu)}{\nu} \le C < \infty \quad (0 < \nu \le 1),
$$

and $`c \le \liminf_{\nu \downarrow 0} F_a(\nu)/\nu \le \limsup_{\nu \downarrow 0} F_a(\nu)/\nu \le C`$
([`Cycles.bm34`](Challenge.lean#L809)).

**3. Physical named-particle path measure and Poisson–Dirichlet $`\mathrm{PD}(1)`$ exchange cycles.**
Expanding $`e^{-t K_L(\mu)}`$ via a uniformized positive series (shift $S = 8V$,
diagonal holding tickets, and named single-boson hops weighted by $`n_x^{-1}`$
with closed within-orbital seam permutations $`\pi \in S_N`$) defines a genuine
probability measure $`\mathbb{P}_{L, t, \mu}`$ (`Path.law L t r`) on the full
countable space of closed named histories (including defective sectors and the
vacuum $N = 0$), whose Lebesgue integrals match the exact positive series
averages for all polynomially displacement-bounded observables
([`Cycles.names`](Challenge.lean#L574),
[`Cycles.positive_paths`](Challenge.lean#L593),
[`Cycles.history_measure`](Challenge.lean#L897)). Under cubic cooling
$`\beta = L_{\mathrm{phys}}^3`$ for all $\mu \in (1/2, 2/3)$, the seam
distribution mixes to uniform on $`S_N`$ faster than any inverse power of
$`L_{\mathrm{phys}}`$ while retaining the exact particle-number law
([`Cycles.seam_mixing`](Challenge.lean#L707)). Consequently, the expected
fraction of particles in cycles of length at least $u N$ converges to $1 - u$
for every $u \in [0, 1]$ ([`Cycles.thermal_fraction`](Challenge.lean#L673),
[`Cycles.quarter`](Challenge.lean#L683)), and the pushforward law of the
descending ranked cycle-length fractions converges weakly in the $`\ell^1`$
topology to the Poisson–Dirichlet distribution $`\mathrm{PD}(1)`$
([`Cycles.thermal_ranks`](Challenge.lean#L693),
[`Cycles.pd_convergence`](Challenge.lean#L913)).

**4. Pathwise-canceling macroscopic cycle windings and simultaneous opposite-winding events.**
For every admissible closed history, every cycle $C$ of $\pi$ has an integer
winding number $`W_C \in \mathbb{Z}`$ along axis $a$, and the sum over all cycles
vanishes identically: $`\sum_C W_C = 0`$
([`Cycles.winding_path`](Challenge.lean#L609)). Writing $`I_L(u)`$ for the
expected sum of $`W_C^2`$ over cycles of length $\ge \max(1, \lceil u N \rceil)$
and $`J_L(u, v)`$ for the expected sum of $`W_C W_D`$ over **ordered** pairs of
distinct cycles with lengths $\ge \max(1, \lceil u N \rceil)$ and
$\ge \max(1, \lceil v N \rceil)$, both series are summable at all $t \ge 0$ and
obey $`I_L(0) + J_L(0, 0) = 0`$ identically
([`Cycles.winding_trace`](Challenge.lean#L621)). Under cubic cooling
$`\beta = L_{\mathrm{phys}}^3`$ for every $\mu \in (1/2, 2/3)$ and either axis
$a$, there exists a uniformly bounded positive sequence
$`d_L \in [1 / 4{,}000{,}000,\; 40]`$ (eventually) such that for all $x, y \ge 0$,

$$
\frac{I_L(x)}{\beta} - d_L\,\frac{\max(0, 1 - x)^2}{2} \to 0,
\qquad
\frac{J_L(x, y)}{\beta} + d_L\,\frac{\max(0, 1 - x - y)^2}{2} \to 0
$$

([`Cycles.winding_scale`](Challenge.lean#L724)). In particular,
$`\liminf_{L \to \infty} I_L(x) / \beta > 0`$ for every $0 \le x < 1$
([`Cycles.winding_growth`](Challenge.lean#L737)), the eventual denominator
$`I_L(0)`$ is strictly positive, and

$$
\lim_{L \to \infty} \frac{-J_L(x, y)}{I_L(0)} = \max(0, 1 - x - y)^2
\qquad \Bigl(\text{equal to } \frac{1}{4} \text{ at } x = y = \frac{1}{4}\Bigr)
$$

([`Cycles.winding_ratio`](Challenge.lean#L746)). Controlling the winding tails
via real-phase characteristic functions and fourth moments yields, for each
threshold $0 < x < 1/2$ and each axis $a$, a constant $c > 0$ such that the
probability that a **single sampled history** simultaneously contains two
distinct cycles $C \ne D$ of length at least $x N$ satisfying
$`W_C \ge c \sqrt{\beta}`$ and $`W_D \le -c \sqrt{\beta}`$ has strictly positive
limit inferior in the unconditioned path measure
([`Cycles.opposite_winding`](Challenge.lean#L756),
[`Cycles.winding_event`](Challenge.lean#L926)).

## Complete table of the 43 formal comparison targets

All 43 targets reside in namespace `Cycles`, are specified independently in
[`Challenge.lean`](Challenge.lean) (importing only `Mathlib`), and are proved
in [`Solution.lean`](Solution.lean) and [`Cycles/`](Cycles/) using only
`propext`, `Classical.choice`, and `Quot.sound`.

| Group | Target | Specification | Proof module | Statement summary |
| --- | --- | --- | --- | --- |
| Microscopic & thermodynamics | `Cycles.one_move` | [Challenge.lean#L450](Challenge.lean#L450) | [Move.lean](Cycles/Move.lean) | Local charge conservation, $N$ conservation, bond parity flip |
| | `Cycles.k_lower` | [Challenge.lean#L481](Challenge.lean#L481) | [Lower.lean](Cycles/Lower.lean) | All-state lower bound $`B_\mu \ge V b(\mu) + 52 \mathcal{W}`$ |
| | `Cycles.bad_bound` | [Challenge.lean#L490](Challenge.lean#L490) | [Weight.lean](Cycles/Weight.lean) | Defective-sector thermal weight $`\le d_{\mathrm{cell}}^V e^{-51 t}`$ |
| | `Cycles.bad_rare` | [Challenge.lean#L499](Challenge.lean#L499) | [Pressure.lean](Cycles/Pressure.lean) | Superpolynomial vanishing of defective weight at $`\beta = L_{\mathrm{phys}}^3`$ |
| | `Cycles.pressure_differences` | [Challenge.lean#L507](Challenge.lean#L507) | [Pressure.lean](Cycles/Pressure.lean) | Limiting pressure difference $`p_L(r) - p_L(3/5) \to b(3/5) - b(r)`$ |
| | `Cycles.bm1_response` | [Challenge.lean#L517](Challenge.lean#L517) | [Pressure.lean](Cycles/Pressure.lean) | First derivative $37/4$ and centered second coefficient $125/4$ of $-b$ at $3/5$ |
| | `Cycles.spin_vacuum` | [Challenge.lean#L635](Challenge.lean#L635) | [Solution.lean](Solution.lean) | Exact ground energy, positive ground state, flip ratio $\in [1/5, 5]$, gap $`\ge 1/L_{\mathrm{phys}}`$ |
| | `Cycles.spin_thermal` | [Challenge.lean#L647](Challenge.lean#L647) | [Solution.lean](Solution.lean) | Superpolynomial ground-state projection of spin partition ratio at $a \beta$ |
| | `Cycles.absolute_pressure` | [Challenge.lean#L655](Challenge.lean#L655) | [Absolute.lean](Cycles/Absolute.lean) | Full pressure limit $`p_L(r) \to 32/\pi - b(r)`$ on $(1/2, 2/3)$ |
| | `Cycles.pressure_at_mu` | [Challenge.lean#L663](Challenge.lean#L663) | [Absolute.lean](Cycles/Absolute.lean) | $p'(3/5) = 37/4$ and $p''(3/5) = 125/4$ |
| | `Cycles.compressibility` | [Challenge.lean#L982](Challenge.lean#L982) | [Bare.lean](Cycles/Bare.lean) | Pressure limit, $p'(r) = \rho(r)$, two-sided compressibility $`2/(1 - r)^3`$ on $(1/2, 2/3)$ |
| | `Cycles.number_law` | [Challenge.lean#L994](Challenge.lean#L994) | [Filling.lean](Cycles/Filling.lean) | Mean-absolute convergence $`\mathbb{E}\lvert N/V - \rho(r) \rvert \to 0`$ |
| Charge selection & bare modes | `Cycles.local_selection` | [Challenge.lean#L552](Challenge.lean#L552) | [Selection.lean](Cycles/Selection.lean) | Exact vanishing of $\langle O P \rangle$ for nonzero opposite charges on halo-disjoint supports |
| | `Cycles.mode_bound` | [Challenge.lean#L561](Challenge.lean#L561) | [Selection.lean](Cycles/Selection.lean) | Normalized bare one-body mode occupation $\le 21$ |
| | `Cycles.bare_blocks` | [Challenge.lean#L953](Challenge.lean#L953) | [Bare.lean](Cycles/Bare.lean) | Bare $q$-body reduced density matrix vanishes between distinct site multisets |
| | `Cycles.bare_modes` | [Challenge.lean#L961](Challenge.lean#L961) | [Bare.lean](Cycles/Bare.lean) | Uniform bound $`\le q!\, 21^q`$ on every normalized bare $q$-body mode |
| | `Cycles.no_condensate` | [Challenge.lean#L970](Challenge.lean#L970) | [Bare.lean](Cycles/Bare.lean) | Vanishing per-area occupation for arbitrary box-dependent bare $q$-body modes |
| Static & optical linear response | `Cycles.gauge_trace` | [Challenge.lean#L527](Challenge.lean#L527) | [Gauge.lean](Cycles/Gauge.lean) | Exact invariance $`Z_L(t, r; \phi) = Z_L(t, r)`$ under arbitrary static edge phases |
| | `Cycles.static_zero` | [Challenge.lean#L534](Challenge.lean#L534) | [Gauge.lean](Cycles/Gauge.lean) | Vanishing static helicity modulus $`\Upsilon_{L, a}(t, r) = 0`$ on both axes |
| | `Cycles.sources` | [Challenge.lean#L542](Challenge.lean#L542) | [Gauge.lean](Cycles/Gauge.lean) | First and second Peierls source derivatives give $`-j_a`$ and $`T_a`$ |
| | `Cycles.probe_entries` | [Challenge.lean#L768](Challenge.lean#L768) | [Dynamic.lean](Cycles/Dynamic.lean) | Current matrix elements and contact sum rule in every real energy eigenbasis |
| | `Cycles.kubo_formula` | [Challenge.lean#L782](Challenge.lean#L782) | [Dynamic.lean](Cycles/Dynamic.lean) | Basis independence, nonnegativity, and Lehmann identity for $`F_{L, a}(t, r; \nu)`$ |
| | `Cycles.matsubara` | [Challenge.lean#L940](Challenge.lean#L940) | [Matsubara.lean](Cycles/Matsubara.lean) | Exact imaginary-time current-current plus contact integral at $`\nu t \in 2\pi\mathbb{N}`$ |
| | `Cycles.optical_limit` | [Challenge.lean#L794](Challenge.lean#L794) | [Dynamic.lean](Cycles/Dynamic.lean) | Fixed $\nu > 0$ limit $`F_{L, a}(\beta, r; \nu) \to F(\nu)`$ independent of $a$ and $r$ |
| | `Cycles.bm34` | [Challenge.lean#L809](Challenge.lean#L809) | [Dynamic.lean](Cycles/Dynamic.lean) | Vanishing Drude weight $`D_a = 0`$ and two-sided linear infrared bounds on $(0, 1]$ |
| Named paths & $`\mathrm{PD}(1)`$ cycles | `Cycles.uniform_ranks` | [Challenge.lean#L460](Challenge.lean#L460) | [Uniform.lean](Cycles/Uniform.lean) | Uniform permutations converge in $`\ell^1`$ to $`\mathrm{PD}(1)`$ |
| | `Cycles.uniform_windows` | [Challenge.lean#L471](Challenge.lean#L471) | [Solution.lean](Solution.lean) | Uniform single-threshold ($1 - a$) and ordered pair-threshold ($`\max(0, 1-a-b)^2/2`$) limits |
| | `Cycles.names` | [Challenge.lean#L574](Challenge.lean#L574) | [Paths.lean](Cycles/Paths.lean) | Placement counts, seam multiplicity $`\prod_z n_z!`$, departure counts, amplitude balance |
| | `Cycles.positive_paths` | [Challenge.lean#L593](Challenge.lean#L593) | [Paths.lean](Cycles/Paths.lean) | Positivity and exact sum to diagonal heat kernel and full $`Z_L(t, r)`$ |
| | `Cycles.history_measure` | [Challenge.lean#L897](Challenge.lean#L897) | [SampleLaw.lean](Cycles/SampleLaw.lean) | Probability measure `Path.law L t r` matching series averages on polynomial statistics |
| | `Cycles.seam_mixing` | [Challenge.lean#L707](Challenge.lean#L707) | [Thermal.lean](Cycles/Thermal.lean) | Superpolynomial seam uniformization retaining exact particle-number law |
| | `Cycles.thermal_fraction` | [Challenge.lean#L673](Challenge.lean#L673) | [Thermal.lean](Cycles/Thermal.lean) | Expected fraction in cycles $\ge u N$ converges to $1 - u$ |
| | `Cycles.quarter` | [Challenge.lean#L683](Challenge.lean#L683) | [Thermal.lean](Cycles/Thermal.lean) | Eventual lower bound $\ge 1/2$ for fraction in cycles $\ge N/4$ at $\mu = 3/5$ |
| | `Cycles.thermal_ranks` | [Challenge.lean#L693](Challenge.lean#L693) | [Thermal.lean](Cycles/Thermal.lean) | Convergence against all bounded continuous functions on $`\ell^1`$ to $`\mathrm{PD}(1)`$ |
| | `Cycles.pd_convergence` | [Challenge.lean#L913](Challenge.lean#L913) | [SampleLaw.lean](Cycles/SampleLaw.lean) | Weak convergence of pushforward Borel probability measures on $`\ell^1`$ to $`\mathrm{PD}(1)`$ |
| Canceling cycle windings | `Cycles.winding_path` | [Challenge.lean#L609](Challenge.lean#L609) | [Paths.lean](Cycles/Paths.lean) | Integer cycle windings and exact pathwise cancellation $`\sum_C W_C = 0`$ |
| | `Cycles.winding_trace` | [Challenge.lean#L621](Challenge.lean#L621) | [Paths.lean](Cycles/Paths.lean) | Summability of $`I_L(u), J_L(u, v)`$ and exact $`I_L(0) + J_L(0, 0) = 0`$ at all $t \ge 0$ |
| | `Cycles.winding_scale` | [Challenge.lean#L724](Challenge.lean#L724) | [WindingLaw.lean](Cycles/WindingLaw.lean) | Common bounded positive scale $`d_L \in [1/4000000, 40]`$ for $`I_L(x)/\beta`$ and $`J_L(x, y)/\beta`$ |
| | `Cycles.winding_growth` | [Challenge.lean#L737](Challenge.lean#L737) | [WindingLaw.lean](Cycles/WindingLaw.lean) | Strictly positive $`\liminf I_L(x)/\beta > 0`$ for every $0 \le x < 1$ |
| | `Cycles.winding_ratio` | [Challenge.lean#L746](Challenge.lean#L746) | [WindingLaw.lean](Cycles/WindingLaw.lean) | Exact cross-winding ratio $`-J_L(x, y)/I_L(0) \to \max(0, 1 - x - y)^2`$ |
| | `Cycles.opposite_winding` | [Challenge.lean#L756](Challenge.lean#L756) | [WindingLaw.lean](Cycles/WindingLaw.lean) | Positive limiting lower bound for simultaneous opposite windings $`\pm c \sqrt{\beta}`$ |
| | `Cycles.winding_event` | [Challenge.lean#L926](Challenge.lean#L926) | [SampleLaw.lean](Cycles/SampleLaw.lean) | Unconditioned measure lower bound for simultaneous opposite windings at $x = 1/4$ |
| Joint coexistence | `Cycles.coexistence` | [Challenge.lean#L854](Challenge.lean#L854) | [Coexistence.lean](Cycles/Coexistence.lean) | All four regimes simultaneously at $\mu = 3/5$ on either axis $a$ |

## Scope and explicit non-claims

* **No pointwise real-frequency DC conductivity claim:** all dynamical response
  theorems concern the positive imaginary-frequency (Matsubara) kernel
  $`F_a(\nu)`$ obtained by taking $L \to \infty$ (with $`\beta = L_{\mathrm{phys}}^3`$)
  at fixed $\nu > 0$ and then $\nu \downarrow 0$; no analytic continuation to
  real frequencies $\omega \to 0$ is claimed, nor is convergence of
  $`F_a(\nu)/\nu`$ to a single limit as $\nu \downarrow 0$.
* **No fixed-positive-temperature macroscopic cycles:** macroscopic exchange
  cycles and diffusive cycle windings are proved along the cubic cooling
  schedule $`\beta = L_{\mathrm{phys}}^3`$, not in the limit $L \to \infty$ at
  fixed positive temperature $\beta < \infty$.
* **No convergence claim for the mobility prefactor $`d_L`$:**
  `Cycles.winding_scale` establishes uniform eventual bounds
  $`1/4{,}000{,}000 \le d_L \le 40`$ without claiming that $`d_L`$ converges to a
  single constant as $L \to \infty$; the ratio $`-J_L(x, y)/I_L(0)`$ cancels
  $`d_L`$ exactly.
* **No general perturbation stability or optimality claims:** the model is
  single-component ($p = 1$) at unit hopping ($J = 1$) with finite-alphabet classical
  neutral fields in the trace; stability under generic Hamiltonian perturbations
  and optimality of the cooling exponent $`\beta = L_{\mathrm{phys}}^3`$ or of
  numerical constants are not claimed.
* **Axis-wise simultaneous event:** the simultaneous opposite-winding event is
  established on each coordinate axis $a$ separately on the common probability
  space `Path.History L`.

## Verification

This repository targets **Lean 4.36.0** and **Mathlib v4.36.0**. On a dedicated
`x86_64` Linux host with the pinned Mathlib cache restored, the clean
single-pass verification (`VERIFY_JOBS=2 bash scripts/clean.sh`) completed in
**684.17 seconds** (~11.4 min, peak sampled tree RSS ~6.97 GiB) with zero build
warnings, zero errors, all 290 checked declarations using only
`[propext, Classical.choice, Quot.sound]`, and dual-kernel Lake Comparator
acceptance of all 43 targets on the identical 522,100,820-byte export
(`con-ron --jobs=2 --verified` accepted 63,602 declarations in ~12 s; Lean's
default kernel accepted in ~87 s). Subsequent standalone packaging edited
comments only in nine Lean files, leaving **100% of non-comment Lean code
byte-for-byte identical** to the verified build. See
[docs/Verification.md](docs/Verification.md) for full timings, checksums, and
reproduction commands.

Offline integrity and exact rational combinatorial cross-checks (no Lean
installation required):

```sh
python3 -B scripts/check.py --manifest
python3 -B scripts/finite.py
```

## License

Apache License 2.0. See [LICENSE](LICENSE).
