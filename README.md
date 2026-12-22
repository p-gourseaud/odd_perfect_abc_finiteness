# Effective Finiteness of Restricted Odd Perfect Numbers Under the *abc* Conjecture and an Obstruction to Joint Radical Bounds

[![CI](https://github.com/p-gourseaud/odd_perfect_abc_finiteness/actions/workflows/ci.yml/badge.svg)](https://github.com/p-gourseaud/odd_perfect_abc_finiteness/actions/workflows/ci.yml)

Standalone Lean 4 formalization of conditional finiteness and explicit-bound theorems for restricted odd perfect numbers under the effective/standard *abc* conjecture and under a conjectural rational multi-equation joint radical bound (`JointRadicalBound`), together with an unconditional strict-necessity and adversarial black-box obstruction theorem showing that the exceptional hypersurface $P = 0$ cannot be removed for $k \ge 2$. Packaged for `lake comparator` verification and [Palomar](https://palomar-registry.org/) submission ([submission form](https://submit.palomar-registry.org/)).

These proofs first appeared in the author's parent Lean 4 repository [`p-gourseaud/perfect-number`](https://github.com/p-gourseaud/perfect-number) (commit `4052bacd2a9ae9ff846afbbbeb94563521c83ebd`, Zenodo archive [`10.5281/zenodo.25443766`](https://doi.org/10.5281/zenodo.25443766)). The present repository extracts their standalone dependency closure (`68` author-written modules, of which `63` are directly used in the proof terms of the eight compared theorems and `5` remain as file-level collateral imports; all unrelated third-party/external submodules and open-conjecture `sorry`s are omitted) and restates the eight main theorems directly over standard Mathlib definitions for `lake comparator` verification. See also the companion standalone unconditional Palomar registration [`PALOMAR-2026-12-22-000137`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000137) ([`p-gourseaud/odd_perfect_radical_pow_eight_tight`](https://github.com/p-gourseaud/odd_perfect_radical_pow_eight_tight)).

## Main Statements (`Challenge.lean`)

All eight statements in [`Challenge.lean`](Challenge.lean) (`269` lines, `17` KiB) use exclusively standard Mathlib definitions (`Nat.Perfect`, `Odd`, `Nat.Prime`, `Nat.Coprime`, `Nat.primeFactors`, `Nat.factorization`, `ArithmeticFunction.sigma`, `Finset.prod`, `Finset.filter`, `Finset.orderEmbOfFin`, `Set.Finite`, `MvPolynomial`, `MvPolynomial.aeval`, `Real.rpow`), with **zero custom definitions** and **zero global axioms**: every conditional hypothesis (effective *abc*, standard *abc*, or rational `JointRadicalBound`) is passed explicitly as a theorem parameter.

By Euler's theorem, every odd perfect number $n$ admits a unique canonical decomposition $n = p^\alpha m^2$ with $p$ prime, $\gcd(p, m) = 1$, $p \equiv 1 \pmod 4$, and $\alpha \equiv 1 \pmod 4$. Throughout, its index is $d = \sigma_1(m^2) / p^\alpha$, its radical is $\mathrm{rad}(d) = \prod_{r \mid d} r$, and its distinct prime-factor count is $\omega(d) = |d.\mathrm{primeFactors}|$. None of the theorems below imposes any upper bound on $\omega(n)$.

Where a statement below asserts an existential uniform bound $\exists B \in \mathbb{N}$ in `Challenge.lean` (Theorems 2, 3, 4 on $n$, 6, and 7), the formal statement guarantees existence of a uniform natural-number ceiling while the proof in `Solution.lean` / `OddPerfectABC/` constructs $B$ explicitly from the *abc* / `JointRadicalBound` parameters. Theorems 1, 4 (the radical inequalities), and 5 state explicit closed-form bounds directly in `Challenge.lean`.

### Part I — Conditional Bounds and Finiteness Under *abc* Alone (Zero Hypersurface $P = 0$)

1. **Elimination of $m < p^\alpha$ for $\alpha \ge 9$ and $p \equiv 5 \pmod{12}$** (`OddPerfectABC.lock_b_p_mod_three_eq_two`):
   Assuming effective *abc* with constant function $K : \mathbb{R} \to \mathbb{R}$ ($c < K(\varepsilon)\,\mathrm{rad}(abc)^{1+\varepsilon}$ for all coprime positive $a + b = c$), every odd perfect number $n = p^\alpha m^2$ with $m < p^\alpha$ and $p \equiv 2 \pmod 3$ satisfies the explicit bounds:
   - $\alpha \ge 17 \implies n < K(1/24)^{121}$;
   - $\alpha \ge 13 \implies n < K(1/48)^{113}$ and $n < K(1/24)^{576}$;
   - $\alpha \ge 9 \implies n < K(1/96)^{1220}$.

2. **Uniform bound and finiteness for bounded index radical $\mathrm{rad}(d) \le R$ and $S$-smooth index** (`OddPerfectABC.bounded_radical_index`):
   For any $R \in \mathbb{N}$ and any finite set $S \subseteq \mathbb{N}$ (`S : Finset ℕ`):
   - Under effective *abc* with $K$, there exists a uniform bound $B \in \mathbb{N}$ (constructed explicitly in the proof from $R$ and $K(1/6)$) such that every odd perfect number $n = p^\alpha m^2$ (any $\alpha \ge 1$, any $\omega(n)$) with $\mathrm{rad}(d) \le R$ obeys $n < B$.
   - Under the standard (ineffective) *abc* conjecture, both $\{n \mid \mathrm{rad}(d) \le R\}$ and $\{n \mid d.\mathrm{primeFactors} \subseteq S\}$ are finite.

3. **Uniform bound and finiteness of $\alpha = 1, \omega(d) = 2$** (`OddPerfectABC.alpha_one_omega_two_finite`):
   - Under effective *abc* with $K$, there exists a uniform bound $B \in \mathbb{N}$ (constructed explicitly in the proof from $K(1/6)$, $K(1/24)$, and $K(1/239)$) bounding every odd perfect number $n = p m^2$ with $\omega(\sigma_1(m^2)/p) = 2$ (allowing unbounded $d$, $\mathrm{rad}(d)$, and $\omega(n)$), and the set $S_2$ is finite.
   - Under the standard *abc* conjecture, $S_2$ is finite.

4. **Explicit radical bounds and finiteness of $\alpha = 1, \omega(d) = 3, e_0 \in \{1, 4\}$** (`OddPerfectABC.alpha_one_omega_three_e0_one_four_finite`):
   For $e_0 \in \{1, 4\}$, let $S(e_0)$ be the set of odd perfect numbers $n = p m^2$ with $\omega(d) = 3$ whose unique Euler-prime generator $q_0 \mid m$ ($p \mid \sigma_1(q_0^{2 v_{q_0}(m)})$) satisfies $v_{q_0}(m) = e_0$ (for arbitrary $q_0$, arbitrary cofactor $g = \sigma_1(q_0^{2e_0})/p \ge 1$, and arbitrary $\omega(n)$). Under effective *abc* with $K$:
   - if $e_0 = 1$, then $\mathrm{rad}(d) < K(1/480)^{317}$ directly in `Challenge.lean`, and there exists $B_1 \in \mathbb{N}$ bounding $S(1)$ (hence $S(1)$ is finite);
   - if $e_0 = 4$, then $\mathrm{rad}(d) < \max\bigl(9^{21} (\max(K(1/24), 1))^{33},\; (\max(K(1/96), 1))^{169}\bigr)$ directly in `Challenge.lean`, and there exists $B_4 \in \mathbb{N}$ bounding $S(4)$ (hence $S(4)$ is finite).
   Under the standard *abc* conjecture, both $S(1)$ and $S(4)$ are finite.

5. **Independent effective *abc* bound on the Dris narrow band $\alpha = 1, m < p$** (`OddPerfectABC.dris_narrow_band_abc`):
   Under effective *abc* with $K$, any odd perfect number $n = p m^2$ with $m < p$ has a prime factor $q \mid m$ with $e = v_q(m) \ge 8$ such that for all $0 < \varepsilon < 6/11$,
   $$q^{2e} < K(\varepsilon)^{16 / (6 - 11\varepsilon)} \quad\text{and}\quad n < K(\varepsilon)^{48 / (6 - 11\varepsilon)},$$
   with explicit specializations $q^{2e} < K(2/11)^4$, $n < K(2/11)^{12}$, $28{,}561 < K(2/11)$, $q^{2e} < K(4/11)^8$, $n < K(4/11)^{24}$, $q^{2e} < K(1/2)^{32}$, and $n < K(1/2)^{96}$. *(Scope note: Patrick Brown's unformalized 2016 arXiv preprint `arXiv:1602.01591` proves $p < m$ unconditionally, which would make the hypothesis $m < p$ empty; this Lean theorem provides a self-contained conditional bound under effective *abc* without formalizing or invoking Brown's preprint.)*

### Part II — Multi-Equation Closures Under Rational `JointRadicalBound` and the $P = 0$ Obstruction

The rational multi-equation joint radical bound (`JointRadicalBound`) is a stronger conjectural hypothesis than classical *abc* (it implies classical *abc* at $k = 1$, proved in `LockCJointRadical.lean`): for every $k \in \mathbb{N}$ and $\eta > 0$, there exist a nonzero polynomial $P \in \mathbb{Q}[X_0, \dots, X_{k-1}]$ and $C > 0$ such that $(\prod_{i=0}^{k-1} c_i)^{1-\eta} \le C\,\mathrm{rad}(\prod_{i=0}^{k-1} a_i b_i c_i)$ for all $k$-tuples of coprime positive triples $a_i + b_i = c_i$ satisfying $P(a_0/c_0, \dots, a_{k-1}/c_{k-1}) \ne 0$.

6. **Closure of all bounded $\omega(d) \le K_d$ strata under `JointRadicalBound`** (`OddPerfectABC.bounded_omega_d_of_joint_radical`):
   Assuming `JointRadicalBound`, for every $K_d \in \mathbb{N}$ there exist five families of nonzero rational polynomials (`Poly_3A`, `Poly_std`, `Poly_ext`, `Poly_B`, `Poly_A`) and a uniform bound $B \in \mathbb{N}$ such that every odd perfect number $n = p^\alpha m^2$ (any $\alpha \ge 1$, any $\omega(n)$) whose index $d$ has $k \le K_d$ distinct prime factors enumerated by an injection $q : \mathrm{Fin}\,k \to \mathbb{N}$ satisfies $n < B$ whenever its canonical rational evaluation points — `stdPt` ($1/q_i^{2e_i+1}$), its extension with $1/p^{\alpha+1}$ (`Poly_3A`, $\alpha \ge 5$) or $1/r^{2e_r+1}$ for $r \in m.\mathrm{primeFactors} \setminus d.\mathrm{primeFactors}$ (`Poly_ext`, $\alpha = 1$), and `mixPt` replacing coordinate $i_0$ by $(g(q_0 - 1) - 1)/(g(q_0 - 1)(p + 1))$ (`Poly_B` and its $r$-extension `Poly_A`, $\alpha = 1$; note that $q_0 \ge 3$ and $g \ge 1$ ensure natural subtraction $g(q_0 - 1) - 1$ never truncates) — avoid those five zero loci.

7. **Closure of $\alpha = 5, m < p^5$ and $m < p^8$ under `JointRadicalBound`** (`OddPerfectABC.lock_b_alpha_five_of_joint_radical`):
   Assuming `JointRadicalBound`, there exist nonzero polynomials $\mathrm{Poly}_r \in \mathbb{Q}[X_0, \dots, X_r]$ and uniform bounds $B_5, B_8 \in \mathbb{N}$ such that every odd perfect number $n = p^5 m^2$ (arbitrary $\omega(d)$ and $\omega(n)$) whose canonical Euler-preimage evaluation point avoids $\mathrm{Poly}_{|S_p|} = 0$ (where $S_p = \{q \in m.\mathrm{primeFactors} \mid p \mid \sigma_1(q^{2 v_q(m)})\}$ ordered increasingly via `Finset.orderEmbOfFin`) satisfies $m < p^5 \implies n < B_5$ and $m < p^8 \implies n < B_8$.

8. **Strict necessity and adversarial black-box obstruction of $P = 0$ for $k \ge 2$** (`OddPerfectABC.joint_radical_bound_poly_obstruction`):
   - *(Unconditional strict necessity):* For every $k \ge 2$, there exists **no** constant $C > 0$ such that $(\prod_{i=0}^{k-1} c_i)^{1 - 1/4} \le C\,\mathrm{rad}(\prod_{i=0}^{k-1} a_i b_i c_i)$ holds for all $k$-tuples of positive coprime triples $a_i + b_i = c_i$.
   - *(Adversarial black-box vanishing):* Given any valid witness of `JointRadicalBound`, for every $k \in \mathbb{N}$ and $\eta > 0$ there exist $P_{\mathrm{adv}} \in \mathbb{Q}[X_0, \dots, X_{k-1}] \setminus \{0\}$ and $C > 0$ that still satisfy the joint radical bound at $(k, \eta)$ while vanishing at every $x \in \mathbb{Q}^k$ having any coordinate $x_i = 1/27$ *(vacuous at $k = 0$ since $\mathrm{Fin}\,0$ is empty; for every $k \ge 1$, this zero locus is a nonempty union of $k$ rational hyperplanes containing arithmetic evaluation points such as $1/3^3 = 1/27$)*.

## Literature Context and Limitations

| Line of Work | Prior Results Compared | Contribution Formalized Here |
| :--- | :--- | :--- |
| **Dris's conjecture ($p^\alpha < m$)** | Dris (2012); Brown (2016 unformalized arXiv preprint proving $p < m$); full $p^\alpha < m$ for $\alpha \ge 5$ remains open | Explicit *abc* bounds for all $\alpha \ge 9, p \equiv 5 \pmod{12}$ (Thm. 1); self-contained Lean 4 *abc* bound on $\alpha = 1, m < p$ (Thm. 5); $\alpha = 5$ closure modulo $P = 0$ under `JointRadicalBound` (Thm. 7) |
| **Index $d = \sigma(m^2)/p^\alpha$** | Broughan–Delbourgo–Zhou (2013), Chen–Chen (2014), Gallardo (2022) (fixed prime-power shapes / local conditions); Dris–Luca (2016, unconditional finiteness for bounded $d < K$) | Generalization from bounded $d$ to bounded $\mathrm{rad}(d) \le R$ and $S$-smooth $d$ under *abc* (Thm. 2); finiteness for $\alpha = 1, \omega(d) = 2$ (Thm. 3) and $\omega(d) = 3, e_0 \in \{1, 4\}$ (Thm. 4) with unbounded $d, \mathrm{rad}(d), \omega(n)$; bounded $\omega(d) \le K_d$ modulo $P = 0$ under `JointRadicalBound` (Thm. 6) |
| **Joint radical bounds & $P = 0$** | Multi-equation Vojta / linear-form radical bounds carrying an exceptional algebraic locus $P = 0$ | Unconditional refutation of polynomial-free joint radical bounds for $k \ge 2$ at $\eta = 1/4$, and proof that no black-box deduction from `JointRadicalBound` can eliminate $P = 0$ (Thm. 8) |

Literature was checked against the works cited above and in [`formalization.yaml`](formalization.yaml); no claim of exhaustive literature coverage beyond these cited works is made.

### Honest Open Frontier

The odd perfect number conjecture remains open. Within the conditional framework formalized here, three limitations remain: (i) the unbounded asymptotic regime $\omega(d) \to \infty$ and $|S_p| \to \infty$; (ii) geometric control over the exceptional locus $P = 0$ for $k \ge 2$ in `JointRadicalBound` (shown unavoidable in black-box use by Theorem 8); and (iii) under *abc* alone, the residual $\omega(d) = 3, e_0 \in \{2, 3\}$ strata and simultaneous growth of squarefree factors when $m < p^\alpha, \alpha \ge 9, p \equiv 1 \pmod{12}$.

## Proof Architecture (`OddPerfectABC/`)

All eight proofs compile with `0 sorry` and strictly standard axioms `[propext, Quot.sound, Classical.choice]`. Of the `68` author-written modules in `OddPerfectABC/`, exactly `63` are consumed by the proof terms of the eight compared theorems (`5` additional modules — `Assumptions.DensityAndMersenne`, `Assumptions.Proofs.Silverman`, `Strategy.Proofs.EisensteinDescent`, `Strategy.Proofs.LockBFactorization`, and `Strategy.Reductions` — are file-level collateral imports from the parent library and are not invoked by any of the eight proofs).

The proofs combine elementary integer/real arithmetic, cyclotomic factorizations, Fermat/Euler totient congruences (`Nat.ModEq.pow_totient`), multiplicative unit-order arguments in `ZMod`, Bang–Zsigmondy primitive divisor lemmas, Nagell–Ljunggren and $3$-term Goormaghtigh *abc* engines, multivariate polynomial evaluation over $\mathbb{Q}$ (`MvPolynomial`), and `decide`-checked finite prime-configuration and modular case tables:

- **Euler-decomposition uniqueness bridge** (`OddPerfectABC.lean`, `canonical_params_of_euler_decomp`): obtains the internal parametrization `Strategy.OddPerfectParams n` (`d = s u^2`, $\sigma(p^\alpha) = 2 s v^2$, $m = s u v$) from `Strategy.Proofs.canonical_decomposition` and proves uniqueness of $(p, \alpha, m)$ via prime factorizations, establishing $d = \sigma_1(m^2)/p^\alpha$ and $2 s v^2 = p + 1$ when $\alpha = 1$.
- **Classical unconditional prerequisites actually used**:
  - Euler's canonical form (`Euler.lean`) — used in Theorems 1–7.
  - Sylvester's $105 \nmid n$ and $\omega(n) \ge 5$ (`Sylvester.lean`, `SylvesterOmega.lean`, using `decide`-checked finite tables, `ZMod` arithmetic, and Bang–Zsigmondy lemmas) — used in Theorems 2, 3, 4, 5, and 6.
  - Touchard (`Touchard.lean`) — used in Theorem 3; Acquaah–Konyagin (`AcquaahKonyagin.lean`) — used in Theorems 2–6; Grün–Perisastri–Norton (`GrunAndMinFac.lean`) and Steuerwald/even-exponent exclusions (`SteuerwaldExtended.lean`, `EvenExponentsObstructions.lean`) — used across Theorems 1–7; Zelinsky–Roberts (`ZelinskyAndRoberts.lean`) — used in Theorem 3.
  - **Kühnel's six-prime lower bound** (`kuhnel_omega_ge_six`, across `OmegaSixAndLowerBound.lean`, `OmegaSixBase.lean`, `OmegaSixRegimes.lean`, and `OmegaSixComplete.lean`), which rules out the five-prime case by checking finite tables of candidate prime-factor configurations with `decide` and `ZMod` congruences, yielding elementary lower bounds ($m \ge 984{,}555$, $n \ge 10^{17}$ in `OmegaSixLowerBoundTight.lean`) — used in Theorems 3, 4, and 6.
  - **Nielsen's upper bound** $n < 2^{4^{\omega(n)}}$ (`Nielsen.lean`) — used in Theorem 6 via `LockCEoOneCore.lean` and `LockCJointRadical.lean`.
- **Theorem 1** (`LockBProductMiracleAndVoletA.lean`, `lock_b_p_mod_three_eq_two_complete_elimination_abc`): combines the parametric Euler–*abc* bound $(4v)^{N+1} < K(1/N)^N p^{\alpha + N + 2}$ (from $1 + (p-1)\cdot 2sv^2 = p^{\alpha+1}$) with the Universal Product Miracle applied to the Euler preimages $S_p$. The helper `not_dvd_phi3_of_mod_three_eq_two_pm` rules out $e_q = 1$ using Euler's totient theorem (`Nat.ModEq.pow_totient`, i.e., $q^{p-1} \equiv 1 \pmod p$ combined with $q^3 \equiv 1 \pmod p$ and $p \equiv 2 \pmod 3$), forcing $e_q \ge 2$ for every $q \in S_p$ and $2^{11} p^\alpha < (4v)^8$, which yields $p^{(N-7)\alpha - (8N+16)} < K(1/N)^{8N}$ and specializes at $N \in \{24, 48, 96\}$ (with supporting `ZMod` lemmas in `CyclotomicAndGraph`, `LockBGeneralAlphaDeep`, and `LockBAlphaFiveJointRadical`).
- **Theorem 2** (`SmallEulerPowerBounds.lean`, `bounded_radical_index_odd_perfect_effective_bound` & `bounded_radical_index_and_primeFactors_finite_of_abc`): applies effective *abc* at $\varepsilon = 1/6$ to each prime-power geometric sum $1 + (q-1)\sigma(q^{2e_q}) = q^{2e_q+1}$ together with the Euler equation $1 + (p-1)\cdot 2sv^2 = p^{\alpha+1}$ to construct explicit bounds $B_1, B_p, B_2$ and $n \le \max(10 (B_1^{B_1})^{12}, B_p (B_2^{B_2})^2)$ from $R$ and $K(1/6)$.
- **Theorem 3** (`LockCOmegaTwoDeep.lean`, `LockCOmegaTwoComplete.lean`, `alpha_one_omega_two_complete_finite_of_abc`): applies effective *abc* at $\varepsilon = 1/24$ to show either $\mathrm{rad}(d) < M_0^9$ (closed by Theorem 2) or $n$ lies in one of two rigid survivor strata $S_1$ ($e_0 = 1$) and $S_2$ ($e_0 = 2$) with $s = g = 1$ and $\sigma(q_1^{2e_1}) = q_0$. Partitioning the prime factors of $v$ into $W_v$ and $S_v$ and applying a $3$-term Goormaghtigh *abc* engine (`goormaghtigh_prime_abc_bound`) together with component-wise *abc* bounds at $\varepsilon \in \{1/24, 1/239\}$ constructs an explicit bound on $q_0$ and $n < 2 q_0^{13}$ uniformly across $S_1$ and $S_2$.
- **Theorem 4** (`LockCEoOneOmegaThree*`, `LockCOmegaThreeEoFour*`, `alpha_one_omega_three_e0_one_complete_finite_of_abc` & `alpha_one_omega_three_e0_four_all_q0_finite_of_abc`): splits the three index primes according to whether $q_0$ is maximal and according to $q_0 \bmod 3$; $e_0 = 1$ closes all modular splits at $N = 480$ to yield $\mathrm{rad}(d) < K(1/480)^{317}$, while $e_0 = 4$ combines the Universal Product Miracle ($q_0 = q_{\max}$) with five dedicated *abc* engines at $N \in \{24, 96\}$ ($q_0 < q_{\max}$) to yield $\mathrm{rad}(d) < \max(9^{21} M_0^{33}, M_{96}^{169})$, both then fed into Theorem 2 to construct $B_1, B_4$.
- **Theorem 5** (`DrisNarrowBandTight.lean`, `dris_narrow_band_effective_abc_tight`): proves unconditionally that $\alpha = 1, m < p$ forces $s = 1$, $u = q^e$ with $q \ge 7, e \ge 8$, $\sigma(q^{2e}) = p = 2v^2 - 1$, and $n < q^{6e}$; applies effective *abc* to the coprime triple $(q - 2) + q^{2e+1} = 2(q - 1) v^2$ for all $0 < \varepsilon < 6/11$.
- **Theorems 6 & 7** (`LockCJointRadical.lean`, `LockCEoGeThreeComplete.lean`, `LockCEoTwoComplete.lean`, `LockCEoOneAllKComplete.lean`, `LockBAlphaFiveJointRadical.lean`): applies `JointRadicalBound` to the joint system of geometric-sum triples over $d.\mathrm{primeFactors}$ (coupled with Nielsen's upper bound in `LockCEoOneCore`/`LockCJointRadical` and an auxiliary Euler or $v$-prime equation when needed), where shared prime factors of $p^\alpha d$ are counted only once in the joint radical independently of $\omega(v)$, closing $\omega(d) \le K_d$ uniformly for all $\alpha \ge 1$ and closing $\alpha = 5$ (where $|S_p| \le 5$ automatically) for $m < p^5$ and $m < p^8$.
- **Theorem 8** (`LockCJointRadical.lean`, `jointRadicalBound_requires_poly_for_k_ge_two` & `jointRadicalBound_blackbox_adversarial_vanishing`): refutes any polynomial-free joint bound at $k \ge 2, \eta = 1/4$ via the diagonal $k$-tuple $(a_i, b_i, c_i) = (1, 2^{2s} - 1, 2^{2s})$ with $s > 2C$; and constructs an adversarial witness $P_{\mathrm{adv}} = P \cdot \prod_{i=0}^{k-1} (27 X_i - 1)$ showing $P_{\mathrm{adv}} \ne 0$ (evaluating to $(-1)^k \ne 0$ at $0$) while vanishing whenever any coordinate equals $1/27$.

## Repository Layout

- [`Challenge.lean`](Challenge.lean) — minimal pure-Mathlib statement surface audited by readers (`269` lines, `17` KiB, `0` custom definitions, deliberate `sorry`s).
- [`Solution.lean`](Solution.lean) — connects all eight advertised declarations to their completed proofs (`0 sorry`, zero warnings).
- [`OddPerfectABC.lean`](OddPerfectABC.lean) & [`OddPerfectABC/`](OddPerfectABC/) — standalone dependency closure (`68` author-written modules, `63` actively used by the eight proofs) extracted from [`p-gourseaud/perfect-number`](https://github.com/p-gourseaud/perfect-number), with Euler-uniqueness bridge in `OddPerfectABC.lean`.
- [`comparator.json`](comparator.json) — configuration for `lake comparator`.
- [`formalization.yaml`](formalization.yaml) — Palomar v0.4 metadata including AI-assistance disclosure (Gemini 4 via Antigravity CLI).

## Local Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

`./scripts/verify-comparator.sh` runs the toolchain's `lake comparator` inside a `bubblewrap` (`bwrap`) sandbox over Lean's default kernel as well as `nanoda_bin` and `con-ron`.

## Author & License

- **Author:** Pierre Gourseaud ([ORCID `0009-0007-6909-4737`](https://orcid.org/0009-0007-6909-4737))
- **License:** [Apache License 2.0](LICENSE)
