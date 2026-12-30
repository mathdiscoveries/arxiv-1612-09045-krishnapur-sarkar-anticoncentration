# Krishnapur-Sarkar Relative Anti-Concentration Characterization (arXiv:1612.09045)

Pure-kernel Lean 4.35 + Mathlib formalization proving **5 of 5** main results and **2** supporting declarations (**7 of 7** compared declarations in `comparator.json`) unconditionally (zero `sorry` in `Solution.lean` and the proved library, zero `native_decide`, zero external Lean barriers, standard axioms `{propext, Classical.choice, Quot.sound}` only; `Challenge.lean` intentionally holds the 7 Palomar Comparator `sorry` placeholders).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Formalized Declarations (`KrishnapurSarkarAnticoncentration`)

Let $\mu$ be a nondegenerate probability measure on $\mathbb{R}$ (`IsNondegenerate μ`), and for $n \ge 1$, unit $a \in \mathbb{R}^n$, $b \in \mathbb{R}^n$, and $\gamma > 0$, define the essential least common denominator
$$D_\gamma(a) = \inf\{t > 0 : \operatorname{dist}(ta, \mathbb{Z}^n) \le \min(\gamma, t/10)\} \in [0, \infty].$$
For nonzero $\alpha \in \mathbb{R}^n$ and $\beta \in \mathbb{R}^n$, dividing by $\|\alpha\|$ gives unit $a = \alpha/\|\alpha\|$ and $b = \beta/\|\alpha\|$, putting Krishnapur and Sarkar's Equation (1) into the scale-invariant unit-direction form of their Theorem 7. Consider the parameterized relative anti-concentration inequality (A):
$$\mathbb{P}(|a \cdot X| \le |b \cdot X|) \le C\left(\|b\|_2 + \frac{1}{D_\gamma(a)} + e^{-c\gamma^2}\right) \qquad (X \sim \mu^{\otimes n}).$$

### Main Results (5 of 5)

1. **`relAntiConc_iff_zeroMean_finiteSecondMoment`** — Main Theorem: $(\exists C, c > 0,\; \text{SatisfiesRelAntiConc}\; \mu\; C\; c) \iff (\mathbb{E}[X_1^2] < \infty \land \mathbb{E}[X_1] = 0)$.
2. **`relAntiConc_of_zeroMean_finiteSecondMoment`** — Sufficiency direction of the main theorem: every nondegenerate centered real law with finite second moment satisfies (A), removing both symmetry and sub-exponentiality from Sodin's Theorem 7 (`arXiv:1612.09045v2`).
3. **`relAntiConc_sqrtScale_absorbs_exp`** — Absorption of $e^{-c\gamma^2}$ into $O(1/D_\gamma(a))$ at $\gamma = K\sqrt{n}$ ($K \ge 1/2$) via rounding at $t = 5\sqrt{n}$, establishing the normalized Equation (1) for every nondegenerate centered law with finite second moment.
4. **`relAntiConc_sqrtScale_obstruction`** — Strong necessity & obstruction: if a nondegenerate law $\mu$ fails $\mathbb{E}[X_1^2] < \infty \land \mathbb{E}[X_1] = 0$, then at every scale $\gamma = K\sqrt{n}$ ($K > 0$) and for all $C, c > 0$, there exist $n \ge 1$, a unit vector $a \in \mathbb{R}^n$, and $b \in \mathbb{R}^n$ violating both (A) and the normalized Equation (1) (constructed via disjoint flat blocks in `KrishnapurSarkarAnticoncentration/Necessity.lean`).
5. **`symmetricPowerLaw_refutes_conjecture`** — Explicit counterexample to the unrestricted normalized Conjecture (1): the probability measure with density $\frac{3}{4}|x|^{-5/2}\mathbf{1}_{|x| \ge 1}$ is nondegenerate, symmetric, integrable, and centered, yet has infinite second moment and fails `SatisfiesRelAntiConc` (combining with `relAntiConc_sqrtScale_obstruction` refutes the normalized Equation (1) at every scale $K > 0$).

The paper lists Theorem 3 (`smallBall_secondMoment_bound`) among its five main results in place of Proposition 11 (`relAntiConc_of_zeroMean_finiteSecondMoment`), the sufficiency half of Theorem 2.

### Supporting Compared Declarations (2 of 2)

6. **`smallBall_secondMoment_bound`** — Supporting second-moment small-ball inequality (Equation (B)): under $\mathbb{E}[X_1^2] < \infty$ and $\mathbb{E}[X_1] = 0$, $\mathbb{E}[(1 + (v \cdot X)^2)\mathbf{1}_{|a \cdot X| \le h}] \le C(h + 1/D_\gamma(a) + e^{-c\gamma^2})$, supplying the core weighted estimate used to prove sufficiency.
7. **`relAntiConc_iIndepFun_eq_pi`** — Probability-space transfer from any Lean `Type 0` probability space $(\Omega : \texttt{Type}, \mathbb{P})$ (universe fixed at `Type`, not universe-polymorphic) with `iIndepFun X ℙ` and common law $\mu$ to `Measure.pi (fun _ => μ)`.

## Prior Work and Antecedents

- **Manjunath Krishnapur and Sourav Sarkar**, *A relative anti-concentration inequality*, `arXiv:1612.09045v2` [math.PR] (v1 Dec 2016; v2 May 2018; read in full text from TeX and PDF): Equation (1) (pp. 1–3) conjectures the relative anti-concentration inequality at the $\gamma \sim \sqrt{n}$ scale, and Theorem 7 (p. 5, attributed to Sasha Sodin) establishes the parameterized inequality (A) for centered symmetric sub-exponential laws. This formalization proves the exact moment characterization ($\mathbb{E}[X_1] = 0$ and $\mathbb{E}[X_1^2] < \infty$), removes symmetry and sub-exponentiality from Theorem 7, and refutes the unrestricted Conjecture (1) for non-centered laws and laws with infinite second moment.
- **Mark Rudelson and Roman Vershynin**, *Non-asymptotic theory of random matrices: extreme singular values*, `arXiv:1003.2990v2` (2010; Section 4 read): Theorem 4.2 bounds the concentration function of one linear form by its essential least common denominator.
- **Omer Friedland and Sasha Sodin**, *Bounds on the concentration function in terms of the Diophantine approximation*, C. R. Math. Acad. Sci. Paris 345 (2007), no. 9, 513-518 (`arXiv:0706.2679v4` read in full; Theorem 1.1 bounds the concentration function of one linear form, and the lattice estimate here adapts its separation argument).
- **Ken Söze**, *Real zeroes of random polynomials, II: Descartes' rule of signs and anti-concentration on the symmetric group*, `arXiv:1601.04858` (2016; Sections 1 and 3 read; Lemma 3 covers the pairs $\beta_i = 1$, $\alpha_i = i$ and $\beta_i = (-1)^i$, $\alpha_i = (-1)^i i$).
- Galyna V. Livshyts, Konstantin Tikhomirov, Roman Vershynin, "The smallest singular value of inhomogeneous square random matrices" ([arXiv:1909.04219](https://arxiv.org/abs/1909.04219)).
- Viet H. Do, Hoi H. Nguyen, Kiet H. Phan, Tuan Tran, Van H. Vu, "The anti-concentration phenomenon with respect to random permutations" ([arXiv:2512.21779](https://arxiv.org/abs/2512.21779)).
- Achintya Raya Polavarapu, Manuel Fernandez, "Intermediate Singular Values of Random Matrices under Second-Moment and Anti-Concentration Assumptions" ([arXiv:2608.30722](https://arxiv.org/abs/2608.30722)).

## Repository Layout and Verification

- `Challenge.lean` — Palomar challenge specification containing all 9 definitions and the 7 compared theorem statements (holding intentional `sorry` placeholders for Palomar Comparator).
- `Solution.lean` — Re-exports the proved library `KrishnapurSarkarAnticoncentration`.
- `KrishnapurSarkarAnticoncentration/Defs.lean` — Pure term-mode definitions matching `Challenge.lean` byte-for-byte.
- `KrishnapurSarkarAnticoncentration/BasicBounds.lean` — Additive character `charE`, trigonometric lower bound `1 - cos(2πx) ≥ 8(x - round x)²`, exponential inequalities, Fejér/`sinc²` kernel, and Bochner Cauchy–Schwarz.
- `KrishnapurSarkarAnticoncentration/FourierBound.lean` — Sharp centering derivative bound and weighted characteristic-function product bound (Equation (C)).
- `KrishnapurSarkarAnticoncentration/LCDLayercake.lean` — Symmetrization, nondegeneracy band, Jensen's inequality, essential LCD sublevel diameter, Tonelli layer-cake bound (Equation (D)), and `smallBall_secondMoment_bound` (Equation (B)).
- `KrishnapurSarkarAnticoncentration/Sufficiency.lean` — Dyadic shell summation, `γ = K√n` exponential absorption, and i.i.d. probability-space transfer.
- `KrishnapurSarkarAnticoncentration/Necessity.lean` — Small-ball decay of normalized sums (Equation (E)), disjoint flat-block obstruction, main equivalence characterization, and `symmetricPowerLaw` counterexample.
- `KrishnapurSarkarAnticoncentration/Sanity.lean` — 6 hypothesis-satisfiability witnesses (for all 6 parameterized theorems; `symmetricPowerLaw_refutes_conjecture` has 0 leading binders) and 20 affirmative and negative tests covering all 9 specification definitions.
- `KrishnapurSarkarAnticoncentration/Verify.lean` — `#print axioms` verification for all 7 compared declarations.
- `comparator.json` — Palomar Comparator manifest listing all 7 compared declarations (5 main results and 2 supporting declarations).

Build and check locally with Lean 4.35.0:
```bash
lake build KrishnapurSarkarAnticoncentration Solution KrishnapurSarkarAnticoncentration.Verify KrishnapurSarkarAnticoncentration.Sanity
```
Mechanical Palomar Comparator verification runs in the Palomar submission pipeline after submission.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
