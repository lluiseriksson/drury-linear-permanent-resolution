# Resolution of Drury's Linear Permanent Conjecture

**Author:** Lluis Eriksson

This repository contains the manuscript and complete computational and formal verification artifacts for the resolution of Stephen W. Drury's linear permanent conjecture (highlighted as an open problem in F. Zhang, *Special Matrices* 4 (2016), 305 to 316; `arXiv:1608.02844v1`, Equation (20)):

$$L(A) := \sum_{k=2}^n |a_{1k}|^2 \operatorname{per}(B_{kk}) \le \operatorname{per}(A) \qquad (A \in \mathcal{H}_n^+).$$

## Main Results

1. **Exact small-dimension theory and universal bounds (Theorem 1.1):** Exact constants $\Gamma_2^{\mathbb{C}} = \Gamma_2^{\mathbb{R}} = \Gamma_3^{\mathbb{C}} = \Gamma_3^{\mathbb{R}} = 1/2$, permanental-adjugate variational characterization, rank-one identity $L(A) = \operatorname{per}(A)/n$, entrywise nonnegative Hermitian cone validity, Lieb upper bound $\Gamma_n^{\mathbb{C}} \le (n-1)/2$, and direct-sum monotonicity.
2. **All-dimension real rank-two spectral barrier (Theorem 1.2):** For every $n \ge 2$ and every real symmetric PSD matrix $A \in \mathcal{S}_n^+$ of rank at most two, $L(A) \le \lambda_{\max}(M_\infty)\operatorname{per}(A)$ with $\lambda_{\max}(M_\infty) < 1$ (hence $L(A) < \operatorname{per}(A)$ whenever $\operatorname{per}(A) > 0$), proved via a Christoffel-Darboux reduction, a Gamma-integral correlation factorization, and Schur's product theorem. An elementary finite-row weighted Schur test gives $\|M_\infty\|_{\ell^2\to\ell^2} < 9/10$; FLINT-Arb $25 \times 25$ block $LDL^T$ + diagonal Schur complement certifies $0.613936 < \lambda_{\max}(M_\infty) < 0.613940$, matching an explicit real rank-two family approaching $(1+\sqrt{7})/6 \approx 0.607625$ as $n \to \infty$.
3. **Unconditional complex rank-two refutation for all $n \ge 15$ (Theorem 1.3):** Explicit rank-two roots-of-unity family $A_{n,7}$ with exact reduced ratio $8479/8355$ at $n = 15$, degree-7 all-$n \ge 15$ polynomial positivity certificate, and exact Gaussian-integer witness $A_{132}^{\mathbb{Z}[i]}$.
4. **Unconditional logarithmic unboundedness over $\mathbb{C}$ (Theorem 1.4):** $\Gamma_n^{\mathbb{C}} \ge \lfloor \frac{1}{2}\log_2(n/16)\rfloor / (50 e^{9/4}) = \Omega(\log n)$ for all $n \ge 64$ via a finite-dimension to Bargmann-Fock comparison lemma and a dyadic circle construction.
5. **Unconditional real rank-three refutation for all $n \ge 73$ (Theorem 1.5):** Explicit integer rank-three PSD witness $A_{73}^{\mathbb{R}} \in \mathbb{Z}^{73\times 73}$ with ratio $1.0059169\dots > 1$ and degree-28 polynomial positivity certificate for all $n \ge 73$, proving that rank two is the sharp rank threshold over $\mathbb{R}$.

## Verification Layers

| Layer | Command | Description |
| :--- | :--- | :--- |
| Zero-float AST audit | `python verify/check_ast.py` | Verifies 0 float literals, 0 `float()` calls, 0 forbidden imports in `verify_zero_float.py`. |
| Exact & interval-arithmetic | `python verify/verify_zero_float.py` | Exact `int`/`Fraction`/SymPy + 50-digit `python-flint` (`arb`/`acb`) verification of all 5 theorems, exporting `verify/constants_verified.json`. |
| 50-digit arbitrary precision | `python verify/hp_check.py` | Independent 50-digit `mpmath` cross-check of eigenvalues and ratios (`HP_ALL_PASS`). |
| Adversarial test suite | `pytest -W error -v` | 12 tests including 5 adversarial negative controls. |
| Lean 4.36.0 (`Init`-only) | `cd lean && lake build && python check_axioms.py` | Pure `Init`-only Lean 4.36.0 (`-DwarningAsError=true`), 0 `sorry`/`admit`/`native_decide`, all 18 theorems with standard axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$. |

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`: Full manuscript and compiled PDF.
- `verify/`: Zero-float AST checker, exact/interval verifier, 50-digit `mpmath` cross-checker, and `constants_verified.json`.
- `tests/`: Pytest suite with adversarial negative controls.
- `lean/`: Pure `Init`-only Lean 4.36.0 formalization (`DruryPermanent/*`, `AuditAxioms.lean`, `check_axioms.py`).

## License

MIT License (see `LICENSE`).
