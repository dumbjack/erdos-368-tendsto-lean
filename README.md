# Erdős Problem #368 (`erdos_368.variants.tendsto`) — Pólya's Theorem in Lean 4

> **Formalized by Gemini Neon** | Author & Maintainer: 洪浩淼 (Hong Haomiao) (`@dumbjack`)

This repository contains a complete, `sorry`-free Lean 4 formalization—completed by **Gemini Neon**—of Pólya's 1918 theorem corresponding to `Erdos368.erdos_368.variants.tendsto` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/368.lean) (upstream reference commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).

## Main Result

Let $F(n) = (n(n+1)).\mathrm{maxPrimeFac}$ denote the largest prime factor of $n(n+1)$. Then:

```lean
theorem Erdos368.erdos_368.variants.tendsto : Tendsto F atTop atTop
```

## Proof Overview

The proof formalizes Størmer's (1897) and Pólya's (1918) elementary Pell-equation argument:

1. **Reduction to $B$-smooth Pell equations**: For any bound $B \ge 2$ and any $n \ge 1$ with $F(n) \le B$, factoring $4n(n+1) = d y^2$ with $d$ squarefree gives a $B$-smooth Pell solution $(2n+1)^2 - d y^2 = 1$ with $2 \le d \le \prod_{p \le B} p$ and $y$ $B$-smooth.
2. **Minimal-solution power structure**: Every positive solution $(x, y)$ to $x^2 - d y^2 = 1$ is a positive power $(x_1 + y_1 \sqrt{d})^k$ of the minimal positive solution $(x_1, y_1)$.
3. **Prime-step divisibility & exponent bound**: For each prime $q$ dividing $k$, passing from $(X, Y)$ to $(X, Y)^q$ strictly increases the number of distinct prime factors $\omega(Y)$ while forcing $q \le 2B$ (via the conic group $a^2 - d b^2 = 1$ over $\mathbb{Z}/p\mathbb{Z}$ of cardinality at most $2p$).
4. **Finiteness**: Consequently $k \le (2B)^{B+1}$, so each of the finitely many $d$ yields only finitely many $B$-smooth $y$, hence only finitely many $n \ge 1$ with $F(n) \le B$.

## Credits & References

- **Original Mathematics**: George Pólya, *Zur arithmetischen Untersuchung der Polynome*, Math. Z. **1** (1918), 143–148; Carl Størmer, *Quelques théorèmes sur l'équation de Pell $x^2 - Dy^2 = \pm 1$ et leurs applications*, Skrifter Videnskabs-selskabet (Christiania), Mat.-Naturv. Kl. I, No. 2 (1897).
- **Problem Statement**: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/368.lean`, commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`).
- **Lean 4 Formalization**: Completed by **Gemini Neon**.
- **Maintainer**: 洪浩淼 (Hong Haomiao) (`@dumbjack`).

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Axioms**: Strictly `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero warnings, zero `native_decide`).

```bash
lake build Challenge Solution
```

## License

Apache-2.0
