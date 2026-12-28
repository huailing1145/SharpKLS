# SharpKLS

Lean 4 formalization of Hermite polynomials, Gaussian Poincaré inequalities,
and higher spectral gaps.

## What is formalized

Let $w(x)=e^{-x^2/2}$, $Z=\sqrt{2\pi}$, and let $He_n$ be the
probabilistic Hermite polynomials
$He_0=1,\ He_1=x,\ He_{n+2}=xHe_{n+1}-(n+1)He_n$.
The project develops the following chain.

| Milestone | Result |
| --- | --- |
| M1–M2 | Hermite recurrence, derivative identities, and the Ornstein–Uhlenbeck eigenvalue equation |
| M3–M4 | Symbolic and real-variable Hermite functions, including $\psi_n'=-\psi_{n+1}$ |
| M5 | Orthogonality: $\int He_nHe_m\,w\,dx=\delta_{nm}n!\sqrt{2\pi}$ |
| M6 | Finite Hermite expansions, Gaussian Poincaré inequality, equality case, and quantitative stability |
| M7 | Completeness in $L^2(\mu_w)$, Hermite Hilbert basis, Parseval, spectral and general Poincaré inequalities |
| M8 | Higher spectral gap for polynomials orthogonal to lower Hermite modes |

The main declarations include:

- `hermitePoly_orthogonal`
- `existsUnique_hermite_expansion`
- `gaussian_poincare_poly`, `gaussian_poincare_poly_eq_iff`, `gaussian_poincare_stability`
- `hermiteBasisVec_orthonormal`, `hermiteBasisVec_orthogonal_eq_bot`, `hermiteHilbertBasis`
- `parseval_hermite`, `variance_parseval_hermite`, `poincare_l2_spectral`
- `gaussian_poincare_general`, `gaussian_poincare_general_smooth`
- `gaussian_higher_spectral_gap`

## Modules

| File | Contents |
| --- | --- |
| [`SharpKLS/Base.lean`](SharpKLS/Base.lean) | Gaussian weight, Hermite polynomials, orthogonality, Hermite expansions |
| [`SharpKLS/Elementary.lean`](SharpKLS/Elementary.lean) | Derivative identities, symbolic Hermite functions, real-variable Hermite functions |
| [`SharpKLS/Spectral.lean`](SharpKLS/Spectral.lean) | Polynomial Poincaré inequality, stability, higher spectral gap |
| [`SharpKLS/General.lean`](SharpKLS/General.lean) | $L^2$ completeness, Hilbert basis, Parseval, general and smooth Poincaré inequalities |
| [`Check.lean`](Check.lean) | Axiom audit for the main declarations |
| [`docs/SharpKLS_M1-M8_proof_notes_zh.md`](docs/SharpKLS_M1-M8_proof_notes_zh.md) | Detailed proof notes in Chinese, organized by milestone |

## Build

The project is pinned to Lean `4.37.1` and Mathlib `v4.37.1`.

```bash
lake exe cache get
lake build
```

Then run the axiom audit:

```bash
lake env lean Check.lean
```

On Windows, use the same commands from PowerShell or Git Bash after installing
[elan](https://github.com/leanprover/elan).

## Verification status

- `lake build` completes successfully in the pinned environment.
- There are no `sorry` or `admit` placeholders in the formalization.
- `Check.lean` checks 29 main declarations; all depend only on the standard
  axioms `propext`, `Classical.choice`, and `Quot.sound`.
- The only build warning is Mathlib's advisory that `Base.lean` is written
  without module-system headers.

## References

The analytic background is the standard theory of Gaussian measure, Hermite
polynomials, and the Ornstein–Uhlenbeck semigroup. The formalization is
self-contained on top of Mathlib.

## License

MIT. See [`LICENSE`](LICENSE).
