# Sums of Squares for Convex Quinary Quartics and Ternary Octics

Kangsu Kim · KΛRMA Research · ORCID 0009-0003-3133-8151 · KARMA082@proton.me

Version 1.0.2 · 2026-12-30 · [Concept DOI](https://doi.org/10.5281/zenodo.25673474)

We prove that every convex quartic form in at most five real variables is a sum of squares of quadratic forms and that every convex octic form in three real variables is a sum of squares of quartic forms. For a convex quartic F and a quadratic form q with q² ≤ F, the difference F − q²/295 is also a sum of squares. Writing (n, 2d) for the number of variables and the degree, these are the cases (5,4) and (3,8), which Mao and Wang (arXiv:2612.18636, Remark 6.2) list together with (4,6) as “the next unexplored low-dimensional cases”. The case (4,6) is proved in https://doi.org/10.5281/zenodo.25703147. For quartics we normalize a polarization tensor and construct a Gram form that allows subtraction of a controlled square. For octics we interpolate a square root at one complex point and deform extreme Hankel rays to weighted evaluations on twelve or thirteen points.

## Proofs and verification

For (5,4), Lean 4.35.0 with Mathlib v4.35.0 formalizes the full real theorem, including the margin 1/295. Lean 4.37.1 also formalizes the quartic integer inequality without Mathlib or axioms. The octic theorem is proved in Sections 4 to 8. Lean 4.37.1 checks integer versions of five algebraic steps of that proof, the three cases of Lemma 2, the superadditivity and the bound for (Re w)² in Lemma 4, and the curl identity of Section 7, without Mathlib or axioms.

AI-assisted research disclosure: Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.

See the [PDF](MANUSCRIPT.pdf), the [Markdown manuscript](MANUSCRIPT.md) or its [LaTeX source](MANUSCRIPT.tex). Sections 2 and 3 prove Theorem 1. Sections 4 through 8 prove Theorem 2. Both include singular forms.

* In lean_quartic54_real the module ConvexQuartic54 proves convex_quartic_sos and convex_quartic_sub_sq_sos. Its 81 theorems and lemmas use only the standard axioms propext, Classical.choice and Quot.sound. The theorem core_fails_six shows that Lemma 1 stops at five variables: for F = |v|⁴ + 6|v|²|w|² + |w|⁴ with v, w in ℝ³ and A = diag(1,1,1,−1,−1,−1), the left side 118 T(A,A) + 29 T(I,A²) equals −132. For singular quartics, Lean uses induction on the number of variables by removing a zero direction, while Section 3 uses a limit.
* In lean_quartic54_core_axiom0, Quartic.core_ineq_5 proves the inequality 118 T(A,A) + 29 T(I,A²) ≥ 0 of Lemma 1 for symmetric integer tensors T with T(x,x,y,y) ≥ 0 at all integer vectors x, y and for diagonal matrices A with entries ±a², a an integer. Quartic.best_integer_5 shows that 29 is the smallest integer that works with 118.
* In lean_octic38_core_axiom0, five theorems check integer versions of steps in the octic proof.
  - Octic.pillar1: the indefinite case of Lemma 2. It also shows that convexity is needed: the nonnegative form s⁶(2s − 3t)² is not convex, and a functional in the dual cone takes the value −996 on it.
  - Octic.pillar2: the definite case, using an identity that writes 21420(s² + t²)⁴ as a positive combination of eighth powers of 12 linear forms.
  - Octic.pillar3: the rank-one case with the coefficients −5 and 16.
  - Octic.pillar4: the superadditivity of √(a² − b²) and the bound for (Re w)² in Lemma 4.
  - Octic.pillar5: the identity x × (∇ × g) = −5g for quartic triples with x · g = 0.

  Octic.octic38_core combines the three cases of Lemma 2 for integer data when the discriminant of the quadratic zero is plus or minus a square. Octic.best_const shows that 16 f₀f₂ ≥ c f₁² suffices in the indefinite case exactly for c ≥ 6, and convexity gives c = 7.

## Reproduction

From the unpacked root, use Python 3.10 or later with the standard library.

~~~sh
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
~~~

The first command checks the source manifest and integer identities, including evaluation ranks in both models. It exits with 0. The second changes a coefficient and exits with 1. These finite tests supplement the proofs.

With Elan installed, enter each Lean directory separately. In lean_quartic54_real first obtain the pinned dependencies.

~~~sh
lake update
lake exe cache get
~~~

In each directory run

~~~sh
lake build
lake env lean -j1 AxiomCheck.lean
~~~

In lean_quartic54_real also run

~~~sh
lake env leanchecker -v ConvexQuartic54
~~~

The two integer projects each include their arithmetic dependencies. The real proof uses Mathlib. Lean and Python code and build files are under the MIT License. The text is licensed under CC BY 4.0.

## Related work

Hilbert [9] proved that every nonnegative form in n variables of degree 2d is a sum of squares exactly when n ≤ 2, 2d = 2 or (n, 2d) = (3,4). Parrilo asked in 2007 whether every convex form is a sum of squares. Blekherman [10] proved that for each fixed degree 2d ≥ 4 there are convex forms in sufficiently many variables that are not, and Saunderson [7] constructed a convex quartic in 272 variables that is not. In low dimensions El Khadir [2] settled (4,4), and Zhu, Wei, Zou and Nie [8] and Mao and Wang [1] settled (3,6). Theorems 1 and 2 settle (5,4) and (3,8), two of the three cases listed in [1, Remark 6.2]. The third, (4,6), is settled in [11].

[1] Y. Mao and J. Wang. [Every Convex Ternary Sextic Is a Sum of Squares](https://arxiv.org/abs/2612.18636). arXiv:2612.18636

[2] B. El Khadir. [On Sum of Squares Representation of Convex Forms and Generalized Cauchy-Schwarz Inequalities](https://arxiv.org/abs/1909.07546). arXiv:1909.07546

[3] G. Blekherman. [Positive Gorenstein Ideals](https://arxiv.org/abs/1203.3775). arXiv:1203.3775

[4] G. Blekherman and R. Sinn. [Extreme Rays of Hankel Spectrahedra for Ternary Forms](https://arxiv.org/abs/1406.1873). arXiv:1406.1873

[5] T. Kowalczyk and J. Vill. [On Higher Pythagoras Numbers of Real Polynomial Rings](https://arxiv.org/abs/2311.07356). arXiv:2311.07356

[6] A. A. Ahmadi and P. A. Parrilo. [A Complete Characterization of the Gap between Convexity and SOS-Convexity](https://arxiv.org/abs/1111.4587). arXiv:1111.4587

[7] J. Saunderson. [A convex form that is not a sum of squares](https://arxiv.org/abs/2105.08432). arXiv:2105.08432

[8] W. Zhu, J. Wei, K. Zou and P. Nie. [Convex Ternary Sextics and a Counterexample to Blekherman's Conjecture 7.3](https://github.com/erenup/convex-ternary-sextics-sos). GitHub, 2026.

[9] D. Hilbert. Über die Darstellung definiter Formen als Summe von Formenquadraten. Math. Ann. 32 (1888), 342–350.

[10] G. Blekherman. Convex Forms that are not Sums of Squares. arXiv:0910.0656 (2009).

[11] K. Kim. Convex Quaternary Sextics Are Sums of Squares. KΛRMA Research, 2026. doi:10.5281/zenodo.25703147.

## Contact

If you build on these results, please cite this release and let us know: https://thebenchmarque.com/karma-research#krForm
