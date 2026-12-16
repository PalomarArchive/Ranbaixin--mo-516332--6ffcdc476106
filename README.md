# Exact Exceptional-Height Counts at the One-Tenth Cutoff in a Divisor Identity

Let \(b(n,m)\) count the nonnegative integer pairs \((x,y)\) satisfying \(n^2-4y(y+m)=x^2\), and let \(\tau\) count positive divisors. For \(m>1\) with every prime divisor congruent to \(1\bmod4\), this entry counts distinct heights \(n\ge k=\lceil m^2/10\rceil\) where \(\tau(n^2+m^2)\ne2b(n,m)\). [MathOverflow 516332](https://mathoverflow.net/questions/516332/number-of-divisors-of-n2-m2-from-number-of-solutions-to-n2-4yym-x2)

For a positive integer offset \(a\), let \(A_a\) consist of the heights \(n\ge k\) for which \(4a(n+a)+v^2=m^2\) for some odd integer \(0<v<m\). The failure set is exactly \(A_1\cup A_2\) together with the square height \((m^2-1)/2\), above both families. The distinct-height count is \(F=1+|A_1\cup A_2|\), equivalently \(F+|A_1\cap A_2|=1+|A_1|+|A_2|\). For \(a=1,2\), the family size is the number of positive odd integers up to \(\lfloor\sqrt{\max(0,m^2-4a(k+a))}\rfloor\). The family count and the overlap bound \(|A_1\cap A_2|\le\tau(2(m^2+8))\) hold for every positive odd \(m\). At \(m=1\) the same cutoff gives zero failures.

With \(c=(\sqrt{3/5}+\sqrt{1/5})/2\), the bound \(|F-cm|\le 7+\tau(2(m^2+8))\) holds. For each real \(\varepsilon>0\) the error is bounded by \(C_\varepsilon m^\varepsilon\) uniformly over all admissible \(m>1\), including composites. The proof injects the overlap heights into the divisors of \(2(m^2+8)\) and applies a uniform divisor estimate. [Fixed-cutoff proof](exact-tenth.md)

## Relation to earlier work

The prior result verifies the original upper range, the pointwise discrepancy identity and a finite estimate for a general integer cutoff. Its accompanying note already derives a quadratic-cutoff asymptotic on paper. This formalization adapts that argument, proves the exact one-tenth classification and count, and checks the quantitative one-tenth asymptotic in Lean. Equation (53) of MathWorld's *Divisor Function* gives the earlier pointwise discrepancy. [Palomar PALOMAR-2026-12-12-000049 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-12-000049&version=1) · [Pinned v1 note](https://github.com/Ranbaixin/mo-516332/blob/e54e2b3fd69b2e589341c1750a662424e536644a/exceptional-heights.md) · [MathWorld](https://mathworld.wolfram.com/DivisorFunction.html)

## Lean project

`Challenge.lean` states the nine claims with only Mathlib imports. `TenthSolution.lean` implements the same declarations using the frozen one-tenth development. `Solution.lean` carries the earlier prerequisite results used by that development. The single root configuration `comparator-exact-tenth.json` selects the one-tenth declarations. Lean 4.35.0 and the dependencies are pinned by `lean-toolchain` and `lake-manifest.json`.

~~~sh
lake build TenthSolution Challenge
lake comparator --config=comparator-exact-tenth.json --paranoid
~~~

Ranbaixin is the author and responsible maintainer. OpenAI Codex with `gpt-6.3-astra` developed the one-tenth derivation and Lean proofs. `gpt-6.2-sol` performed independent replay, integer regressions, the statement adapter, and release packaging. The formalization is agent-reviewed and awaits editorial evaluation. [Structured metadata](formalization.yaml) · [Apache-2.0](LICENSE)
