# Exceptional heights for every positive quadratic cutoff

Let $b(n,m)$ count nonnegative integer pairs $(x,y)$ with $n^2-4y(y+m)=x^2$, and let $\tau$ count positive divisors. Fix a real $\lambda>0$ and write $k=\lceil\lambda m^2\rceil$. Let $F$ count **distinct** integers $n\ge k$ for which $\tau(n^2+m^2)\ne2b(n,m)$. We take $m>0$ with every prime divisor congruent to $1\bmod 4$.

The Lean proof gives an explicit error of order $m^{2/3}$ for each fixed $\lambda$. The coefficient may depend on the prime factors of $m$. In particular, for $1/24\le\lambda<1/20$ the limits of $F/m$ along $m=13^j$ and $m=5^j$ differ by $\sqrt{1-20\lambda}/10$, with the former larger.

## The estimate

Set
$$
B=\left\lceil\frac1{4\lambda}\right\rceil-1,\qquad
C=\left\lceil\frac1{2\lambda}\right\rceil-1,\qquad
E=\frac{B(B+3)}2.
$$
For $a\ge1$, let $r_m(a)$ count the classes $t\bmod a$ with $a\mid t(m-t)$. With $s=\nu_p(m)$ in each local factor, put
$$
r_m(a)=\prod_{p^e\parallel a}
\begin{cases}
p^{\lfloor e/2\rfloor}& e\le 2s,\\
2p^s& e>2s,
\end{cases}
\qquad T=\frac m2\sum_{a=1}^B\frac{r_m(a)}a\sqrt{1-4a\lambda}.
$$
The empty product at $a=1$ equals one. The residue formula is valid for every positive $m$, including even $m$.

For every integer $h\ge1$ with $Bh^3<m$, the proof gives
$$
|F-T|\le E+C+2B^2(\lfloor m/h\rfloor+1).
$$
In particular, for $m>B+1$,
$$
|F-T|^3\le 64(B+1)(E+C+2B^2)^3m^2.
$$
Thus for each $\varepsilon>0$ there is a threshold beyond which $|F-T|\le\varepsilon m$ uniformly over the indicated $m$. The statement allows $T/m$ to vary with $m$.

## Proof

For each positive offset $a$, collect heights $n\ge k$ in $A_a$ if
$4a(n+a)+v^2=m^2$ for some positive odd $v<m$. The [earlier counting theorem](BaseSolution.lean) compares $F$ with $S=\sum_{a=1}^B|A_a|$. The bounds $m^2\le4(B+1)k$ and $m^2\le2(C+1)k$ follow from the ceiling definitions. At most $C$ square norms contribute outside the union. For $h$ as above, the [geometric intersection bound](SmallCoordinate.lean) gives
$$
F\le S+C,\qquad S\le F+2B^2(\lfloor m/h\rfloor+1).
$$

**Counting a single family.** For odd $m$ and any integer $k\ge0$, the substitution $t=(m-v)/2$ gives $t(m-t)=a(n+a)$. The [existing bijection](SmallCoordinate.lean) counts one height per qualifying $t$. Write
$$
R=\max(0,m^2-4a(k+a)),\quad
\ell=\left\lfloor\frac{\lfloor\sqrt R\rfloor+1}{2}\right\rfloor,\quad
u=\lfloor m/2\rfloor+1-\ell.
$$
A positive odd $v$ must satisfy $v^2\le R$. The possible $t$ before the divisibility test form $[u,u+\ell)$, empty when $R=0$. With $P$ the accepted residues, let $H(u,l)$ count $0\le i<l$ such that $(u+i)\bmod a\in P$. Writing $\ell=qa+j$ with $0\le j<a$ gives
$$
|A_a|=q r_m(a)+H(u,j).
$$
The signed product in [ResidueCRT.lean](ResidueCRT.lean) permits representatives exceeding $m$. The new proof reduces the divisibility test modulo $a$ before using this product formula.

**Sharp interval discrepancy.** For any $P\subseteq\{0,\ldots,a-1\}$ of size $r$, the last $j$ terms hit distinct residues. Thus $x=H(u,j)$ satisfies $x\le r$, $x\le j$, and $j-x\le a-r$. These imply
$$
x-jr/a\le x(1-r/a)\le r(a-r)/a,\qquad
jr/a-x\le(j-x)r/a\le r(a-r)/a.
$$
The same bound holds for the entire interval. Taking $P=\{0,\ldots,r-1\}$, $u=0$ and $l=r$ attains it.

**Rounding and summing.** For $k=\lceil\lambda m^2\rceil$, write $z=m\sqrt{\max(0,1-4a\lambda)}$ and $d=\lfloor\sqrt R\rfloor$. Then
$d^2\le z^2\le(d+1)^2+4a(a+1)\le(d+2a+2)^2$ and $d\le2\ell\le d+1$. Hence $|\ell-z/2|\le a+1$, even for offsets beyond $B$. The interval estimate gives
$$
\left||A_a|-\frac{z r_m(a)}{2a}\right|
\le\frac r a(a-r)+\frac r a(a+1)
\le a+1
$$
since the slack is $(1-r/a)(a+1-r)$. Summation gives $|S-T|\le E$, yielding the distinct-height estimate.

**Removing the block parameter.** For $D=B+1<m$, take the least $h$ with $m\le D(h+1)^3$. Then $h\ge1$, $Dh^3<m$, and $m\le8Dh^3$. For $x=\lfloor m/h\rfloor+1$, one has $xh\le2m$. Thus $x^3m\le8D(xh)^3\le64Dm^3$. Cubing $|F-T|\le(E+C+2B^2)x$ gives the bound above.

**Two subsequences.** For $1/24\le\lambda<1/20$, exactly five offsets occur in the sum. The first four weights agree with $r_1(a)$ along both sequences. For $j\ge1$, the fifth weight is two at $13^j$ and one at $5^j$. The normalized errors tend to zero. Each limit therefore equals the common first four terms of $T/m$ plus its fifth weight times $\sqrt{1-20\lambda}/10$.

## Scope and sources

* [MathOverflow question 516332](https://mathoverflow.net/questions/516332) by user600777 asks about $n>\lfloor m^2/2\rfloor$. [Answer 516333](https://mathoverflow.net/a/516333) by **that is** suggests completing the square and using Gaussian integers. [MathWorld, Divisor Function, equation (53)](https://mathworld.wolfram.com/DivisorFunction.html) records the earlier pointwise discrepancy.
* [PALOMAR-2026-12-12-000049 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-12-000049&version=1) supplies the original Lean identity and a geometric count. Its [mathematical note, equation (3)](https://github.com/Ranbaixin/mo-516332/blob/e54e2b3fd69b2e589341c1750a662424e536644a/exceptional-heights.md) already derives the general asymptotic on paper.
* [PALOMAR-2026-12-19-000085 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000085&version=1) gives a sharper Lean error at $\lambda=1/10$, with the [same ceiling convention](https://github.com/Ranbaixin/mo-516332/blob/ffd0d66f2ddf180ddc6f059ee0880a80447f374a/Tenth.lean). It proves an exact classification and a subpower error at that fixed cutoff.
* The [general-cutoff supplement](https://github.com/Ranbaixin/mo-516332/blob/5d372fcc513ce274929d10d981555e074714c7fd/general-cutoffs.md) adds the local-factor and CRT proofs, and presents the interval, overlap and two-subsequence arguments on paper. This package connects the local factors to the actual height count in Lean and proves the quantitative geometric estimate and the two limits. The stronger $O_{\lambda,\varepsilon}(m^\varepsilon)$ general error still requires the modular overlap argument from that supplement. No priority claim is made.

## Checking the statements

[Challenge.lean](Challenge.lean) contains Mathlib-only specifications with deliberate theorem placeholders. [Solution.lean](Solution.lean) proves the same statements without importing the challenge. The [configuration](comparator-general.json) lists the declarations under `Mo516332.General`. The earlier `Solution.lean` is preserved as [BaseSolution.lean](BaseSolution.lean). The other reused Lean modules are unchanged. Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` are pinned.

~~~sh
lake build Challenge Solution
lake env leanchecker --verbose Solution
lake comparator --config=comparator-general.json --paranoid
~~~

Ranbaixin is the author and responsible maintainer. OpenAI Codex assisted with the mathematical derivation, Lean proofs, tests and exposition. This draft has not been peer reviewed. [Metadata](formalization.yaml) · [Apache-2.0](LICENSE)
