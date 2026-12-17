# Local factors for exceptional heights at a fixed positive cutoff

**Maintained by Ranbaixin.** Prepared with assistance from OpenAI Codex in the mathematical derivation, Lean proofs and exposition. This research supplement has not been peer reviewed.

The [earlier note](https://github.com/Ranbaixin/mo-516332/blob/e54e2b3fd69b2e589341c1750a662424e536644a/exceptional-heights.md) already proves the general asymptotic on paper in equation (3), including the modular bound on overlaps. The [one-tenth version](exact-tenth.md) formalizes a sharper result at that cutoff and retains the [earlier note](exceptional-heights.md). Here we evaluate every coefficient, including when the offset shares factors with $m$, and give explicit error bounds connecting the Lean residue counts to the earlier argument. We use the existing solution of the original question and make no claim of priority.

## Counting distinct heights

Let $m$ be a positive integer with all prime divisors congruent to $1\bmod 4$. Write $b(n,m)$ for the number of nonnegative integer pairs $(x,y)$ satisfying $n^2-4y(y+m)=x^2$, and $\tau(N)$ for the number of positive divisors of $N$. In [MathOverflow 516332](https://mathoverflow.net/questions/516332/number-of-divisors-of-n2-m2-from-number-of-solutions-to-n2-4yym-x2/516333), user600777 asked about the identity $\tau(n^2+m^2)=2b(n,m)$ for $n>\lfloor m^2/2\rfloor$. The reply by **that is** suggested completing the square and using Gaussian integers.

Fix a real $\lambda>0$ and set $k=\lceil\lambda m^2\rceil$. Let $F(m,k)$ count the **distinct** integers $n\ge k$ where the identity fails. Put

$$
B=\left\lceil\frac{1}{4\lambda}\right\rceil-1,\qquad
C=\left\lceil\frac{1}{2\lambda}\right\rceil-1,\qquad
r_m(a)=\#\{t\bmod a:\ t(m-t)\equiv0\pmod a\}.
$$

For every $\varepsilon>0$, as $m$ tends to infinity through the indicated integers,

$$
F(m,k)=m\,c_\lambda(m)+O_{\lambda,\varepsilon}(m^\varepsilon),
\qquad
c_\lambda(m)=\frac12\sum_{a=1}^B \frac{r_m(a)}a\sqrt{1-4a\lambda}.
$$

The coefficient can vary with $m$. For **all** positive integers $m,a$, including even ones, its residue count is given by

$$
r_m(a)=\prod_{p^e\parallel a}
\begin{cases}
p^{\lfloor e/2\rfloor} & e\le 2\nu_p(m),\\
2p^{\nu_p(m)} & e>2\nu_p(m).
\end{cases}
$$

Here $p^e\parallel a$ runs over the exact prime powers with $e\ge1$, and $r_m(1)=1$.

### Proof of the local formula

Take $s=\nu_p(m)$. If $e\le 2s$, let $h=\lceil e/2\rceil$. Multiples of $p^h$ work since $p^h\mid m$. Otherwise $t$ and $m-t$ have the same valuation below $h$, so their product has valuation less than $e$. This gives $p^{e-h}$ residues.

If $e>2s$, a solution must have $p^s$ dividing both factors, since otherwise their valuations coincide below $s$. After division by $p^s$ their sum is a unit modulo $p$, so one of them must absorb the full remaining power $p^{e-2s}$. Equivalently, $t$ is $0$ or $m$ modulo $p^{e-s}$. These classes are disjoint since $e-s>s$, and each has $p^s$ lifts modulo $p^e$. The Chinese remainder theorem gives the product.

## From a full period to a truncated interval

For $N=n^2+m^2$, let $L$ count integer representations $u^2+v^2=N$ with $u\ge0$ and $0<v<m$ odd. We use the [earlier discrepancy identity](Solution.lean), also recorded in [MathWorld, equation (53)](https://mathworld.wolfram.com/DivisorFunction.html),

$$
\tau(N)-2b(n,m)=2L-\mathbf1_{\{N\text{ is a square}\}}.
$$

Thus a failure occurs exactly when $L>0$ or $N$ is square, even if both occur. For a square, $d=\sqrt N-n$ satisfies $m^2=d(2n+d)>2dk$. Hence $1\le d<1/(2\lambda)$, giving at most $C$ heights since $d$ determines $n$.

In a counted representation $u>n$ and $u\equiv n\pmod2$, so $u=n+2a$ with $a\ge1$. Its height belongs to

$$
A_a=\{n\ge k:\ 4a(n+a)+v^2=m^2\text{ for some odd integer }0<v<m\}.
$$

Conversely each such witness gives a representation, and $4ak<m^2$ forces $1\le a\le B$. Both cutoff bounds exclude equality. For $\lambda\ge1/2$ there are no failures. For $m=1$ the original range already covers every $n\ge k$.

Fix $1\le a\le B$. Substituting $t=(m-v)/2$ gives $t(m-t)=a(n+a)$. Thus $|A_a|$ counts the integers $1\le t\le H=(m-1)/2$ satisfying

$$
t(m-t)\ge a(k+a),\qquad a\mid t(m-t).
$$

Indeed these conditions recover $n=t(m-t)/a-a$, and $v>0$ is unique for given $a,n$. Put

$$
R=\max(0,m^2-4a(k+a)),\qquad
\ell=\left\lfloor\frac{\sqrt R+1}{2}\right\rfloor,\qquad
z=m\sqrt{1-4a\lambda}.
$$

Before the divisibility test, the possible $v$ are the positive odds up to $\sqrt R<m$. Clipping at zero gives no spurious point since $v^2\ge1$. The $t$ therefore form exactly the $\ell$ consecutive integers starting at $u_0=H+1-\ell$, including the empty case. Since $0\le k-\lambda m^2<1$,

$$
0\le z^2-R\le4a(a+1),\qquad
|\ell-z/2|\le\tfrac12+\sqrt{a(a+1)}\le a+1.
$$

The second inequality uses $(z-\sqrt R)^2\le z^2-R$ and rounding to the nearest integer.

Let $S$ be the admissible residues in $\{0,\ldots,a-1\}$ and $r=|S|=r_m(a)$. Write $\ell=ha+j$ with $0\le j<a$. Each full block covers all residues once. The exact count is

$$
|A_a|=hr+\#\{0\le i<j:\ (u_0+i)\bmod a\in S\}.
$$

Each residue occurs $h$ or $h+1$ times, within one of $\ell/a$. Counting the $a-r$ excluded residues gives $\bigl|\,|A_a|-\ell r/a\bigr|\le a-r$. Consequently

$$
\left|\,|A_a|-\frac{zr}{2a}\right|
\le a-r+\frac ra(a+1)\le a+1.
$$

## Overlaps and the total error

For $1\le a<b\le B$, let $v,w$ witness the same height in $A_a,A_b$. Eliminating $n$ gives

$$
X^2-DY^2=Q,\qquad X=bv,\quad Y=w,\quad D=ab,\quad Q=b(b-a)(m^2+4ab).
$$

Write $g=\gcd(X,Y)$, $x=X/g$, $y=Y/g$ and $q=Q/g^2$. Since $x^2-Dy^2=q$, any prime dividing both $y$ and $q$ would also divide $x$, contradicting coprimality. Thus $x/y\bmod q$ is defined and is a square root of $D$, with a single residue when $q=1$. Two points with the same $g$ and root satisfy $q\mid xy'-x'y$, hence $Q\mid XY'-X'Y$. Both products are positive and below $bm^2\le Q$, so they coincide. Squaring and using the norm equations gives $Q(Y'^2-Y^2)=0$. Hence $Y=Y'$, which determines the height.

For a prime power $p^e\parallel q$ put $s=\nu_p(D)$. If $e\le s$, the roots are the multiples of $p^{\lceil e/2\rceil}$, numbering $p^{\lfloor e/2\rfloor}$. If $e>s$, a root requires $s=2t$ and has valuation $t$. Dividing the root by $p^t$ leaves a unit root of $D/p^{2t}$ modulo $p^{e-2t}$, each with $p^t$ lifts modulo $p^{e-t}$.

For any two such unit roots modulo $p^h$, the product of their sum and difference vanishes modulo $p^h$. At odd $p$ at most one factor is divisible by $p$, giving at most two roots by comparison with one fixed root. At $2$ one factor is $2\bmod4$, so for $h\ge2$ the roots agree up to sign modulo $2^{h-1}$, giving at most four roots. For $h=1$ there is only one odd residue. Thus the Chinese remainder theorem bounds the total by $K_D2^{\omega(q)}$, where $\omega$ counts distinct prime divisors and

$$
K_D=2\prod_{p\mid D}p^{\lfloor\nu_p(D)/2\rfloor}.
$$

The initial factor $2$ allows for the extra unit roots at $2$. Summing over $g$ gives

$$
|A_a\cap A_b|\le K_D\sum_{g^2\mid Q}2^{\omega(Q/g^2)}=K_D\tau(Q).
$$

Indeed each $p^e\parallel Q$ contributes two for every positive residual exponent $e-2i$ and one for zero, totaling $e+1$.

At a height of multiplicity $j\ge1$ the overcount $j-1$ is at most $\binom j2$. Adding the possible square heights and summing the interval errors therefore gives

$$
|F(m,k)-m\,c_\lambda(m)|
\le C+\frac{B(B+3)}2+
\sum_{1\le a<b\le B}K_{ab}\,\tau\!\left(b(b-a)(m^2+4ab)\right).
$$

For integers $J,N\ge1$ the [divisor estimate](TenthEstimate.lean) gives $\tau(N)^J\le (J^J)^{2^J}N$. Choose $J>2/\varepsilon$. Each $Q=O_{a,b}(m^2)$, so the finite sum is $O_{\lambda,\varepsilon}(m^\varepsilon)$, as asserted.

### When the coefficient changes

At $\lambda=1/10$ we recover $(\sqrt{3/5}+\sqrt{1/5})/2$ since $r_m(2)=2$. For $\lambda\ge1/20$ every contributing $a$ is at most four and coprime to the permitted $m$, so $r_m(a)=2^{\omega(a)}$. For $1/24\le\lambda<1/20$ exactly one more offset enters. Now $r_m(5)$ is one if $5\mid m$ and two otherwise. Taking $\varepsilon=1/2$ shows that the limits of $F(m,k)/m$ along $m=13^j$ and $m=5^j$ differ by $\sqrt{1-20\lambda}/10$.

## What Lean verifies

* [LocalFactor.lean](LocalFactor.lean) proves `mem_localResidues` and `local_count`. The former identifies the natural-number test with divisibility of the signed integer polynomial, including representatives $t>m$. [ResidueCRT.lean](ResidueCRT.lean) proves `residue_crt`, `residue_product` and the full formula `Mo516332.Tenth.residue_formula`.
* The base project provides the [discrepancy](Solution.lean), [integer family count and square bound](SmallCoordinate.lean), [uniqueness after cross-multiplication](Conic.lean), and [strict offset and divisor estimates](TenthEstimate.lean). The [Comparator configuration](comparator-exact-tenth.json) still selects only the nine [one-tenth declarations](TenthSolution.lean).
* The interval and rounding bounds, general modular root count for the overlap equation, summation over $g$, general asymptotic and example above are paper arguments.

With the pinned Lean toolchain and Mathlib available, run the two supplementary targets explicitly from the repository root.

~~~sh
lake build LocalFactor ResidueCRT
lake env leanchecker --verbose LocalFactor ResidueCRT
~~~
