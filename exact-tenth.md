# Distinct failures at one tenth

Write \(b(n,m)\) for the number of pairs of nonnegative integers satisfying
\(n^2-4y(y+m)=x^2\). Throughout, \(m>0\) and every prime divisor of \(m\)
is \(1\bmod 4\), so \(m\) is odd. Let \(F(m,k)\) count the distinct integers
\(n\ge k\) for which \(\tau(n^2+m^2)\ne 2b(n,m)\). This is finite by the
original identity above \(m^2/2\). We specialize first to
\(k=\lceil m^2/10\rceil=(m^2+9)\mathbin{\mathrm{div}}10\).
The range \(m=1\) has \(k=1\) and no failures. Take \(m>1\) below.

By the [discrepancy identity](exceptional-heights.md), a failure is exactly a
square norm or an omitted representation \(u^2+v^2=n^2+m^2\) with
\(u\ge0\), \(v\) odd and \(0<v<m\). Indeed the correction for a square is
odd while the omission term is even. Then \(u>n\) in any omission and
\(u\equiv n\pmod2\), so \(u=n+2a\) for a positive integer \(a\).
Conversely each height in
\[
 A_a=\{n\ge k:\exists v\text{ odd},\quad 0<v<m,\quad 4a(n+a)+v^2=m^2\}
\]
gives such a representation. Necessarily \(4ak<m^2\), so only \(a=1,2\)
can occur. All these heights lie strictly below \(s=\lfloor m^2/2\rfloor\)
since \(4(n+1)<m^2\).

At a square norm the gap \(d=\sqrt{n^2+m^2}-n\) is a positive integer
with \(d(2n+d)=m^2\). Thus \(d\mid m^2\) and \(2dk<m^2\), forcing \(d<5\).
Neither 2 nor 3 divides \(m\), leaving only 1. Conversely
\(s=(m^2-1)/2\ge k\) and \(s^2+m^2=(s+1)^2\).
The failure set is therefore \(\{s\}\sqcup(A_1\cup A_2)\). In particular
\[
 F(m,k)+|A_1\cap A_2|=1+|A_1|+|A_2|.
\]
The intersection can be nonempty. For \(m=37,n=159\) the two witnesses
are 27 and 9.

Set \(t=(m-v)/2\). Then \(1\le t\le(m-1)/2\) and \(t(m-t)=a(n+a)\).
Conversely each such \(t\) with \(a\mid t(m-t)\) and \(t(m-t)\ge a(k+a)\)
gives \(n=t(m-t)/a-a\) and \(v=m-2t\). The positive \(v\) is unique at
each height for fixed \(a\), so this is a bijection. For \(a=1,2\)
divisibility is automatic because the two factors have different parity.
For \(R_a=m^2-4a(k+a)\), put \(r_a=\lfloor\sqrt{\max(0,R_a)}\rfloor\).
The admissible coordinates are precisely the positive odds through \(r_a\),
even when \(R_a\le0\), since \(v^2\ge1\). Thus
\[
 |A_a|=\left\lfloor (r_a+1)/2\right\rfloor.
\]
For \(z=m\sqrt{(5-2a)/5}\), one has
\(0\le z^2-\max(0,R_a)\le 4a(a+1)\le24\), hence
\(r_a\le z\le r_a+6\). Since \(2|A_a|\in\{r_a,r_a+1\}\),
the rounding error from \(z/2\) is at most 3.

## A single divisor encodes an overlap

Eliminating \(n\) yields \(2v^2-w^2=m^2+8\) for the two witnesses.
Write \(X=2v,Y=w,Q=2(m^2+8)\). Divide both coordinates by their gcd \(g\)
to get a primitive point \((x,y)\) with \(x^2=2y^2+q\), \(q=Q/g^2\).
A prime dividing both \(y\) and \(q\) would divide \(x\), so
\(r=x/y\bmod q\) exists and \(r^2\equiv2\bmod q\).
Modulo 1 use the unique residue.

For each represented \(q\), fix a primitive reference point \((u,z)\).
Write \(A=xz,B=uy\), and put
\[
 d=\gcd(q,A+qB-B),\qquad e=q/d.
\]
Since \(q\mid(A-B)(A+B)\), cancellation of the gcd gives
\(d\mid A-B\) and \(e\mid A+B\). These are the two choices of sign
relative to \(u/z\). A common prime \(p\mid d,e\) divides \(2xz\)
and \(q\). Since both denominators are units, an odd such prime would
divide \(x\) and therefore \(2y^2\), impossible. If \(p=2\) then
\(4\mid Q\), impossible for odd \(m\). Thus \(\gcd(d,e)=1\).

Assign the divisor \(gd\mid Q\). It recovers \(g=\gcd(gd,Q/(gd))\)
and then \(d,e\). Two points with this divisor have identical slopes
modulo both \(d,e\) and hence modulo \(q\). Equivalently,
\(q\mid xy'-x'y\), giving \(Q\mid XY'-X'Y\).
Both nonnegative products are below \(2m^2<Q\). Equality of the products
and the norm equations imply \(Q(Y'^2-Y^2)=0\), so \(Y=Y'\), and
this determines the height. This proves
\[
 |A_1\cap A_2|\le \tau(Q),\qquad
 |F(m,k)-cm|\le 7+\tau(Q),\quad c=(\sqrt{3/5}+\sqrt{1/5})/2.
\]

For any integer \(j\ge1\) and \(N>0\),
\(\tau(N)^j\le(j^j)^{2^j}N\). In fact \((e+1)^j\le p^e\) at primes
\(p\ge2^j\) by \(e+1\le2^e\). At smaller primes,
\(e+1\le j(\lfloor e/j\rfloor+1)\le j2^{\lfloor e/j\rfloor}\)
gives \((e+1)^j\le j^j p^e\). Multiplication proves the bound.
Taking \(j>2/\varepsilon\) and using \(Q\le18m^2\) gives error
\(O_\varepsilon(m^\varepsilon)\) through all admissible integers,
including composites.

## Formalization

The exact classification and counting statements are proved in [Tenth.lean](Tenth.lean). The injection and divisor bound appear in [TenthOverlap.lean](TenthOverlap.lean). The rounding and uniform subpower error are in [TenthEstimate.lean](TenthEstimate.lean). The compared declarations in [TenthSolution.lean](TenthSolution.lean) use the problem's original integer-pair count and the explicitly defined one-tenth cutoff.
