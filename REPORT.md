# On high moments of partition ranks

Let \(p(t)\) be the partition number, with \(p(0)=1\) and \(p(t)=0\) for \(t<0\). Put \(D(t)=p(t)-p(t-1)\) and \(B=\pi\sqrt{2/3}\). For \(m\ge1\), \(n\ge2\), and Garvan's \(j\)-rank, the partial theta identity is
\[
 N_j(m,n)=\sum_{s\ge1}(-1)^{s-1}
 \{p(n-sm-Q_j(s))-p(n-sm-Q_j(s)-s)\},
 \qquad Q_j(s)=(j-1)s^2+\binom{s}{2}.
\]
The cases \(j=1,2\) give the crank and the Dyson rank. [Zhou, Proposition 2.1](https://arxiv.org/pdf/1803.11081)

## 1. The interior saddle

**Theorem.** Write \(A_{j,r}(n)=\sum_{m\ge1}m^rN_j(m,n)\). Suppose \(c_n=r/\sqrt n\to c>0\) and \((j-1)/\sqrt n\to b\ge0\). Let \(u(c)\) be the maximizer of
\[
 \phi_c(x)=c\log x+B\sqrt{1-x},\qquad 0<x<1 ,
\]
and set \(K(c)=c/u(c)^2+B/(4(1-u(c))^{3/2})\). Then
\[
 \frac{A_{j,r}(n)}{A_{1,r}(n)}\longrightarrow
 \exp\!\left(-\frac{bB}{2\sqrt{1-u(c)}}\right).
\]
With law proportional to \(m^rN_j(m,n)\), \((M-nu(c_n))/n^{3/4}\) converges to the centered normal law of variance \(1/K(c)\), with convergence of all fixed moments. For fixed \(j\),
\[
 \sqrt n\left(1-\frac{A_{j,r}(n)}{A_{1,r}(n)}\right)
 \longrightarrow \frac{(j-1)B}{2\sqrt{1-u(c)}}.
\]

**Proof.** Set \(t=n-m\) and \(h=j-1\). On any compact subinterval of \(0<m/n<1\), the \(s=1\) summand is \(D(t-h)\) and the remaining summands have total absolute value at most \(n p(n-2m)\). Comparing the square roots in their exponents shows that the latter is \(O(e^{-a\sqrt n})D(t-h)\), uniformly there. Rademacher's first term gives \(D(t)\sim B e^{B\sqrt t}/(8\sqrt3\,t^{3/2})\). More precisely, the difference of the first Rademacher term at \(t\) and \(t-1\) has logarithmic derivative \(B/(2\sqrt t)+O(t^{-1})\) and approximates \(D(t)\) with exponentially small relative error. Integrating the logarithmic derivative gives, uniformly on the same compact intervals,
\[
 \frac{D(t-h)}{D(t)}
 =\exp\!\left(-\frac{hB}{2\sqrt t}
             +O\!\left(\frac{h}{t}+\frac{h^2}{t^{3/2}}\right)\right)
  \left(1+O(e^{-a\sqrt n})\right).
\]
For fixed \(h\) the ratio is \(1-hB/(2\sqrt t)+O(n^{-1})\). [Rademacher](https://doi.org/10.1073/pnas.23.2.78) · [Zhou, Lemma 2.2](https://arxiv.org/pdf/1803.11081)

The bound \(N_j(m,n)\le n p(n-m)\) and \(p(t)\ll e^{B\sqrt t}\) give a polynomial multiple of \(e^{\sqrt n\phi_{c_n}(m/n)}\) after division by \(n^r\). The phase has a unique stationary point \(u(c_n)\), since its derivative decreases strictly from \(+\infty\) to \(-\infty\). Its negative second derivative there is \(K(c_n)\). The strict maximum and \(\phi_c(x)\to-\infty\) at zero give an exponential gap outside a fixed interior neighborhood of \(u(c_n)\). A summand at a nearest integer to \(nu(c_n)\) supplies a lower bound of the size of the maximum up to a polynomial factor, so the tails are exponentially small relative to the total mass.

In the interior put \(x=u(c_n)+n^{-1/4}y\). Taylor expansion, centered at \(u(c_n)\) for every \(n\), gives an exponent difference tending to \(-K(c)y^2/2\) uniformly on compact \(y\)-intervals. The amplitude is asymptotic, up to a factor independent of \(x\), to
\[
 (1-x)^{-3/2}\exp\!\left(-\frac{bB}{2\sqrt{1-x}}\right).
\]
The uniform negative upper bound on the second derivative in the interior neighborhood gives Gaussian domination. Riemann sums of mesh \(n^{-3/4}\), also with any fixed power of \(y\) inserted, give the normal law and moment convergence. Averaging the uniform ratio \(D(t-h)/D(t)\) against the crank weights gives both ratio limits.

## 2. The endpoint law

**Theorem.** Put \(L=n-j+1\) and suppose \(L/n\to\lambda>0\). On the positive ranks give weight \(w(m)N_j(m,n)\). For \(w(m)=m^r\) with \(r/n\to\alpha>0\), put \(q=e^{-\alpha/\lambda}\). For
\[
 w(m)=\binom{m+k}{2k}+\binom{m+k-1}{2k},\qquad k/n\to\alpha\in(0,\lambda),
\]
put \(q=(\lambda-\alpha)/(\lambda+\alpha)\). In both cases the law of \(L-M\) tends to
\[
 \Pr(L-M=d)\longrightarrow D(d)q^d\prod_{\ell\ge2}(1-q^\ell)
 \qquad(d\ge0).
\]
All fixed moments converge, and the limiting mean is \(\sum_{\ell\ge2}\ell q^\ell/(1-q^\ell)\). For fixed \(j\), the rank moment divided by the corresponding crank moment tends to \(q^{j-1}\).

**Proof.** At \(m=L-d\) the first partition difference is \(D(d)\). For \(s\ge2\) the shift exceeds the first shift by at least \((s-1)m\), so for fixed \(d\) only the first term survives eventually. For arbitrary \(d\) at most \(d+1\) terms occur and \(N_j(L-d,n)\le(d+1)p(d)\). The ordinary weight ratio is \((1-d/L)^r\le e^{-dr/L}\), and tends to \(q^d\). The symmetrized weight vanishes for \(m<k\) and for \(m\ge k\) is \((m/k)\binom{m+k-1}{2k-1}\). Consecutive weights have ratio
\[
 \frac{w(m-1)}{w(m)}=\frac{m-1}{m}\frac{m-k}{m+k-1}.
\]
Near \(L\) this tends to \(q\) and throughout the support it is bounded by \((L-k)/(L+k-1)\). Thus the weights divided by \(w(L)\), also after multiplication by any fixed power of \(d\), admit a summable bound of the form \(d^a(d+1)p(d)\rho^d\) for \(q<\rho<1\) and some \(a\ge0\).

The normalization is \(\sum_{d\ge0}D(d)q^d=\prod_{\ell\ge2}(1-q^\ell)^{-1}\). It is the generating function for partitions without parts of size one. Their multiplicities have independent geometric distributions with parameters \(1-q^\ell\), giving the stated mean. For fixed \(j\) the normalizations cancel in the ratio to the crank, and \(w(n-j+1)/w(n)\to q^{j-1}\).

## 3. The first failure of the shift identity

Let \(S_{j,k}(n)\) be the symmetrized moment in §2. With \(P(x)=\prod_{\ell\ge1}(1-x^\ell)^{-1}\),
\[
 S_{j,k}(n)=\sum_{s\ge1}(-1)^{s-1}[x^{\,n-ks-Q_j(s)}]\,
 P(x)\frac{1+x^s}{(1-x^s)^{2k}}.
\]
Indeed \(\sum_{m\ge k}w(m)x^{m-k}=(1+x)/(1-x)^{2k+1}\), and the partition difference contributes \(1-x^s\). This also follows by pairing the two signs in the general \(j\)-rank moment identity. [Dixit and Yee, Lemma 4.2](https://arxiv.org/pdf/1203.5848#page=13)

For \(j\ge2\), \(k\ge1\), and \(n-j+1\ge2\), the first terms of \(S_{j,k}(n)\) and \(S_{1,k}(n-j+1)\) coincide. In the variable \(n\) their second terms start at \(2k+4j-3\) and \(2k+j\), respectively. All later terms start strictly later. Hence the shift identity holds for \(n<2k+j\) and fails first by
\[
 S_{j,k}(2k+j)-S_{1,k}(2k+1)=1.
\]
The sign is positive because the second crank term enters with a minus sign and its constant coefficient is one.

## Lean verification

Lean checks the finite theta shifts, the exact endpoint coefficient and first discrepancy, the first two derivatives and strict concavity of the interior phase, and passage to normalized endpoint moments under explicit summable domination. The text proves the two joint limits using the partial theta identity and the Rademacher estimate.
