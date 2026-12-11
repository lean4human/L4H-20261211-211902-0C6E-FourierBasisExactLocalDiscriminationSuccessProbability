# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    What is the exact LOCC success probability for the Fourier LDOI ensemble?

## Original statement

    Let $n\ge 3$ be an integer and write $\lvert i,j\rangle=\lvert i\rangle\otimes\lvert j\rangle$ for the computational basis of $\mathbb{C}^n\otimes\mathbb{C}^n$, indexed from zero. Let $U$ be the normalized Fourier matrix with entries $U_{ik}=n^{-1/2}\exp(2\pi\mathrm{i}\,ik/n)$. The following vectors form an orthonormal locally diagonal orthogonally invariant (LDOI) basis.
    
    $$\begin{aligned}\lvert\phi_{ii}\rangle&=\sum_{k=0}^{n-1}U_{ik}\lvert k,k\rangle &&(0\le i<n),\\ \lvert\phi_{ij}\rangle&=\frac{\lvert i,j\rangle+\lvert j,i\rangle}{\sqrt{2}} &&(0\le i<j<n),\\ \lvert\phi_{ji}\rangle&=\frac{\lvert i,j\rangle-\lvert j,i\rangle}{\sqrt{2}} &&(0\le i<j<n).\end{aligned}$$
    
    For each ordered pair $(i,j)$, the ensemble contains the state $\lvert\phi_{ij}\rangle\langle\phi_{ij}\rvert$ with prior $1/n^2$. For minimum-error discrimination by local operations and classical communication (LOCC), each POVM outcome $(i,j)$ guesses that ordered label. The supremum of the average success probability is
    
    $$s_n=\sup_{\{M_{ij}\}\in\mathrm{LOCC}}\frac{1}{n^2}\sum_{i,j=0}^{n-1}\langle\phi_{ij}\rvert M_{ij}\lvert\phi_{ij}\rangle.$$
    
    Example Seventeen gives the bounds
    
    $$\frac12-\frac{n-2}{2n^2}\le s_n\le\frac12.$$
    
    Determine the exact value of $s_n$ for every integer $n\ge 3$. In which dimensions does it equal the lower endpoint, equal the upper endpoint, or lie strictly between the endpoints?

## Source or original work

    Nathaniel Johnston and Vincent Russo, “Distinguishability of locally diagonal orthogonally invariant quantum states,” arXiv preprint, first version, 14 April 2026. Example Seventeen, the final paragraph on page nineteen and Equation Sixty-One on page eighteen. The basis is specified by Definition Six and Equation Twenty-One on page nine. The success objective and the LOCC supremum are defined on pages three and four.

## Definitions and assumptions

    Alice and Bob each hold one of the two tensor factors. The Lean model uses finite trees of complete local Kraus instruments. At each node one party acts and the outcome selects the next subtree. Each leaf gives a guess for the ordered label. The success functional is continuous in the induced POVM. Finite-round LOCC is contained in full LOCC, which is contained in the closure of finite-round LOCC, so the two suprema agree.
