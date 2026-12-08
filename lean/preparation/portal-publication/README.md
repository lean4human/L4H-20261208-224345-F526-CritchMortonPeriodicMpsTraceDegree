# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Critch–Morton Conjecture 12 on the generic degree of the periodic matrix product state parametrization

## Original statement

    For each integer $N\ge 5$, let $A=(A_0,A_1)$ range over pairs of complex $2\times2$ matrices. The corresponding translation-invariant periodic matrix product tensor has amplitudes
    \[
    \Psi_N(A)_w=\operatorname{tr}(A_{w_1}\cdots A_{w_N}), \qquad w\in\{0,1\}^N .
    \]
    Write $X_N=\overline{\operatorname{im}\Psi_N}^{\,\mathrm{Zar}}$ for the image closure. The trace algebra quotient has coordinates
    \[
    \tau(A)=\bigl(\operatorname{tr}A_0,\operatorname{tr}A_1,\operatorname{tr}(A_0^2),
    \operatorname{tr}(A_0 A_1),\operatorname{tr}(A_1^2)\bigr).
    \]
    The traces of the length-$N$ words induce $\phi_N:\mathbb C^5\simeq\operatorname{Spec}C_{2,2}\to X_N$.
    
    For each $N\ge 5$, is there a nonempty Zariski-open subset of $X_N$ on which every tensor $T$ has exactly $N$ distinct preimages under $\phi_N$? Equivalently, must $\{\,\tau(A):\Psi_N(A)=T\,\}$ have exactly $N$ elements on such an open subset?

## Source or original work

    Andrew Critch and Jason Morton, Algebraic Geometry of Matrix Product States, SIGMA 10 (2014), 095, DOI 10.3842/SIGMA.2014.095, arXiv:1210.2812v4. §3.1, Conjecture 12 and the paragraph immediately following it, printed and PDF p. 9. The map is defined by Eq. (1) in §1, p. 2. “Using the trace parameterization φ_N, for N ≥ 5, almost every periodic boundary MPS has exactly N choices of parameters that yield it.”

## Definitions and assumptions

    The scalar field is $\mathbb C$. The physical and virtual bond dimensions are both two. The target uses the full affine tensor with its amplitudes as given by Eq. (1). The generic open subset may depend on $N$.
