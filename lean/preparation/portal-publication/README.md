# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the two-sided coloring the unique fold minimizer on a doubled triangle?

## Original statement

    Let \(n\ge 1\) be an integer. Form \(\mathcal T(n)\) by gluing two copies of the side-\(n\) equilateral triangular grid along their matching boundaries. Color its unit triangular faces black or white. A coloring \(C\) is good if at every vertex the number of black incident face corners minus the number of white incident face corners is divisible by \(3\). The fold count \(f(C)\) is the number of edges whose two incident faces have different colors. Let \(\mathcal B_n\) color the entire front sheet black and the entire back sheet white.
    
    For every \(n\ge 1\), is \(\mathcal B_n\) the only good coloring with \(f(C)=3n\), up to symmetries of \(\mathcal T(n)\) and a global exchange of black and white?

## Source or original work

    Lakshitha Fernando, Eranda Dhananjaya, Rajitha Ranasinghe, and Dinusha Priyadarshani, Good colorings of doubled triangles and a conjecture of Schwartz, arXiv:2611.12065v1 (2026). §6, second unnumbered question (printed p. 11). Definition 2.1 (p. 4), §2.3 and Lemma 2.3 (p. 5), Definition 3.1(ii) and Proposition 3.3 (p. 6), and Theorem 1.1 (p. 2, proved in §4.3, p. 10).

## Definitions and assumptions

    The side length \(n\) is a positive integer. A glued boundary vertex combines face corners from both sheets, while each interior vertex sees only its own sheet. Count each glued boundary edge once. In \(\mathcal T(1)\) the two faces share three distinct edges. The Lean target characterizes the minimum-fold good colorings on the labeled sheets as exactly the two uniform opposite-sheet colorings.
