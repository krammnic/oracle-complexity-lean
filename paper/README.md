# Oracle Query Complexity across Dimensions in Lean

Mark Obozov and Alexander Gasnikov

[Read the companion technical report](companion.pdf) · [Browse the proof map](../PROOF_MAP.md) · [Run the Lean checks](../README.md#reproduce-the-checks)

The report presents the five pairs of query bounds from *Optimal Oracle Complexity across All Dimensions with Quadratic Work per Iteration*. Theorem 1.1 states the bounds. Section 9 identifies their Lean declarations. The proofs allow unrestricted computation between oracle calls. In particular, the upper bounds use a different center selection rule from the method with quadratic work per iteration in the main paper.

## Rebuild the PDF

Use pdfLaTeX with the standard LaTeX packages, Times fonts, TikZ, microtype and algorithm2e. The local COLT and JMLR style files are included. The bibliography is in [references.tex](references.tex).

Run these commands from this directory in a POSIX shell. They produce `build/companion.pdf` and leave the distributed PDF unchanged.

```sh
mkdir -p build
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error \
    -jobname=companion -output-directory=build main.tex || exit 1
done
```

The entry point is [main.tex](main.tex). It includes the section files in reading order. To check the formal proofs, follow the instructions in the [project README](../README.md).
