# Build the manuscript

This package is a pdfLaTeX source tree for the manuscript. Use a recent
TeX Live with Latin Modern, AMS math, hyperref, and microtype. Run from
this directory:

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
bibtex main
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

The result is `main.pdf`. The separate Lean repository contains the
arithmetic replay; the manuscript build does not run Lean and requires
no external data.
