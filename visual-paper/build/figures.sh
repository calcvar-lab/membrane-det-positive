#!/bin/sh
# Renders the TikZ figures of the paper (paper/figures/*.tex) as visual-paper/figures/fig-<name>.png,
# the images that build.py places at the markers of the LaTeX figures (label fig:<name>).
set -e
here=$(cd "$(dirname "$0")" && pwd)
src="$here/../../paper/figures"
out="$here/../figures"
tmp="$here/tmp/figures"
mkdir -p "$out" "$tmp"
for f in "$src"/*.tex; do
  name=$(basename "$f" .tex)
  cat > "$tmp/$name.tex" <<TEX
\documentclass[border=4pt]{standalone}
\usepackage{amsmath,amssymb,tikz}
\begin{document}
\input{$f}
\end{document}
TEX
  (cd "$tmp" && pdflatex -interaction=nonstopmode "$name.tex" >/dev/null)
  gs -q -dNOPAUSE -dBATCH -sDEVICE=png16m -r220 -sOutputFile="$out/fig-$name.png" "$tmp/$name.pdf"
  echo "figures/fig-$name.png"
done
