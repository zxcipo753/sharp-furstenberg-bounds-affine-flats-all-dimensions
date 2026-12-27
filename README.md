# Sharp Furstenberg bounds for affine flats in all dimensions

Qian Peng and Peiwei Wu · December 27, 2026  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff)

## The extremal problem

How small can a set be if it meets a large family of affine flats in sets of a given dimension? In four dimensions, all the planes containing a fixed line form a two-dimensional family. They can share the same half-dimensional intersection with a set on that line. An intersection of dimension greater than one rules out this example.

Let $1\le k<n$ and $m=n-k$. Suppose a nonempty family of affine $k$-planes in $\mathbb R^n$ has Hausdorff dimension at least $t$, and each plane meets $E$ in Hausdorff dimension at least $s$. For $0<s\le k$ and $0\le t\le(k+1)m$, put

$$
h=\lceil s\rceil,\qquad \sigma=s-h+1,\qquad
\max\{0,t-m(k-h)\}=(h+1)j+u,
$$

where $j$ is an integer with $0\le j<m$ and $0\le u\le h+1$. Either choice at an internal multiple gives the same minimum. Theorem 1 identifies it as

$$
\dim_H E\ \ge\ s+j+\min\{u,(\sigma+u)/2,1\}.
$$

Compact examples attain equality with family dimension exactly $t$. At $s=0$, requiring a nonempty intersection with every plane gives the sharp minimum $\max\{0,t-km\}$. The dimension $t$ counts the full affine parameters, including translations. The problem with prescribed directions is separate.

## Proof

The formula is [Gan's Furstenberg index](https://doi.org/10.19086/da.144860). The Euclidean argument estimates how much information a point of the intersection reveals about its plane at a given resolution.

- Sections 2 and 3 give the finite information formulation and a weighted projection estimate for matrices.
- Sections 4 and 5 give an alternative proof of the line estimate in [Sharp affine-line Furstenberg bounds in all dimensions](https://doi.org/10.5281/zenodo.25681200). The incidence inputs are [Ren and Wang, Theorem 4.1](https://arxiv.org/abs/2308.08819) and [Wang and Zahl, Corollary 1.10](https://arxiv.org/abs/2502.17655).
- Section 6 removes a base coordinate when $s\le k-1$. Selecting a coefficient column and a starting scale together controls what the column reveals about the other coefficients.
- Section 7 treats $s>k-1$ by taking line slices. The slice through a sampled point has a biased distribution. The argument controls the conditional laws of both the restricted matrices and the points.
- Sections 8 and 9 pass to arbitrary sets using dyadic content and construct compact examples with common covering scales.

## Reproduction

With a standard TeX Live installation and Python 3, run the following commands from this directory.

~~~sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
python3 -I -B -W error verify.py
~~~

The program uses only the Python standard library. It checks exponent identities, finite projection and slicing examples, conditional mass calculations, information identities, covering trees and rational grids. The final line reads `PASS. Finite arithmetic and model checks only.` The uniform analytic estimates and limiting arguments require the proofs in the manuscript.
