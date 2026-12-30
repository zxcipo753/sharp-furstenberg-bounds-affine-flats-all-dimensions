# Sharp Furstenberg bounds for affine flats in all dimensions

Qian Peng and Peiwei Wu · December 27, 2026  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Archived edition](https://doi.org/10.5281/zenodo.25685191) · [LaTeX source](main.tex) · [Lean 4 companion](lean4/README.md) · [Finite checks](verify.py) · [Citation](CITATION.cff)

The DOI above identifies the archived paper. This revised source adds a projection moment estimate and sharp overlap bounds in a range of powers, an exponential lower tail for the information density, an alternative derivation of the planar input, nested compact examples and a sharp exceptional set estimate for evaluation maps. The date above is the original release date.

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

No measurability is required. The nested compact examples have family dimension exactly $t$ and intersection dimension exactly $s$ on every plane. A single family for each $t$ works for all $s$ with a suitable choice of trace. At $s=0$, requiring a nonempty intersection with every plane gives the sharp minimum $\max\{0,t-km\}$. The dimension $t$ counts the full affine parameters, including translations. The problem with prescribed directions is separate.

## Proof

The formula is [Gan's Furstenberg index](https://doi.org/10.19086/da.144860). The Euclidean argument estimates how much information a point of the intersection reveals about its plane at a given resolution.

- Sections 2 and 3 give the finite information formulation and a weighted projection estimate for matrices. Restricting along a random flag retains the moments needed at each dimension. Proposition 1 gives an overlap bound for thickened flats and matching powers when $a(p-1)\le1$ or $t\le m$, where $a=D_{m,k}(k,t)$. Proposition 2 gives further sharp ranges by selecting slope directions through a fixed graph. For $1\le h\le k$ and $(h-1)m<t\le hm$, the power is sharp for $p\ge h+1/\min(1,t-(h-1)m)$. If $t\ge (h-1)m+1$ and $t\le k+1$, the same result covers every finite $p\ge1$.
- Proposition 3 averages triples of planes through their common member. For $k,m\ge2$, $m\le t\le2m$ and $3\le p<\infty$, the optimal exponent in the integral divided by $\#\mathcal V\,\delta^m$ is $\max\{m(p-1)-1,t(p-1)-2\}$ up to an arbitrarily small loss. If $m+1/2\le t\le\min(2m,k+1)$, interpolation and examples give the sharp power for every finite $p\ge1$.
- Sections 4 and 5 prove the line estimate of [Peng and Wu](https://doi.org/10.5281/zenodo.25681199) directly. The planar input is [Ren and Wang, Theorem 4.1](https://arxiv.org/abs/2308.08819). We also derive the required relative count from [Wang and Wu, Theorem 1.5](https://doi.org/10.1007/s00208-026-03520-7), whose proof uses Ren and Wang. The three-dimensional input is [Guth, Wang and Zahl, Theorem 1.1](https://doi.org/10.1112/mtk.70138).
- Section 6 removes a base coordinate when $s\le k-1$. Selecting a coefficient column and a starting scale together controls what the column reveals about the other coefficients.
- Section 7 treats $s>k-1$ by taking line slices. The slice through a sampled point has a biased distribution. The argument controls the conditional laws of both the restricted matrices and the points.
- Section 8 uses dyadic content to pass to arbitrary sets. Section 9 orders coefficient digits in blocks to construct a nested family of compact parameter sets with positive finite $t$-dimensional measure.
- Section 10 gives sharp strict and weak sublevel estimates for the dimensions of the images of analytic matrix sets under $M\mapsto M(1,x)^\top$. Here a single $x$ acts on every row. For each $s$, a set of base points of dimension $s$ realizes the entire profile $t\mapsto D_{m,k}(s,t)$ simultaneously. Exact levels are sharp as well when the example may depend on the level.

## Lean 4 formalization

The [Lean library](lean4/) proves part of Theorem 1. Write $P$ for a nonempty set of slope and intercept pairs $(S,a)$. If each graph $y=Sx+a$ meets $E$ in dimension at least $s>0$, the [incidence bound](lean4/KFlats/Bounds.lean) gives

$$
s+\dim_H P\leq \dim_H E+km.
$$

At $\dim_H P=(k+1)m$ this gives the sharp lower bound $s+m$. The library also proves the zero-gain bound and the nonempty-hit bound at $s=0$ in graph coordinates. It verifies the index recurrences, finite column selection, a weighted slice collision estimate and compact examples on both outer branches of the index.

For intermediate parameters, the general sharp lower bound still relies on the projection, information and limiting arguments in the paper. The metric comparison, the middle branch $\sigma<u<2-\sigma$, Theorem 2 including its tail, the flag moments and all three overlap propositions, the simultaneous construction of Theorem 3 and the exceptional set corollary are outside the formalization. The formal outer examples use different witnesses. See the [scope by section](lean4/SCOPE.md) and [exact Lean statements](lean4/logs/statements.log).

The [verification record](lean4/verification.json) covers 25 modules and 141 named roots (107 theorems, 30 definitions and 4 abbreviations) in Lean 4.35.0 with Mathlib at commit `56a00585`. The archived run passed all four stages, covering the build and axiom audit, module replay, export and compression round trip, and independent checking with `nanoda_bin`. The Lean kernel also accepted the exported proofs. Nanoda checked 37,458 declarations including dependencies, using only `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

Build the manuscript with TeX Live and run the finite checks from the repository root.

~~~sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
python3 -I -B -W error verify.py
~~~

The program uses only the Python standard library. It checks exponent identities, finite projection and slicing examples, conditional mass calculations, information identities, weighted pivot selections, covering trees and rational grids. The final line reads `PASS. Finite arithmetic and model checks only.` The uniform analytic estimates and limiting arguments require the proofs in the manuscript.

### Check the Lean archive

The evidence audit in [lean4/audit.py](lean4/audit.py) requires **Python >= 3.9** and uses only the standard library. Run these commands from the repository root.

~~~sh
cd lean4
shasum -a 256 -c SHA256SUMS
python3 -I -B audit.py
~~~

The audit reads the compressed export, checks the declaration inventory and compares it with the recorded results. It runs without Lean. For a fresh kernel check, see the [build and replay instructions](lean4/README.md#checking-the-evidence).

The files `SHA256.before` and `SHA256.after` identify the original manuscript and companion files used during formalization. The exported statements and proof sources have not changed. The separate `lean4/manuscript.sha256` identifies the present source, citation, README and extended finite checks. Use `shasum -a 256 -c SHA256SUMS.txt` in the repository root to check those files and the companion archive. The archive also has its own manifest, `lean4/SHA256SUMS`.
