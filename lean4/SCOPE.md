# Formal scope of Sharp Furstenberg bounds for affine flats in all dimensions

Qian Peng and Peiwei Wu  
Corresponding author: Qian Peng <qianpeng@student.unimelb.edu.au>

**paper_complete = false.** This ledger refers to the manuscript with the SHA-256 recorded for main.tex in SHA256.before. It makes no priority claim. The Lean results below are unconditional under their displayed mathematical hypotheses. No general Furstenberg theorem, projection tail, tube inequality or information lower bound is supplied as an external principle.

## Geometry and quantifiers

A graph parameter is a continuous real linear map S and an intercept a. The object flat S a is an AffineSubspace with direction the graph of S. Its points satisfy y = Sx + a. The parameter metric is the product of operator norm and intercept norm. V d abbreviates the real coordinate space on Fin d with the maximum norm. Direct products allow the base and target coordinates to be split into blocks. The compactness and dimension conclusions about P refer to these actual sets of graph parameters. The injectivity, direction rank and equality of mark and intersection dimensions are proved. The arbitrary Euclidean plateau result works directly for a nonempty set of affine subspaces.

A comparison of these charts with the smooth Riemannian metric on A(n,k), a covering of the entire affine Grassmannian by such charts, and the transfer of family dimension and compactness across those charts remain outside the formalization. No metric on a substitute family type is introduced. All dimensions in the Lean statements are Mathlib Hausdorff dimensions. In the lower bounds, intersections and families may be nonmeasurable unless a measure hypothesis is stated explicitly.

## Theorem 1 and the table in Section 1

| Part | Formal result and boundary |
|---|---|
| Formula (1) | The definitions index, D and residual use the actual ceiling and floor. allocation produces the bounded decomposition. blockValue resolves shared endpoints. removeColumn and sliceIndex prove the numerical recurrences for general real parameters. |
| Positive s, zero gain | plateauBound proves the stated lower bound for t ≤ m(k−⌈s⌉). One section suffices. It does not require a dimension hypothesis on the family. plateauEquality gives compact graph examples for every such nonnegative t. |
| Positive s, arbitrary family in a graph chart | incidenceBound proves s + dimH P ≤ dimH E + km. This and the one-section bound can be weaker than (1). Its proof uses a separate weighted covering argument for arbitrary metric fibers. |
| Positive s, full parameter dimension | fullParameter and sharpFull give dimH E ≥ s+m from the Hausdorff hypotheses alone in one chart. No positivity of Lebesgue measure is required. A compact example follows at the last block endpoint from saturatedEquality. |
| Nonempty hits, s = 0 | hitBound proves dimH P − km ≤ dimH E with truncated subtraction. zeroEquality realizes the index by compact examples for every real t in the stated range. Both use graph coordinates. |
| Compact equality examples for s > 0 | Write k=h+b, h=⌈s⌉, σ=s−h+1. With m=j+1+z and t=bm+(h+1)j+u, smallEquality handles 0 < u ≤ σ and u < 1. saturatedEquality handles 2−σ ≤ u ≤ h+1, including u=σ=1. The t=bm and internal u=0 cases follow from the preceding endpoint or plateau. These are separate Lean statements. A single theorem assembling all charts and cases is absent. |
| Remaining sharpness | The open interval σ < u < 2−σ requires the planar rational-time construction. The grid estimates below cover one stage only. The general lower bound for fractional or integral s and intermediate positive gains remains open in Lean, including where the construction itself is verified. |
| k=2, n=4 | planeTableLow and planeTableHigh evaluate all five intervals, including both limits at the joins. planeNumbers calculates 3/2 and 3 for the two index examples at t=7/2. The first example has σ=1/2 and u=3/2. The second has σ=1/2 and u=1/2. The compact constructions apply at those boundaries. Minimality at t=7/2 is unproved. |

## Analytic and finite arguments

| Paper statement | Checked portion | Remaining proof |
|---|---|---|
| Section 2, (2) | Weighted finite entropy for two separated time windows. | General information inequality, arbitrary conditional mark laws, the event inequality, bounded ambiguity and uniform subpower limits. |
| Section 3, (3)–(4) and Lemma 1, (5)–(6) | Projection exponent calculus and the exact dimension of slopes and pinned graphs inside a fixed containing space. | Discrete Loomis–Whitney and tube induction, broad points, approximate narrow-cell packing, rescaling and the moment estimate. |
| Lemma 2, (7)–(8) | Numerical recurrence, finite second moments, selection on a finite list and original-mass bookkeeping. | Random-column estimates, projected tests at all depths with small loss, conditioning in a changing basis, deletion and restoration for original masses. |
| Section 4, (9)–(10) and Lemma 3, (11) | Rounded line interpolation and a finite pair-count restriction. | Ren–Wang and Wang–Zahl inputs, incidence grouping, common-frame sampling, tube conflict pruning, convex-body estimate and the full random projection test. |
| Section 5, (12)–(18) | Width caps, logarithmic cancellation, a strict single-depth peeling gain and recovery away from exceptional times. | The full two-depth information bound, translation mixture, limiting deficit argument, and conditional row induction. |
| Section 6, (19)–(20) | Selection and iterative disjoint peeling of arbitrary finite weighted inputs. A joint label consists of a depth-dependent label of the remaining columns and a fixed full column label. With U=2^u′ and T=2^t, the depth inequality is ε(T/U)^q ≤ C times the number of occupied initial joint labels. Descendants have conditional mass at most U^(q−i). A norm estimate handles subtraction. | Instantiation of every dyadic label and its count, random base projection, information recovery and the asymptotic contradiction. |
| Section 7, (21)–(22) | Exact chart factorization, forward and inverse collision bounds, rounded line evaluation, and integratedSlicePairs for all r. For R=2^N δ, the integral over slopes in the unit maximum-norm ball is bounded by (N+1)K(4δ)^r R^σ. Weights are nonnegative extended reals summing to one. The input bound at every center in the finite support and scale H=2^i δ is mass of the closed 2H-ball ≤ K H^(r+σ). Here N counts shells. The integral uses unnormalized volume. | Jacobian comparison with the random matrix law, simultaneous label trimming with small exceptional mass, and the information transfer to the line estimate. |
| Section 8 | Arbitrary-set covering and fiber estimates, product upper bound and intercept recovery. | The paper’s finite forest, common-depth choice and entropy-to-sharp-dimension passage for general parameters. |
| Section 9 | Cantor series, separation, binary range, exact product dimension, compact graph traces, Farey spacing and one-level counts. | Möbius asymptotics, simultaneous rational-time levels, limiting measures and intermediate-radius estimates for the middle branch. |

The supplied Python program runs independently. It checks finite configurations, including examples of estimates whose uniform versions remain open here. No Python result is imported into a proof. Some auxiliary line estimates are inherited from the earlier affine-line project and have narrower hypotheses than the asymptotic assertions in Sections 2–5.

## Declaration ledger

All names use the KFlats namespace. The first column gives the source line and theorem name. The complete types, including the auxiliary hypotheses, appear in logs/statements.log. Definitions and abbreviations are also included in the root inventory and axiom audit.

### Bounds.lean

| Line and theorem | Checked conclusion |
|---|---|
| 12 incidenceBound | The incidence image of E times slope space gives the arbitrary-family lower estimate. |
| 37 fullParameter | Cancellation of the slope dimension gives the full-family bound. |
| 48 indexFull | The endpoint index is s+m. |
| 57 sharpFull | The sharp full-family inequality on coordinate spaces, using only Hausdorff hypotheses. |
| 66 productExact | A nonempty metric set times all of V m gains exactly m dimensions. |

### Cantor.lean

| Line and theorem | Checked conclusion |
|---|---|
| 12 cantorCompact | Uniform summability makes the coding map continuous with compact image. |
| 22 cantorBounds | The series lies in [0,2] for contraction at most one half. |
| 32 binaryRange | Codes in base two cover [0,2] by compactness and approximation. |
| 67 cylinderBound | Agreement of n digits bounds separation above by twice the nth power of the contraction. |
| 81 cylinderGap | First disagreement at digit n yields a lower gap of (1−2c)c^n. |
| 100 cantorDimension | Cylinder covers and a Hölder map onto an interval give exact dimension when c^s=1/2. |

### CantorProduct.lean

| Line and theorem | Checked conclusion |
|---|---|
| 10 cantorCost | Adaptive cylinders control the covering cost of one prism, including zero-diameter bases. |
| 88 cantorProduct | Multiplication by the separated series set increases dimension by its exponent. |
| 133 universalFactor | For each u in (0,1) a compact real factor works simultaneously for all nonempty second-countable metric bases. |

### Collisions.lean

| Line and theorem | Checked conclusion |
|---|---|
| 19 measurableCollisions | Floor-label equality and the horizontal cutoff give a measurable set of slopes. |
| 26 labelError | Equal labels imply a maximum-norm error of at most one mesh unit. |
| 42 localize | A collision at horizontal distance at most R forces full distance at most 2R. |
| 51 shellVolume | The admissible slope set in a shell has volume at most (4δ/R)^r. |
| 71 radiusPos | Every dyadic shell radius is at least δ. |
| 77 shellStep | One-step estimate for the original weighted collision mass. |
| 125 localEnergy | Summation over all shells for one fixed mark. |
| 151 integratedSlicePairs | Integrated estimate (22) with both marks drawn from the same finite law. |

### Compact.lean

| Line and theorem | Checked conclusion |
|---|---|
| 10 compactProduct | A closed unit ball factor adds its dimension. |
| 28 compactReal | A compact subset of the real line of any dimension in [0,1). |
| 43 compactDimension | A compact set containing zero at every admissible dimension in any finite real normed space. |
| 64 fractionalTrace | Exact compact trace for real s and t with j freely varying intercepts and t−j dimensions of slopes. |

### Equality.lean

| Line and theorem | Checked conclusion |
|---|---|
| 9 zeroEquality | Compact witnesses for nonempty hits for all real t. |
| 46 plateauEquality | Compact witnesses at t ≤ bm, with the unused columns carrying the parameters. |
| 60 saturatedEquality | Compact witnesses when u ≥ 2−σ. |

### Examples.lean

| Line and theorem | Checked conclusion |
|---|---|
| 13 embeddingDimension | An injective real linear map preserves Hausdorff dimension in finite dimensions. |
| 40 assemble_injective | The active and unused slope blocks are recovered from the assembled map. |
| 55 embed_injective | The insertion of zero coordinates preserves distinctness. |
| 61 compactTrace | Explicit integer-dimensional slope and intercept balls, actual compact trace and exact sections. |

### Fibers.lean

| Line and theorem | Checked conclusion |
|---|---|
| 11 uniformFibers | A uniform lower bound for truncated section costs bounds parameter dimension. |
| 92 fiberDimension | A nonempty family with sections of dimension ≥s>0 forces dimension ≥s+dimH P for any incidence set. |

### Geometry.lean

| Line and theorem | Checked conclusion |
|---|---|
| 8 exceptionalTimes | Two nearly singular times force a large slope component and a short time gap. |
| 26 longRecovery | A quantitative estimate for the long component in the common orthonormal frame. |
| 54 normalizedObservation | Error after subtracting a reference line with bounded slope and scaling. |

### Graphs.lean

| Line and theorem | Checked conclusion |
|---|---|
| 15 mem_flat | Graph membership is precisely the affine equation. |
| 19 flatRank | The direction has the base rank. |
| 30 flatInjective | Graph parameters are uniquely determined by their affine subspace. |
| 41 markDimension | Projection to the base preserves the dimension of each graph intersection. |
| 63 slopeRank | The continuous linear maps have dimension km. |
| 70 parallelBound | Positive outer volume of intercepts at a fixed slope gives s+m. |
| 84 fullFamilyBound | A measurable family of positive product measure admits the same bound, with a sigma-finite slope measure. |

### Grid.lean

| Line and theorem | Checked conclusion |
|---|---|
| 14 numeratorRange | Range of grid numerators using indices from 0 through M−1. |
| 27 traceCount | The floor bins at one rational time number at most min(M²,QM,N). |
| 41 gridExponent | The one-level count, including j free ordinates, is bounded by the power with exponent j+H. |
| 67 fareyGap | Fractions with distinct values and bounded positive denominators have the required spacing. |

### Incidence.lean

| Line and theorem | Checked conclusion |
|---|---|
| 15 binDiameter | Two values in one floor bin differ by less than one. |
| 22 interpolate | Two separated exact times with common output bins bound both coefficient differences. |
| 59 pairInjection | The line and times inject into a pair of observations under coefficient separation. |
| 81 pairCount | The sum of the products of window sizes is bounded by the squared output count. |

### Index.lean

| Line and theorem | Checked conclusion |
|---|---|
| 29 blockValue | The floor-based block definition works at either representation of a join. |
| 47 splitParameter | Bounded real exponent decomposition, including the terminal multiple. |
| 61 rowZero | Zero remainder gives zero row gain. |
| 64 rowFull | A remainder at least two gives unit gain. |
| 68 rowClip | Truncation to two preserves the row gain. |
| 74 projectionValue | Formula (3) at any valid within-block remainder. |
| 79 projectionStep | One column leaves the correct feasible range and projection exponent for the remaining columns. |
| 100 gainValue | A valid decomposition evaluates D exactly. |
| 111 allocation | Existence of the complete index decomposition with j<m. |
| 121 removeColumn | The low-s reduction with truncation at zero. |
| 131 sliceIndex | Above the final integer threshold the two-column projected exponent gives the same line gain. |

### Information.lean

| Line and theorem | Checked conclusion |
|---|---|
| 10 massSum | Label fibers partition the original weighted sum. |
| 14 massPos | Occupied cells have positive mass for strictly positive weights. |
| 20 gibbsPoint | The logarithmic tangent inequality in weighted form. |
| 26 pairedEntropy | Subadditivity for the computed marginal masses of an injective joint observation. |
| 57 twoWindowInfo | The sum of two information terms dominates the input entropy under separated windows and conditional independence. Times are exact. Logarithms are natural. |

### Narrow.lean

| Line and theorem | Checked conclusion |
|---|---|
| 18 verticalRank | Rank–nullity for the horizontal projection of a space containing a graph. |
| 27 narrowSlopes | Slopes of graphs contained exactly in an (r+j)-space have dimension rj. |
| 93 pinnedNarrow | Prescribing a common point and adding the intercept preserves that exact dimension. |

### Powers.lean

| Line and theorem | Checked conclusion |
|---|---|
| 8 betaBound | The wide-axis exponent dominates the row gain. |
| 20 globalWidth | The one-depth width inequality for the rectangular tests. |
| 26 capWidth | The capped-width inequality for the t≥2 case. |
| 34 cellCancellation | Cancellation of the original cell mass in the logarithmic normalization. |
| 41 peelGain | A strict power threshold gives improvement in the single-block depth comparison. |

### Product.lean

| Line and theorem | Checked conclusion |
|---|---|
| 16 prismCost | A truncated Hausdorff bound for a set times a bounded coordinate ball. |
| 94 productUpper | The product with all of V m raises Hausdorff dimension by at most m. |
| 139 hitBound | An intercept recovered from one hit and a slope proves the s=0 graph-chart inequality. |

### Projection.lean

| Line and theorem | Checked conclusion |
|---|---|
| 14 probeShear | A row recombination identity. |
| 22 secondMoment | Exact collision sum in terms of original cell masses. |
| 34 heavyCells | A finite weighted Markov estimate for cells above threshold. |
| 47 selectProbe | One finite probe controls a sum of losses via averaged second moments. No smallness asserted. |
| 69 fiberBound | A surviving cell mass estimate from original numerator tests and a denominator bound. |

### Restriction.lean

| Line and theorem | Checked conclusion |
|---|---|
| 21 homogeneousChart | An invertible top block gives the normalized two-column representation. |
| 32 collisionTransfer | Right composition multiplies the collision radius by at most the operator norm. |
| 38 chartRecovery | The reverse estimate uses the inverse norm. |
| 48 sliceObservation | Exact coefficients and a perturbation estimate for line evaluation. |
| 60 roundedObservation | Mesh rounding of the label incurs at most δ times the matrix norm. |
| 80 columnRecovery | The rescaled error after subtracting the fixed column and cell corner, with explicit norm dependence. |

### Selection.lean

| Line and theorem | Checked conclusion |
|---|---|
| 11 choosePiece | Maximization over depths and occupied fibers gives the depth and descendant bounds. |
| 64 peelColumns | Strong induction constructs a disjoint family of pieces with remainder below ε. |

### Sharp.lean

| Line and theorem | Checked conclusion |
|---|---|
| 11 invisible | The index is s throughout the invisible parameter range. |
| 19 plateauBound | The zero-gain lower bound for arbitrary affine subspaces in Euclidean space. |
| 29 planeTableLow | The three table intervals for 0<s≤1. |
| 48 planeTableHigh | The two table intervals for 1<s≤2. |
| 66 planeNumbers | Index evaluation at t=7/2 on either side of s=1. |
| 75 sharpIntegral | Integer family and mark examples satisfying the stated slope budget. |

### Slicing.lean

| Line and theorem | Checked conclusion |
|---|---|
| 14 aeSection | For a Lipschitz map into V m, almost all level sections have dimension ≤d if the ambient dimension is below d+m. |
| 83 sectionDimension | Positive outer volume of high-dimensional level sets forces the ambient dimension lower bound. |

### Small.lean

| Line and theorem | Checked conclusion |
|---|---|
| 29 extendInjective | Adding the last output row preserves distinct parameter choices. |
| 39 smallEquality | Compact examples with a fractional intercept and all unused coefficients free for 0<u≤σ and u<1. |

### Weighted.lean

| Line and theorem | Checked conclusion |
|---|---|
| 11 separatedCover | A countable separated net covers an arbitrary subset of a second-countable metric space. |
| 47 heavyCover | Weighted overlap at one scale controls truncated Hausdorff cost via the separated net. |
| 87 dyadicLevel | Assignment to a comparable dyadic diameter or a zero-cost cell. |
| 108 weightedProjection | Weighted cover conversion by summing scale tests with a positive exponent loss. |
