# Sharp Furstenberg bounds for affine flats in all dimensions

Qian Peng and Peiwei Wu  
Corresponding author: Qian Peng <qianpeng@student.unimelb.edu.au>

## What the proofs establish

**Partial formalization.** The general lower bound in Theorem 1 remains unproved in this library. The precise statement of each checked result is in [the statement log](logs/statements.log). The [scope ledger](SCOPE.md) describes the coverage and limitations.

For an arbitrary nonempty family of graph parameters P and an arbitrary set E, the main incidence result is

$$s+\dim_H P\leq \dim_H E+km.$$

Here k is the base dimension and m the codimension. This gives the sharp full-family endpoint even for fractional sections, without imposing measurability on P or E. The proof combines a weighted covering argument for arbitrary fibers with an upper bound for products with a finite-dimensional vector space. Additional sharp results cover nonempty hits at s = 0 and the zero-gain range.

The compact examples use explicit affine graph families, separated Cantor sets and product estimates. They give equality examples throughout the two outer branches of the index. The central rational-time construction remains incomplete. All geometric statements specify the actual spaces on which dimensions are calculated. No comparison theorem for the Riemannian metric on the full affine Grassmannian is assumed.

## Reading the library

- Start with [Bounds](KFlats/Bounds.lean), [Sharp](KFlats/Sharp.lean), [Equality](KFlats/Equality.lean) and [Small](KFlats/Small.lean).
- [Fibers](KFlats/Fibers.lean) and [Weighted](KFlats/Weighted.lean) prove the general metric fiber estimate. [Collisions](KFlats/Collisions.lean) gives the integrated slice-pair estimate. [Selection](KFlats/Selection.lean) proves finite column selection with a disjoint partition.
- [Index](KFlats/Index.lean) defines the ceiling, residual, floor and gain functions. [KFlats.lean](KFlats.lean) imports the complete library.
- The proof roots are listed in [roots.txt](roots.txt). [verification.json](verification.json) records the per-declaration dependencies and the number of declarations checked in the transitive export.

## Checking the evidence

The source build pins Lean 4.35.0 and Mathlib in the manifest. The compressed export contains the proof terms and their transitive dependencies. Rebuilding the source also requires the pinned toolchain and packages. The verification scripts use Linux tools on a Linux x86_64 worker. The archive does not redistribute the toolchain binaries or a Mathlib source checkout.

The following checks use no Lean executable.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B audit.py
```

The Python audit decompresses the export in memory, reconstructs declaration names, checks the inventory and hashes, and compares the recorded results. The kernel executions are recorded separately. For a fresh kernel run use the designated a Linux x86_64 worker project path in a clean staging copy, with no prior raw or compressed export in that copy. The driver is [gates.sh](gates.sh). It preserves the package cache, rebuilds the project, runs leanchecker, prints all axiom dependencies, exports the roots with lean4export, replays the export with the Lean kernel and checks it independently with Nanoda. It checks both hashes and the decompression round trip before removing the raw export. The two manuscript hash lists describe the five external source files. The companion verifier is an unchanged copy. It performs finite checks and supplies no hypotheses to Lean.

The one-dimensional incidence, information, grid and projection arguments, selected row estimates and the verification scripts adapt material from the authors’ earlier affine-line formalization. Those sources are included where used. This library requires no external project-specific proof files.
