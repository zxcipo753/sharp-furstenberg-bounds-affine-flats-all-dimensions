module
public import KFlats.Examples
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Tactic.Module

open Set Module
open scoped ENNReal
@[expose] public noncomputable section
namespace KFlats

variable {r m : ℕ}

/-- The vertical kernel of the containing space. -/
def horizontal (W : Submodule ℝ (V r × V m)) :=
  (LinearMap.fst ℝ (V r) (V m)).domRestrict W

theorem verticalRank (W : Submodule ℝ (V r × V m)) (S : V r →L[ℝ] V m)
    (h : S.toLinearMap.graph ≤ W) :
    r + finrank ℝ (horizontal W).ker = finrank ℝ W := by
  have hs : Function.Surjective (horizontal W) :=
    fun x => ⟨⟨(x,S x),h ((LinearMap.mem_graph_iff _ _).mpr rfl)⟩,rfl⟩
  have hr := (horizontal W).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_fin_fun] at hr
  exact hr

theorem narrowSlopes (W : Submodule ℝ (V r × V m)) (S : V r →L[ℝ] V m)
    (h : S.toLinearMap.graph ≤ W) {j : ℕ} (hj : finrank ℝ W = r + j) :
    dimH {T : V r →L[ℝ] V m | T.toLinearMap.graph ≤ W} = ↑(r*j) := by
  let K : Submodule ℝ W := (horizontal W).ker
  have hk : finrank ℝ K = j := Nat.add_left_cancel ((verticalRank W S h).trans hj)
  let p : K →ₗ[ℝ] V m := (LinearMap.snd ℝ (V r) (V m)).comp (W.subtype.comp K.subtype)
  have h0 (x : K) : x.val.val.1 = 0 := x.property
  have hi : Function.Injective p := by
    intro x y he
    exact Subtype.ext (Subtype.ext (Prod.ext ((h0 x).trans (h0 y).symm) he))
  have hfree : Module.Free ℝ ↥K := Module.Free.of_divisionRing ℝ ↥K
  have hfin : Module.Finite ℝ ↥K := by infer_instance
  let e : V j ≃ₗ[ℝ] K := LinearEquiv.ofFinrankEq (R := ℝ) (V j) ↥K (by rw [finrank_fin_fun,hk])
  let L : (V r →L[ℝ] V j) →ₗ[ℝ] (V r →L[ℝ] V m) :=
    { toFun := fun T => (p.comp e.toLinearMap).toContinuousLinearMap.comp T
      map_add' := by intro A B; ext1; simp
      map_smul' := by intro a A; ext1; simp }
  have hL : Function.Injective L := by
    intro A B he
    exact ContinuousLinearMap.ext fun x => e.injective (hi (DFunLike.congr_fun he x))
  let Z := L '' univ
  have he : {T : V r →L[ℝ] V m | T.toLinearMap.graph ≤ W} =
      (fun T => T+S) '' Z := by
    ext T
    constructor
    · intro ht
      have hm (x : V r) : (0,T x-S x) ∈ W := by
        have a : (x,T x) ∈ W := ht ((LinearMap.mem_graph_iff _ _).mpr rfl)
        have b : (x,S x) ∈ W := h ((LinearMap.mem_graph_iff _ _).mpr rfl)
        simpa using W.sub_mem a b
      let A : V r →ₗ[ℝ] K :=
        { toFun := fun x => ⟨⟨(0,T x-S x),hm x⟩,rfl⟩
          map_add' := by
            intro x y
            apply Subtype.ext
            apply Subtype.ext
            change (0,T (x+y)-S (x+y)) = ((0 : V r),T x-S x)+(0,T y-S y)
            simp [add_sub_add_comm]
          map_smul' := by
            intro a x
            apply Subtype.ext
            apply Subtype.ext
            change (0,T (a • x)-S (a • x)) = a • ((0 : V r),T x-S x)
            simp [smul_sub] }
      refine ⟨L (e.symm.toLinearMap.comp A).toContinuousLinearMap,⟨_,mem_univ _,rfl⟩,?_⟩
      apply ContinuousLinearMap.ext
      intro x
      change p (e (e.symm (A x))) + S x = T x
      rw [e.apply_symm_apply]
      exact sub_add_cancel (T x) (S x)
    · rintro ⟨_,⟨A,_,rfl⟩,rfl⟩
      intro z hz
      have hz' := (LinearMap.mem_graph_iff _ _).mp hz
      have hx : (z.1,S z.1) ∈ W := h ((LinearMap.mem_graph_iff _ _).mpr rfl)
      have heq : (e (A z.1)).val.val + (z.1,S z.1) = z := by
        apply Prod.ext
        · exact (congrArg (· + z.1) (h0 (e (A z.1)))).trans (zero_add _)
        · exact hz'.symm
      exact heq ▸ W.add_mem (e (A z.1)).val.property hx
  rw [he]
  have ht : Isometry (fun T : V r →L[ℝ] V m => T+S) := by
    intro x y
    simp
  rw [ht.dimH_image,embeddingDimension L hL,Real.dimH_univ_eq_finrank,slopeRank,
    finrank_fin_fun,finrank_fin_fun]

theorem pinnedNarrow (W : Submodule ℝ (V r × V m)) (S : V r →L[ℝ] V m)
    (h : S.toLinearMap.graph ≤ W) {j : ℕ} (hj : finrank ℝ W = r+j)
    (z : V r × V m) :
    dimH {p : (V r →L[ℝ] V m) × V m |
      p.1.toLinearMap.graph ≤ W ∧ z ∈ flat p.1 p.2} = ↑(r*j) := by
  let F := fun T : V r →L[ℝ] V m => (T,z.2 - T z.1)
  have hf : Differentiable ℝ F :=
    differentiable_id.prodMk ((differentiable_const _).sub
      (differentiable_id.clm_apply (differentiable_const _)))
  let A := {T : V r →L[ℝ] V m | T.toLinearMap.graph ≤ W}
  have he : {p : (V r →L[ℝ] V m) × V m |
      p.1.toLinearMap.graph ≤ W ∧ z ∈ flat p.1 p.2} = F '' A := by
    ext p
    constructor
    · rintro ⟨hp,hz⟩
      exact ⟨p.1,hp,Prod.ext rfl (by change z.2 - p.1 z.1 = p.2
                                     rw [(mem_flat _ _ _).mp hz,add_sub_cancel_left])⟩
    · rintro ⟨T,hT,rfl⟩
      exact ⟨hT,(mem_flat _ _ _).mpr (by simp [F])⟩
  rw [he,← narrowSlopes W S h hj]
  refine le_antisymm hf.differentiableOn.dimH_image_le ?_
  have hl := (ContinuousLinearMap.fst ℝ (V r →L[ℝ] V m) (V m)).lipschitzWith.dimH_image_le (F '' A)
  rw [image_image] at hl
  change dimH ((fun T => T) '' A) ≤ _ at hl
  rwa [image_id'] at hl

end KFlats
