module
public import KFlats.Graphs
public import Mathlib.LinearAlgebra.Dimension.Free

open Set Metric Module
open scoped ENNReal
@[expose] public noncomputable section
namespace KFlats

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem embeddingDimension (L : X →ₗ[ℝ] Y) (hi : Function.Injective L) (A : Set X) :
    dimH (L '' A) = dimH A := by
  obtain ⟨g,hg⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine le_antisymm (L.toContinuousLinearMap.lipschitzWith.dimH_image_le A) ?_
  have h : dimH (g '' (L '' A)) ≤ dimH (L '' A) :=
    g.toContinuousLinearMap.lipschitzWith.dimH_image_le _
  rw [image_image] at h
  change dimH ((g.comp L) '' A) ≤ _ at h
  rw [hg] at h
  simpa using h

abbrev V (d : ℕ) := Fin d → ℝ

variable {h b j z : ℕ}

abbrev Active (h b j z : ℕ) :=
  (V h →L[ℝ] V j) × (V b →L[ℝ] (V j × V z))

def assemble (h b j z : ℕ) : Active h b j z →ₗ[ℝ] ((V h × V b) →L[ℝ] (V j × V z)) where
  toFun p := ((ContinuousLinearMap.inl ℝ (V j) (V z)).comp p.1).coprod p.2
  map_add' := by
    intro p q
    ext x <;> simp
  map_smul' := by
    intro r p
    ext x <;> simp

theorem assemble_injective : Function.Injective (assemble h b j z) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨A,B⟩ ha
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro x
    have hx := DFunLike.congr_fun ha (x,0)
    simpa [assemble] using congrArg Prod.fst hx
  · apply ContinuousLinearMap.ext
    intro w
    simpa [assemble, show ((0 : V j),(0 : V z)) = (0 : V j × V z) from rfl] using DFunLike.congr_fun ha (0,w)

def embed (h b j z : ℕ) : (V h × V j) →ₗ[ℝ] ((V h × V b) × (V j × V z)) :=
  (LinearMap.inl ℝ (V h) (V b)).prodMap (LinearMap.inl ℝ (V j) (V z))

theorem embed_injective : Function.Injective (embed h b j z) := by
  intro p q e
  exact Prod.ext (congrArg (fun u => u.1.1) e) (congrArg (fun u => u.2.1) e)

/-- Integer interpolation between the free-row endpoints. The set E is
exactly the trace over the closed unit ball with the unused inputs zero. -/
theorem compactTrace (h b j z d : ℕ) (hd : d ≤ h*j + b*(j+z)) :
    ∃ (P : Set (((V h × V b) →L[ℝ] (V j × V z)) × (V j × V z)))
      (E : Set ((V h × V b) × (V j × V z))),
      IsCompact P ∧ P.Nonempty ∧ IsCompact E ∧
      dimH P = ↑(d+j) ∧ dimH E = ↑(h+j) ∧
      E = {p | ∃ l ∈ P, ∃ x ∈ closedBall (0 : V h) 1,
           p = ((x,0),l.1 (x,0) + l.2)} ∧
      ∀ l ∈ P, (E ∩ (flat l.1 l.2 : Set _)).Nonempty ∧
        dimH (E ∩ (flat l.1 l.2 : Set _)) = h := by
  have hdim : finrank ℝ (V d) ≤ finrank ℝ (Active h b j z) := by
    simpa only [Active, finrank_prod, slopeRank, V, finrank_fin_fun] using hd
  obtain ⟨L,hL⟩ := finrank_le_iff_exists_linearMap.mp hdim
  let J := ((assemble h b j z).comp L).prodMap (LinearMap.inl ℝ (V j) (V z))
  have hj : Function.Injective J := by
    intro p q e
    exact Prod.ext (hL (assemble_injective (congrArg Prod.fst e)))
      (congrArg (fun u => u.2.1) e)
  let B := closedBall (0 : V d × V j) 1
  let U := closedBall (0 : V h) 1
  let P := J '' B
  let F := fun l : (((V h × V b) →L[ℝ] (V j × V z)) × (V j × V z)) × V h =>
    ((l.2,(0 : V b)), l.1.1 (l.2,0) + l.1.2)
  let E := F '' (P ×ˢ U)
  have cp : IsCompact P := (isCompact_closedBall _ _).image J.continuous_of_finiteDimensional
  have hz : (0 : V d × V j) ∈ B := mem_closedBall_self zero_le_one
  have he (p : (V h × V b) × (V j × V z)) :
      p ∈ E ↔ ∃ l ∈ P, ∃ x ∈ U, p = ((x,0),l.1 (x,0) + l.2) := by
    constructor
    · rintro ⟨⟨l,x⟩,⟨hl,hx⟩,rfl⟩
      exact ⟨l,hl,x,hx,rfl⟩
    · rintro ⟨l,hl,x,hx,rfl⟩
      exact ⟨(l,x),⟨hl,hx⟩,rfl⟩
  refine ⟨P,E,cp,⟨_,mem_image_of_mem J hz⟩,
    (cp.prod (isCompact_closedBall _ _)).image (by unfold F; fun_prop),?_,?_,Set.ext he,?_⟩
  · rw [show P = _ from rfl, embeddingDimension J hj,
      Real.dimH_of_mem_nhds (closedBall_mem_nhds _ zero_lt_one)]
    simp [V, finrank_prod]
  · apply le_antisymm
    · have sub : E ⊆ embed h b j z '' univ := by
        intro p hp
        obtain ⟨l,⟨⟨r,a⟩,_,rfl⟩,x,_,rfl⟩ := (he p).mp hp
        refine ⟨(x,(L r).1 x + a),mem_univ _,?_⟩
        simp [embed,J,assemble]
      refine (dimH_mono sub).trans_eq ?_
      rw [embeddingDimension _ embed_injective, Real.dimH_univ_eq_finrank]
      simp [V, finrank_prod]
    · let C := closedBall (0 : V h × V j) 1
      have sub : embed h b j z '' C ⊆ E := by
        rintro _ ⟨⟨x,a⟩,hx,rfl⟩
        simp only [C, mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hx
        have hb : ((0 : V d),a) ∈ B := by
          simp [B, mem_closedBall, Prod.norm_def, hx.2]
        apply (he _).mpr
        refine ⟨_,mem_image_of_mem J hb,x,by simpa [U,mem_closedBall] using hx.1,?_⟩
        simp [J,embed]
      have e := dimH_mono sub
      rw [embeddingDimension _ embed_injective,
        Real.dimH_of_mem_nhds (closedBall_mem_nhds _ zero_lt_one)] at e
      simpa [V,finrank_prod] using e
  · intro l hl
    have hx : (0 : V h) ∈ U := mem_closedBall_self zero_le_one
    refine ⟨⟨_, (he _).mpr ⟨l,hl,0,hx,rfl⟩,(mem_flat _ _ _).mpr rfl⟩,?_⟩
    rw [markDimension]
    have eq : {x | (x, l.1 x + l.2) ∈ E} = (LinearMap.inl ℝ (V h) (V b)) '' U := by
      ext x
      constructor
      · intro hmem
        obtain ⟨_,_,u,hu,heq⟩ := (he _).mp hmem
        exact ⟨u,hu,congrArg Prod.fst heq.symm⟩
      · rintro ⟨u,hu,rfl⟩
        exact (he _).mpr ⟨l,hl,u,hu,rfl⟩
    rw [eq, embeddingDimension _ (fun _ _ e => congrArg Prod.fst e),
      Real.dimH_of_mem_nhds (closedBall_mem_nhds _ zero_lt_one),finrank_fin_fun]

end KFlats
