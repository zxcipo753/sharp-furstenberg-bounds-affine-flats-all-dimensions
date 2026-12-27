module
public import KFlats.Cantor
open Set Metric Module
open scoped ENNReal NNReal
public noncomputable section
namespace KFlats

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem compactProduct (A : Set X) (ha : A.Nonempty) (m : ℕ) :
    dimH (A ×ˢ closedBall (0 : V m) 1) = dimH A + m := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let B := closedBall (0 : V m) 1
  have hb : dimH B = m := by
    rw [Real.dimH_of_mem_nhds (closedBall_mem_nhds _ zero_lt_one),finrank_fin_fun]
  have sub : A ×ˢ B ⊆ A ×ˢ (univ : Set (V m)) := fun _ h => ⟨h.1,mem_univ _⟩
  refine le_antisymm ((dimH_mono sub).trans (productUpper A m)) ?_
  by_cases hm : m = 0
  · subst m
    have hi : Isometry (fun x : X => (x,(0 : V 0))) := by intro x y; simp [Prod.edist_eq]
    rw [Nat.cast_zero,add_zero,← hi.dimH_image]
    exact dimH_mono (by rintro _ ⟨x,hx,rfl⟩; exact ⟨hx,mem_closedBall_self zero_le_one⟩)
  have hpos : 0 < (m : ℝ≥0∞) := by positivity
  rw [add_comm]
  exact fiberDimension _ _ ha hpos (by intro y hy; simpa [hy] using hb.ge)

theorem compactReal (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    ∃ A : Set ℝ, IsCompact A ∧ A.Nonempty ∧ dimH A = ENNReal.ofReal s := by
  rcases hs.eq_or_lt with h|h
  · exact ⟨{0},isCompact_singleton,singleton_nonempty _,by simp [← h]⟩
  let c := (1/2 : ℝ)^s⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hc' : c < 1/2 := by
    have ht := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) ((one_lt_inv₀ h).mpr hs')
    rwa [Real.rpow_one] at ht
  refine ⟨range (Cardinal.cantorFunction c), cantorCompact hc.le (by linarith),
    range_nonempty _,?_⟩
  exact (cantorDimension hc hc' (s := ⟨s,hs⟩) h
    (Real.rpow_inv_rpow (by norm_num) h.ne')).trans (ENNReal.coe_nnreal_eq _)

theorem compactDimension (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ finrank ℝ X) :
    ∃ A : Set X, IsCompact A ∧ (0:X) ∈ A ∧ dimH A = ENNReal.ofReal s := by
  rcases hs'.eq_or_lt with he|he
  · refine ⟨closedBall 0 1,isCompact_closedBall _ _,mem_closedBall_self zero_le_one,?_⟩
    rw [Real.dimH_of_mem_nhds (closedBall_mem_nhds _ zero_lt_one),he,ENNReal.ofReal_natCast]
  let n := ⌊s⌋₊
  have hn : (n : ℝ) ≤ s := Nat.floor_le hs
  have hn' : s < (n : ℝ)+1 := Nat.lt_floor_add_one _
  obtain ⟨A,ha,hne,hA⟩ := compactReal (s-n) (by linarith) (by linarith)
  have hl : finrank ℝ (ℝ × V n) ≤ finrank ℝ X := by
    rw [finrank_prod,finrank_self,finrank_fin_fun,add_comm]
    exact Nat.succ_le_of_lt (by exact_mod_cast hn.trans_lt he)
  obtain ⟨L,hL⟩ := finrank_le_iff_exists_linearMap.mp hl
  let B := A ×ˢ closedBall (0 : V n) 1
  refine ⟨L '' B ∪ {0}, ((ha.prod (isCompact_closedBall _ _)).image
    L.continuous_of_finiteDimensional).union isCompact_singleton,Or.inr rfl,?_⟩
  rw [dimH_union,dimH_singleton,max_eq_left zero_le,embeddingDimension L hL,
    compactProduct A hne,hA,← ENNReal.ofReal_natCast,← ENNReal.ofReal_add
      (sub_nonneg.mpr hn) (by positivity),sub_add_cancel]

theorem fractionalTrace (h b j z : ℕ) (s t : ℝ)
    (hs : 0 ≤ s) (hs' : s ≤ h) (ht : (j : ℝ) ≤ t)
    (ht' : t ≤ (h+1 : ℝ)*j + b*(j+(z : ℝ))) :
    ∃ (P : Set (((V h × V b) →L[ℝ] (V j × V z)) × (V j × V z)))
      (E : Set ((V h × V b) × (V j × V z))),
      ∃ U : Set (V h), IsCompact U ∧ dimH U = ENNReal.ofReal s ∧
      IsCompact P ∧ P.Nonempty ∧ IsCompact E ∧
      dimH P = ENNReal.ofReal t ∧ dimH E = ENNReal.ofReal s + j ∧
      E = {p | ∃ l ∈ P, ∃ x ∈ U,
           p = ((x,0),l.1 (x,0) + l.2)} ∧
      ∀ l ∈ P, (E ∩ (flat l.1 l.2 : Set _)).Nonempty ∧
        dimH (E ∩ (flat l.1 l.2 : Set _)) = ENNReal.ofReal s := by
  obtain ⟨U,cU,hx,dU⟩ := compactDimension (V h) s hs (by rwa [finrank_fin_fun])
  have hd : t-j ≤ (finrank ℝ (Active h b j z) : ℝ) := by
    simp only [Active,finrank_prod,slopeRank,V,finrank_fin_fun,Nat.cast_add,Nat.cast_mul]
    nlinarith
  obtain ⟨S,cS,hS,dS⟩ := compactDimension (Active h b j z) (t-j) (sub_nonneg.mpr ht) hd
  let J := (assemble h b j z).prodMap (LinearMap.inl ℝ (V j) (V z))
  have hj : Function.Injective J := by
    intro p q e
    exact Prod.ext (assemble_injective (congrArg Prod.fst e))
      (congrArg (fun u => u.2.1) e)
  let B := S ×ˢ closedBall (0 : V j) 1
  let P := J '' B
  let F := fun l : (((V h × V b) →L[ℝ] (V j × V z)) × (V j × V z)) × V h =>
    ((l.2,(0 : V b)), l.1.1 (l.2,0) + l.1.2)
  let E := F '' (P ×ˢ U)
  have cp : IsCompact P := (cS.prod (isCompact_closedBall _ _)).image J.continuous_of_finiteDimensional
  have hz : ((0 : Active h b j z),(0 : V j)) ∈ B := ⟨hS,mem_closedBall_self zero_le_one⟩
  have he (p : (V h × V b) × (V j × V z)) :
      p ∈ E ↔ ∃ l ∈ P, ∃ x ∈ U, p = ((x,0),l.1 (x,0) + l.2) := by
    constructor
    · rintro ⟨⟨l,x⟩,⟨hl,hx⟩,rfl⟩
      exact ⟨l,hl,x,hx,rfl⟩
    · rintro ⟨l,hl,x,hx,rfl⟩
      exact ⟨(l,x),⟨hl,hx⟩,rfl⟩
  refine ⟨P,E,U,cU,dU,cp,⟨_,mem_image_of_mem J hz⟩,
    (cp.prod cU).image (by unfold F; fun_prop),?_,?_,Set.ext he,?_⟩
  · rw [show P = _ from rfl, embeddingDimension J hj,compactProduct S ⟨_,hS⟩,dS,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_add (sub_nonneg.mpr ht) (by positivity),
      sub_add_cancel]
  · apply le_antisymm
    · have sub : E ⊆ embed h b j z '' (U ×ˢ univ) := by
        intro p hp
        obtain ⟨l,⟨⟨r,a⟩,_,rfl⟩,x,hu,rfl⟩ := (he p).mp hp
        refine ⟨(x,r.1 x + a),⟨hu,mem_univ _⟩,?_⟩
        simp [embed,J,assemble]
      refine (dimH_mono sub).trans_eq ?_
      rw [embeddingDimension _ embed_injective,productExact U ⟨_,hx⟩,dU]
    · let C := U ×ˢ closedBall (0 : V j) 1
      have sub : embed h b j z '' C ⊆ E := by
        rintro _ ⟨⟨x,a⟩,hx,rfl⟩
        have hb : ((0 : Active h b j z),a) ∈ B := ⟨hS,hx.2⟩
        apply (he _).mpr
        refine ⟨_,mem_image_of_mem J hb,x,hx.1,?_⟩
        simp [J,embed]
      have e := dimH_mono sub
      rw [embeddingDimension _ embed_injective,compactProduct U ⟨_,hx⟩,dU] at e
      exact e
  · intro l hl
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
      dU]

end KFlats
