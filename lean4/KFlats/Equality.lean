module
public import KFlats.Compact

open Set Module Metric
open scoped ENNReal
public noncomputable section
namespace KFlats

theorem zeroEquality (k m : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ ((k : ℝ)+1)*m) :
    ∃ (P : Set ((V k →L[ℝ] V m) × V m)) (E : Set (V k × V m)),
      IsCompact P ∧ P.Nonempty ∧ IsCompact E ∧
      dimH P = ENNReal.ofReal t ∧ dimH E = ENNReal.ofReal (index m k 0 t) ∧
      ∀ l ∈ P, (E ∩ (flat l.1 l.2 : Set _)).Nonempty := by
  let n := k*m
  have hn : (n : ℝ) = (k : ℝ)*m := by simp [n]
  have hr : finrank ℝ (V k →L[ℝ] V m) = n := by rw [slopeRank,finrank_fin_fun,finrank_fin_fun]
  rw [index,ite_eq_left rfl,← hn]
  rcases le_total t (n : ℝ) with h|h
  · obtain ⟨S,hS,hz,hd⟩ := compactDimension (V k →L[ℝ] V m) t ht (by rwa [hr])
    let J := LinearMap.inl ℝ (V k →L[ℝ] V m) (V m)
    refine ⟨J '' S,{0},hS.image J.continuous_of_finiteDimensional,⟨_,mem_image_of_mem J hz⟩,
      isCompact_singleton,?_,?_,?_⟩
    · exact (embeddingDimension J (fun _ _ e => congrArg Prod.fst e) S).trans hd
    · rw [max_eq_left (sub_nonpos.mpr h),dimH_singleton,ENNReal.ofReal_zero]
    · rintro _ ⟨l,_,rfl⟩
      exact ⟨0,rfl,(mem_flat _ _ _).mpr (by simp [J])⟩
  · obtain ⟨A,hA,hz,hd⟩ := compactDimension (V m) (t-n) (sub_nonneg.mpr h)
      (by rw [finrank_fin_fun,hn]; linarith)
    let e : V n ≃L[ℝ] (V k →L[ℝ] V m) :=
      ContinuousLinearEquiv.ofFinrankEq (by rw [hr,finrank_fin_fun])
    let L := (e.toLinearEquiv.toLinearMap.comp (LinearMap.snd ℝ (V m) (V n))).prod
      (LinearMap.fst ℝ (V m) (V n))
    have hi : Function.Injective L := fun _ _ h' => Prod.ext (congrArg Prod.snd h')
      (e.injective (congrArg Prod.fst h'))
    let J := LinearMap.inr ℝ (V k) (V m)
    refine ⟨L '' (A ×ˢ closedBall (0 : V n) 1), J '' A,
      (hA.prod (isCompact_closedBall _ _)).image L.continuous_of_finiteDimensional,
      ⟨_,mem_image_of_mem L (show ((0 : V m),(0 : V n)) ∈ A ×ˢ closedBall 0 1 from
        ⟨hz,mem_closedBall_self zero_le_one⟩)⟩,hA.image J.continuous_of_finiteDimensional,?_,?_,?_⟩
    · rw [embeddingDimension _ hi,compactProduct A ⟨_,hz⟩,hd,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_add (sub_nonneg.mpr h) (by positivity),sub_add_cancel]
    · rw [max_eq_right (sub_nonneg.mpr h),embeddingDimension _ (fun _ _ e' => congrArg Prod.snd e'),hd]
    · rintro _ ⟨⟨a,v⟩,ha,rfl⟩
      exact ⟨J a,mem_image_of_mem J ha.1,(mem_flat _ _ _).mpr (by simp [L,J])⟩

theorem plateauEquality (h b m : ℕ) (s t : ℝ) (hs : 0 < s) (hh : ⌈s⌉₊ = h)
    (ht : 0 ≤ t) (ht' : t ≤ (b : ℝ)*m) :
    ∃ (P : Set (((V h × V b) →L[ℝ] (V 0 × V m)) × (V 0 × V m)))
      (E : Set ((V h × V b) × (V 0 × V m))),
      IsCompact P ∧ P.Nonempty ∧ IsCompact E ∧
      dimH P = ENNReal.ofReal t ∧ dimH E = ENNReal.ofReal (index m (h+b) s t) ∧
      ∀ l ∈ P, dimH (E ∩ (flat l.1 l.2 : Set _)) = ENNReal.ofReal s := by
  have he : s ≤ h := hh ▸ Nat.le_ceil s
  obtain ⟨P,E,_,_,_,cP,hP,cE,dP,dE,_,hL⟩ :=
    fractionalTrace h b 0 m s t hs.le he (by simpa) (by simpa)
  refine ⟨P,E,cP,hP,cE,dP,?_,fun l hl => (hL l hl).2⟩
  rw [invisible hs (by rw [hh,Nat.cast_add,add_sub_cancel_left]; exact ht')]
  simpa using dE

theorem saturatedEquality (h b j z : ℕ) (s u : ℝ) (hs : 0 < s) (hh : ⌈s⌉₊ = h)
    (hu : 2-(s-h+1) ≤ u) (hu' : u ≤ (h : ℝ)+1) :
    let t := (b : ℝ)*(j+1+z) + (h+1 : ℝ)*j + u
    ∃ (P : Set (((V h × V b) →L[ℝ] (V (j+1) × V z)) × (V (j+1) × V z)))
      (E : Set ((V h × V b) × (V (j+1) × V z))),
      IsCompact P ∧ P.Nonempty ∧ IsCompact E ∧
      dimH P = ENNReal.ofReal t ∧ dimH E = ENNReal.ofReal (index (j+1+z) (h+b) s t) ∧
      ∀ l ∈ P, dimH (E ∩ (flat l.1 l.2 : Set _)) = ENNReal.ofReal s := by
  intro t
  have he : s ≤ h := hh ▸ Nat.le_ceil s
  have h1 : 1 ≤ u := by linarith
  have ht : ↑(j+1 : ℕ) ≤ t := by
    unfold t
    push_cast
    nlinarith [show (0:ℝ) ≤ b*(j+1+(z:ℝ)) by positivity,show (0:ℝ) ≤ h*(j:ℝ) by positivity]
  obtain ⟨P,E,_,_,_,cP,hP,cE,dP,dE,_,hL⟩ := fractionalTrace h b (j+1) z s t hs.le he ht
    (by unfold t; push_cast; linarith)
  refine ⟨P,E,cP,hP,cE,dP,?_,fun l hl => (hL l hl).2⟩
  have hr : residual (j+1+z) (h+b) s t = ((⌈s⌉₊ : ℝ)+1)*j+u := by
    unfold residual t
    rw [hh]
    push_cast
    rw [add_sub_cancel_left,add_assoc,add_sub_cancel_left,max_eq_right (by
      have : 0 < u := by linarith
      positivity)]
  have g : rowGain (s-h+1) u = 1 := by
    unfold rowGain
    rw [min_eq_right (by linarith : 1 ≤ (s-h+1+u)/2),min_eq_right h1]
  rw [index,ite_eq_right hs.ne',gainValue hs j hr (by linarith) (by rwa [hh]),gain,hh,g,dE,
    ENNReal.ofReal_add hs.le (by positivity),ENNReal.ofReal_add (by positivity) (by norm_num)]
  simp

end KFlats
