module
public import KFlats.CantorProduct
open Set Module Metric
open scoped ENNReal
@[expose] public noncomputable section
namespace KFlats

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {b : ℕ}

def extendRows (e : V b ≃ₗ[ℝ] (V b →L[ℝ] ℝ)) :
    ((((X × V b) →L[ℝ] Y) × Y) × V b) × ℝ →ₗ[ℝ] (((X × V b) →L[ℝ] Y × ℝ) × (Y × ℝ)) where
  toFun p := (p.1.1.1.prod ((e p.1.2).comp (ContinuousLinearMap.snd ℝ X (V b))), (p.1.1.2,p.2))
  map_add' := by
    intro p q
    apply Prod.ext
    · apply ContinuousLinearMap.ext
      intro v
      simp
    · rfl
  map_smul' := by
    intro a p
    apply Prod.ext
    · apply ContinuousLinearMap.ext
      intro v
      simp
    · rfl

theorem extendInjective (e : V b ≃ₗ[ℝ] (V b →L[ℝ] ℝ)) :
    Function.Injective (extendRows (X := X) (Y := Y) e) := by
  intro p q h
  have hs := congrArg Prod.fst h
  refine Prod.ext (Prod.ext (Prod.ext ?_ (congrArg (fun u => u.2.1) h)) ?_)
    (congrArg (fun u => u.2.2) h)
  · exact ContinuousLinearMap.ext fun x => congrArg Prod.fst (DFunLike.congr_fun hs x)
  · exact e.injective (ContinuousLinearMap.ext fun v =>
      congrArg Prod.snd (DFunLike.congr_fun hs ((0 : X),v)))

theorem smallEquality (h b j z : ℕ) (s u : ℝ) (hs : 0 < s) (hh : ⌈s⌉₊ = h)
    (hu : 0 < u) (hu' : u ≤ s-h+1) (hu1 : u < 1) :
    let t := (b : ℝ)*(j+z+1) + (h+1 : ℝ)*j + u
    ∃ (P : Set (((V h × V b) →L[ℝ] (V j × V z) × ℝ) × ((V j × V z) × ℝ)))
      (E : Set ((V h × V b) × (V j × V z) × ℝ)),
      IsCompact P ∧ P.Nonempty ∧ IsCompact E ∧
      dimH P = ENNReal.ofReal t ∧ dimH E = ENNReal.ofReal (index (j+z+1) (h+b) s t) ∧
      ∀ l ∈ P, dimH (E ∩ (flat l.1 l.2 : Set _)) = ENNReal.ofReal s := by
  intro t
  let d := (h+1 : ℝ)*j + b*(j+(z:ℝ))
  have hd : (j : ℝ) ≤ d := by
    unfold d
    nlinarith [show (0 : ℝ) ≤ h*(j:ℝ) by positivity,
      show (0:ℝ) ≤ b*(j+(z:ℝ)) by positivity]
  obtain ⟨P,E,U,_,_,cp,hp,ce,dP,dE,he,hL⟩ :=
    fractionalTrace h b j z s d hs.le (hh ▸ Nat.le_ceil s) hd le_rfl
  obtain ⟨C,hC,cC,_,dC⟩ := universalFactor hu hu1
  let e : V b ≃ₗ[ℝ] (V b →L[ℝ] ℝ) := LinearEquiv.ofFinrankEq _ _
    (by rw [slopeRank,finrank_self,mul_one])
  let L := extendRows (X := V h) (Y := V j × V z) e
  let R := LinearEquiv.prodAssoc ℝ (V h × V b) (V j × V z) ℝ
  let A := P ×ˢ closedBall (0 : V b) 1
  have ha : A.Nonempty := hp.prod ⟨_,mem_closedBall_self zero_le_one⟩
  have ne : E.Nonempty := by
    obtain ⟨l,hl⟩ := hp
    obtain ⟨x,hx,_⟩ := (hL l hl).1
    exact ⟨x,hx⟩
  refine ⟨L '' (A ×ˢ C),R '' (E ×ˢ C),
    ((cp.prod (isCompact_closedBall _ _)).prod cC).image L.continuous_of_finiteDimensional,
    (ha.prod hC).image _,(ce.prod cC).image R.toLinearMap.continuous_of_finiteDimensional,?_,?_,?_⟩
  · rw [embeddingDimension _ (extendInjective e),dC _ A ha,compactProduct P hp b,dP,
      ← ENNReal.ofReal_natCast,← ENNReal.ofReal_add (by unfold d; positivity) (by positivity),
      ← ENNReal.ofReal_add (by unfold d; positivity) hu.le]
    congr 1
    unfold t d
    ring
  · have hr : residual (j+z+1) (h+b) s t = ((⌈s⌉₊ : ℝ)+1)*j+u := by
      unfold residual t
      rw [hh]
      push_cast
      rw [add_sub_cancel_left,add_assoc,add_sub_cancel_left,max_eq_right (by positivity)]
    have g : rowGain (s-h+1) u = u := min_eq_left (le_min (by linarith) hu1.le)
    have hi : dimH (R '' (E ×ˢ C)) = dimH (E ×ˢ C) :=
      embeddingDimension R.toLinearMap R.injective _
    rw [hi,dC _ E ne,dE,index,ite_eq_right hs.ne',gainValue hs j hr hu.le
      (by rw [hh]; linarith [Nat.cast_nonneg (α := ℝ) h]),gain,hh,g,
      ENNReal.ofReal_add hs.le (by positivity), ENNReal.ofReal_add (by positivity) hu.le,
      ENNReal.ofReal_natCast,add_assoc]
  · rintro _ ⟨⟨⟨l,v⟩,w⟩,⟨⟨hl,_⟩,hw⟩,rfl⟩
    have hef := (hL l hl).2
    rw [markDimension] at hef ⊢
    refine Eq.trans (congrArg dimH ?_) hef
    ext x
    constructor
    · rintro ⟨⟨p,y⟩,⟨hp',_⟩,eq⟩
      have ep : p = (x,l.1 x+l.2) := congrArg (fun q => (q.1,q.2.1)) eq
      rw [ep] at hp'; exact hp'
    · intro hx
      have hz : x.2 = 0 := by
        change (x,l.1 x+l.2) ∈ E at hx
        rw [he] at hx
        obtain ⟨_,_,_,_,eq⟩ := hx
        exact congrArg (fun p => p.1.2) eq
      refine ⟨((x,l.1 x+l.2),w),⟨hx,hw⟩,?_⟩
      change (x,l.1 x+l.2,w) = (x,l.1 x+l.2,e v x.2+w)
      rw [hz,map_zero,zero_add]

end KFlats
