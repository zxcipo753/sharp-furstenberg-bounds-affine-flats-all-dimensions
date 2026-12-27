module
public import KFlats.Information
open Finset
@[expose] public noncomputable section
namespace KFlats

variable {ι α β : Type} [DecidableEq α] [DecidableEq β]

def joint (B : ℕ → ι → α) (c : ι → β) (q : ℕ) (x : ι) := (B q x,c x)

theorem choosePiece (A : Finset ι) (w : ι → ℝ) (B : ℕ → ι → α) (c : ι → β)
    (N : ℕ) {U T C : ℝ} (hU : 0 < U) (hT : 0 < T)
    (hw : ∀ x ∈ A, 0 < w x) (ha : A.Nonempty)
    (hc : ∀ i ≤ N, ∀ z, mass A w (joint B c i) z * T^i ≤ C) :
    ∃ q ≤ N, ∃ x ∈ A,
      let P := A.filter fun y => joint B c q y = joint B c q x
      (∑ y ∈ A, w y) * (T/U)^q ≤ (A.image (joint B c 0)).card * C ∧
      ∀ i, q ≤ i → i ≤ N → ∀ z,
        mass P w (B i) z / (∑ y ∈ P, w y) ≤ 1 / U^(i-q) := by
  let score := fun p : ℕ × ι =>
    mass A w (joint B c p.1) (joint B c p.1 p.2) * U^p.1
  obtain ⟨⟨q,x⟩,hm,hmax⟩ := exists_max_image (range (N+1) ×ˢ A) score
    ((nonempty_range_iff.mpr (by omega)).product ha)
  obtain ⟨hq,hx⟩ := mem_product.mp hm
  have hq' : q ≤ N := Nat.le_of_lt_succ (mem_range.mp hq)
  refine ⟨q,hq',x,hx,?_⟩
  intro P
  have hpos : 0 < ∑ y ∈ P, w y :=
    massPos A w _ hw _ (mem_image_of_mem (joint B c q) hx)
  have hm' (i : ℕ) (hi : i ≤ N) (z : α × β) :
      mass A w (joint B c i) z * U^i ≤ (∑ y ∈ P, w y) * U^q := by
    by_cases h : z ∈ A.image (joint B c i)
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact hmax (i,y) (mem_product.mpr ⟨mem_range.mpr (by omega),hy⟩)
    · have he : (A.filter fun y => joint B c i y = z) = ∅ := by
        ext y
        simp only [mem_filter,notMem_empty,iff_false]
        exact fun h' => h (mem_image.mpr ⟨y,h'.1,h'.2⟩)
      rw [mass,he,sum_empty,zero_mul]
      positivity
  constructor
  · rw [← massSum A w (joint B c 0),sum_mul,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro z _
    have h := hm' 0 (Nat.zero_le _) z
    rw [pow_zero,mul_one] at h
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (T/U)^q)).trans ?_
    rw [div_pow, mul_assoc, mul_div_cancel₀ _ (by positivity)]
    exact hc q hq' _
  · intro i hi hi' z
    have hsub : mass P w (B i) z ≤ mass A w (joint B c i) (z,c x) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun y hy _ => (hw y (mem_filter.mp hy).1).le)
      intro y hy
      obtain ⟨hp,he⟩ := mem_filter.mp hy
      obtain ⟨hy',hj⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hy',Prod.ext he (Prod.mk.inj hj).2⟩
    have h := (mul_le_mul_of_nonneg_right hsub (by positivity : 0 ≤ U^i)).trans
      (hm' i hi' (z,c x))
    rw [div_le_div_iff₀ hpos (by positivity),one_mul]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < U^q)
    rwa [mul_assoc,← pow_add,Nat.sub_add_cancel hi]


theorem peelColumns [DecidableEq ι] (A : Finset ι) (w : ι → ℝ)
    (B : ℕ → ι → α) (c : ι → β) (N : ℕ)
    {U T C ε : ℝ} (hU : 0 < U) (hT : U < T) (hε : 0 < ε)
    (hw : ∀ x ∈ A, 0 < w x)
    (hc : ∀ i ≤ N, ∀ z, mass A w (joint B c i) z * T^i ≤ C) :
    ∃ F : Finset (Finset ι), (F : Set (Finset ι)).Pairwise Disjoint ∧
      (∑ x ∈ A \ F.biUnion id, w x) < ε ∧
      ∀ P ∈ F, P ⊆ A ∧ ∃ q ≤ N, ∃ x ∈ P,
        (∀ y ∈ P, joint B c q y = joint B c q x) ∧
        ε * (T/U)^q ≤ (A.image (joint B c 0)).card * C ∧
        ∀ i, q ≤ i → i ≤ N → ∀ z,
          mass P w (B i) z / (∑ y ∈ P, w y) ≤ 1 / U^(i-q) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : (∑ x ∈ A, w x) < ε
    · exact ⟨∅,by simp,by simpa using h,by simp⟩
    have ha : A.Nonempty := nonempty_iff_ne_empty.mpr (by
      rintro rfl; simp [hε] at h)
    obtain ⟨q,hq,x,hx,hm,hd⟩ := choosePiece A w B c N hU (hU.trans hT) hw ha hc
    let P := A.filter fun y => joint B c q y = joint B c q x
    have hx' : x ∈ P := mem_filter.mpr ⟨hx,rfl⟩
    have hp : P ⊆ A := filter_subset _ _
    have hsub : A \ P ⊆ A := sdiff_subset
    have ht := hU.trans hT
    have hc' (i : ℕ) (hi : i ≤ N) (z : α × β) :
        mass (A \ P) w (joint B c i) z * T^i ≤ C := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hc i hi z)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hsub)
        (fun y hy _ => (hw y (mem_filter.mp hy).1).le)
    obtain ⟨F,hF,he,hp'⟩ := ih (A \ P) (sdiff_ssubset hp ⟨x,hx'⟩)
      (fun y hy => hw y (hsub hy)) hc'
    refine ⟨insert P F,?_,?_,?_⟩
    · rw [coe_insert,Set.pairwise_insert_of_symm]
      exact ⟨hF,fun Q hQ _ => Disjoint.mono_right (hp' Q hQ).1 disjoint_sdiff⟩
    · have eq : A \ (insert P F).biUnion id = (A \ P) \ F.biUnion id := by
        ext y
        simp only [biUnion_insert,id_eq,mem_sdiff,mem_union,not_or,and_assoc]
      rwa [eq]
    · intro Q hQ
      rcases mem_insert.mp hQ with rfl|hQ
      · exact ⟨hp,q,hq,x,hx',fun y hy => (mem_filter.mp hy).2,
          (mul_le_mul_of_nonneg_right (le_of_not_gt h) (by positivity)).trans hm,hd⟩
      · obtain ⟨hQ',k,hk,y,hy,hj,hk',hd'⟩ := hp' Q hQ
        have hC : 0 ≤ C := (show 0 ≤ mass A w (joint B c q) (joint B c q x) * T^q from
          mul_nonneg (sum_nonneg fun a ha' => (hw a (mem_filter.mp ha').1).le)
            (by positivity)).trans (hc q hq _)
        exact ⟨hQ'.trans hsub,k,hk,y,hy,hj,hk'.trans (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_le_card (image_subset_image hsub))) hC),hd'⟩


end KFlats
