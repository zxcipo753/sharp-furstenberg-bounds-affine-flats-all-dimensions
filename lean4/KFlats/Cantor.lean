module
public import KFlats.Bounds
public import Mathlib.Analysis.Real.Cardinality

open Cardinal Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
public noncomputable section
namespace KFlats

variable {c : ℝ}

theorem cantorCompact (hc : 0 ≤ c) (hc' : c < 1) : IsCompact (range (cantorFunction c)) := by
  apply isCompact_range
  apply continuous_tsum (f := fun n f => cantorFunctionAux c f n) _
    (summable_geometric_of_lt_one hc hc')
  · intro n f
    cases h : f n <;> simp [h,Real.norm_eq_abs,abs_of_nonneg hc,pow_nonneg hc]
  · intro n
    exact (continuous_of_discreteTopology (f := fun b : Bool => cond b (c^n) (0:ℝ))).comp
      (continuous_apply n)

theorem cantorBounds (hc : 0 ≤ c) (hc' : c ≤ 1/2) (f : ℕ → Bool) :
    0 ≤ cantorFunction c f ∧ cantorFunction c f ≤ 2 := by
  have h1 : c < 1 := by linarith
  refine ⟨tsum_nonneg fun _ => cantorFunctionAux_nonneg hc,?_⟩
  have h := cantorFunction_le (f := f) (g := fun _ => true) hc h1 (by simp)
  have he : cantorFunction c (fun _ => true) = (1-c)⁻¹ := by
    simp [cantorFunction,tsum_geometric_of_lt_one hc h1]
  rw [he] at h
  exact h.trans ((inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-c)).mpr (by linarith))

theorem binaryRange : Icc (0:ℝ) 2 ⊆ range (cantorFunction (1/2)) := by
  have aux (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 2) :
      ∃ f, dist x (cantorFunction (1/2) f) ≤ 2 * (1/2)^n := by
    induction n generalizing x with
    | zero =>
      let f := fun _ : ℕ => false
      have h := cantorBounds (c := 1/2) (by norm_num) le_rfl f
      refine ⟨f,?_⟩
      rw [Real.dist_eq,abs_le,pow_zero]
      constructor <;> linarith [hx.1,hx.2]
    | succ n ih =>
      let b : Bool := decide (1 ≤ x)
      let a : ℝ := cond b 1 0
      have he : 2*(x-a) ∈ Icc (0:ℝ) 2 := by
        by_cases h : 1 ≤ x
        · have ha : a = 1 := by simp [a,b,h]
          constructor <;> linarith [hx.1,hx.2]
        · have ha : a = 0 := by simp [a,b,h]
          constructor <;> linarith [hx.1,hx.2]
      obtain ⟨f,hf⟩ := ih _ he
      let g : ℕ → Bool := fun i => Nat.casesOn i b f
      refine ⟨g,?_⟩
      rw [cantorFunction_succ g (by norm_num) (by norm_num)]
      change dist x (a + 1/2 * cantorFunction (1/2) f) ≤ _
      rw [Real.dist_eq,abs_le] at hf
      rw [Real.dist_eq,abs_le,pow_succ]
      constructor <;> linarith
  intro x hx
  rw [← (cantorCompact (c := 1/2) (by norm_num) (by norm_num)).isClosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨f,hf⟩ := aux n x hx
  exact ⟨_,mem_range_self f,hf.trans_lt (by linarith)⟩

theorem cylinderBound (hc : 0 ≤ c) (hc' : c ≤ 1/2) (n : ℕ) (f g : ℕ → Bool)
    (h : ∀ i < n, f i = g i) :
    |cantorFunction c f - cantorFunction c g| ≤ 2*c^n := by
  induction n generalizing f g with
  | zero =>
    rw [abs_le,pow_zero]
    constructor <;> linarith [cantorBounds hc hc' f,cantorBounds hc hc' g]
  | succ n ih =>
    have ht : c < 1 := by linarith
    rw [cantorFunction_succ f hc ht,cantorFunction_succ g hc ht,h 0 (by omega),
      add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg hc,pow_succ]
    exact (mul_le_mul_of_nonneg_left (ih (fun i => f (i+1)) (fun i => g (i+1))
      (fun i hi => h _ (by omega))) hc).trans_eq (by ring)

theorem cylinderGap (hc : 0 < c) (hc' : c < 1/2) (n : ℕ) (f g : ℕ → Bool)
    (h : ∀ i < n, f i = g i) (hn : f n ≠ g n) :
    (1-2*c)*c^n ≤ |cantorFunction c f - cantorFunction c g| := by
  have ht : c < 1 := by linarith
  induction n generalizing f g with
  | zero =>
    have hf := cantorBounds hc.le hc'.le (fun i => f (i+1))
    have hg := cantorBounds hc.le hc'.le (fun i => g (i+1))
    rw [cantorFunction_succ f hc.le ht,cantorFunction_succ g hc.le ht,pow_zero]
    cases h1 : f 0 <;> cases h2 : g 0 <;> simp [h1,h2] at hn ⊢
    · rw [← sub_le_iff_le_add]; refine le_trans ?_ (neg_le_abs _); nlinarith [hf.2,hg.1]
    · rw [← sub_le_iff_le_add]; refine le_trans ?_ (le_abs_self _); nlinarith [hf.1,hg.2]
  | succ n ih =>
    rw [cantorFunction_succ f hc.le ht,cantorFunction_succ g hc.le ht,h 0 (by omega),
      add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hc,pow_succ]
    exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_left
      (ih (fun i => f (i+1)) (fun i => g (i+1)) (fun i hi => h _ (by omega)) hn) hc.le)


theorem cantorDimension (hc : 0 < c) (hc' : c < 1/2)
    {s : ℝ≥0} (hs : 0 < s) (he : c ^ (s : ℝ) = 1/2) :
    dimH (range (cantorFunction c)) = s := by
  classical
  have hs' : 0 < (s : ℝ) := hs
  have ht : c < 1 := by linarith
  have hexp (n : ℕ) : (c^n) ^ (s : ℝ) = (1/2 : ℝ)^n := by
    rw [← Real.rpow_natCast_mul hc.le,mul_comm,Real.rpow_mul_natCast hc.le,he]
  apply le_antisymm
  · let T := fun n (a : Fin n → Bool) =>
      {x | ∃ f, cantorFunction c f = x ∧ ∀ i : Fin n, f i.val = a i}
    have hd (n : ℕ) (a : Fin n → Bool) : ediam (T n a) ≤ ENNReal.ofReal (2*c^n) := by
      apply ediam_le
      rintro _ ⟨f,rfl,hf⟩ _ ⟨g,rfl,hg⟩
      rw [edist_dist,Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (cylinderBound hc.le hc'.le n f g
        (fun i hi => (hf ⟨i,hi⟩).trans (hg ⟨i,hi⟩).symm))
    have hcov (n : ℕ) : range (cantorFunction c) ⊆ ⋃ a, T n a := by
      rintro _ ⟨f,rfl⟩
      exact mem_iUnion.mpr ⟨fun i => f i.val,f,rfl,fun _ => rfl⟩
    have hm : Tendsto (fun n : ℕ => ENNReal.ofReal (2*c^n)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hc.le ht).const_mul 2)
    apply dimH_le_of_hausdorffMeasure_ne_top
    refine ne_of_lt ((Measure.hausdorffMeasure_le_liminf_sum _ _ _ hm T
      (.of_forall hd) (.of_forall hcov)).trans_lt ?_)
    refine lt_of_le_of_lt (b := ENNReal.ofReal ((2:ℝ)^(s:ℝ))) ?_ ENNReal.ofReal_lt_top
    refine liminf_le_of_frequently_le ?_
    apply Eventually.frequently
    refine .of_forall fun n => ?_
    refine le_trans (Finset.sum_le_sum fun a _ => ENNReal.rpow_le_rpow (hd n a) hs'.le) ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      nsmul_eq_mul]
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hs'.le,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity),Real.mul_rpow (by norm_num) (by positivity),hexp]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    rw [mul_left_comm,← mul_pow]
    norm_num
  · let F := fun x => cantorFunction (1/2) (Function.invFun (cantorFunction c) x)
    have hf (f : ℕ → Bool) : F (cantorFunction c f) = cantorFunction (1/2) f :=
      congrArg (cantorFunction (1/2)) (Function.leftInverse_invFun (cantorFunction_injective hc hc') f)
    have h0 : 0 < 1-2*c := by linarith
    let L : ℝ≥0 := ⟨2/(1-2*c)^(s : ℝ),by positivity⟩
    have hH : HolderOnWith L s F (range (cantorFunction c)) := by
      rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩
      rw [hf,hf]
      by_cases h : f = g
      · rw [h,edist_self]; exact zero_le
      have hex := Function.ne_iff.mp h
      let n := Nat.find hex
      have hmin : ∀ i < n, f i = g i := fun i hi => of_not_not (Nat.find_min hex hi)
      have hsep := cylinderGap hc hc' n f g hmin (Nat.find_spec hex)
      rw [edist_dist,edist_dist,Real.dist_eq,Real.dist_eq,ENNReal.coe_nnreal_eq,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs'.le,
        ← ENNReal.ofReal_mul L.coe_nonneg]
      apply ENNReal.ofReal_le_ofReal
      refine (cylinderBound (by norm_num) le_rfl n f g hmin).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (by positivity) hsep hs'.le) L.coe_nonneg)
      rw [Real.mul_rpow h0.le (by positivity),hexp]
      change _ ≤ 2/(1-2*c)^(s:ℝ) * _
      rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    have sub : Icc (0:ℝ) 2 ⊆ F '' range (cantorFunction c) := by
      intro x hx
      obtain ⟨f,rfl⟩ := binaryRange hx
      exact ⟨_,mem_range_self f,hf f⟩
    have hi := (dimH_mono sub).trans (hH.dimH_image_le hs)
    have hI : Icc (0:ℝ) 2 ∈ 𝓝 1 := Icc_mem_nhds (by norm_num) (by norm_num)
    rw [Real.dimH_of_mem_nhds hI,Module.finrank_self,Nat.cast_one,
      ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_pos.mpr hs).ne')
        (Or.inl ENNReal.coe_ne_top),one_mul] at hi
    exact hi


end KFlats
