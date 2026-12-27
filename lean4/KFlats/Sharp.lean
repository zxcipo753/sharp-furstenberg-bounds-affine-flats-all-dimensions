module
public import KFlats.Product
public import KFlats.Index
public import Mathlib.Tactic.NormNum

open Set MeasureTheory
open scoped ENNReal NNReal
public noncomputable section
namespace KFlats

theorem invisible {m k : ℕ} {s t : ℝ} (hs : 0 < s)
    (ht : t ≤ ((k : ℝ)-⌈s⌉₊)*m) : index m k s t = s := by
  have he : residual m k s t = ((⌈s⌉₊ : ℝ)+1)*↑(0:ℕ)+0 := by
    simp [residual,max_eq_left (sub_nonpos.mpr ht)]
  rw [index,ite_eq_right hs.ne',gainValue hs 0 he le_rfl (by positivity),gain,
    rowZero (by linarith [Nat.ceil_lt_add_one hs.le])]
  simp

theorem plateauBound {m k : ℕ} {s t : ℝ} (hs : 0 < s)
    (ht : t ≤ ((k : ℝ)-⌈s⌉₊)*m)
    (E : Set (EuclideanSpace ℝ (Fin (k+m))))
    (P : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (k+m))))) (hp : P.Nonempty)
    (h : ∀ L ∈ P, ENNReal.ofReal s ≤ dimH (E ∩ (L : Set _))) :
    ENNReal.ofReal (index m k s t) ≤ dimH E := by
  obtain ⟨L,hl⟩ := hp
  rw [invisible hs ht]
  exact (h L hl).trans (dimH_mono inter_subset_left)

theorem planeTableLow {s t : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    (t ≤ 2 → index 2 2 s t = s) ∧
    (2 ≤ t → t ≤ 4 → index 2 2 s t = s + rowGain s (t-2)) ∧
    (4 ≤ t → t ≤ 6 → index 2 2 s t = s + (1 + rowGain s (t-4))) := by
  have hc : ⌈s⌉₊ = 1 := (Nat.ceil_eq_iff one_ne_zero).mpr (by simpa using And.intro hs hs')
  refine ⟨fun ht => invisible hs (by rw [hc]; norm_num; linarith),?_,?_⟩
  · intro h h'
    have he : residual 2 2 s t = ((⌈s⌉₊ : ℝ)+1)*↑(0:ℕ)+(t-2) := by
      unfold residual
      rw [hc]; norm_num; exact h
    rw [index,ite_eq_right hs.ne',gainValue hs _ he (by linarith) (by rw [hc]; norm_num; linarith)]
    simp [gain,hc]
  · intro h h'
    have he : residual 2 2 s t = ((⌈s⌉₊ : ℝ)+1)*↑(1:ℕ)+(t-4) := by
      unfold residual
      rw [hc]; norm_num; rw [max_eq_right (by linarith)]; ring
    rw [index,ite_eq_right hs.ne',gainValue hs _ he (by linarith) (by rw [hc]; norm_num; linarith)]
    simp [gain,hc]

theorem planeTableHigh {s t : ℝ} (hs : 1 < s) (hs' : s ≤ 2) :
    (0 ≤ t → t ≤ 3 → index 2 2 s t = s + rowGain (s-1) t) ∧
    (3 ≤ t → t ≤ 6 → index 2 2 s t = s + (1 + rowGain (s-1) (t-3))) := by
  have hc : ⌈s⌉₊ = 2 := (Nat.ceil_eq_iff (by decide)).mpr (by norm_num; exact ⟨hs,hs'⟩)
  have hp : 0 < s := by linarith
  have he : s - (⌈s⌉₊ : ℝ) + 1 = s-1 := by rw [hc]; push_cast; ring
  constructor
  · intro h h'
    have hh : residual 2 2 s t = ((⌈s⌉₊ : ℝ)+1)*↑(0:ℕ)+t := by simp [residual,hc,max_eq_right h]
    rw [index,ite_eq_right hp.ne',gainValue hp _ hh h (by rw [hc]; norm_num; exact h'),he]
    simp [gain]
  · intro h h'
    have hh : residual 2 2 s t = ((⌈s⌉₊ : ℝ)+1)*↑(1:ℕ)+(t-3) := by
      unfold residual
      rw [hc]; norm_num; linarith
    rw [index,ite_eq_right hp.ne',gainValue hp _ hh (by linarith) (by rw [hc]; norm_num; linarith),he]
    simp [gain]

theorem planeNumbers : index 2 2 (1/2) (7/2) = 3/2 ∧ index 2 2 (3/2) (7/2) = 3 := by
  rw [(planeTableLow (s := 1/2) (t := 7/2) (by norm_num) (by norm_num)).2.1
    (by norm_num) (by norm_num),
    (planeTableHigh (s := 3/2) (t := 7/2) (by norm_num) (by norm_num)).2
    (by norm_num) (by norm_num)]
  norm_num [rowGain,min_def]

/-- d slope variables, j intercept variables. All active rows but the last
are full. With j = 0 only the unused columns vary. -/
theorem sharpIntegral (h b j z d : ℕ) (hd : d ≤ h*j + b*(j+z))
    (hl : j = 0 ∨ h*j + b*(j+z) ≤ d+h) :
    ∃ (P : Set (((V h × V b) →L[ℝ] (V j × V z)) × (V j × V z)))
      (E : Set ((V h × V b) × (V j × V z))),
      IsCompact P ∧ P.Nonempty ∧ IsCompact E ∧
      dimH P = ↑(d+j) ∧ dimH E = ENNReal.ofReal (index (j+z) (h+b) h (d+j)) ∧
      ∀ l ∈ P, (E ∩ (flat l.1 l.2 : Set _)).Nonempty ∧
        dimH (E ∩ (flat l.1 l.2 : Set _)) = h := by
  obtain ⟨P,E,cp,hp,ce,hP,hE,_,hh⟩ := compactTrace h b j z d hd
  refine ⟨P,E,cp,hp,ce,hP,?_,hh⟩
  have hd' : (d : ℝ) ≤ h*j + (b : ℝ)*(j+z) := by exact_mod_cast hd
  suffices hv : index (j+z) (h+b) h (d+j) = h+(j : ℝ) by
    rw [hv,hE,ENNReal.ofReal_add (by positivity) (by positivity)]
    simp
  by_cases h0 : h = 0
  · subst h
    simp only [index,Nat.cast_zero,zero_add,ite_true,Nat.cast_add]
    rcases hl with rfl|hl
    · simp at hd' ⊢
      linarith
    · have hl' : (b : ℝ)*(j+z) ≤ d := by
        simp only [zero_mul,zero_add,add_zero] at hl
        exact_mod_cast hl
      rw [max_eq_right (by nlinarith [Nat.cast_nonneg (α := ℝ) j])]
      push_cast at hd'
      nlinarith
  have hs : 0 < (h : ℝ) := by positivity
  rcases j with _|j
  · rw [invisible hs]
    · simp
    · rw [Nat.ceil_natCast]
      push_cast
      simp at hd' ⊢; exact hd'
  have hl' : (h : ℝ)*(j+1) + (b : ℝ)*(j+1+z) ≤ d+(h : ℝ) := by
    exact_mod_cast hl.resolve_left (by omega)
  push_cast at hd'
  let u := (d : ℝ) + 1 - b*(j+1+(z : ℝ)) - h*j
  have hu : 1 ≤ u := by unfold u; nlinarith
  have hu' : u ≤ (⌈(h : ℝ)⌉₊ : ℝ)+1 := by
    rw [Nat.ceil_natCast]
    unfold u
    nlinarith
  have he : residual (j+1+z) (h+b) h (d+↑(j+1 : ℕ)) = ((⌈(h : ℝ)⌉₊ : ℝ)+1)*j+u := by
    unfold residual
    rw [Nat.ceil_natCast]
    push_cast
    rw [max_eq_right (by nlinarith [Nat.cast_nonneg (α := ℝ) j])]
    unfold u
    ring
  rw [index,ite_eq_right hs.ne',gainValue hs _ he (by linarith) hu',gain,Nat.ceil_natCast,
    sub_self,zero_add]
  have hu1 : rowGain 1 u = 1 := by
    unfold rowGain
    rw [min_eq_right (by linarith : 1 ≤ (1+u)/2),min_eq_right hu]
  rw [hu1]
  push_cast
  ring

end KFlats
