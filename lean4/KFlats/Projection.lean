module
public import KFlats.Information
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.Jensen
open Finset
@[expose] public noncomputable section
namespace KFlats

variable {m : ℕ}

def probe (v : Fin m → ℝ) (l : Lines m) : ℝ × ℝ :=
  ∑ i, v i • l i

theorem probeShear (a u : Fin m → ℝ) (z : ℝ) (l : Lines m) :
    probe (a-z • u) l + z • probe u l = probe a l := by
  simp only [probe, Pi.sub_apply, Pi.smul_apply, sub_smul, smul_eq_mul,
    mul_smul, sum_sub_distrib, smul_sum, sub_add_cancel]

def projected (D : ℝ) (v : Fin m → ℝ) (l : Lines m) : ℤ × ℤ :=
  (⌊D*(probe v l).1⌋, ⌊D*(probe v l).2⌋)

theorem secondMoment {ι α : Type} [DecidableEq α] (T : Finset ι)
    (w : ι → ℝ) (f : ι → α) :
    ∑ y ∈ T.image f, (mass T w f y)^2 = ∑ i ∈ T, w i * mass T w f (f i) := by
  rw [← sum_fiberwise_of_maps_to (t := T.image f) (g := f)
    (fun _ h => mem_image_of_mem _ h) (fun i => w i * mass T w f (f i))]
  apply sum_congr rfl
  intro y _
  rw [sq]
  conv_lhs => lhs; unfold mass
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem heavyCells {ι α : Type} [DecidableEq α] (T : Finset ι)
    (w : ι → ℝ) (f : ι → α) (hw : ∀ i ∈ T, 0 ≤ w i) (H : ℝ) :
    (∑ i ∈ T with H < mass T w f (f i), w i) * H ≤
      ∑ y ∈ T.image f, (mass T w f y)^2 := by
  rw [sum_mul, secondMoment]
  refine le_trans (b := ∑ i ∈ T with H < mass T w f (f i), w i * mass T w f (f i))
    (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
  · intro i hi
    exact mul_le_mul_of_nonneg_left (mem_filter.mp hi).2.le (hw _ (mem_filter.mp hi).1)
  · intro i hi _
    exact mul_nonneg (hw _ hi) (sum_nonneg fun _ h => hw _ (mem_filter.mp h).1)

/-- Choose one probe simultaneously for an arbitrary list of depths. -/
theorem selectProbe (V : Finset (Fin m → ℝ)) (hv : V.Nonempty)
    (T : Finset (Lines m)) (w : Lines m → ℝ) (hw : ∀ i ∈ T, 0 ≤ w i)
    (K : Finset ℕ) (H : ℕ → ℝ) (hh : ∀ k ∈ K, 0 < H k) :
    ∃ v ∈ V, (V.card : ℝ) * (∑ k ∈ K,
      ∑ i ∈ T with H k < mass T w (projected (2^k) v) (projected (2^k) v i), w i) ≤
        ∑ k ∈ K, (∑ u ∈ V, ∑ y ∈ T.image (projected (2^k) u),
          (mass T w (projected (2^k) u) y)^2) / H k := by
  let b := fun v k => ∑ i ∈ T with
    H k < mass T w (projected (2^k) v) (projected (2^k) v i), w i
  obtain ⟨v,hv',hmin⟩ := exists_min_image V (fun v => ∑ k ∈ K, b v k) hv
  refine ⟨v,hv',?_⟩
  calc
    _ = ∑ _u ∈ V, ∑ k ∈ K, b v k := by simp [b]
    _ ≤ ∑ u ∈ V, ∑ k ∈ K, b u k := sum_le_sum hmin
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun k hk => (le_div_iff₀ (hh _ hk)).mpr ?_
      rw [sum_mul]
      exact sum_le_sum fun u _ => heavyCells T w (projected (2^k) u) hw (H k)

/-- Original, unnormalized masses in matrix cubes, with a common
denominator for the surviving projected cell. -/
theorem fiberBound {α : Type} [DecidableEq α] (T U B : Finset (Lines m))
    (hsub : B ⊆ U) (hu : U ⊆ T) (w : Lines m → ℝ) (hw : ∀ i ∈ T, 0 ≤ w i)
    (D : ℝ) (v : Fin m → ℝ) (y : ℤ × ℤ)
    (hy : ∀ i ∈ U, projected D v i = y)
    (cube : Lines m → α) {r H : ℝ} (hr : 0 < r) (hH : 0 ≤ H)
    (hden : r ≤ ∑ i ∈ U, w i)
    (htest : ∀ i ∈ B, mass (T.filter (fun j => cube j = cube i)) w (projected D v) y ≤ H) :
    (∑ i ∈ B, w i) / (∑ i ∈ U, w i) ≤ (B.image cube).card * H / r := by
  refine div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) hH) ?_ hr hden
  rw [← massSum B w cube, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro c hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (htest i hi)
  · intro j hj
    obtain ⟨hj',he⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu (hsub hj'),he⟩,hy j (hsub hj')⟩
  · exact fun j hj _ => hw _ (mem_filter.mp (mem_filter.mp hj).1).1

end KFlats
