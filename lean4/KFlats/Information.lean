module
public import KFlats.Incidence
open Finset Real
@[expose] public noncomputable section
namespace KFlats

def mass {ι α : Type} [DecidableEq α] (T : Finset ι) (p : ι → ℝ) (f : ι → α) (y : α) :=
  ∑ i ∈ T with f i = y, p i

theorem massSum {ι α : Type} [DecidableEq α] (T : Finset ι) (p : ι → ℝ) (f : ι → α) :
    ∑ y ∈ T.image f, mass T p f y = ∑ i ∈ T, p i :=
  sum_fiberwise_of_maps_to (fun _ hi => mem_image_of_mem f hi) p

theorem massPos {ι α : Type} [DecidableEq α] (T : Finset ι)
    (p : ι → ℝ) (f : ι → α) (hp : ∀ i ∈ T, 0 < p i) (y : α) (hy : y ∈ T.image f) :
    0 < mass T p f y := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact sum_pos (fun j hj => hp _ (mem_filter.mp hj).1) ⟨i, mem_filter.mpr ⟨hi,rfl⟩⟩

theorem gibbsPoint {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p * (log q - log p) ≤ q - p := by
  have h := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at h
  exact (mul_le_mul_of_nonneg_left h hp.le).trans_eq (by field_simp)

theorem pairedEntropy {ι α : Type} [DecidableEq α] (T : Finset ι)
    (p : ι → ℝ) (f g : ι → α) (hp : ∀ i ∈ T, 0 < p i)
    (hn : ∑ i ∈ T, p i = 1) (hi : Set.InjOn (fun i => (f i,g i)) (T : Set ι)) :
    ∑ i ∈ T, p i * (log (mass T p f (f i)) + log (mass T p g (g i)) - log (p i)) ≤ 0 := by
  let q := fun z : α × α => mass T p f z.1 * mass T p g z.2
  have hq : ∑ i ∈ T, q (f i,g i) ≤ ∑ z ∈ T.image f ×ˢ T.image g, q z := by
    apply sum_le_sum_of_injOn _ hi
    · intro z hz
      obtain ⟨i,h,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_image_of_mem _ h, mem_image_of_mem _ h⟩
    · exact fun _ _ => le_rfl
    · intro z hz _
      exact mul_nonneg (massPos T p f hp _ (mem_product.mp hz).1).le
        (massPos T p g hp _ (mem_product.mp hz).2).le
  have htot : ∑ z ∈ T.image f ×ˢ T.image g, q z = 1 := by
    rw [sum_product]
    simp only [q, ← mul_sum, massSum, hn, mul_one]
  calc
    _ ≤ ∑ i ∈ T, (q (f i,g i) - p i) := by
      apply sum_le_sum
      intro i h
      have ha := massPos T p f hp _ (mem_image_of_mem _ h)
      have hb := massPos T p g hp _ (mem_image_of_mem _ h)
      rw [← log_mul ha.ne' hb.ne']
      exact gibbsPoint (hp i h) (mul_pos ha hb)
    _ ≤ 0 := by rw [sum_sub_distrib, hn]; linarith

abbrev Sample (m : ℕ) := Σ _ : Lines m, ℝ × ℝ

/-- Natural-log units. Each window has its own line-dependent time kernel.
The two log ratios are the individual information densities. -/
theorem twoWindowInfo {m : ℕ} {D τ : ℝ} (ht : 0 < τ)
    (L : Finset (Lines m)) (A B : Lines m → Finset ℝ) (hs : separated D τ L)
    (hw : ∀ l ∈ L, ∀ x ∈ A l, ∀ y ∈ B l, 0 ≤ x ∧ y ≤ 1 ∧ τ ≤ y-x)
    (w : Lines m → ℝ) (a b : Lines m → ℝ → ℝ)
    (hw0 : ∀ l ∈ L, 0 < w l) (hw1 : ∑ l ∈ L, w l = 1)
    (ha : ∀ l ∈ L, (∀ x ∈ A l, 0 < a l x) ∧ ∑ x ∈ A l, a l x = 1)
    (hb : ∀ l ∈ L, (∀ y ∈ B l, 0 < b l y) ∧ ∑ y ∈ B l, b l y = 1) :
    let T := L.sigma fun l => A l ×ˢ B l
    let p := fun z : Sample m => w z.1 * a z.1 z.2.1 * b z.1 z.2.2
    let f := fun z : Sample m => observe D z.1 z.2.1
    let g := fun z : Sample m => observe D z.1 z.2.2
    ∑ l ∈ L, w l * (-log (w l)) ≤
      ∑ z ∈ T, p z * ((log (a z.1 z.2.1) - log (mass T p f (f z))) +
        (log (b z.1 z.2.2) - log (mass T p g (g z)))) := by
  intro T p f g
  have avg (r : Lines m → ℝ) : ∑ z ∈ T, p z * r z.1 = ∑ l ∈ L, w l * r l := by
    unfold T
    rw [sum_sigma]
    apply sum_congr rfl
    intro l hl
    rw [sum_product]
    simp only [p, ← sum_mul, ← mul_sum, (hb l hl).2, (ha l hl).2, mul_one]
  have hn : ∑ z ∈ T, p z = 1 := by simpa [hw1] using avg (fun _ => 1)
  have hp : ∀ z ∈ T, 0 < p z := by
    intro z hz
    obtain ⟨hl,h⟩ := mem_sigma.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact mul_pos (mul_pos (hw0 _ hl) ((ha _ hl).1 _ hx)) ((hb _ hl).1 _ hy)
  have hk := pairedEntropy T p f g hp hn (pairInjection ht L A B hs hw)
  rw [← avg (fun l => -log (w l)), ← sub_nonpos, ← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) hk
  intro z hz
  obtain ⟨hl,h⟩ := mem_sigma.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp h
  have h0 := hw0 _ hl
  have h1 := (ha _ hl).1 _ hx
  have h2 := (hb _ hl).1 _ hy
  have he : log (p z) = log (w z.1) + log (a z.1 z.2.1) + log (b z.1 z.2.2) := by
    unfold p
    rw [log_mul (mul_pos h0 h1).ne' h2.ne', log_mul h0.ne' h1.ne']
  rw [he]
  exact le_of_eq (by ring)

end KFlats
