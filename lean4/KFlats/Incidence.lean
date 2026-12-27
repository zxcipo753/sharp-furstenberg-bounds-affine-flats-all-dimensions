module
public import KFlats.Index

open Finset
@[expose] public noncomputable section
namespace KFlats

abbrev Lines (m : ℕ) := Fin m → ℝ × ℝ

variable {m : ℕ}

def observe (D : ℝ) (l : Lines m) (x : ℝ) : ℝ × (Fin m → ℤ) :=
  (x, fun i => ⌊D * ((l i).1 + (l i).2 * x)⌋)

theorem binDiameter {v w : ℝ} (h : ⌊v⌋ = ⌊w⌋) : |v-w| < 1 := by
  have h1 := Int.floor_le v
  have h2 := Int.lt_floor_add_one v
  rw [h] at h1 h2
  rw [abs_lt]
  constructor <;> linarith [Int.floor_le w, Int.lt_floor_add_one w]

theorem interpolate {a b c d x y D τ : ℝ}
    (hx : 0 ≤ x) (hy : y ≤ 1) (ht : 0 < τ) (hxy : τ ≤ y-x)
    (h1 : ⌊D*(a+b*x)⌋ = ⌊D*(c+d*x)⌋)
    (h2 : ⌊D*(a+b*y)⌋ = ⌊D*(c+d*y)⌋) :
    τ * |D*(a-c)| < 2 ∧ τ * |D*(b-d)| < 2 := by
  let e := D*(a+b*x)-D*(c+d*x)
  let f := D*(a+b*y)-D*(c+d*y)
  have he : |e| < 1 := binDiameter h1
  have hf : |f| < 1 := binDiameter h2
  have h0 : 0 ≤ y := by linarith
  have h3 : 0 ≤ y-x := by linarith
  constructor
  · calc
      _ ≤ (y-x)*|D*(a-c)| := mul_le_mul_of_nonneg_right hxy (abs_nonneg _)
      _ = |y*e-x*f| := by
        rw [← abs_of_nonneg h3, ← abs_mul]
        congr 1
        unfold e f
        ring
      _ ≤ |y*e| + |x*f| := abs_sub _ _
      _ < 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg h0]
        nlinarith [abs_nonneg e, abs_nonneg f, show x ≤ 1 by linarith]
  · calc
      _ ≤ (y-x)*|D*(b-d)| := mul_le_mul_of_nonneg_right hxy (abs_nonneg _)
      _ = |f-e| := by
        rw [← abs_of_nonneg h3, ← abs_mul]
        congr 1
        unfold e f
        ring
      _ ≤ |f| + |e| := abs_sub _ _
      _ < 2 := by linarith

def separated (D τ : ℝ) (L : Finset (Lines m)) : Prop :=
  ∀ l ∈ L, ∀ r ∈ L, l ≠ r → ∃ i,
    2 ≤ τ * |D*((l i).1-(r i).1)| ∨ 2 ≤ τ * |D*((l i).2-(r i).2)|

theorem pairInjection {D τ : ℝ} (ht : 0 < τ) (L : Finset (Lines m))
    (A B : Lines m → Finset ℝ) (hs : separated D τ L)
    (hw : ∀ l ∈ L, ∀ x ∈ A l, ∀ y ∈ B l, 0 ≤ x ∧ y ≤ 1 ∧ τ ≤ y-x) :
    Set.InjOn (fun z : (Σ _ : Lines m, ℝ × ℝ) =>
      (observe D z.1 z.2.1, observe D z.1 z.2.2))
      (↑(L.sigma fun l => A l ×ˢ B l) : Set _) := by
  rintro ⟨l,x,y⟩ hl ⟨r,v,w⟩ hr eq
  have ex : x = v := congrArg (fun z => z.1.1) eq
  have ey : y = w := congrArg (fun z => z.2.1) eq
  subst v w
  obtain ⟨hl',hm⟩ := mem_sigma.mp hl
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  obtain ⟨h0,h1,ht'⟩ := hw l hl' x hx y hy
  have he : l = r := by
    by_contra hn
    obtain ⟨i,hi⟩ := hs l hl' r (mem_sigma.mp hr).1 hn
    have h := interpolate (a := (l i).1) (b := (l i).2) (c := (r i).1) (d := (r i).2)
      (D := D) h0 h1 ht ht' (congrArg (fun z => z.1.2 i) eq) (congrArg (fun z => z.2.2 i) eq)
    exact hi.elim (not_le.mpr h.1) (not_le.mpr h.2)
  rw [he]

/-- Time labels are exact, e.g. a mesh of grid times. Ordinates are rounded. -/
theorem pairCount {D τ : ℝ} (ht : 0 < τ) (L : Finset (Lines m))
    (A B : Lines m → Finset ℝ) (P : Finset (ℝ × (Fin m → ℤ)))
    (hs : separated D τ L)
    (ha : ∀ l ∈ L, ∀ x ∈ A l, observe D l x ∈ P)
    (hb : ∀ l ∈ L, ∀ y ∈ B l, observe D l y ∈ P)
    (hw : ∀ l ∈ L, ∀ x ∈ A l, ∀ y ∈ B l, 0 ≤ x ∧ y ≤ 1 ∧ τ ≤ y-x) :
    ∑ l ∈ L, (A l).card * (B l).card ≤ P.card ^ 2 := by
  classical
  let T := L.sigma fun l => A l ×ˢ B l
  let F := fun z : (Σ _ : Lines m, ℝ × ℝ) =>
    (observe D z.1 z.2.1, observe D z.1 z.2.2)
  have hin : Set.MapsTo F (T : Set _) (↑(P ×ˢ P) : Set _) := by
    rintro ⟨l,x,y⟩ h
    obtain ⟨hl,hm⟩ := mem_sigma.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    exact mem_product.mpr ⟨ha _ hl _ hx, hb _ hl _ hy⟩
  have hinj := pairInjection ht L A B hs hw
  simpa only [T, card_sigma, card_product, sq] using card_le_card_of_injOn F hin hinj

end KFlats
