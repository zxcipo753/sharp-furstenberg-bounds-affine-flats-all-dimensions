module
public import KFlats.Index

open Finset
@[expose] public noncomputable section
namespace KFlats

def numerators (M p q : ℕ) : Finset ℕ :=
  ((range M) ×ˢ (range M)).image (fun z => (q-p)*z.1 + p*z.2)

def traceBins (M p q N : ℕ) : Finset ℕ :=
  (numerators M p q).image (fun r => r*N/(q*M))

theorem numeratorRange {M p q : ℕ} (hp : p ≤ q) (hq : 0 < q) :
    numerators M p q ⊆ range (q*M) := by
  intro n hn
  obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hn
  obtain ⟨hi,hj⟩ := mem_product.mp h
  have hx := max_lt (mem_range.mp hi) (mem_range.mp hj)
  apply mem_range.mpr
  calc
    _ ≤ (q-p)*max i j + p*max i j := Nat.add_le_add
      (Nat.mul_le_mul_left _ (le_max_left _ _)) (Nat.mul_le_mul_left _ (le_max_right _ _))
    _ = q*max i j := by rw [← add_mul, Nat.sub_add_cancel hp]
    _ < q*M := Nat.mul_lt_mul_of_pos_left hx hq

theorem traceCount {M p q Q N : ℕ} (hp : p ≤ q) (hq : 0 < q)
    (hQ : q ≤ Q) (hN : 0 < N) :
    (traceBins M p q N).card ≤ min (M*M) (min (Q*M) N) := by
  have hr := numeratorRange (M := M) hp hq
  have h : (traceBins M p q N).card ≤ (numerators M p q).card := card_image_le
  refine le_min (h.trans ?_) (le_min (h.trans ?_) ?_)
  · exact card_image_le.trans (by rw [card_product, card_range])
  · exact (card_le_card hr).trans (by rw [card_range]; exact Nat.mul_le_mul_right _ hQ)
  · refine (card_le_card (t := range N) ?_).trans (card_range N).le
    intro n hn
    obtain ⟨r,hr',rfl⟩ := mem_image.mp hn
    apply mem_range.mpr
    exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (mem_range.mp (hr hr')) hN)

theorem gridExponent {M p q Q N : ℕ} (j : ℕ) {s u : ℝ}
    (hp : p ≤ q) (hq : 0 < q) (hQ : q ≤ Q) (hN : 0 < N)
    (hm : (M : ℝ) ≤ (N : ℝ) ^ (u/2)) (hd : (Q : ℝ) ≤ (N : ℝ) ^ (s/2)) :
    ((traceBins M p q N).card : ℝ) * (N : ℝ)^j ≤ (N : ℝ) ^ gain s j u := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have h := traceCount (M := M) hp hq hQ hN
  have h1 : ((traceBins M p q N).card : ℝ) ≤ (M:ℝ)*M := by
    exact_mod_cast (le_min_iff.mp h).1
  have h2 : ((traceBins M p q N).card : ℝ) ≤ (Q:ℝ)*M := by
    exact_mod_cast (le_min_iff.mp (le_min_iff.mp h).2).1
  have h3 : ((traceBins M p q N).card : ℝ) ≤ (N:ℝ) := by
    exact_mod_cast (le_min_iff.mp (le_min_iff.mp h).2).2
  have hv : ((traceBins M p q N).card : ℝ) ≤ (N : ℝ) ^ u := by
    have hv := h1.trans (mul_self_le_mul_self (by positivity) hm)
    rwa [← Real.rpow_add hn, add_halves] at hv
  have hw : ((traceBins M p q N).card : ℝ) ≤ (N : ℝ) ^ ((s+u)/2) := by
    rw [add_div, Real.rpow_add hn]
    exact h2.trans (mul_le_mul hd hm (by positivity) (by positivity))
  unfold gain
  rw [Real.rpow_add hn, Real.rpow_natCast, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold rowGain
  have hz : ((traceBins M p q N).card : ℝ) ≤ (N:ℝ)^(1:ℝ) := by simpa using h3
  simp only [min_def]
  split_ifs <;> assumption

theorem fareyGap {p q a b Q : ℕ} (hq : 0 < q) (hb : 0 < b)
    (hqQ : q ≤ Q) (hbQ : b ≤ Q) (hlt : p*b < a*q) :
    1 / (Q:ℝ)^2 ≤ (a:ℝ)/b - (p:ℝ)/q := by
  have hQ := hq.trans_le hqQ
  have h : (p:ℝ)*b + 1 ≤ (a:ℝ)*q := by exact_mod_cast hlt
  have h' : (b:ℝ)*q ≤ (Q:ℝ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul hbQ hqQ
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (Q:ℝ))]

end KFlats
