module
public import KFlats.Index
@[expose] public noncomputable section
namespace KFlats
def alpha (t : ℝ) := min 1 (max 0 (t-1))
def beta (t : ℝ) := t - alpha t

theorem betaBound (s : ℝ) (j : ℕ) (u : ℝ) :
    gain s j u ≤ beta (2*j+u) := by
  unfold gain beta alpha
  have h1 : rowGain s u ≤ u := min_le_left _ _
  have h2 : rowGain s u ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  cases j with
  | zero => simp only [Nat.cast_zero, min_def, max_def]; split_ifs <;> linarith
  | succ j =>
    have h := min_le_left (1:ℝ) (max 0 (2*(↑(j+1):ℝ)+u-1))
    push_cast at *
    linarith [Nat.cast_nonneg (α := ℝ) j]

theorem globalWidth {t a p k : ℝ} (hp : 0 ≤ p) (ha : p ≤ a) (hk : a ≤ k) :
    a+p-max (2-t) 0*k ≤ alpha t*a + beta t*p := by
  unfold beta alpha
  simp only [min_def, max_def]
  split_ifs <;> nlinarith

theorem capWidth {t a p r : ℝ} (ht : 2 ≤ t) :
    a+p+(t-2)*r ≤ alpha t*max a r + beta t*max p r := by
  have h : alpha t = 1 := min_eq_left ((show 1 ≤ t-1 by linarith).trans (le_max_right _ _))
  unfold beta
  rw [h]
  nlinarith [le_max_left a r, le_max_left p r,
    mul_nonneg (show 0 ≤ t-2 by linarith) (sub_nonneg.mpr (le_max_right p r))]

theorem cellCancellation {b q C t a : ℝ} (hb : 0 < b) (hq : 0 < q) (hc : 0 < C) :
    Real.log (b/q) - Real.log (C*(2:ℝ)^(-t*a)/q) =
      t*a*Real.log 2 + Real.log b - Real.log C := by
  rw [Real.log_div hb.ne' hq.ne', Real.log_div (by positivity) hq.ne',
    Real.log_mul hc.ne' (by positivity), Real.log_rpow (by norm_num)]
  ring

theorem peelGain {N d p a γ b s u : ℝ} (j : ℕ) (hp : p ≤ a)
    (hd : d < gain s j u)
    (ht : (2:ℝ) ^ (γ*N-alpha (2*j+u)*a-beta (2*j+u)*p) < b) :
    N*d + γ*N < p*d + (2*j+u)*a + Real.log b / Real.log 2 + (N-a)*d := by
  have h := Real.log_lt_log (by positivity) ht
  rw [Real.log_rpow (by norm_num)] at h
  have he := (lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr h
  have hh := mul_nonneg (sub_nonneg.mpr (hd.le.trans (betaBound s j u))) (sub_nonneg.mpr hp)
  unfold beta at he hh
  linarith

end KFlats
