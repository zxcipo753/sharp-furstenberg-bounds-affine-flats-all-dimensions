module
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace KFlats

def rowGain (σ u : ℝ) : ℝ := min u (min ((σ+u)/2) 1)
def gain (σ : ℝ) (j : ℕ) (u : ℝ) : ℝ := j + rowGain σ u

def blocks (d c : ℝ) (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  let j := ⌊T/d⌋₊
  c*j + f (T - d*j)

def projection (d l t : ℝ) := blocks d l (fun u => min u l) t

def residual (m k : ℕ) (s t : ℝ) : ℝ :=
  max 0 (t - ((k : ℝ) - ⌈s⌉₊) * m)

def D (m k : ℕ) (s t : ℝ) : ℝ :=
  blocks (⌈s⌉₊+1) 1 (rowGain (s-⌈s⌉₊+1)) (residual m k s t)

def index (m k : ℕ) (s t : ℝ) : ℝ :=
  if s = 0 then max 0 (t - k*(m : ℝ)) else s + D m k s t

theorem blockValue {d c u : ℝ} {f : ℝ → ℝ} (hd : 0 < d) (hj : f d = c + f 0)
    (j : ℕ) (hu : 0 ≤ u) (hu' : u ≤ d) :
    blocks d c f (d*j+u) = c*j + f u := by
  unfold blocks
  rcases hu'.eq_or_lt with h|h
  · subst u
    have hf : ⌊(d*j+d)/d⌋₊ = j+1 := by
      rw [show (d*j+d)/d = ((j+1 : ℕ) : ℝ) by push_cast; field_simp]
      exact Nat.floor_natCast _
    rw [hf]
    push_cast
    rw [show d*j+d-d*(j+1) = 0 by ring,hj]
    ring
  · have hl : (j : ℝ) ≤ (d*j+u)/d := (le_div_iff₀ hd).mpr (by nlinarith)
    have hf := (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans hl)).mpr
      ⟨hl,(div_lt_iff₀ hd).mpr (by nlinarith)⟩
    simp only [hf,add_sub_cancel_left]

theorem splitParameter {d T : ℝ} {m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (ht : 0 ≤ T) (ht' : T ≤ d*m) :
    ∃ j : ℕ, j < m ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ d ∧ T = d*j+u := by
  rcases ht'.eq_or_lt with h|h
  · refine ⟨m-1,by omega,d,hd.le,le_rfl,?_⟩
    rw [h,Nat.cast_sub hm,Nat.cast_one]
    ring
  · let j := ⌊T/d⌋₊
    have hl : (j : ℝ) ≤ T/d := Nat.floor_le (by positivity)
    have hj : (j : ℝ) < m := hl.trans_lt ((div_lt_iff₀ hd).mpr (by linarith))
    have hh : T < (j+1 : ℝ)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
    exact ⟨j,by exact_mod_cast hj,T-d*j,by nlinarith [(le_div_iff₀ hd).mp hl],
      by nlinarith,by ring⟩

theorem rowZero {σ : ℝ} (hs : 0 ≤ σ) : rowGain σ 0 = 0 :=
  min_eq_left (le_min (by linarith) zero_le_one)

theorem rowFull {σ u : ℝ} (hs : 0 ≤ σ) (hu : 2 ≤ u) : rowGain σ u = 1 := by
  unfold rowGain
  rw [min_eq_right (by linarith : 1 ≤ (σ+u)/2),min_eq_right (by linarith)]

theorem rowClip {σ : ℝ} (hs : 0 ≤ σ) (u : ℝ) :
    rowGain σ (min u 2) = rowGain σ u := by
  rcases le_total u 2 with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,rowFull hs le_rfl,rowFull hs h]

theorem projectionValue {d l u : ℝ} (hl : 0 ≤ l) (hd : 0 < d) (hld : l ≤ d)
    (j : ℕ) (hu : 0 ≤ u) (hu' : u ≤ d) :
    projection d l (d*j+u) = l*j + min u l :=
  blockValue hd (by simp [min_eq_right hld,min_eq_left hl]) j hu hu'

theorem projectionStep {d l t : ℝ} {m : ℕ} (hm : 0 < m) (hl : 2 ≤ l)
    (hld : l ≤ d) (ht : 0 ≤ t) (ht' : t ≤ d*m) :
    let a := projection d 1 t
    0 ≤ t-a ∧ t-a ≤ (d-1)*m ∧ a + projection (d-1) (l-1) (t-a) = projection d l t := by
  have hd : 0 < d := by linarith
  obtain ⟨j,hj,u,hu,hu',rfl⟩ := splitParameter hd hm ht ht'
  dsimp only
  rw [projectionValue zero_le_one hd (by linarith) j hu hu',
    projectionValue (by linarith) hd hld j hu hu']
  let v := u - min u 1
  have hv : 0 ≤ v := sub_nonneg.mpr (min_le_left _ _)
  have hv' : v ≤ d-1 := by unfold v; rw [min_def]; split <;> linarith
  rw [show d*j+u-(1*j+min u 1) = (d-1)*j+v by unfold v; ring,
    projectionValue (by linarith) (by linarith) (by linarith : l-1 ≤ d-1) j hv hv']
  have hj' : (j : ℝ)+1 ≤ m := by exact_mod_cast hj
  refine ⟨add_nonneg (mul_nonneg (by linarith) (by positivity)) hv,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hj' (show 0 ≤ d-1 by linarith)]
  · unfold v
    simp only [min_def]
    split_ifs <;> linarith

theorem gainValue {m k : ℕ} {s t u : ℝ} (hs : 0 < s) (j : ℕ)
    (h : residual m k s t = ((⌈s⌉₊ : ℝ)+1)*j+u)
    (hu : 0 ≤ u) (hu' : u ≤ (⌈s⌉₊ : ℝ)+1) :
    D m k s t = gain (s-⌈s⌉₊+1) j u := by
  have hs' : 0 ≤ s-⌈s⌉₊+1 := by linarith [Nat.ceil_lt_add_one hs.le]
  have h1 : 1 ≤ ⌈s⌉₊ := Nat.ceil_pos.mpr hs
  have h2 : (1 : ℝ) ≤ ⌈s⌉₊ := by exact_mod_cast h1
  unfold D gain
  rw [h,blockValue (by positivity) (by rw [rowFull hs' (by linarith),rowZero hs',add_zero])
    j hu hu',one_mul]

theorem allocation {m k : ℕ} {s t : ℝ} (hm : 0 < m) (hs : 0 < s)
    (ht : t ≤ ((k : ℝ)+1)*m) :
    ∃ j : ℕ, j < m ∧ ∃ u : ℝ, 0 ≤ u ∧ u ≤ (⌈s⌉₊ : ℝ)+1 ∧
      residual m k s t = ((⌈s⌉₊ : ℝ)+1)*j+u ∧
      index m k s t = s + gain (s-⌈s⌉₊+1) j u := by
  have hr : residual m k s t ≤ ((⌈s⌉₊ : ℝ)+1)*m :=
    max_le (by positivity) (by nlinarith)
  obtain ⟨j,hj,u,hu,hu',h⟩ := splitParameter (by positivity) hm (le_max_left _ _) hr
  exact ⟨j,hj,u,hu,hu',h,by rw [index,ite_eq_right hs.ne',gainValue hs j h hu hu']⟩

theorem removeColumn (m k : ℕ) {s : ℝ} (hs : s ≤ k) (t : ℝ) :
    D m (k+1) s t = D m k s (max 0 (t-m)) := by
  have hh : (⌈s⌉₊ : ℝ) ≤ k := by exact_mod_cast Nat.ceil_le.mpr hs
  have hn := mul_nonneg (sub_nonneg.mpr hh) (Nat.cast_nonneg (α := ℝ) m)
  unfold D residual
  congr 1
  push_cast
  simp only [max_def]
  split_ifs <;> nlinarith

theorem sliceIndex (m k : ℕ) {s t : ℝ} (hk : 1 ≤ k)
    (hs : (k : ℝ)-1 < s) (hs' : s ≤ k) (ht : 0 ≤ t) (ht' : t ≤ ((k : ℝ)+1)*m)
    (hm : 0 < m) :
    D m k s t = D m 1 (s-k+1) (projection (k+1) 2 t) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hc : ⌈s⌉₊ = k := (Nat.ceil_eq_iff (by omega)).mpr
    ⟨by rw [Nat.cast_sub hk,Nat.cast_one]; exact hs,hs'⟩
  have hc' : ⌈s-k+1⌉₊ = 1 := (Nat.ceil_eq_iff one_ne_zero).mpr (by norm_num; constructor <;> linarith)
  obtain ⟨j,_,u,hu,hu',he⟩ := splitParameter (by positivity) hm ht ht'
  have h0 : 0 ≤ s-k+1 := by linarith
  have hP := projectionValue (by norm_num : (0:ℝ) ≤ 2) (by positivity)
    (by linarith : (2:ℝ) ≤ k+1) j hu hu'
  have hp : 0 ≤ projection (k+1) 2 t := by rw [he,hP]; positivity
  have h1 : residual m k s t = ((⌈s⌉₊ : ℝ)+1)*j+u := by
    simp [residual,hc,max_eq_right ht,he.symm]
  have h2 : residual m 1 (s-k+1) (projection (k+1) 2 t) =
      ((⌈s-k+1⌉₊ : ℝ)+1)*j+min u 2 := by
    unfold residual
    rw [hc']
    push_cast
    rw [sub_self,zero_mul,sub_zero,max_eq_right hp,he,hP]
    norm_num
  rw [gainValue (by linarith) j h1 hu (by rwa [hc]),
    gainValue (by linarith) j h2 (by positivity) (by rw [hc']; norm_num),
    hc,hc',Nat.cast_one,sub_add_cancel,gain,gain,rowClip h0]

end KFlats
