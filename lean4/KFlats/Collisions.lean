module
public import KFlats.Examples
public import KFlats.Index
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Tactic.Module

open MeasureTheory Metric Set
open scoped ENNReal
@[expose] public noncomputable section
namespace KFlats
variable {r : ℕ}

def label (δ : ℝ) (p : ℝ × V r) (a : V r) : Fin r → ℤ :=
  fun i => ⌊(p.2 i - p.1*a i)/δ⌋

def collisions (δ R : ℝ) (p q : ℝ × V r) : Set (V r) :=
  closedBall 0 1 ∩ {a | label δ p a = label δ q a} ∩ {_a : V r | (|p.1-q.1| ≤ R)}

theorem measurableCollisions (δ R : ℝ) (p q : ℝ × V r) :
    MeasurableSet (collisions δ R p q) := by
  have hm (x : ℝ × V r) : Measurable (label δ x) :=
    Measurable.of_eval fun i => Int.measurable_floor.comp (by fun_prop)
  exact (measurableSet_closedBall.inter (measurableSet_eq_fun (hm p) (hm q))).inter
    (measurableSet_setOfPred.mpr measurable_const)

theorem labelError {δ : ℝ} (hδ : 0 < δ) {p q : ℝ × V r} {a : V r}
    (h : label δ p a = label δ q a) :
    ‖p.2-q.2-(p.1-q.1) • a‖ ≤ δ := by
  apply (pi_norm_le_iff_of_nonneg hδ.le).mpr
  intro i
  have he := congrFun h i
  unfold label at he
  have H {x y : ℝ} (hxy : ⌊x/δ⌋ = ⌊y/δ⌋) : x - y ≤ δ := by
    have hu := Int.lt_floor_add_one (x/δ)
    rw [hxy] at hu
    have hl := Int.floor_le (y/δ)
    have ht : (x-y)/δ ≤ 1 := by rw [sub_div]; linarith
    linarith [(div_le_iff₀ hδ).mp ht]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [H he,H he.symm]

theorem localize {δ R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R) {p q : ℝ × V r}
    {a : V r} (h : a ∈ collisions δ R p q) : q ∈ closedBall p (2*R) := by
  have hn : ‖a‖ ≤ 1 := by simpa [mem_closedBall] using h.1.1
  have hx : |p.1-q.1| ≤ R := h.2
  have hy := norm_le_norm_sub_add (p.2-q.2) ((p.1-q.1) • a)
  rw [norm_smul,Real.norm_eq_abs] at hy
  rw [mem_closedBall,dist_comm,Prod.dist_eq,Real.dist_eq,dist_eq_norm,max_le_iff]
  exact ⟨by linarith,by nlinarith [labelError hδ h.1.2,abs_nonneg (p.1-q.1)]⟩

theorem shellVolume {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (p q : ℝ × V r)
    (hh : R ≤ δ ∨ R/2 ≤ |p.1-q.1|) :
    volume (collisions δ R p q) ≤ ENNReal.ofReal (4*δ/R)^r := by
  have h := Real.volume_pi_le_diam_pow (collisions δ R p q)
  rw [Fintype.card_fin] at h
  refine h.trans (ENNReal.pow_le_pow_left (ediam_le fun a ha b hb => ?_))
  rw [edist_dist,dist_eq_norm]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ hR]
  rcases hh with hh|hh
  · have h1 : ‖a‖ ≤ 1 := by simpa [mem_closedBall] using ha.1.1
    have h2 : ‖b‖ ≤ 1 := by simpa [mem_closedBall] using hb.1.1
    nlinarith [norm_sub_le a b]
  · have e := norm_sub_le (p.2-q.2-(p.1-q.1) • b) (p.2-q.2-(p.1-q.1) • a)
    rw [show p.2-q.2-(p.1-q.1) • b-(p.2-q.2-(p.1-q.1) • a) =
        (p.1-q.1) • (a-b) by module,norm_smul,Real.norm_eq_abs] at e
    nlinarith [labelError hδ ha.1.2,labelError hδ hb.1.2,norm_nonneg (a-b)]

def radius (δ : ℝ) (i : ℕ) : ℝ := 2^i * δ

theorem radiusPos {δ : ℝ} (hδ : 0 < δ) (i : ℕ) : δ ≤ radius δ i :=
  le_mul_of_one_le_left hδ.le (one_le_pow₀ (by norm_num))

def energy (δ R : ℝ) (p : ℝ × V r) (A : Finset (ℝ × V r)) (w : ℝ × V r → ℝ≥0∞) :=
  ∑ q ∈ A, w q * volume (collisions δ R p q)

theorem shellStep {δ R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R)
    (p : ℝ × V r) (A : Finset (ℝ × V r)) (w : ℝ × V r → ℝ≥0∞)
    {σ : ℝ} {K : ℝ≥0∞}
    (hb : (∑ q ∈ A, (closedBall p (2*R)).indicator w q) ≤
      K * ENNReal.ofReal R ^ ((r : ℝ)+σ)) (hs : 0 ≤ σ) :
    energy δ R p A w ≤ (if R ≤ δ then 0 else energy δ (R/2) p A w) +
      K * ENNReal.ofReal (4*δ)^r * ENNReal.ofReal R ^ σ := by
  classical
  let c := ENNReal.ofReal (4*δ/R)^r
  let g := fun q => (closedBall p (2*R)).indicator w q
  have hp := hδ.trans_le hR
  have hc : (∑ q ∈ A, g q*c) ≤ K * ENNReal.ofReal (4*δ)^r * ENNReal.ofReal R ^ σ := by
    rw [← Finset.sum_mul]
    refine (mul_le_mul_left hb c).trans_eq ?_
    have he : ENNReal.ofReal R * ENNReal.ofReal (4*δ/R) = ENNReal.ofReal (4*δ) := by
      rw [← ENNReal.ofReal_mul hp.le,mul_div_cancel₀ _ hp.ne']
    rw [ENNReal.rpow_add_of_nonneg (r : ℝ) σ (by positivity) hs,ENNReal.rpow_natCast]
    unfold c
    calc
      _ = K * (ENNReal.ofReal R * ENNReal.ofReal (4*δ/R))^r * ENNReal.ofReal R ^ σ := by
        rw [mul_pow]; ac_rfl
      _ = _ := by rw [he]
  have hq (q : ℝ × V r) (h : R ≤ δ ∨ R/2 ≤ |p.1-q.1|) :
      w q * volume (collisions δ R p q) ≤ g q*c := by
    by_cases ha : q ∈ closedBall p (2*R)
    · unfold g
      rw [indicator_of_mem ha]
      exact mul_le_mul_right (shellVolume hδ hp p q h) _
    · have he : collisions δ R p q = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ h' => ha (localize hδ hR h')
      rw [he,measure_empty,mul_zero]
      exact zero_le
  split
  · rename_i h
    rw [zero_add]
    exact (Finset.sum_le_sum fun q _ => hq q (Or.inl h)).trans hc
  · refine le_trans ?_ (add_le_add le_rfl hc)
    unfold energy
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q _
    rcases le_total (R/2) |p.1-q.1| with h|h
    · exact (hq q (Or.inr h)).trans (le_add_self)
    · exact le_add_right (mul_le_mul_right
        (measure_mono (show collisions δ R p q ⊆ collisions δ (R/2) p q from
          fun _ ha => ⟨ha.1,h⟩)) _)


theorem localEnergy {δ σ : ℝ} (hδ : 0 < δ) (hs : 0 ≤ σ)
    (p : ℝ × V r) (A : Finset (ℝ × V r)) (w : ℝ × V r → ℝ≥0∞)
    {K : ℝ≥0∞} (N : ℕ)
    (hb : ∀ i ≤ N, (∑ q ∈ A, (closedBall p (2*radius δ i)).indicator w q) ≤
      K * ENNReal.ofReal (radius δ i) ^ ((r : ℝ)+σ)) :
    energy δ (radius δ N) p A w ≤
      (N+1 : ℝ≥0∞) * (K * ENNReal.ofReal (4*δ)^r * ENNReal.ofReal (radius δ N) ^ σ) := by
  induction N with
  | zero =>
    have h := shellStep hδ (radiusPos hδ 0) p A w (hb 0 le_rfl) hs
    simpa [radius] using h
  | succ N ih =>
    have hn : radius δ (N+1) = 2*radius δ N := by unfold radius; rw [pow_succ]; ring
    have hp := radiusPos hδ N
    have hgt : ¬ radius δ (N+1) ≤ δ := by linarith
    have h := shellStep hδ (radiusPos hδ (N+1)) p A w (hb _ le_rfl) hs
    rw [ite_eq_right hgt,show radius δ (N+1)/2 = radius δ N by linarith] at h
    refine h.trans ?_
    rw [Nat.cast_succ,add_mul,one_mul]
    apply add_le_add_left
    refine (ih (fun i hi => hb i (Nat.le_succ_of_le hi))).trans ?_
    exact mul_le_mul_right (mul_le_mul_right
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith)) hs) _) _

/-- Equation (22), using Lebesgue measure on the slope cube.
The estimate is for the original weights, before removing any marks. -/
theorem integratedSlicePairs {δ σ : ℝ} (hδ : 0 < δ) (hs : 0 ≤ σ)
    (A : Finset (ℝ × V r)) (w : ℝ × V r → ℝ≥0∞) (hw : ∑ p ∈ A, w p = 1)
    {K : ℝ≥0∞} (N : ℕ)
    (hb : ∀ p ∈ A, ∀ i ≤ N, (∑ q ∈ A, (closedBall p (2*radius δ i)).indicator w q) ≤
      K * ENNReal.ofReal (radius δ i) ^ ((r : ℝ)+σ)) :
    (∫⁻ a, ∑ p ∈ A, ∑ q ∈ A,
      (collisions δ (radius δ N) p q).indicator (fun _ => w p * w q) a) ≤
      (N+1 : ℝ≥0∞) * (K * ENNReal.ofReal (4*δ)^r * ENNReal.ofReal (radius δ N) ^ σ) := by
  let g := fun p q => (collisions δ (radius δ N) p q).indicator (fun _ => w p * w q)
  have mg (p q : ℝ × V r) : Measurable (g p q) :=
    measurable_const.indicator (measurableCollisions _ _ _ _)
  rw [lintegral_finsetSum A (fun p _ => Finset.measurable_fun_sum A fun q _ => mg p q)]
  calc
    _ = ∑ p ∈ A, w p * energy δ (radius δ N) p A w := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [lintegral_finsetSum A (fun q _ => mg p q),energy,Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [lintegral_indicator_const (measurableCollisions _ _ _ _),mul_assoc]
    _ ≤ _ := by
      have h := Finset.sum_le_sum (s := A) (fun p hp =>
        mul_le_mul_right (localEnergy hδ hs p A w N (hb p hp)) (w p))
      rwa [← Finset.sum_mul,hw,one_mul] at h


end KFlats
