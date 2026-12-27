module
public import KFlats.Product

open Set Metric MeasureTheory
open scoped ENNReal NNReal
@[expose] public noncomputable section
namespace KFlats

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

theorem separatedCover [SecondCountableTopology Y] (A : Set Y) {R : ℝ} (hp : 0 < R) :
    ∃ B : Set Y, B ⊆ A ∧ B.Countable ∧ B.Pairwise (fun x y => R < dist x y) ∧
      A ⊆ ⋃ b : B, closedBall b.val R := by
  let S := {B : Set Y | B ⊆ A ∧ B.Pairwise (fun x y => R < dist x y)}
  have hz : ∀ C ⊆ S, IsChain (· ⊆ ·) C → ∃ D ∈ S, ∀ E ∈ C, E ⊆ D := by
    intro C hc hC
    refine ⟨⋃₀ C,⟨sUnion_subset fun E h => (hc h).1,
      (pairwise_sUnion hC.directedOn).mpr fun E h => (hc h).2⟩,fun E h => subset_sUnion_of_mem h⟩
  obtain ⟨B,⟨hb,hs⟩,hm⟩ := zorn_subset S hz
  have hd : B.PairwiseDisjoint (fun y => ball y (R/2)) := by
    intro x hx y hy hn
    rw [Function.onFun,Set.disjoint_left]
    intro z hz hz'
    linarith [hs hx hy hn,dist_triangle_left x y z,mem_ball.mp hz,mem_ball.mp hz']
  refine ⟨B,hb,Set.PairwiseDisjoint.countable_of_isOpen hd ?_ ?_,hs,?_⟩
  · intro y _
    exact isOpen_ball
  · exact fun y _ => nonempty_ball.mpr (by positivity)
  · intro y hy
    by_contra hn
    have h (x : Y) (hx : x ∈ B) : R < dist y x :=
      lt_of_not_ge fun h => hn (mem_iUnion.mpr ⟨⟨x,hx⟩,mem_closedBall.mpr h⟩)
    have hs' : insert y B ∈ S := by
      refine ⟨insert_subset hy hb,?_⟩
      intro x hx z hza hne
      rcases hx with rfl|hx <;> rcases hza with rfl|hza
      · exact (hne rfl).elim
      · exact h z hza
      · rw [dist_comm]; exact h x hx
      · exact hs hx hza hne
    have hy' := hm hs' (subset_insert y B) (mem_insert y B)
    exact (h y hy').not_ge (by simpa using hp.le)

def costAt (t : ℝ) (r : ℝ≥0∞) : OuterMeasure Y :=
  OuterMeasure.mkMetric'.pre (fun s : Set Y => ediam s ^ t) r

theorem heavyCover [SecondCountableTopology Y] (A : Set Y) (V : ℕ → Set Y) (w : ℕ → ℝ≥0∞)
    {R : ℝ} (hp : 0 < R) {r : ℝ≥0∞} (hr : ENNReal.ofReal (2*R) ≤ r)
    {t : ℝ} (ht : 0 ≤ t) (hd : ∀ i, ediam (V i) ≤ ENNReal.ofReal R)
    (hw : ∀ y ∈ A, 1 ≤ ∑' i, (V i).indicator (fun _ => w i) y) :
    costAt t r A ≤ ∑' i, ENNReal.ofReal (2*R)^t * w i := by
  classical
  obtain ⟨B,hs,hc,hb,he⟩ := separatedCover A hp
  have : Countable B := hc.to_subtype
  let a := ENNReal.ofReal (2*R)^t
  let f := fun (b : B) i => (V i).indicator (fun _ => w i) b.val
  have hB (b : B) : costAt t r (closedBall b.val R) ≤ ∑' i, a * f b i := by
    have hD : ediam (closedBall b.val R) ≤ ENNReal.ofReal (2*R) := by
      apply ediam_le
      intro x hx y hy
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (by
        linarith [dist_triangle_right x y b.val,mem_closedBall.mp hx,mem_closedBall.mp hy])
    rw [ENNReal.tsum_mul_left]
    exact (OuterMeasure.mkMetric'.pre_le (hD.trans hr)).trans
      ((ENNReal.rpow_le_rpow hD ht).trans ((mul_one a).ge.trans
        (mul_le_mul_right (hw b.val (hs b.property)) a)))
  refine (measure_mono he).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hB).trans ?_))
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [ENNReal.tsum_mul_left]
  apply mul_le_mul_right
  by_cases h : ∃ b : B, b.val ∈ V i
  · obtain ⟨b,h⟩ := h
    rw [tsum_eq_single b]
    · exact le_of_eq (indicator_of_mem h _)
    intro c hn
    apply indicator_of_notMem
    intro h'
    have he' := (edist_le_ediam_of_mem h' h).trans (hd i)
    rw [edist_dist,ENNReal.ofReal_le_ofReal_iff hp.le] at he'
    exact (hb c.property b.property (fun e => hn (Subtype.ext e))).not_ge he'
  · have hz (b : B) : f b i = 0 := indicator_of_notMem (not_exists.mp h b) _
    simp [hz]


theorem dyadicLevel {D : ℝ≥0∞} {R : ℝ} (hR : 0 < R) (hd : D ≤ ENNReal.ofReal R) :
    ∃ n : ℕ, D ≤ ENNReal.ofReal (R*(1/2)^n) ∧
      (D ≠ 0 → ENNReal.ofReal (2*(R*(1/2)^n)) ≤ 4*D) := by
  by_cases h : D = 0
  · exact ⟨0,by simp [h],fun h' => (h' h).elim⟩
  have ht := (hd.trans_lt ENNReal.ofReal_lt_top).ne
  have hp := ENNReal.toReal_pos h ht
  have he : D.toReal ≤ R := by
    simpa [ENNReal.toReal_ofReal hR.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near_of_lt_one (div_pos hp hR)
    ((div_le_one hR).mpr he) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  rw [pow_succ] at hl
  rw [← ENNReal.ofReal_toReal ht]
  refine ⟨n,ENNReal.ofReal_le_ofReal (by nlinarith [(div_le_iff₀ hR).mp hu]),fun _ => ?_⟩
  have h4 : ENNReal.ofReal 4 = 4 := by norm_num
  rw [← h4,← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [(lt_div_iff₀ hR).mp hl])

/-- Turning a weighted cover of an arbitrary target into an ordinary
cover, with a positive slack in the fibre exponent. -/
theorem weightedProjection [SecondCountableTopology Y]
    (V : ℕ → Set Y) (D : ℕ → ℝ≥0∞) (hd : ∀ i, ediam (V i) ≤ D i)
    {s t e R : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (he : 0 < e)
    (hR : 0 < R) (hR' : R ≤ 1) (hu : ∀ i, D i ≤ ENNReal.ofReal R) :
    costAt t (ENNReal.ofReal (2*R))
      {y | (1 - (ENNReal.ofReal (1/2))^e)⁻¹ <
          ∑' i, (V i).indicator (fun _ => D i ^ (s+e)) y}
      ≤ (4 : ℝ≥0∞)^t * ∑' i, D i ^ (s+t) := by
  classical
  choose k hk hk' using fun i => dyadicLevel hR (hu i)
  let r := fun n : ℕ => R*(1/2)^n
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have hr' (n : ℕ) : r n ≤ R :=
    mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))
  let W := fun n i => if k i = n then V i else ∅
  let w := fun n i => if k i = n then D i ^ s else 0
  let A := fun n => {y | 1 ≤ ∑' i, (W n i).indicator (fun _ => w n i) y}
  have hA (n : ℕ) : costAt t (ENNReal.ofReal (2*R)) (A n) ≤
      ∑' i, ENNReal.ofReal (2*r n)^t * w n i := by
    apply heavyCover _ (W n) _ (hr n) (ENNReal.ofReal_le_ofReal (by linarith [hr' n])) ht
    · intro i
      unfold W
      split
      · rename_i h
        rw [← h]
        exact (hd i).trans (hk i)
      · simp
    · exact fun _ h => h
  have sub : {y | (1 - (ENNReal.ofReal (1/2))^e)⁻¹ <
          ∑' i, (V i).indicator (fun _ => D i ^ (s+e)) y} ⊆ ⋃ n, A n := by
    intro y hy
    by_contra hn
    have hh (n : ℕ) : ∑' i, (W n i).indicator (fun _ => w n i) y ≤ 1 :=
      le_of_not_ge fun h => hn (mem_iUnion.mpr ⟨n,h⟩)
    let b := ENNReal.ofReal (1/2) ^ e
    simp only [mem_ofPred_eq] at hy
    apply (not_le.mpr hy)
    calc
      _ ≤ ∑' i, ∑' n, b^n * (W n i).indicator (fun _ => w n i) y := by
        refine ENNReal.tsum_le_tsum fun i => le_trans ?_ (ENNReal.le_tsum (f := fun n =>
          b^n * (W n i).indicator (fun _ => w n i) y) (k i))
        simp only [W,w,ite_true]
        by_cases h : y ∈ V i
        · rw [indicator_of_mem h,indicator_of_mem h,
            ENNReal.rpow_add_of_nonneg s e hs.le he.le,mul_comm]
          apply mul_le_mul_left
          have h1 : D i ≤ ENNReal.ofReal (1/2)^k i := by
            rw [← ENNReal.ofReal_pow (by norm_num)]
            exact (hk i).trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left
              (by positivity) hR'))
          unfold b
          rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul,mul_comm,ENNReal.rpow_natCast_mul]
          exact ENNReal.rpow_le_rpow h1 he.le
        · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]
      _ ≤ ∑' n : ℕ, b^n := by
        rw [ENNReal.tsum_comm]
        refine ENNReal.tsum_le_tsum fun n => ?_
        rw [ENNReal.tsum_mul_left]
        exact (mul_le_mul_right (hh n) _).trans_eq (mul_one _)
      _ = _ := ENNReal.tsum_geometric _
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hA).trans ?_))
  rw [ENNReal.tsum_comm,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [tsum_eq_single (k i)]
  · simp only [w,ite_true]
    by_cases hz : D i = 0
    · rw [hz, ENNReal.zero_rpow_of_pos hs,mul_zero]
      exact zero_le
    · rw [ENNReal.rpow_add_of_nonneg s t hs.le ht,mul_comm (D i ^ s),← mul_assoc ((4 : ℝ≥0∞)^t),
        ← ENNReal.mul_rpow_of_nonneg _ _ ht]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow (hk' i hz) ht) _
  · intro n hn
    simp [w,Ne.symm hn]


end KFlats
