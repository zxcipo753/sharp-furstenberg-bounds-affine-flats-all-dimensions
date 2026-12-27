module
public import KFlats.Equality
public import Mathlib.Tactic.LinearCombination
open Set Cardinal Metric MeasureTheory
open scoped ENNReal NNReal
public noncomputable section
namespace KFlats
variable {X : Type} [MetricSpace X]

theorem cantorCost (U : Set X) {r : ℝ≥0∞} (hr : 0 < r)
    (hu : ediam U ≤ min r 1) {d s : ℝ≥0} (hd : 0 < d) (hs : 0 < s)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1/2) (he : c ^ (s : ℝ) = 1/2) :
    costAt ((d : ℝ)+s) r (U ×ˢ range (cantorFunction c)) ≤
      ediam U ^ (d : ℝ) * (2 * (2:ℝ≥0∞)^(s:ℝ)) := by
  classical
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let D := ediam U
  let C := range (cantorFunction c)
  have hs' : 0 < (s : ℝ) := hs
  have hd' : 0 < (d : ℝ) := hd
  rcases eq_or_ne D 0 with hz|hz
  · have hu' : dimH (U ×ˢ C) ≤ s := by
      rcases U.eq_empty_or_nonempty with h|⟨a,ha⟩
      · simp [h]
      have hi : Isometry (Prod.mk a : ℝ → X × ℝ) := by intro x y; simp [Prod.edist_eq]
      have sub : U ×ˢ C ⊆ Prod.mk a '' C := by
        rintro ⟨x,y⟩ ⟨hx,hy⟩
        exact ⟨y,hy,Prod.ext ((ediam_eq_zero_iff.mp hz) ha hx) rfl⟩
      exact (dimH_mono sub).trans_eq ((hi.dimH_image _).trans (cantorDimension hc hc' hs he))
    have hlt : dimH (U ×ˢ C) < ((↑(d+s : ℝ≥0)) : ℝ≥0∞) := by
      rw [ENNReal.coe_add,add_comm]
      exact hu'.trans_lt (ENNReal.lt_add_right ENNReal.coe_ne_top (ENNReal.coe_pos.mpr hd).ne')
    have h := hausdorffMeasure_of_dimH_lt hlt
    rw [NNReal.coe_add,Measure.hausdorffMeasure,← OuterMeasure.coe_mkMetric,
      OuterMeasure.mkMetric,OuterMeasure.mkMetric'] at h
    simp only [OuterMeasure.iSup_apply] at h
    exact (le_iSup₂_of_le r hr le_rfl).trans (h.le.trans zero_le)
  have ht : D ≠ ∞ := ((le_min_iff.mp hu).2.trans_lt ENNReal.one_lt_top).ne
  have hp := ENNReal.toReal_pos hz ht
  have h1 : D.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (show D ≤ 1 from (le_min_iff.mp hu).2)
  obtain ⟨n,hl,hh⟩ := exists_nat_pow_near_of_lt_one (half_pos hp) (by linarith) hc
    (show c < 1 by linarith)
  let T := fun a : Fin (n+1) → Bool =>
    {x | ∃ f, cantorFunction c f = x ∧ ∀ i : Fin (n+1), f i.val = a i}
  have hdia (a : Fin (n+1) → Bool) : ediam (T a) ≤ D := by
    apply ediam_le
    rintro _ ⟨f,rfl,hf⟩ _ ⟨g,rfl,hg⟩
    rw [edist_dist,Real.dist_eq, ENNReal.ofReal_le_iff_le_toReal ht]
    exact (cylinderBound hc.le hc'.le (n+1) f g
      (fun i hi => (hf ⟨i,hi⟩).trans (hg ⟨i,hi⟩).symm)).trans (by linarith)
  have hcov : U ×ˢ C ⊆ ⋃ a, U ×ˢ T a := by
    rintro ⟨x,_⟩ ⟨hx,f,rfl⟩
    exact mem_iUnion.mpr ⟨fun i => f i.val,hx,f,rfl,fun _ => rfl⟩
  have hsum : (2:ℝ≥0∞)^(n+1) * D ^ (s:ℝ) ≤ 2 * (2:ℝ≥0∞)^(s:ℝ) := by
    have he' : (c^n)^(s:ℝ) = (1/2:ℝ)^n := by
      rw [← Real.rpow_natCast_mul hc.le,mul_comm,Real.rpow_mul_natCast hc.le,he]
    have heq : (2:ℝ)^(n+1) * (D.toReal)^(s:ℝ) ≤ 2 * (2:ℝ)^(s:ℝ) := by
      have hpow := Real.rpow_le_rpow hp.le (show D.toReal ≤ 2*c^n by linarith) hs'.le
      refine (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (2:ℝ)^(n+1))).trans ?_
      rw [Real.mul_rpow (by norm_num) (by positivity),he',pow_succ]
      have hunit : (2:ℝ)^n * (1/2:ℝ)^n = 1 := by rw [← mul_pow]; norm_num
      exact le_of_eq (by linear_combination 2*(2:ℝ)^(s:ℝ)*hunit)
    have hh' := ENNReal.ofReal_le_ofReal heq
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_rpow_of_nonneg hp.le hs'.le, ENNReal.ofReal_toReal ht,
      ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_rpow_of_nonneg (by norm_num) hs'.le] at hh'
    norm_num at hh'
    exact hh'
  refine (measure_mono hcov).trans ((measure_iUnion_fintype_le _ _).trans ?_)
  have hbox (a) : ediam (U ×ˢ T a) ≤ D := by
    apply ediam_le
    intro x hx y hy
    rw [Prod.edist_eq]
    exact max_le (edist_le_ediam_of_mem hx.1 hy.1) ((edist_le_ediam_of_mem hx.2 hy.2).trans (hdia a))
  refine le_trans (b := ∑ _ : Fin (n+1) → Bool, D ^ ((d:ℝ)+s)) ?_ ?_
  · apply Finset.sum_le_sum
    intro a _
    exact (OuterMeasure.mkMetric'.pre_le ((hbox a).trans (le_min_iff.mp hu).1)).trans
      (ENNReal.rpow_le_rpow (hbox a) (by positivity))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,ENNReal.rpow_add_of_nonneg _ _ hd'.le hs'.le,
    mul_left_comm]
  exact mul_le_mul_right hsum _


theorem cantorProduct [SecondCountableTopology X] (A : Set X) (ha : A.Nonempty)
    {s : ℝ≥0} (hs : 0 < s) {c : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    (he : c ^ (s : ℝ) = 1/2) :
    dimH (A ×ˢ range (cantorFunction c)) = dimH A + s := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let C := range (cantorFunction c)
  apply le_antisymm
  · by_contra! h
    have hsub : dimH A < dimH (A ×ˢ C) - s :=
      lt_of_not_ge fun hl => h.not_ge (tsub_le_iff_right.mp hl)
    obtain ⟨d,hd,hl⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hsub
    have hd0 := ENNReal.coe_pos.mp (lt_of_le_of_lt zero_le hd)
    have hz := hausdorffMeasure_of_dimH_lt hd
    rw [Measure.hausdorffMeasure_apply] at hz
    apply hl.not_ge
    rw [tsub_le_iff_right,← ENNReal.coe_add]
    apply dimH_le_of_hausdorffMeasure_ne_top
    refine ne_of_lt (lt_of_le_of_lt (b := 2*(2 : ℝ≥0∞) ^ (s : ℝ)) ?_
      (ENNReal.mul_lt_top (by norm_num) (ENNReal.rpow_lt_top_of_nonneg s.coe_nonneg (by norm_num))))
    rw [NNReal.coe_add,Measure.hausdorffMeasure,← OuterMeasure.coe_mkMetric,
      OuterMeasure.mkMetric,OuterMeasure.mkMetric']
    simp only [OuterMeasure.iSup_apply]
    refine iSup₂_le fun r hr => ?_
    have hh := (iSup₂_le_iff.mp hz.le (min r 1) (lt_min hr zero_lt_one)).trans_lt zero_lt_one
    simp only [iInf_lt_iff] at hh
    obtain ⟨t,ht,hdiam,hcost⟩ := hh
    have sub : A ×ˢ C ⊆ ⋃ i, t i ×ˢ C := by
      intro p hp
      obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hp.1)
      exact mem_iUnion.mpr ⟨i,hi,hp.2⟩
    refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
    refine (ENNReal.tsum_le_tsum fun i => cantorCost _ hr (hdiam i) hd0 hs hc hc' he).trans ?_
    rw [ENNReal.tsum_mul_right]
    refine (mul_le_mul_left (le_trans ?_ hcost.le) _).trans_eq (one_mul _)
    refine ENNReal.tsum_le_tsum fun i => ?_
    by_cases hi : (t i).Nonempty
    · exact le_iSup (fun _ : (t i).Nonempty => ediam (t i) ^ (d : ℝ)) hi
    · rw [not_nonempty_iff_eq_empty.mp hi,ediam_empty,ENNReal.zero_rpow_of_pos (show 0 < (d:ℝ) from hd0)]
      exact zero_le
  · rw [add_comm]
    apply fiberDimension _ _ ha (ENNReal.coe_pos.mpr hs)
    intro x hx
    simpa [hx] using (cantorDimension hc hc' hs he).ge

theorem universalFactor {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    ∃ C : Set ℝ, C.Nonempty ∧ IsCompact C ∧ dimH C = ENNReal.ofReal u ∧
      ∀ (Z : Type) [MetricSpace Z] [SecondCountableTopology Z] (A : Set Z), A.Nonempty →
        dimH (A ×ˢ C) = dimH A + ENNReal.ofReal u := by
  let c := (1/2 : ℝ)^u⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hc' : c < 1/2 := by
    have ht := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0:ℝ) < 1/2)
      (by norm_num) ((one_lt_inv₀ hu).mpr hu')
    rwa [Real.rpow_one] at ht
  let s : ℝ≥0 := ⟨u,hu.le⟩
  have hs : 0 < s := hu
  have he : c ^ (s : ℝ) = 1/2 := Real.rpow_inv_rpow (by norm_num) hu.ne'
  refine ⟨range (cantorFunction c),range_nonempty _,cantorCompact hc.le (by linarith),
    (cantorDimension hc hc' hs he).trans (ENNReal.coe_nnreal_eq _),?_⟩
  intro Z _ _ A ha
  rw [cantorProduct A ha hs hc hc' he,ENNReal.coe_nnreal_eq]
  rfl


end KFlats
