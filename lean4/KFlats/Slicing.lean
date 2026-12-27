module
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
public noncomputable section
namespace KFlats

variable {X : Type} [MetricSpace X] {m : ℕ}

/-- A null ambient Hausdorff measure controls almost every level set.
No measurability of the set or of the family of sections is needed. -/
theorem aeSection [MeasurableSpace X] [BorelSpace X] (E : Set X)
    {f : X → Fin m → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {d : ℝ≥0} (hd : 0 < d) (he : dimH E < (d : ℝ≥0∞) + m) :
    ∀ᵐ y ∂volume, dimH (E ∩ f ⁻¹' {y}) ≤ d := by
  classical
  have hpos : 0 < (d : ℝ) := hd
  have hz := hausdorffMeasure_of_dimH_lt (s := E) (d := d + m) (by simpa using he)
  rw [Measure.hausdorffMeasure_apply] at hz
  simp only [NNReal.coe_add, NNReal.coe_natCast] at hz
  have covers (n : ℕ) : ∃ t : ℕ → Set X, E ⊆ ⋃ i, t i ∧
      (∀ i, ediam (t i) ≤ (n : ℝ≥0∞)⁻¹) ∧
      (∑' i, ediam (t i) ^ ((d : ℝ) + m)) < 1 := by
    have hh := (iSup₂_le_iff.mp hz.le (n : ℝ≥0∞)⁻¹ (by simp)).trans_lt zero_lt_one
    simp only [iInf_lt_iff] at hh
    obtain ⟨t,ha,hb,hc⟩ := hh
    refine ⟨t,ha,hb,lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => ?_) hc⟩
    by_cases h : (t i).Nonempty
    · exact le_iSup (fun _ : (t i).Nonempty => ediam (t i) ^ ((d : ℝ) + m)) h
    · rw [not_nonempty_iff_eq_empty.mp h, ediam_empty, ENNReal.zero_rpow_of_pos (by positivity)]
      exact zero_le
  choose t cover diam cost using covers
  let A := fun n i => toMeasurable volume (f '' t n i)
  let g := fun n i => (A n i).indicator (fun _ => ediam (t n i) ^ (d : ℝ))
  have mg (n i : ℕ) : Measurable (g n i) :=
    measurable_const.indicator (measurableSet_toMeasurable _ _)
  let G := fun n y => ∑' i, g n i y
  have mG (n : ℕ) : Measurable (G n) := Measurable.tsum (mg n)
  have hG (n : ℕ) : (∫⁻ y, G n y) ≤ (K : ℝ≥0∞)^m := by
    unfold G
    rw [lintegral_tsum (fun i => (mg n i).aemeasurable)]
    calc
      _ ≤ ∑' i, ediam (t n i) ^ ((d : ℝ) + m) * (K : ℝ≥0∞)^m := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        unfold g A
        rw [lintegral_indicator_const (measurableSet_toMeasurable _ _), measure_toMeasurable,
          ENNReal.rpow_add_of_nonneg (d : ℝ) (m : ℝ) hpos.le (Nat.cast_nonneg m), ENNReal.rpow_natCast,
          mul_assoc, mul_comm (ediam _ ^ m), ← mul_pow]
        refine mul_le_mul_right ?_ _
        have h := Real.volume_pi_le_diam_pow (f '' t n i)
        rw [Fintype.card_fin] at h
        exact h.trans (ENNReal.pow_le_pow_left (hf.ediam_image_le _))
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_right]
        exact (mul_le_mul_left (cost n).le _).trans_eq (one_mul _)
  have hfin := (lintegral_liminf_le (u := atTop) (μ := volume) mG).trans
    (liminf_le_of_frequently_le (Eventually.of_forall hG).frequently)
  filter_upwards [ae_lt_top (Measurable.liminf mG)
    (ne_of_lt (hfin.trans_lt (by simp)))] with y hy
  apply dimH_le_of_hausdorffMeasure_ne_top (d := d)
  let u := fun n i => t n i ∩ f ⁻¹' {y}
  have hu (n i : ℕ) : ediam (u n i) ≤ ediam (t n i) := ediam_mono inter_subset_left
  have hc (n : ℕ) : E ∩ f ⁻¹' {y} ⊆ ⋃ i, u n i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover n hx.1)
    exact mem_iUnion.mpr ⟨i,hi,hx.2⟩
  refine ne_of_lt (lt_of_le_of_lt (Measure.hausdorffMeasure_le_liminf_tsum _ _
    _ ENNReal.tendsto_inv_nat_nhds_zero u
    (.of_forall fun n i => (hu n i).trans (diam n i)) (.of_forall hc)) ?_)
  refine lt_of_le_of_lt (liminf_le_liminf ?_) hy
  refine .of_forall fun n => ENNReal.tsum_le_tsum fun i => ?_
  by_cases h : (u n i).Nonempty
  · obtain ⟨x,hx,hxy⟩ := h
    have ha : y ∈ A n i := subset_toMeasurable _ _ ⟨x,hx,hxy⟩
    unfold g
    rw [indicator_of_mem ha]
    exact ENNReal.rpow_le_rpow (hu n i) hd.le
  · rw [not_nonempty_iff_eq_empty.mp h, ediam_empty, ENNReal.zero_rpow_of_pos hpos]
    exact zero_le

theorem sectionDimension [MeasurableSpace X] [BorelSpace X] (E : Set X)
    {f : X → Fin m → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (A : Set (Fin m → ℝ)) (hA : volume A ≠ 0)
    {s : ℝ≥0∞} (hs : 0 < s) (hh : ∀ y ∈ A, s ≤ dimH (E ∩ f ⁻¹' {y})) :
    s + m ≤ dimH E := by
  by_contra! he
  have ht : dimH E - m < s := by
    by_cases h : (m : ℝ≥0∞) ≤ dimH E
    · exact ENNReal.sub_lt_of_lt_add h he
    · rwa [tsub_eq_zero_of_le (le_of_not_ge h)]
  obtain ⟨d,hd,hd'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht
  have hd0 := ENNReal.coe_pos.mp (lt_of_le_of_lt zero_le hd)
  have ha := aeSection E hf hd0 (by
    rw [add_comm]
    exact ENNReal.lt_add_of_sub_lt_left (Or.inr (by simp)) hd)
  apply hA
  apply measure_mono_null _ (ae_iff.mp ha)
  intro y hy
  exact not_le_of_gt (hd'.trans_le (hh y hy))

end KFlats
