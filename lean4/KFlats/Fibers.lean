module
public import KFlats.Weighted

open Set Metric MeasureTheory
open scoped ENNReal NNReal
public noncomputable section
namespace KFlats

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] [SecondCountableTopology Y]

theorem uniformFibers (S : Set (Y × X)) (P : Set Y)
    {d e t : ℝ≥0} (hd : 0 < d) (he : 0 < e) {ρ : ℝ≥0∞} (hr : 0 < ρ)
    (h : ∀ y ∈ P, (1 - (ENNReal.ofReal (1/2))^(e : ℝ))⁻¹ <
      costAt ((d : ℝ)+e) ρ (Prod.mk y ⁻¹' S))
    (hs : dimH S < ↑(d+t)) :
    dimH P ≤ t := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let : MeasurableSpace (Y × X) := borel (Y × X)
  let : BorelSpace (Y × X) := ⟨rfl⟩
  have hd' : 0 < (d : ℝ) := hd
  have he' : 0 < (e : ℝ) := he
  have hz := hausdorffMeasure_of_dimH_lt hs
  rw [Measure.hausdorffMeasure_apply, NNReal.coe_add] at hz
  apply dimH_le_of_hausdorffMeasure_ne_top
  refine ne_of_lt (lt_of_le_of_lt (b := (4 : ℝ≥0∞) ^ (t : ℝ)) ?_
    (ENNReal.rpow_lt_top_of_nonneg t.coe_nonneg (by norm_num)))
  rw [Measure.hausdorffMeasure,← OuterMeasure.coe_mkMetric,OuterMeasure.mkMetric,
    OuterMeasure.mkMetric']
  simp only [OuterMeasure.iSup_apply]
  refine iSup₂_le fun r hr' => ?_
  obtain ⟨a,ha,ha'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (lt_min (lt_min hr hr') zero_lt_one)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp ha'
  obtain ⟨hρ,hr0⟩ := lt_min_iff.mp h1
  let R := (a : ℝ)/2
  have ha0 : 0 < (a : ℝ) := ENNReal.coe_pos.mp ha
  have hR : 0 < R := by unfold R; positivity
  have hR' : R ≤ 1 := by
    have hl : (a : ℝ) < 1 := by exact_mod_cast h2
    unfold R
    linarith
  have h2R : ENNReal.ofReal (2*R) = a := by
    unfold R
    rw [mul_div_cancel₀ _ (by norm_num),ENNReal.ofReal_coe_nnreal]
  have hh := (iSup₂_le_iff.mp hz.le _ (ENNReal.ofReal_pos.mpr hR)).trans_lt zero_lt_one
  simp only [iInf_lt_iff] at hh
  obtain ⟨U,hU,hu,hc⟩ := hh
  let D := fun i => ediam (U i)
  let V := fun i => Prod.fst '' U i
  have hv (i : ℕ) : ediam (V i) ≤ D i := by
    refine ediam_le ?_
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have hl := edist_le_ediam_of_mem hx hy
    rw [Prod.edist_eq] at hl
    exact (le_max_left _ _).trans hl
  have hc' : (∑' i, D i ^ ((d : ℝ)+t)) ≤ 1 := by
    refine le_trans (ENNReal.tsum_le_tsum fun i => ?_) hc.le
    by_cases h' : (U i).Nonempty
    · exact le_iSup (fun _ : (U i).Nonempty => D i ^ ((d : ℝ)+t)) h'
    · unfold D
      rw [not_nonempty_iff_eq_empty.mp h',ediam_empty,ENNReal.zero_rpow_of_pos (by positivity)]
      exact zero_le
  have hh' := weightedProjection V D hv hd' t.coe_nonneg he' hR hR' hu
  refine le_trans (OuterMeasure.mkMetric'.mono_pre _ (h2R.trans_le hr0.le) P) ?_
  refine le_trans (measure_mono ?_) (hh'.trans ((mul_le_mul_right hc' _).trans_eq (mul_one _)))
  intro y hy
  apply lt_of_lt_of_le (h y hy)
  let W := fun i => Prod.mk y ⁻¹' U i
  have hW : Prod.mk y ⁻¹' S ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hU hx)
    exact mem_iUnion.mpr ⟨i,hi⟩
  refine (measure_mono hW).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum ?_))
  intro i
  by_cases h' : (W i).Nonempty
  · obtain ⟨x,hx⟩ := h'
    rw [indicator_of_mem (show y ∈ V i from ⟨(y,x),hx,rfl⟩)]
    have hw : ediam (W i) ≤ D i := by
      apply ediam_le
      intro x hx z hZ
      have hl := edist_le_ediam_of_mem (s := U i) (x := (y,x)) (y := (y,z)) hx hZ
      rw [Prod.edist_eq] at hl
      exact (le_max_right _ _).trans hl
    have hb : D i ≤ ρ := (hu i).trans ((ENNReal.ofReal_le_ofReal (by linarith :
      R ≤ 2*R)).trans (h2R.trans_le hρ.le))
    exact (OuterMeasure.mkMetric'.pre_le (hw.trans hb)).trans
      (ENNReal.rpow_le_rpow hw (by positivity))
  · rw [not_nonempty_iff_eq_empty.mp h',measure_empty]
    exact zero_le

theorem fiberDimension (S : Set (Y × X)) (P : Set Y) (hp : P.Nonempty)
    {s : ℝ≥0∞} (hs : 0 < s) (hf : ∀ y ∈ P, s ≤ dimH (Prod.mk y ⁻¹' S)) :
    s + dimH P ≤ dimH S := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨y,hy⟩ := hp
  have h0 : s ≤ dimH S := by
    have hi : Isometry (Prod.mk y : X → Y × X) := by intro x z; simp [Prod.edist_eq]
    exact (hf y hy).trans ((hi.dimH_image _).ge.trans (dimH_mono (image_preimage_subset _ _)))
  by_contra! h
  have hh : dimH S - s < dimH P := ENNReal.sub_lt_of_lt_add h0 (by rwa [add_comm])
  obtain ⟨t,ht,ht'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hh
  have hl : dimH S < t + s := ENNReal.lt_add_of_sub_lt_right (Or.inl h.ne_top) ht
  have hd0 : dimH S - ↑t < s := by
    by_cases ht0 : ↑t ≤ dimH S
    · exact ENNReal.sub_lt_of_lt_add ht0 (by rwa [add_comm])
    · rwa [tsub_eq_zero_of_le (le_of_not_ge ht0)]
  obtain ⟨d,hd,hd'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hd0
  obtain ⟨u,hu,hu'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hd'
  obtain ⟨e,he,rfl⟩ := exists_pos_add_of_lt (ENNReal.coe_lt_coe.mp hu)
  have hdpos := ENNReal.coe_pos.mp (lt_of_le_of_lt zero_le hd)
  have hS : dimH S < ↑(d+t) := by
    rw [ENNReal.coe_add]
    exact ENNReal.lt_add_of_sub_lt_right (Or.inl h.ne_top) hd
  let C := (1 - (ENNReal.ofReal (1/2))^(e : ℝ))⁻¹
  have hc : C < ∞ := ENNReal.inv_lt_top.mpr
    (tsub_pos_of_lt (ENNReal.rpow_lt_one (ENNReal.ofReal_lt_one.mpr (by norm_num)) he))
  let Q := fun n : ℕ => {z : Y | C < costAt ((d : ℝ)+e) (n : ℝ≥0∞)⁻¹ (Prod.mk z ⁻¹' S)}
  have sub : P ⊆ ⋃ n, Q n := by
    intro z hz
    have ht0 := hausdorffMeasure_of_lt_dimH (hu'.trans_le (hf z hz))
    rw [Measure.hausdorffMeasure,NNReal.coe_add,← OuterMeasure.coe_mkMetric,OuterMeasure.mkMetric,
      OuterMeasure.mkMetric'.eq_iSup_nat,OuterMeasure.iSup_apply] at ht0
    exact mem_iUnion.mpr (lt_iSup_iff.mp (hc.trans_eq ht0.symm))
  apply ht'.not_ge
  refine (dimH_mono sub).trans ?_
  rw [dimH_iUnion]
  exact iSup_le fun n => uniformFibers S (Q n) hdpos he (ρ := (n : ℝ≥0∞)⁻¹)
    (by simp) (fun _ h => h) hS

end KFlats
