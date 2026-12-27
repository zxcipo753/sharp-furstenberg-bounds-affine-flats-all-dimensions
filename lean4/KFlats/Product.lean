module
public import KFlats.Examples
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

open Set Metric MeasureTheory Module
open scoped ENNReal NNReal
public noncomputable section
namespace KFlats

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {m : ℕ}

theorem prismCost (U : Set X) {r : ℝ≥0∞} (hr : 0 < r)
    (hu : ediam U ≤ min r 1) {d : ℝ≥0} (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    OuterMeasure.mkMetric'.pre (fun S : Set (X × V m) => ediam S ^ ((d : ℝ) + m)) r
      (U ×ˢ ball 0 R) ≤ ediam U ^ (d : ℝ) * ENNReal.ofReal (2*R+1) ^ m := by
  let μ := OuterMeasure.mkMetric'.pre (fun S : Set (X × V m) => ediam S ^ ((d : ℝ) + m)) r
  rcases eq_or_ne (ediam U) 0 with hz|hz
  · have hu' : dimH (U ×ˢ ball (0 : V m) R) ≤ m := by
      rcases U.eq_empty_or_nonempty with h|⟨a,ha⟩
      · simp [h]
      have hi : Isometry (Prod.mk a : V m → X × V m) := by
        intro x y
        simp [Prod.edist_eq]
      have sub : U ×ˢ ball (0 : V m) R ⊆ Prod.mk a '' univ := by
        rintro ⟨x,y⟩ ⟨hx,_⟩
        exact ⟨y,mem_univ _,Prod.ext ((ediam_eq_zero_iff.mp hz) ha hx) rfl⟩
      exact (dimH_mono sub).trans_eq ((hi.dimH_image _).trans (Real.dimH_univ_pi_fin _))
    have hlt : dimH (U ×ˢ ball (0 : V m) R) < ((↑(d + m : ℝ≥0)) : ℝ≥0∞) := by
      rw [ENNReal.coe_add, ENNReal.coe_natCast, add_comm]
      exact hu'.trans_lt (ENNReal.lt_add_right (by simp) (ENNReal.coe_pos.mpr hd).ne')
    have h := hausdorffMeasure_of_dimH_lt hlt
    rw [NNReal.coe_add,NNReal.coe_natCast,Measure.hausdorffMeasure,← OuterMeasure.coe_mkMetric,
      OuterMeasure.mkMetric,OuterMeasure.mkMetric',OuterMeasure.iSup_apply] at h
    simp only [OuterMeasure.iSup_apply] at h
    exact (le_iSup₂_of_le r hr le_rfl).trans (h.le.trans zero_le)
  let δ := (ediam U).toReal
  have h1 := (le_min_iff.mp hu).2
  have ht := (h1.trans_lt ENNReal.one_lt_top).ne
  have hp : 0 < δ := ENNReal.toReal_pos hz ht
  have hδ : δ ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
  let n := ⌈2*R/δ⌉₊
  let box := fun i : Fin m → Fin n =>
    Set.pi univ fun a => Icc ((i a).val * δ - R) ((i a).val * δ - R + δ)
  have hc : U ×ˢ ball (0 : V m) R ⊆ ⋃ i, U ×ˢ box i := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have ha (a : Fin m) : -R < y a ∧ y a < R := by
      rw [mem_ball,dist_zero_right] at hy
      exact abs_lt.mp ((Real.norm_eq_abs _).symm.trans_lt ((norm_le_pi_norm y a).trans_lt hy))
    let i : Fin m → Fin n := fun a => ⟨⌊(y a+R)/δ⌋₊,
      Nat.floor_lt_ceil_of_lt_of_pos (div_lt_div_of_pos_right (by linarith [(ha a).2]) hp)
        (by positivity)⟩
    refine mem_iUnion.mpr ⟨i,hx,?_⟩
    intro a _
    have hlo : ((i a).val : ℝ) * δ ≤ y a + R :=
      (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (by linarith [(ha a).1]) hp.le))
    have hhi : y a + R < ((i a).val + (1:ℝ)) * δ :=
      (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
    change y a ∈ Icc _ _
    exact ⟨by linarith, by linarith⟩
  have hb (i : Fin m → Fin n) : ediam (U ×ˢ box i) ≤ ediam U := by
    have hdia : ediam (box i) ≤ ediam U := by
      apply ediam_pi_le_of_le
      intro a
      rw [Real.ediam_Icc,add_sub_cancel_left,ENNReal.ofReal_toReal ht]
    apply ediam_le
    intro x hx y hy
    rw [Prod.edist_eq]
    exact max_le (edist_le_ediam_of_mem hx.1 hy.1) ((edist_le_ediam_of_mem hx.2 hy.2).trans hdia)
  have hn : (n : ℝ≥0∞) * ediam U ≤ ENNReal.ofReal (2*R+1) := by
    have he : (n : ℝ) * δ ≤ 2*R+1 := by
      have hc' : (n : ℝ) < 2*R/δ + 1 := Nat.ceil_lt_add_one (by positivity)
      have := (lt_div_iff₀ hp).mp (show (n : ℝ) - 1 < 2*R/δ by linarith)
      linarith
    have := ENNReal.ofReal_le_ofReal he
    rwa [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_toReal ht] at this
  calc
    _ ≤ ∑ i, μ (U ×ˢ box i) := (measure_mono hc).trans (measure_iUnion_fintype_le μ _)
    _ ≤ ∑ _i : Fin m → Fin n, ediam U ^ ((d : ℝ) + m) := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact (OuterMeasure.mkMetric'.pre_le ((hb i).trans ((le_min_iff.mp hu).1))).trans
        (ENNReal.rpow_le_rpow (hb i) (by positivity))
    _ = ediam U ^ (d : ℝ) * ((n : ℝ≥0∞) * ediam U)^m := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
        ENNReal.rpow_add_of_nonneg (d : ℝ) m hd.le (by positivity), ENNReal.rpow_natCast, mul_pow]
      ac_rfl
    _ ≤ _ := mul_le_mul_right (ENNReal.pow_le_pow_left hn) _


theorem productUpper [SecondCountableTopology X] (E : Set X) (m : ℕ) :
    dimH (E ×ˢ (univ : Set (V m))) ≤ dimH E + m := by
  by_contra! h
  have hsub : dimH E < dimH (E ×ˢ (univ : Set (V m))) - m := by
    exact lt_of_not_ge fun hle => h.not_ge (tsub_le_iff_right.mp hle)
  obtain ⟨d,hd,hlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hsub
  have hd0 := ENNReal.coe_pos.mp (lt_of_le_of_lt zero_le hd)
  have he := hausdorffMeasure_of_dimH_lt hd
  rw [Measure.hausdorffMeasure_apply] at he
  have step (R : ℝ) (hR : 0 < R) :
      dimH (E ×ˢ ball (0 : V m) R) ≤ ↑(d + m : ℝ≥0) := by
    apply dimH_le_of_hausdorffMeasure_ne_top
    refine ne_of_lt (lt_of_le_of_lt (b := ENNReal.ofReal (2*R+1) ^ m) ?_
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
    rw [NNReal.coe_add, NNReal.coe_natCast,Measure.hausdorffMeasure,← OuterMeasure.coe_mkMetric,
      OuterMeasure.mkMetric,OuterMeasure.mkMetric']
    simp only [OuterMeasure.iSup_apply]
    refine iSup₂_le fun r hr => ?_
    have hh := (iSup₂_le_iff.mp he.le (min r 1) (lt_min hr zero_lt_one)).trans_lt zero_lt_one
    simp only [iInf_lt_iff] at hh
    obtain ⟨t,hc,ht,hcost⟩ := hh
    have sub : E ×ˢ ball (0 : V m) R ⊆ ⋃ i, t i ×ˢ ball 0 R := by
      intro p hp
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hp.1)
      exact mem_iUnion.mpr ⟨i,hi,hp.2⟩
    refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
    refine (ENNReal.tsum_le_tsum fun i => prismCost _ hr (ht i) hd0 hR).trans ?_
    rw [ENNReal.tsum_mul_right]
    refine (mul_le_mul_left (le_trans ?_ hcost.le) _).trans_eq (one_mul _)
    refine ENNReal.tsum_le_tsum fun i => ?_
    by_cases hi : (t i).Nonempty
    · exact le_iSup (fun _ : (t i).Nonempty => ediam (t i) ^ (d : ℝ)) hi
    · rw [not_nonempty_iff_eq_empty.mp hi,ediam_empty,ENNReal.zero_rpow_of_pos (show 0 < (d : ℝ) from hd0)]
      exact zero_le
  apply not_le_of_gt hlt
  rw [tsub_le_iff_right, ← iUnion_ball_nat_succ (0 : V m), prod_iUnion, dimH_iUnion]
  exact iSup_le fun i => by simpa using step (i+1) (by positivity)

end KFlats

namespace KFlats

variable {B Y : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem hitBound (E : Set (B × Y)) (P : Set ((B →L[ℝ] Y) × Y))
    (h : ∀ l ∈ P, (E ∩ (flat l.1 l.2 : Set _)).Nonempty) :
    dimH P - ↑(finrank ℝ B * finrank ℝ Y) ≤ dimH E := by
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let n := finrank ℝ B * finrank ℝ Y
  let e : V n ≃L[ℝ] (B →L[ℝ] Y) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fin_fun,slopeRank])
  let F := fun p : (B × Y) × V n => (e p.2,p.1.2 - e p.2 p.1.1)
  have hf : Differentiable ℝ F := by
    have he : Differentiable ℝ (fun p : (B × Y) × V n => e p.2) :=
      e.toContinuousLinearMap.differentiable.comp differentiable_snd
    exact he.prodMk (differentiable_fst.snd.sub (he.clm_apply differentiable_fst.fst))
  have sub : P ⊆ F '' (E ×ˢ univ) := by
    intro l hl
    obtain ⟨x,hx,hg⟩ := h l hl
    refine ⟨(x,e.symm l.1),⟨hx,mem_univ _⟩,?_⟩
    simp [F,(mem_flat _ _ _).mp hg]
  rw [tsub_le_iff_right]
  exact (dimH_mono sub).trans (hf.differentiableOn.dimH_image_le.trans (productUpper E n))


end KFlats
