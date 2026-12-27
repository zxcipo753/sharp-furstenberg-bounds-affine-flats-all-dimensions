module
public import KFlats.Fibers
public import KFlats.Sharp
open Set Module
open scoped ENNReal NNReal
public noncomputable section
namespace KFlats

variable {B Y : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem incidenceBound (E : Set (B × Y)) (P : Set ((B →L[ℝ] Y) × Y))
    (hp : P.Nonempty) {s : ℝ≥0∞} (hs : 0 < s)
    (h : ∀ l ∈ P, s ≤ dimH (E ∩ (flat l.1 l.2 : Set _))) :
    s + dimH P ≤ dimH E + ↑(finrank ℝ B * finrank ℝ Y) := by
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let n := finrank ℝ B * finrank ℝ Y
  let e : V n ≃L[ℝ] (B →L[ℝ] Y) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fin_fun,slopeRank])
  let F := fun p : (B × Y) × V n => ((e p.2,p.1.2 - e p.2 p.1.1),p.1)
  have hf : Differentiable ℝ F := by
    have he : Differentiable ℝ (fun p : (B × Y) × V n => e p.2) :=
      e.toContinuousLinearMap.differentiable.comp differentiable_snd
    exact (he.prodMk (differentiable_fst.snd.sub
      (he.clm_apply differentiable_fst.fst))).prodMk differentiable_fst
  refine (fiberDimension (F '' (E ×ˢ univ)) P hp hs ?_).trans
    (hf.differentiableOn.dimH_image_le.trans (productUpper E n))
  intro l hl
  refine (h l hl).trans (dimH_mono ?_)
  rintro x ⟨hx,hg⟩
  refine ⟨(x,e.symm l.1),⟨hx,mem_univ _⟩,?_⟩
  simp [F,(mem_flat _ _ _).mp hg]

theorem fullParameter (E : Set (B × Y)) (P : Set ((B →L[ℝ] Y) × Y))
    (hp : P.Nonempty) {s : ℝ≥0∞} (hs : 0 < s)
    (ht : ↑((finrank ℝ B+1)*finrank ℝ Y) ≤ dimH P)
    (h : ∀ l ∈ P, s ≤ dimH (E ∩ (flat l.1 l.2 : Set _))) :
    s + finrank ℝ Y ≤ dimH E := by
  apply (ENNReal.add_le_add_iff_right (a := ↑(finrank ℝ B * finrank ℝ Y : ℕ)) (ENNReal.natCast_ne_top _)).mp
  rw [add_assoc]
  refine (add_le_add le_rfl ?_).trans (incidenceBound E P hp hs h)
  rw [add_mul,one_mul,Nat.cast_add,add_comm] at ht
  exact ht

theorem indexFull (m k : ℕ) {s : ℝ} (hs : 0 < s) :
    index m k s (((k : ℝ)+1)*m) = s+m := by
  have h : residual m k s (((k : ℝ)+1)*m) = ((⌈s⌉₊ : ℝ)+1)*m+(0:ℝ) := by
    unfold residual
    rw [add_zero, show ((k : ℝ)+1)*m - (k-(⌈s⌉₊ : ℝ))*m = ((⌈s⌉₊ : ℝ)+1)*m by ring,
      max_eq_right (by positivity)]
  rw [index,ite_eq_right hs.ne',gainValue hs m h le_rfl (by positivity),gain,
    rowZero (by linarith [Nat.ceil_lt_add_one hs.le]),add_zero]

theorem sharpFull {m k : ℕ} (E : Set (V k × V m)) (P : Set ((V k →L[ℝ] V m) × V m))
    (hp : P.Nonempty) {s : ℝ} (hs : 0 < s)
    (ht : ↑((k+1)*m : ℕ) ≤ dimH P)
    (h : ∀ l ∈ P, ENNReal.ofReal s ≤ dimH (E ∩ (flat l.1 l.2 : Set _))) :
    ENNReal.ofReal (index m k s (((k : ℝ)+1)*m)) ≤ dimH E := by
  rw [indexFull _ _ hs, ENNReal.ofReal_add hs.le (by positivity),ENNReal.ofReal_natCast]
  simpa only [V,finrank_fin_fun] using fullParameter E P hp (ENNReal.ofReal_pos.mpr hs)
    (by simpa only [V,finrank_fin_fun] using ht) h

theorem productExact {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (A : Set X) (ha : A.Nonempty) (m : ℕ) :
    dimH (A ×ˢ (univ : Set (V m))) = dimH A + m := by
  refine le_antisymm (productUpper A m) ?_
  rcases eq_or_ne (dimH A) 0 with h|h
  · obtain ⟨x,hx⟩ := ha
    have hi : Isometry (Prod.mk x : V m → X × V m) := by intro p q; simp [Prod.edist_eq]
    rw [h,zero_add,← Real.dimH_univ_pi_fin m,← hi.dimH_image]
    apply dimH_mono
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨hx,hy⟩
  have hi : Isometry (Prod.swap : V m × X → X × V m) := by
    intro x y
    simp [Prod.edist_eq,max_comm]
  have hl := fiberDimension ((univ : Set (V m)) ×ˢ A) univ univ_nonempty
    (pos_of_ne_zero h) (by intro y _; simp)
  rw [Real.dimH_univ_pi_fin,← hi.dimH_image] at hl
  exact hl.trans (dimH_mono (by rintro _ ⟨x,hx,rfl⟩; exact ⟨hx.2,hx.1⟩))

end KFlats
