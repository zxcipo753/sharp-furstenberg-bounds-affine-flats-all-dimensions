module
public import KFlats.Slicing
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
open MeasureTheory Set
open scoped ENNReal NNReal
@[expose] public noncomputable section
namespace KFlats

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def flat (S : X →L[ℝ] Y) (a : Y) : AffineSubspace ℝ (X × Y) :=
  AffineSubspace.mk' (0,a) S.toLinearMap.graph

theorem mem_flat (S : X →L[ℝ] Y) (a : Y) (p : X × Y) :
    p ∈ flat S a ↔ p.2 = S p.1 + a := by
  simp [flat, AffineSubspace.mem_mk', LinearMap.mem_graph_iff, sub_eq_iff_eq_add]

theorem flatRank (S : X →L[ℝ] Y) (a : Y) :
    Module.finrank ℝ (flat S a).direction = Module.finrank ℝ X := by
  let L := (LinearMap.id : X →ₗ[ℝ] X).prod S.toLinearMap
  have h : S.toLinearMap.graph = L.range := by
    ext z
    rw [LinearMap.mem_graph_iff, LinearMap.mem_range]
    exact ⟨fun hz => ⟨z.1, Prod.ext rfl hz.symm⟩,
      by rintro ⟨x,rfl⟩; rfl⟩
  rw [flat, AffineSubspace.direction_mk', h]
  exact LinearMap.finrank_range_of_inj (fun _ _ he => congrArg Prod.fst he)

theorem flatInjective : Function.Injective
    (fun p : (X →L[ℝ] Y) × Y => flat p.1 p.2) := by
  rintro ⟨S,a⟩ ⟨T,b⟩ h
  change flat S a = flat T b at h
  have he (x : X) : S x + a = T x + b := by
    apply (mem_flat T b (x,S x+a)).mp
    rw [← h, mem_flat]
  have ha : a = b := by simpa using he 0
  subst b
  exact Prod.ext (ContinuousLinearMap.ext fun x => add_right_cancel (he x)) rfl

theorem markDimension (E : Set (X × Y)) (S : X →L[ℝ] Y) (a : Y) :
    dimH (E ∩ (flat S a : Set (X × Y))) =
      dimH {x : X | (x,S x+a) ∈ E} := by
  let f := fun x => (x,S x+a)
  have he : E ∩ (flat S a : Set (X × Y)) = f '' {x | f x ∈ E} := by
    ext z
    constructor
    · rintro ⟨hz,h⟩
      have e : f z.1 = z := Prod.ext rfl ((mem_flat S a z).mp h).symm
      exact ⟨z.1,show f z.1 ∈ E from e.symm ▸ hz,e⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hx,(mem_flat S a _).mpr rfl⟩
  rw [he]
  apply le_antisymm
  · have hd : Differentiable ℝ f := by unfold f; fun_prop
    exact hd.differentiableOn.dimH_image_le
  · have hl := (ContinuousLinearMap.fst ℝ X Y).lipschitzWith.dimH_image_le
      (f '' {x | f x ∈ E})
    rw [image_image] at hl
    change dimH ((fun x : X => x) '' {x | f x ∈ E}) ≤ _ at hl
    simpa only [image_id'] using hl

theorem slopeRank [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] :
    Module.finrank ℝ (X →L[ℝ] Y) = Module.finrank ℝ X * Module.finrank ℝ Y := by
  rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := X) (F' := Y)).finrank_eq,
    Module.finrank_linearMap]

variable {m : ℕ} [MeasurableSpace X] [BorelSpace X]

theorem parallelBound (E : Set (X × (Fin m → ℝ))) (S : X →L[ℝ] (Fin m → ℝ))
    (A : Set (Fin m → ℝ)) (hA : volume A ≠ 0)
    {s : ℝ≥0∞} (hs : 0 < s)
    (h : ∀ a ∈ A, s ≤ dimH (E ∩ (flat S a : Set _))) :
    s + m ≤ dimH E := by
  let f := (ContinuousLinearMap.snd ℝ X (Fin m → ℝ)) -
    S.comp (ContinuousLinearMap.fst ℝ X (Fin m → ℝ))
  apply sectionDimension E f.lipschitzWith A hA hs
  intro a ha
  refine (h a ha).trans (dimH_mono (inter_subset_inter_right _ ?_))
  intro p hp
  change p.2 - S p.1 = a
  rw [(mem_flat S a p).mp hp, add_sub_cancel_left]

theorem fullFamilyBound [FiniteDimensional ℝ X]
    [MeasurableSpace (X →L[ℝ] (Fin m → ℝ))] [BorelSpace (X →L[ℝ] (Fin m → ℝ))]
    (μ : Measure (X →L[ℝ] (Fin m → ℝ))) [SigmaFinite μ]
    (E : Set (X × (Fin m → ℝ))) (P : Set ((X →L[ℝ] (Fin m → ℝ)) × (Fin m → ℝ)))
    (hm : MeasurableSet P) (hp : (μ.prod volume) P ≠ 0)
    {s : ℝ≥0∞} (hs : 0 < s)
    (h : ∀ p ∈ P, s ≤ dimH (E ∩ (flat p.1 p.2 : Set _))) :
    s + m ≤ dimH E := by
  by_contra hn
  apply hp
  rw [Measure.prod_apply hm]
  have hz (S : X →L[ℝ] (Fin m → ℝ)) : volume (Prod.mk S ⁻¹' P) = 0 := by
    by_contra ha
    exact hn (parallelBound E S _ ha hs (fun a ha' => h (S,a) ha'))
  simp [hz]

end KFlats
