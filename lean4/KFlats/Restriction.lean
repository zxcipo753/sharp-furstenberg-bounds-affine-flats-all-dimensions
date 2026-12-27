module
public import KFlats.Collisions
public import KFlats.Narrow
public import Mathlib.Tactic.Module

open Set Module Metric
@[expose] public noncomputable section
namespace KFlats

variable {r m : ℕ}

def liftPair (z a : V r) : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) × V r) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (p,p.1 • z + p.2 • a)
      map_add' := by intro x y; simp [add_smul,add_add_add_comm]
      map_smul' := by intro b x; simp [smul_add,mul_smul] }

def lineRestriction (M : ((ℝ × ℝ) × V r) →L[ℝ] V m) (z a : V r) :=
  M.comp (liftPair z a)

theorem homogeneousChart (C : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (B : (ℝ × ℝ) →L[ℝ] V r) :
    ∃ z a : V r, C.toContinuousLinearMap.prod B =
      (liftPair z a).comp C.toContinuousLinearMap := by
  refine ⟨B (C.symm (1,0)),B (C.symm (0,1)),?_⟩
  apply ContinuousLinearMap.ext
  intro p
  refine Prod.ext rfl ?_
  change B p = (C p).1 • B (C.symm (1,0)) + (C p).2 • B (C.symm (0,1))
  rw [← map_smul B,← map_smul B,← map_add,← map_smul,← map_smul,← map_add]
  simp

theorem collisionTransfer (M N : ((ℝ × ℝ) × V r) →L[ℝ] V m)
    (C : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (z a : V r) :
    ‖M.comp ((liftPair z a).comp C) - N.comp ((liftPair z a).comp C)‖ ≤
      ‖lineRestriction M z a - lineRestriction N z a‖ * ‖C‖ :=
  ContinuousLinearMap.opNorm_comp_le (lineRestriction M z a - lineRestriction N z a) C

theorem chartRecovery (L T : (ℝ × ℝ) →L[ℝ] V m) (C : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) :
    ‖L-T‖ ≤ ‖L.comp C.toContinuousLinearMap - T.comp C.toContinuousLinearMap‖ *
      ‖C.symm.toContinuousLinearMap‖ := by
  have h := ContinuousLinearMap.opNorm_comp_le
    (L.comp C.toContinuousLinearMap - T.comp C.toContinuousLinearMap)
    C.symm.toContinuousLinearMap
  have he : (L.comp C.toContinuousLinearMap - T.comp C.toContinuousLinearMap).comp
      C.symm.toContinuousLinearMap = L-T := by apply ContinuousLinearMap.ext; intro x; simp
  rwa [he] at h

theorem sliceObservation (M : ((ℝ × ℝ) × V r) →L[ℝ] V m) (z a y : V r) (x : ℝ) :
    ‖M ((1,x),y) - (M ((1,0),z) + x • M ((0,1),a))‖ ≤
      ‖M‖ * ‖y-z-x • a‖ := by
  rw [← map_smul,← map_add,← map_sub]
  have h : ((1,x),y) - (((1,0),z) + x • ((0,1),a)) =
      ((0 : ℝ × ℝ),y-z-x • a) := by simp [sub_sub]
  rw [h]
  simpa [Prod.norm_def] using M.le_opNorm ((0 : ℝ × ℝ),y-z-x • a)

def rounded (δ : ℝ) (p : ℝ × V r) (a : V r) : V r :=
  fun i => δ*(label δ p a i : ℝ)

theorem roundedObservation (M : ((ℝ × ℝ) × V r) →L[ℝ] V m) (a : V r)
    (p : ℝ × V r) {δ : ℝ} (hδ : 0 < δ) :
    ‖M ((1,p.1),p.2) - lineRestriction M (rounded δ p a) a (1,p.1)‖ ≤ ‖M‖ * δ := by
  let z := rounded δ p a
  have e : lineRestriction M z a (1,p.1) = M ((1,0),z) + p.1 • M ((0,1),a) := by
    rw [← map_smul,← map_add]
    change M ((1,p.1),(1:ℝ) • z + p.1 • a) = _
    simp
  rw [e]
  refine (sliceObservation M z a _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply (pi_norm_le_iff_of_nonneg hδ.le).mpr
  intro i
  let t := p.2 i - p.1*a i
  have lo := (le_div_iff₀ hδ).mp (Int.floor_le (t/δ))
  have hi := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (t/δ))
  change ‖p.2 i - δ * (⌊t/δ⌋ : ℝ) - p.1*a i‖ ≤ δ
  rw [Real.norm_eq_abs,abs_le]
  unfold t at *
  constructor <;> nlinarith

theorem columnRecovery (B Q : V r →L[ℝ] V m) (v c : V m)
    (x x' : V r) (y y' : ℝ) (o : V m) {δ scale : ℝ} (hl : 0 ≤ scale)
    (hx : ‖x-x'‖ ≤ δ) (hy : |y-y'| ≤ δ) (hc : ‖c-v‖ ≤ δ)
    (ho : ‖B x + y • c - o‖ ≤ δ) :
    ‖scale • ((B-Q) x) - scale • (o - Q x' - y' • v)‖ ≤
      scale * ((1 + ‖Q‖ + |y| + ‖v‖) * δ) := by
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hl]
  apply mul_le_mul_of_nonneg_left _ hl
  have he : (B-Q) x - (o - Q x' - y' • v) =
      (B x + y • c - o) - Q (x-x') - y • (c-v) - (y-y') • v := by
    rw [map_sub,sub_apply]
    module
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have h1 := (Q.le_opNorm (x-x')).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have h2 := norm_sub_le (B x + y • c - o) (Q (x-x'))
  have h3 := norm_sub_le (B x + y • c - o - Q (x-x')) (y • (c-v))
  rw [norm_smul,Real.norm_eq_abs] at h3 ⊢
  nlinarith [abs_nonneg y,norm_nonneg v]

end KFlats
