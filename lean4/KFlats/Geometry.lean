module
public import KFlats.Projection
public import Mathlib.Tactic.LinearCombination
open Finset
public noncomputable section
namespace KFlats

theorem exceptionalTimes {a b x y τ : ℝ} (hu : a^2+b^2 = 1)
    (hx : |x| ≤ 1) (ht : τ ≤ 1/4)
    (h1 : |a+x*b| < τ) (h2 : |a+y*b| < τ) :
    1/4 ≤ |b| ∧ |x-y| ≤ 8*τ := by
  have hb : 1/4 ≤ |b| := by
    by_contra! h
    have ha : |a| < 1/2 := by
      have he := abs_sub (a+x*b) (x*b)
      rw [add_sub_cancel_right, abs_mul] at he
      nlinarith [abs_nonneg b]
    nlinarith [sq_abs a, sq_abs b, abs_nonneg a, abs_nonneg b]
  refine ⟨hb,?_⟩
  have he := abs_sub (a+x*b) (a+y*b)
  rw [show a+x*b-(a+y*b) = (x-y)*b by ring, abs_mul] at he
  nlinarith [abs_nonneg (x-y)]

/-- The transverse coordinate in the long direction is recovered at the
first time, even when the second time is only known in the same cell. -/
theorem longRecovery {a b c d f g x y D τ : ℝ}
    (hu : f^2+g^2 = 1) (hx : |x| ≤ 1) (hd : |d| ≤ 1)
    (ht : τ ≤ |f+g*x|) (hxy : |x-y| ≤ D)
    (hz : |(a+b*x)-(c+d*y)| ≤ D)
    (he : |(-g)*(a-c)+f*(b-d)| ≤ D) :
    τ * |f*(a-c)+g*(b-d)| ≤ 4*D := by
  have hf : |f| ≤ 1 := by nlinarith [sq_abs f, sq_nonneg g]
  have hg : |g| ≤ 1 := by nlinarith [sq_abs g, sq_nonneg f]
  have hn : |-g+f*x| ≤ 2 := by
    have h := abs_add_le (-g) (f*x)
    rw [abs_neg, abs_mul] at h
    nlinarith [abs_nonneg x]
  have heval : |a-c+(b-d)*x| ≤ 2*D := by
    have h := abs_add_le ((a+b*x)-(c+d*y)) (d*(y-x))
    rw [show a+b*x-(c+d*y)+d*(y-x) = a-c+(b-d)*x by ring,
      abs_mul, abs_sub_comm y] at h
    nlinarith [abs_nonneg (x-y)]
  calc
    _ ≤ |f+g*x| * |f*(a-c)+g*(b-d)| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
    _ = |(a-c+(b-d)*x) - (-g+f*x)*(-g*(a-c)+f*(b-d))| := by
      rw [← abs_mul]
      congr 1
      linear_combination (a-c+(b-d)*x) * hu
    _ ≤ _ := by
      apply (abs_sub _ _).trans
      rw [abs_mul]
      nlinarith [abs_nonneg (-g*(a-c)+f*(b-d))]

theorem normalizedObservation {a b c d x z t D A : ℝ} (hd : |d| ≤ 1) (ha : 0 ≤ A)
    (hx : |x-t| ≤ D) (hz : |a+b*x-z| ≤ D) :
    |A*((a-c)+(b-d)*x) - A*(z-c-d*t)| ≤ 2*A*D := by
  rw [show A*((a-c)+(b-d)*x) - A*(z-c-d*t) = A*((a+b*x-z)-d*(x-t)) by ring,
    abs_mul, abs_of_nonneg ha]
  have h := abs_sub (a+b*x-z) (d*(x-t))
  rw [abs_mul] at h
  have he : |a+b*x-z-d*(x-t)| ≤ 2*D := by nlinarith [abs_nonneg (x-t)]
  nlinarith

end KFlats
