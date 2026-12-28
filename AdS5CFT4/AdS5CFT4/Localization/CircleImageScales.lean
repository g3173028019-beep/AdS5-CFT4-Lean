import AdS5CFT4.Localization.CircleImageAverage
/-! # Direct coarse- and fine-circle scale estimates
Do not equate an average with a pointwise limit. Split the actual
integer image series into the positive half and the reflected
negative half. Each grid translate on t∈[0,1] is squeezed between
adjacent sums of a decreasing positive integrable profile. The
integral test therefore bounds the pointwise coarse-circle error
uniformly by 2h, h=L/r. Near one center, t∈[0,1/2], the remaining
images have an explicit positive tail tending to zero in the
normalized local scaling. This is algebraic control, not an
unproved Poisson-resummation or asymptotic exponential claim.
-/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.CircleImageScales
open CircleImageKernel CircleImageAverage

def integralHalf(p h:ℝ):ℝ:=∫x in Ioi (0:ℝ),scaled p h x
def mass1(p:ℝ):ℝ:=∫x:ℝ,unit p x
def side(p h t:ℝ):ℝ:=∑'n:ℕ,scaled p h (t+n)
theorem full_scaling(p:ℝ){h:ℝ}(H:0<h):
    (∫x:ℝ,scaled p h x)=h⁻¹*mass1 p:=by
  unfold scaled mass1
  rw [Measure.integral_comp_mul_left]
  simp [Real.norm_eq_abs,abs_of_pos H]
theorem half_scaling(p:ℝ){h:ℝ}(H:0<h):integralHalf p h=mass1 p/(2*h):=by
  have F:=full_scaling p H
  have E:(fun x:ℝ↦scaled p h |x|)=scaled p h:=by
    funext x
    rcases le_or_gt 0 x with X|X
    · rw [abs_of_nonneg X]
    · rw [abs_of_neg X,scaled_even]
  rw [←E,integral_comp_abs] at F
  unfold integralHalf
  apply (eq_div_iff (by positivity : (2*h:ℝ)≠0)).2
  change (∫x in Ioi (0:ℝ),scaled p h x)*(2*h)=mass1 p
  calc _ = h*(2*(∫x in Ioi (0:ℝ),scaled p h x)) := by ring
       _ = _ := by rw [F,←mul_assoc,mul_inv_cancel₀ H.ne',one_mul]
theorem split_images{p h t:ℝ}(P:1 ≤ p)(H:0<h)(T0:0 ≤ t)(T1:t ≤ 1):
    normalized p h t=side p h t+side p h (1-t):=by
  unfold normalized side
  have G:=actual_summable_cell P H T0 T1
  rw [←tsum_nat_add_neg_add_one G]
  simp_rw [negative_image,Int.cast_natCast]
  rw [Summable.tsum_add (shifted_summable P H T0) (shifted_summable P H (sub_nonneg.mpr T1))]
theorem side_range{p h t:ℝ}(P:1 ≤ p)(H:0<h)(T0:0 ≤ t)(T1:t ≤ 1):
    integralHalf p h-1 ≤ side p h t ∧ side p h t ≤ integralHalf p h+1:=by
  have A:=scaled_anti (show 0 ≤ p by linarith) H
  have I:IntegrableOn (scaled p h) (Ioi 0):=(scaled_integrable P H.ne').integrableOn
  have S:=base_summable P H
  have U:=shifted_summable P H T0
  have J:=A.tsum_le_integral I (fun x _↦(scaled_pos p h x).le)
  have K:=A.integral_le_tsum S (fun x _↦(scaled_pos p h x).le)
  have E:=S.tsum_eq_zero_add
  simp only [Nat.cast_zero,scaled_zero] at E J
  have B:(∑'n:ℕ,scaled p h (n:ℝ)) -1 ≤ side p h t:=by
    rw [E,add_sub_cancel_left]
    apply Summable.tsum_le_tsum _ ((summable_nat_add_iff 1).2 S) U
    intro n
    push_cast
    exact A (show _∈Ici (0:ℝ) from by apply Set.mem_Ici.mpr;positivity) (show _∈Ici (0:ℝ) from by apply Set.mem_Ici.mpr;positivity) (by linarith)
  have C:side p h t ≤ ∑'n:ℕ,scaled p h (n:ℝ):=
    Summable.tsum_le_tsum (fun n↦A (show _∈Ici (0:ℝ) from by apply Set.mem_Ici.mpr;positivity) (show _∈Ici (0:ℝ) from by apply Set.mem_Ici.mpr;positivity) (by linarith)) U S
  constructor
  · unfold integralHalf
    linarith only [K,B]
  · unfold integralHalf
    linarith only [C,J]
theorem uniform_far_error{p h t:ℝ}(P:1 ≤ p)(H:0<h)(T0:0 ≤ t)(T1:t ≤ 1):
    |h*normalized p h t-mass1 p| ≤ 2*h:=by
  rw [split_images P H T0 T1]
  have A:=side_range P H T0 T1
  have B:=side_range P H (sub_nonneg.mpr T1) (by linarith:1-t ≤ 1)
  rw [half_scaling p H] at A B
  rcases A with ⟨A0,A1⟩;rcases B with ⟨B0,B1⟩
  have I:h*(mass1 p/(2*h))=mass1 p/2:=by field_simp
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left A0 H.le,mul_le_mul_of_nonneg_left B0 H.le,I]
  · linarith only [mul_le_mul_of_nonneg_left A1 H.le,mul_le_mul_of_nonneg_left B1 H.le,I]

theorem near_tail{p h t:ℝ}(P:1 ≤ p)(H:0<h)(T0:0 ≤ t)(T1:t ≤ 1/2):
    0 ≤ normalized p h t-scaled p h t ∧
    normalized p h t-scaled p h t ≤ 3*mass1 p/(2*h):=by
  have T2:t ≤ 1:=by linarith
  rw [split_images P H T0 T2]
  unfold side
  rw [(shifted_summable P H T0).tsum_eq_zero_add]
  simp only [Nat.cast_zero,add_zero]
  have S:Summable (fun n:ℕ↦scaled p h (t+((n+1:ℕ):ℝ))):=by
    exact (summable_nat_add_iff 1).2 (shifted_summable P H T0)
  have U:=shifted_summable P H (sub_nonneg.mpr T2)
  have A:=scaled_anti (show 0 ≤ p by linarith) H
  have X:(∑'n:ℕ,scaled p h (t+((n+1:ℕ):ℝ))) ≤ integralHalf p h:=by
    have Q:=(A.tsum_add_one_le_integral (scaled_integrable P H.ne').integrableOn
      (fun x _↦(scaled_pos p h x).le))
    apply le_trans ?_ Q
    apply Summable.tsum_le_tsum _ S ((summable_nat_add_iff 1).2 (base_summable P H))
    intro n
    exact A (show _∈Ici (0:ℝ) from by apply Set.mem_Ici.mpr;positivity) (show _∈Ici (0:ℝ) from by apply Set.mem_Ici.mpr;positivity) (by linarith)
  have H2:0<h/2:=by positivity
  have Y:side p h (1-t) ≤ integralHalf p (h/2):=by
    unfold side
    have Q:=((scaled_anti (show 0 ≤ p by linarith) H2).tsum_add_one_le_integral
      (scaled_integrable P H2.ne').integrableOn (fun x _↦(scaled_pos p (h/2) x).le))
    apply le_trans ?_ Q
    apply Summable.tsum_le_tsum _ U ((summable_nat_add_iff 1).2 (base_summable P H2))
    intro n
    unfold scaled
    have B:0 ≤ h/2*((n+1:ℕ):ℝ):=by positivity
    have D:0 ≤ h*(1-t+n):=mul_nonneg H.le (add_nonneg (sub_nonneg.mpr T2) (Nat.cast_nonneg n))
    have E:h/2*((n+1:ℕ):ℝ) ≤ h*(1-t+n):=by
      push_cast
      calc _ = h*((n+1)/2) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith : ((n:ℝ)+1)/2 ≤ 1-t+n) H.le
    have K:=scaled_anti (show 0 ≤ p by linarith) (show 0<(1:ℝ) by norm_num) B D E
    simpa [scaled] using K
  rw [half_scaling p H] at X
  rw [half_scaling p H2] at Y
  unfold side at Y
  have F:mass1 p/(2*(h/2))=mass1 p/h:=by ring
  rw [F] at Y
  have J:mass1 p/(2*h)+mass1 p/h=3*mass1 p/(2*h):=by ring
  have S0:0 ≤ ∑'n:ℕ,scaled p h (t+((n+1:ℕ):ℝ)):=tsum_nonneg fun n↦(scaled_pos p h _).le
  have U0:0 ≤ ∑'n:ℕ,scaled p h (1-t+n):=tsum_nonneg fun n↦(scaled_pos p h _).le
  constructor <;>linarith only [X,Y,J,S0,U0]
#print axioms uniform_far_error
#print axioms near_tail
end AdS5CFT4.Localization.CircleImageScales
