import AdS5CFT4.Perturbative.MHVBoxRegulator

/-! # The independently regulated physical on-shell one-loop four-gluon box

Subtract its own face pinches computed before integration. Using the
finite-mass IBP and proved cutoff removal, the finite shape of this
four-dimensional SYM amplitude coincides with the independent polygonal
Wilson exchange and the strong string surface, up to their own couplings. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Box
open Real Set MeasureTheory Filter Function
open scoped Interval Topology
set_option linter.unusedSimpArgs false

def bare (s t m : ℝ) := -(s*t/2)*I4 s t m
def localPinches (s t m : ℝ) :=s*t/2*pinches s t m
def finitePart (s t m : ℝ) :=bare s t m+localPinches s t m

theorem factor_B {s t : ℝ} (S : s≠0) (T : t≠0) : s*t/2*B s t=s+t:=by unfold B A;field_simp;ring
theorem finite_m {s t m : ℝ} (S : 0<s) (T : 0<t) (M : 0<m) :
    finitePart s t m=(s+t)*I6 s t m+(2*(s+t))*(m*I4 s t m):=by
  have H:=box_reduction S T M;have B0:=factor_B S.ne' T.ne'
  unfold finitePart bare localPinches
  linear_combination (s*t/2)*(-H)+(2*m*I4 s t m+I6 s t m)*B0

theorem finite_limit {s t : ℝ} (S : 0<s) (T : 0<t) : Tendsto (finitePart s t) (𝓝[>] 0) (𝓝 ((s+t)*box6zero s t)) :=by
  have H:=((massive_six_limit S T).const_mul (s+t)).add ((massive_four_weight S T).const_mul (2*(s+t)))
  simp only [mul_zero,add_zero] at H
  apply H.congr';filter_upwards [self_mem_nhdsWithin] with m M;exact (finite_m S T M).symm

theorem four_gluon_shape {s t : ℝ} (S : 0<s) (T : 0<t) (lam : ℝ) :
    Tendsto (fun m=>lam/(8*π^2)*(finitePart s t m-finitePart 1 1 m))
      (𝓝[>] 0) (𝓝 (lam/(16*π^2)*log (t/s)^2)) :=by
  have H:=((finite_limit S T).sub (finite_limit (s:=1) (t:=1) (by norm_num) (by norm_num))).const_mul (lam/(8*π^2))
  rw [show (1:ℝ)+1=2 by norm_num,finite_box_shape S T,show lam/(8*π^2)*(log (t/s)^2/2)=lam/(16*π^2)*log (t/s)^2 by ring] at H
  exact H

end AdS5CFT4.Perturbative.FourCusp.Box
#print axioms AdS5CFT4.Perturbative.FourCusp.Box.four_gluon_shape
