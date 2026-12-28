import AdS5CFT4.SUSY.CurvedWeylMetricJet
/-! Actual diagonal conformal orthonormal Lorentz coframe
e^a_μ=exp(u)δ^a_μ with arbitrary spacetime log-gradient.
Derive torsion-free metric-compatible spin connection on the
genuine real chart, not the time-only FLRW connection. -/
noncomputable section
open Matrix Real BigOperators
namespace AdS5CFT4.SUSY.ClassicalWeyl
open AdS5CFT4.Moduli.CoulombDilaton AdS5CFT4.SUSY.CurvedWeyl
open AdS5CFT4.Gauge.IIBLinear (shift shift0)
def frame(u:Scalar4)(x:Vec)(μ a:Ix):ℝ:=exp (u.field x)*δ a μ
def invFrame(u:Scalar4)(x:Vec)(a μ:Ix):ℝ:=exp (-u.field x)*δ a μ
def dFrame(u:Scalar4)(x:Vec)(ν μ a:Ix):ℝ:=exp (u.field x)*u.d x ν*δ a μ
def omega(v:Vec)(μ a b:Ix):ℝ:=flat a μ*v b-flat b μ*v a
theorem actual_frame_derivative(u:Scalar4)(x:Vec)(ν μ a:Ix):
 HasDerivAt (fun t=>frame u (shift x ν t) μ a) (dFrame u x ν μ a) 0:=by
 simpa [frame,dFrame,mul_comm,mul_left_comm,mul_assoc] using
  ((scalar_line u x ν).exp).mul_const (δ a μ)
theorem actual_frame_metric(u:Scalar4)(x:Vec)(μ ν:Ix):
 (∑a:Ix,sign a*frame u x μ a*frame u x ν a)=confMetric u x μ ν:=by
 rw [Finset.sum_eq_single μ]
 · unfold frame confMetric flat
   by_cases h:μ=ν
   · subst ν
     simp [δ]
     rw [mul_assoc,show exp (u.field x)*exp (u.field x)=exp (2*u.field x) by rw [←exp_add];congr 1;ring]
     ring
   · simp [δ,h]
 · intro a _ h
   simp [frame,δ,h]
 · simp
theorem actual_frame_inverse(u:Scalar4)(x:Vec)(μ ν:Ix):
 (∑a:Ix,frame u x μ a*invFrame u x a ν)=δ μ ν:=by
 rw [Finset.sum_eq_single μ]
 · unfold frame invFrame
   rw [show δ μ μ=1 by simp [δ],mul_one,←mul_assoc,←exp_add,add_neg_cancel,exp_zero,one_mul]
 · intro a _ H;simp [frame,δ,H]
 · simp
theorem omega_skew(v:Vec)(μ a b:Ix):omega v μ a b= -omega v μ b a:=by
 unfold omega;ring
lemma omega_frame(u:Scalar4)(x:Vec)(ν μ a:Ix):
 (∑b:Ix,omega (u.d x) ν a b*frame u x μ b)=exp (u.field x)*omega (u.d x) ν a μ:=by
 rw [Finset.sum_eq_single μ]
 · simp [frame,δ,mul_comm]
 · intro b _ H;simp [frame,δ,H]
 · simp
theorem actual_torsion_free(u:Scalar4)(x:Vec)(μ ν a:Ix):
 dFrame u x ν μ a-dFrame u x μ ν a+
 ∑b:Ix,sign a*(omega (u.d x) ν a b*frame u x μ b-
  omega (u.d x) μ a b*frame u x ν b)=0:=by
 rw [←Finset.mul_sum,Finset.sum_sub_distrib,omega_frame,omega_frame]
 unfold dFrame omega
 rw [flat_sym μ ν]
 have I:=flat_raised a μ
 have J:=flat_raised a ν
 linear_combination (exp (u.field x)*u.d x μ)*J-(exp (u.field x)*u.d x ν)*I
#print axioms actual_frame_derivative
#print axioms actual_frame_metric
#print axioms actual_frame_inverse
#print axioms actual_torsion_free
end AdS5CFT4.SUSY.ClassicalWeyl
