import AdS5CFT4.Localization.WilsonOrdinaryBessel
/-! Recurrence from an independent actual endpoint integral:
d_y[√(1−y²) sin(xy)] has zero integral on (−1,1).
The two signed terms are each L1 under the original arcsine
chart. Therefore x(J0−J1')=J1, for every real x. -/
noncomputable section
open Real MeasureTheory Set
namespace AdS5CFT4.Localization.WilsonOrdinaryBessel

def edge(x y:ℝ):ℝ:=sqrt (1-y^2)*sin (x*y)
def edgeDeriv(x y:ℝ):ℝ:=
  π*(x*(w y*cos (x*y)-w y*(y^2*cos (x*y)))-w y*(y*sin (x*y)))
lemma interior_pos{y:ℝ}(Y:y∈Ioo (-1:ℝ) 1):0<1-y^2:=by
  have P:=mul_pos (sub_pos.mpr Y.2) (show 0<1+y by linarith [Y.1])
  nlinarith
lemma edge_jet(x:ℝ){y:ℝ}(Y:y∈Ioo (-1:ℝ) 1):HasDerivAt (edge x) (edgeDeriv x y) y:=by
  have P:=interior_pos Y
  have A:=((hasDerivAt_pow 2 y).const_sub 1).sqrt P.ne'
  have B:=((hasDerivAt_id y).const_mul x).sin
  convert A.mul B using 1
  · rfl
  · have J:=sq_sqrt P.le
    simp only [edgeDeriv,w,arc,Pi.mul_apply,id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat]
    field_simp [pi_ne_zero,(sqrt_pos.mpr P).ne']
    nlinarith only [J,congrArg (fun t:ℝ↦t*(x*cos (x*y))) J]
lemma edge_L1(x:ℝ):Integrable (edgeDeriv x) m:=by
  exact (((J0_L1 x).sub (J1prime_L1 x)).const_mul x |>.sub (J1_L1 x)).const_mul π
theorem actual_recurrence(x:ℝ):x*(J0 x-J1prime x)=J1 x:=by
  have G:Continuous (edge x):=by unfold edge;fun_prop
  have I:IntervalIntegrable (edgeDeriv x) volume (-1) 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1:ℝ)≤1),
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact edge_L1 x
  have K:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (-1:ℝ)≤1) G.continuousOn (fun y Y↦edge_jet x Y) I
  have Z0:edge x (-1)=0:=by unfold edge;norm_num
  have Z1:edge x 1=0:=by unfold edge;norm_num
  rw [Z1,Z0,sub_zero,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),integral_Ioc_eq_integral_Ioo] at K
  change (∫y,edgeDeriv x y ∂m)=0 at K
  unfold edgeDeriv at K
  have B:Integrable (fun y↦w y*cos (x*y)-w y*(y^2*cos (x*y))) m:=(J0_L1 x).sub (J1prime_L1 x)
  have A:Integrable (fun y↦x*(w y*cos (x*y)-w y*(y^2*cos (x*y)))) m:=B.const_mul _
  rw [integral_const_mul,integral_sub A (J1_L1 x),integral_const_mul,integral_sub (J0_L1 x) (J1prime_L1 x)] at K
  change π*(x*(J0 x-J1prime x)-J1 x)=0 at K
  exact sub_eq_zero.mp ((mul_eq_zero.mp K).resolve_left pi_ne_zero)
theorem J1_jet_recurrence{x:ℝ}(X:0<x):HasDerivAt J1 (J0 x-J1 x/x) x:=by
  have H:=actual_recurrence x
  apply (J1_jet x).congr_deriv
  field_simp [X.ne']
  linarith
#print axioms actual_recurrence
#print axioms J1_jet_recurrence
end AdS5CFT4.Localization.WilsonOrdinaryBessel
