import AdS5CFT4.Protected.NeutralTwistGaussContiguous
/-! Passing the exact coefficient relation through the actual
convergent collinear Gauss series. No formal power-series equality
is substituted for a separated physical block. -/
noncomputable section
namespace AdS5CFT4.Protected.NeutralTwist
open AdS5CFT4.SUSY.PositiveBlock Finset

lemma shift_actual {f:ℕ→ℝ}{z a:ℝ}(H:HasSum (fun n:ℕ=>z^n*f n) a):
 HasSum (fun n:ℕ=>z^n*sh f n) (z*a):=by
 rw [←hasSum_nat_add_iff' 1,sum_range_one]
 simp only [sh,pow_zero,mul_zero,sub_zero]
 apply (H.mul_left z).congr_fun
 intro n
 rw [pow_succ]
 ring

theorem actual_adjacent_series{h z:ℝ}(hh:0<h)(hz:0≤z)(hr:z<1):
 (1-z/2)*series (h+1) z=series h z+aCoeff h*z^2*series (h+2) z:=by
 have A:=real_sum (h:=h+1) (by positivity) hz hr
 have B:=real_sum hh hz hr
 have C0:=real_sum (h:=h+2) (by positivity) hz hr
 have L:=A.sub ((shift_actual A).mul_left (1/2:ℝ))
 have R:=B.add ((shift_actual (shift_actual C0)).mul_left (aCoeff h))
 have E:(series (h+1) z-(1/2)*(z*series (h+1) z))=
   series h z+aCoeff h*(z*(z*series (h+2) z)):=by
   apply HasSum.unique _ R
   apply L.congr_fun
   intro n
   linear_combination (norm := ring) (-z^n)*every_contiguous_coeff h hh n
 linear_combination E

def singletMiddle(h:ℝ):ℝ:=(h+1)*(h+2)/(6*(2*h+1)*(2*h+5))
def singletTop(h:ℝ):ℝ:=(h+2)^2*(h+3)^2/(16*(2*h+3)*(2*h+5)^2*(2*h+7))
def adjointTop(h:ℝ):ℝ:=aCoeff (h+1)

lemma middle_coeff(h:ℝ)(hh:0<h):aCoeff h+aCoeff (h+1)-1/12=singletMiddle h:=by
 unfold aCoeff singletMiddle
 field_simp [show 2*h+1≠0 by positivity,show 2*h+3≠0 by positivity,show 2*h+5≠0 by positivity]
 ring

lemma top_coeff(h:ℝ)(hh:0<h):aCoeff (h+1)*aCoeff (h+2)=singletTop h:=by
 unfold aCoeff singletTop
 field_simp [show 2*(h+1)+1≠0 by positivity,show 2*(h+1)+3≠0 by positivity,
  show 2*(h+2)+1≠0 by positivity,show 2*(h+2)+3≠0 by positivity,
  show 2*h+3≠0 by positivity,show 2*h+5≠0 by positivity,show 2*h+7≠0 by positivity]
 ring

theorem actual_singlet_series{h z:ℝ}(hh:0<h)(hz:0≤z)(hr:z<1):
 (1-z+z^2/6)*series (h+2) z=
 series h z+singletMiddle h*z^2*series (h+2) z+singletTop h*z^4*series (h+4) z:=by
 have E0:=actual_adjacent_series hh hz hr
 have E1:=actual_adjacent_series (h:=h+1) (by positivity) hz hr
 have E2:=actual_adjacent_series (h:=h+2) (by positivity) hz hr
 rw [show h+1+1=h+2 by ring,show h+1+2=h+3 by ring] at E1
 rw [show h+2+1=h+3 by ring,show h+2+2=h+4 by ring] at E2
 rw [←middle_coeff h hh,←top_coeff h hh]
 linear_combination (1-z/2)*E1+E0+(aCoeff (h+1)*z^2)*E2

theorem actual_adjoint_series{h z:ℝ}(hh:0<h)(hz:0≤z)(hr:z<1):
 z*(1-z/2)*series (h+2) z=z*series (h+1) z+adjointTop h*z^3*series (h+3) z:=by
 have E:=actual_adjacent_series (h:=h+1) (by positivity) hz hr
 rw [show h+1+1=h+2 by ring,show h+1+2=h+3 by ring] at E
 unfold adjointTop
 linear_combination z*E

#print axioms actual_adjacent_series
#print axioms actual_singlet_series
#print axioms actual_adjoint_series
end AdS5CFT4.Protected.NeutralTwist
