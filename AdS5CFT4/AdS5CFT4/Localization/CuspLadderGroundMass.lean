import AdS5CFT4.Localization.CuspLadderExactGround
/-! The actual zero-angle wave mass recurrence by integrated true
derivatives. This independently obtains the non-polynomial ground-state
moment in arXiv:1203.1019 (48)–(50), not by a quoted beta expectation. -/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS5CFT4.Localization.LadderFinite
open AdS5CFT4.Perturbative.CuspLadder

def waveMass(v:ℝ):ℝ:=∫x,(ground v x)^2

lemma ground_shift(v x:ℝ):ground (v+1) x=ground v x/cosh (x/2):=by
  unfold ground
  rw [show -(v+1)*log (cosh (x/2))=-v*log (cosh (x/2))-log (cosh (x/2)) by ring,
    sub_eq_add_neg,Real.exp_add,Real.exp_neg,Real.exp_log (cosh_pos _)]
  rfl

lemma shifted_sq(v x:ℝ):ground (v+1) x^2=ground v x^2/cosh (x/2)^2:=by
  rw [ground_shift,div_pow]

def waveTrial(v:ℝ)(V:0 < v):Trial where
  f:=ground v
  v:=ground1 v
  jet:=ground_deriv v
  norm_L1:=ground_integrable v V
  kinetic_L1:=ground_grad_integrable v V
  norm_pos:=ground_norm_pos v V

lemma wave_boundary(v:ℝ)(V:0 < v)(x:ℝ):
    boundaryD (waveTrial v V) v x=
      (v*(2*v+1)/4)*ground (v+1) x^2-v^2/2*ground v x^2:=by
  unfold boundaryD waveTrial ground1 q q1
  rw [shifted_sq]
  field_simp [(cosh_pos (x/2)).ne']
  linear_combination (4*v*(ground v x)^2)*(cosh_sq_sub_sinh_sq (x/2))

theorem wave_mass_recurrence(v:ℝ)(V:0 < v):waveMass (v+1)=2*v/(2*v+1)*waveMass v:=by
  have H:=boundary_mass_zero (waveTrial v V) V.le
  simp_rw [wave_boundary v V] at H
  have I:Integrable (fun x=>(v*(2*v+1)/4)*ground (v+1) x^2):=(ground_integrable _ (by linarith)).const_mul _
  have J:Integrable (fun x=>v^2/2*ground v x^2):=(ground_integrable v V).const_mul _
  rw [integral_sub I J,integral_const_mul,integral_const_mul] at H
  change v*(2*v+1)/4*waveMass (v+1)-v^2/2*waveMass v=0 at H
  have P:0 < 2*v+1:=by linarith
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff P.ne').2
  have L:v*(2*v+1)*waveMass (v+1)=2*v^2*waveMass v:=by linarith only [H]
  have M:v*((2*v+1)*waveMass (v+1)-2*v*waveMass v)=0:=by linarith only [L]
  have N:((2*v+1)*waveMass (v+1)-2*v*waveMass v)=0:=(mul_eq_zero.mp M).resolve_left V.ne'
  linarith only [N]

lemma actual_two_shift(v:ℝ)(V:0 < v):
    waveMass (v+2)/waveMass v=(2*v*(2*v+2))/((2*v+1)*(2*v+3)):=by
  have H:=wave_mass_recurrence v V
  have J:=wave_mass_recurrence (v+1) (by linarith)
  rw [show v+1+1=v+2 by ring,H] at J
  rw [J]
  have N:waveMass v≠0:=(ground_norm_pos v V).ne'
  have P:0 < 2*v+1:=by linarith
  have Q:0 < 2*v+3:=by linarith
  field_simp [N,P.ne',Q.ne',show 2*(v+1)+1≠0 by linarith]
  <;>ring

#print axioms wave_mass_recurrence
#print axioms actual_two_shift
end AdS5CFT4.Localization.LadderFinite
