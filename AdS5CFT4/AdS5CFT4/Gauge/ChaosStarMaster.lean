import AdS5CFT4.Gauge.BulkSoundGreen
/-! # The exceptional gravitational sound equation on the whole D3 exterior
w=i, k²=−3/2 in KS units, c=w/k.  The ingoing equation loses *two*
blackening factors, not just a coordinate singularity in the vv constraint.
The remaining r.h. endpoint is ordinary. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Star
open AdS5CFT4.Gauge.BulkSound Complex
def V (u:ℂ):=(2*u+1)/(2*(1+u)^2)
def eqn (u Y Y' Y'' :ℂ):= -u*Y''+Y'-V u*Y
theorem sound_reduction {c q u:ℂ} (C:c^2=2/3) (Q:q^2= -3/2) (F:I*c*q= -1)
    (U:1+u≠0) (Y Y' Y'' :ℂ):
    regular c q u Y Y' Y''=(f u)^2*eqn u Y Y' Y'' := by
  have C4:c^4=(2/3:ℂ)^2:=by rw [show c^4=(c^2)^2 by ring,C]
  simp only [regular,g,n,r,eqn,V,f,C4,C,Q,show 2*I*c*q=2*(I*c*q) by ring,
    show 4*I*c*q=4*(I*c*q) by ring,F]
  field_simp [U] <;>ring
theorem star_parameters {q:ℂ} (hq:q^2= -3/2):
    (I/q)^2=2/3 ∧ I*(I/q)*q= -1:=by
  have n:q≠0:=by rintro rfl;norm_num at hq
  rw [div_pow,hq,I_sq];constructor
  · norm_num
  · field_simp [n] <;> simpa [I_sq]
theorem nonsingular_horizon (Y Y' Y'' :ℂ):
    eqn 1 Y Y' Y''=0 ↔ Y''=Y'-(3/8)*Y:=by norm_num [eqn,V];constructor <;>intro h <;>linear_combination -h
theorem UV_equation (u n n' n'' :ℂ):eqn u (u^2*n) (2*u*n+u^2*n') (2*n+4*u*n'+u^2*n'')=
   -(3*u^2*n'+u^3*n'')-u^2*V u*n:=by unfold eqn;ring
#print axioms sound_reduction
end AdS5CFT4.Gauge.Chaos.Star
