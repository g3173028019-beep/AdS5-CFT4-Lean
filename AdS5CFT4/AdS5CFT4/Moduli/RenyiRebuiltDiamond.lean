import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic
/-! Reconstructed real CHM causal-diamond chart and the ordinary
vacuum ball boost generator. The density-operator identification is
an independent physical input, not proved by a coordinate change. -/
noncomputable section
namespace AdS5CFT4.Moduli.RenyiRebuilt
open Real
def denDiamond(t u:ℝ):ℝ:=cosh t+cosh u
def clockDiamond(R t u:ℝ):ℝ:=R*sinh t/denDiamond t u
def radiusDiamond(R t u:ℝ):ℝ:=R*sinh u/denDiamond t u
def conformalDiamond(R t u:ℝ):ℝ:=R/denDiamond t u
def A(R t u:ℝ):ℝ:=R*(1+cosh t*cosh u)/(denDiamond t u)^2
def B(R t u:ℝ):ℝ:= -R*sinh t*sinh u/(denDiamond t u)^2
theorem dpositive(t u:ℝ):0<denDiamond t u:=add_pos (cosh_pos t) (cosh_pos u)
theorem chart_dt(R t u:ℝ):
    HasDerivAt (fun s=>clockDiamond R s u) (A R t u) t ∧
    HasDerivAt (fun s=>radiusDiamond R s u) (B R t u) t:=by
  have d:=((hasDerivAt_cosh t).add_const (cosh u))
  have z:=dpositive t u
  constructor
  · unfold clockDiamond
    apply (((hasDerivAt_sinh t).const_mul R).div d z.ne').congr_deriv
    unfold A denDiamond
    field_simp [z.ne',show cosh t+cosh u≠0 by exact z.ne'] 
    linear_combination R*(cosh_sq_sub_sinh_sq t)
  · unfold radiusDiamond
    apply ((hasDerivAt_const t (R*sinh u)).div d z.ne').congr_deriv
    simp [B,denDiamond] <;>ring
theorem chart_du(R t u:ℝ):
    HasDerivAt (radiusDiamond R t) (A R t u) u ∧
    HasDerivAt (clockDiamond R t) (B R t u) u:=by
  have d:=((hasDerivAt_cosh u).const_add (cosh t))
  have z:=dpositive t u
  constructor
  · unfold radiusDiamond
    apply (((hasDerivAt_sinh u).const_mul R).div d z.ne').congr_deriv
    unfold A denDiamond;field_simp [z.ne',show cosh t+cosh u≠0 by exact z.ne']
    linear_combination R*(cosh_sq_sub_sinh_sq u)
  · unfold clockDiamond
    apply ((hasDerivAt_const u (R*sinh t)).div d z.ne').congr_deriv
    simp [B,denDiamond] <;>ring
theorem pulled_pair(R t u a b c d:ℝ):
    -(A R t u*a+B R t u*b)*(A R t u*c+B R t u*d)+
      (B R t u*a+A R t u*b)*(B R t u*c+A R t u*d)=conformalDiamond R t u^2*(-a*c+b*d):=by
  have h:A R t u^2-B R t u^2=conformalDiamond R t u^2:=by
    unfold A B conformalDiamond denDiamond
    field_simp [(dpositive t u).ne']
    have s:=cosh_sq_sub_sinh_sq t
    have v:=cosh_sq_sub_sinh_sq u
    linear_combination R^2*(cosh u^2-1)*s+R^2*sinh t^2*v
  linear_combination (-a*c+b*d)*h
theorem angular_pullback(R t u:ℝ):
    radiusDiamond R t u^2=conformalDiamond R t u^2*sinh u^2:=by unfold radiusDiamond conformalDiamond;ring
theorem boost_weight {R:ℝ}(hp:0<R)(u:ℝ):
    A R 0 u=(R^2-radiusDiamond R 0 u^2)/(2*R):=by
  simp [A,radiusDiamond,denDiamond]
  have z:0<1+cosh u:=by positivity
  field_simp [hp.ne',z.ne']
  nlinarith only [cosh_sq_sub_sinh_sq u]
#print axioms chart_dt
#print axioms chart_du
#print axioms pulled_pair
#print axioms boost_weight
end AdS5CFT4.Moduli.RenyiRebuilt
