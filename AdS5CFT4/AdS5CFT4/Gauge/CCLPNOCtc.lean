import AdS5CFT4.Gauge.CCLPAngular
/-! Genuine positivity of the compact angular torus in the exterior
of the regular co-rotating BPS branch 0<a,b<1. The angular block
contains a potentially indefinite cross term; prove positivity of
the original metric by an exact completion of its rank-one pieces.
This excludes closed timelike *torus orbits* and does not claim the
full global causal theorem for arbitrary mixed-sign rotations. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLP
open Real
def angularVec(u v:ℝ):Ang→ℝ:=![0,0,u,v]
def baseAngle(a b x s u v:ℝ):ℝ:=
    (x+a^2)/xi a*s*u^2+(x+b^2)/xi b*(1-s)*v^2
theorem angular_complete_square(a b x s u v:ℝ):
    tangentMetric a b (mass a b) (charge a b) x s (angularVec u v) (angularVec u v)=
      baseAngle a b x s u v-(nu a b s (angularVec u v))^2+
      (charge a b*(omega a b s (angularVec u v)/rho a b x s)+nu a b s (angularVec u v))^2+
      (shapeF a b (mass a b) (charge a b) x s-(charge a b)^2)*
        (omega a b s (angularVec u v)/rho a b x s)^2:=by
  unfold tangentMetric electricForm baseAngle angularVec
  norm_num [omega,nu]
  ring
theorem charge_positive {a b:ℝ}(ha:0<a)(hb:0<b):0<charge a b:=by
  unfold charge AdS5CFT4.SUSY.IndexHorizon.q0
  positivity
theorem shape_positive_remainder {a b x s:ℝ}(ha:0<a)(hb:0<b)(hx:h a b≤x)(sp:0≤s)(su:s≤1):
    0≤shapeF a b (mass a b) (charge a b) x s-(charge a b)^2:=by
  have R:rho a b x s≥a+b:=by
    unfold rho
    have C:0≤1-s:=by linarith
    have H:h a b=a+b+a*b:=rfl
    nlinarith [mul_nonneg (sq_nonneg a) C,mul_nonneg (sq_nonneg b) sp,mul_pos ha hb]
  have E:shapeF a b (mass a b) (charge a b) x s-(charge a b)^2=
    2*charge a b*(1+a)*(1+b)*(rho a b x s-(a+b)):=by
    unfold shapeF charge mass AdS5CFT4.SUSY.IndexHorizon.q0 AdS5CFT4.SUSY.IndexHorizon.m0
    unfold AdS5CFT4.SUSY.IndexHorizon.q0
    ring
  rw [E];positivity [charge_positive ha hb,sub_nonneg.mpr R]
theorem base_dominates_nu {a b x s u v:ℝ}(ha:0<a)(hb:0<b)(au:a<1)(bu:b<1)(hx:h a b≤x)(sp:0<s)(su:s<1)
    (nonzero:u≠0∨v≠0):
    (nu a b s (angularVec u v))^2<baseAngle a b x s u v:=by
  have A:=xi_pos (show -1<a by linarith) au
  have B:=xi_pos (show -1<b by linarith) bu
  have H:h a b=a+b+a*b:=rfl
  have C:0<1-s:=by linarith
  have p:(x+a^2)/xi a>b^2:=by
    apply (lt_div_iff₀ A).mpr
    unfold xi AdS5CFT4.SUSY.IndexHorizon.Xi
    nlinarith [mul_pos ha hb,mul_pos hb (show 0<1-b by linarith),sq_nonneg (a*b)]
  have q:(x+b^2)/xi b>a^2:=by
    apply (lt_div_iff₀ B).mpr
    unfold xi AdS5CFT4.SUSY.IndexHorizon.Xi
    nlinarith [mul_pos ha hb,mul_pos ha (show 0<1-a by linarith),sq_nonneg (a*b)]
  have E:baseAngle a b x s u v-(nu a b s (angularVec u v))^2=
      ((x+a^2)/xi a-b^2)*s*u^2+((x+b^2)/xi b-a^2)*(1-s)*v^2+
        s*(1-s)*(b*u-a*v)^2:=by
    unfold baseAngle nu angularVec
    norm_num
    ring
  have U:0≤((x+a^2)/xi a-b^2)*s*u^2:=by positivity [sub_pos.mpr p]
  have V:0≤((x+b^2)/xi b-a^2)*(1-s)*v^2:=by positivity [sub_pos.mpr q]
  have W:0≤s*(1-s)*(b*u-a*v)^2:=by positivity
  apply sub_pos.mp
  rw [E]
  rcases nonzero with H|H
  · have U':0<((x+a^2)/xi a-b^2)*s*u^2:=by positivity [sub_pos.mpr p]
    linarith
  · have V':0<((x+b^2)/xi b-a^2)*(1-s)*v^2:=by positivity [sub_pos.mpr q]
    linarith
theorem no_angular_closed_timelike {a b x s u v:ℝ}(ha:0<a)(hb:0<b)(au:a<1)(bu:b<1)(hx:h a b≤x)(sp:0<s)(su:s<1)
    (nonzero:u≠0∨v≠0):
    0<tangentMetric a b (mass a b) (charge a b) x s (angularVec u v) (angularVec u v):=by
  rw [angular_complete_square]
  have A:=sub_pos.mpr (base_dominates_nu ha hb au bu hx sp su nonzero)
  have B:=shape_positive_remainder ha hb hx sp.le su.le
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg A (sq_nonneg _)) (mul_nonneg B (sq_nonneg _))
#print axioms no_angular_closed_timelike
end AdS5CFT4.Gauge.CCLP
