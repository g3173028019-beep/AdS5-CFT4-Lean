import AdS5CFT4.Gauge.KerrExtremePullback
/-! Canonical AdS2 time for the original finite near-horizon
geometry, plus the retained Hopf electric twist. This is a local
squashed-S³ fibration, not an untwisted direct product. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrExtreme
open Real
def clock(u:ℝ):ℝ:=sqrt (timeCoef u/radiusSq u)
def electric(u w:ℝ):ℝ:=shiftCoef u w/clock u
def clockJac(u:ℝ)(v:Vec):Vec:=![v 0/clock u,v 1,v 2,v 3,v 4]
lemma radius_pos {u:ℝ}(hu:0<u):0<radiusSq u:=by unfold radiusSq;positivity
lemma time_pos {u:ℝ}(hu:0<u):0<timeCoef u:=by unfold timeCoef;positivity
lemma clock_pos {u:ℝ}(hu:0<u):0<clock u:=sqrt_pos.2 (div_pos (time_pos hu) (radius_pos hu))
theorem clock_sq {u:ℝ}(hu:0<u):clock u^2=timeCoef u/radiusSq u:=sq_sqrt (div_nonneg (time_pos hu).le (radius_pos hu).le)
theorem canonical_time {L u w R:ℝ}(hu:0<u)(v k:Vec):
    limitMetric L u w R (clockJac u v) (clockJac u k)=
      L^2*(radiusSq u*(-R^2*v 0*k 0+v 1*k 1/R^2)+
        fiberSq u*(v 2+electric u w*R*v 0)*(k 2+electric u w*R*k 0)+
        u*(v 3*k 3+v 4*k 4)):=by
  unfold limitMetric clockJac electric
  norm_num
  have E:timeCoef u/clock u^2=radiusSq u:=by
    rw [clock_sq hu]
    field_simp [(time_pos hu).ne',(radius_pos hu).ne']
  have Z(v:Vec):v 2+shiftCoef u w*R*(v 0/clock u)=
      v 2+shiftCoef u w/clock u*R*v 0:=by ring
  rw [Z,Z]
  left
  rw [show -(timeCoef u*R^2*(v 0/clock u)*(k 0/clock u))=
    -(timeCoef u/clock u^2)*R^2*v 0*k 0 by ring,E]
  ring
theorem actual_electric_sq {u w:ℝ}(hu:0<u)(h:AdS5CFT4.Moduli.EqualSpin.nonext u w=0):
    electric u w^2=(2*u+1)/(4*(u+1)*(3*u+1)^2):=by
  unfold electric shiftCoef
  rw [div_pow,clock_sq hu]
  unfold timeCoef radiusSq
  field_simp [hu.ne',show u+1≠0 by positivity,show 3*u+1≠0 by positivity]
  linear_combination extreme_relation hu h
#print axioms canonical_time
#print axioms actual_electric_sq
end AdS5CFT4.Gauge.KerrExtreme
