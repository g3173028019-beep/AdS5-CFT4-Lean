import AdS5CFT4.Gauge.BjorkenMilne
/-! Explicit flatness of the pulled-back Milne patch, checked from the
actual connection derivatives. Thus the BRSSS curvature term vanishes
for boost-invariant longitudinal expansion in flat boundary spacetime. -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
open Real Filter Set
open scoped Topology
theorem shift_time_pos (X:Point) (h:0<X 0) (d:Axis):
    ∀ᶠ u:ℝ in 𝓝 0,0<shift X d u 0:=by
  by_cases e:d=0
  · subst d
    have C:ContinuousAt (fun u:ℝ=>X 0+u) 0:=(continuous_const.add continuous_id).continuousAt
    have T:=C.tendsto.eventually (Ioi_mem_nhds (show (0:ℝ)<X 0+0 by simpa using h))
    filter_upwards [T] with u hu;simpa [shift] using hu
  · filter_upwards with u;simpa [shift,Ne.symm e] using h
theorem conn_partial (X:Point) (h:0<X 0) (d a b c:Axis):
    coordPart (fun Y=>conn Y a b c) X d=
      if d=0 then (if a=0∧b=1∧c=1 then 1 else 0)+
        (if a=1∧((b=0∧c=1)∨(b=1∧c=0)) then -1/(X 0)^2 else 0) else 0:=by
  have E:(fun u=>conn (shift X d u) a b c)=ᶠ[𝓝 0] (fun u=>
    (if a=0∧b=1∧c=1 then shift X d u 0 else 0)+
    (if a=1∧((b=0∧c=1)∨(b=1∧c=0)) then 1/(shift X d u 0) else 0)):=by
    filter_upwards [shift_time_pos X h d] with u hu;exact conn_actual (shift X d u) hu a b c
  unfold coordPart;rw [E.deriv_eq]
  by_cases e:d=0
  · subst d
    fin_cases a <;>fin_cases b <;>fin_cases c <;>norm_num [shift,deriv_const]
    all_goals
      have A:=((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_div ((hasDerivAt_id' (0:ℝ)).const_add (X 0)) (by simpa using h.ne')).deriv
      simpa only [id_eq,add_zero,zero_add,mul_one,one_mul,zero_mul,zero_sub,one_div] using A
  · simp [e,shift,Ne.symm e,deriv_const]
def riemann (X:Point) (a b c d:Axis):ℝ:=
  coordPart (fun Y=>conn Y a d b) X c-coordPart (fun Y=>conn Y a c b) X d+
    ∑e:Axis,(conn X a c e*conn X e d b-conn X a d e*conn X e c b)
set_option maxHeartbeats 600000 in
theorem milne_flat (X:Point) (h:0<X 0) (a b c d:Axis):riemann X a b c d=0:=by
  unfold riemann;simp_rw [conn_partial X h,conn_actual X h]
  fin_cases a <;>fin_cases b <;>fin_cases c <;>fin_cases d <;>norm_num [Fin.sum_univ_succ] <;>field_simp [h.ne'] <;>ring
#print axioms milne_flat
end AdS5CFT4.Gauge.Bjorken
