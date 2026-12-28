import AdS5CFT4.Gauge.KKThermalTrace
import AdS5CFT4.Gauge.RP5KKRegulatorMath
/-! True scaled high-temperature moments in the common positive
energy regulator. Keep actual trace and pole order separately;
the finite pole is removed before taking a real right limit. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKThermal
open Real Filter Set AdS5CFT4.Moduli.KKWeyl
open AdS5CFT4.Gauge.RP5KK (mom mom_closed closed cutoff actual_cutoff_limit actual_cutoff_range)
open scoped Topology
def Q(even:Bool)(y:ℝ):ℝ:=if even then (1+y)*(1+y^2) else 1+y
def momentNumerator(j:Fin 5)(u:ℝ):ℝ:=
  if j=0 then 1 else if j=1 then u else if j=2 then u*(1+u) else
  if j=3 then u*(1+4*u+u^2) else u*(1+11*u+11*u^2+u^3)
theorem actual_factor(even:Bool)(y:ℝ):
    1-tPow even y=(1-y)*Q even y:=by
  cases even <;>norm_num [tPow,Q,step] <;>ring
theorem q_positive(even:Bool){y:ℝ}(hy:0<y):0<Q even y:=by
  cases even <;>unfold Q <;>simp <;>positivity
theorem actual_scaled_moment(even:Bool){y:ℝ}(hy:0<y)(hy1:y<1)(j:Fin 5):
    (1-y)^5*mom j.val (tPow even y)=
      (1-y)^(4-j.val)*momentNumerator j (tPow even y)/Q even y^(j.val+1):=by
  have T:tPow even y<1:=by
    unfold tPow;exact pow_lt_one₀ hy.le hy1 (by cases even <;>norm_num [step])
  let k:Fin 6:=⟨j.val,by omega⟩
  rw [show j.val=k.val from rfl,mom_closed T k]
  have E:1-tPow even y=(1-y)*Q even y:=actual_factor even y
  have hyN:1-y≠0:=(sub_pos.mpr hy1).ne'
  have hq:Q even y≠0:=(q_positive even hy).ne'
  fin_cases j <;>simp [k,closed,momentNumerator,E,mul_pow] <;>field_simp [hyN,hq] <;>ring
theorem scaled_moment_limit(even:Bool)(j:Fin 5):
    Tendsto (fun t:ℝ=>(1-cutoff t)^5*mom j.val (tPow even (cutoff t)))
      (𝓝[>] 0) (𝓝 (if j=4 then 24/((2*step even:ℝ)^5) else 0)):=by
  have C:ContinuousAt (fun y:ℝ=>(1-y)^(4-j.val)*momentNumerator j (tPow even y)/Q even y^(j.val+1)) 1:=by
    have Cn:Continuous (fun y:ℝ=>(1-y)^(4-j.val)*momentNumerator j (tPow even y)):=by
      unfold momentNumerator tPow
      split_ifs <;>fun_prop
    have Cq:Continuous (Q even):=by
      cases even
      · change Continuous (fun y:ℝ=>1+y);fun_prop
      · change Continuous (fun y:ℝ=>(1+y)*(1+y^2));fun_prop
    have Cd:=Cq.pow (j.val+1)
    exact Cn.continuousAt.div Cd.continuousAt (pow_ne_zero _ (q_positive even (by norm_num:0<(1:ℝ))).ne')
  have A:=C.tendsto.comp actual_cutoff_limit
  have B:(fun y:ℝ=>(1-y)^(4-j.val)*momentNumerator j (tPow even y)/Q even y^(j.val+1)) 1=
      (if j=4 then 24/((2*step even:ℝ)^5) else 0):=by
    cases even <;>fin_cases j <;>norm_num [momentNumerator,tPow,step,Q]
  change (1-1:ℝ)^(4-j.val)*momentNumerator j (tPow even 1)/Q even 1^(j.val+1)=_ at B
  rw [B] at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
  exact (actual_scaled_moment even (actual_cutoff_range ht).1 (actual_cutoff_range ht).2 j).symm
theorem scaled_temperature:
    Tendsto (fun t:ℝ=>(4*t)/(1-cutoff t)) (𝓝[>] 0) (𝓝 2):=by
  apply HasDerivAt.lhopital_zero_nhdsGT (f':=fun _=>4) (g':=fun t=>2*cutoff t)
  · filter_upwards with t;simpa using (hasDerivAt_id' t).const_mul (4:ℝ)
  · filter_upwards with t;have H:HasDerivAt cutoff (-2*cutoff t) t:=by
      unfold cutoff
      convert ((hasDerivAt_id' t).const_mul (-2:ℝ)).exp using 1 <;>ring
    convert H.const_sub 1 using 1 <;>ring
  · filter_upwards with t;unfold cutoff;positivity
  · have C:Continuous (fun t:ℝ=>4*t):=by fun_prop
    simpa using C.continuousAt (x:=0).tendsto.mono_left nhdsWithin_le_nhds
  · simpa using (actual_cutoff_limit.const_sub 1)
  · have H: Tendsto (fun t:ℝ=>4/(2*cutoff t)) (𝓝[>] 0) (𝓝 (4/(2*1))) :=
      tendsto_const_nhds.div (actual_cutoff_limit.const_mul 2) (by norm_num)
    convert H using 1 <;>norm_num
#print axioms actual_scaled_moment
#print axioms scaled_moment_limit
#print axioms scaled_temperature
end AdS5CFT4.Gauge.KKThermal
