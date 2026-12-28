import AdS5CFT4.Moduli.HMSurfaceClock
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! A quantitative lower barrier for the actual EF boundary delay. On
sqrt(3a⁴−1)≤y≤1 the true clock density dominates 1/(108y); the branch
therefore has arbitrarily large physical time, not just a formally
maximal interior energy result. -/
noncomputable section
namespace AdS5CFT4.Moduli.HM
open Real Set Filter MeasureTheory
open scoped Topology Interval
def core(a:ℝ):ℝ:=sqrt (eps a)
def delay(a:ℝ):ℝ:=∫y in (0:ℝ)..1,clockElement a y
theorem eng_le {a:ℝ}(h:a∈Ioo critical 1):eng a≤1:=by
  have p:=critical_pos.trans h.1; have b:1-a^4≤1:=sub_le_self _ (pow_nonneg p.le _)
  have sq:sqrt (1-a^4)≤1:=by simpa using sqrt_le_sqrt b
  exact (mul_le_mul_of_nonneg_left sq p.le).trans (by simpa using h.2.le)
theorem core_closed {a:ℝ}(h:critical<a):0<core a ∧ core a^2=eps a:=
  ⟨sqrt_pos.mpr (eps_pos h),sq_sqrt (eps_pos h).le⟩
theorem rad_bounds {a y:ℝ}(ha:a∈Ioo critical 1)(lo:core a≤y)(hi:y≤1):
    0<y ∧ tipD a y≤8*y ∧ S a y+eng a≤9:=by
  have ap:=critical_pos.trans ha.1;have yp:0<y:=(core_closed ha.1).1.trans_le lo
  have sy:y^2≤1:=pow_le_one₀ yp.le hi
  let x:=depth a y;have xp:0<x:=depth_pos ha.1 y
  have xu:x≤2:=by dsimp [x,depth];linarith [ha.2]
  have d1:x+a≤3:=by linarith [ha.2]
  have xa:0≤x+a:=by positivity
  have xs:x^2≤4:=by nlinarith [mul_nonneg (sub_nonneg.mpr xu) (show 0≤2+x by positivity)]
  have d3:x^2+2*a^2≤6:=by linarith [pow_le_one₀ ap.le ha.2.le (n:=2)]
  have en:eps a≤y^2:=by rw [←(core_closed ha.1).2];exact pow_le_pow_left₀ (core_closed ha.1).1.le lo 2
  have D:d2 a y≤57*y^2:=by
    change (x+a)*(eps a+y^2*(x+a)*(x^2+2*a^2))≤_
    calc _≤3*(y^2+y^2*3*6):=by
           apply mul_le_mul d1 _ (by positivity [eps_pos ha.1]) (by norm_num)
           apply add_le_add en;gcongr
         _=_:=by ring
  have d:tipD a y≤8*y:=by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    change (sqrt (d2 a y))^2≤(8*y)^2;rw [sq_sqrt (d_positive ha.1 y).le];nlinarith only [sq_nonneg y,D]
  refine ⟨yp,d,?_⟩
  have sd:S a y≤8:=by unfold S;calc y*tipD a y≤y*(8*y):=by gcongr
                                  _≤8:=by nlinarith only [sy]
  linarith [eng_le ha]
theorem log_density {a y:ℝ}(h:a∈Ioo critical 1)(lo:core a≤y)(hi:y≤1):
    (1/108:ℝ)/y≤clockElement a y:=by
  have ⟨yp,d,ss⟩:=rad_bounds h lo hi
  have dp:=tipD_pos h.1 y;have ec:=right_chart h yp.le
  have r4:critical^4≤depth a y^4:=pow_le_pow_left₀ critical_pos.le (by unfold depth;linarith [h.1,sq_nonneg y]) 4
  have dd:=mul_le_mul d ss ec.le (show 0≤8*y by positivity)
  unfold clockElement areaElement
  rw [div_div (2*depth a y^4) (tipD a y) (S a y+eng a)];apply (div_le_div_iff₀ yp (mul_pos dp ec)).mpr
  have ss:(1/108:ℝ)*(tipD a y*(S a y+eng a))≤(1/108)*(8*y*9):=by gcongr
  calc _≤(1/108)*(8*y*9):=ss
       _≤2*depth a y^4*y:=by apply le_of_sub_nonneg; nlinarith only [mul_nonneg ((show (1:ℝ)/3≤depth a y^4 by linarith [crit_fourth,r4]) |> sub_nonneg.mpr) yp.le]
theorem collar_delay {a:ℝ}(h:a∈Ioo critical 1)(small:core a≤1):
    -(log (core a))/108≤delay a:=by
  have p:0<core a:=(core_closed h.1).1
  have int:IntervalIntegrable (fun y:ℝ=>(1/108:ℝ)/y) volume (core a) 1:=by
    apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le small];exact continuousOn_const.div continuous_id.continuousOn (fun y hy=>(p.trans_le hy.1).ne')
  have bound:=intervalIntegral.integral_mono_on (μ:=volume) small int (clock_int h p.le zero_le_one) (fun y hy=>log_density h hy.1 hy.2)
  have add:=intervalIntegral.integral_mono_interval p.le small le_rfl (show 0≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] clockElement a by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy;exact (div_pos (area_pos h.1 y) (right_chart h hy.1.le)).le) (clock_int h le_rfl zero_le_one)
  have K:=bound.trans add;change _≤delay a at K
  simp_rw [div_eq_mul_inv] at K;rw [intervalIntegral.integral_const_mul,integral_inv_of_pos p zero_lt_one,log_div one_ne_zero p.ne',log_one] at K;linarith
theorem core_shrinks:Tendsto core (𝓝[>] critical) (𝓝[>] 0):=by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · have e:core critical=0:=by simp [core,eps,crit_fourth]
    rw [←e];exact (show Continuous core by unfold core eps;fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with a ha;exact (core_closed ha).1
theorem late_delay:Tendsto delay (𝓝[>] critical) atTop:=by
  have t:Tendsto (fun a=> -log (core a)) (𝓝[>] critical) atTop:=tendsto_neg_atTop_iff.mpr (tendsto_log_nhdsGT_zero.comp core_shrinks)
  have g:=t.atTop_div_const (by norm_num:(0:ℝ)<108)
  apply tendsto_atTop_mono' _ _ g
  filter_upwards [Ioo_mem_nhdsGT crit_lt,(tendsto_nhdsWithin_iff.mp core_shrinks).1.eventually_lt_const (by norm_num:0<(1:ℝ))] with a h e
  exact collar_delay h e.le
#print axioms collar_delay
#print axioms late_delay
end AdS5CFT4.Moduli.HM
