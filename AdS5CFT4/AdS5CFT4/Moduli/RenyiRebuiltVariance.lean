import AdS5CFT4.Moduli.RenyiRebuiltBallWick
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Separated exterior modular generator, with actual finite collar
t>0 from the first ball; no stress contact at coincident points is used.
The log coefficient gives the capacity independently of Einstein
thermal derivatives, but the power divergences use a different regulator. -/
noncomputable section
namespace AdS5CFT4.Moduli.RenyiRebuilt
open Real Set Filter MeasureTheory
open scoped Topology Interval
def prim(d:ℝ):ℝ:=-d/(4*(d^2-1)^2)-d/(8*(d^2-1))-log ((d-1)/(d+1))/16
theorem prim_jet {d:ℝ}(dp:1<d):HasDerivAt prim (d^2/(d^2-1)^3) d:=by
  have h:0<d^2-1:=by nlinarith
  have x:=hasDerivAt_id d
  have D:HasDerivAt (fun w:ℝ=>w^2-1) (2*d) d:=by simpa using ((x.pow 2).sub_const 1)
  have n:d+1≠0:=by linarith
  have j:=(((((x.neg).div ((D.pow 2).const_mul 4) (by dsimp;positivity))).sub
    (x.div (D.const_mul 8) (by dsimp;positivity))).sub ((((x.sub_const 1).div (x.add_const 1) n).log
      (div_ne_zero (show d-1≠0 by linarith) n)).div_const 16))
  apply j.congr_deriv;dsimp
  field_simp [h.ne',n,show d-1≠0 by linarith] <;>ring
theorem primitive_top:Tendsto prim atTop (𝓝 0):=by
  let F:=fun w:ℝ=>-w^3/(4*(1-w^2)^2)-w/(8*(1-w^2))-log ((1-w)/(1+w))/16
  have c:ContinuousAt F 0:=by unfold F;fun_prop (disch:=norm_num)
  have j:=c.tendsto.comp (tendsto_inv_atTop_zero : Tendsto (fun d:ℝ=>d⁻¹) atTop (𝓝 0))
  simp [F] at j
  apply j.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with d h
  unfold prim
  change -(d⁻¹)^3/(4*(1-(d⁻¹)^2)^2)-d⁻¹/(8*(1-(d⁻¹)^2))-log ((1-d⁻¹)/(1+d⁻¹))/16=_
  rw [show (1-d⁻¹)/(1+d⁻¹)=(d-1)/(d+1) by field_simp [show d≠0 by linarith,show d+1≠0 by linarith] <;>ring]
  field_simp [show d≠0 by linarith,show d^2-1≠0 by nlinarith] <;>ring
theorem variance_primitive {t:ℝ}(tp:0<t):(∫d in Ioi (1+t),d^2/(d^2-1)^3)= -prim (1+t):=by
  have h:∀d∈Ici (1+t),HasDerivAt prim (d^2/(d^2-1)^3) d:=fun d hd=>prim_jet (by linarith [hd.out])
  have I:IntegrableOn (fun d:ℝ=>d^2/(d^2-1)^3) (Ioi (1+t)):=
    integrableOn_Ioi_deriv_of_nonneg' h (fun d hd=>by
      have p:1<d:=by linarith [hd.out]
      have x:0<d^2-1:=by nlinarith
      exact div_nonneg (sq_nonneg _) (pow_nonneg x.le _)) primitive_top
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' h I primitive_top];ring
def covariance(C t:ℝ):ℝ:=4*π^2*(∫d in Ioi (1+t),d^2*(d^2-1)*ballRead C d)
theorem measured_covariance {t:ℝ}(tp:0<t)(C:ℝ):
    covariance C t=π^4*C/10*(1/t^2+1/t+log t-1/(2+t)^2+1/(2+t)-log (2+t)):=by
  unfold covariance
  have j:(∫d in Ioi (1+t),d^2*(d^2-1)*ballRead C d)=
      ∫d in Ioi (1+t),(2*π^2*C/5)*(d^2/(d^2-1)^3):=by
    apply setIntegral_congr_fun measurableSet_Ioi;intro d hd
    have p:1<d:=by linarith [hd.out]
    change d^2*(d^2-1)*ballRead C d=(2*π^2*C/5)*(d^2/(d^2-1)^3)
    rw [exterior_observable p C]
    field_simp [show d^2-1≠0 by nlinarith] <;>ring
  rw [j,integral_const_mul,variance_primitive tp,prim,
    show (1+t-1)/(1+t+1)=t/(2+t) by congr 1 <;>ring,log_div tp.ne' (show 2+t≠0 by positivity)]
  field_simp [tp.ne',show 2+t≠0 by positivity,show (1+t)^2-1≠0 by nlinarith] <;>ring
theorem capacity_log(C:ℝ):
    Tendsto (fun t=>(covariance C t-(π^4*C/10)*(1/t^2+1/t))/log t) (𝓝[>] 0) (𝓝 (π^4*C/10)):=by
  let g:=fun t:ℝ=> -1/(2+t)^2+1/(2+t)-log (2+t)
  have c:ContinuousAt g 0:=by unfold g;fun_prop (disch:=norm_num)
  have r: Tendsto (fun t=>g t/log t) (𝓝[>] 0) (𝓝 0):=by
    have q:=(c.tendsto.mono_left nhdsWithin_le_nhds).div_atBot tendsto_log_nhdsGT_zero
    exact q
  have h:=(r.const_add 1).const_mul (π^4*C/10);norm_num at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with t (tp:0<t) (lt:t<1)
  rw [measured_covariance tp C];dsimp [g]
  field_simp [(log_neg tp lt).ne] <;>ring
#print axioms measured_covariance
#print axioms capacity_log
end AdS5CFT4.Moduli.RenyiRebuilt
