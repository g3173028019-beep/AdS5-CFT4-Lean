import AdS5CFT4.SUSY.BackToBackAzimuth
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Logarithmic scaling of the actual recoil radiator
The exact azimuthal real–virtual weight 1−J₀ is kept. The elementary
veto radiator has the same leading double logarithm but is not used in
the proof. A genuine dominated-convergence argument controls the region
below and above the impact scale, without exchanging the full event
shape with its endpoint expansion. -/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.RecoilAzimuth
@[fun_prop] theorem j_cont:Continuous J:=by
  rw [continuous_iff_continuousAt];intro s
  have K:Integrable (fun _ :ℝ↦(1:ℝ)) (volume.restrict (Ioc (0:ℝ) π)):=integrableOn_const (by simp [lt_top_iff_ne_top])
  have H:=tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioc (0:ℝ) π)) (F:=fun t x:ℝ↦cos (t*cos x)) (f:=fun x↦cos (s*cos x))
    (fun _↦(1:ℝ)) (Eventually.of_forall (fun t↦((by fun_prop:Continuous (fun x:ℝ↦cos (t*cos x)))).aestronglyMeasurable))
    (Eventually.of_forall (fun t↦ae_of_all _ (fun x↦by exact abs_cos_le_one _))) K
    (ae_of_all _ (fun x↦(by fun_prop:Continuous (fun t:ℝ↦cos (t*cos x))).continuousAt.tendsto))
  have L:=H.const_mul (1/π)
  change Tendsto (fun t:ℝ↦1/π*∫x in (0:ℝ)..π,cos (t*cos x)) (𝓝 s) (𝓝 (J s))
  simpa only [J,intervalIntegral.integral_of_le pi_pos.le] using L

def weight(B u:ℝ):ℝ:=u*(1-J (exp (B*(1-u))))
def env(u:ℝ):ℝ:=2*exp 2*exp (-u)
def limiting(u:ℝ):ℝ:=(Ioo (0:ℝ) 1).indicator id u
theorem weight_bound {B u:ℝ}(Hb:1≤B)(Hu:0<u):‖weight B u‖≤env u:=by
  have A:=bounds (exp (B*(1-u)))
  rw [Real.norm_eq_abs,weight,abs_of_nonneg (mul_nonneg Hu.le A.1)]
  by_cases H:u≤1
  · have E:1≤exp (2-u):=Real.one_le_exp (by linarith)
    have F:2*exp 2*exp (-u)=2*exp (2-u):=by rw [mul_assoc,←exp_add,sub_eq_add_neg]
    rw [env,F];nlinarith [mul_le_mul_of_nonneg_left A.2.1 Hu.le]
  · have h:1<u:=lt_of_not_ge H
    have P:0≤exp (1-u):=(exp_pos _).le
    have Q:exp (B*(1-u))≤exp (1-u):=exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr Hb) (sub_nonneg.mpr h.le)])
    have M:1-J (exp (B*(1-u)))≤exp (1-u)^2/2:=A.2.2.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le Q 2) (by norm_num))
    have E:u≤exp u:=by linarith [Real.add_one_le_exp u]
    calc _≤u*(exp (1-u)^2/2):=mul_le_mul_of_nonneg_left M Hu.le
         _≤exp u*(exp (1-u)^2/2):=mul_le_mul_of_nonneg_right E (by positivity)
         _≤env u:=by
           rw [show exp (1-u)^2=exp (2-2*u) by rw [pow_two,←exp_add];congr 1;ring,show exp u*(exp (2-2*u)/2)=exp (2-u)/2 by rw [←mul_div_assoc,←exp_add];congr 2 <;>ring,env,mul_assoc,←exp_add,←sub_eq_add_neg]
           linarith [exp_pos (2-u)]
theorem point {u:ℝ}(h:0<u)(n:u≠1):Tendsto (fun B↦weight B u) atTop (𝓝 (limiting u)):=by
  have K:Tendsto (fun _:ℝ↦(1:ℝ)) atTop (𝓝 1):=tendsto_const_nhds
  by_cases U:u<1
  · have T:Tendsto (fun B:ℝ↦B*(1-u)) atTop atTop:=by simpa [mul_comm] using tendsto_id.const_mul_atTop (sub_pos.mpr U)
    have H:=decay.comp (tendsto_exp_atTop.comp T)
    have V:limiting u=u:=by simp [limiting,h,U,id]
    simpa only [V,weight,mul_one,sub_zero,Function.comp_apply] using (K.sub H).const_mul u
  · have H:1-u<0:=sub_neg.mpr (lt_of_le_of_ne (le_of_not_gt U) (Ne.symm n))
    have T:Tendsto (fun B:ℝ↦B*(1-u)) atTop atBot:=by simpa [mul_comm] using tendsto_id.const_mul_atTop_of_neg H
    have L:=j_cont.continuousAt.tendsto.comp (tendsto_exp_atBot.comp T)
    have V:limiting u=0:=by simp [limiting,U]
    simpa only [V,weight,zero,sub_self,mul_zero,Function.comp_apply] using (K.sub L).const_mul u

theorem normalized:Tendsto (fun B↦∫u in Ioi (0:ℝ),weight B u) atTop (𝓝 (1/2)):=by
  have E:Integrable env (volume.restrict (Ioi (0:ℝ))):=(integrableOn_exp_neg_Ioi 0).const_mul _
  have H:=tendsto_integral_filter_of_dominated_convergence
    (μ:=volume.restrict (Ioi (0:ℝ))) (F:=weight) (f:=limiting) env
    (Eventually.of_forall (fun B↦((by unfold weight;fun_prop (disch:=exact j_cont):Continuous (weight B))).aestronglyMeasurable))
    ((eventually_ge_atTop (1:ℝ)).mono (fun B hB↦by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu;exact weight_bound hB hu))
    E (by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi,(ae_restrict_of_ae (volume.ae_ne (1:ℝ)))] with u hu hn;exact point hu hn)
  have R:(∫u in Ioi (0:ℝ),limiting u)=(1/2:ℝ):=by
    unfold limiting;rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,show Ioo (0:ℝ) 1∩Ioi 0=Ioo 0 1 by ext u;simp;tauto]
    rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    rw [show id=(fun u:ℝ↦u^1) by ext u;simp,integral_pow];norm_num
  rwa [R] at H
def radiator(a B:ℝ):ℝ:=4*a*∫l in Ioi (0:ℝ),l*(1-J (exp (B-l)))
theorem rescale(a:ℝ){B:ℝ}(h:0<B):radiator a B/B^2=4*a*(∫u in Ioi (0:ℝ),weight B u):=by
  unfold radiator
  have T:=integral_comp_mul_left_Ioi' (fun l:ℝ↦l*(1-J (exp (B-l)))) 0 h
  rw [mul_zero] at T;rw [←T]
  have F: (fun l:ℝ↦B*l*(1-J (exp (B-B*l))))=fun l↦B*weight B l:=by ext l;rw [weight,show B-B*l=B*(1-l) by ring];ring
  simp only [mul_zero,smul_eq_mul] at *;rw [F,integral_const_mul];field_simp [h.ne'] <;>ring
theorem double_log(a:ℝ):Tendsto (fun B:ℝ↦radiator a B/B^2) atTop (𝓝 (2*a)):=by
  have H:=normalized.const_mul (4*a)
  have G:4*a*(1/2:ℝ)=2*a:=by ring
  rw [G] at H
  apply H.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with B h;exact (rescale a h).symm
#print axioms j_cont
#print axioms double_log
end AdS5CFT4.SUSY.RecoilAzimuth
