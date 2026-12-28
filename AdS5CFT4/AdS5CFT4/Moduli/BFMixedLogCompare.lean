import AdS5CFT4.Moduli.BFMixedKernel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! Uniform small-p comparison of the actual K₀ integral with the
exponential integral. It also controls the true logarithmic radial
flux p K₁(p), without differentiating an asymptotic remainder. -/
noncomputable section
namespace AdS5CFT4.Moduli.BFMixed
open Real MeasureTheory Set Filter
open scoped Topology

def simpleKernel(p t:ℝ):ℝ:=exp (-(p/2)*exp t)
def A(p:ℝ):ℝ:=∫t in Ioi (0:ℝ),simpleKernel p t

theorem simple_int {p:ℝ}(pp:0<p):IntegrableOn (simpleKernel p) (Ioi (0:ℝ)):=by
  apply (moment_integrable 0 (half_pos pp)).mono' (by unfold simpleKernel;fun_prop)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  change |exp (-(p/2)*exp t)|≤moment 0 (p/2) t
  rw [abs_of_pos (exp_pos _)]
  unfold moment
  simp only [pow_zero,one_mul]
  apply exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left (cosh_bounds ht.le).2 (half_pos pp).le]

theorem pointwise_log_error {p:ℝ}(pp:0<p)(t:ℝ):
    0≤simpleKernel p t-moment 0 p t∧simpleKernel p t-moment 0 p t≤p/2*exp (-t):=by
  let b:=p/2*exp (-t)
  have bn:0≤b:=by dsimp [b];positivity
  have e:moment 0 p t=simpleKernel p t*exp (-b):=by
    unfold moment simpleKernel b
    simp only [pow_zero,one_mul,←exp_add]
    rw [cosh_eq];congr 1;ring
  have h:0≤1-exp (-b):=sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr bn))
  have h1:1-exp (-b)≤b:=by linarith [Real.add_one_le_exp (-b)]
  have s:0≤simpleKernel p t:=exp_nonneg _
  have s1:simpleKernel p t≤1:=exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos pp).le) (exp_nonneg _))
  rw [e,show simpleKernel p t-simpleKernel p t*exp (-b)=simpleKernel p t*(1-exp (-b)) by ring]
  refine ⟨mul_nonneg s h,?_⟩
  exact (mul_le_mul_of_nonneg_right s1 h).trans (by simpa [b] using h1)

theorem actual_log_error {p:ℝ}(pp:0<p):0≤A p-K0 p∧A p-K0 p≤p/2:=by
  have d:IntegrableOn (fun t=>simpleKernel p t-moment 0 p t) (Ioi (0:ℝ)):=(simple_int pp).sub (moment_integrable 0 pp)
  have e:IntegrableOn (fun t:ℝ=>p/2*exp (-t)) (Ioi 0):=(integrableOn_exp_neg_Ioi 0).const_mul _
  unfold A K0 Kmoment
  rw [←integral_sub (simple_int pp) (moment_integrable 0 pp)]
  refine ⟨integral_nonneg (fun t=>(pointwise_log_error pp t).1),?_⟩
  calc _≤∫t in Ioi (0:ℝ),p/2*exp (-t):=setIntegral_mono_on d e measurableSet_Ioi (fun t _=>(pointwise_log_error pp t).2)
    _=_:=by rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]

theorem log_error_vanishes:Tendsto (fun p=>A p-K0 p) (𝓝[>] 0) (𝓝 0):=by
  apply squeeze_zero' (f:=fun p=>A p-K0 p) (g:=fun p=>p/2)
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact (actual_log_error hp).1
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact (actual_log_error hp).2
  · simpa using ((show Tendsto (fun p:ℝ=>p) (𝓝 0) (𝓝 0) from tendsto_id).div_const (2:ℝ)).mono_left nhdsWithin_le_nhds

def simpleFlux(p t:ℝ):ℝ:=(p/2*exp t)*simpleKernel p t

theorem simpleFlux_int {p:ℝ}(pp:0<p):IntegrableOn (simpleFlux p) (Ioi (0:ℝ)):=by
  apply ((moment_integrable 1 (half_pos pp)).const_mul p).mono' (by unfold simpleFlux simpleKernel;fun_prop)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  have b:=cosh_bounds ht.le
  have c:0≤p/2*exp t:=by positivity
  unfold simpleFlux simpleKernel moment
  rw [Real.norm_of_nonneg (mul_nonneg c (exp_nonneg _))]
  simp only [pow_one]
  have h1:p/2*exp t≤p*cosh t:=by nlinarith only [mul_le_mul_of_nonneg_left b.1 pp.le]
  have h2:exp (-(p/2)*exp t)≤exp (-(p/2)*cosh t):=by
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left b.2 (half_pos pp).le]
  exact (mul_le_mul h1 h2 (exp_nonneg _) (by positivity [cosh_pos t])).trans_eq (by ring)

theorem simple_flux_integral {p:ℝ}(pp:0<p):
    (∫t in Ioi (0:ℝ),simpleFlux p t)=exp (-p/2):=by
  have h:=integral_comp_exp_Ioi (fun u:ℝ=>p/2*exp (-(p/2)*u)) 0
  calc
    (∫t in Ioi (0:ℝ),simpleFlux p t)=(∫t in Ioi (0:ℝ),exp t*(p/2*exp (-(p/2)*exp t))):=by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _;unfold simpleFlux simpleKernel;ring
    _=_:=by
      rw [show (∫t in Ioi (0:ℝ),exp t*(p/2*exp (-(p/2)*exp t)))=∫u in Ioi (1:ℝ),p/2*exp (-(p/2)*u) by simpa [smul_eq_mul] using h,
        integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos (half_pos pp))]
      field_simp [pp.ne']
      <;>ring

theorem pointwise_flux_error {p:ℝ}(pp:0<p)(t:ℝ):
    |p*moment 1 p t-simpleFlux p t|≤p*exp (-t):=by
  let a:=p/2*exp t
  let b:=p/2*exp (-t)
  have an:0≤a:=by dsimp [a];positivity
  have bn:0≤b:=by dsimp [b];positivity
  have e:p*moment 1 p t-simpleFlux p t=
      a*exp (-a)*(exp (-b)-1)+b*exp (-(a+b)):=by
    have c:p*cosh t=a+b:=by unfold a b;rw [cosh_eq];ring
    have d: -p*cosh t= -a+-b:=by linarith
    unfold moment simpleFlux simpleKernel
    simp only [pow_one]
    rw [←mul_assoc,c,d,show -(a+b)=-a+-b by ring,exp_add]
    rw [show -(p/2)*exp t= -a by unfold a;ring]
    change (a+b)*(exp (-a)*exp (-b))-a*exp (-a)=_
    ring
  have ea:0≤a*exp (-a):=by positivity
  have ea1:a*exp (-a)≤1:=by
    rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith [Real.add_one_le_exp a]
  have eb:|exp (-b)-1|≤b:=by
    rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr bn)))]
    linarith [Real.add_one_le_exp (-b)]
  have ep:exp (-(a+b))≤1:=exp_le_one_iff.mpr (by linarith)
  rw [e]
  calc _≤|a*exp (-a)*(exp (-b)-1)|+|b*exp (-(a+b))|:=abs_add_le _ _
    _=a*exp (-a)*|exp (-b)-1|+b*exp (-(a+b)):=by simp only [abs_mul,abs_of_nonneg an,abs_of_nonneg bn,abs_of_pos (exp_pos _)]
    _≤b+b:=add_le_add (by simpa using mul_le_mul ea1 eb (abs_nonneg _) zero_le_one) (by simpa using mul_le_mul_of_nonneg_left ep bn)
    _=_:=by dsimp [b];ring

theorem actual_flux_error {p:ℝ}(pp:0<p):|p*Kmoment 1 p-exp (-p/2)|≤p:=by
  have a:IntegrableOn (fun t=>p*moment 1 p t) (Ioi (0:ℝ)):=(moment_integrable 1 pp).const_mul p
  have b:=simpleFlux_int pp
  have e:IntegrableOn (fun t:ℝ=>p*exp (-t)) (Ioi 0):=(integrableOn_exp_neg_Ioi 0).const_mul _
  rw [←simple_flux_integral pp,Kmoment,←integral_const_mul,←integral_sub a b]
  calc _≤∫t in Ioi (0:ℝ),|p*moment 1 p t-simpleFlux p t|:=by simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=volume.restrict (Ioi (0:ℝ))) (fun t:ℝ=>p*moment 1 p t-simpleFlux p t))
    _≤∫t in Ioi (0:ℝ),p*exp (-t):=setIntegral_mono_on (a.sub b).abs e measurableSet_Ioi (fun t _=>pointwise_flux_error pp t)
    _=_:=by rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]

theorem actual_flux_limit:Tendsto (fun p=>p*Kmoment 1 p) (𝓝[>] 0) (𝓝 1):=by
  have e:Tendsto (fun p:ℝ=>exp (-p/2)) (𝓝[>] 0) (𝓝 1):=by
    have c:Continuous (fun p:ℝ=>exp (-p/2)):=by fun_prop
    simpa using (c.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have d:Tendsto (fun p=>p*Kmoment 1 p-exp (-p/2)) (𝓝[>] 0) (𝓝 0):=by
    apply squeeze_zero_norm' _ (show Tendsto (fun p:ℝ=>p) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact actual_flux_error hp
  have h:=d.add e
  simpa using h
#print axioms actual_log_error
#print axioms actual_flux_error
#print axioms actual_flux_limit
end AdS5CFT4.Moduli.BFMixed
