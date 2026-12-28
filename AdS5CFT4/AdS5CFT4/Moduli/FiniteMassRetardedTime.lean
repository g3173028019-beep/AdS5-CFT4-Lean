import AdS5CFT4.Moduli.FiniteMassRetardedMemory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Time-domain retarded force for a bounded continuous endpoint
acceleration. The causal memory is a genuine past integral
with a true differentiated upper endpoint. -/
noncomputable section
namespace AdS5CFT4.Moduli.FiniteMassResponse
open Real Set Filter MeasureTheory
open scoped Interval Topology

def weighted(zm:ℝ)(a:ℝ→ℝ)(s:ℝ):ℝ:=Real.exp (s/zm)*a s
def past(zm:ℝ)(a:ℝ→ℝ)(t:ℝ):ℝ:=∫s in Iic t,weighted zm a s
def forceMemory(m zm:ℝ)(a:ℝ→ℝ)(t:ℝ):ℝ:=m/zm*Real.exp (-t/zm)*past zm a t

theorem weighted_continuous(zm:ℝ)(a:ℝ→ℝ)(ac:Continuous a):Continuous (weighted zm a):=by
  unfold weighted;fun_prop

theorem weighted_L1 {zm A:ℝ}(zp:0<zm)(a:ℝ→ℝ)(ac:Continuous a)
    (bound:∀s,|a s|≤A)(t:ℝ):IntegrableOn (weighted zm a) (Iic t):=by
  have L:IntegrableOn (fun s:ℝ=>A*Real.exp (s/zm)) (Iic t):=by
    have H:=integrableOn_exp_mul_Iic (a:=1/zm) (by positivity) t
    change Integrable (fun s:ℝ=>A*Real.exp (s/zm)) (volume.restrict (Iic t))
    simpa only [one_div,mul_comm (zm⁻¹),←div_eq_mul_inv] using H.const_mul A
  apply L.mono' (weighted_continuous zm a ac).aestronglyMeasurable
  filter_upwards with s
  unfold weighted
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),mul_comm A]
  exact mul_le_mul_of_nonneg_left (bound s) (exp_pos _).le

theorem actual_past_jet {zm A:ℝ}(zp:0<zm)(a:ℝ→ℝ)(ac:Continuous a)
    (bound:∀s,|a s|≤A)(t:ℝ):
    HasDerivAt (past zm a) (weighted zm a t) t:=by
  have I:∀u,IntegrableOn (weighted zm a) (Iic u):=weighted_L1 zp a ac bound
  have C:=weighted_continuous zm a ac
  have E:past zm a=fun u=>past zm a t+∫s in t..u,weighted zm a s:=by
    funext u
    rw [←intervalIntegral.integral_Iic_sub_Iic (I t) (I u)]
    unfold past
    ring
  rw [E]
  exact (intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable t t)
    C.stronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt).const_add _

theorem actual_force_memory_jet {zm A:ℝ}(zp:0<zm)(m:ℝ)(a:ℝ→ℝ)(ac:Continuous a)
    (bound:∀s,|a s|≤A)(t:ℝ):
    HasDerivAt (forceMemory m zm a) ((m*a t-forceMemory m zm a t)/zm) t:=by
  have E:=(((hasDerivAt_id' t).neg.div_const zm).exp).const_mul (m/zm)
  have H:=E.mul (actual_past_jet zp a ac bound t)
  apply H.congr_deriv
  unfold weighted forceMemory
  simp only [Pi.neg_apply]
  calc
    _=m/zm*(-1/zm)*Real.exp (-t/zm)*past zm a t+(m/zm)*(Real.exp (-t/zm)*Real.exp (t/zm))*a t:=by ring
    _=_:=by rw [show Real.exp (-t/zm)*Real.exp (t/zm)=1 by rw [←Real.exp_add];simp;ring];field_simp [zp.ne'];ring

theorem actual_memory_equation {zm A:ℝ}(zp:0<zm)(m:ℝ)(a:ℝ→ℝ)(ac:Continuous a)
    (bound:∀s,|a s|≤A)(t:ℝ):
    forceMemory m zm a t+zm*deriv (forceMemory m zm a) t=m*a t:=by
  rw [(actual_force_memory_jet zp m a ac bound t).deriv]
  field_simp [zp.ne']
  ring

theorem causal_past_agreement(zm m t:ℝ)(a b:ℝ→ℝ)(h:∀s≤t,a s=b s):
    forceMemory m zm a t=forceMemory m zm b t:=by
  unfold forceMemory past weighted
  congr 1
  apply setIntegral_congr_fun measurableSet_Iic
  intro s hs
  change Real.exp (s/zm)*a s=Real.exp (s/zm)*b s
  rw [h s hs]

theorem no_free_acceleration {zm m A:ℝ}(zp:0<zm)(mp:0<m)(a:ℝ→ℝ)(ac:Continuous a)
    (bound:∀s,|a s|≤A)(h:∀t,forceMemory m zm a t=0):
    ∀t,a t=0:=by
  have H:forceMemory m zm a=fun _=>0:=funext h
  intro t
  have E:=actual_memory_equation zp m a ac bound t
  rw [H,deriv_const] at E
  simp at E
  exact E.resolve_left mp.ne'

#print axioms weighted_L1
#print axioms actual_past_jet
#print axioms actual_memory_equation
#print axioms causal_past_agreement
#print axioms no_free_acceleration
end AdS5CFT4.Moduli.FiniteMassResponse
