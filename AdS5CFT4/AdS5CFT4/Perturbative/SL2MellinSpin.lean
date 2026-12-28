import AdS5CFT4.Perturbative.SL2LightRay
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # The first twist-two spin pole directly from the 4d light-ray operator

Use an actual even-signature nonlocal real-spin wave |x−y|^S. Every local
even derivative operator is recovered at S=2m, while S=−1+ω with
0<ω<1 lies in the convergent Mellin strip of the very same affine kernel.
This is a family of light-ray waves, not an assumption of uniqueness of
arbitrary continuations of samples at integer spin. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.Mellin
open Real Set Filter MeasureTheory
open scoped Topology
set_option linter.unusedSimpArgs false

def evenRay (s x y:ℝ):=|x-y|^s
def integrand (s x:ℝ):=(1-x^s)/(1-x)
def H (s:ℝ):=∫x in (0:ℝ)..1,integrand s x
theorem local_even (m:ℕ):evenRay (2*(m:ℝ))=primary (2*m):=by
  funext x y;unfold evenRay primary
  rw [show 2*(m:ℝ)=((2*m:ℕ):ℝ) by push_cast;ring,rpow_natCast,←abs_pow]
  exact abs_of_nonneg (Even.pow_nonneg (by exact even_two_mul m) _)

theorem action (s x y:ℝ):periodicKernel (evenRay s) x y=4*H s*evenRay s x y:=by
  unfold periodicKernel;rw [flipped_kernel (evenRay s) x y];unfold lineKernel
  have step:(∫a in (0:ℝ)..1,(2*evenRay s x y-evenRay s ((1-a)*x+a*y) y-evenRay s x ((1-a)*y+a*x))/a)=
      (2*evenRay s x y)*(∫a in (0:ℝ)..1,integrand s (1-a)):=by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro a ha;have P:0<1-a:=sub_pos.mpr ha.2;have Q:0<a:=ha.1
    unfold integrand evenRay;dsimp only
    rw [show (1-a)*x+a*y-y=(1-a)*(x-y) by ring,show x-((1-a)*y+a*x)=(1-a)*(x-y) by ring,abs_mul,abs_of_pos P,mul_rpow P.le (abs_nonneg _),sub_sub_cancel]
    ring
  rw [step,intervalIntegral.integral_comp_sub_left (integrand s) 1];simp only [sub_self,sub_zero];unfold H;ring

theorem local_value (m:ℕ):H (2*(m:ℝ))=(harmonic (2*m):ℝ):=by
  have A:=action (2*m) 1 0
  rw [local_even,twist_two] at A;simp only [primary,sub_zero,one_pow,mul_one] at A;linarith

theorem unit_bound {w x:ℝ} (W:0<w) (S:w<1) (X:x∈Ioo (0:ℝ) 1):
    0≤ integrand w x ∧ integrand w x≤1:=by
  have P:=rpow_le_one X.1.le X.2.le W.le
  have Q:=rpow_le_rpow_of_exponent_ge X.1 X.2.le S.le;rw [rpow_one] at Q
  unfold integrand;refine ⟨div_nonneg (by linarith) (sub_nonneg.mpr X.2.le),?_⟩
  exact (div_le_one (sub_pos.mpr X.2)).mpr (by linarith)

theorem pos_integrable {w:ℝ} (W:0<w) (S:w<1):IntervalIntegrable (integrand w) volume 0 1:=by
  have I:IntegrableOn (fun _:ℝ=> (1:ℝ)) (Ioo 0 1):=integrableOn_const (by finiteness)
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  apply I.mono' (show Measurable (integrand w) by unfold integrand;fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r h
  rw [Real.norm_of_nonneg (unit_bound W S h).1];exact (unit_bound W S h).2

theorem step_identity {w x:ℝ} (X:x∈Ioo (0:ℝ) 1):
    integrand (w-1) x=integrand w x-x^(w-1):=by
  have Q:x^w=x^(w-1)*x:=by rw [←rpow_add_one X.1.ne',sub_add_cancel]
  unfold integrand;rw [Q];field_simp [(sub_pos.mpr X.2).ne'];ring

theorem spin_step {w:ℝ} (W:0<w) (S:w<1):
    IntervalIntegrable (integrand (w-1)) volume 0 1 ∧ H (w-1)=H w-1/w ∧ 0≤H w ∧ H w≤1:=by
  have I:=pos_integrable W S
  have P:IntervalIntegrable (fun x:ℝ=>x^(w-1)) volume 0 1:=intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have E:EqOn (integrand (w-1)) (fun x=>integrand w x-x^(w-1)) (Ioo (0:ℝ) 1):=fun _ h=>step_identity h
  have J:IntervalIntegrable (integrand (w-1)) volume 0 1:=by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (I.sub P)).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x h;exact (E h).symm
  have mass:(∫x in (0:ℝ)..1,x^(w-1))=1/w:=by rw [integral_rpow (Or.inl (by linarith)),sub_add_cancel,zero_rpow W.ne',one_rpow,sub_zero]
  refine ⟨J,?_,?_,?_⟩
  · unfold H;rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one E,intervalIntegral.integral_sub I P,mass]
  · unfold H;rw [intervalIntegral.integral_of_le zero_le_one,setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    apply setIntegral_nonneg measurableSet_Ioo;intro x hx;exact (unit_bound W S hx).1
  · unfold H;rw [intervalIntegral.integral_of_le zero_le_one,setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    have J1:IntegrableOn (integrand w) (Ioo (0:ℝ) 1):=(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp I
    have J2:IntegrableOn (fun _:ℝ=>(1:ℝ)) (Ioo (0:ℝ) 1):=integrableOn_const (by finiteness)
    have N:(∫x in Ioo (0:ℝ) 1,integrand w x)≤∫_ in Ioo (0:ℝ) 1,(1:ℝ):=
      setIntegral_mono_on J1 J2 measurableSet_Ioo (fun x hx=>(unit_bound W S hx).2)
    simpa using N

def continued (lam s:ℝ):=lam/(2*π^2)*H s

theorem light_ray_pole (lam:ℝ):
    Tendsto (fun w=>w*continued lam (w-1)) (𝓝[>] 0) (𝓝 (-(lam/(2*π^2)))):=by
  have W:∀ᶠ w in 𝓝[>] (0:ℝ),0<w ∧ w<1:=by
    filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with w p q;exact ⟨p,q⟩
  have L:Tendsto (fun w=>w*H w) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply squeeze_zero' _ _ (tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [W] with w h;exact mul_nonneg h.1.le (spin_step h.1 h.2).2.2.1
    · filter_upwards [W] with w h;simpa using mul_le_mul_of_nonneg_left (spin_step h.1 h.2).2.2.2 h.1.le
  have A:=((L.sub_const 1).const_mul (lam/(2*π^2)));norm_num only [zero_sub,mul_neg,mul_one] at A
  apply A.congr';filter_upwards [W] with w h;unfold continued;rw [(spin_step h.1 h.2).2.1];field_simp [h.1.ne',pi_ne_zero] <;>ring

end AdS5CFT4.Perturbative.SL2.Mellin
#print axioms AdS5CFT4.Perturbative.SL2.Mellin.action
#print axioms AdS5CFT4.Perturbative.SL2.Mellin.light_ray_pole
