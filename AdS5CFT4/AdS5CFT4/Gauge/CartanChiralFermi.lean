import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
/-! The actual finite-temperature particle-minus-antiparticle
occupation integral on a chiral massless longitudinal Landau level.
For arbitrary signed chemical potential ν and T>0,
∫₀∞ (n_F(p−ν)−n_F(p+ν)) dp=ν, not a zero-temperature approximation.
Each integral is genuinely convergent and evaluated by the original
primitive. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanChiral
open Real Filter Set MeasureTheory
open scoped Topology
def fermiOcc (T ν p:ℝ):ℝ:=1/(1+exp ((p-ν)/T))
def fermiPrimitive (T ν p:ℝ):ℝ:= -T*log (1+exp ((ν-p)/T))
theorem fermi_pos (T ν p:ℝ):0<fermiOcc T ν p:=by unfold fermiOcc;positivity
theorem fermi_primitive_jet {T:ℝ} (h:0<T) (ν p:ℝ):
    HasDerivAt (fermiPrimitive T ν) (fermiOcc T ν p) p:=by
  have A:HasDerivAt (fun s:ℝ=>(ν-s)/T) (-1/T) p:=((hasDerivAt_id' p).const_sub ν).div_const T
  have B:0<1+exp ((ν-p)/T):=by positivity
  apply ((((A.exp.const_add 1).log B.ne').const_mul (-T))).congr_deriv
  unfold fermiOcc
  have E:exp ((p-ν)/T)=(exp ((ν-p)/T))⁻¹:=by rw [show (p-ν)/T= -((ν-p)/T) by ring,exp_neg]
  rw [E]
  field_simp [h.ne',exp_ne_zero,(exp_pos ((ν-p)/T)).ne',
    (show 0<1+(exp ((ν-p)/T))⁻¹ by positivity).ne',B.ne'] <;>ring
theorem fermi_primitive_limit {T:ℝ} (h:0<T) (ν:ℝ):
    Tendsto (fermiPrimitive T ν) atTop (𝓝 0):=by
  have A:Tendsto (fun s:ℝ=>ν-s) atTop atBot:=by
    apply tendsto_atBot.mpr
    intro b;filter_upwards [eventually_ge_atTop (ν-b)] with s hs
    linarith
  have B:Tendsto (fun s:ℝ=>(ν-s)/T) atTop atBot:=A.atBot_div_const h
  have C:=Real.tendsto_exp_atBot.comp B
  have E:Tendsto (fun s:ℝ=>1+exp ((ν-s)/T)) atTop (𝓝 (1:ℝ)):=by simpa using C.const_add 1
  change Tendsto (fun p:ℝ=>-T*log (1+exp ((ν-p)/T))) atTop (𝓝 0)
  simpa using (E.log one_ne_zero).const_mul (-T)
theorem fermi_integrable {T:ℝ} (h:0<T) (ν:ℝ):
    IntegrableOn (fermiOcc T ν) (Ioi 0):=
  integrableOn_Ioi_deriv_of_nonneg' (fun p _=>fermi_primitive_jet h ν p)
    (fun p _=>(fermi_pos T ν p).le) (fermi_primitive_limit h ν)
theorem fermi_integral_shift {T:ℝ} (h:0<T) (ν:ℝ):
    (∫p:ℝ in Ioi 0,fermiOcc T ν p)=T*log (1+exp (ν/T)):=by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun p _=>fermi_primitive_jet h ν p)
    (fun p _=>(fermi_pos T ν p).le) (fermi_primitive_limit h ν)]
  unfold fermiPrimitive
  simp
theorem log_pair (x:ℝ):log (1+exp x)-log (1+exp (-x))=x:=by
  have P:0<1+exp (-x):=by positivity
  have A:exp x*(1+exp (-x))=1+exp x:=by
    rw [exp_neg];field_simp [exp_ne_zero];ring
  rw [←A,log_mul (exp_pos x).ne' P.ne',log_exp];ring
theorem actual_thermal_charge_integral {T:ℝ} (h:0<T) (ν:ℝ):
    (∫p:ℝ in Ioi 0,(fermiOcc T ν p-fermiOcc T (-ν) p))=ν:=by
  rw [integral_sub (fermi_integrable h ν) (fermi_integrable h (-ν)),
    fermi_integral_shift h ν,fermi_integral_shift h (-ν),show -ν/T= -(ν/T) by ring,←mul_sub,log_pair]
  field_simp [h.ne']
#print axioms fermi_integrable
#print axioms actual_thermal_charge_integral
end AdS5CFT4.Gauge.CartanChiral
