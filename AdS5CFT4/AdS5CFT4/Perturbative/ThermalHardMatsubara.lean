import AdS5CFT4.Localization.LatitudeMatsubara
import AdS5CFT4.Moduli.WeakThermalMoments

/-! The genuine thermal tadpole for two-loop massless SYM.
The paired sums run over all positive/negative bosonic
frequencies 2πT n and antiperiodic frequencies 2πT(n+1/2).
Reuse the already checked complex cotangent partial fractions,
but restore physical momentum and temperature before subtracting
the zero-temperature part 1/(2p). No thermal sign is postulated. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalHard
open Real Set MeasureTheory Filter
open scoped Topology
open AdS5CFT4.Localization.LatitudeMatsubara

def freq(T:ℝ):ℝ:=2*π*T
def positiveMode(T p s:ℝ)(n:ℕ):ℝ:=
  T/(p^2+(freq T*((n:ℝ)+s))^2)
def bosonProp(T p:ℝ):ℝ:=T/p^2+2*(∑'n:ℕ,positiveMode T p 1 n)
def fermionProp(T p:ℝ):ℝ:=2*(∑'n:ℕ,positiveMode T p (1/2) n)
def vacuumProp(p:ℝ):ℝ:=1/(2*p)

theorem positive_rescale {T p:ℝ}(HT:0<T)(s:ℝ)(n:ℕ):
    positiveMode T p s n=(T/(freq T)^2)*mode s (p/freq T) n:=by
  unfold positiveMode mode
  have H:0<freq T:=by unfold freq;positivity
  rw [show p^2+(freq T*((n:ℝ)+s))^2=(freq T)^2*((p/freq T)^2+((n:ℝ)+s)^2) by
    field_simp [H.ne'] <;>ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem both_propagators {T p:ℝ}(HT:0<T)(HP:0<p):
    (Summable (positiveMode T p 1) ∧ Summable (positiveMode T p (1/2))) ∧
    bosonProp T p=coth (p/(2*T))/(2*p) ∧
    fermionProp T p=tanh (p/(2*T))/(2*p):=by
  have H:0<freq T:=by unfold freq;positivity
  have x:0<p/freq T:=div_pos HP H
  have B:HasSum (positiveMode T p 1) ((T/(freq T)^2)*((π*coth (π*(p/freq T))-1/(p/freq T))/(2*(p/freq T)))):=by
    have S:=(boson x).mul_left (T/(freq T)^2)
    have E:positiveMode T p 1=fun n=>T/(freq T)^2*mode 1 (p/freq T) n:=funext (positive_rescale HT 1)
    rw [E];exact S
  have F:HasSum (positiveMode T p (1/2)) ((T/(freq T)^2)*(π*tanh (π*(p/freq T))/(2*(p/freq T)))):=by
    have S:=(fermion x).mul_left (T/(freq T)^2)
    have E:positiveMode T p (1/2)=fun n=>T/(freq T)^2*mode (1/2) (p/freq T) n:=funext (positive_rescale HT (1/2))
    rw [E];exact S
  have E:π*(p/freq T)=p/(2*T):=by unfold freq;field_simp [pi_ne_zero,HT.ne']
  refine ⟨⟨B.summable,F.summable⟩,?_,?_⟩
  · unfold bosonProp
    rw [B.tsum_eq,E]
    unfold freq
    field_simp [HT.ne',HP.ne',pi_ne_zero] <;>ring
  · unfold fermionProp
    rw [F.tsum_eq,E]
    unfold freq
    field_simp [HT.ne',HP.ne',pi_ne_zero] <;>ring

theorem coth_thermal {z:ℝ}(Z:0<z):
    coth z=1+2/(exp (2*z)-1):=by
  rw [coth_eq_cosh_div_sinh,Real.cosh_eq,Real.sinh_eq,exp_neg]
  have E:1<exp z:=one_lt_exp_iff.mpr Z
  rw [show exp (2*z)=exp z^2 by rw [two_mul,exp_add,pow_two]]
  field_simp [show exp z≠0 from (exp_pos _).ne',show exp z-(exp z)⁻¹≠0 by
    have H:(exp z)⁻¹<1:=inv_lt_one_of_one_lt₀ E;linarith,
    show exp z^2-1≠0 by nlinarith]
  <;>ring

theorem tanh_thermal {z:ℝ}(Z:0<z):
    tanh z=1-2/(exp (2*z)+1):=by
  rw [tanh_eq_sinh_div_cosh,Real.cosh_eq,Real.sinh_eq,exp_neg]
  have E:0<exp z:=exp_pos _
  rw [show exp (2*z)=exp z^2 by rw [two_mul,exp_add,pow_two]]
  field_simp [E.ne',show exp z+(exp z)⁻¹≠0 by positivity,show exp z^2+1≠0 by positivity]
  <;>ring

theorem vacuum_subtracted {T p:ℝ}(HT:0<T)(HP:0<p):
    bosonProp T p-vacuumProp p=1/(p*(exp (p/T)-1)) ∧
    fermionProp T p-vacuumProp p= -1/(p*(exp (p/T)+1)):=by
  have J:=both_propagators HT HP
  have E:2*(p/(2*T))=p/T:=by ring
  have W:1<exp (p/T):=one_lt_exp_iff.mpr (div_pos HP HT)
  unfold vacuumProp
  rw [J.2.1,J.2.2,coth_thermal (by positivity),tanh_thermal (by positivity),E]
  constructor <;>field_simp [HP.ne',show exp (p/T)-1≠0 by linarith,
    show exp (p/T)+1≠0 by linarith] <;>ring

theorem actual_vacuum_limit {p:ℝ}(P:0<p):
    Tendsto (fun R:ℝ=>(1/(2*π))*(∫q in (-R)..R,1/(p^2+q^2))) atTop (𝓝 (vacuumProp p)):=by
  have D:Tendsto (fun R:ℝ=>R/p) atTop atTop:=tendsto_id.atTop_div_const P
  have A: Tendsto (fun R:ℝ=>arctan (R/p)) atTop (𝓝 (π/2)):=
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp D
  have E: Tendsto (fun R:ℝ=>arctan (-R/p)) atTop (𝓝 (-(π/2))):=by
    convert A.neg using 1
    funext R;rw [neg_div,arctan_neg]
  have H:=((A.sub E).const_mul p⁻¹).const_mul (1/(2*π))
  have I(R:ℝ):(∫q in (-R)..R,1/(p^2+q^2))=
      p⁻¹*(arctan (R/p)-arctan (-R/p)):=by
    simp only [one_div,integral_inv_sq_add_sq P.ne']
  unfold vacuumProp
  convert H using 1
  · funext R;rw [I]
  · field_simp [P.ne',pi_ne_zero];ring

def b1(T:ℝ):ℝ:=4*π/(2*π)^3*(∫p in Ioi (0:ℝ),p^2*(bosonProp T p-vacuumProp p))
def f1(T:ℝ):ℝ:=4*π/(2*π)^3*(∫p in Ioi (0:ℝ),p^2*(fermionProp T p-vacuumProp p))

theorem true_tadpoles {T:ℝ}(HT:0<T):b1 T=T^2/12 ∧ f1 T= -T^2/24:=by
  have B(p:ℝ)(P:p∈Ioi 0):p^2*(bosonProp T p-vacuumProp p)=
      AdS5CFT4.Moduli.WeakThermal.bose1 T⁻¹ p:=by
    rw [(vacuum_subtracted HT P).1]
    unfold AdS5CFT4.Moduli.WeakThermal.bose1
    rw [show T⁻¹*p=p/T by ring]
    field_simp [(show 0<p from P).ne',show exp (p/T)-1≠0 by
      exact (sub_pos.mpr (one_lt_exp_iff.mpr (div_pos P HT))).ne']
  have F(p:ℝ)(P:p∈Ioi 0):p^2*(fermionProp T p-vacuumProp p)=
      -AdS5CFT4.Moduli.WeakThermal.fermi1 T⁻¹ p:=by
    rw [(vacuum_subtracted HT P).2]
    unfold AdS5CFT4.Moduli.WeakThermal.fermi1
    rw [show T⁻¹*p=p/T by ring]
    field_simp [(show 0<p from P).ne',show exp (p/T)+1≠0 by positivity]
    <;>ring
  unfold b1 f1
  rw [setIntegral_congr_fun measurableSet_Ioi B,setIntegral_congr_fun measurableSet_Ioi F,
    integral_neg,AdS5CFT4.Moduli.WeakThermal.bose_first_moment (inv_pos.mpr HT),
    AdS5CFT4.Moduli.WeakThermal.fermi_first_moment (inv_pos.mpr HT)]
  constructor <;>field_simp [pi_ne_zero,HT.ne'] <;>ring

#print axioms both_propagators
#print axioms vacuum_subtracted
#print axioms true_tadpoles
end AdS5CFT4.Perturbative.ThermalHard
