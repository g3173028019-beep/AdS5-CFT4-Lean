import AdS5CFT4.Gauge.ROpticalImageIntegral
import Mathlib.NumberTheory.ZetaValues

/-! # One massless chiral complex channel on the infinite longitudinal line
The density of states is dp/(2π) for p>0, including both charge signs.
We use the Gibbs integral, not a Cardy formula, to measure the weak-coupling
thermal coefficient to compare later with the independent BTZ horizon. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticGas
open Real Filter Set MeasureTheory AdS5CFT4.Gauge.ROptics.Source
open scoped Topology
def bose1 (u:ℝ):=u/(exp u-1)
def fermi1 (u:ℝ):=u/(exp u+1)
private theorem expansion {u:ℝ} (p:0<u):
    HasSum (fun n:ℕ=>‖ROptics.Source.image n u‖) (bose1 u):=by
  let q:=exp (-u)
  have h:=hasSum_geometric_of_lt_one (exp_pos (-u)).le (exp_lt_one_iff.mpr (neg_neg_of_pos p))
  have e (n:ℕ):u*q*q^n=‖ROptics.Source.image n u‖:=by
    rw [image_norm n p.le];unfold q freq;rw [←exp_natCast_mul,mul_assoc,←exp_add];congr 2;ring
  have z:=h.mul_left (u*q)
  change HasSum (fun n:ℕ=>u*q*q^n) (u*q*(1-q)⁻¹) at z
  simp_rw [e] at z;convert z using 1;unfold bose1 q;rw [exp_neg]
  have v:=one_lt_exp_iff.mpr p;field_simp <;>ring

theorem bose_integral:(∫u:ℝ in Ioi 0,bose1 u)=π^2/6:=by
  have E:=hasSum_integral_of_summable_integral_norm (μ:=volume.restrict (Ioi 0))
    (F:=fun n t=>‖ROptics.Source.image n t‖) (fun n=>(image_integrable n).norm)
    (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using sum_abs_integrals)
  have z:HasSum (fun n:ℕ=>1/((n:ℝ)+1)^2) (π^2/6):=by simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu=>(expansion hu).tsum_eq.symm)]
  apply E.unique;simpa only [abs_integral,freq] using z

theorem fermi_integral:(∫u:ℝ in Ioi 0,fermi1 u)=π^2/12:=by
  have b:IntegrableOn bose1 (Ioi 0):=Integrable.of_integral_ne_zero (by change (∫u in Ioi 0,bose1 u)≠0;rw [bose_integral];positivity)
  have two:0<(2:ℝ):=by norm_num
  have sc:= (integrableOn_Ioi_comp_mul_left_iff bose1 0 two).mpr (by simpa using b)
  have e (u:ℝ) (p:0<u):fermi1 u=bose1 u-bose1 (2*u):=by
    have v:=one_lt_exp_iff.mpr p
    have sq:exp (2*u)=(exp u)^2:=by rw [pow_two,←exp_add];congr 1;ring
    unfold fermi1 bose1;rw [sq,show exp u^2-1=(exp u-1)*(exp u+1) by ring]
    field_simp [(sub_pos.mpr v).ne',show exp u+1≠0 by positivity] <;>ring
  have E : (∫u in Ioi (0:ℝ),fermi1 u)=(∫u in Ioi (0:ℝ),bose1 u-bose1 (2*u)):=setIntegral_congr_fun measurableSet_Ioi (fun u hu=>e u hu)
  rw [E,integral_sub b sc,integral_comp_mul_left_Ioi bose1 0 two,mul_zero,bose_integral];simp [smul_eq_mul];ring

def energy (T:ℝ):=2/(2*π)*(∫p:ℝ in Ioi 0,p/(exp (p/T)+1))
def entropyT (T:ℝ):=(energy T+energy T)/T^2
theorem thermal_channel {T:ℝ} (p:0<T):energy T=π*T^2/12 ∧ entropyT T=π/6:=by
  have e (u:ℝ):u/(exp (u/T)+1)=T*fermi1 (T⁻¹*u):=by unfold fermi1;rw [show T⁻¹*u=u/T by ring];field_simp [p.ne']
  have z:energy T=π*T^2/12:=by
    unfold energy;simp_rw [e];rw [integral_const_mul,integral_comp_mul_left_Ioi fermi1 0 (inv_pos.mpr p),mul_zero,fermi_integral]
    simp [smul_eq_mul];field_simp [pi_ne_zero] <;>ring
  exact ⟨z,by unfold entropyT;rw [z];field_simp [p.ne'] <;>ring⟩
#print axioms fermi_integral
#print axioms thermal_channel
end AdS5CFT4.Gauge.MagneticGas
