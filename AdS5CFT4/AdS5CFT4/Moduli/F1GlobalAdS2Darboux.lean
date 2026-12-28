import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.F1GlobalDarboux
open Real Set Filter
open scoped Topology
def cot(x:ℝ):ℝ:=cos x/sin x
def csc2(x:ℝ):ℝ:=1/(sin x)^2
def tan(x:ℝ):ℝ:=sin x/cos x
lemma cot_jet {x:ℝ}(sn:sin x≠0):HasDerivAt cot (-csc2 x) x:=by
 unfold cot csc2
 apply ((hasDerivAt_cos x).div (hasDerivAt_sin x) sn).congr_deriv
 have E:sin x^2+cos x^2=1:=sin_sq_add_cos_sq x
 field_simp [sn]
 nlinarith only [E]
lemma csc_jet {x:ℝ}(sn:sin x≠0):HasDerivAt csc2 (-2*cos x/(sin x)^3) x:=by
 unfold csc2
 simp only [one_div]
 apply (((hasDerivAt_sin x).pow 2).inv (pow_ne_zero _ sn)).congr_deriv
 simp only [Pi.pow_apply]
 field_simp [sn] <;>ring
lemma tan_jet {x:ℝ}(cn:cos x≠0):HasDerivAt tan (1/(cos x)^2) x:=by
 unfold tan
 apply ((hasDerivAt_sin x).div (hasDerivAt_cos x) cn).congr_deriv
 have E:sin x^2+cos x^2=1:=sin_sq_add_cos_sq x
 field_simp [cn]
 nlinarith only [E]
lemma sine_jet(k x:ℝ):HasDerivAt (fun y=>sin (k*y)) (k*cos (k*x)) x:=by
 apply ((hasDerivAt_id x).const_mul k).sin.congr_deriv
 simp [mul_comm]
lemma cosine_jet(k x:ℝ):HasDerivAt (fun y=>cos (k*y)) (-k*sin (k*x)) x:=by
 apply ((hasDerivAt_id x).const_mul k).cos.congr_deriv
 simp [id_eq] <;>ring
def mode(k x:ℝ):ℝ:=k*cos (k*x)-cot x*sin (k*x)
def modeD(k x:ℝ):ℝ:=(csc2 x-k^2)*sin (k*x)-k*cot x*cos (k*x)
theorem true_Darboux_jet(k:ℝ){x:ℝ}(sn:sin x≠0):HasDerivAt (mode k) (modeD k x) x:=by
 unfold mode modeD
 apply (((cosine_jet k x).const_mul k).sub ((cot_jet sn).mul (sine_jet k x))).congr_deriv
 ring
theorem true_Darboux_second(k:ℝ){x:ℝ}(sn:sin x≠0):
 HasDerivAt (modeD k) ((2*csc2 x-k^2)*mode k x) x:=by
 unfold modeD
 apply ((((csc_jet sn).sub_const (k^2)).mul (sine_jet k x)).sub (((cot_jet sn).const_mul k).mul (cosine_jet k x))).congr_deriv
 unfold mode cot csc2
 field_simp [sn] <;>ring
theorem massive_boson_radial(k:ℝ){x:ℝ}(sn:sin x≠0):
 -deriv (modeD k) x+2*csc2 x*mode k x=k^2*mode k x:=by
 rw [(true_Darboux_second k sn).deriv];ring
lemma actual_nonzero {k:ℝ}(kp:1<k):mode k (π/k)=-k:=by
 unfold mode
 have K:k≠0:=by linarith
 rw [show k*(π/k)=π by field_simp [K],cos_pi,sin_pi,mul_zero,sub_zero,mul_neg_one]
/-- mL=1 conformally rescaled Dirac mass in y=(σ+π/2)/2. -/
def c(x:ℝ):ℝ:=cot x+tan x
def cD(x:ℝ):ℝ:= -csc2 x+1/(cos x)^2
lemma c_jet {x:ℝ}(sn:sin x≠0)(cn:cos x≠0):HasDerivAt c (cD x) x:=by
 exact (cot_jet sn).add (tan_jet cn)
lemma true_partner_potential {x:ℝ}(sn:sin x≠0)(cn:cos x≠0):c x^2-cD x=2*csc2 x:=by
 unfold c cD cot tan csc2
 field_simp [sn,cn]
 nlinarith only [sin_sq_add_cos_sq x]
lemma actual_global_sec {x:ℝ}(sn:sin x≠0)(cn:cos x≠0):1/cos (2*x-π/2)=c x/2:=by
 unfold c cot tan
 rw [cos_sub,cos_pi_div_two,sin_pi_div_two,mul_zero,mul_one,zero_add,sin_two_mul]
 field_simp [sn,cn]
 nlinarith only [sin_sq_add_cos_sq x]
def partner(k x:ℝ):ℝ:=(modeD k x+c x*mode k x)/k
def partnerD(k x:ℝ):ℝ:=((2*csc2 x-k^2)*mode k x+cD x*mode k x+c x*modeD k x)/k
theorem true_partner_jet(k:ℝ){x:ℝ}(sn:sin x≠0)(cn:cos x≠0):HasDerivAt (partner k) (partnerD k x) x:=by
 unfold partner partnerD
 apply (((true_Darboux_second k sn).add ((c_jet sn cn).mul (true_Darboux_jet k sn))).div_const k).congr_deriv
 ring
lemma partner_rows {k x:ℝ}(kn:k≠0)(sn:sin x≠0)(cn:cos x≠0):
 modeD k x+c x*mode k x=k*partner k x ∧ -partnerD k x+c x*partner k x=k*mode k x:=by
 constructor
 · unfold partner;field_simp [kn]
 · unfold partnerD partner
   have H:=true_partner_potential sn cn
   field_simp [kn]
   linear_combination (mode k x)*H
def chart(s:ℝ):ℝ:=(s+π/2)/2
def globalUpper(k s:ℝ):ℝ:=mode k (chart s)
def globalLower(k s:ℝ):ℝ:=partner k (chart s)
theorem actual_global_Dirac {k s:ℝ}(kn:k≠0)(sn:sin (chart s)≠0)(cn:cos (chart s)≠0):
 deriv (globalUpper k) s+globalUpper k s/cos s=k/2*globalLower k s ∧
 -deriv (globalLower k) s+globalLower k s/cos s=k/2*globalUpper k s:=by
 have J:HasDerivAt chart (1/2) s:=by unfold chart;simpa using ((hasDerivAt_id s).add_const (π/2)).div_const 2
 have F:HasDerivAt (globalUpper k) (modeD k (chart s)*(1/2)) s:=(true_Darboux_jet k sn).comp s J
 have G:HasDerivAt (globalLower k) (partnerD k (chart s)*(1/2)) s:=(true_partner_jet k sn cn).comp s J
 have E:1/cos s=c (chart s)/2:=calc
   _=1/cos (2*chart s-π/2):=by rw [show 2*chart s-π/2=s by unfold chart;ring]
   _=_:=actual_global_sec sn cn
 rw [F.deriv,G.deriv,globalUpper,globalLower]
 have Q:(cos s)⁻¹=c (chart s)/2:=by simpa [one_div] using E
 have P:=partner_rows kn sn cn
 simp only [div_eq_mul_inv] at Q ⊢
 rw [Q]
 constructor
 · linear_combination (1/2:ℝ)*P.1
 · linear_combination (1/2:ℝ)*P.2
#print axioms true_Darboux_jet
#print axioms true_Darboux_second
#print axioms actual_nonzero
#print axioms true_partner_potential
#print axioms actual_global_Dirac
end AdS5CFT4.Moduli.F1GlobalDarboux
