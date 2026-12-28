import AdS5CFT4.Protected.GlobalCoOrbitStressBinding
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.AlignedBPS
open Finset Real Filter
open scoped Topology
abbrev I:=Fin 6
def u(i:I):ℂ:=if i=0 then 1 else if i=1 then Complex.I else 0
def v(i:I):ℂ:=if i=0 then 1 else if i=1 then -Complex.I else 0
def dot:ℂ:=∑i:I,u i*v i
lemma actual_nulls:(∑i:I,u i*u i)=0∧(∑i:I,v i*v i)=0∧dot=2:=by
 norm_num [u,v,dot,Fin.sum_univ_six,Complex.I_mul_I]
def polarScalar(i j:I):ℂ:=(u i*v j+v i*u j)/(2*dot)-(if i=j then 1 else 0)/6
def stf(i j:I):ℝ:=if i=j then (if i=0∨i=1 then 1/3 else -1/6) else 0
theorem actual_scalar_projection(i j:I):polarScalar i j=(stf i j:ℂ):=by
 rw [polarScalar,actual_nulls.2.2]
 fin_cases i <;>fin_cases j <;>norm_num [stf,u,v,Complex.I_mul_I] <;>ring
lemma scalar_trace:(∑i:I,stf i i)=0:=by norm_num [stf,Fin.sum_univ_six]
def scalarNorm:ℝ:=∑i:I,∑j:I,(stf i j)^2
theorem true_scalar_norm:scalarNorm=1/3:=by norm_num [scalarNorm,stf,Fin.sum_univ_six]
def polarCurrent(i j:I):ℂ:=Complex.I*(u i*v j-v i*u j)/dot
def cartan(i j:I):ℝ:=if i=0∧j=1 then 1 else if i=1∧j=0 then -1 else 0
theorem actual_single_current(i j:I):polarCurrent i j=(cartan i j:ℂ):=by
 rw [polarCurrent,actual_nulls.2.2]
 fin_cases i <;>fin_cases j <;>norm_num [cartan,u,v,Complex.I_mul_I] <;>ring_nf <;>simp [Complex.I_sq]
theorem reversed_current(i j:I):Complex.I*(v i*u j-u i*v j)/dot= -polarCurrent i j:=by unfold polarCurrent;ring
def currentNorm:ℝ:=(∑i:I,∑j:I,(cartan i j)^2)/2
theorem true_current_norm:currentNorm=1:=by norm_num [currentNorm,cartan,Fin.sum_univ_six]
-- Historical measured short cubic, current, stress normalizations; protection and charge Ward input.
def short(p d:ℝ):ℝ:=sqrt 2*p/sqrt d
def CJ(d:ℝ):ℝ:=3*d/(4*π^4)
def PS(p d:ℝ):ℝ:=(short p d)^2*scalarNorm
def PJ(p d:ℝ):ℝ:=(p/(2*π^2))^2/(2*CJ d)*currentNorm
def PT(p d:ℝ):ℝ:=AdS5CFT4.Protected.GlobalCoOrbit.stressWeight p (d/4)
theorem measured_weights(p d:ℝ)(hd:0<d):PS p d=2*p^2/(3*d)∧PJ p d=p^2/(6*d)∧PT p d=p^2/(90*d):=by
 constructor
 · unfold PS short;rw [true_scalar_norm,div_pow,mul_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ)),Real.sq_sqrt hd.le];ring
 constructor
 · unfold PJ CJ;rw [true_current_norm];field_simp [hd.ne',Real.pi_ne_zero] <;>ring
 · unfold PT;rw [AdS5CFT4.Protected.GlobalCoOrbit.stress_weight_read p (d/4) (by positivity:0<d/4)];ring
def logWeight(s:ℕ):ℝ:=Real.Gamma (((2*s+1:ℕ):ℝ)+1)/Real.Gamma ((s:ℝ)+1)^2
lemma log_weights:logWeight 0=1∧logWeight 1=6∧logWeight 2=30:=by
 unfold logWeight
 simp only [Real.Gamma_nat_eq_factorial]
 norm_num
def source(p d signJ:ℝ):ℝ:=logWeight 0*PS p d+signJ*logWeight 1*PJ p d+logWeight 2*PT p d
theorem true_twist_two_balance(p d:ℝ)(hd:0<d):source p d (-1)=0∧source p d 1=2*p^2/d:=by
 rcases measured_weights p d hd with ⟨S,J,T⟩
 unfold source;rw [log_weights.1,log_weights.2.1,log_weights.2.2,S,J,T]
 constructor <;>ring
def read(p d signJ l:ℝ):ℝ:= -2*source p d signJ*(AdS5CFT4.Protected.GlobalCoOrbit.gammaCoef (l+p) (p-1)/AdS5CFT4.Protected.GlobalCoOrbit.gammaCoef (l+p) p)
/-- Only crossed stress-multiplet twist-two leading-power contributions; no other exchanges excluded at free higher-spin cusp. -/
theorem actual_aligned_read(p d l:ℝ)(hp:1<p)(hd:0<d)(hl:0<l):read p d (-1) l=0∧read p d 1 l= -4*p^2*(p-1)^2/(d*((l+2*p-2)*(l+1))):=by
 unfold read;rw [(true_twist_two_balance p d hd).1,(true_twist_two_balance p d hd).2]
 constructor
 · ring
 · rw [AdS5CFT4.Protected.GlobalCoOrbit.shifted_gamma (l+p) p hp (by linarith) (by linarith) (by linarith)]
   rw [show l+p+p-2=l+2*p-2 by ring,show l+p+1-p=l+1 by ring];field_simp [hd.ne',show l+2*p-2≠0 by linarith,show l+1≠0 by linarith] <;>ring
theorem actual_opposite_large_spin(p d:ℝ)(hp:1<p)(hd:0<d):
 Tendsto (fun l=>l^2*read p d 1 l) atTop (𝓝 (-4*p^2*(p-1)^2/d)):=by
 have T:=(AdS5CFT4.Protected.GlobalCoOrbit.rational_limit (2*p-2) 1).const_mul (-4*p^2*(p-1)^2/d)
 simp only [mul_one] at T
 apply T.congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
 rw [(actual_aligned_read p d l hp hd hl).2,show l+2*p-2=l+(2*p-2) by ring];field_simp [hd.ne',show l+(2*p-2)≠0 by linarith,show l+1≠0 by linarith] <;>ring
#print axioms actual_scalar_projection
#print axioms actual_single_current
#print axioms measured_weights
#print axioms actual_aligned_read
#print axioms actual_opposite_large_spin
end AdS5CFT4.Protected.AlignedBPS
