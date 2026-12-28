import AdS5CFT4.Gauge.RNHelicalBound
import AdS5CFT4.Moduli.D3ExtremalThroat
import AdS5CFT4.Gauge.CartanChiralForms
/-! Canonical equal-three-R charge normalization of the actual
extremal throat. The input independent mixed Cartan Maxwell rows
d*F_i+F_j∧F_k=0 are from the already established ten-dimensional
five-form reduction (Protected.CartanElectricMagnetic). F_i=F/√3
keeps the Maxwell kinetic weight one, and reduces their CS coefficient
to 1/√3=2α in the NOP convention. Independently the original throat
electric potential gives E=2√6 for AdS5 radius L=1. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNHelical
open Real Matrix
open AdS5CFT4.Gauge.CartanChiral (Idx Pnt Two One ePair wedge4 exterior spaceD)
open AdS5CFT4.Moduli.Charge
def unitCartan(F:Two):Two:=fun i j=>F i j/sqrt 3
theorem equal_kinetic(F:Two)(sg:Idx→ℝ):
    ∑a:Fin 3, ∑i:Idx,∑j:Idx,sg i*sg j*(unitCartan F i j)^2=
      ∑i:Idx,∑j:Idx,sg i*sg j*(F i j)^2:=by
  have S:sqrt (3:ℝ)^2=3:=sq_sqrt (by norm_num)
  have E(i j:Idx):sg i*sg j*(unitCartan F i j)^2=(sg i*sg j*(F i j)^2)/3:=by
    unfold unitCartan;rw [div_pow,S];ring
  simp_rw [E,←Finset.sum_div]
  norm_num [Fin.sum_univ_three] <;>ring
theorem equal_cartan_wedge(F G:Two)(a b c d:Idx):
    wedge4 (unitCartan F) (unitCartan G) a b c d=wedge4 F G a b c d/3:=by
  have S:sqrt (3:ℝ)^2=3:=sq_sqrt (by norm_num)
  have P(x y:ℝ):x/sqrt 3*(y/sqrt 3)=x*y/3:=by
    calc _=x*y/(sqrt 3)^2:=by ring
         _=_:=by rw [S]
  unfold wedge4 unitCartan
  simp_rw [P]
  ring
theorem equal_rows_iff {dStar w:ℝ}:
    dStar/sqrt 3+w/3=0↔dStar+2*coupling 1*w=0:=by
  have s:0<sqrt (3:ℝ):=sqrt_pos.mpr (by norm_num)
  have S:sqrt (3:ℝ)^2=3:=sq_sqrt (by norm_num)
  have V:sqrt (3:ℝ)/3=1/sqrt 3:=by
    apply (div_eq_div_iff (by norm_num) s.ne').mpr
    simpa [pow_two] using S
  have E:sqrt (3:ℝ)*(dStar/sqrt 3+w/3)=dStar+2*coupling 1*w:=by
    calc _=dStar+(sqrt (3:ℝ)/3)*w:=by field_simp [s.ne'] <;>ring
         _=_:=by rw [V];unfold coupling;ring
  rw [←E,mul_eq_zero]
  simp [s.ne']
def throatPotential(H a:ℝ)(P:Pnt)(i:Idx):ℝ:=if i=0 then eIR 1 H a/P 1 else 0
theorem true_throat_field {H a:ℝ}{P:Pnt}(Pz:0<P 1)(i j:Idx):
    exterior (throatPotential H a) P i j=(eIR 1 H a/(P 1)^2)*ePair 0 1 i j:=by
  have R:spaceD (fun Q=>eIR 1 H a/Q 1) P 1= -eIR 1 H a/(P 1)^2:=by
    unfold spaceD
    simp only [Function.update_self]
    have H:=((hasDerivAt_const (P 1) (eIR 1 H a)).div (hasDerivAt_id' (P 1)) Pz.ne').deriv
    simpa using H
  have S(k:Idx)(hk:k≠1):spaceD (fun Q=>eIR 1 H a/Q 1) P k=0:=by
    simp [spaceD,Function.update_of_ne hk.symm]
  fin_cases i <;>fin_cases j <;>norm_num [exterior,throatPotential,ePair,R,S,spaceD,deriv_const]
  · change -spaceD (fun Q=>eIR 1 H a/Q 1) P 1=eIR 1 H a/(P 1)^2
    rw [R];ring
  · change spaceD (fun Q=>eIR 1 H a/Q 1) P 1= -(eIR 1 H a/(P 1)^2)
    rw [R];ring
theorem electric_of_frame {H a:ℝ}(hp:0<H)(ap:0<a)(ext:a^2=6*H^6):
    eIR 1 H a/ellSq 1=electric:=by
  have Q:(eIR 1 H a)^2=1/6:=universal_IR_field (by norm_num) hp (by simpa using ext)
  have ep:0<eIR 1 H a:=by unfold eIR ellSq;positivity
  have E:eIR 1 H a/ellSq 1=12*eIR 1 H a:=by unfold ellSq;norm_num;ring
  rw [E,electric]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Q,sq_sqrt (by norm_num:0≤(6:ℝ))];norm_num
theorem original_electric_frame {H a:ℝ}(hp:0<H)(ap:0<a)(ext:a^2=6*H^6){P:Pnt}(Pz:0<P 1):
    ((P 1)^2/ellSq 1)*exterior (throatPotential H a) P 0 1=electric:=by
  rw [true_throat_field Pz]
  norm_num [ePair]
  have E:(P 1)^2 / ellSq 1 * (eIR 1 H a / (P 1)^2)=eIR 1 H a/ellSq 1:=by
    field_simp [Pz.ne'] <;>ring
  rw [E,electric_of_frame hp ap ext]
#print axioms equal_cartan_wedge
#print axioms equal_rows_iff
#print axioms original_electric_frame
end AdS5CFT4.Gauge.RNHelical
