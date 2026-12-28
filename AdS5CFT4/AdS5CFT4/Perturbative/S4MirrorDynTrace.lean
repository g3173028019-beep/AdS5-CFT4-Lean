import AdS5CFT4.Perturbative.S4MirrorRegularity
/-! Actual four-root trace of rational residues. For a cubic remainder
N(u) modulo the independently constructed physical spin-four Baxter
polynomial, summing N(u)/P'(u) over the four distinct real roots gives
12/35 times its cubic coefficient. This is a measured finite identity
in the actual roots, not the input of a fitted rational expression. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Finset
set_option backward.isDefEq.respectTransparency false
def root4:Fin 4→ℂ:=![aHi,-aHi,aLo,-aLo]
def Pprime(u:ℂ):ℂ:=(35/3)*u^3-(65/12)*u
def eval4(c:Fin 4→ℂ)(u:ℂ):ℂ:=c 0+c 1*u+c 2*u^2+c 3*u^3
theorem physical_roots(i:Fin 4):P (root4 i)=0:=by
  rw [P_measured]
  fin_cases i <;> simp [root4,roots4]
theorem physical_real(i:Fin 4):(root4 i).im=0:=by fin_cases i <;>simp [root4]
theorem physical_ne(i:Fin 4):root4 i≠0:=by
  have H:0<aHi:=hiLo_pos.1.trans hiLo_pos.2
  fin_cases i <;>simp [root4,H.ne',hiLo_pos.1.ne']
theorem Pprime_high:Pprime aHi=(35/6)*(aHi:ℂ)*((rHi:ℂ)-(rLo:ℂ)):=by
  have E:(aHi:ℂ)^2=rHi:=by exact_mod_cast aHi_sq
  have F:(rHi:ℂ)+(rLo:ℂ)=13/14:=by
    have E:=congrArg Complex.ofReal r_sum;push_cast at E;exact E
  unfold Pprime
  linear_combination (35/3)*(aHi:ℂ)*E+(35/6)*(aHi:ℂ)*F
theorem Pprime_low:Pprime aLo=(35/6)*(aLo:ℂ)*((rLo:ℂ)-(rHi:ℂ)):=by
  have E:(aLo:ℂ)^2=rLo:=by exact_mod_cast aLo_sq
  have F:(rHi:ℂ)+(rLo:ℂ)=13/14:=by
    have E:=congrArg Complex.ofReal r_sum;push_cast at E;exact E
  unfold Pprime
  linear_combination (35/3)*(aLo:ℂ)*E+(35/6)*(aLo:ℂ)*F
theorem Pprime_odd(u:ℂ):Pprime (-u)= -Pprime u:=by unfold Pprime;ring
theorem root_derivative_ne(i:Fin 4):Pprime (root4 i)≠0:=by
  have H:(aHi:ℂ)≠0:=by exact_mod_cast (hiLo_pos.1.trans hiLo_pos.2).ne'
  have L:(aLo:ℂ)≠0:=by exact_mod_cast hiLo_pos.1.ne'
  have R:(rHi:ℂ)≠rLo:=by exact_mod_cast rHiLo.ne'
  have A:Pprime aHi≠0:=by rw [Pprime_high];exact mul_ne_zero (mul_ne_zero (by norm_num) H) (sub_ne_zero.mpr R)
  have B:Pprime aLo≠0:=by rw [Pprime_low];exact mul_ne_zero (mul_ne_zero (by norm_num) L) (sub_ne_zero.mpr R.symm)
  fin_cases i <;> simp [root4,Pprime_odd,A,B]
theorem pair_trace(c:Fin 4→ℂ)(u:ℂ)(U:Pprime u≠0):
    eval4 c u/Pprime u+eval4 c (-u)/Pprime (-u)=
      2*(c 1*u+c 3*u^3)/Pprime u:=by
  rw [Pprime_odd]
  unfold eval4
  field_simp [U]
  ring
theorem true_trace(c:Fin 4→ℂ):
    (∑i:Fin 4,eval4 c (root4 i)/Pprime (root4 i))=(12/35:ℂ)*c 3:=by
  have H:(aHi:ℂ)≠0:=by exact_mod_cast (hiLo_pos.1.trans hiLo_pos.2).ne'
  have L:(aLo:ℂ)≠0:=by exact_mod_cast hiLo_pos.1.ne'
  have R:(rHi:ℂ)≠rLo:=by exact_mod_cast rHiLo.ne'
  have E:(aHi:ℂ)^2=rHi:=by exact_mod_cast aHi_sq
  have F:(aLo:ℂ)^2=rLo:=by exact_mod_cast aLo_sq
  have A:Pprime aHi≠0:=root_derivative_ne 0
  have B:Pprime aLo≠0:=root_derivative_ne 2
  rw [Fin.sum_univ_four]
  change eval4 c aHi/Pprime aHi+eval4 c (-aHi)/Pprime (-aHi)+
    eval4 c aLo/Pprime aLo+eval4 c (-aLo)/Pprime (-aLo)=_
  rw [show ∀a b d e:ℂ,a+b+d+e=(a+b)+(d+e) by intros;ring,pair_trace c _ A,pair_trace c _ B,Pprime_high,Pprime_low]
  rw [show (aHi:ℂ)^3=(aHi:ℂ)*rHi by rw [←E];ring,show (aLo:ℂ)^3=(aLo:ℂ)*rLo by rw [←F];ring]
  field_simp [H,L,sub_ne_zero.mpr R,sub_ne_zero.mpr R.symm]
  ring
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.true_trace
