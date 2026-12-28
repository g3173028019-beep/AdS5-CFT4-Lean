import AdS5CFT4.SUSY.SchurIIBKillingRR
import Mathlib.Analysis.Calculus.Deriv.Inv
/-! Literal Lorentz Poincaré-AdS5 coframe with time index 0 and radial
index 4. The spin connection is derived from torsion and its lowered
antisymmetry, with the time sign in the boundary gamma lowered
explicitly. It is not the Euclidean calculation with a new label. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin
def rid:Fin 5:=4
def de (i j:Fin 5):ℝ:=if i=j then 1 else 0
def er(L z:ℝ)(a μ:Fin 5):ℝ:=L/z*de a μ
def der(L z:ℝ)(ν a μ:Fin 5):ℝ:= -(L/z^2)*de ν rid*de a μ
def om(z:ℝ)(μ a b:Fin 5):ℝ:=
 (de a rid*η b*de μ b-de b rid*η a*de μ a)/z
def omMixed(z:ℝ)(μ a b:Fin 5):ℝ:=η a*om z μ a b
lemma eta_square(i:Fin 5):η i*η i=1:=by unfold η;split_ifs<;>norm_num
lemma eta_unit(i:Fin 5):η i≠0:=by unfold η;split_ifs<;>norm_num
lemma eta_radial:η rid=1:=by norm_num [η,rid]
lemma de_symm(i j:Fin 5):de i j=de j i:=by unfold de;by_cases H:i=j<;>simp [H,eq_comm]
theorem er_derivative(L:ℝ){z:ℝ}(h:z≠0)(a μ:Fin 5):
 HasDerivAt (fun t:ℝ=>er L t a μ) (der L z rid a μ) z:=by
 unfold er der de
 convert (((hasDerivAt_id z).inv h).const_mul L).mul_const (if a=μ then 1 else 0) using 1
 · funext t;change L/t*(if a=μ then 1 else 0)=L*t⁻¹*(if a=μ then 1 else 0);ring
 · field_simp [h] <;>simp <;>ring
theorem antisymmetric(z:ℝ)(μ a b:Fin 5):om z μ a b+om z μ b a=0:=by unfold om;ring
lemma mixed_contract(L z:ℝ)(ν a μ:Fin 5):
 ∑b,omMixed z ν a b*er L z b μ=
 L/z^2*(η a*η μ*de a rid*de ν μ-de ν a*de μ rid):=by
 unfold omMixed om er
 have E(b:Fin 5):η a*((de a rid*η b*de ν b-de b rid*η a*de ν a)/z)*(L/z*de b μ)=
 (L/z^2)*(η a*de a rid*(η b*de ν b*de b μ)-(de ν a*de b rid*de b μ)):=by
  rw [show η a*((de a rid*η b*de ν b-de b rid*η a*de ν a)/z)*(L/z*de b μ)=
   (L/z^2)*(η a*de a rid*(η b*de ν b*de b μ)-η a*η a*(de ν a*de b rid*de b μ)) by ring,
   eta_square,one_mul]
 simp_rw [E]
 rw [←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.mul_sum]
 have Q:(∑b,de ν a*de b rid*de b μ)=de ν a*(∑b,de b rid*de b μ):=by
  simp_rw [mul_assoc];rw [←Finset.mul_sum]
 rw [Q]
 simp only [de,mul_ite,ite_mul,mul_zero,mul_one,one_mul,zero_mul]
 simp [Finset.sum_ite_eq']
 by_cases H1:a=rid <;>by_cases H2:ν=μ <;>by_cases H3:ν=a <;>by_cases H4:μ=rid <;>simp [H1,H2,H3,H4]
theorem torsion_zero(L z:ℝ)(a μ ν:Fin 5):
 der L z ν a μ-der L z μ a ν+
  (∑b,(omMixed z ν a b*er L z b μ-omMixed z μ a b*er L z b ν))=0:=by
 rw [Finset.sum_sub_distrib,mixed_contract,mixed_contract]
 unfold der
 have E:η a*η μ*de a rid*de ν μ=η a*η ν*de a rid*de μ ν:=by
  by_cases H:μ=ν
  · subst ν;rfl
  · simp [de,H,Ne.symm H]
 rw [de_symm μ a,de_symm ν a,←E]
 ring
def rGamma:M:=ga rid
lemma r_square:rGamma*rGamma=1:=by
 have E:=ga_cliff rid rid
 rw [if_pos rfl,if_neg (by decide:rid≠0),two_smul] at E
 ext a b
 have Q:=congrArg (fun A:M=>A a b) E
 simp [Matrix.add_apply,rGamma] at Q ⊢
 linear_combination Q/2
lemma gamma_anticomm(i:Fin 5)(h:i≠rid):ga i*rGamma= -(rGamma*ga i):=by
 have E:=ga_cliff i rid;rw [if_neg h] at E
 exact eq_neg_of_add_eq_zero_left E
lemma lower_anticomm(i:Fin 5)(h:i≠rid):gLower i*rGamma= -(rGamma*gLower i):=by
 unfold gLower
 rw [smul_mul_assoc,mul_smul_comm,gamma_anticomm i h,smul_neg]
lemma lower_radial:gLower rid=rGamma:=by rw [gLower,eta_radial,one_smul,rGamma]
def conn(z:ℝ)(μ:Fin 5):M:=(1/4:ℂ) • (∑a,∑b,(om z μ a b:ℂ) • (ga a*ga b))
theorem conn_formula(z:ℝ)(μ:Fin 5):
 conn z μ=(1/(4*(z:ℂ))) • (rGamma*gLower μ-gLower μ*rGamma):=by
 fin_cases μ <;>simp [conn,om,de,η,rid,rGamma,gLower,Fin.sum_univ_succ,
                        smul_sub,smul_smul,smul_mul_assoc,mul_smul_comm] <;> module
theorem conn_radial(z:ℝ):conn z rid=0:=by rw [conn_formula,lower_radial,sub_self,smul_zero]
theorem conn_boundary(z:ℝ)(i:Fin 5)(h:i≠rid):
 conn z i=(-1/(2*(z:ℂ))) • (gLower i*rGamma):=by
 rw [conn_formula]
 have E:rGamma*gLower i= -(gLower i*rGamma):=by rw [lower_anticomm i h,neg_neg]
 rw [E];module
#print axioms er_derivative
#print axioms torsion_zero
#print axioms conn_formula
#print axioms conn_boundary
end AdS5CFT4.SUSY.IIBSpin
