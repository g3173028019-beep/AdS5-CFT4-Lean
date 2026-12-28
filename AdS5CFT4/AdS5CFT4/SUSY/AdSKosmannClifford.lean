import AdS5CFT4.SUSY.AdSKosmannSpecial
import AdS5CFT4.SUSY.SchurKillingAdSDiracMatrix
/-! Lorentz Clifford slash of actual coordinate vector, and exact
special conformal spin lift on the whole regular Poincare patch. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Kosmann
def gammaX(q:XVec):M:=∑a:Fin 5,(q a:ℂ) • gLower a
def innerX(q p:XVec):ℂ:=∑a:Fin 5,(η a:ℂ)*(q a:ℂ)*(p a:ℂ)
lemma gamma_mul(q p:XVec):
 gammaX q*gammaX p=∑a:Fin 5,∑b:Fin 5,((q a:ℂ)*(p b:ℂ)) • (gLower a*gLower b):=by
 simp [gammaX,Finset.sum_mul,Finset.mul_sum,Finset.smul_sum,smul_smul]
 rw [Finset.sum_comm]
 simp [mul_comm,RCLike.real_smul_eq_coe_smul (K:=ℂ),Complex.ofReal_mul]
theorem gamma_cliff(q p:XVec):
 gammaX q*gammaX p+gammaX p*gammaX q=(2*innerX q p) • (1:M):=by
 rw [gamma_mul,gamma_mul]
 have E:(∑a:Fin 5,∑b:Fin 5,((p a:ℂ)*(q b:ℂ)) • (gLower a*gLower b))=
     ∑a:Fin 5,∑b:Fin 5,((q a:ℂ)*(p b:ℂ)) • (gLower b*gLower a):=by
  rw [Finset.sum_comm];simp [mul_comm]
 rw [E,←Finset.sum_add_distrib]
 simp_rw [←Finset.sum_add_distrib,←smul_add,lower_cliff]
 simp only [smul_ite,smul_zero,smul_smul]
 simp [Finset.sum_ite_eq,Finset.mem_univ]
 rw [←Finset.sum_smul]
 congr 1
 simp [innerX,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]
theorem gamma_square(q:XVec):gammaX q*gammaX q=(qSquare q:ℂ) • (1:M):=by
 have H:=gamma_cliff q q
 have E:innerX q q=(qSquare q:ℂ):=by
  unfold innerX qSquare;push_cast;simp [pow_two,mul_assoc]
 rw [E] at H
 ext a b
 have P:=congrArg (fun G:M=>G a b) H
 simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at P ⊢
 linear_combination P/2
lemma slash_translation(i:Fin 4):gammaX (translation i)=gLower i.castSucc:=by
 simp [gammaX,translation,de,ite_smul]
lemma inner_translation(i:Fin 4)(q:XVec):innerX (translation i) q=(η i.castSucc:ℂ)*(q i.castSucc:ℂ):=by
 unfold innerX
 rw [show (∑a:Fin 5,(η a:ℂ)*(translation i a:ℂ)*(q a:ℂ))=
  ∑a:Fin 5,if a=i.castSucc then (η a:ℂ)*(q a:ℂ) else 0 by
   apply Finset.sum_congr rfl;intro a ha
   by_cases H:a=i.castSucc <;>simp [translation,de,H]]
 simp
theorem gamma_swap(i:Fin 4)(q:XVec):
 gLower i.castSucc*gammaX q+gammaX q*gLower i.castSucc=
   (2*(η i.castSucc:ℂ)*(q i.castSucc:ℂ)) • (1:M):=by
 rw [←slash_translation i,gamma_cliff,inner_translation,mul_assoc]
lemma special_skew(i:Fin 4)(q:XVec)(a b:Fin 5):
 coordSkew (sJet i q) a b=
 4*η i.castSucc*(de a i.castSucc*η b*q b-de b i.castSucc*η a*q a):=by
 have A:η a*de a i.castSucc=η i.castSucc*de a i.castSucc:=by
  by_cases H:a=i.castSucc
  · subst a;rfl
  · simp [de,H]
 have B:η b*de b i.castSucc=η i.castSucc*de b i.castSucc:=by
  by_cases H:b=i.castSucc
  · subst b;rfl
  · simp [de,H]
 unfold coordSkew sJet
 linear_combination 2*η b*q b*A-2*η a*q a*B+2*η i.castSucc*q i.castSucc*delta_metric a b
lemma frame_delta_sum(i:Fin 5)(q:XVec):
 (∑a:Fin 5,∑b:Fin 5,((de a i:ℂ)*(η b:ℂ)*(q b:ℂ)-
   (de b i:ℂ)*(η a:ℂ)*(q a:ℂ)) • (ga a*ga b))=
  ∑a:Fin 5,(q a:ℂ) • (ga i*gLower a-gLower a*ga i):=by
 simp_rw [sub_smul,Finset.sum_sub_distrib]
 have E:(∑a:Fin 5,∑b:Fin 5,((de b i:ℂ)*(η a:ℂ)*(q a:ℂ)) • (ga a*ga b))=
   ∑a:Fin 5,(q a:ℂ) • (gLower a*ga i):=by
  apply Finset.sum_congr rfl;intro a ha
  rw [show (∑b:Fin 5,((de b i:ℂ)*(η a:ℂ)*(q a:ℂ)) • (ga a*ga b))=
    ∑b:Fin 5,if b=i then ((η a:ℂ)*(q a:ℂ)) • (ga a*ga b) else 0 by
     apply Finset.sum_congr rfl;intro b hb
     by_cases H:b=i <;>simp [de,H]]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  unfold gLower
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_mul_assoc,smul_smul,mul_comm (q a:ℂ)] <;>rfl
 have F:(∑a:Fin 5,∑b:Fin 5,((de a i:ℂ)*(η b:ℂ)*(q b:ℂ)) • (ga a*ga b))=
   ∑b:Fin 5,(q b:ℂ) • (ga i*gLower b):=by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro b hb
  rw [show (∑a:Fin 5,((de a i:ℂ)*(η b:ℂ)*(q b:ℂ)) • (ga a*ga b))=
    ∑a:Fin 5,if a=i then ((η b:ℂ)*(q b:ℂ)) • (ga a*ga b) else 0 by
     apply Finset.sum_congr rfl;intro a ha
     by_cases H:a=i <;>simp [de,H]]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  unfold gLower
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),mul_smul_comm,smul_smul,mul_comm (q b:ℂ)] <;>rfl
 rw [E,F,←Finset.sum_sub_distrib]
 simp [smul_sub]
lemma gamma_comm(i:Fin 5)(q:XVec):
 gLower i*gammaX q-gammaX q*gLower i=
  (η i:ℂ) • ∑a:Fin 5,(q a:ℂ) • (ga i*gLower a-gLower a*ga i):=by
 unfold gammaX
 rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib,Finset.smul_sum]
 apply Finset.sum_congr rfl;intro a ha
 rw [mul_smul_comm,smul_mul_assoc,←smul_sub]
 rw [show gLower i=(η i:ℂ) • ga i by exact RCLike.real_smul_eq_coe_smul (K:=ℂ) _ _]
 rw [smul_mul_assoc,mul_smul_comm,←smul_sub,smul_comm]
lemma special_rot(i:Fin 4)(q:XVec):
 coordSpin (sJet i q)=
  (1/2:ℂ) • (gLower i.castSucc*gammaX q-gammaX q*gLower i.castSucc):=by
 unfold coordSpin spinSkew
 simp_rw [special_skew]
 push_cast
 simp_rw [mul_smul,←Finset.smul_sum]
 rw [frame_delta_sum,gamma_comm]
 module
theorem special_spin(i:Fin 4)(q:XVec):
 coordSpin (sJet i q)=
 gLower i.castSucc*gammaX q-((η i.castSucc:ℂ)*(q i.castSucc:ℂ)) • (1:M):=by
 rw [special_rot]
 have H:=gamma_swap i q
 rw [show gammaX q*gLower i.castSucc=
   (2*(η i.castSucc:ℂ)*(q i.castSucc:ℂ)) • (1:M)-gLower i.castSucc*gammaX q by
    rw [←H];abel]
 module
lemma gammaX_point_vec(x:Boundary)(z:ℝ)(v:V4):
 gammaX (point x z) *ᵥ v=bx x v+z • (rGamma *ᵥ v):=by
 unfold gammaX bx
 rw [Fin.sum_univ_castSucc]
 rw [Matrix.add_mulVec,Matrix.sum_mulVec]
 simp only [point_x,point_rad, show Fin.last 4=rid from rfl,lower_radial,
    Matrix.smul_mulVec,RCLike.real_smul_eq_coe_smul (K:=ℂ)] <;>rfl
#print axioms gamma_cliff
#print axioms gamma_square
#print axioms special_spin
#print axioms gammaX_point_vec
end AdS5CFT4.SUSY.IIBSpin.Kosmann
