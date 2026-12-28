import AdS5CFT4.SUSY.IIBTauSuperpartnerClifford
/-! Actual linearized scalar→fermion supersymmetry on round
AdS5×S5. P=(i/(2 Imτ₀)) dδτ is a small fluctuation; its
covariant derivative is a symmetric Hessian and vanishing
Lorentz trace is the massless scalar equation (source Eq2.1,
2.4, 2.6 of hep-th/0510125, G3=0 and constant τ₀).
The packed covariant jets below are the product-rule
derivatives of the genuine IIB δλ. Their equations use the
already normalized physical F5 rather than a fitted mass. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin
set_option backward.isDefEq.respectTransparency false
lemma hessAct(h:Fin 5→Fin 5→ℂ)(sym:∀i j,h i j=h j i)(w:V16):
 (∑i:Fin 5,ag i *ᵥ (slashA (h i) *ᵥ w))=traceH h • w:=by
 simp_rw [Matrix.mulVec_mulVec]
 rw [←Matrix.sum_mulVec]
 have E:(∑i:Fin 5,ag i*slashA (h i))=traceH h • (1:M16):=by
  unfold slashA
  simp_rw [Finset.mul_sum,mul_smul_comm]
  exact symmetric_Hessian h sym
 rw [E,Matrix.smul_mulVec,Matrix.one_mulVec]
lemma killAct(p:Fin 5→ℂ)(w:V16):
 (∑i:Fin 5,ag i *ᵥ (slashA p *ᵥ (agL i *ᵥ w)))=(-3:ℂ) • (slashA p *ᵥ w):=by
 simp_rw [Matrix.mulVec_mulVec]
 rw [←Matrix.sum_mulVec]
 have E:(∑i:Fin 5,ag i*(slashA p*agL i))=(-3:ℂ) • slashA p:=by
  unfold slashA
  simp_rw [←mul_assoc,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
  rw [Finset.sum_comm]
  simp only [show ∀i:Fin 5,aK (ga i)=ag i from fun i=>rfl]
  simp_rw [←Finset.smul_sum,sandwich5,smul_smul]
  rw [Finset.smul_sum]
  simp only [smul_smul,mul_comm]
 rw [E,Matrix.smul_mulVec]
lemma sphere_slash_comm(p:Fin 5→ℂ)(j:Fin 5):
 sg j*slashA p=slashA p*sg j:=by
 unfold slashA
 simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
 apply Finset.sum_congr rfl;intro i _
 change p i • (sg j * ag i)=p i • (ag i * sg j)
 rw [ag_sg_comm i j]
lemma sphereAct(p:Fin 5→ℂ)(w:V16):
 (∑i:Fin 5,sg i *ᵥ (slashA p *ᵥ (sg i *ᵥ w)))=(5:ℂ) • (slashA p *ᵥ w):=by
 simp_rw [Matrix.mulVec_mulVec]
 have E(i:Fin 5):sg i*(slashA p*sg i)=slashA p:=by
  rw [←mul_assoc,sphere_slash_comm,mul_assoc,sg_square,mul_one]
 simp only [E,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
 rw [←Nat.cast_smul_eq_nsmul ℂ]
 norm_num
def AImageJet(L:ℝ)(p:Fin 5→ℂ)(h:Fin 5→Fin 5→ℂ)(w:V16)(i:Fin 5):V16:=
 Complex.I • (slashA (h i) *ᵥ w+slashA p *ᵥ ccA L i w)
def SImageJet(L:ℝ)(p:Fin 5→ℂ)(w:V16)(j:Fin 5):V16:=
 Complex.I • (slashA p *ᵥ ccS L j w)
theorem image_A_eq(L:ℝ)(p:Fin 5→ℂ)(h:Fin 5→Fin 5→ℂ)(w:V16)
 (sym:∀i j,h i j=h j i)(trace0:traceH h=0):
 (∑i,ag i *ᵥ AImageJet L p h w i)=(3/(2*(L:ℂ))) • lambdaImage p w:=by
 have C (i:Fin 5):ag i *ᵥ (slashA p *ᵥ ccA L i w)=
  (-(1/(2*(L:ℂ)))) • (ag i *ᵥ (slashA p *ᵥ (agL i *ᵥ w))):=by
   unfold ccA
   change ag i *ᵥ (slashA p *ᵥ ((-(1/(2*(L:ℂ)))) • (agL i *ᵥ w)))=_
   rw [Matrix.mulVec_smul,Matrix.mulVec_smul]
 unfold AImageJet lambdaImage
 simp_rw [Matrix.mulVec_smul,Matrix.mulVec_add,C,←Finset.smul_sum,Finset.sum_add_distrib]
 rw [hessAct h sym w,trace0,zero_smul,zero_add]
 rw [←Finset.smul_sum,killAct]
 module
theorem image_S_eq(L:ℝ)(p:Fin 5→ℂ)(w:V16):
 (∑i,sg i *ᵥ SImageJet L p w i)=(5*Complex.I/(2*(L:ℂ))) • lambdaImage p w:=by
 unfold SImageJet ccS lambdaImage
 simp_rw [show ∀i:Fin 5,sK (τ i)=sg i from fun i=>rfl,Matrix.mulVec_smul,←Finset.smul_sum]
 rw [sphereAct]
 module
lemma GA_right_vec(i:Fin 5)(v:V16):GA i *ᵥ right v=left (ag i *ᵥ v):=by
 ext p;rcases p with p|p<;>simp [GA,oddA,ag,right,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
lemma GS_right_vec(i:Fin 5)(v:V16):GS i *ᵥ right v=Complex.I • left (sg i *ᵥ v):=by
 ext p;rcases p with p|p<;>simp [GS,oddS,sg,right,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,smul_eq_mul,mul_assoc,←Finset.mul_sum]
lemma left_sum_general {ι:Type*}(s:Finset ι)(v:ι→V16):
 left (∑i∈s,v i)=∑i∈s,left (v i):=by
 ext p;rcases p with p|p<;>simp [left,Finset.sum_apply]
lemma rr_right_vec(v:V16):rrUnit *ᵥ right v= -left v:=by
 rw [rrUnit_exact]
 ext p;rcases p with p|p<;>simp [right,left,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply]
def physicalTenDilatino(L:ℝ)(v:V16)(A S:Fin 5→V16):V32:=
 (∑i,GA i *ᵥ right (A i))+
 (∑j,GS j *ᵥ right (S j))-rrPhysical (4/L) *ᵥ right v
theorem linearized_dilatino_image{L:ℝ}(hL:0<L)(p:Fin 5→ℂ)(h:Fin 5→Fin 5→ℂ)
 (v:V16)(sym:∀i j,h i j=h j i)(trace0:traceH h=0):
 physicalTenDilatino L (lambdaImage p (majorana16 v))
   (AImageJet L p h (majorana16 v)) (SImageJet L p (majorana16 v))=0:=by
 unfold physicalTenDilatino
 rw [rr_physical_normalized hL,Matrix.smul_mulVec,rr_right_vec]
 simp_rw [GA_right_vec,GS_right_vec,←Finset.smul_sum,←left_sum_general]
 rw [image_A_eq L p h _ sym trace0,image_S_eq,left_smul,left_smul]
 have E:(3/(2*(L:ℂ)))+Complex.I*(5*Complex.I/(2*(L:ℂ)))+1/(L:ℂ)=0:=by
  field_simp [show (L:ℂ)≠0 by exact_mod_cast hL.ne']
  linear_combination 5*Complex.I_mul_I
 simp only [smul_neg,sub_neg_eq_add,smul_smul,←add_smul,E,zero_smul]
#print axioms hessAct
#print axioms killAct
#print axioms image_A_eq
#print axioms image_S_eq
#print axioms linearized_dilatino_image
end AdS5CFT4.SUSY.IIBSpin
