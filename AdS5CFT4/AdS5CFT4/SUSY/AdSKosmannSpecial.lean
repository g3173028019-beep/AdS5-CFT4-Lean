import AdS5CFT4.SUSY.AdSKosmannPoincare
/-! Genuine special conformal Killing field on the AdS Poincare
patch and its literal coordinate differentials, including the z²
term absent from the four-dimensional boundary field. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Kosmann
def qSquare(q:XVec):ℝ:=∑a:Fin 5,η a*(q a)^2
def coordinatePath(q:XVec)(a:Fin 5)(t:ℝ):XVec:=fun b=>q b+t*de a b
lemma coordinate_jet(q:XVec)(a b:Fin 5):
 HasDerivAt (fun t:ℝ=>coordinatePath q a t b) (de a b) 0:=by
 simpa [coordinatePath] using (((hasDerivAt_id' (0:ℝ)).mul_const (de a b)).const_add (q b))
lemma qSquare_jet(q:XVec)(a:Fin 5):
 HasDerivAt (fun t:ℝ=>qSquare (coordinatePath q a t)) (2*η a*q a) 0:=by
 have H(b:Fin 5):HasDerivAt (fun t:ℝ=>η b*(coordinatePath q a t b)^2)
   (η b*(2*q b*de a b)) 0:=by
   convert ((coordinate_jet q a b).pow 2).const_mul (η b) using 1
   simp [coordinatePath]
 have E:(∑b:Fin 5,η b*(2*q b*de a b))=2*η a*q a:=by
  simp [de,mul_ite,ite_mul,Finset.sum_ite_eq,Finset.sum_ite_eq',mul_assoc,mul_left_comm,mul_comm]
 rw [←E]
 exact HasDerivAt.fun_sum (fun b _=>H b)
def special(i:Fin 4)(q:XVec):XVec:=
 fun b=>2*η i.castSucc*q i.castSucc*q b-qSquare q*de b i.castSucc
def sJet(i:Fin 4)(q:XVec):JMat:=
 fun a b=>2*η i.castSucc*(de a i.castSucc*q b+q i.castSucc*de a b)-
 2*η a*q a*de b i.castSucc
theorem special_jet(i:Fin 4)(q:XVec)(a b:Fin 5):
 HasDerivAt (fun t:ℝ=>special i (coordinatePath q a t) b) (sJet i q a b) 0:=by
 unfold special sJet
 convert ((((coordinate_jet q a i.castSucc).mul (coordinate_jet q a b)).const_mul (2*η i.castSucc)).sub
   ((qSquare_jet q a).mul_const (de b i.castSucc))) using 1
 · funext t;simp only [Pi.mul_apply,Pi.sub_apply];ring
 · simp [coordinatePath] <;>ring
lemma eta_delta(a c:Fin 5):η a*de a c=η c*de a c:=by
 by_cases H:a=c
 · subst a;rfl
 · simp [de,H]
lemma special_rad(i:Fin 4)(x:Boundary)(z:ℝ):
 special i (point x z) rid=2*η i.castSucc*x i*z:=by
 simp [special,point_rad,point_x,de,Ne.symm (boundary_ne i)]
theorem special_killing {L z:ℝ}(hL:0<L)(hz:0<z)(i:Fin 4)(x:Boundary)(a b:Fin 5):
 covX L z (special i (point x z)) (sJet i (point x z)) a b+
 covX L z (special i (point x z)) (sJet i (point x z)) b a=0:=by
 rw [killing_read hL hz,special_rad]
 unfold sJet
 simp only [point_x]
 have H:2*η b*de a b*(2*η i.castSucc*x i*z)/z=
    4*η b*de a b*η i.castSucc*x i:=by field_simp <;>ring
 rw [H]
 linear_combination -2*η i.castSucc*x i*delta_metric a b-
    2*η b*point x z b*eta_delta a i.castSucc-
    2*η a*point x z a*eta_delta b i.castSucc
lemma basepoint(i:Fin 5):point 0 1 i=de i rid:=by fin_cases i <;>rfl
lemma basequad:qSquare (point 0 1)=1:=by
 simp_rw [qSquare,basepoint]
 norm_num [η,de,rid,Fin.sum_univ_succ]
lemma special_base(i:Fin 4):special i (point 0 1)= -translation i:=by
 ext b
 rw [special,basequad,point_x]
 simp [translation]
theorem special_base_spin(i:Fin 4):coordSpin (sJet i (point 0 1))=gLower i.castSucc*rGamma:=by
 have H(j:Fin 5)(h:j≠rid):ga rid*ga j= -(ga j*ga rid):=by
  have E:=gamma_anticomm j h
  change ga j*ga rid= -(ga rid*ga j) at E
  rw [E,neg_neg]
 fin_cases i <;> norm_num [coordSpin,spinSkew,coordSkew,sJet,basepoint,de,η,rid,Fin.sum_univ_succ,gLower,
   rGamma,RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_mul_assoc] <;>
   simp only [show ga (4:Fin 5)*ga 0= -(ga 0*ga 4) from H 0 (by decide),
     show ga (4:Fin 5)*ga 1= -(ga 1*ga 4) from H 1 (by decide),
     show ga (4:Fin 5)*ga 2= -(ga 2*ga 4) from H 2 (by decide),
     show ga (4:Fin 5)*ga 3= -(ga 3*ga 4) from H 3 (by decide)] <;> module
lemma special_base_direction(i:Fin 4)(a b:V4):
 waveDirection a b 0 1 (special i (point 0 1))= -(gLower i.castSucc *ᵥ a):=by
 rw [special_base,waveDirection]
 simp only [Pi.neg_apply,translation_rad,neg_zero,zero_smul,zero_add,Real.one_rpow,one_smul]
 have H:xPart (-translation i)= -eaxis i:=by
  ext j;simp [xPart,translation,eaxis,de]
 rw [H]
 unfold bx
 simp [Pi.neg_apply,neg_smul,Finset.sum_neg_distrib,bx_axis,bx,eaxis,ite_smul]
theorem special_base_lift {L:ℝ}(hL:0<L)(i:Fin 4)(a b:V4)
 (ha:rGamma *ᵥ a=a)(hb:rGamma *ᵥ b= -b):
 actualLie L 1 (special i (point 0 1)) (sJet i (point 0 1)) (wave a b 0 1)
   (waveDirection a b 0 1 (special i (point 0 1)))= -(gLower i.castSucc *ᵥ b):=by
 rw [actualLie_read hL zero_lt_one,special_base_spin,special_base_direction]
 have H:wave a b 0 1=a+b:=by simp [wave,bx]
 rw [H,←Matrix.mulVec_mulVec,Matrix.mulVec_add,ha,hb,Matrix.mulVec_add,Matrix.mulVec_neg]
 module
theorem special_seed_chiral(i:Fin 4)(b:V4)(hb:rGamma *ᵥ b= -b):
 rGamma *ᵥ (-(gLower i.castSucc *ᵥ b))= -(gLower i.castSucc *ᵥ b):=by
 rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,show rGamma*gLower i.castSucc= -(gLower i.castSucc*rGamma) by
    rw [lower_anticomm _ (boundary_ne i),neg_neg],Matrix.neg_mulVec,←Matrix.mulVec_mulVec,hb,Matrix.mulVec_neg]
 simp
#print axioms special_jet
#print axioms special_killing
#print axioms special_base_lift
#print axioms special_seed_chiral
end AdS5CFT4.SUSY.IIBSpin.Kosmann
