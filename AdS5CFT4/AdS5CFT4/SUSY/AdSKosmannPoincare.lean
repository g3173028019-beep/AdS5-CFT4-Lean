import AdS5CFT4.SUSY.AdSKosmannActual
/-! Actual translation and dilatation Killing vectors of Lorentzian
AdS Poincare patch, their derivatives and Kosmann lift on true KSE
waves, in the coordinate frame of the already checked connection. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Kosmann
def translation(i:Fin 4):XVec:=fun a=>de a i.castSucc
def dilatation(x:Boundary)(z:ℝ):XVec:=point x z
def pJet:JMat:=fun _ _=>0
def dJet:JMat:=de
theorem translation_jet(i:Fin 4)(a b:Fin 5):
 HasDerivAt (fun _t:ℝ=>translation i b) (pJet a b) 0:=hasDerivAt_const 0 _
theorem dilatation_jet(x:Boundary)(z:ℝ)(a b:Fin 5):
 HasDerivAt (fun t:ℝ=>dilatation x z b+t*de a b) (dJet a b) 0:=by
 simpa [dJet] using (((hasDerivAt_id' (0:ℝ)).mul_const (de a b)).const_add (dilatation x z b))
lemma translation_rad(i:Fin 4):translation i rid=0:=by
 simp [translation,de,Ne.symm (boundary_ne i)]
lemma translation_part(i:Fin 4):xPart (translation i)=eaxis i:=by
 ext j;simp [xPart,translation,de,eaxis]
lemma dilatation_rad(x:Boundary)(z:ℝ):dilatation x z rid=z:=rfl
lemma dilatation_part(x:Boundary)(z:ℝ):xPart (dilatation x z)=x:=by ext i;exact point_x x z i
lemma delta_metric(a b:Fin 5):η b*de a b=η a*de b a:=by
 by_cases E:a=b
 · subst b;rfl
 · simp [de,E,Ne.symm E]
theorem translation_killing {L z:ℝ}(hL:0<L)(hz:0<z)(i:Fin 4)(a b:Fin 5):
 covX L z (translation i) pJet a b+covX L z (translation i) pJet b a=0:=by
 rw [killing_read hL hz,translation_rad]
 simp [pJet]
theorem dilatation_killing {L z:ℝ}(hL:0<L)(hz:0<z)(x:Boundary)(a b:Fin 5):
 covX L z (dilatation x z) dJet a b+covX L z (dilatation x z) dJet b a=0:=by
 rw [killing_read hL hz,dilatation_rad,dJet,←delta_metric]
 field_simp
 linear_combination -2*delta_metric a b
lemma translation_spin:coordSpin pJet=0:=by simp [coordSpin,coordSkew,spinSkew,pJet]
lemma dilatation_spin:coordSpin dJet=0:=by
 have H(a b:Fin 5):coordSkew dJet a b=0:=by
  rw [coordSkew,dJet,delta_metric,sub_self]
 simp [coordSpin,spinSkew,H]
lemma bx_axis(i:Fin 4)(a:V4):bx (eaxis i) a=gLower i.castSucc *ᵥ a:=by simp [bx,eaxis,ite_smul]
lemma bx_smul(x:Boundary)(a:V4)(c:ℝ):bx x (c • a)=c • bx x a:=by
 unfold bx
 simp_rw [Matrix.mulVec_smul,Finset.smul_sum,smul_smul,mul_comm]
lemma bx_zero(x:Boundary):bx x 0=0:=by simp [bx]
theorem translation_lift {L z:ℝ}(hL:0<L)(hz:0<z)(x:Boundary)(a b:V4)(i:Fin 4):
 actualLie L z (translation i) pJet (wave a b x z)
   (waveDirection a b x z (translation i))=wave 0 (gLower i.castSucc *ᵥ a) x z:=by
 rw [actualLie_read hL hz,translation_spin,Matrix.zero_mulVec,add_zero,waveDirection,
     translation_rad,translation_part,bx_axis,wave,bx_zero]
 simp
lemma zrpow_shift {z:ℝ}(hz:0<z)(q:ℝ):z*z^(q-1)=z^q:=by
 nth_rw 1 [←Real.rpow_one z]
 rw [←Real.rpow_add hz];congr 1;ring
theorem dilatation_lift {L z:ℝ}(hL:0<L)(hz:0<z)(x:Boundary)(a b:V4):
 actualLie L z (dilatation x z) dJet (wave a b x z)
   (waveDirection a b x z (dilatation x z))=wave ((1/2:ℝ) • a) ((-1/2:ℝ) • b) x z:=by
 rw [actualLie_read hL hz,dilatation_spin,Matrix.zero_mulVec,add_zero,waveDirection,
     dilatation_rad,dilatation_part,dRad,wave,bx_smul]
 simp only [smul_add,smul_smul]
 rw [show z*(1/2*z^((1/2:ℝ)-1))=(1/2)*z^(1/2:ℝ) by rw [←mul_assoc,mul_comm z, mul_assoc,zrpow_shift hz],
     show z*(-1/2*z^((-1/2:ℝ)-1))=(-1/2)*z^(-1/2:ℝ) by rw [←mul_assoc,mul_comm z,mul_assoc,zrpow_shift hz]]
 module
theorem translation_seed_chiral(i:Fin 4)(a:V4)(ha:rGamma *ᵥ a=a):
 rGamma *ᵥ (gLower i.castSucc *ᵥ a)= -(gLower i.castSucc *ᵥ a):=flip_action i a ha
#print axioms translation_jet
#print axioms dilatation_jet
#print axioms translation_killing
#print axioms dilatation_killing
#print axioms translation_lift
#print axioms dilatation_lift
end AdS5CFT4.SUSY.IIBSpin.Kosmann
