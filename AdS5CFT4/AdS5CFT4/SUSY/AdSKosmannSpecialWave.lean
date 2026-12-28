import AdS5CFT4.SUSY.AdSKosmannClifford
/-! Full-patch special conformal action on the genuine KSE wave.
The independently measured lift of the vector field acts on the
two radial-chirality seeds without any position-dependent residue. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Kosmann
lemma bx_addVec(x:Boundary)(a b:V4):bx x (a+b)=bx x a+bx x b:=by
 simp [bx,Matrix.mulVec_add,smul_add,Finset.sum_add_distrib]
lemma bx_linear_coord(x y:Boundary)(c d:ℝ)(a:V4):
 bx (c • x-d • y) a=c • bx x a-d • bx y a:=by
 unfold bx
 simp [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,sub_smul,Finset.sum_sub_distrib,
       Finset.smul_sum,smul_smul,mul_assoc]
lemma qSquare_split(x:Boundary)(z:ℝ):
 qSquare (point x z)=qSquare (point x 0)+z^2:=by
 have H(t:ℝ):qSquare (point x t)=(∑i:Fin 4,η i.castSucc*(x i)^2)+t^2:=by
  unfold qSquare
  rw [Fin.sum_univ_castSucc]
  simp [point_x,point_rad,show Fin.last 4=rid from rfl,eta_radial]
 rw [H,H]
 ring
lemma bx_twice(x:Boundary)(a:V4):bx x (bx x a)=qSquare (point x 0) • a:=by
 have H:=congrArg (fun G:M=>G *ᵥ a) (gamma_square (point x 0))
 simp only [←Matrix.mulVec_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
            gammaX_point_vec,zero_smul,add_zero] at H
 rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
 exact H
lemma bx_swap(i:Fin 4)(x:Boundary)(v:V4):
 gLower i.castSucc *ᵥ bx x v+bx x (gLower i.castSucc *ᵥ v)=
 (2*η i.castSucc*x i:ℝ) • v:=by
 have H:=congrArg (fun G:M=>G *ᵥ v) (gamma_swap i (point x 0))
 simp only [Matrix.add_mulVec,←Matrix.mulVec_mulVec,Matrix.smul_mulVec,
     Matrix.one_mulVec,gammaX_point_vec,zero_smul,add_zero,point_x] at H
 rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
 push_cast;exact H
lemma special_direction_split(i:Fin 4)(x:Boundary)(z:ℝ)(a b:V4):
 waveDirection a b x z (special i (point x z))=
 (2*η i.castSucc*x i:ℝ) • waveDirection a b x z (dilatation x z)-
 qSquare (point x z) • waveDirection a b x z (translation i):=by
 have H:xPart (special i (point x z))=(2*η i.castSucc*x i:ℝ) • x-
     qSquare (point x z) • eaxis i:=by
  ext j;simp [xPart,special,point_x,de,eaxis]
 rw [waveDirection,waveDirection,waveDirection,special_rad,H,bx_linear_coord,
     dilatation_rad,dilatation_part,translation_rad,translation_part]
 simp only [smul_add,smul_sub,smul_smul,zero_smul,zero_add]
 module
theorem special_lift {L z:ℝ}(hL:0<L)(hz:0<z)(i:Fin 4)(x:Boundary)(a b:V4)
 (ha:rGamma *ᵥ a=a)(hb:rGamma *ᵥ b= -b):
 actualLie L z (special i (point x z)) (sJet i (point x z)) (wave a b x z)
   (waveDirection a b x z (special i (point x z)))=
 wave (-(gLower i.castSucc *ᵥ b)) 0 x z:=by
 have HD:=dilatation_lift hL hz x a b
 rw [actualLie_read hL hz,dilatation_spin,Matrix.zero_mulVec,add_zero] at HD
 have HP:=translation_lift hL hz x a b i
 rw [actualLie_read hL hz,translation_spin,Matrix.zero_mulVec,add_zero] at HP
 rw [actualLie_read hL hz,special_direction_split,HD,HP]
 have S:coordSpin (sJet i (point x z))=
  gLower i.castSucc*gammaX (point x z)-(η i.castSucc*x i:ℝ) • (1:M):=by
  rw [special_spin,point_x,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
  push_cast;rfl
 rw [qSquare_split]
 rw [S,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
     ←Matrix.mulVec_mulVec,gammaX_point_vec]
 have F:bx x (-(gLower i.castSucc *ᵥ b))= -(bx x (gLower i.castSucc *ᵥ b)):=by
  simpa only [neg_one_smul] using (bx_smul x (gLower i.castSucc *ᵥ b) (-1))
 simp only [wave,bx_zero,bx_addVec,bx_smul,F,zero_add,add_zero,zero_smul,
   Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_neg,ha,hb,bx_flip x a ha,
   bx_twice,smul_neg,smul_add,smul_sub,smul_smul]
 have E:z*z^(-1/2:ℝ)=z^(1/2:ℝ):=by
  simpa only [show ((1/2:ℝ)-1)=-1/2 by ring] using zrpow_shift hz (1/2)
 rw [←E]
 have H:gLower i.castSucc *ᵥ bx x b=
    (2*η i.castSucc*x i:ℝ) • (gLower i.castSucc *ᵥ (0:V4)+b)-bx x (gLower i.castSucc *ᵥ b):=by
  simp only [Matrix.mulVec_zero,zero_add]
  rw [←bx_swap i x b];abel
 simp only [Matrix.mulVec_zero,zero_add] at H
 rw [H]
 simp only [smul_sub,smul_smul]
 module
#print axioms bx_twice
#print axioms bx_swap
#print axioms special_lift
end AdS5CFT4.SUSY.IIBSpin.Kosmann
