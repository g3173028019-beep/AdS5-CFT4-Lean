import AdS5CFT4.SUSY.AdSKillingBilinearConformal
/-! Mixed radial-chirality polarized bilinear: actual dilatation
and Lorentz rotations, in the same normalization as the geometric
Kosmann action. Finite linear combinations yield the mixed current;
no global group reconstruction or closure of fermion field equations. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Kosmann
open SpinBilinear
def scalarPair(a d:V4):ℂ:=pair a d diracH
def lorentzPair(a d:V4)(i j:Fin 4):ℂ:=pair a d (diracH*lorentzSpin i j)
def mixedD(L:ℝ)(a d:V4):ℂ:= -(scalarPair a d)/(L:ℂ)
def mixedL(L:ℝ)(a d:V4)(i j:Fin 4):ℂ:=
 -((η i.castSucc:ℂ)*(η j.castSucc:ℂ)/(L:ℂ))*lorentzPair a d i j
lemma mixedL_anti(L:ℝ)(a d:V4)(i j:Fin 4):mixedL L a d i j= -mixedL L a d j i:=by
 have E:lorentzSpin i j= -lorentzSpin j i:=by unfold lorentzSpin;module
 unfold mixedL lorentzPair
 rw [E,mul_neg,pair_neg]
 ring
lemma raw_mixed_boundary(a d:V4)(x:Boundary){z:ℝ}(hz:0<z)(i:Fin 4)
 (ha:rGamma *ᵥ a=a)(hd:rGamma *ᵥ d= -d):
 rawField a 0 0 d x z i.castSucc= -(1/(z:ℂ))*pair a d (diracH*slashB x*gLower i.castSucc):=by
 unfold rawField wave
 simp only [smul_zero,zero_add,bx_zero,add_zero]
 -- Polarization against the negative branch: only the boundary gamma
 -- pairing of bx x a and d survives.
 unfold aCurrent
 simp_rw [pair_left_add,RCLike.real_smul_eq_coe_smul (K:=ℂ),
    pair_left_smul,pair_right_smul,star_real_algebra]
 simp only [show algebraMap ℝ ℂ (z^(1/2:ℝ))=((z^(1/2:ℝ):ℝ):ℂ) from rfl,
   show algebraMap ℝ ℂ (z^(-1/2:ℝ))=((z^(-1/2:ℝ):ℝ):ℂ) from rfl]
 have N:pair a d (diracH*gLower i.castSucc)=0:=current_plus_minus a d i ha hd
 simp only [N,mul_zero,zero_add]
 rw [←mul_assoc,rpow_neg_square hz,←slashB_vec,left_mul,←mul_assoc,slashB_adj,neg_mul,pair_neg]
 ring
lemma raw_mixed_radial(a d:V4)(x:Boundary){z:ℝ}(hz:0<z)
 (ha:rGamma *ᵥ a=a)(hd:rGamma *ᵥ d= -d):
 rawField a 0 0 d x z rid= -scalarPair a d:=by
 unfold rawField wave
 simp only [smul_zero,zero_add,bx_zero,add_zero]
 unfold aCurrent
 simp_rw [pair_left_add,RCLike.real_smul_eq_coe_smul (K:=ℂ),
    pair_left_smul,pair_right_smul,star_real_algebra]
 simp only [show algebraMap ℝ ℂ (z^(1/2:ℝ))=((z^(1/2:ℝ):ℝ):ℂ) from rfl,
   show algebraMap ℝ ℂ (z^(-1/2:ℝ))=((z^(-1/2:ℝ):ℝ):ℂ) from rfl]
 have N:pair (bx x a) d (diracH*gLower rid)=0:=current_rad_minus _ _ (bx_flip x a ha) hd
 simp only [N,mul_zero,add_zero]
 rw [←mul_assoc,rpow_pos_neg hz,one_mul,lower_radial,←right_mul,hd,
     show -d=(-1:ℂ) • d by ext i;simp,pair_right_smul]
 unfold scalarPair
 ring
lemma mixed_pair_read(a d:V4)(i j:Fin 4):
 pair a d (diracH*gLower i.castSucc*gLower j.castSucc)=
 metricDelta i j*scalarPair a d+2*lorentzPair a d i j:=by
 rw [mul_assoc,lower_pair_forward,mul_add,mul_smul_comm,mul_smul_comm,mul_one,pair_add,pair_smul,pair_smul]
 rfl
lemma mixed_slash_read(a d:V4)(x:Boundary)(j:Fin 4):
 pair a d (diracH*slashB x*gLower j.castSucc)=
  (x j:ℂ)*(η j.castSucc:ℂ)*scalarPair a d+2*∑i:Fin 4,(x i:ℂ)*lorentzPair a d i j:=by
 unfold slashB gammaX
 rw [Fin.sum_univ_castSucc]
 simp only [point_x,show Fin.last 4=rid from rfl,point_rad,Complex.ofReal_zero,zero_smul,add_zero,
    Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,pair_sum,pair_smul,mixed_pair_read,
    mul_add,Finset.sum_add_distrib]
 have H:(∑i:Fin 4,(x i:ℂ)*(metricDelta i j*scalarPair a d))=
    (x j:ℂ)*(η j.castSucc:ℂ)*scalarPair a d:=by
    simp [metricDelta,mul_ite,ite_mul,mul_assoc]
 rw [H]
 have E:(∑i:Fin 4,(x i:ℂ)*(2*lorentzPair a d i j))=∑i:Fin 4,2*((x i:ℂ)*lorentzPair a d i j):=by
   apply Finset.sum_congr rfl;intro i hi;ring
 rw [E]
#print axioms raw_mixed_boundary
#print axioms raw_mixed_radial
#print axioms mixed_slash_read
end AdS5CFT4.SUSY.IIBSpin.Kosmann
