import AdS5CFT4.SUSY.AdSKosmannPhysicalSeed
import AdS5CFT4.SUSY.SchurKillingTenProductVectors
/-! Actual coordinate components of the previously checked Killing
spinor bilinear. Keep the complex polarization until the physical
real-part projection, and retain the true coframe factor z/L. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Kosmann
open SpinBilinear
def coordBilinear(L:ℝ)(a b c d:V4)(x:Boundary)(z:ℝ)(j:Fin 5):ℂ:=
 ((z/L*η j:ℝ):ℂ)*rawField a b c d x z j
def physicalCoordinate(L:ℝ)(a b c d:V4)(x:Boundary)(z:ℝ)(j:Fin 5):ℝ:=
 (z/L)*η j*realField a b c d x z j
theorem physical_coordinate_read(L:ℝ)(a b c d:V4)(x:Boundary)(z:ℝ)(j:Fin 5):
 physicalCoordinate L a b c d x z j=(-Complex.I*coordBilinear L a b c d x z j).re:=by
 unfold physicalCoordinate coordBilinear realField
 rw [show -Complex.I*(((z/L*η j:ℝ):ℂ)*rawField a b c d x z j)=
  ((z/L*η j:ℝ):ℂ)*(-Complex.I*rawField a b c d x z j) by ring]
 simp [Complex.mul_re]
lemma rpow_neg_square {z:ℝ}(hz:0<z):
 ((z^(-1/2:ℝ):ℝ):ℂ)*((z^(-1/2:ℝ):ℝ):ℂ)=1/(z:ℂ):=by
 have H:z^(-1/2:ℝ)*z^(-1/2:ℝ)=1/z:=by
  rw [←Real.rpow_add hz,show (-1/2:ℝ)+(-1/2)=(-1) by ring,Real.rpow_neg_one,one_div]
 exact_mod_cast H
lemma rpow_pos_square {z:ℝ}(hz:0<z):
 ((z^(1/2:ℝ):ℝ):ℂ)*((z^(1/2:ℝ):ℝ):ℂ)=(z:ℂ):=by
 have H:z^(1/2:ℝ)*z^(1/2:ℝ)=z:=by
  rw [←Real.rpow_add hz,show (1/2:ℝ)+(1/2)=1 by ring,Real.rpow_one]
 exact_mod_cast H
lemma rpow_pos_neg {z:ℝ}(hz:0<z):
 ((z^(1/2:ℝ):ℝ):ℂ)*((z^(-1/2:ℝ):ℝ):ℂ)=1:=by
 have H:z^(1/2:ℝ)*z^(-1/2:ℝ)=1:=by rw [←Real.rpow_add hz];norm_num
 exact_mod_cast H
lemma current_rad_plus(u v:V4)(hu:rGamma *ᵥ u=u)(hv:rGamma *ᵥ v=v):aCurrent u v rid=0:=by
 rw [aCurrent,lower_radial,←right_mul,hv,lorentz_Hnull_plus _ _ hu hv]
lemma current_rad_minus(u v:V4)(hu:rGamma *ᵥ u= -u)(hv:rGamma *ᵥ v= -v):aCurrent u v rid=0:=by
 rw [aCurrent,lower_radial,←right_mul,hv]
 rw [show -v=(-1:ℂ) • v by ext i;simp,pair_right_smul,lorentz_Hnull_minus _ _ hu hv,mul_zero]
lemma raw_P(b d:V4)(x:Boundary){z:ℝ}(hz:0<z)(j:Fin 5):
 rawField 0 b 0 d x z j=(1/(z:ℂ))*aCurrent b d j:=by
 unfold rawField wave
 simp only [smul_zero,zero_add,bx_zero,add_zero,aCurrent,
   RCLike.real_smul_eq_coe_smul (K:=ℂ),pair_left_smul,pair_right_smul,star_real_algebra]
 rw [show algebraMap ℝ ℂ (z^(-1/2:ℝ))=((z^(-1/2:ℝ):ℝ):ℂ) from rfl,←mul_assoc]
 exact congrArg (fun w:ℂ=>w*pair b d (diracH*gLower j)) (rpow_neg_square hz)
def seedPcoef(L:ℝ)(b d:V4)(i:Fin 4):ℂ:=((η i.castSucc/L:ℝ):ℂ)*aCurrent b d i.castSucc
theorem poincare_bilinear {L z:ℝ}(hL:0<L)(hz:0<z)(x:Boundary)(b d:V4)
 (hb:rGamma *ᵥ b= -b)(hd:rGamma *ᵥ d= -d)(j:Fin 5):
 coordBilinear L 0 b 0 d x z j=∑i:Fin 4,seedPcoef L b d i*(translation i j:ℂ):=by
 rw [coordBilinear,raw_P b d x hz]
 have E:((z/L*η j:ℝ):ℂ)*(1/(z:ℂ))=((η j/L:ℝ):ℂ):=by
  push_cast
  field_simp [show (z:ℂ)≠0 by exact_mod_cast hz.ne',show (L:ℂ)≠0 by exact_mod_cast hL.ne']
  <;> ring
 rw [←mul_assoc,E]
 refine Fin.lastCases ?_ (fun i=>?_) j
 · rw [show Fin.last 4=rid from rfl,current_rad_minus _ _ hb hd]
   simp [translation_rad]
 · have H(i k:Fin 4):translation i k.castSucc=if k=i then 1 else 0:=by simp [translation,de]
   simp_rw [H]
   rw [show (∑k:Fin 4,seedPcoef L b d k*((if i=k then 1 else 0:ℝ):ℂ))=
     ∑k:Fin 4,if i=k then seedPcoef L b d k else 0 by
      apply Finset.sum_congr rfl;intro k hk;by_cases H:i=k <;>simp [H]]
   simp [seedPcoef]
#print axioms physical_coordinate_read
#print axioms raw_P
#print axioms poincare_bilinear
end AdS5CFT4.SUSY.IIBSpin.Kosmann
