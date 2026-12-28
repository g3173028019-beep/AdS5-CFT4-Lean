import AdS5CFT4.Moduli.TenS5ChiralZeroJetMass
import AdS5CFT4.Moduli.RGFGPWHessian
noncomputable section
namespace AdS5CFT4.Moduli.ChiralFGPWMass
open Real Finset ChiralTTGeometry ChiralStaticAmbient
open RGWall.FGPW (R Rpos R_jet U Ux Uy Uxy Uyy V Vy Uxy_jet Uyy_jet actual_Uy Vy_jet)
open scoped BigOperators
def split24(r:ℝ)(i:Axis):ℝ:=if i=0∨i=1 then r^2 else r⁻¹
def mixedTrial:Equiv.Perm Axis:=Equiv.swap 1 3
lemma actual_split_pos(r:ℝ)(rp:0<r)(i:Axis):0<split24 r i:=by unfold split24;split <;>positivity
lemma actual_split_det(r:ℝ)(rn:r≠0):∏i:Axis,split24 r i=1:=by
 norm_num [split24,Fin.prod_univ_succ];field_simp [rn] <;>ring
lemma actual_split_mass(r:ℝ)(rn:r≠0):dynMass (split24 r) mixedTrial=r^4-4*r:=by
 unfold dynMass sI sJ W tr
 norm_num [split24,mixedTrial,Equiv.swap_apply_def,Fin.sum_univ_succ];field_simp [rn] <;>ring
/-- Actual derivative of original independent canonical potential at
χ=0, arbitrary x (not necessarily stationary). L=1. -/
theorem actual_FGPW_YHessian(x:ℝ):deriv (fun y=>deriv (V 1 x) y) 0=R x^4-4*R x:=by
 have D1:HasDerivAt (Uxy 1 x) (2/(Real.sqrt 6)*(R x^2+1/R x)) 0:=by
   unfold Uxy
   apply ((hasDerivAt_sinh (0:ℝ)).const_mul (2/(1*Real.sqrt 6)*(R x^2+1/R x))).congr_deriv
   norm_num
 have D2:HasDerivAt (Uyy 1 x) 0 0:=by
   unfold Uyy
   apply (((hasDerivAt_cosh (0:ℝ)).const_mul (R x^2-2/R x)).div_const 1).congr_deriv
   norm_num
 have hp:0<(1:ℝ):=by norm_num
 have E:(fun y=>deriv (V 1 x) y)=Vy 1 x:=funext (fun y=>(Vy_jet hp x y).deriv)
 rw [E]
 have H:HasDerivAt (Vy 1 x) (R x^4-4*R x) 0:=by
   unfold Vy
   apply ((((Uxy_jet hp x 0).fun_mul D1).fun_add ((Uyy_jet hp x 0).fun_mul D2)).fun_sub (((actual_Uy hp x 0).fun_mul (Uyy_jet hp x 0)).const_mul (2/3))).congr_deriv
   have hs:(Real.sqrt (6:ℝ))^2=6:=by norm_num
   norm_num [Ux,Uxy,Uy,Uyy,U]
   field_simp [(Rpos x).ne',(Real.sqrt_pos.mpr (by norm_num:0<(6:ℝ))).ne'] <;>ring_nf <;>try rw [hs] <;>ring
 exact H.deriv
/-- Same physical chiral mass coefficient obtained from two distinct
sources: original ten-dimensional G3 + F5 Bianchi at selected event,
and actual independent FGPW potential Hessian for all neutral x. -/
theorem actual_match(x:ℝ):dynMass (split24 (R x)) mixedTrial=deriv (fun y=>deriv (V 1 x) y) 0:=by
 rw [actual_split_mass _ (Rpos x).ne',actual_FGPW_YHessian]
/-- Actual neutral physical scalar normalization: D_i'/D_i is the
following strain for canonical x, T_i=D_i². Mixed triple has weight 0. -/
def strain24(i:Axis):ℝ:=if i=0∨i=1 then 1/Real.sqrt 6 else -1/(2*Real.sqrt 6)
lemma actual_T_xJet(x:ℝ)(i:Axis):HasDerivAt (fun X:ℝ=>split24 (R X) i) (2*split24 (R x) i*strain24 i) x:=by
 by_cases h:i=0∨i=1
 · simp only [split24,strain24,if_pos h]
   apply ((R_jet x).fun_pow 2).congr_deriv;ring
 · simp only [split24,strain24,if_neg h]
   apply ((R_jet x).inv (Rpos x).ne').congr_deriv
   field_simp [(Rpos x).ne',(Real.sqrt_pos.mpr (by norm_num:0<(6:ℝ))).ne'] <;>ring
lemma actual_canonical_strain:(∑i:Axis,(strain24 i)^2)=1/2∧sI strain24 mixedTrial=0:=by
 have hs:(Real.sqrt (6:ℝ))^2=6:=by norm_num
 constructor
 · norm_num [strain24,Fin.sum_univ_succ,div_pow,mul_pow,hs]
 · norm_num [sI,strain24,mixedTrial,Equiv.swap_apply_def]
   field_simp [(Real.sqrt_pos.mpr (by norm_num:0<(6:ℝ))).ne'] <;>ring
#print axioms actual_split_det
#print axioms actual_FGPW_YHessian
#print axioms actual_match
#print axioms actual_T_xJet
#print axioms actual_canonical_strain
end AdS5CFT4.Moduli.ChiralFGPWMass
