import AdS5CFT4.Protected.GravitinoCurvatureClifford
import AdS5CFT4.Protected.GravitinoFrameConnection
import Mathlib.Analysis.Calculus.Deriv.Inv
/-! Actual spin curvature of the independently verified Lorentz
AdS5 Poincare coframe. The derivative of the original spin
connection is taken with respect to the actual radial coordinate.
This supplies the curvature term in the selected massless
Rarita–Schwinger gauge variation. -/
noncomputable section
namespace AdS5CFT4.Protected.Gravitino
open AdS5CFT4.SUSY.IIBSpin Matrix Finset Complex
open Real
open scoped BigOperators
lemma down_down_anti(a b:I)(h:a≠b):gLower a*gLower b= -(gLower b*gLower a):=by
 simp only [down_C,smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [ga_anti a b h,smul_neg,mul_comm (η a:ℂ) (η b:ℂ)]
lemma conn_derivative_boundary(z:ℝ)(hz:z≠0)(b:I)(h:b≠rid)(i j:AdS5CFT4.SUSY.SchurKK.Spin):
 HasDerivAt (fun t:ℝ=>conn t b i j) ((1/(2*(z:ℂ)^2))*(gLower b*rGamma) i j) z:=by
 have E:(fun t:ℝ=>conn t b i j)=fun t:ℝ=>(-1/(2*t):ℝ) • (gLower b*rGamma) i j:=by
   funext t
   rw [conn_boundary t b h];simp [Matrix.smul_apply]
 rw [E]
 have D:HasDerivAt (fun t:ℝ=> -1/(2*t)) (1/(2*z^2)) z:=by
   convert (hasDerivAt_const z (-1:ℝ)).fun_div ((hasDerivAt_id' z).const_mul 2) (by exact mul_ne_zero (by norm_num) hz) using 1 <;>field_simp [hz] <;>ring
 have F:(1/(2*z^2):ℝ) • (gLower b*rGamma) i j=(1/(2*(z:ℂ)^2))*(gLower b*rGamma) i j:=by
   rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_eq_mul];push_cast;rfl
 rw [←F]
 exact D.smul_const ((gLower b*rGamma) i j)
def connPartial(z:ℝ)(a b:I):M:=fun i j=>if a=rid then deriv (fun t=>conn t b i j) z else 0
lemma connPartial_radial(z:ℝ)(a:I):connPartial z a rid=0:=by
 ext i j
 simp [connPartial,conn_radial]
lemma connPartial_boundary(z:ℝ)(hz:z≠0)(a b:I)(h:b≠rid):
 connPartial z a b=if a=rid then (1/(2*(z:ℂ)^2)) • (gLower b*rGamma) else 0:=by
 ext i j
 by_cases H:a=rid <;> simp [connPartial,H,(conn_derivative_boundary z hz b h i j).deriv,Matrix.smul_apply]
def spinCurvCoord(z:ℝ)(a b:I):M:=connPartial z a b-connPartial z b a+
 conn z a*conn z b-conn z b*conn z a
theorem original_spin_curvature(z:ℝ)(hz:z≠0)(a b:I):
 spinCurvCoord z a b=if a=b then 0 else (-1/(2*(z:ℂ)^2)) • (gLower a*gLower b):=by
 by_cases H:a=b
 · subst b;simp [spinCurvCoord]
 unfold spinCurvCoord
 rw [if_neg H]
 by_cases A:a=rid
 · subst a
   have B:b≠rid:=Ne.symm H
   rw [connPartial_boundary z hz rid b B,if_pos rfl,connPartial_radial,conn_radial,mul_zero,zero_mul,sub_zero,add_zero,sub_zero,lower_radial]
   rw [r_down_anti b B,smul_neg,←neg_smul]
   congr 1;ring
 by_cases B:b=rid
 · subst b
   rw [connPartial_radial,connPartial_boundary z hz rid a A,if_pos rfl,conn_radial,mul_zero,zero_mul,zero_sub,add_zero,sub_zero,lower_radial,←neg_smul]
   congr 1;ring
 rw [connPartial_boundary z hz a b B,connPartial_boundary z hz b a A,if_neg A,if_neg B,conn_boundary z a A,conn_boundary z b B,sub_self,zero_add]
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
 have E(i j:I)(h:j≠rid):(gLower i*rGamma)*(gLower j*rGamma)= -(gLower i*gLower j):=by
   calc _=gLower i*(rGamma*gLower j)*rGamma:=by noncomm_ring
        _= -(gLower i*gLower j*(rGamma*rGamma)):=by rw [r_down_anti j h];noncomm_ring
        _=_:=by rw [r_square,mul_one]
 rw [E a b B,E b a A,down_down_anti b a (Ne.symm H),neg_neg,smul_neg]
 have K: -((-1/(2*(z:ℂ)))*(-1/(2*(z:ℂ))))-((-1/(2*(z:ℂ)))*(-1/(2*(z:ℂ))))=(-1/(2*(z:ℂ)^2)):=by
   field_simp [(show (z:ℂ)≠0 by exact_mod_cast hz)] <;>ring
 rw [←neg_smul,←sub_smul,K]
def spinCurvFrame(L z:ℝ)(a b:I):M:=((z/L:ℝ)^2:ℝ) • spinCurvCoord z a b
theorem actual_frame_curvature{L z:ℝ}(hL:0<L)(hz:0<z)(a b:I):
 spinCurvFrame L z a b=if a=b then 0 else (-1/(2*(L:ℂ)^2)) • (gLower a*gLower b):=by
 unfold spinCurvFrame
 rw [original_spin_curvature z hz.ne']
 by_cases H:a=b
 · simp [H]
 · rw [if_neg H,if_neg H,RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul]
   have E:(((z/L)^2:ℝ):ℂ)*(-1/(2*(z:ℂ)^2))=(-1/(2*(L:ℂ)^2)):=by
     rw [Complex.ofReal_pow,Complex.ofReal_div]
     field_simp [(show (L:ℂ)≠0 by exact_mod_cast hL.ne'),(show (z:ℂ)≠0 by exact_mod_cast hz.ne')] <;>ring
   exact congrArg (fun c:ℂ=>c • (gLower a*gLower b)) E
end AdS5CFT4.Protected.Gravitino
#print axioms AdS5CFT4.Protected.Gravitino.original_spin_curvature
#print axioms AdS5CFT4.Protected.Gravitino.actual_frame_curvature
