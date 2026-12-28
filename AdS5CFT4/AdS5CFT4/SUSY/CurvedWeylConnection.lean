import AdS5CFT4.SUSY.CurvedWeylMetricJet
import AdS5CFT4.Gauge.IIBLinearCurvatureSymmetry
/-! Actual curved Weyl connection in normal Lorentz coordinates.
The rescaled Γ itself has the flat compensator value at the
normal point, but ∂Γ retains the original arbitrary curved
metric second derivatives. Reuse the true matrix inverse and
the independently checked flat Γ/Schouten contraction. -/
noncomputable section
open Matrix Real BigOperators
namespace AdS5CFT4.SUSY.CurvedWeyl
open AdS5CFT4.Moduli.CoulombDilaton AdS5CFT4.Gauge.IIBLinear
local notation "M" => Matrix Ix Ix ℝ
def flatBase:Metric:=fun _=>η
lemma flat_smooth:Smooth1 flatBase:=by intro x a i j;exact differentiableAt_const _
lemma flat_part(x:Vec):metricPart flatBase x=0:=by
 funext a
 apply Matrix.ext
 intro i j
 simp [metricPart,flatBase]
lemma flat_smooth2:Smooth2 flatBase:=by intro x a b i j;simp_rw [flat_part];exact differentiableAt_const _
lemma flat_second(x:Vec):metricSecond flatBase x=0:=by
 funext a b
 apply Matrix.ext
 intro i j
 simp [metricSecond,flat_part]
lemma eta_squared:η*η=1:=by
 unfold η
 rw [Matrix.diagonal_mul_diagonal]
 apply Matrix.ext
 intro i j
 by_cases h:i=j
 · subst j;simp [←pow_two,sign_sq]
 · simp [h,Matrix.one_apply]
lemma eta_inverse:η⁻¹=η:=Matrix.inv_eq_right_inv eta_squared
lemma scale_eta_inverse {s:ℝ}(hs:s≠0): (s • η)⁻¹=s⁻¹ • η:=by
 apply Matrix.inv_eq_right_inv
 rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul,inv_mul_cancel₀ hs,eta_squared,one_smul]
lemma det_eta:η.det= -1:=by norm_num [η,Matrix.det_diagonal,sign,Fin.prod_univ_succ]
lemma weyl_det_nonzero(g:Metric)(u:Scalar4)(x:Vec)(base:g x=η):
 (weylMetric g u x).det≠0:=by
 rw [weylMetric,base,Matrix.det_smul,det_eta]
 exact mul_ne_zero (pow_ne_zero _ (Real.exp_ne_zero _)) (by norm_num)
lemma low_add(D E:DMat Ix)(k i j:Ix):
 low (D+E) k i j=low D k i j+low E k i j:=by
 simp [low];ring
lemma low_scale(s:ℝ)(D:DMat Ix)(k i j:Ix):
 low (s • D) k i j=s*low D k i j:=by
 simp [low];ring
lemma gamma_scale{c:ℝ}(hc:c≠0)(D:DMat Ix)(k i j:Ix):
 gamma (c • η) (c • D) k i j=gamma η D k i j:=by
 unfold gamma
 rw [scale_eta_inverse hc,eta_inverse]
 simp_rw [low_scale,Matrix.smul_apply,smul_eq_mul]
 apply Finset.sum_congr rfl
 intro l _
 field_simp [hc]
lemma gamma_flat_data(v:Vec)(k i j:Ix):
 gamma η (fun a=>(2*v a) • η) k i j=algebraΓ v k i j:=by
 unfold gamma low
 rw [eta_inverse,Finset.sum_eq_single k]
 · simp only [Matrix.smul_apply,smul_eq_mul,←flat_eq]
   have A:flat k k=sign k:=by simp [flat,δ]
   rw [A]
   simp only [algebraΓ]
   have I:=flat_raised k i
   have J:=flat_raised k j
   rw [show flat i j*sign k*v k=sign k*(v k*flat i j) by ring]
   linear_combination v j*I+v i*J
 · intro l _ hn
   simp [η,Matrix.diagonal_apply,Ne.symm hn]
 · simp
lemma flat_metricPart(u:Scalar4)(x:Vec):
 metricPart (weylMetric flatBase u) x=c u x • (fun a=>(2*u.d x a) • η):=by
 funext a
 rw [first_weyl flatBase flat_smooth u,flat_part]
 simp [flatBase]
theorem actual_flat_gamma(u:Scalar4)(x:Vec)(k i j:Ix):
 actualGamma (weylMetric flatBase u) x k i j=algebraΓ (u.d x) k i j:=by
 unfold actualGamma
 rw [flat_metricPart]
 change gamma (c u x • η) (c u x • (fun a=>(2*u.d x a) • η)) k i j=_
 rw [gamma_scale (show c u x≠0 from Real.exp_ne_zero _),gamma_flat_data]
theorem actual_flat_gammaPart(u:Scalar4)(x:Vec)(a k i j:Ix):
 actualGammaPart (weylMetric flatBase u) x a k i j=algebraD (u.h x) a k i j:=by
 unfold actualGammaPart
 simp_rw [actual_flat_gamma]
 unfold algebraΓ algebraD
 exact ((((grad_line u x a j).const_mul (δ k i)).fun_add
  ((grad_line u x a i).const_mul (δ k j))).fun_sub
  ((grad_line u x a k).const_mul (flat i j*sign k))).deriv
/-- Actual first Levi-Civita connection at a normal curved point. -/
theorem actual_curved_gamma(g:Metric)(hg:Smooth1 g)(u:Scalar4)(x:Vec)
 (normal:metricPart g x=0)(base:g x=η)(k i j:Ix):
 actualGamma (weylMetric g u) x k i j=algebraΓ (u.d x) k i j:=by
 have F:metricPart (weylMetric g u) x=metricPart (weylMetric flatBase u) x:=by
  funext a
  rw [first_weyl g hg u,first_weyl flatBase flat_smooth u,normal,flat_part,base]
  rfl
 rw [actualGamma,F,show weylMetric g u x=weylMetric flatBase u x by simp [weylMetric,flatBase,base]]
 exact actual_flat_gamma u x k i j
lemma gammaPart_Eadd(G:M)(D:DMat Ix)(E F:DDMat Ix)(a k i j:Ix):
 gammaPart G D (E+F) a k i j=gammaPart G D E a k i j+gamma G (F a) k i j:=by
 unfold gammaPart gammaVariation gamma
 simp only [Pi.add_apply,low_add,mul_add,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro l _
 ring
theorem actual_curved_gammaPart(g:Metric)(hg:Smooth1 g)(hg2:Smooth2 g)(u:Scalar4)(x:Vec)
 (normal:metricPart g x=0)(base:g x=η)(a k i j:Ix):
 actualGammaPart (weylMetric g u) x a k i j=
 normalC η (metricSecond g x) a k i j+algebraD (u.h x) a k i j:=by
 have A:=actual_coordinate_gamma_part (weylMetric g u) x a k i j
   (first_smooth g hg u x a) (weyl_det_nonzero g u x base)
   (second_smooth g hg hg2 u x a)
 have B:=actual_coordinate_gamma_part (weylMetric flatBase u) x a k i j
   (first_smooth flatBase flat_smooth u x a) (weyl_det_nonzero flatBase u x rfl)
   (second_smooth flatBase flat_smooth flat_smooth2 u x a)
 have G:weylMetric g u x=weylMetric flatBase u x:=by simp [weylMetric,flatBase,base]
 have D:metricPart (weylMetric g u) x=metricPart (weylMetric flatBase u) x:=by
  funext b
  rw [first_weyl g hg u,first_weyl flatBase flat_smooth u,normal,flat_part,base]
  rfl
 have E:metricSecond (weylMetric g u) x=
  metricSecond (weylMetric flatBase u) x+c u x • metricSecond g x:=by
  funext b d
  change metricSecond (weylMetric g u) x b d=metricSecond (weylMetric flatBase u) x b d+c u x • metricSecond g x b d
  rw [second_weyl g hg hg2 u,second_weyl flatBase flat_smooth flat_smooth2 u]
  simp [secondW,normal,flat_part,flat_second,flatBase,base,smul_add]
  abel
 rw [A,G,D,E,gammaPart_Eadd,←B,actual_flat_gammaPart]
 change algebraD (u.h x) a k i j+gamma (c u x • η) (c u x • metricSecond g x a) k i j=_
 rw [gamma_scale (show c u x≠0 from Real.exp_ne_zero _),normalC]
 ring
#print axioms actual_flat_gamma
#print axioms actual_curved_gamma
#print axioms actual_curved_gammaPart
end AdS5CFT4.SUSY.CurvedWeyl
