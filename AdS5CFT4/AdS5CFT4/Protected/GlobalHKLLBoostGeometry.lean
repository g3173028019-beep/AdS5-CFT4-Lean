import AdS5CFT4.Protected.GlobalKKHKLLFourier
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib
noncomputable section
namespace AdS5CFT4.Protected.GlobalKKHKLL
open Real Matrix
abbrev V6:=Fin 6→ℝ
def bil(x y:V6):ℝ:=-(x 0*y 0)-x 1*y 1+x 2*y 2+x 3*y 3+x 4*y 4+x 5*y 5
def boost(a:ℝ)(x:V6):V6:=![cosh a*x 0+sinh a*x 2,x 1,sinh a*x 0+cosh a*x 2,x 3,x 4,x 5]
lemma bil_sym(x y:V6):bil x y=bil y x:=by unfold bil;ring
theorem actual_boost_bil(a:ℝ)(x y:V6):bil (boost a x) (boost a y)=bil x y:=by
 simp [bil,boost]
 linear_combination (-(x 0*y 0)+x 2*y 2)*(cosh_sq_sub_sinh_sq a)
lemma boost_inverse(a:ℝ)(x:V6):boost (-a) (boost a x)=x:=by
 ext i;fin_cases i <;>simp [boost,cosh_neg,sinh_neg] <;>nlinarith only [congrArg (fun z:ℝ=>z*x 0) (cosh_sq_sub_sinh_sq a),congrArg (fun z:ℝ=>z*x 2) (cosh_sq_sub_sinh_sq a)]
def scale(a:ℝ)(p:V6):ℝ:=sqrt ((boost a p 0)^2+(boost a p 1)^2)
def project(a:ℝ)(p:V6):V6:=fun i=>boost a p i/scale a p
theorem scale_pos(a:ℝ)(p:V6)(hp:bil p p=0)(hn:(p 0)^2+(p 1)^2=1):0<scale a p:=by
 unfold scale
 apply sqrt_pos.mpr
 by_contra h
 have Z:(boost a p 0)^2+(boost a p 1)^2=0:=le_antisymm (le_of_not_gt h) (by positivity)
 have H:=actual_boost_bil a p p
 rw [hp] at H
 have V:boost a p=0:=by
  unfold bil at H
  have Z0:boost a p 0=0:=by nlinarith [sq_nonneg (boost a p 0),sq_nonneg (boost a p 1)]
  have Z1:boost a p 1=0:=by nlinarith [sq_nonneg (boost a p 0),sq_nonneg (boost a p 1)]
  rw [Z0,Z1] at H
  have Z2:boost a p 2=0:=by nlinarith [sq_nonneg (boost a p 2),sq_nonneg (boost a p 3),sq_nonneg (boost a p 4),sq_nonneg (boost a p 5)]
  have Z3:boost a p 3=0:=by nlinarith [sq_nonneg (boost a p 2),sq_nonneg (boost a p 3),sq_nonneg (boost a p 4),sq_nonneg (boost a p 5)]
  have Z4:boost a p 4=0:=by nlinarith [sq_nonneg (boost a p 2),sq_nonneg (boost a p 3),sq_nonneg (boost a p 4),sq_nonneg (boost a p 5)]
  have Z5:boost a p 5=0:=by nlinarith [sq_nonneg (boost a p 2),sq_nonneg (boost a p 3),sq_nonneg (boost a p 4),sq_nonneg (boost a p 5)]
  ext i;fin_cases i
  · exact Z0
  · exact Z1
  · exact Z2
  · exact Z3
  · exact Z4
  · exact Z5
 have E:=congrArg (boost (-a)) V
 rw [boost_inverse] at E
 have F:boost (-a) (0:V6)=0:=by ext i;fin_cases i <;>simp [boost]
 rw [F] at E;rw [E] at hn;norm_num at hn
lemma boost_jet(a:ℝ)(g:ℝ→V6)(v:V6)(u:ℝ)(H:∀i:Fin 6,HasDerivAt (fun t=>g t i) (v i) u)(i:Fin 6):
 HasDerivAt (fun t=>boost a (g t) i) (boost a v i) u:=by
 fin_cases i
 · simpa [boost,Pi.add_def] using ((H 0).const_mul (cosh a)).add ((H 2).const_mul (sinh a))
 · simpa [boost] using H 1
 · simpa [boost,Pi.add_def] using ((H 0).const_mul (sinh a)).add ((H 2).const_mul (cosh a))
 · simpa [boost] using H 3
 · simpa [boost] using H 4
 · simpa [boost] using H 5
def scaleJet(a:ℝ)(p v:V6):ℝ:=(boost a p 0*boost a v 0+boost a p 1*boost a v 1)/scale a p
def projectJet(a:ℝ)(p v:V6):V6:=fun i=>boost a v i/scale a p-boost a p i*scaleJet a p v/(scale a p)^2
theorem actual_project_jet(a:ℝ)(g:ℝ→V6)(v:V6)(u:ℝ)(H:∀i:Fin 6,HasDerivAt (fun t=>g t i) (v i) u)(P:0<scale a (g u))(i:Fin 6):
 HasDerivAt (fun t=>project a (g t) i) (projectJet a (g u) v i) u:=by
 have N:(boost a (g u) 0)^2+(boost a (g u) 1)^2≠0:=by
  intro h;unfold scale at P;rw [h,sqrt_zero] at P;linarith
 have J:=(((boost_jet a g v u H 0).pow 2).add ((boost_jet a g v u H 1).pow 2)).sqrt N
 have E:HasDerivAt (fun t=>scale a (g t)) (scaleJet a (g u) v) u:=by
  apply J.congr_deriv;unfold scaleJet scale;simp only [Pi.add_apply,Pi.pow_apply];field_simp [show sqrt ((boost a (g u) 0)^2+(boost a (g u) 1)^2)≠0 from P.ne'];ring
 exact ((boost_jet a g v u H i).div E P.ne').congr_deriv (by unfold projectJet;field_simp [P.ne'] <;>ring)
/-- Null boundary section induced bilinear form scales exactly as a four-dimensional conformal metric. -/
theorem actual_projective_metric(a:ℝ)(p v w:V6)(hp:bil p p=0)(hv:bil p v=0)(hw:bil p w=0):
 bil (projectJet a p v) (projectJet a p w)=bil v w/(scale a p)^2:=by
 calc
  _=bil (boost a v) (boost a w)/(scale a p)^2-scaleJet a p w*bil (boost a v) (boost a p)/(scale a p)^3-scaleJet a p v*bil (boost a p) (boost a w)/(scale a p)^3+scaleJet a p v*scaleJet a p w*bil (boost a p) (boost a p)/(scale a p)^4:=by
   unfold bil projectJet;ring
  _=_:=by rw [actual_boost_bil,actual_boost_bil,actual_boost_bil,actual_boost_bil,bil_sym v p,hv,hw,hp];ring
/-- The actual four-dimensional volume density of the conformal pullback, no fitted Jacobian. -/
theorem actual_density_scale(g:Matrix (Fin 4) (Fin 4) ℝ){s:ℝ}(hs:0<s):sqrt |Matrix.det ((1/s^2) • g)|=sqrt |Matrix.det g|/s^4:=by
 rw [Matrix.det_smul,Fintype.card_fin]
 rw [abs_mul,abs_of_nonneg (by positivity:0≤(1/s^2:ℝ)^4)]
 rw [show (1/s^2:ℝ)^4=(1/s^4)^2 by field_simp [hs.ne'] <;>ring,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity:0≤(1/s^4:ℝ))]
 ring
def center:V6:=![1,0,0,0,0,0]
def chord(a:ℝ)(p:V6):ℝ:= -bil (boost a center) (project a p)
theorem actual_chord(a:ℝ)(p:V6):chord a p=p 0/scale a p:=by
 calc
  _= -bil (boost a center) (boost a p)/scale a p:=by unfold chord project bil;ring
  _=_:=by rw [actual_boost_bil];simp [bil,center]
/-- UV weight λ^-Δ times transformed measure λ^4, retaining the actual log shift. -/
theorem transported_kernel(k:ℕ){a:ℝ}{p:V6}(h:0<scale a p):kernelScale k*(p 0)^k*log (p 0)/(scale a p)^k=
 kernelScale k*(chord a p)^k*log (scale a p*chord a p):=by
 rw [actual_chord,div_pow,show scale a p*(p 0/scale a p)=p 0 by field_simp [h.ne']];ring
#print axioms actual_boost_bil
#print axioms scale_pos
#print axioms actual_project_jet
#print axioms actual_projective_metric
#print axioms actual_density_scale
#print axioms transported_kernel
end AdS5CFT4.Protected.GlobalKKHKLL
