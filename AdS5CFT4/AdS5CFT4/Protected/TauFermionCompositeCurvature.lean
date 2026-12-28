import AdS5CFT4.Protected.TauFermionCompositeDisk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
/-! The separated real phase coordinate on the actual disk,
and true exterior curvature rather than an arbitrary local
gauge choice. Unit disk x²+y²<1 ensures Re(1−w)>0. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau.Composite
open Complex Real
open scoped ComplexConjugate

def gap(x y:ℝ):ℝ:=1-x^2-y^2
lemma gap_positive{x y:ℝ}(h:x^2+y^2<1):0<gap x y:=by unfold gap;linarith
lemma one_sub_positive{x y:ℝ}(h:x^2+y^2<1):0<1-x:=by
 by_contra H
 have X:1≤x:=by linarith
 nlinarith [sq_nonneg y,mul_nonneg (show 0≤x-1 by linarith) (show 0≤x+1 by linarith)]

def theta(x y:ℝ):ℝ:=Real.arctan (y/(1-x))

theorem actual_phase_jet{x y:ℝ}(h:x^2+y^2<1)(u v:ℝ):
 HasDerivAt (fun t:ℝ=>theta (x+t*u) (y+t*v))
  (phaseRate (⟨x,y⟩:ℂ) (⟨u,v⟩:ℂ)) 0:=by
 have A:HasDerivAt (fun t:ℝ=>x+t*u) u 0:=AdS5CFT4.Protected.Tau.affine_deriv x u 0
 have B:HasDerivAt (fun t:ℝ=>y+t*v) v 0:=AdS5CFT4.Protected.Tau.affine_deriv y v 0
 have E:1-x≠0:=(one_sub_positive h).ne'
 have T:=B.div ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub A) (by simpa using E)
 have J:HasDerivAt (fun t:ℝ=>theta (x+t*u) (y+t*v)) _ 0:=
  (Real.hasDerivAt_arctan _).comp 0 T
 apply J.congr_deriv
 unfold phaseRate
 simp [Complex.div_im,Complex.normSq_apply]
 have D:(1-x)^2+y^2≠0:=by positivity
 field_simp [E,D] <;>ring

def Qreal(x y u v:ℝ):ℝ:=(y*u-x*v)/gap x y

theorem actual_real_Q{x y:ℝ}(h:x^2+y^2<1)(u v:ℝ):
 diskQ (⟨x,y⟩:ℂ) (⟨u,v⟩:ℂ)=Qreal x y u v:=by
 unfold diskQ Qreal gap
 simp [Complex.div_im,Complex.mul_im,Complex.mul_re,Complex.normSq_apply]
 have E:1-x^2-y^2≠0:=(gap_positive h).ne'
 field_simp [E,show (1-(x*x+y*y))≠0 by convert E using 1;ring] <;>ring

lemma gap_x(x y:ℝ):HasDerivAt (fun t=>gap t y) (-2*x) x:=by
 unfold gap
 convert (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).pow 2)).sub_const (y^2)) using 1 <;>simp <;>ring
lemma gap_y(x y:ℝ):HasDerivAt (fun t=>gap x t) (-2*y) y:=by
 unfold gap
 convert (hasDerivAt_const y (1-x^2:ℝ)).sub ((hasDerivAt_id' y).pow 2) using 1 <;>simp <;>ring

def curvature(x y:ℝ):ℝ:=
 deriv (fun a=>Qreal a y 0 1) x-deriv (fun b=>Qreal x b 1 0) y

theorem actual_curvature{x y:ℝ}(h:x^2+y^2<1):
 curvature x y= -2/gap x y^2:=by
 have H:(fun a=>Qreal a y 0 1)=(fun a=> -a/gap a y):=by funext a;simp [Qreal]
 have J:(fun b=>Qreal x b 1 0)=(fun b=> b/gap x b):=by funext b;simp [Qreal]
 have E:gap x y≠0:=(gap_positive h).ne'
 have X:=((hasDerivAt_id' x).neg).fun_div (gap_x x y) E
 have Y:=(hasDerivAt_id' y).fun_div (gap_y x y) E
 change HasDerivAt (fun a=> -a/gap a y) _ x at X
 change HasDerivAt (fun b=>b/gap x b) _ y at Y
 rw [curvature,H,J,X.deriv,Y.deriv]
 simp only [Pi.neg_apply]
 field_simp [E]
 unfold gap
 ring

/-- True Maurer-Cartan curvature in this disk gauge. The
orientation is the original dRe(w)∧dIm(w). -/
theorem actual_MC{x y:ℝ}(h:x^2+y^2<1):
 (curvature x y:ℂ)= -Complex.I*(diskP (⟨x,y⟩:ℂ) 1*
   conj (diskP (⟨x,y⟩:ℂ) Complex.I)-
   diskP (⟨x,y⟩:ℂ) Complex.I*conj (diskP (⟨x,y⟩:ℂ) 1)):=by
 have E:gap x y≠0:=(gap_positive h).ne'
 rw [actual_curvature h]
 unfold diskP
 change ((-2/gap x y^2:ℝ):ℂ)= -Complex.I*((-1/(1-((x*x+y*y:ℝ):ℂ)))*conj (-Complex.I/(1-((x*x+y*y:ℝ):ℂ)))-
   (-Complex.I/(1-((x*x+y*y:ℝ):ℂ)))*conj (-1/(1-((x*x+y*y:ℝ):ℂ))))
 have F:1-((x*x+y*y:ℝ):ℂ)=(gap x y:ℂ):=by unfold gap;push_cast;ring
 rw [F]
 simp only [map_div₀,map_neg,map_one,Complex.conj_ofReal,Complex.conj_I]
 push_cast
 field_simp [show (gap x y:ℂ)≠0 by exact_mod_cast E] <;>ring_nf <;>rw [Complex.I_sq] <;>ring

#print axioms actual_phase_jet
#print axioms actual_curvature
#print axioms actual_MC
end AdS5CFT4.Protected.Tau.Composite
