import AdS5CFT4.Protected.GiantWorldvolumeLocalEL
import AdS5CFT4.Protected.GiantWorldvolumeModeEquation

/-! The canonical spatial current divergence equals the genuine
round S³ geodesic Laplace–Beltrami operator. Each quaternion
orthonormal-frame direction has a great-circle flow; differentiating
that flow once reproduces its own tangent frame and hence there is
no extra self-connection term. This explicitly connects the actual
local DBI Euler momenta and sources to the scalar mode equations. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open Real Complex Finset
open AdS5CFT4.Moduli.GlobalKG.Angular (V qFrame circle)
open scoped Classical

lemma qFrame_circle(x:V)(a:Fin 3)(t:ℝ):qFrame (circle x (qFrame x a) t) a=
 fun i=>Real.cos t*qFrame x a i-Real.sin t*x i:=by
 funext i
 fin_cases a <;>fin_cases i <;>simp [qFrame,circle] <;>ring

lemma actual_circle_shift(x:V)(a:Fin 3)(t r:ℝ):
 circle (circle x (qFrame x a) t) (qFrame (circle x (qFrame x a) t) a) r=
 circle x (qFrame x a) (t+r):=by
 rw [qFrame_circle]
 funext i
 simp only [circle,Real.cos_add,Real.sin_add]
 ring

def frameGradient(f:V→ℂ)(x:V)(a:Fin 3):ℂ:=deriv (fun t=>f (circle x (qFrame x a) t)) 0

def frameDivergence(J:Fin 3→V→ℂ)(x:V):ℂ:=∑a:Fin 3,deriv (fun t=>J a (circle x (qFrame x a) t)) 0

lemma actual_frame_gradient_shift(f:V→ℂ)(x:V)(a:Fin 3)(t:ℝ):
 frameGradient f (circle x (qFrame x a) t) a=deriv (fun r=>f (circle x (qFrame x a) r)) t:=by
 unfold frameGradient
 have E:(fun r=>f (circle (circle x (qFrame x a) t) (qFrame (circle x (qFrame x a) t) a) r))=
  fun r=>f (circle x (qFrame x a) (t+r)):=funext fun r=>congrArg f (actual_circle_shift x a t r)
 rw [E]
 simpa [add_comm] using (deriv_comp_add_const (fun r:ℝ=>f (circle x (qFrame x a) r)) t 0)

theorem actual_frame_div_grad(f:V→ℂ)(x:V):frameDivergence (fun a x=>frameGradient f x a) x=lapSphere f x:=by
 unfold frameDivergence lapSphere
 simp_rw [actual_frame_gradient_shift]

theorem actual_spatial_current_div(f:V→ℂ)(x:V):frameDivergence (fun a x=>-frameGradient f x a) x= -lapSphere f x:=by
 unfold frameDivergence lapSphere
 have E(a:Fin 3):(fun t=>-frameGradient f (circle x (qFrame x a) t) a)=
  fun t=>-(deriv (fun r=>f (circle x (qFrame x a) r)) t):=by funext t;rw [actual_frame_gradient_shift]
 have D(a:Fin 3):deriv (fun t=>-frameGradient f (circle x (qFrame x a) t) a) 0=
  -deriv (deriv (fun r=>f (circle x (qFrame x a) r))) 0:=by
  rw [E]
  change deriv (-(deriv (fun r=>f (circle x (qFrame x a) r)))) 0=_
  exact deriv.neg
 simp_rw [D,sum_neg_distrib]

def divergence_u(f g:Field)(t:ℝ)(x:V):ℂ:=
 deriv (deriv (fun r=>f r x)) t+frameDivergence (fun a z=>-frameGradient (f t) z a) x-2*deriv (fun r=>g r x) t

def divergence_v(f g:Field)(t:ℝ)(x:V):ℂ:=
 deriv (fun r=>deriv (fun q=>g q x) r+2*f r x) t+frameDivergence (fun a z=>-frameGradient (g t) z a) x

def divergence_y(f:Field)(t:ℝ)(x:V):ℂ:=
 deriv (deriv (fun r=>f r x)) t+frameDivergence (fun a z=>-frameGradient (f t) z a) x+f t x

theorem genuine_polar_EL(f g:Field)(t:ℝ)(x:V):divergence_u f g t x=polarEL f g t x:=by
 unfold divergence_u polarEL
 rw [actual_spatial_current_div];ring

theorem genuine_azimuth_EL(f g:Field)(t:ℝ)(x:V)
 (hf:DifferentiableAt ℝ (fun r=>f r x) t)(hg:DifferentiableAt ℝ (deriv (fun r=>g r x)) t):
 divergence_v f g t x=azimuthEL f g t x:=by
 unfold divergence_v azimuthEL
 have E:deriv (fun r=>deriv (fun q=>g q x) r+2*f r x) t=deriv (deriv (fun r=>g r x)) t+2*deriv (fun r=>f r x) t:=
  (hg.hasDerivAt.add (hf.hasDerivAt.const_mul 2)).deriv
 rw [E,actual_spatial_current_div]
 ring

theorem genuine_transverse_EL(f:Field)(t:ℝ)(x:V):divergence_y f t x=transverseEL f t x:=by
 unfold divergence_y transverseEL
 rw [actual_spatial_current_div];ring

#print axioms actual_frame_div_grad
#print axioms genuine_polar_EL
#print axioms genuine_azimuth_EL
#print axioms genuine_transverse_EL
end AdS5CFT4.Protected.GiantFluct
