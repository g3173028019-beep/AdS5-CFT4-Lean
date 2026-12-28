import AdS5CFT4.Protected.GlobalHKLLBoostGeometry
import AdS5CFT4.Protected.GlobalHKLLBoostNullShift
noncomputable section
namespace AdS5CFT4.Protected.GlobalKKHKLL
open Real
/-- Actual unit-cylinder null section with S³ polar angle θ and unit S² direction. -/
def boundaryPoint(t θ:ℝ)(v:Fin 3→ℝ):V6:=![cos t,sin t,cos θ,sin θ*v 0,sin θ*v 1,sin θ*v 2]
lemma boundary_time_norm(t θ:ℝ)(v:Fin 3→ℝ):(boundaryPoint t θ v 0)^2+(boundaryPoint t θ v 1)^2=1:=by simp [boundaryPoint,cos_sq_add_sin_sq]
theorem actual_boundary_null(t θ:ℝ)(v:Fin 3→ℝ)(h:v 0^2+v 1^2+v 2^2=1):bil (boundaryPoint t θ v) (boundaryPoint t θ v)=0:=by
 simp [bil,boundaryPoint]
 linear_combination -(cos_sq_add_sin_sq t)+(cos_sq_add_sin_sq θ)+(sin θ)^2*h
theorem actual_scale_log_binding(a t θ:ℝ)(v:Fin 3→ℝ):scale a (boundaryPoint t θ v)=boostLambda a t θ:=by
 unfold scale boostLambda
 apply (sq_eq_sq₀ (sqrt_nonneg _) (norm_nonneg _)).mp
 rw [sq_sqrt (by positivity),Complex.sq_norm]
 simp [boost,boundaryPoint,boostTime,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,pow_two,←Complex.ofReal_cos,←Complex.ofReal_sin,←Complex.ofReal_sinh]
/-- Actual geometric transported kernel = invariant log chord + logλ shift. The latter has checked zero normal-mode response. -/
theorem actual_transported_split(k:ℕ)(a t θ:ℝ)(v:Fin 3→ℝ)(hv:v 0^2+v 1^2+v 2^2=1)(ht:0<cos t):
 kernelScale k*(boundaryPoint t θ v 0)^k*log (boundaryPoint t θ v 0)/(scale a (boundaryPoint t θ v))^k=
 kernelScale k*(chord a (boundaryPoint t θ v))^k*log (chord a (boundaryPoint t θ v))+
 kernelScale k*(chord a (boundaryPoint t θ v))^k*log (boostLambda a t θ):=by
 let p:=boundaryPoint t θ v
 have P:0<scale a p:=scale_pos a p (actual_boundary_null t θ v hv) (boundary_time_norm t θ v)
 have C:0<chord a p:=by rw [actual_chord];exact div_pos ht P
 change kernelScale k*(p 0)^k*log (p 0)/(scale a p)^k=_
 rw [transported_kernel k P,Real.log_mul P.ne' C.ne',actual_scale_log_binding a t θ v]
 ring
#print axioms actual_boundary_null
#print axioms actual_scale_log_binding
#print axioms actual_transported_split
end AdS5CFT4.Protected.GlobalKKHKLL
