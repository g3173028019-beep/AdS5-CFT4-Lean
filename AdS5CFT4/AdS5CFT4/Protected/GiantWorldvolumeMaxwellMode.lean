import AdS5CFT4.Protected.GiantWorldvolumeMaxwellEL
import AdS5CFT4.Protected.GiantWorldvolumeModeEquation

/-! Physical U(1) temporal-gauge modes on the sphere giant, using
actual nonzero coexact quaternion polynomial one-forms and the
actual DBI-Maxwell spatial operator δd. Every n≥0 gives a genuine
coexact curl +(n+2) seed, hence worldvolume frequency ωL=n+2,
with Gauss law satisfied pointwise. No claim of full angular
multiplicity is made by this selected construction. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open AdS4CFT3.OneLoop.Frame
open Complex Quaternion Finset
open scoped Quaternion Classical

def vectorWave(n:ℕ)(w t:ℝ):VecField:=scaleVec (timeWave w t) (positiveVec n 0 1)

lemma vector_time_first(n:ℕ)(w t:ℝ)(i:Fin 3)(q:H):
 deriv (fun r=>vectorWave n w r i q) t=(Complex.I*(w:ℂ))*vectorWave n w t i q:=by
 have E:=((timeWave_deriv w t).mul_const (positiveVec n 0 1 i q)).deriv
 change deriv (fun r=>vectorWave n w r i q) t=_ at E
 rw [E];unfold vectorWave scaleVec;ring
lemma vector_time_second(n:ℕ)(w t:ℝ)(i:Fin 3)(q:H):
 deriv (deriv (fun r=>vectorWave n w r i q)) t=-(w:ℂ)^2*vectorWave n w t i q:=by
 have E:deriv (fun r=>vectorWave n w r i q)=fun r=>(Complex.I*(w:ℂ))*vectorWave n w r i q:=funext fun r=>vector_time_first n w r i q
 rw [E,deriv_const_mul_field,vector_time_first]
 linear_combination (w:ℂ)^2*vectorWave n w t i q*Complex.I_sq

lemma vectorWave_curl(n:ℕ)(w t:ℝ):bodyCurl (vectorWave n w t)=
 scaleVec (((n:ℂ)+2)*timeWave w t) (positiveVec n 0 1):=by
 rw [vectorWave,actual_curl_scale _ _ (positive_vec_diff n 0 1),actual_positive_curl_eigen]
 funext i q;unfold scaleVec;ring

lemma vectorWave_curl_diff(n:ℕ)(w t:ℝ)(i:Fin 3)(q:H):DifferentiableAt ℝ (bodyCurl (vectorWave n w t) i) q:=by
 rw [vectorWave_curl]
 exact (positive_vec_diff n 0 1 i q).const_mul _

theorem actual_vectorWave_spatial(n:ℕ)(w t:ℝ):
 bodyCodiff (bodyExterior (vectorWave n w t))=scaleVec (((n:ℂ)+2)^2) (vectorWave n w t):=by
 rw [actual_deltaExterior_curlSquare _ (vectorWave_curl_diff n w t),vectorWave_curl,actual_curl_scale _ _ (positive_vec_diff n 0 1),actual_positive_curl_eigen]
 funext i q
 unfold vectorWave scaleVec
 ring

def velocityField(n:ℕ)(w t:ℝ):VecField:=fun i q=>deriv (fun r=>vectorWave n w r i q) t

theorem actual_maxwell_gauss(n:ℕ)(w t:ℝ)(q:H):bodyDiv (velocityField n w t) q=0:=by
 have E:velocityField n w t=scaleVec (Complex.I*(w:ℂ)*timeWave w t) (positiveVec n 0 1):=by
  funext i q';rw [velocityField,vector_time_first];unfold vectorWave scaleVec;ring
 rw [E,actual_div_scale _ _ _ (fun i=>positive_vec_diff n 0 1 i q),actual_positive_div_zero,mul_zero]

def maxwellResidual(n:ℕ)(w t:ℝ)(i:Fin 3)(q:H):ℂ:=
 deriv (deriv (fun r=>vectorWave n w r i q)) t+bodyCodiff (bodyExterior (vectorWave n w t)) i q

theorem actual_maxwell_residual(n:ℕ)(w t:ℝ)(i:Fin 3)(q:H):
 maxwellResidual n w t i q=(((n:ℂ)+2)^2-(w:ℂ)^2)*vectorWave n w t i q:=by
 rw [maxwellResidual,vector_time_second,actual_vectorWave_spatial]
 unfold scaleVec;ring

theorem actual_maxwell_selected_frequency(n:ℕ)(w:ℝ)(hw:0≤w):
 (∀t:ℝ,∀q:H,‖q‖=1→∀i:Fin 3,maxwellResidual n w t i q=0)↔w=n+2:=by
 constructor
 · intro Hm
   have E:=Hm 0 (1:H) (by simp) 0
   rw [actual_maxwell_residual,vectorWave,scaleVec,timeWave,actual_seed_value] at E
   simp at E
   have D:((n:ℂ)+2)^2-(w:ℂ)^2=0:=by simpa using E
   have K:=congrArg Complex.re D
   have T:((n:ℂ)+2)^2-(w:ℂ)^2=((((n:ℝ)+2)^2-w^2:ℝ):ℂ):=by push_cast;rfl
   rw [T,Complex.ofReal_re,Complex.zero_re] at K
   exact positive_root (by positivity) hw (sub_eq_zero.mp K).symm
 · intro h t q hq i
   rw [actual_maxwell_residual,h]
   push_cast;ring

#print axioms actual_maxwell_gauss
#print axioms actual_vectorWave_spatial
#print axioms actual_maxwell_selected_frequency
end AdS5CFT4.Protected.GiantFluct
