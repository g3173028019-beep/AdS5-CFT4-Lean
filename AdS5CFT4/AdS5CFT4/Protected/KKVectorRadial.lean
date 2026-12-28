import AdS5CFT4.Protected.KKVectorMixedAction
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
/-! Recovery reconstruction of the genuine transverse Proca source slot.
Poincaré AdS5 radius one: √|g|=z^-5, gzz=gxx=z². For Aₓ(z) the
equation is z⁵∂z(z^-1 ∂z Aₓ)−m²z² Aₓ=0. The mass is the eigenvalue of
the original mixed RR/metric quadratic action. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.RVector
open Real Filter
open scoped Topology
def mode (d z:ℝ):ℝ:=z^(d-1)
def actual_radial (m:ℝ)(A:ℝ→ℝ)(z:ℝ):ℝ:=
 z^5*deriv (fun t=>t⁻¹*deriv A t) z-m*z^2*A z
lemma mode_derivative(d:ℝ){z:ℝ}(hz:0<z):HasDerivAt (mode d) ((d-1)*z^(d-2)) z:=by
 unfold mode
 have h:=hasDerivAt_rpow_const (x:=z) (p:=d-1) (Or.inl hz.ne')
 rwa [show d-1-1=d-2 by ring] at h
theorem vector_read {m d z:ℝ}(hz:0<z):
 actual_radial m (mode d) z=z^(d+1)*((d-1)*(d-3)-m):=by
 have e:(fun t=>t⁻¹*deriv (mode d) t)=ᶠ[𝓝 z] (fun t=>(d-1)*t^(d-3)):=by
  filter_upwards [lt_mem_nhds hz] with t ht
  rw [(mode_derivative d ht).deriv,mul_left_comm,←rpow_neg_one,←rpow_add ht]
  congr 2;ring
 rw [actual_radial,e.deriv_eq,mode]
 have hd:HasDerivAt (fun t:ℝ=>(d-1)*t^(d-3)) ((d-1)*(d-3)*z^(d-4)) z:=by
  convert (((hasDerivAt_id z).rpow_const (p:=d-3) (Or.inl hz.ne')).const_mul (d-1)) using 1 <;>simp <;>ring_nf
 rw [hd.deriv]
 have h5:z^5*z^(d-4)=z^(d+1):=by rw [←rpow_natCast,←rpow_add hz];congr 1;push_cast;ring
 have h2:z^2*z^(d-1)=z^(d+1):=by rw [←rpow_natCast,←rpow_add hz];congr 1;push_cast;ring
 calc z^5*((d-1)*(d-3)*z^(d-4))-m*z^2*z^(d-1)=
   ((d-1)*(d-3))*(z^5*z^(d-4))-m*(z^2*z^(d-1)):=by ring
  _=_:=by rw [h5,h2];ring
theorem vector_weights {k d:ℝ}(hk:1≤k)(hd:2≤d):
 ((d-1)*(d-3)=k^2-1 ↔ d=k+2) ∧
 ((d-1)*(d-3)=(k+3)*(k+5) ↔ d=k+6):=by
 constructor
 · constructor
   · intro h
     have e:(d-k-2)*(d+k-2)=0:=by linear_combination h
     have q:0<d+k-2:=by linarith
     have t: d-k-2=0:=(mul_eq_zero.mp e).resolve_right q.ne'
     linarith
   · rintro rfl;ring
 · constructor
   · intro h
     have e:(d-k-6)*(d+k+2)=0:=by linear_combination h
     have q:0<d+k+2:=by linarith
     have t:d-k-6=0:=(mul_eq_zero.mp e).resolve_right q.ne'
     linarith
   · rintro rfl;ring
end AdS5CFT4.Protected.KK.RVector
#print axioms AdS5CFT4.Protected.KK.RVector.vector_read
#print axioms AdS5CFT4.Protected.KK.RVector.vector_weights
