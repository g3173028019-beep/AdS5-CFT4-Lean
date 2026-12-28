import AdS5CFT4.Gauge.SphereShapeGram
/-! Radial hemisphere r=b(z)=√(1−z²), 0<z<1. Derivative of
the actual original determinant, first and second real variations.
All angular derivatives are in a genuine unit-sphere frame.
No angular spectral or boundary assumptions in this local result. -/
noncomputable section
namespace AdS5CFT4.Gauge.SphereShape
open Real Filter Set
open scoped Topology

def b(z:ℝ):ℝ:=Real.sqrt (1-z^2)
lemma b_pos {z:ℝ}(hz:0<z)(ht:z<1):0<b z:=
  Real.sqrt_pos.mpr (by nlinarith)
lemma b_square {z:ℝ}(hz:0<z)(ht:z<1):b z^2=1-z^2:=
  Real.sq_sqrt (by nlinarith)
lemma b_jet {z:ℝ}(hz:0<z)(ht:z<1):HasDerivAt b (-z/b z) z:=by
  unfold b
  apply (((hasDerivAt_id z).pow 2).const_sub 1 |>.sqrt (by nlinarith:(1-z^2)≠0)).congr_deriv
  dsimp
  ring

def shapeA(b d y x j k t:ℝ):ℝ:=Real.sqrt (polynomial b d y x j k t)
def firstA(b d y x j k t:ℝ):ℝ:=polyD b d y x j k t/(2*shapeA b d y x j k t)
lemma area_jet {b d y x j k t:ℝ}(h:0<polynomial b d y x j k t):
    HasDerivAt (shapeA b d y x j k) (firstA b d y x j k t) t:=by
  unfold shapeA firstA
  exact (polynomial_jet b d y x j k t).sqrt h.ne'
/-- The ordinary derivative of the ordinary first area derivative. -/
theorem measured_second {b d y x j k t:ℝ}(h:0<polynomial b d y x j k t):
    HasDerivAt (fun s=>deriv (shapeA b d y x j k) s)
      (polyDD b d y x j k t/(2*shapeA b d y x j k t)
     -(polyD b d y x j k t)^2/(4*(shapeA b d y x j k t)^3)) t:=by
  have hp:0<shapeA b d y x j k t:=Real.sqrt_pos.mpr h
  have A:=area_jet h
  have P:=(polynomial_second b d y x j k t).div (A.const_mul 2) (by positivity)
  have E:HasDerivAt (firstA b d y x j k) _ t:=P
  have K:HasDerivAt (firstA b d y x j k)
      (polyDD b d y x j k t/(2*shapeA b d y x j k t)
        -(polyD b d y x j k t)^2/(4*(shapeA b d y x j k t)^3)) t:=by
    apply E.congr_deriv
    unfold firstA
    field_simp [hp.ne']
    ring
  apply K.congr_of_eventuallyEq
  filter_upwards [(polynomial_jet b d y x j k t).continuousAt.eventually (Ioi_mem_nhds h)] with s hs
  exact (area_jet hs).deriv

lemma base_polynomial {B z:ℝ}(hb:0<B)(hs:B^2+z^2=1)(y x j k:ℝ):
    polynomial B (-z/B) y x j k 0=B^2:=by
  simp [polynomial,radicand,variedGradient]
  field_simp [hb.ne']
  linear_combination hs
lemma base_polyD {B z:ℝ}(hb:0<B)(hs:B^2+z^2=1)(y x j k:ℝ):
    polyD B (-z/B) y x j k 0=4*B*y-2*B^3*z*x:=by
  simp [polyD]
  field_simp [hb.ne']
  linear_combination (4*y)*hs
lemma base_polyDD {B z:ℝ}(hb:0<B)(hs:B^2+z^2=1)(y x j k:ℝ):
    polyDD B (-z/B) y x j k 0=12*y^2-16*B^2*z*y*x+2*B^4*x^2+2*B^2*(j^2+k^2):=by
  simp [polyDD]
  field_simp [hb.ne']
  linear_combination (12*y^2)*hs

theorem actual_hemisphere_hessian {z L:ℝ}(hz:0<z)(ht:z<1)(hl:0<L)(G y x j k:ℝ):
    HasDerivAt
      (fun t=>deriv (fun s=>entropyDensity L G z (b z+s*y) (variedGradient (-z/b z) x j k s)) t)
      (L^3/(4*G*z^3)*(2*y^2/b z-4*b z*z*y*x+(b z)^5*x^2+b z*(j^2+k^2))) 0:=by
  let B:=b z
  have hb:0<B:=b_pos hz ht
  have hs:B^2+z^2=1:=by dsimp [B];rw [b_square hz ht];ring
  have hp:0<polynomial B (-z/B) y x j k 0:=by rw [base_polynomial hb hs];positivity
  have A:=measured_second hp
  have E:shapeA B (-z/B) y x j k 0=B:=by rw [shapeA,base_polynomial hb hs,Real.sqrt_sq hb.le]
  rw [E,base_polyD hb hs,base_polyDD hb hs] at A
  have F: (12*y^2-16*B^2*z*y*x+2*B^4*x^2+2*B^2*(j^2+k^2))/(2*B)-
      (4*B*y-2*B^3*z*x)^2/(4*B^3)=2*y^2/B-4*B*z*y*x+B^5*x^2+B*(j^2+k^2):=by
    field_simp [hb.ne']
    linear_combination -8*B^4*x^2*hs
  rw [F] at A
  have same:(fun s=>entropyDensity L G z (B+s*y) (variedGradient (-z/B) x j k s))=
      fun s=>L^3/(4*G*z^3)*shapeA B (-z/B) y x j k s:=by
    funext s
    rw [original_area hl hz]
    rfl
  rw [same]
  simp_rw [deriv_const_mul_field]
  exact A.const_mul _
#print axioms b_jet
#print axioms measured_second
#print axioms actual_hemisphere_hessian
end AdS5CFT4.Gauge.SphereShape
