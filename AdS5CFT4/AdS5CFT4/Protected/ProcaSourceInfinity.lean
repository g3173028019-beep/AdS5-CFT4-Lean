import AdS5CFT4.Protected.ProcaSourceScale
/-! The vector leg at infinity is an exact pullback of the source at
zero by AdS conformal inversion, not a scalar insertion assigned
an unrelated exponent. The two inversion tensors multiply to the
identity, leaving lower coordinate profile C z^(n+2) δ_{mi}. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.ProcaSource
open Real VectorExchange MaxwellSource
def inverse (x:V):V:=fun m=>x m/Q x 0
def reflect (x:V)(m j:Five):ℝ:=del m j-2*x m*x j/Q x 0
lemma inverseD {x:V}(hz:0<x 0)(m j:Five):
 HasDerivAt (fun t=>inverse (seg x j t) m) (reflect x m j/Q x 0) 0:=by
 have h:0<Q x 0:=qpos hz rfl
 have D:=(pD x j m).div (qD x 0 j) (by simpa using h.ne')
 convert D using 1
 · rfl
 · simp only [seg0,Pi.zero_apply,sub_zero];unfold reflect
   field_simp [h.ne'] <;>ring
lemma inverse_Q {x:V}(hz:0<x 0):Q (inverse x) 0=(Q x 0)⁻¹:=by
 have h:0<Q x 0:=qpos hz rfl
 unfold Q inverse at ⊢
 simp only [Pi.zero_apply,sub_zero,div_pow]
 rw [←Finset.sum_div]
 have E:(∑ i:Five,x i^2)=Q x 0:=by simp [Q]
 rw [E]
 field_simp [h.ne']
lemma reflect_inverse {x:V}(hz:0<x 0)(m j:Five):reflect (inverse x) m j=reflect x m j:=by
 rw [reflect,inverse_Q hz];unfold inverse reflect
 field_simp [(qpos hz (a:=0) rfl).ne'] <;>ring
lemma reflect_pair {x:V}(hz:0<x 0)(m j:Five):(∑ k:Five,reflect x k m*reflect x k j)=del m j:=by
 have D:0<Q x 0:=qpos hz rfl
 have e (k:Five):reflect x k m*reflect x k j=
  del k m*del k j-2*x m/Q x 0*(x k*del k j)-2*x j/Q x 0*(x k*del k m)+
  (4*x m*x j/(Q x 0)^2)*(x k)^2:=by
   unfold reflect;field_simp [D.ne'] <;>ring
 simp_rw [e,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
 have A:(∑ k:Five,del k m*del k j)=del m j:=by simp [del,eq_comm]
 have B (l:Five):(∑ k:Five,x k*del k l)=x l:=by simp [del,eq_comm]
 rw [A,B,B,show (∑ k:Five,x k^2)=Q x 0 by simp [Q]]
 field_simp [D.ne'] <;>ring
lemma inverse_source(n:ℕ){x:V}(hz:0<x 0)(C:ℝ)(i m:Five):
 source n C 0 i (inverse x) m=C*(x 0)^(n+2)*Q x 0*reflect x m i:=by
 have d:0<Q x 0:=qpos hz rfl
 have q:=inverse_Q hz
 have r:=reflect_inverse hz m i
 unfold source scale MaxwellSource.source num
 have e:(inverse x) 0/Q (inverse x) 0=x 0:=by rw [q];unfold inverse;field_simp [d.ne']
 rw [e,q]
 unfold inverse reflect
 simp only [Pi.zero_apply,sub_zero,pow_add]
 field_simp [d.ne'] <;>ring
theorem actual_infinity(n:ℕ){x:V}(hz:0<x 0)(C:ℝ)(i j:Five):
 (∑ m:Five,dir (fun y=>inverse y m) x j*source n C 0 i (inverse x) m)=
  C*(x 0)^(n+2)*del j i:=by
 have e (m:Five):dir (fun y=>inverse y m) x j*source n C 0 i (inverse x) m=
  (C*(x 0)^(n+2))*(reflect x m j*reflect x m i):=by
   rw [dir,(inverseD hz m j).deriv,inverse_source n hz]
   field_simp [(qpos hz (a:=0) rfl).ne'] <;>ring
 simp_rw [e,←Finset.mul_sum,reflect_pair hz]
end AdS5CFT4.Protected.Witten.ProcaSource
#print axioms AdS5CFT4.Protected.Witten.ProcaSource.actual_infinity
