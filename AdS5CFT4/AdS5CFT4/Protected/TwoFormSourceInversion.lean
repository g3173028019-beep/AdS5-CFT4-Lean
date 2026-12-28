import AdS5CFT4.Protected.TensorSourceInversion
import AdS5CFT4.Protected.ContactAllPositions
/-! Actual two-form Euclidean AdS inversion pullback for the
antisymmetric light or heavy KK tower with ∆=n+2. This is the
coordinate tensor obtained by pulling back the homogeneous radial
solution. It is not an assumption about an entire interacting
correlator; the orientation-reversing inversion independently
flips the first-order Hodge chirality. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.TwoFormSource
open Real VectorExchange MaxwellSource ProcaSource TensorSource
def lower(n:ℕ)(C:ℝ)(a:V)(i j:Five)(p:V)(m l:Five):ℝ:=
 C*(p 0)^n/(Q p a)^(n+2)*(reflectAt p a m i*reflectAt p a l j-reflectAt p a m j*reflectAt p a l i)
lemma inverse_lower(n:ℕ){x:V}(hz:0<x 0)(C:ℝ)(i j m l:Five):
 lower n C 0 i j (inverse x) m l=
 C*(x 0)^n*(Q x 0)^2*(ProcaSource.reflect x m i*ProcaSource.reflect x l j-
    ProcaSource.reflect x m j*ProcaSource.reflect x l i):=by
 have h:=qpos hz (a:=0) rfl
 unfold lower
 simp_rw [reflect_origin,reflect_inverse hz,inverse_Q hz]
 unfold inverse
 simp only [pow_add,div_pow,inv_pow]
 field_simp [h.ne'] <;>ring
theorem actual_infinity(n:ℕ){x:V}(hz:0<x 0)(C:ℝ)(i j m l:Five):
 (∑ a:Five,∑ b:Five,dir (fun y=>inverse y a) x m*dir (fun y=>inverse y b) x l*
   lower n C 0 i j (inverse x) a b)=C*(x 0)^n*(del m i*del l j-del m j*del l i):=by
 have h:=qpos hz (a:=0) rfl
 have e(a b:Five):dir (fun y=>inverse y a) x m*dir (fun y=>inverse y b) x l*
   lower n C 0 i j (inverse x) a b=
   C*(x 0)^n*((ProcaSource.reflect x a m*ProcaSource.reflect x a i)*(ProcaSource.reflect x b l*ProcaSource.reflect x b j)-
    (ProcaSource.reflect x a m*ProcaSource.reflect x a j)*(ProcaSource.reflect x b l*ProcaSource.reflect x b i)):=by
   rw [dir,dir,(inverseD hz a m).deriv,(inverseD hz b l).deriv,inverse_lower n hz]
   field_simp [h.ne'] <;>ring
 simp_rw [e,←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.mul_sum,reflect_pair hz]
 simp_rw [←Finset.sum_mul,reflect_pair hz]
/-- The actual source is the inverse pullback of the radial
solution, with the two genuine coordinate derivatives. -/
theorem actual_source(n:ℕ){x:V}(hz:0<x 0)(C:ℝ)(i j m l:Five):
 C*((inverse x) 0)^n*(dir (fun y=>inverse y i) x m*dir (fun y=>inverse y j) x l-
 dir (fun y=>inverse y j) x m*dir (fun y=>inverse y i) x l)=lower n C 0 i j x m l:=by
 have h:=qpos hz (a:=0) rfl
 unfold dir lower
 rw [(inverseD hz i m).deriv,(inverseD hz j l).deriv,(inverseD hz j m).deriv,(inverseD hz i l).deriv]
 simp_rw [reflect_origin]
 unfold inverse ProcaSource.reflect
 rw [div_pow,pow_add]
 -- Reflection is symmetric in its two indices.
 simp only [del]
 have E(a b:Five):(if a=b then (1:ℝ) else 0)=(if b=a then 1 else 0):=by
   by_cases h:a=b
   · simp [h]
   · simp [h,Ne.symm h]
 rw [E i m,E j l,E j m,E i l]
 field_simp [h.ne'] <;>ring
open EuclideanGeometry in
open Contact in
theorem inversion_orientation (c:E 4) (Z:Contact.Ambient 4) (hz:Z∈Contact.upper):
 (fderiv ℝ (Contact.invBulk c) Z).det= -1/(dist Z (Contact.flat c))^10:=by
 rw [Contact.invBulk,fderiv_inversion]
 let U:Submodule ℝ (Contact.Ambient 4):=(ℝ ∙ (Z-Contact.flat c))ᗮ
 change LinearMap.det (((1:ℝ)/dist Z (Contact.flat c))^2 • U.reflection.toLinearMap)=_
 have h:Z-Contact.flat c≠0:=sub_ne_zero.mpr (Contact.away hz c)
 have H:Module.finrank ℝ Uᗮ=1:=by
   unfold U
   rw [Submodule.orthogonal_orthogonal]
   exact finrank_span_singleton h
 rw [LinearMap.det_smul,U.det_reflection,H,Contact.ambient_rank]
 norm_num
 ring
end AdS5CFT4.Protected.Witten.TwoFormSource
#print axioms AdS5CFT4.Protected.Witten.TwoFormSource.actual_infinity
#print axioms AdS5CFT4.Protected.Witten.TwoFormSource.actual_source
