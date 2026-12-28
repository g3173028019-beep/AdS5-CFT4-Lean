import AdS5CFT4.Protected.ProcaSourceInfinity
import AdS5CFT4.Protected.KKSpinTwoChartRead
/-! Coordinate lower-index spin-two source tensor and its exact
inversion pullback. The independent AF §5.45 Green-function tensor
is specified here; the pullback is an actual differentiation identity,
not a derivation of all massive-spin-two gauge conditions. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.TensorSource
open Real VectorExchange MaxwellSource
open ProcaSource
def reflectAt(p a:V)(m j:Five):ℝ:=del m j-2*(p m-a m)*(p j-a j)/Q p a
def lower(n:ℕ)(C:ℝ)(a:V)(i j:Five)(p:V)(m l:Five):ℝ:=
 C*(p 0)^(n+2)/(Q p a)^(n+4)*(reflectAt p a m i*reflectAt p a l j+reflectAt p a m j*reflectAt p a l i)
lemma reflect_origin(p:V)(m j:Five):reflectAt p 0 m j=ProcaSource.reflect p m j:=by simp [reflectAt,ProcaSource.reflect]
/-- Actual pullback of the Poincaré metric by the same real inversion. -/
theorem inversion_isometry {x:V}(hz:0<x 0)(m l:Five):
 (∑ a:Five,dir (fun y=>inverse y a) x m*dir (fun y=>inverse y a) x l/(inverse x 0)^2)=del m l/(x 0)^2:=by
 have d:=qpos hz (a:=0) rfl
 have e(a:Five):dir (fun y=>inverse y a) x m*dir (fun y=>inverse y a) x l/(inverse x 0)^2=
   (ProcaSource.reflect x a m*ProcaSource.reflect x a l)/(x 0)^2:=by
   unfold dir
   rw [(inverseD hz a m).deriv,(inverseD hz a l).deriv]
   unfold inverse;field_simp [d.ne',hz.ne'] <;>ring
 simp_rw [e,←Finset.sum_div,reflect_pair hz]
lemma inverse_lower(n:ℕ){x:V}(hz:0<x 0)(C:ℝ)(i j m l:Five):
 lower n C 0 i j (inverse x) m l=
 C*(x 0)^(n+2)*(Q x 0)^2*(ProcaSource.reflect x m i*ProcaSource.reflect x l j+
    ProcaSource.reflect x m j*ProcaSource.reflect x l i):=by
 have h:=qpos hz (a:=0) rfl
 unfold lower
 simp_rw [reflect_origin,reflect_inverse hz,inverse_Q hz]
 unfold inverse
 simp only [pow_add,div_pow,inv_pow]
 field_simp [h.ne'] <;>ring
theorem actual_infinity(n:ℕ){x:V}(hz:0<x 0)(C:ℝ)(i j m l:Five):
 (∑ a:Five,∑ b:Five,dir (fun y=>inverse y a) x m*dir (fun y=>inverse y b) x l*
   lower n C 0 i j (inverse x) a b)=C*(x 0)^(n+2)*(del m i*del l j+del m j*del l i):=by
 have h:=qpos hz (a:=0) rfl
 have e (a b:Five):dir (fun y=>inverse y a) x m*dir (fun y=>inverse y b) x l*
   lower n C 0 i j (inverse x) a b=
   C*(x 0)^(n+2)*((ProcaSource.reflect x a m*ProcaSource.reflect x a i)*(ProcaSource.reflect x b l*ProcaSource.reflect x b j)+
    (ProcaSource.reflect x a m*ProcaSource.reflect x a j)*(ProcaSource.reflect x b l*ProcaSource.reflect x b i)):=by
   rw [dir,dir,(inverseD hz a m).deriv,(inverseD hz b l).deriv,inverse_lower n hz]
   field_simp [h.ne'] <;>ring
 simp_rw [e,←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,reflect_pair hz]
 simp_rw [←Finset.sum_mul,reflect_pair hz]
end AdS5CFT4.Protected.Witten.TensorSource
#print axioms AdS5CFT4.Protected.Witten.TensorSource.actual_infinity
