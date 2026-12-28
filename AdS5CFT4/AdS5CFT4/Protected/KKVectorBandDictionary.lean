import AdS5CFT4.Protected.KKVectorRoughBand
import AdS5CFT4.Protected.KKRadialNormalizability
/-! Assemble the actual geometric angular coefficient, the mixed
quadratic action, the Proca radial equation and measured UV norm.
The CFT short-representation assignment is separate. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.RVector
open Real MeasureTheory Set
def admissible(m d:ℝ):Prop:=
 (∀ z:ℝ,0<z→actual_radial m (mode d) z=0) ∧
 IntegrableOn (vectorWeight d) (Ioo (0:ℝ) 1)
lemma physical_iff(m d:ℝ):admissible m d ↔ (d-1)*(d-3)=m ∧ 1<d:=by
 unfold admissible
 rw [vector_selection]
 constructor
 · rintro ⟨h,H⟩
   have e:=h 1 zero_lt_one
   rw [vector_read zero_lt_one,one_rpow,one_mul,sub_eq_zero] at e
   exact ⟨e,H⟩
 · rintro ⟨h,H⟩
   refine ⟨?_,H⟩
   intro z hz;rw [vector_read hz,h,sub_self,mul_zero]
theorem light_iff {k d:ℝ}(hk:1≤k):admissible (k^2-1) d ↔ d=k+2:=by
 rw [physical_iff]
 constructor
 · rintro ⟨e,h⟩
   have a:(d-k-2)*(d+k-2)=0:=by linear_combination e
   have t:0<d+k-2:=by linarith
   have q: d-k-2=0:=(mul_eq_zero.mp a).resolve_right t.ne'
   linarith
 · rintro rfl;refine ⟨?_,?_⟩
   · ring
   · linarith
theorem heavy_iff {k d:ℝ}(hk:1≤k):admissible ((k+3)*(k+5)) d ↔ d=k+6:=by
 rw [physical_iff]
 constructor
 · rintro ⟨e,h⟩
   have a:(d-k-6)*(d+k+2)=0:=by linear_combination e
   have t:0<d+k+2:=by linarith
   have q:d-k-6=0:=(mul_eq_zero.mp a).resolve_right t.ne'
   linarith
 · rintro rfl;refine ⟨?_,?_⟩
   · ring
   · linarith
theorem full_geometric_band {k θ:ℝ}(hk:1≤k)(hs:0<sin θ)(hc:0<cos θ)(B P X Y:ℝ):
 bandHodge (k-1) θ=level k*band (k-1) θ ∧
 kinetic (level k) X Y+mass (level k) B P=
 ((k+1)/(2*(k+2)))*proca (k^2-1) (light k B P) (light k X Y)+
 ((k+3)/(2*(k+2)))*proca ((k+3)*(k+5)) (heavy k B P) (heavy k X Y) ∧
 (∀ d,admissible (k^2-1) d ↔ d=k+2) ∧
 (∀ d,admissible ((k+3)*(k+5)) d ↔ d=k+6):=by
 refine ⟨?_,diagonal hk _ _ _ _,fun d=>light_iff hk,fun d=>heavy_iff hk⟩
 rw [transverse_band (k-1) θ hs hc,level];ring
end AdS5CFT4.Protected.KK.RVector
#print axioms AdS5CFT4.Protected.KK.RVector.full_geometric_band
