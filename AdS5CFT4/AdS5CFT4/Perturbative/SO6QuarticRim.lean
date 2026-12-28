import AdS5CFT4.Gauge.StressTrace
import AdS5CFT4.SUSY.ScalarPolarization
/-! # Four scalar color-ordered vertex from the actual 4d SYM potential
Put four independently polarized elementary color matrices around a marked
oriented face. The ordinary matrix trace automatically sums all four cyclic
placements of the vertex. This is an extraction of the complex multilinear
coefficient of the real action, not a non-Hermitian physical background. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SO6
open Matrix AdS5CFT4.Gauge AdS5CFT4.SUSY.Polarized
open scoped BigOperators
set_option linter.unusedSimpArgs false
abbrev F:=Fin 6
abbrev Legs:=Fin 4→Source
def shift (n:Fin 4) (u:Fin 4→ℂ):Colour 4 ℂ:=fun i j=>if j=i+n then u i else 0
theorem shift_mul (n m:Fin 4) (u v:Fin 4→ℂ):
    shift n u*shift m v=shift (n+m) (fun i=>u i*v (i+n)):=by
  ext i j;rw [Matrix.mul_apply];unfold shift
  rw [Finset.sum_eq_single (i+n) (fun b _ h=>by simp [h]) (by simp)]
  by_cases h:j=i+(n+m) <;> simp [add_assoc,h]
theorem shift_sub (n:Fin 4) (u v:Fin 4→ℂ):shift n u-shift n v=shift n (fun i=>u i-v i):=by
  ext i j;simp only [shift,Matrix.sub_apply];split <;>simp
def fields (u:Legs) (a:F):Colour 4 ℂ:=shift 1 (fun i=>u i a)
def biv (u v:Source) (a b:F):=u a*v b-u b*v a
theorem rim_bracket (u:Legs) (a b:F): bracket (fields u a) (fields u b)=
    shift 2 (fun i=>biv (u i) (u (i+1)) a b):=by
  unfold bracket fields;rw [shift_mul,shift_mul,shift_sub];rfl
theorem trace_pair (u:Legs) (a b:F):
    pair (bracket (fields u a) (fields u b)) (bracket (fields u a) (fields u b))=
    ∑i:Fin 4,biv (u i) (u (i+1)) a b*biv (u (i+2)) (u (i+2+1)) a b:=by
  rw [rim_bracket,pair,shift_mul,show (2+2:Fin 4)=0 by decide]
  simp [trace,diag,shift]

theorem dot_comm (u v:Source):dot6 u v=dot6 v u:=by unfold dot6;simp_rw [mul_comm]
theorem contract (u v w z:Source):∑a:F,∑b:F,biv u v a b*biv w z a b=
    2*(dot6 u w*dot6 v z-dot6 u z*dot6 v w):=by
  have one (u v w z:Source):(∑a:F,∑b:F,(u a*w a)*(v b*z b))=dot6 u w*dot6 v z:=by
    unfold dot6;rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;rw [Finset.mul_sum]
  have Q (a b:F):biv u v a b*biv w z a b=
      (u a*w a)*(v b*z b)-(u a*z a)*(v b*w b)-(v a*w a)*(u b*z b)+(v a*z a)*(u b*w b):=by unfold biv;ring
  simp only [Q,Finset.sum_add_distrib,Finset.sum_sub_distrib,one];ring

/-- Incoming u,v and outgoing w,z; orientation around the face is u,v,z,w. -/
def quartic (u v w z:Source):=dot6 u v*dot6 w z+dot6 u w*dot6 v z-2*dot6 u z*dot6 v w
theorem original_density (u v w z:Source):
    -(1/4:ℂ)*potentialSquare (fields ![u,v,z,w])=quartic u v w z:=by
  let U:Legs:=![u,v,z,w]
  have S:potentialSquare (fields U)=∑i:Fin 4,2*(dot6 (U i) (U (i+2))*dot6 (U (i+1)) (U (i+2+1))-
      dot6 (U i) (U (i+2+1))*dot6 (U (i+1)) (U (i+2))):=by
    unfold potentialSquare;simp only [trace_pair]
    simp_rw [Finset.sum_comm (s:=(Finset.univ:Finset F)) (t:=(Finset.univ:Finset (Fin 4)))]
    simp only [contract]
  change -(1/4:ℂ)*potentialSquare (fields U)=_
  rw [S,Fin.sum_univ_four]
  change -(1/4:ℂ)*(2*(dot6 u z*dot6 v w-dot6 u w*dot6 v z)+
    2*(dot6 v w*dot6 z u-dot6 v u*dot6 z w)+
    2*(dot6 z u*dot6 w v-dot6 z v*dot6 w u)+
    2*(dot6 w v*dot6 u z-dot6 w z*dot6 u v))=_
  rw [dot_comm z u,dot_comm v u,dot_comm z w,dot_comm w v,dot_comm z v,dot_comm w u]
  unfold quartic;ring
end AdS5CFT4.Perturbative.SO6
#print axioms AdS5CFT4.Perturbative.SO6.original_density
