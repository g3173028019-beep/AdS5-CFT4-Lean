import AdS5CFT4.Protected.PolynomialTriangularCoordinates
import AdS5CFT4.Protected.SingleTraceGenerators

/-! The actual finite-rank traceless diagonal power sums, in the
independently established elementary-generator quotient coordinates.
Newton identities prove their triangular dependence with leading
nonzero coefficient (−1)^(q+1)q. The lower-coordinate subalgebra
bound is proved for every lower trace, not inferred from a
count of generators. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open MvPolynomial Finset
open AdS5CFT4.Protected.Traceless
open AdS5CFT4.Protected.SingleTrace (power newton)
open AdS5CFT4.Protected.PolynomialTriangular
open scoped Classical

def dropCenterAlg(r:ℕ):SymPoly (r+1)→ₐ[ℂ]Poly r where
 toRingHom:=dropCenter r
 commutes' z:=by
  change ((MvPolynomial.finSuccEquiv ℂ r) ((genCoords r) (algebraMap ℂ (SymPoly (r+1)) z))).coeff 0=algebraMap ℂ (Poly r) z
  rw [AlgEquiv.commutes,AlgEquiv.commutes]
  simp

def elementaryCoord(r d:ℕ):Poly r:=dropCenter r (elementary (r+1) d)
def powerCoord(r d:ℕ):Poly r:=dropCenter r (power (r+1) d)
def coordTail(r d:ℕ):Poly r:=
 ∑a∈antidiagonal d with a.1∈Set.Ioo 0 d,(-1)^a.1*elementaryCoord r a.1*powerCoord r a.2

theorem coord_newton(r d:ℕ)(hd:0<d):
 powerCoord r d=(-1)^(d+1)*(d:Poly r)*elementaryCoord r d-coordTail r d:=by
 unfold powerCoord elementaryCoord coordTail
 rw [newton _ _ hd]
 simp only [map_sub,map_sum,map_mul,map_pow,map_neg,map_one,map_natCast]
 rfl

lemma elem_coord_one(r:ℕ):elementaryCoord r 1=0:=dropCenter_zero r

lemma elem_lower(r d k:ℕ)(hd:0<d)(hN:d≤r+1)(h:d-2<k∨d=1):
 elementaryCoord r d∈lowPoly r k:=by
 by_cases D:d=1
 · rw [D,elem_coord_one];exact Subalgebra.zero_mem _
 · let i:Fin r:=⟨d-2,by omega⟩
   have E:i.val+2=d:=by change d-2+2=d;omega
   rw [←E]
   change dropCenter r (elementary (r+1) (i.val+2))∈_
   rw [dropCenter_succ]
   exact lower_X r k i (h.resolve_right D)

theorem power_coord_support(r d:ℕ)(hd:0<d)(hN:d≤r+1):
 powerCoord r d∈lowPoly r (d-1):=by
 induction d using Nat.strong_induction_on with
 | ind d IH=>
  rw [coord_newton r d hd]
  apply (lowPoly r (d-1)).sub_mem
  · apply (lowPoly r (d-1)).mul_mem
    · exact (lowPoly r (d-1)).mul_mem
       ((lowPoly r (d-1)).pow_mem ((lowPoly r (d-1)).neg_mem (Subalgebra.one_mem _)) _)
       ((lowPoly r (d-1)).natCast_mem _)
    · exact elem_lower r d (d-1) hd hN (by omega)
  · unfold coordTail
    apply (lowPoly r (d-1)).sum_mem
    intro a ha
    obtain ⟨ha0,had⟩:0<a.1∧a.1<d:=(mem_filter.mp ha).2
    have H:a.1+a.2=d:=mem_antidiagonal.mp (mem_filter.mp ha).1
    have E:0<a.2:=by omega
    apply (lowPoly r (d-1)).mul_mem
    · exact (lowPoly r (d-1)).mul_mem
       ((lowPoly r (d-1)).pow_mem ((lowPoly r (d-1)).neg_mem (Subalgebra.one_mem _)) _)
       (elem_lower r a.1 (d-1) ha0 (by omega) (by omega))
    · exact lower_mono r (show a.2-1≤d-1 by omega) (IH a.2 (by omega) E (by omega))

theorem newton_tail_lower(r d:ℕ)(hd:2≤d)(hN:d≤r+1):
 coordTail r d∈lowPoly r (d-2):=by
 unfold coordTail
 apply (lowPoly r (d-2)).sum_mem
 intro a ha
 obtain ⟨ha0,had⟩:0<a.1∧a.1<d:=(mem_filter.mp ha).2
 have H:a.1+a.2=d:=mem_antidiagonal.mp (mem_filter.mp ha).1
 have E:0<a.2:=by omega
 apply (lowPoly r (d-2)).mul_mem
 · exact (lowPoly r (d-2)).mul_mem
     ((lowPoly r (d-2)).pow_mem ((lowPoly r (d-2)).neg_mem (Subalgebra.one_mem _)) _)
     (elem_lower r a.1 (d-2) ha0 (by omega) (by omega))
 · exact lower_mono r (show a.2-1≤d-2 by omega) (power_coord_support r a.2 E (by omega))

def leadingTrace(r:ℕ)(i:Fin r):ℂ:=(-1)^(i.val+3)*((i.val+2:ℕ):ℂ)

lemma leading_trace_nonzero(r:ℕ)(i:Fin r):leadingTrace r i≠0:=by
 unfold leadingTrace
 exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast (show i.val+2≠0 by omega))

theorem actual_trace_triangular(r:ℕ)(i:Fin r):
 powerCoord r (i.val+2)-C (leadingTrace r i)*X i∈lowPoly r i.val:=by
 rw [coord_newton r (i.val+2) (by omega)]
 have E:elementaryCoord r (i.val+2)=X i:=dropCenter_succ r i
 rw [E,leadingTrace,map_mul,map_pow,map_neg,map_one,map_natCast]
 have H: (-1:Poly r)^(i.val+2+1)*((i.val+2:ℕ):Poly r)*X i-coordTail r (i.val+2)-
  (-1:Poly r)^(i.val+3)*((i.val+2:ℕ):Poly r)*X i= -coordTail r (i.val+2):=by
  rw [show i.val+2+1=i.val+3 by omega];ring
 rw [H]
 have J:=newton_tail_lower r (i.val+2) (by omega) (by omega)
 rw [Nat.add_sub_cancel] at J
 exact (lowPoly r i.val).neg_mem J

#print axioms power_coord_support
#print axioms actual_trace_triangular
end AdS5CFT4.Protected.SingleParticle
