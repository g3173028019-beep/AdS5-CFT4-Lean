import AdS5CFT4.Protected.TracelessPowerCoordinates
import AdS5CFT4.Protected.HolomorphicInvariantTraceRing
import AdS5CFT4.Protected.CenterGroundProjection

/-! Actual compact-conjugation invariant holomorphic polynomial
algebra and its center-ground subalgebra. Their coordinate map is
literal diagonal restriction followed by the earlier symmetric
quotient. Injectivity on the center-ground ring is proved from
true Hermitian polynomial separation and traceless projection,
including arbitrary nonnormal complex matrices. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open MvPolynomial Matrix Finset
open AdS5CFT4.Protected.TraceSplit (P tr centerDeriv eval_tr)
open AdS5CFT4.Protected.Traceless
open AdS5CFT4.Protected.PolynomialTriangular
open AdS5CFT4.Protected.OneBridge (center_ground_fixed)
open AdS4CFT3.M2ActualProtectedDiagonalTraceSpace (DiagPoly diagonalRestrict eval_diagonalRestrict)
open AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation (Mat readMatrix)
open AdS4CFT3.M2ActualProtectedTraceHermitianRestriction (hermitian_polynomial_separates)
open scoped Classical ComplexConjugate

def matrixInv(N:ℕ):Subalgebra ℂ (P N) where
 carrier:={F|invariantU F}
 zero_mem':=by intro U hu hv A;simp
 one_mem':=by intro U hu hv A;simp
 add_mem':=by intro F G hF hG U hu hv A;simp only [map_add,hF U hu hv A,hG U hu hv A]
 mul_mem':=by intro F G hF hG U hu hv A;simp only [map_mul,hF U hu hv A,hG U hu hv A]
 algebraMap_mem':=by intro c U hu hv A;simp

def centeredInv(N:ℕ):Subalgebra ℂ (P N) where
 carrier:={F|invariantU F∧centerDeriv F=0}
 zero_mem':=⟨(matrixInv N).zero_mem,by simp [centerDeriv]⟩
 one_mem':=⟨(matrixInv N).one_mem,center_one⟩
 add_mem':=by
  rintro F G ⟨hF,cF⟩ ⟨hG,cG⟩
  exact ⟨(matrixInv N).add_mem hF hG,by simp only [centerDeriv,map_add,sum_add_distrib] at cF cG ⊢;rw [cF,cG,add_zero]⟩
 mul_mem':=by
  rintro F G ⟨hF,cF⟩ ⟨hG,cG⟩
  exact ⟨(matrixInv N).mul_mem hF hG,by rw [center_mul,cF,cG,zero_mul,mul_zero,add_zero]⟩
 algebraMap_mem':=by intro c;exact ⟨(matrixInv N).algebraMap_mem c,center_C c⟩

lemma centered_inv_le(N:ℕ):centeredInv N≤matrixInv N:=fun _ h=>h.1

def invDiag(N:ℕ):matrixInv N→ₐ[ℂ]SymPoly N where
 toFun F:=⟨diagonalRestrict F.val,invariant_diag_sym F.val F.property⟩
 map_one':=Subtype.ext (map_one diagonalRestrict)
 map_zero':=Subtype.ext (map_zero diagonalRestrict)
 map_mul' F G:=Subtype.ext (map_mul diagonalRestrict F.val G.val)
 map_add' F G:=Subtype.ext (map_add diagonalRestrict F.val G.val)
 commutes' z:=Subtype.ext (diagonalRestrict.commutes z)

def invCoord(r:ℕ):matrixInv (r+1)→ₐ[ℂ]Poly r:=(dropCenterAlg r).comp (invDiag (r+1))
def centeredCoord(r:ℕ):centeredInv (r+1)→ₐ[ℂ]Poly r:=(invCoord r).comp (Subalgebra.inclusion (centered_inv_le _))

lemma invariant_trace(N q:ℕ)(hq:0<q):invariantU (tr N q):=by
 rw [AdS5CFT4.Protected.TraceSplit.literal_cycle N q hq]
 exact (gram_is_invariant _ (literal_mem_gram N q _)).2

def invTrace(N q:ℕ)(hq:0<q):matrixInv N:=⟨tr N q,invariant_trace N q hq⟩

theorem actual_power_coord(r q:ℕ)(hq:0<q):invCoord r (invTrace (r+1) q hq)=powerCoord r q:=by
 unfold invCoord powerCoord dropCenterAlg
 change dropCenter r (invDiag (r+1) (invTrace (r+1) q hq))=dropCenter r (AdS5CFT4.Protected.SingleTrace.power (r+1) q)
 apply congrArg (dropCenter r)
 apply Subtype.ext
 apply MvPolynomial.funext
 intro v
 change eval v (diagonalRestrict (tr (r+1) q))=_
 rw [eval_diagonalRestrict,eval_tr,AdS5CFT4.Protected.SingleTrace.actual_matrix]

lemma invariant_diag_zero(N:ℕ)(F:P N)(hF:invariantU F)(hd:diagonalRestrict F=0):F=0:=by
 apply hermitian_polynomial_separates
 intro A ha
 let U:=ha.eigenvectorUnitary
 let v:Fin N→ℂ:=Complex.ofReal ∘ ha.eigenvalues
 have hs:A=(U:Mat N)*diagonal v*star (U:Mat N):=by
  rw [ha.spectral_theorem,Unitary.conjStarAlgAut_apply];rfl
 have hu:(U:Mat N)*star (U:Mat N)=1:=Unitary.coe_mul_star_self U
 have hv:star (U:Mat N)*(U:Mat N)=1:=Unitary.coe_star_mul_self U
 rw [hs]
 change eval (readMatrix ((U:Mat N)*diagonal v*(U:Mat N)ᴴ)) F=_
 rw [hF _ hu hv,←eval_diagonalRestrict,hd,map_zero]

lemma center_diagonal_matrix(N:ℕ)(v:Fin N→ℂ):
 tracelessPart (diagonal v)=diagonal (fun i=>v i-(∑j,v j)/N):=by
 ext i j
 by_cases h:i=j
 · subst j;simp [tracelessPart,Matrix.sub_apply]
 · simp [tracelessPart,Matrix.sub_apply,Matrix.one_apply_ne h,Matrix.diagonal_apply_ne _ h]

theorem centered_coord_zero(r:ℕ)(F:centeredInv (r+1))(H:centeredCoord r F=0):F.val=0:=by
 let K:SymPoly (r+1):=invDiag (r+1) (Subalgebra.inclusion (centered_inv_le _) F)
 have K0:dropCenter r K=0:=H
 obtain ⟨Q,hQ⟩:elementary (r+1) 1∣K:=(dropCenter_eq_zero r K).mp K0
 have D:diagonalRestrict F.val=total (r+1)*(Q:DiagPoly (r+1)):=by
  have T:=congrArg Subtype.val hQ
  change diagonalRestrict F.val=(elementary (r+1) 1).val*Q.val at T
  rw [←total_sym] at T
  exact T
 apply invariant_diag_zero (r+1) F.val F.property.1
 apply MvPolynomial.funext;intro v
 rw [map_zero,eval_diagonalRestrict]
 let w:Fin (r+1)→ℂ:=fun i=>v i-(∑j,v j)/(r+1:ℕ)
 have E:tracelessPart (diagonal v)=diagonal w:=center_diagonal_matrix _ _
 have hw:(∑i,w i)=0:=by
  have hh:=tracelessPart_trace (Nat.succ_ne_zero r) (diagonal v)
  rw [E,Matrix.trace_diagonal] at hh;exact hh
 calc
  _=eval (readMatrix (tracelessPart (diagonal v))) F.val:=by
   rw [←Traceless.eval_project,center_ground_fixed F.val F.property.2]
  _=eval w (diagonalRestrict F.val):=by rw [E,eval_diagonalRestrict]
  _=_:=by rw [D,map_mul];simp [total,hw]

theorem centered_coord_injective(r:ℕ):Function.Injective (centeredCoord r):=by
 intro F G H
 have E:centeredCoord r (F-G)=0:=by rw [map_sub,H,sub_self]
 have V:=centered_coord_zero r (F-G) E
 apply Subtype.ext
 exact sub_eq_zero.mp V

#print axioms actual_power_coord
#print axioms centered_coord_zero
#print axioms centered_coord_injective
end AdS5CFT4.Protected.SingleParticle
