import AdS5CFT4.Protected.GlobalTwoFormCoexactExterior
import AdS5CFT4.Protected.GiantWorldvolumeVectorMode
/-! The nonconstant coexact angular primary in every n≥0 is
the actual quaternion polynomial seed already obtained by
real differentiation on the round S³, not an assumed formal
curl eigenvalue. Here all original angular derivatives are
bound to the new two-form exterior product. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm.Coexact
open AdS4CFT3.OneLoop.Frame
open AdS5CFT4.Protected.GiantFluct
open AdS5CFT4.Protected.GlobalTwoForm (rowTriple rowSlot angularIndex)
open AdS5CFT4.Protected.KK.ThreeForm (Idx Slot Coeff)
open Complex Finset Matrix
open scoped Quaternion

def Y(n:ℕ)(q:H):Fin 3→ℂ:=fun i=>positiveVec n 0 1 i q
def DY(n:ℕ)(q:H):Fin 3→Fin 3→ℂ:=fun i j=>E i (positiveVec n 0 1 j) q

theorem actual_curl_div(n:ℕ)(q:H):
 (∀i:Fin 3,cartCurl (Y n q) (DY n q) i=(n+2:ℕ)*Y n q i) ∧
 (∑i:Fin 3,DY n q i i)=0:=by
 constructor
 · intro i
   have H:=congrFun (congrFun (actual_positive_curl_eigen n 0 1) i) q
   change cartCurl (fun j=>positiveVec n 0 1 j q) (fun j k=>E j (positiveVec n 0 1 k) q) i=(n+2:ℕ)*Y n q i
   simpa [bodyCurl,scaleVec,Y] using H
 · exact actual_positive_div_zero n 0 1 q

lemma E_const_zero(a:Fin 3)(q:H):E a (fun _=>0) q=0:=by unfold E;simp

theorem actual_angular_partial(n:ℕ)(q:H)(a:Fin 3)(f g h:ℂ)(i j:Idx):
 E a (fun q=>fullGeneral f g h (Y n q) i j) q=
 fullGeneral f g h (DY n q a) i j:=by
 have J(c:ℂ)(k:Fin 3):E a (fun q=>c*Y n q k) q=c*DY n q a k:=
   E_scale c a (positive_vec_diff n 0 1 k q)
 have Jn(c:ℂ)(k:Fin 3):E a (fun q=> -(c*Y n q k)) q= -(c*DY n q a k):=by
   simpa only [neg_mul] using J (-c) k
 fin_cases i <;>fin_cases j <;>simp [fullGeneral,J,Jn,E_const_zero]

theorem actual_coexact_exterior(n:ℕ)(q:H)(f g h ft gt ht fr gr hr:ℂ)(r:Fin 10):
 extGeneral f g h ft gt ht fr gr hr (Y n q) (DY n q) (rowTriple r).1 (rowTriple r).2.1 (rowTriple r).2.2=
 threeAll (Y n q) (gt-fr) (ht+((n:ℂ)+2)*f) (hr+((n:ℂ)+2)*g) (rowSlot r):=by
 have ⟨C,S⟩:=actual_curl_div n q
 exact actual_all_exterior_rows f g h ft gt ht fr gr hr ((n:ℂ)+2) (Y n q) (DY n q)
   (fun i=>by simpa using C i) S r

theorem original_seed_nonzero(n:ℕ):Y n 1 0=1:=actual_seed_value n

#print axioms actual_angular_partial
#print axioms actual_coexact_exterior
#print axioms original_seed_nonzero
end AdS5CFT4.Protected.GlobalTwoForm.Coexact
