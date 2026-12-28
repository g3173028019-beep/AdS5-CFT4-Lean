import AdS5CFT4.Protected.GiantDoubleCofactorExpansion
import AdS5CFT4.Protected.SingleBridgePolarization
import AdS5CFT4.Protected.GiantMarkedWordGram
/-! The literal original marked determinant det(Z+tA+sB):
two independent complex-parameter derivatives at zero are exactly
the contracted true double cofactor. No inverse Z needed. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantCofactor
open Finset MvPolynomial Matrix
open AdS5CFT4.Protected.OneBridge (directionalValue directionalJet actual_directional_value)
open scoped Classical
variable {N:ℕ}
abbrev E(N:ℕ):=Exterior.Edge N

def doubleMarkedValue(z u v:Entries N):ℂ:=
 ∑e:E N,∑f:E N,eval z (doubleCofactor e.1 e.2 f.1 f.2)*u e*v f

lemma original_det_eval(z:Entries N):eval z (Exterior.entries N).det=(actualMatrix z).det:=by
 rw [RingHom.map_det]
 congr 1
 ext i j
 simp [Exterior.entries,actualMatrix]

theorem actual_double_mark(z u v:Entries N):
 deriv (fun s:ℂ=>deriv (fun t:ℂ=>(actualMatrix (fun e=>z e+s*v e+t*u e)).det) 0) 0=
 doubleMarkedValue z u v:=by
 have Hjets:(fun s:ℂ=>deriv (fun t:ℂ=>(actualMatrix (fun e=>z e+s*v e+t*u e)).det) 0)=
  fun s:ℂ=>∑e:E N,u e*directionalValue (pderiv e (Exterior.entries N).det) z v s:=by
   funext s
   simp_rw [←original_det_eval]
   change deriv (directionalValue (Exterior.entries N).det (fun e=>z e+s*v e) u) 0=_
   rw [(actual_directional_value _ _ _).deriv]
   rfl
 rw [Hjets]
 have D:HasDerivAt (fun s:ℂ=>∑e:E N,u e*directionalValue (pderiv e (Exterior.entries N).det) z v s)
   (∑e:E N,u e*directionalJet (pderiv e (Exterior.entries N).det) z v) 0:=by
   have K:=HasDerivAt.sum (u:=(univ:Finset (E N))) (fun e _=>(actual_directional_value (pderiv e (Exterior.entries N).det) z v).const_mul (u e))
   convert K using 1
   funext s
   simp [Finset.sum_apply,Pi.mul_apply]
 rw [D.deriv]
 unfold directionalJet doubleMarkedValue
 simp_rw [mul_sum]
 apply sum_congr rfl
 intro e _
 apply sum_congr rfl
 intro f _
 change u e*(v f*eval z (pderiv f (pderiv e (Exterior.entries N).det)))=
   eval z (pderiv f (pderiv e (Exterior.entries N).det))*u e*v f
 ring

#print axioms actual_double_mark
end AdS5CFT4.Protected.GiantCofactor
