import AdS5CFT4.SUSY.AnalyticOddOrbit
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Nonempty generic bosonic open locus for both odd orbit maps.
The determinant is the genuine polynomial response matrix,
not a dimension count. Its nonzero specialization proves
the polynomial determinant is nonzero; the reverse map uses
the reversed specialization. Their product stays nonzero in
the integral domain. Every smaller prefix ≤4 of the full
orbit is also a surjective leading odd tangent response. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.AnalyticWard

lemma map_response {R S:Type*}[CommRing R][CommRing S](f:R→+*S)(x y:Points R)(U:Params R)(i:Fin 4):
 (response x y U i).map f=
 response (fun j=>(x j).map f) (fun j=>(y j).map f) (fun p=>f (U p)) i:=by
 change f.mapMatrix (response x y U i)=_
 unfold response
 simp only [map_add,map_mul]
 rfl

theorem orbitMatrix_map {R S:Type*}[CommRing R][CommRing S](f:R→+*S)(x y:Points R):
 (orbitMatrix x y).map f=orbitMatrix (fun i=>(x i).map f) (fun i=>(y i).map f):=by
 classical
 apply Matrix.ext; intro p q
 rcases p with ⟨i,a,b⟩
 change f (response x y (Pi.single q (1:R)) i a b)=response (fun j=>(x j).map f) (fun j=>(y j).map f) (Pi.single q (1:S)) i a b
 have E: (fun p:Ix=>f ((Pi.single q (1:R):Params R) p))=(Pi.single q (1:S):Params S):=by
  funext p
  by_cases h:p=q <;>simp [Pi.single_apply,h]
 have H:=congrArg (fun M:M2 S=>M a b) (map_response f x y (Pi.single q (1:R)) i)
 rw [E] at H
 exact H

abbrev Var:=Bool×Ix
abbrev P:=MvPolynomial Var ℂ
abbrev K:=FractionRing P
def xPoly:Points P:=fun i a b=>MvPolynomial.X (false,i,a,b)
def yPoly:Points P:=fun i a b=>MvPolynomial.X (true,i,a,b)
def evalAt(x y:Points ℂ):P→+*ℂ:=MvPolynomial.eval (fun v=>if v.1 then y v.2.1 v.2.2.1 v.2.2.2 else x v.2.1 v.2.2.1 v.2.2.2)
lemma eval_x(x y:Points ℂ):(fun i=>(xPoly i).map (evalAt x y))=x:=by
 funext i a b;simp [xPoly,evalAt]
lemma eval_y(x y:Points ℂ):(fun i=>(yPoly i).map (evalAt x y))=y:=by
 funext i a b;simp [yPoly,evalAt]
def detLam:P:=(orbitMatrix xPoly yPoly).det
def detPi:P:=(orbitMatrix yPoly xPoly).det
lemma eval_det_lambda(x y:Points ℂ):evalAt x y detLam=(orbitMatrix x y).det:=by
 rw [detLam,RingHom.map_det]
 change ((orbitMatrix xPoly yPoly).map (evalAt x y)).det=_
 rw [orbitMatrix_map,eval_x,eval_y]
lemma eval_det_pi(x y:Points ℂ):evalAt x y detPi=(orbitMatrix y x).det:=by
 rw [detPi,RingHom.map_det]
 change ((orbitMatrix yPoly xPoly).map (evalAt x y)).det=_
 rw [orbitMatrix_map,eval_y,eval_x]
theorem det_lambda_ne:detLam≠0:=by
 intro h
 have E:=eval_det_lambda sampleX sampleY
 rw [h,map_zero] at E
 exact sample_det_nonzero E.symm
theorem det_pi_ne:detPi≠0:=by
 intro h
 have E:=eval_det_pi sampleY sampleX
 rw [h,map_zero] at E
 exact sample_det_nonzero E.symm
theorem generic_open_nonzero:detLam*detPi≠0:=mul_ne_zero det_lambda_ne det_pi_ne

def xGeneric:Points K:=fun i=>(xPoly i).map (algebraMap P K)
def yGeneric:Points K:=fun i=>(yPoly i).map (algebraMap P K)
theorem generic_rank_lambda:Function.Surjective (orbitLin xGeneric yGeneric):=by
 apply orbit_surjective
 have H:algebraMap P K detLam≠0:=fun he=>det_lambda_ne ((IsFractionRing.injective P K) (he.trans (map_zero _).symm))
 rw [detLam,RingHom.map_det] at H
 change ((orbitMatrix xPoly yPoly).map (algebraMap P K)).det≠0 at H
 rw [orbitMatrix_map] at H
 exact H
theorem generic_rank_pi:Function.Surjective (orbitLin yGeneric xGeneric):=by
 apply orbit_surjective
 have H:algebraMap P K detPi≠0:=fun he=>det_pi_ne ((IsFractionRing.injective P K) (he.trans (map_zero _).symm))
 rw [detPi,RingHom.map_det] at H
 change ((orbitMatrix yPoly xPoly).map (algebraMap P K)).det≠0 at H
 rw [orbitMatrix_map] at H
 exact H

abbrev Prefix(n:ℕ):=Fin n×Fin 2×Fin 2
def restrict {n:ℕ}(h:n≤4){R:Type*}(U:Params R):Prefix n→R:=
 fun p=>U (Fin.castLE h p.1,p.2)
def extend {n:ℕ}{R:Type*}[Zero R](T:Prefix n→R):Params R:=
 fun p=>if h:p.1.val<n then T (⟨p.1.val,h⟩,p.2) else 0
lemma restrict_extend {n:ℕ}(h:n≤4){R:Type*}[Zero R](T:Prefix n→R):restrict h (extend T)=T:=by
 funext ⟨i,a,b⟩
 simp [restrict,extend,i.isLt]
theorem smaller_rank {n:ℕ}(h:n≤4){R:Type*}[Field R](x y:Points R)(H:Function.Surjective (orbitLin x y)):
 Function.Surjective (fun U:Params R=>restrict h (orbitLin x y U)):=by
 intro T
 obtain ⟨U,E⟩:=H (extend T)
 exact ⟨U,by change restrict h (orbitLin x y U)=T; rw [E,restrict_extend]⟩
theorem all_odd_generic {n:ℕ}(h:n≤4):
 Function.Surjective (fun U:Params K×Params K=>(restrict h (orbitLin xGeneric yGeneric U.1),
    restrict h (orbitLin yGeneric xGeneric U.2))):=by
 intro T
 obtain ⟨a,ha⟩:=smaller_rank h _ _ generic_rank_lambda T.1
 obtain ⟨b,hb⟩:=smaller_rank h _ _ generic_rank_pi T.2
 exact ⟨(a,b),Prod.ext ha hb⟩

#print axioms generic_open_nonzero
#print axioms generic_rank_lambda
#print axioms generic_rank_pi
#print axioms all_odd_generic
end AdS5CFT4.SUSY.AnalyticWard
