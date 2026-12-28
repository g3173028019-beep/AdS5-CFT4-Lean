import AdS5CFT4.Moduli.D3GlobalRicci
/-! Tensor-type global AdS5 metric perturbation in the actual round
ingoing frame. h_{ij}=r² H(v,r) T_{ij}(angles), h_{aμ}=0. Retain
the noncoordinate unit-quaternion angular derivative and its
Levi-Civita epsilon correction. The warp connection comes from
Moduli.Global.round_components (actual Koszul), not from a scalar
wave assumed to describe a graviton. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalGraviton
open AdS5CFT4.Moduli.Black
open AdS5CFT4.Moduli.Black.Ix
open AdS5CFT4.Moduli.Global (roundConnection angular bracketCoeff)
open AdS4CFT3.OneLoop.Frame (eps)
open Finset
open scoped BigOperators

abbrev Tensor:=Fin 3→Fin 3→ℝ
abbrev D1:=Fin 3→Tensor
abbrev D2:=Fin 3→D1
def C (u f df:ℝ)(k a b:Ix):ℝ:=symbols 1 u f df k a b+angular k a b
theorem actual_connection {L u:ℝ}(hu:0<u)(k a b:Ix):
    roundConnection (AdS5CFT4.Moduli.Global.F L 0) u k a b=
      C u (AdS5CFT4.Moduli.Global.F L 0 u) (AdS5CFT4.Moduli.Global.FD L 0 u) k a b:=
    AdS5CFT4.Moduli.Global.round_components hu (AdS5CFT4.Moduli.Global.dF L 0 hu) k a b

def h (u H:ℝ)(T:Tensor):Ix→Ix→ℝ
  | .x i,.x j=>u^2*H*T i j
  | _,_=>0
def partialH (u H Hv Hr:ℝ)(T:Tensor)(D:D1):Ix→Ix→Ix→ℝ
  | .v,.x i,.x j=>u^2*Hv*T i j
  | .r,.x i,.x j=>(2*u*H+u^2*Hr)*T i j
  | .x k,.x i,.x j=>u^2*H*D k i j
  | _,_,_=>0
def intrinsicD(T:Tensor)(D:D1)(a i j:Fin 3):ℝ:=
    D a i j-∑p:Fin 3,eps a i p*T p j-∑p:Fin 3,eps a j p*T i p
def covH (u f df H Hv Hr:ℝ)(T:Tensor)(D:D1)(a i j:Ix):ℝ:=
    partialH u H Hv Hr T D a i j-
      sum5 (fun p=>C u f df p a i*h u H T p j)-
      sum5 (fun p=>C u f df p a j*h u H T i p)
def expectedD (u H Hv Hr:ℝ)(T:Tensor)(D:D1):Ix→Ix→Ix→ℝ
  | .v,.x i,.x j=>u^2*Hv*T i j
  | .r,.x i,.x j=>u^2*Hr*T i j
  | .x k,.x i,.x j=>u^2*H*intrinsicD T D k i j
  | .x k,.r,.x j=> -u*H*T k j
  | .x k,.x i,.r=> -u*H*T i k
  | _,_,_=>0

theorem actual_first_covariant {u:ℝ}(hu:0<u)(f df H Hv Hr:ℝ)(T:Tensor)(D:D1)(a i j:Ix):
    covH u f df H Hv Hr T D a i j=expectedD u H Hv Hr T D a i j:=by
  cases a <;>cases i <;>cases j <;>
    simp [covH,partialH,expectedD,h,C,symbols,angular,sum5,intrinsicD,ite_mul,mul_ite]
  all_goals try rw [←Finset.mul_sum]
  all_goals try rw [←Finset.mul_sum]
  all_goals try field_simp [hu.ne']
  all_goals try ring
  all_goals simp only [Finset.mul_sum,mul_assoc]

theorem physical_first_covariant {L u:ℝ}(hu:0<u)(H Hv Hr:ℝ)(T:Tensor)(D:D1)(a i j:Ix):
    partialH u H Hv Hr T D a i j-
       sum5 (fun p=>roundConnection (AdS5CFT4.Moduli.Global.F L 0) u p a i*h u H T p j)-
       sum5 (fun p=>roundConnection (AdS5CFT4.Moduli.Global.F L 0) u p a j*h u H T i p)=
       expectedD u H Hv Hr T D a i j:=by
  simp_rw [actual_connection hu]
  exact actual_first_covariant hu _ _ _ _ _ _ _ _ _ _

theorem actual_trace {u:ℝ}(hu:0<u)(f H:ℝ)(T:Tensor):
    sum5 (fun a=>sum5 (fun b=>inverse 1 u f a b*h u H T a b))=
      H*∑k:Fin 3,T k k:=by
  unfold sum5
  simp [inverse,h,ite_mul,mul_ite,Finset.mul_sum,hu.ne']
  apply sum_congr rfl
  intro k hk
  field_simp [hu.ne']

theorem actual_divergence {u:ℝ}(hu:0<u)(f df H Hv Hr:ℝ)(T:Tensor)(D:D1)(j:Ix):
    sum5 (fun a=>sum5 (fun b=>inverse 1 u f a b*covH u f df H Hv Hr T D a b j))=
      (match j with
      | .x k=>H*∑a:Fin 3,intrinsicD T D a a k
      | .r=> -(H/u)*∑a:Fin 3,T a a
      | .v=>0):=by
  simp_rw [actual_first_covariant hu]
  cases j <;>simp [sum5,inverse,expectedD,ite_mul,mul_ite,Finset.mul_sum]
  all_goals try (apply sum_congr rfl;intro k hk;field_simp [hu.ne'] <;>ring)
#print axioms actual_first_covariant
#print axioms physical_first_covariant
#print axioms actual_trace
#print axioms actual_divergence
end AdS5CFT4.Gauge.GlobalGraviton
