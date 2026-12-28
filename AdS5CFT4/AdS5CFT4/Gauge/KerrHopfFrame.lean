import AdS5CFT4.Gauge.KerrExtremeGeometry
import AdS4CFT3.RoundThreeFrame
/-! Actual exterior derivatives of a radial static Hopf reduction.
Work in proper radial coordinate, original (dt,ds,σ₂,σ₃,σ₁)
frame; dσ_i are the true round SU2 left-invariant frame brackets.
The off-diagonal electric gauge potential uses the same Hopf
normalization as the independent rotating black hole. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrHopf
open Real Finset
open scoped BigOperators
abbrev Ix:=Fin 5
def wedge(i j a b:Ix):ℝ:=(if i=a ∧ j=b then 1 else 0)-(if i=b ∧ j=a then 1 else 0)
structure Coeff where
  A : ℝ
  U : ℝ
  V : ℝ
  p : ℝ
  q : ℝ
  d : ℝ
  f : ℝ
def coframe(T X Y a:ℝ)(i j:Ix):ℝ:=
  ![![T,0,0,0,0],![0,1,0,0,0],![0,0,X,0,0],![0,0,0,X,0],![Y*a,0,0,0,Y]] i j
def frame(T X Y a:ℝ)(i j:Ix):ℝ:=
  ![![1/T,0,0,0,-a/T],![0,1,0,0,0],![0,0,1/X,0,0],![0,0,0,1/X,0],![0,0,0,0,1/Y]] i j
theorem actual_dual {T X Y a:ℝ}(ht:T≠0)(hx:X≠0)(hy:Y≠0)(i j:Ix):
    ∑k:Ix,coframe T X Y a i k*frame T X Y a j k=if i=j then 1 else 0:=by
  fin_cases i <;>fin_cases j <;>norm_num [coframe,frame,Fin.sum_univ_succ,ht,hx,hy]
  <;>field_simp [ht,hx,hy] <;>ring
def dRaw(T X Y a A U V b:ℝ)(k i j:Ix):ℝ:=
  ![T*A*wedge 1 0 i j,
    0,
    X*U*wedge 1 2 i j-2*X*wedge 3 4 i j,
    X*U*wedge 1 3 i j-2*X*wedge 4 2 i j,
    Y*V*wedge 1 4 i j+Y*(V*a+b)*wedge 1 0 i j-2*Y*wedge 2 3 i j] k
def dFrame(C:Coeff)(k i j:Ix):ℝ:=
  ![C.A*wedge 1 0 i j,0,
    C.U*wedge 1 2 i j-2*C.p*wedge 3 4 i j+2*C.d*wedge 3 0 i j,
    C.U*wedge 1 3 i j-2*C.p*wedge 4 2 i j+2*C.d*wedge 0 2 i j,
    C.V*wedge 1 4 i j-2*C.q*wedge 2 3 i j+C.f*wedge 1 0 i j] k
def physicalCoeff(T X Y a A U V b:ℝ):Coeff:=⟨A,U,V,1/Y,Y/X^2,a/T,Y*b/T⟩
def pair(G:Ix→Ix→ℝ)(v w:Ix→ℝ):ℝ:=∑m:Ix,∑n:Ix,G m n*v m*w n
private theorem pair_scale(c:ℝ)(G:Ix→Ix→ℝ)(v w:Ix→ℝ):
    pair (fun m n=>c*G m n) v w=c*pair G v w:=by
  unfold pair
  simp_rw [mul_assoc,←Finset.mul_sum]
private theorem pair_sub(G H:Ix→Ix→ℝ)(v w:Ix→ℝ):
    pair (fun m n=>G m n-H m n) v w=pair G v w-pair H v w:=by
  unfold pair
  simp_rw [sub_mul,Finset.sum_sub_distrib]
private theorem pair_add(G H:Ix→Ix→ℝ)(v w:Ix→ℝ):
    pair (fun m n=>G m n+H m n) v w=pair G v w+pair H v w:=by
  unfold pair
  simp_rw [add_mul,Finset.sum_add_distrib]
private theorem pair_zero(v w:Ix→ℝ):pair (fun _ _=>0) v w=0:=by simp [pair]
private theorem pair_wedge(a b:Ix)(v w:Ix→ℝ):
    pair (wedge a b) v w=v a*w b-v b*w a:=by
  unfold pair wedge
  simp_rw [sub_mul,Finset.sum_sub_distrib,ite_and,ite_mul,one_mul,zero_mul]
  simp
theorem actual_dframe {T X Y a A U V b:ℝ}(ht:T≠0)(hx:X≠0)(hy:Y≠0)(k i j:Ix):
    ∑m:Ix,∑n:Ix,dRaw T X Y a A U V b k m n*frame T X Y a i m*frame T X Y a j n=
    dFrame (physicalCoeff T X Y a A U V b) k i j:=by
  change pair (dRaw T X Y a A U V b k) (frame T X Y a i) (frame T X Y a j)=_
  fin_cases k
  · change pair (fun m n=>T*A*wedge 1 0 m n) _ _=_
    rw [pair_scale,pair_wedge]
    fin_cases i <;>fin_cases j <;>norm_num [dFrame,physicalCoeff,frame,wedge,ht,hx,hy] <;>try field_simp [ht,hx,hy] <;>ring
  · change pair (fun _ _=>0) _ _=0
    rw [pair_zero]
  · change pair (fun m n=>X*U*wedge 1 2 m n-2*X*wedge 3 4 m n) _ _=_
    rw [pair_sub,pair_scale,pair_scale,pair_wedge,pair_wedge]
    fin_cases i <;>fin_cases j <;>norm_num [dFrame,physicalCoeff,frame,wedge,ht,hx,hy] <;>try field_simp [ht,hx,hy] <;>ring
  · change pair (fun m n=>X*U*wedge 1 3 m n-2*X*wedge 4 2 m n) _ _=_
    rw [pair_sub,pair_scale,pair_scale,pair_wedge,pair_wedge]
    fin_cases i <;>fin_cases j <;>norm_num [dFrame,physicalCoeff,frame,wedge,ht,hx,hy] <;>try field_simp [ht,hx,hy] <;>ring
  · change pair (fun m n=>Y*V*wedge 1 4 m n+Y*(V*a+b)*wedge 1 0 m n-2*Y*wedge 2 3 m n) _ _=_
    rw [pair_sub,pair_add,pair_scale,pair_scale,pair_scale,pair_wedge,pair_wedge,pair_wedge]
    fin_cases i <;>fin_cases j <;>norm_num [dFrame,physicalCoeff,frame,wedge,ht,hx,hy] <;>try field_simp [ht,hx,hy] <;>ring
/-- Genuine radial and shifted gauge coefficients of the original
coframe ordinary derivatives, before the angular dσ terms. -/
theorem actual_radial_gauge {A U V a:ℝ→ℝ}{s A1 U1 V1 b:ℝ}
    (DA:HasDerivAt A A1 s)(DU:HasDerivAt U U1 s)(DV:HasDerivAt V V1 s)(Dg:HasDerivAt a b s):
    HasDerivAt (fun t=>exp (A t)) (exp (A s)*A1) s ∧
    HasDerivAt (fun t=>exp (U t)) (exp (U s)*U1) s ∧
    HasDerivAt (fun t=>exp (V t)) (exp (V s)*V1) s ∧
    HasDerivAt (fun t=>exp (V t)*a t) (exp (V s)*(V1*a s+b)) s:=by
  refine ⟨DA.exp,DU.exp,DV.exp,?_⟩
  apply (DV.exp.mul Dg).congr_deriv
  ring
#print axioms actual_dual
#print axioms actual_dframe
#print axioms actual_radial_gauge
end AdS5CFT4.Gauge.KerrHopf
