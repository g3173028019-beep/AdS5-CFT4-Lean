import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid.RadialJacobian
open Real Finset BigOperators
abbrev V:=Fin 4→ℝ
def dot (v w:V):ℝ:=∑i,v i*w i
def proj (r:ℝ)(v w:V):V:=fun i=>(w i-v i*dot v w)/r
theorem actual_normalized_jet (z:ℝ→V)(R:ℝ→ℝ)(v w:V){t r:ℝ}(rp:0<r)
    (hr:R t=r)(hz:∀i,z t i=r*v i)(hR:HasDerivAt R (dot v w) t)
    (hZ:∀i,HasDerivAt (fun s=>z s i) (w i) t)(i:Fin 4):
    HasDerivAt (fun s=>z s i/R s) (proj r v w i) t:=by
  apply ((hZ i).div hR (by rw [hr];exact rp.ne')).congr_deriv
  rw [hr,hz i];unfold proj;field_simp [rp.ne'] <;> ring

def gram (r:ℝ)(v:V)(e:Fin 3→V):Matrix (Fin 3) (Fin 3) ℝ:=fun i j=>dot (proj r v (e i)) (proj r v (e j))
def rankGram (r:ℝ)(u:Fin 3→ℝ):Matrix (Fin 3) (Fin 3) ℝ:=fun i j=>((if i=j then 1 else 0)-u i*u j)/r^2
theorem actual_projected_gram (r:ℝ)(rn:r≠0)(v:V)(e:Fin 3→V)(hv:dot v v=1)
    (he:∀ i j,dot (e i) (e j)=(if i=j then 1 else 0)):
    gram r v e=rankGram r (fun i=>dot v (e i)):=by
  ext i j
  change dot (proj r v (e i)) (proj r v (e j))=_
  let a:=dot v (e i);let b:=dot v (e j)
  change (∑k:Fin 4,((e i k-v k*a)/r)*((e j k-v k*b)/r))=((if i=j then 1 else 0)-a*b)/r^2
  have E(k:Fin 4):((e i k-v k*a)/r)*((e j k-v k*b)/r)=
       (e i k*e j k-b*(v k*e i k)-a*(v k*e j k)+(a*b)*(v k*v k))/r^2:=by
    field_simp [rn];ring
  simp_rw [E]
  rw [←sum_div]; simp_rw [sum_add_distrib,sum_sub_distrib,←mul_sum]
  change (dot (e i) (e j)-b*dot v (e i)-a*dot v (e j)+a*b*dot v v)/r^2=_
  rw [he,hv]
  change ((if i=j then 1 else 0)-b*a-a*b+a*b*1)/r^2=_
  ring

theorem actual_rank_det (r:ℝ)(rn:r≠0)(w:Fin 3→ℝ):
    (rankGram r w).det=(1-∑i,(w i)^2)/r^6:=by
  simp [rankGram,Matrix.det_fin_three,Fin.sum_univ_succ]
  field_simp [rn] <;> ring

theorem actual_positive_jacobian (r:ℝ)(rp:0<r)(v u:V)(e:Fin 3→V)(hv:dot v v=1)
    (he:∀ i j,dot (e i) (e j)=(if i=j then 1 else 0))
    (frame:(dot u v)^2+(∑i:Fin 3,(dot v (e i))^2)=1)(d:0<dot u v):
    sqrt (gram r v e).det=dot u v/r^3:=by
  rw [actual_projected_gram r rp.ne' v e hv he,actual_rank_det r rp.ne']
  rw [show 1-(∑i:Fin 3,(dot v (e i))^2)=(dot u v)^2 by linarith [frame]]
  rw [show (dot u v)^2/r^6=(dot u v/r^3)^2 by ring,Real.sqrt_sq (by positivity)]

def d (c q:ℝ):ℝ:=sqrt (c+q^2)
def r (c q:ℝ):ℝ:=d c q-q
def wgt (c q:ℝ):ℝ:=(r c q*d c q)⁻¹
theorem forward_radius (c q:ℝ)(cp:0<c):0<r c q ∧ 0<d c q ∧ r c q*r c (-q)=c:=by
  have D:0<d c q:=sqrt_pos.2 (by positivity)
  have D2:(d c q)^2=c+q^2:=sq_sqrt (by positivity)
  have E:|q|<d c q:=by
    apply (sq_lt_sq₀ (abs_nonneg q) D.le).mp
    rw [sq_abs,D2];linarith
  have dn:d c (-q)=d c q:=by simp [d]
  refine ⟨by unfold r;linarith [le_abs_self q],D,?_⟩
  unfold r;rw [dn];nlinarith

theorem actual_pair_weight (c q:ℝ)(cp:0<c): (wgt c q+wgt c (-q))/2=1/c:=by
  have A:=forward_radius c q cp
  have B:=forward_radius c (-q) cp
  have dn:d c (-q)=d c q:=by simp [d]
  have S:r c q+r c (-q)=2*d c q:=by unfold r;rw [dn];ring
  unfold wgt;rw [dn]
  calc
    _=(r c q+r c (-q))/(2*r c q*r c (-q)*d c q):=by
       field_simp [A.1.ne',B.1.ne',A.2.1.ne'];ring
    _=1/c:=by rw [S,show 2*r c q*r c (-q)*d c q=2*(r c q*r c (-q))*d c q by ring,A.2.2];field_simp [cp.ne',A.2.1.ne']
#print axioms actual_normalized_jet
#print axioms actual_positive_jacobian
#print axioms actual_pair_weight
end AdS5CFT4.Moduli.Ellipsoid.RadialJacobian
