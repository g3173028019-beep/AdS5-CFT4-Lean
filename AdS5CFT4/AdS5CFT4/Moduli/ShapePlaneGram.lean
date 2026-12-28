import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
/-! Vacuum AdS₅, static RT surface with boundary the deformation of a
plane. World coordinates (z,y₁,y₂), independent transverse graph x=X.
Both steps in the Hessian differentiate the original 3d determinant.
This is the q=1 entangling surface, not a Wilson string. -/
noncomputable section
namespace AdS5CFT4.Moduli.Shape
open Real Matrix Filter
open scoped Topology
abbrev V:=Fin 3→ℝ
def dot(u v:V):ℝ:=∑i:Fin 3,u i*v i
def path(p u:V)(t:ℝ):V:=fun i=>p i+t*u i
def tangent(p u:V):Fin 4→ℝ:=![u 0,u 1,u 2,dot p u]
def bulkPair(L z:ℝ)(a b:Fin 4→ℝ):ℝ:=L^2/z^2*(∑i:Fin 4,a i*b i)
def gram(L z:ℝ)(p:V):Matrix (Fin 3) (Fin 3) ℝ:=fun i j=>L^2/z^2*((if i=j then 1 else 0)+p i*p j)
theorem pullback(L z:ℝ)(p u v:V):
    bulkPair L z (tangent p u) (tangent p v)=∑i:Fin 3,∑j:Fin 3,u i*gram L z p i j*v j:=by
  simp [bulkPair,tangent,gram,Fin.sum_univ_four,Fin.sum_univ_three,dot];ring
theorem positive_norm(p:V):0≤dot p p:=Finset.sum_nonneg (fun i _=>mul_self_nonneg _)
theorem det_metric(L z:ℝ)(p:V):(gram L z p).det=(L^2/z^2)^3*(1+dot p p):=by
  rw [det_fin_three];simp [gram,dot,Fin.sum_univ_three];ring
def entropy(L G z:ℝ)(p:V):ℝ:=sqrt (gram L z p).det/(4*G)
def factor(L G z:ℝ):ℝ:=L^3/(4*G*z^3)
theorem true_area {L z:ℝ}(lp:0<L)(zp:0<z)(G:ℝ)(p:V):entropy L G z p=factor L G z*sqrt (1+dot p p):=by
  have eq:(L^2/z^2)^3=(L^3/z^3)^2:=by ring
  rw [entropy,det_metric,eq,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)];unfold factor;ring
theorem square_along(p v:V)(t:ℝ):dot (path p v t) (path p v t)=dot p p+2*t*dot p v+t^2*dot v v:=by
  simp [dot,path,Fin.sum_univ_three];ring
theorem dot_along(p u v:V)(t:ℝ):dot (path p u t) v=dot p v+t*dot u v:=by
  simp [dot,path,Fin.sum_univ_three];ring
theorem graph_jet {L z:ℝ}(lp:0<L)(zp:0<z)(G:ℝ)(p v:V):
    HasDerivAt (fun t=>entropy L G z (path p v t)) (factor L G z*dot p v/sqrt (1+dot p p)) 0:=by
  have np:0<1+dot p p:=by linarith only [positive_norm p]
  have k:=((((((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (dot p v)).const_add (dot p p)).add (((hasDerivAt_id (0:ℝ)).pow 2).mul_const (dot v v))).const_add 1)
  have j:= (k.sqrt (by dsimp;simpa using np.ne')).const_mul (factor L G z)
  have eq:(fun t=>entropy L G z (path p v t))=fun t=>factor L G z*sqrt (1+(dot p p+2*t*dot p v+t^2*dot v v)):=by funext t;rw [true_area lp zp,square_along]
  rw [eq];apply j.congr_deriv;dsimp;simp;ring
def measuredSlope(L G z:ℝ)(p v:V):ℝ:=deriv (fun t=>entropy L G z (path p v t)) 0
theorem hessian {L z:ℝ}(lp:0<L)(zp:0<z)(G:ℝ)(u v:V):
    HasDerivAt (fun t=>measuredSlope L G z (path 0 u t) v) (factor L G z*dot u v) 0:=by
  have d0(w:V):dot 0 w=0:=by simp [dot]
  have eq:(fun t=>measuredSlope L G z (path 0 u t) v)=fun t=>factor L G z*(t*dot u v)/sqrt (1+t^2*dot u u):=by
    funext t;rw [measuredSlope,(graph_jet lp zp G _ v).deriv,dot_along,square_along,d0,d0,d0];ring
  have i:=hasDerivAt_id (0:ℝ)
  have n:=((i.mul_const (dot u v)).const_mul (factor L G z))
  have den:=(((i.pow 2).mul_const (dot u u)).const_add 1).sqrt (by norm_num)
  rw [eq];apply (n.div den (by norm_num)).congr_deriv;norm_num
#print axioms pullback
#print axioms true_area
#print axioms hessian
end AdS5CFT4.Moduli.Shape
