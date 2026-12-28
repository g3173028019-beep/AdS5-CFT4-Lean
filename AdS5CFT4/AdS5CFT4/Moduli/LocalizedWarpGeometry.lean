import AdS5CFT4.Moduli.LocalizedSphere8
/-! Radial ingoing warped metric in arbitrary number n of angular
directions, using the same finite Christoffel convention as the
previous D3 black brane. Here the local sphere chart is retained
separately: at its origin first angular metric jets vanish, and
the measured angular second jets supply the intrinsic Ricci term. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized
open Real Matrix Set Filter
open scoped BigOperators Topology
inductive Ix(n:ℕ) | v | r | a (i:Fin n) deriving DecidableEq
open Ix

def sumIx {n:ℕ}(g:Ix n→ℝ):ℝ:=g v+g r+∑i:Fin n,g (a i)
def metric {n:ℕ}(u f:ℝ):Ix n→Ix n→ℝ
  | v,v=> -f
  | v,r|r,v=>1
  | a i,a j=>δ i j*u^2
  | _,_=>0
def inverse {n:ℕ}(u f:ℝ):Ix n→Ix n→ℝ
  | v,r|r,v=>1
  | r,r=>f
  | a i,a j=>δ i j/u^2
  | _,_=>0
def idMetric {n:ℕ}(i j:Ix n):ℝ:=if i=j then 1 else 0
theorem actual_inverse {n:ℕ}{u:ℝ}(up:0<u)(f:ℝ)(i j:Ix n):
    sumIx (fun k=>inverse u f i k*metric u f k j)=idMetric i j:=by
  cases i<;>cases j<;>simp [sumIx,inverse,metric,idMetric,δ,ite_mul,mul_ite,ite_div,div_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
  all_goals try split_ifs
  all_goals field_simp [up.ne']

def metricD {n:ℕ}(u df:ℝ):Ix n→Ix n→ℝ
  | v,v=> -df
  | a i,a j=>δ i j*2*u
  | _,_=>0
def partialR {n:ℕ}(i:Ix n)(f:ℝ→ℝ)(u:ℝ):ℝ:=if i=r then deriv f u else 0
theorem actual_metric_jet {n:ℕ}{F:ℝ→ℝ}{u df:ℝ}(d:HasDerivAt F df u)(a b:Ix n):
    HasDerivAt (fun t=>metric t (F t) a b) (metricD u df a b) u:=by
  cases a<;>cases b<;>simp only [metric,metricD]
  all_goals first
    | exact d.neg
    | exact (hasDerivAt_const _ _)
    | skip
  apply ((hasDerivAt_pow 2 u).const_mul _).congr_deriv
  norm_num;ring

def fullMetric {n:ℕ}(u f:ℝ)(y:Ang n):Ix n→Ix n→ℝ
  | a i,a j=>u^2*graphMetric y i j
  | i,j=>metric u f i j
theorem fullMetric_origin {n:ℕ}(u f:ℝ)(i j:Ix n):
    fullMetric u f (0:Ang n) i j=metric u f i j:=by
  cases i<;>cases j<;>simp [fullMetric,metric,graphMetric,ysq]<;>ring
theorem angular_first_origin {n:ℕ}(u f:ℝ)(k:Fin n)(i j:Ix n):
    HasDerivAt (fun t=>fullMetric u f (ypath (0:Ang n) k t) i j) 0 0:=by
  cases i<;>cases j<;>simp only [fullMetric]
  all_goals first
    | exact (hasDerivAt_const _ _)
    | skip
  rename_i i j
  have d:=graphMetric_jet (y:=(0:Ang n)) (by simp [ysq]) k i j
  apply (d.const_mul (u^2)).congr_deriv
  rw [(graph_origin i j k).2,mul_zero]

def symbols {n:ℕ}(u f df:ℝ):Ix n→Ix n→Ix n→ℝ
  | v,v,v=>df/2
  | r,v,v=>f*df/2
  | r,v,r|r,r,v=> -df/2
  | v,a i,a j=> -u*δ i j
  | r,a i,a j=> -f*u*δ i j
  | a i,r,a j|a i,a j,r=>δ i j/u
  | _,_,_=>0
def radialConnection {n:ℕ}(F:ℝ→ℝ)(u:ℝ)(k a b:Ix n):ℝ:=
  sumIx (fun p=>inverse u (F u) k p/2*(
    partialR a (fun t=>metric t (F t) p b) u+
    partialR b (fun t=>metric t (F t) p a) u-
    partialR p (fun t=>metric t (F t) a b) u))
theorem actual_radial_connection {n:ℕ}{F:ℝ→ℝ}{u df:ℝ}(up:0<u)
    (d:HasDerivAt F df u)(k a b:Ix n):
    radialConnection F u k a b=symbols u (F u) df k a b:=by
  unfold radialConnection partialR
  have jet(i j:Ix n):deriv (fun t=>metric t (F t) i j) u=metricD u df i j:=
    (actual_metric_jet d i j).deriv
  simp only [jet]
  cases k<;>cases a<;>cases b<;>simp [symbols,inverse,metricD,sumIx,δ,ite_mul,mul_ite,ite_div,Finset.sum_ite_eq,Finset.sum_ite_eq']
  all_goals try split_ifs
  all_goals try simp_all
  all_goals field_simp [up.ne'] <;>ring

#print axioms actual_inverse
#print axioms angular_first_origin
#print axioms actual_radial_connection
end AdS5CFT4.Moduli.Localized
