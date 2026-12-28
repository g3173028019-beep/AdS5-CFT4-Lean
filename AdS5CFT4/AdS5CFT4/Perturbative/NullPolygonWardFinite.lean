import AdS5CFT4.Perturbative.NullPolygonWardGeometry
/-! Source 0712.1223 Eq.(50) anomalous conformal Ward identity
is external physical input. Verify its measured special
conformal derivative of the genuine four- and five-point
finite functions (Eq.51), not just an assigned algebraic
weight. Log means real log-absolute on nonzero interval patch. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullPolygonWard
open Real Finset AdS5CFT4.Moduli

def vertexPath{n:ℕ}(b:Vec)(x:Fin n→Vec)(t:ℝ):Fin n→Vec:=fun i=>path b (x i) t

def cuspAnomaly{n:ℕ}[NeZero n](G:ℝ)(b:Vec)(x:Fin n→Vec):ℝ:=
  G/2 * ∑ i:Fin n,
    (log (dist2 (x i) (x (i+2)))-log (dist2 (x (i-1)) (x (i+1)))) *
    (minkowski4 b (x i)-minkowski4 b (x (i+1)))

def finiteFour(G:ℝ)(x:Fin 4→Vec):ℝ:=
  G/4*(log (dist2 (x 0) (x 2))-log (dist2 (x 1) (x 3)))^2

theorem finiteFour_ward(G:ℝ)(b:Vec)(x:Fin 4→Vec)
    (S:dist2 (x 0) (x 2)≠0)(T:dist2 (x 1) (x 3)≠0):
    HasDerivAt (fun t=>finiteFour G (vertexPath b x t)) (cuspAnomaly G b x) 0:=by
  have A:=log_weight b (x 0) (x 2) S
  have B:=log_weight b (x 1) (x 3) T
  have H:=((A.sub B).pow 2).const_mul (G/4)
  convert H using 1
  · rfl
  · simp only [path_zero,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one]
    unfold cuspAnomaly
    simp only [Fin.sum_univ_four]
    norm_num [Pi.sub_apply,path_zero]
    rw [show (-1:Fin 4)=3 by decide,dist_symm (x 2) (x 0),dist_symm (x 3) (x 1)]
    ring

def fiveLog(x:Fin 5→Vec)(i:Fin 5):ℝ:=log (dist2 (x i) (x (i+2)))
def fiveWeight(b:Vec)(x:Fin 5→Vec)(i:Fin 5):ℝ:=
  2*(minkowski4 b (x i)+minkowski4 b (x (i+2)))

def finiteFive(G:ℝ)(x:Fin 5→Vec):ℝ:=
  -G/8*∑ i:Fin 5,(fiveLog x i-fiveLog x (i+3))*
    (fiveLog x (i+1)-fiveLog x (i+2))

theorem log_five_jet(b:Vec)(x:Fin 5→Vec)(N:∀i,dist2 (x i) (x (i+2))≠0)(i:Fin 5):
    HasDerivAt (fun t=>fiveLog (vertexPath b x t) i) (fiveWeight b x i) 0:=
  log_weight b (x i) (x (i+2)) (N i)

theorem finiteFive_ward(G:ℝ)(b:Vec)(x:Fin 5→Vec)
    (N:∀i,dist2 (x i) (x (i+2))≠0):
    HasDerivAt (fun t=>finiteFive G (vertexPath b x t)) (cuspAnomaly G b x) 0:=by
  have J:=log_five_jet b x N
  have D:=HasDerivAt.fun_sum (u:=univ) (fun i _=>
    (J i |>.sub (J (i+3))).mul ((J (i+1)).sub (J (i+2))))
  convert D.const_mul (-G/8) using 1
  · rfl
  · unfold cuspAnomaly fiveWeight fiveLog vertexPath
    simp only [path_zero,Fin.sum_univ_five]
    norm_num [Pi.sub_apply,path_zero]
    rw [show (-1:Fin 5)=4 by decide]
    ring

theorem sourceFive_pair(x:Fin 5→Vec)(i:Fin 5):
    fiveLog x (i+3)=log (dist2 (x i) (x (i+3))) :=by
  unfold fiveLog
  have E:i+3+2=i:=by fin_cases i <;> decide
  rw [E,dist_symm]

#print axioms finiteFour_ward
#print axioms finiteFive_ward
end AdS5CFT4.Perturbative.NullPolygonWard
