import AdS5CFT4.Localization.LensAlmostCommuting
/-! # Actual SO(3) adjoint basis of an arbitrary almost-flat pair
The three pure unit quaternions (−gh,h,g) form a positively
oriented orthonormal basis. Their two actual conjugation actions
have signs (−,−,+) and (−,+,−). This is exactly the source's
adjoint Eq.(2.20), derived for every anticommuting SU2 lift.
-/
noncomputable section
open Matrix
open scoped Quaternion
namespace AdS5CFT4.Localization.LensHolonomy
abbrev M3:=Matrix (Fin 3) (Fin 3) ℝ
def imVec(q:Q):Fin 3→ℝ:=![q.imI,q.imJ,q.imK]
def axis(q r:Q):Fin 3→Q:=![ -(q*r),r,q]
def axes(q r:Q):M3:=fun i j↦imVec (axis q r j) i
theorem pair_dot(q r:Q)(Q:U q)(R:U r)(H:Anti q r):dot q r=0:=by
  rw [←(anti_equations q r H).1,(anti_pure q r Q R H).1,zero_mul]
theorem pure_prod(q r:Q)(Q:U q)(R:U r)(H:Anti q r):(q*r).re=0:=by
  have P:=anti_pure q r Q R H
  have E:=pair_dot q r Q R H
  unfold dot at E
  rw [Quaternion.re_mul,P.1,P.2]
  linarith
theorem cross_dot_q(q r:Q)(Q:U q)(R:U r)(H:Anti q r):dot q (q*r)=0:=by
  have P:=anti_pure q r Q R H
  simp [dot,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,P.1,P.2]
  ring
theorem cross_dot_r(q r:Q)(Q:U q)(R:U r)(H:Anti q r):dot r (q*r)=0:=by
  have P:=anti_pure q r Q R H
  simp [dot,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,P.1,P.2]
  ring
theorem dot_self(q:Q)(Q:U q)(H:q.re=0):dot q q=1:=by
  unfold U at Q
  rw [Quaternion.normSq_def',H] at Q
  unfold dot
  nlinarith only [Q]
theorem dot_comm(q r:Q):dot q r=dot r q:=by unfold dot;ring
theorem dot_neg_right(q r:Q):dot q (-r)= -dot q r:=by simp [dot];ring
theorem dot_neg_left(q r:Q):dot (-q) r= -dot q r:=by simp [dot];ring
theorem prod_unit(q r:Q)(Q:U q)(R:U r):U (q*r):=by
  unfold U at *
  rw [map_mul,Q,R,mul_one]
theorem axis_pure(q r:Q)(Q:U q)(R:U r)(H:Anti q r)(i:Fin 3):
    (axis q r i).re=0:=by
  have P:=anti_pure q r Q R H
  fin_cases i
  · change (-(q*r)).re=0;rw [Quaternion.re_neg,pure_prod q r Q R H,neg_zero]
  · exact P.2
  · exact P.1
theorem axis_unit(q r:Q)(Q:U q)(R:U r)(i:Fin 3):U (axis q r i):=by
  have E:=prod_unit q r Q R
  fin_cases i <;>simp [axis,U,Quaternion.normSq_neg] at * <;>assumption
theorem dot_axes(q r:Q)(Q:U q)(R:U r)(H:Anti q r)(i j:Fin 3):
    dot (axis q r i) (axis q r j)=if i=j then 1 else 0:=by
  by_cases E:i=j
  · subst j
    simp [dot_self _ (axis_unit q r Q R i) (axis_pure q r Q R H i)]
  · rw [if_neg E]
    have A:=pair_dot q r Q R H
    have B:=cross_dot_q q r Q R H
    have C:=cross_dot_r q r Q R H
    have A':dot r q=0:=(dot_comm r q).trans A
    have B':dot (q*r) q=0:=(dot_comm (q*r) q).trans B
    have C':dot (q*r) r=0:=(dot_comm (q*r) r).trans C
    fin_cases i <;>fin_cases j <;>simp [axis,dot_neg_left,dot_neg_right,A,B,C,A',B',C'] at E ⊢
theorem axes_gram(q r:Q)(Q:U q)(R:U r)(H:Anti q r):
    (axes q r)ᵀ*axes q r=1:=by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_three]
  change imVec (axis q r i) 0*imVec (axis q r j) 0+
      imVec (axis q r i) 1*imVec (axis q r j) 1+
      imVec (axis q r i) 2*imVec (axis q r j) 2=_
  simpa [imVec,dot,Matrix.one_apply] using dot_axes q r Q R H i j
theorem axes_orientation(q r:Q)(Q:U q)(R:U r)(H:Anti q r):
    (axes q r).det=1:=by
  have P:=anti_pure q r Q R H
  have A:dot q q=1:=dot_self q Q P.1
  have B:dot r r=1:=dot_self r R P.2
  have C:=pair_dot q r Q R H
  have E:(axes q r).det=dot q q*dot r r-(dot q r)^2:=by
    rw [Matrix.det_fin_three]
    simp [axes,axis,imVec,dot,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,P.1,P.2]
    ring
  rw [E,A,B,C];norm_num
def adjoint(q x:Q):Q:=q*x*star q
theorem adj_self(q:Q)(H:U q):adjoint q q=q:=by
  unfold adjoint U at *
  rw [mul_assoc,Quaternion.self_mul_star,H]
  simp
theorem adj_other(q r:Q)(Q:U q)(H:Anti q r):adjoint q r= -r:=by
  unfold adjoint Anti U at *
  rw [H,neg_mul,mul_assoc,Quaternion.self_mul_star,Q]
  simp
theorem anti_symm(q r:Q)(H:Anti q r):Anti r q:=by
  unfold Anti at *
  rw [H,neg_neg]
theorem adjoint_mul(q x y:Q)(Q:U q):
    adjoint q (x*y)=adjoint q x*adjoint q y:=by
  unfold adjoint U at *
  have E:star q*q=1:=by rw [Quaternion.star_mul_self,Q];norm_num
  calc q*(x*y)*star q=(q*x)*(star q*q)*y*star q:=by rw [E,mul_one];noncomm_ring
       _=_:=by noncomm_ring
theorem adj_neg(q x:Q):adjoint q (-x)= -adjoint q x:=by simp [adjoint]
def signG:Fin 3→ℝ:=![-1,-1,1]
def signH:Fin 3→ℝ:=![-1,1,-1]
theorem adjoint_axes(q r:Q)(Q:U q)(R:U r)(H:Anti q r)(i:Fin 3):
    adjoint q (axis q r i)=signG i • axis q r i ∧
      adjoint r (axis q r i)=signH i • axis q r i:=by
  have A:=adj_self q Q
  have B:=adj_self r R
  have C:=adj_other q r Q H
  have D:=adj_other r q R (anti_symm q r H)
  fin_cases i <;>constructor <;>
    simp [axis,signG,signH,adj_neg,adjoint_mul q _ _ Q,adjoint_mul r _ _ R,A,B,C,D]
/-- The original action on complex matrices, not a new representation
with the desired signs built in. -/
theorem actual_matrix_eigenaxes(q r:Q)(Q:U q)(R:U r)(H:Anti q r)(i:Fin 3):
    qMat q*qMat (axis q r i)*(qMat q)ᴴ=qMat (signG i • axis q r i) ∧
    qMat r*qMat (axis q r i)*(qMat r)ᴴ=qMat (signH i • axis q r i):=by
  rw [←qMat_star,←qMat_star,←qMat_mul,←qMat_mul,←qMat_mul,←qMat_mul]
  change qMat (adjoint q (axis q r i))=qMat _ ∧ qMat (adjoint r (axis q r i))=qMat _
  rw [(adjoint_axes q r Q R H i).1,(adjoint_axes q r Q R H i).2]
  exact ⟨rfl,rfl⟩
#print axioms axes_gram
#print axioms axes_orientation
#print axioms actual_matrix_eigenaxes
end AdS5CFT4.Localization.LensHolonomy
