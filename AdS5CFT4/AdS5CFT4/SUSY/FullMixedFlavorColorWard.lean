import AdS5CFT4.SUSY.FullMixedFlavorQuartic
/-! Apply the checked ordinary commutator (for parity-even
pairs) to the original summed adjoint color contraction.
The finite color tensor is a spectator of the flavor
matrix; every actual creation and removal leg remains
normal-ordered, including for odd flavor generators. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset
open SL2Finite (Ix color)
open scoped Classical BigOperators

def flavorVertex {K L N:ℕ} (u v:LPair K L) : Op K L N :=
  contract color (Cmat u.1) (Cmat u.2) (Amat v.1) (Amat v.2)

lemma flavorVertex_read {K L N:ℕ} (u v:LPair K L) :
    flavorVertex (N:=N) u v=
      ∑r:Ix N,∑s:Ix N,∑p:Ix N,∑q:Ix N,color r s p q • vertexWord u v r s p q := by
  simp only [flavorVertex,contract,vertexWord,Cmat,Amat,mul_assoc]

def vertexVariation {K L N:ℕ} (a b:Label K L) (u v:LPair K L) : Op K L N :=
  (if b=u.1 then flavorVertex (a,u.2) v else 0)+
    legSign a b u.1 • (if b=u.2 then flavorVertex (u.1,a) v else 0)-
    legSign a b v.1 • (if v.2=a then flavorVertex u (v.1,b) else 0)-
    (if v.1=a then flavorVertex u (b,v.2) else 0)

private abbrev ColorReadType (K L N:ℕ):=Ix N→Ix N→Ix N→Ix N→Op K L N
private def colorEval {K L N:ℕ} (F:ColorReadType K L N) : Op K L N :=
  ∑r:Ix N,∑s:Ix N,∑p:Ix N,∑q:Ix N,color r s p q • F r s p q
private lemma color_add {K L N:ℕ} (F G:ColorReadType K L N) :
    colorEval (fun r s p q=>F r s p q+G r s p q)=colorEval F+colorEval G := by
  simp only [colorEval,smul_add,sum_add_distrib]
private lemma color_sub {K L N:ℕ} (F G:ColorReadType K L N) :
    colorEval (fun r s p q=>F r s p q-G r s p q)=colorEval F-colorEval G := by
  apply LinearMap.ext
  intro w
  simp only [colorEval,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.sub_apply,smul_sub,sum_sub_distrib]
private lemma color_smul {K L N:ℕ} (c:ℂ) (F:ColorReadType K L N) :
    colorEval (fun r s p q=>c • F r s p q)=c • colorEval F := by
  simp only [colorEval,smul_smul,smul_sum]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  rw [mul_comm c]
private lemma color_ite {K L N:ℕ} (P:Prop) [Decidable P] (F:ColorReadType K L N) :
    colorEval (fun r s p q=>if P then F r s p q else 0)=if P then colorEval F else 0 := by
  by_cases H:P <;> simp [colorEval,H]
private lemma colorEval_read {K L N:ℕ} (u v:LPair K L) :
    colorEval (N:=N) (vertexWord u v)=flavorVertex u v := (flavorVertex_read u v).symm
private lemma colorEval_comm {K L N:ℕ} (Q:Op K L N) (F:ColorReadType K L N) :
    comm Q (colorEval F)=colorEval (fun r s p q=>comm Q (F r s p q)) := by
  simp only [colorEval,comm_sumR,comm_smulR]

theorem actual_colorWard {K L N:ℕ} (a b:Label K L) (u v:LPair K L) (P:pairParity u=pairParity v) :
    comm (flavorE (N:=N) a b) (flavorVertex u v)=vertexVariation a b u v := by
  rw [←colorEval_read u v,colorEval_comm]
  have E :
      (fun r s p q:Ix N=>comm (flavorE a b) (vertexWord u v r s p q))=
      (fun r s p q=>
        (if b=u.1 then vertexWord (a,u.2) v r s p q else 0)+
        legSign a b u.1 • (if b=u.2 then vertexWord (u.1,a) v r s p q else 0)-
        legSign a b v.1 • (if v.2=a then vertexWord u (v.1,b) r s p q else 0)-
        (if v.1=a then vertexWord u (b,v.2) r s p q else 0)) := by
    funext r s p q
    exact actual_even_quartic_comm a b u v r s p q P
  rw [E,color_sub,color_sub,color_add,color_smul,color_smul]
  simp only [vertexVariation,color_ite,colorEval_read]

theorem actual_H_letter_sum {K L N:ℕ} (h:LPair K L→LPair K L→ℂ) :
    H (N:=N) h=(-1/(2*(N:ℂ))) • ∑u:LPair K L,∑v:LPair K L,h u v • flavorVertex u v := by
  rw [by_letters]
  simp only [flavorVertex,smul_sum,smul_smul]

theorem actual_H_vertexWard {K L N:ℕ} (h:LPair K L→LPair K L→ℂ) (P:spinEven h)
    (a b:Label K L) :
    comm (flavorE (N:=N) a b) (H h)=
      (-1/(2*(N:ℂ))) • ∑u:LPair K L,∑v:LPair K L,h u v • vertexVariation a b u v := by
  rw [actual_H_letter_sum,comm_smulR]
  simp only [comm_sumR,comm_smulR]
  congr 1
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  by_cases E:pairParity u=pairParity v
  · rw [actual_colorWard a b u v E]
  · rw [P u v E,zero_smul,zero_smul]

#print axioms actual_colorWard
#print axioms actual_H_vertexWard
end AdS5CFT4.SUSY.FullMixed
