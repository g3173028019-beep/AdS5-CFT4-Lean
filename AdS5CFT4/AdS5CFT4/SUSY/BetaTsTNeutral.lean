import AdS5CFT4.SUSY.BetaTsTSpinLift

/-! Joint kernel of the two genuine relative Spin(6) Kosmann
generators, as opposed to the diagonal U(1) whose generator has
no zero weight. Reuse the complete ambient Spin(6) basis, and
prove the joint kernel in both directions for arbitrary spinors. -/
noncomputable section
open Real Matrix BigOperators
namespace AdS5CFT4.SUSY.BetaSUSY
open SpatialTwist IIBSpin

def coefLin(a b:Bool):V4→ₗ[ℂ]ℂ where
 toFun u:=coef u a b
 map_add' u v:=by simp [coef,Pi.add_apply];ring
 map_smul' c v:=by simp [coef,Pi.smul_apply,smul_eq_mul];ring
lemma coefLin_apply(a b:Bool)(v:V4):coefLin a b v=coef v a b:=rfl
lemma coef_expansion(f:Bool→Bool→ℂ)(a b:Bool):
 coef (∑s:Bool,∑t:Bool,f s t • basis s t) a b=f a b:=by
 rw [←coefLin_apply]
 simp_rw [map_sum,map_smul,coefLin_apply,coefficient_test,smul_eq_mul]
 simp_rw [bool_sum]
 cases a<;>cases b<;>simp

lemma eig_expansion(A:M)(w:Bool→Bool→ℂ)
 (h:∀s t,A *ᵥ basis s t=w s t • basis s t)(v:V4):
 A *ᵥ v=∑s:Bool,∑t:Bool,(coef v s t*w s t) • basis s t:=by
 calc
  _=A *ᵥ (∑s:Bool,∑t:Bool,coef v s t • basis s t):=by rw [basis_complete]
  _=_:=by simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,h,smul_smul]
lemma coefficient_action(A:M)(w:Bool→Bool→ℂ)
 (h:∀s t,A *ᵥ basis s t=w s t • basis s t)(v:V4)(a b:Bool):
 coef (A *ᵥ v) a b=coef v a b*w a b:=by rw [eig_expansion A w h,coef_expansion]

def relWeight(i j:Fin 3)(s t:Bool):ℂ:=Complex.I/2*(weights s t j-weights s t i)
lemma relative_eigen(i j:Fin 3)(s t:Bool):
 relative i j *ᵥ basis s t=relWeight i j s t • basis s t:=by
 rw [relative,Matrix.smul_mulVec,Matrix.sub_mulVec,weight_eigen,weight_eigen,relWeight]
 module
def neutral(v:V4):Prop:=rel1 *ᵥ v=0 ∧ rel2 *ᵥ v=0
theorem coefficient_neutral(v:V4)(h:neutral v)(s t:Bool):
 (s=true ∧ t=true) ∨ coef v s t=0:=by
 have H:=coefficient_action (relative 0 1) (relWeight 0 1) (relative_eigen 0 1) v s t
 have K:=coefficient_action (relative 2 1) (relWeight 2 1) (relative_eigen 2 1) v s t
 change relative 0 1 *ᵥ v=0 ∧ relative 2 1 *ᵥ v=0 at h
 rw [h.1,show coef 0 s t=0 by simp [coef]] at H
 rw [h.2,show coef 0 s t=0 by simp [coef]] at K
 cases s<;>cases t<;>norm_num [relWeight,weights,eSign] at H K ⊢ <;> aesop
theorem neutral_iff(v:V4):neutral v↔∃c:ℂ,v=c • basis true true:=by
 constructor
 · intro h
   refine ⟨coef v true true,?_⟩
   have H:=basis_complete v
   simp_rw [bool_sum] at H
   have F00:coef v false false=0:=(coefficient_neutral v h false false).resolve_left (by simp)
   have F01:coef v false true=0:=(coefficient_neutral v h false true).resolve_left (by simp)
   have F10:coef v true false=0:=(coefficient_neutral v h true false).resolve_left (by simp)
   rw [F00,F01,F10] at H
   simpa using H.symm
 · rintro ⟨c,rfl⟩
   unfold neutral rel1 rel2
   rw [Matrix.mulVec_smul,Matrix.mulVec_smul,relative_eigen,relative_eigen]
   simp [relWeight,weights,eSign]
theorem diagonal_zero_iff(v:V4):diagonal *ᵥ v=0↔v=0:=by
 constructor
 · intro H
   have E(s t:Bool):coef v s t=0:=by
    have G:=coefficient_action diagonal (fun s t=>Complex.I*SpatialTwist.q s t) diagonal_eigen v s t
    rw [H,show coef 0 s t=0 by simp [coef]] at G
    apply (mul_eq_zero.mp G.symm).resolve_right
    rw [charges]
    split_ifs<;>simp
   have G:=basis_complete v
   rw [←G]
   simp [E]
 · rintro rfl;simp

#print axioms coefficient_action
#print axioms neutral_iff
#print axioms diagonal_zero_iff
end AdS5CFT4.SUSY.BetaSUSY
