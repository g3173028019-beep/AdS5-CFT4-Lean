import AdS5CFT4.Perturbative.SO6RMatrix
import Mathlib.LinearAlgebra.Matrix.Kronecker
/-! # Actual matrix entries of the full vector R and local RLL.
The six-colour R operator already proved on arbitrary triples is
transported to its literal matrix entries by expansion in delta basis
vectors. The local matrix RLL is therefore not a second independently
postulated identity. -/
namespace AdS5CFT4.Perturbative.SO6R
open Matrix Finset
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
open scoped BigOperators Kronecker
variable {K:Type*} [CommRing K]
abbrev Aux (K:Type*):=Matrix F F K
abbrev Both (K:Type*):=Matrix (F×F) (F×F) K
def basis (i j:F):Pair K:=fun a b=>if a=i ∧ b=j then 1 else 0
def pairLinear (u:K):Pair K→ₗ[K] Pair K where
  toFun:=R u
  map_add' f g:=by
    funext a b
    unfold R traceOp tr
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    by_cases H:a=b <;>simp [H] <;>ring
  map_smul' c f:=by
    funext a b
    unfold R traceOp tr
    simp only [Pi.smul_apply,smul_eq_mul,←Finset.mul_sum]
    by_cases H:a=b <;>simp [H] <;>ring
def vertex (u:K) (p q:F):Aux K:=fun a b=>R u (basis b q) a p
def auxR (u:K):Both K:=fun a b=>vertex u a.2 b.2 a.1 b.1
theorem vertex_formula (u:K) (p q a b:F):
    vertex u p q a b=(if a=b ∧ p=q then u*(u+2) else 0)+
      (if a=q ∧ p=b then u+2 else 0)-
      (if a=p ∧ b=q then u else 0):=by
  unfold vertex R basis traceOp tr
  have E:(∑i:F,if i=b ∧ i=q then (1:K) else 0)=(if b=q then 1 else 0):=by
    by_cases H:b=q
    · subst q;simp
    · rw [if_neg H]
      apply Finset.sum_eq_zero;intro i _;exact if_neg (fun J=>H (J.1.symm.trans J.2))
  rw [E]
  simp only [mul_ite,mul_one,mul_zero,ite_and]
  by_cases H:a=p <;>simp [H] <;>split_ifs <;>simp_all
theorem pair_expansion (f:Pair K):f=∑i:F,∑j:F,(f i j) • basis i j:=by
  funext a b
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,basis,mul_ite,mul_one,mul_zero,ite_and]
  simp
theorem R_action (u:K) (f:Pair K) (a p:F):
    R u f a p=∑i:F,∑j:F,vertex u p j a i*f i j:=by
  have H:=congrArg (fun f:Pair K=>pairLinear u f a p) (pair_expansion f)
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at H
  change R u f a p=∑i:F,∑j:F,f i j*R u (basis i j) a p at H
  simpa only [vertex,mul_comm] using H
def tripleBasis (i j k:F):Triple K:=fun a b p=>if a=i ∧ b=j ∧ p=k then 1 else 0
theorem R23_basis (u:K) (i j k a b p:F):
    R23 u (tripleBasis i j k) a b p=if a=i then vertex u p k b j else 0:=by
  unfold R23
  by_cases H:a=i
  · simp only [tripleBasis,H,true_and,if_true]
    rfl
  · simp [tripleBasis,H,R,traceOp,tr,basis]
theorem R12_basis (u:K) (i j k a b p:F):
    R12 u (tripleBasis i j k) a b p=if p=k then vertex u b j a i else 0:=by
  unfold R12
  by_cases H:p=k
  · simp only [tripleBasis,H,and_true,if_true]
    rfl
  · simp [tripleBasis,H,R,traceOp,tr,basis]
theorem R13_R23_basis (u v:K) (i j k a b p:F):
    R13 u (R23 v (tripleBasis i j k)) a b p=∑t:F,vertex u p t a i*vertex v t k b j:=by
  unfold R13
  rw [R_action]
  simp_rw [R23_basis]
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ H;simp [H]
  · simp
theorem R13_R12_basis (u v:K) (i j k a b p:F):
    R13 u (R12 v (tripleBasis i j k)) a b p=∑t:F,vertex u p k a t*vertex v b j t i:=by
  unfold R13
  rw [R_action]
  apply Finset.sum_congr rfl
  intro r _
  simp only [R12_basis]
  rw [Finset.sum_eq_single k]
  · simp
  · intro t _ H;simp [H]
  · simp
theorem left_yb_entry (u v:K) (i j k a b p:F):
    R12 (u-v) (R13 u (R23 v (tripleBasis i j k))) a b p=
      ∑r:F,∑s:F,∑t:F,vertex (u-v) b s a r*vertex u p t r i*vertex v t k s j:=by
  unfold R12
  rw [R_action]
  simp_rw [R13_R23_basis]
  simp only [Finset.mul_sum,mul_assoc]
theorem right_yb_entry (u v:K) (i j k a b p:F):
    R23 v (R13 u (R12 (u-v) (tripleBasis i j k))) a b p=
      ∑s:F,∑t:F,∑r:F,vertex v p t b s*vertex u t k a r*vertex (u-v) s j r i:=by
  unfold R23
  rw [R_action]
  simp_rw [R13_R12_basis]
  simp only [Finset.mul_sum,mul_assoc]
def localA (u v:K) (p q:F):Both K:=∑k:F,(vertex u p k) ⊗ₖ (vertex v k q)
def localB (u v:K) (p q:F):Both K:=∑k:F,(vertex u k q) ⊗ₖ (vertex v p k)
theorem local_RLL (u v:K) (p q:F):auxR (u-v)*localA u v p q=localB u v p q*auxR (u-v):=by
  ext ⟨a,b⟩ ⟨c,d⟩
  have H:=congrArg (fun f:Triple K=>f a b p) (fundamental_Yang_Baxter (u-v) v (tripleBasis c d q))
  try dsimp only at H
  rw [sub_add_cancel,left_yb_entry,right_yb_entry] at H
  simp only [auxR,localA,localB,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.sum_apply,
    Matrix.kronecker_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  simp only [mul_assoc] at H
  rw [H]
  calc
    _=(∑s:F,∑r:F,∑t:F,vertex v p t b s*vertex u t q a r*vertex (u-v) s d r c):=by
      apply Finset.sum_congr rfl;intro s _;rw [Finset.sum_comm];simp only [mul_assoc]
    _=(∑r:F,∑s:F,∑t:F,vertex v p t b s*vertex u t q a r*vertex (u-v) s d r c):=Finset.sum_comm
    _=_:=by
      apply Finset.sum_congr rfl;intro r _
      apply Finset.sum_congr rfl;intro s _
      apply Finset.sum_congr rfl;intro t _
      ring
theorem pair_basis_R (u:K) (i j a b:F):R u (basis i j) a b=vertex u b j a i:=rfl
theorem aux_inversion (u:K):auxR (-u)*auxR u=((1-u^2)*(4-u^2)) • (1:Both K):=by
  ext ⟨a,b⟩ ⟨c,d⟩
  have E:=congrArg (fun f:Pair K=>f a b) (inversion (-u) (basis c d))
  try dsimp only at E
  rw [R_action] at E
  simp_rw [pair_basis_R] at E
  simpa [auxR,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,Matrix.smul_apply,
    basis,smul_eq_mul,Prod.mk.injEq] using E
end AdS5CFT4.Perturbative.SO6R
#print axioms AdS5CFT4.Perturbative.SO6R.local_RLL
#print axioms AdS5CFT4.Perturbative.SO6R.aux_inversion
