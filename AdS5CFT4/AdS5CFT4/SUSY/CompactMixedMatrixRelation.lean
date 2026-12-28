import AdS5CFT4.SUSY.CompactMixedRelationCreators
import Mathlib.LinearAlgebra.Matrix.Trace
/-! Actual F-term relation calculi on operator-valued matrices.
Entrywise equivalence means that the difference maps every
literal Fock state into the verified creation-relation span.
Only genuinely relation-preserving operators multiply on left. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false
abbrev OpMat(N:ℕ):=Matrix (Fin N) (Fin N) (Op N)
def relStable{N:ℕ}(A:Op N):Prop:=∀v∈relationSpan N,A v∈relationSpan N
def relKilled{N:ℕ}(A:Op N):Prop:=∀v:Mix N,A v∈relationSpan N
def matStable{N:ℕ}(A:OpMat N):Prop:=∀i j,relStable (A i j)
def matEqRel{N:ℕ}(A B:OpMat N):Prop:=∀i j,relKilled (A i j-B i j)

lemma relStable_zero{N:ℕ}:relStable (0:Op N):=by intro v _;simp
lemma relStable_one{N:ℕ}:relStable (1:Op N):=by intro v h;exact h
lemma relStable_BC{N:ℕ}(p:Color N):relStable (BC p):=fun _ h=>actual_relation_scalar_closed p h
lemma relStable_FC{N:ℕ}(p:Color N):relStable (FC p):=fun _ h=>actual_relation_fermion_closed p h
lemma relStable_add{N:ℕ}{A B:Op N}(h:relStable A)(k:relStable B):relStable (A+B):=by
  intro v H
  exact (relationSpan N).add_mem (h v H) (k v H)
lemma relStable_sub{N:ℕ}{A B:Op N}(h:relStable A)(k:relStable B):relStable (A-B):=by
  intro v H
  exact (relationSpan N).sub_mem (h v H) (k v H)
lemma relStable_mul{N:ℕ}{A B:Op N}(h:relStable A)(k:relStable B):relStable (A*B):=by
  intro v H
  exact h (B v) (k v H)
lemma relStable_smul{N:ℕ}{A:Op N}(h:relStable A)(z:ℂ):relStable (z • A):=by
  intro v H
  exact (relationSpan N).smul_mem z (h v H)
lemma relStable_sum{N:ℕ}{I:Type*}(s:Finset I)(f:I→Op N)(h:∀i∈s,relStable (f i)):
    relStable (∑i∈s,f i):=by
  intro v H
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i hi=>h i hi v H

lemma matStable_one(N:ℕ):matStable (1:OpMat N):=by
  intro i j
  by_cases E:i=j <;>simp [Matrix.one_apply,E,relStable_one,relStable_zero]
lemma matStable_mul{N:ℕ}{A B:OpMat N}(h:matStable A)(k:matStable B):matStable (A*B):=by
  intro i j
  rw [Matrix.mul_apply]
  exact relStable_sum _ _ fun r _=>relStable_mul (h i r) (k r j)
lemma matStable_pow{N:ℕ}{A:OpMat N}(h:matStable A)(n:ℕ):matStable (A^n):=by
  induction n with
  | zero=>simpa using matStable_one N
  | succ n ih=>rw [pow_succ];exact matStable_mul ih h

lemma matEqRel_refl{N:ℕ}(A:OpMat N):matEqRel A A:=by
  intro i j v
  change A i j v-A i j v∈relationSpan N
  rw [sub_self];exact (relationSpan N).zero_mem
lemma matEqRel_symm{N:ℕ}{A B:OpMat N}(h:matEqRel A B):matEqRel B A:=by
  intro i j v
  change B i j v-A i j v∈relationSpan N
  exact (relationSpan N).neg_mem (h i j v) |> (by simpa only [LinearMap.sub_apply,neg_sub] using ·)
lemma matEqRel_trans{N:ℕ}{A B C:OpMat N}(h:matEqRel A B)(k:matEqRel B C):matEqRel A C:=by
  intro i j v
  change A i j v-C i j v∈relationSpan N
  have E: A i j v-C i j v=(A i j v-B i j v)+(B i j v-C i j v):=by abel
  rw [E]
  exact (relationSpan N).add_mem (h i j v) (k i j v)

theorem matEqRel_mul_right{N:ℕ}{A B:OpMat N}(h:matEqRel A B)(C:OpMat N):matEqRel (A*C) (B*C):=by
  intro i j v
  simp only [Matrix.mul_apply,LinearMap.sub_apply,LinearMap.sum_apply,Module.End.mul_apply,←Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun k _=>h i k (C k j v)

theorem matEqRel_mul_left{N:ℕ}{A B:OpMat N}(h:matEqRel A B){C:OpMat N}(hc:matStable C):
    matEqRel (C*A) (C*B):=by
  intro i j v
  simp only [Matrix.mul_apply,LinearMap.sub_apply,LinearMap.sum_apply,Module.End.mul_apply,←Finset.sum_sub_distrib,←map_sub]
  exact Submodule.sum_mem _ fun k _=>hc i k _ (h k j v)

theorem matEqRel_trace{N:ℕ}{A B:OpMat N}(h:matEqRel A B)(v:Mix N):
    Matrix.trace A v-Matrix.trace B v∈relationSpan N:=by
  simp only [Matrix.trace,Matrix.diag,LinearMap.sum_apply,←Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun i _=>h i i v

#print axioms matEqRel_mul_right
#print axioms matEqRel_mul_left
#print axioms matEqRel_trace
end AdS5CFT4.SUSY.CompactMixed
