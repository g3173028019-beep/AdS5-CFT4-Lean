import AdS5CFT4.Perturbative.TransferRTT

/-! Actual algebraic Bethe ansatz operators are entries of the
original finite-chain closed/open auxiliary monodromy. Extract the
component RTT identities from the previously checked true matrix
RTT, without assuming an abstract exchange algebra. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.ABA
open Matrix
open scoped Kronecker

def entry(u:ℂ)(n:ℕ)(a b:Bool):Matrix (Row n) (Row n) ℂ:=
    fun x y=>monoAt u n x y a b

def aOp(u:ℂ)(n:ℕ):=entry u n false false
def bOp(u:ℂ)(n:ℕ):=entry u n false true
def cOp(u:ℂ)(n:ℕ):=entry u n true false
def dOp(u:ℂ)(n:ℕ):=entry u n true true

theorem actual_transfer_trace(u:ℂ)(n:ℕ):transfer u n=aOp u n+dOp u n:=by
  ext x y
  simp [transfer,Matrix.trace,Fintype.sum_bool,aOp,dOp,entry,add_comm]

theorem left_aux(u:ℂ)(M:Both ℂ)(a b c d:Bool):
    (auxR u*M) (a,c) (b,d)=u*M (a,c) (b,d)+M (c,a) (b,d):=by
  cases a <;>cases c <;>
    simp [auxR,vertex,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool] <;>ring

theorem right_aux(u:ℂ)(M:Both ℂ)(a b c d:Bool):
    (M*auxR u) (a,c) (b,d)=u*M (a,c) (b,d)+M (a,c) (d,b):=by
  cases b <;>cases d <;>
    simp [auxR,vertex,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool] <;>ring

theorem rowA_component(u v:ℂ)(n:ℕ)(x y:Row n)(a b c d:Bool):
    rowA u v n x y (a,c) (b,d)=(entry u n a b*entry v n c d) x y:=by
  simp [rowA,entry,Matrix.mul_apply,Matrix.sum_apply,Matrix.kronecker_apply]

theorem rowB_component(u v:ℂ)(n:ℕ)(x y:Row n)(a b c d:Bool):
    rowB u v n x y (a,c) (b,d)=(entry v n c d*entry u n a b) x y:=by
  simp [rowB,entry,Matrix.mul_apply,Matrix.sum_apply,Matrix.kronecker_apply,mul_comm]

theorem actual_component_RTT(u v:ℂ)(n:ℕ)(a b c d:Bool):
    (u-v) • (entry u n a b*entry v n c d-entry v n c d*entry u n a b)=
      entry v n c b*entry u n a d-entry u n c b*entry v n a d:=by
  ext x y
  have H:=congrArg (fun M:Both ℂ=>M (a,c) (b,d)) (RTT u v n x y)
  change (auxR (u-v)*rowA u v n x y) (a,c) (b,d)=
      (rowB u v n x y*auxR (u-v)) (a,c) (b,d) at H
  rw [left_aux,right_aux,rowA_component,rowA_component,rowB_component,rowB_component] at H
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  linear_combination H

theorem actual_B_commute(u v:ℂ)(n:ℕ):bOp u n*bOp v n=bOp v n*bOp u n:=by
  ext x y
  have H:=congrArg (fun M:Matrix (Row n) (Row n) ℂ=>M x y)
    (actual_component_RTT u v n false true false true)
  have J:=congrArg (fun M:Matrix (Row n) (Row n) ℂ=>M x y)
    (actual_component_RTT v u n false true false true)
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul] at H J
  unfold bOp
  linear_combination (H-J)/2

def fPlus(σ z:ℂ):ℂ:=1+σ/z
def gPlus(σ z:ℂ):ℂ:= -σ/z

theorem actual_AB {u v:ℂ}(H:u≠v)(n:ℕ):
    aOp u n*bOp v n=fPlus (-1) (u-v) • (bOp v n*aOp u n)
      +gPlus (-1) (u-v) • (bOp u n*aOp v n):=by
  ext x y
  have E:=congrArg (fun M:Matrix (Row n) (Row n) ℂ=>M x y)
    (actual_component_RTT v u n false true false false)
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul] at E
  unfold aOp bOp
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,fPlus,gPlus]
  field_simp [sub_ne_zero.mpr H]
  linear_combination E

theorem actual_DB {u v:ℂ}(H:u≠v)(n:ℕ):
    dOp u n*bOp v n=fPlus 1 (u-v) • (bOp v n*dOp u n)
      +gPlus 1 (u-v) • (bOp u n*dOp v n):=by
  ext x y
  have E:=congrArg (fun M:Matrix (Row n) (Row n) ℂ=>M x y)
    (actual_component_RTT u v n true true false true)
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul] at E
  unfold dOp bOp
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,fPlus,gPlus]
  field_simp [sub_ne_zero.mpr H]
  linear_combination E

#print axioms actual_component_RTT
#print axioms actual_B_commute
#print axioms actual_AB
#print axioms actual_DB
end AdS5CFT4.Perturbative.XXX.ABA
