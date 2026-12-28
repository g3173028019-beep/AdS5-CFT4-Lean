import AdS5CFT4.SUSY.PestunRealClifford
/-! Physical SO(8) real gamma blocks in the same measured
octonionic signed-permutation representation as the 9d
chiral MW matrices. The eight transverse spatial gammas
switch Bool chirality; the product of the first four,
the actual RR Π, preserves it. Metsaev–Tseytlin
hep-th/0202109v4 Eqs(2.41),(2.42). -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PPWaveDynamical
open PestunLocal (I8 S16 M gam actual_gam_sq actual_gam_anti actual_gam_sym)
set_option backward.isDefEq.respectTransparency true
def g(i:I8):M:=gam i.castSucc
lemma g_sq(i:I8):g i*g i=1:=actual_gam_sq _
lemma g_anti{i j:I8}(h:i≠j):g i*g j= -(g j*g i):=by
 apply eq_neg_of_add_eq_zero_left
 exact actual_gam_anti _ _ (fun E=>h (Fin.castSucc_injective _ E))
lemma g_sym(i:I8):(g i)ᵀ=g i:=actual_gam_sym _
def pairAB(i j:I8):M:=g i*g j
lemma pair_square{i j:I8}(h:i≠j):pairAB i j*pairAB i j= -(1:M):=by
 unfold pairAB
 rw [show (g i*g j)*(g i*g j)=g i*(g j*g i)*g j by simp [mul_assoc],
    g_anti h.symm,mul_neg,neg_mul,←mul_assoc,g_sq,one_mul,g_sq]
lemma move_pair(i j k:I8)(hi:j≠k)(hj:i≠k):pairAB i j*g k=g k*pairAB i j:=by
 unfold pairAB
 rw [mul_assoc,g_anti hi,mul_neg,←mul_assoc,g_anti hj,neg_mul,neg_neg,mul_assoc]
lemma pair_commute(i j k l:I8)(h1:j≠k)(h2:i≠k)(h3:j≠l)(h4:i≠l):
 pairAB i j*pairAB k l=pairAB k l*pairAB i j:=by
 change pairAB i j*(g k*g l)=(g k*g l)*pairAB i j
 rw [←mul_assoc,move_pair i j k h1 h2,mul_assoc,move_pair i j l h3 h4,←mul_assoc]
def PiRR:M:=pairAB 0 1*pairAB 2 3
lemma PiRR_square:PiRR*PiRR=1:=by
 unfold PiRR
 rw [show (pairAB 0 1*pairAB 2 3)*(pairAB 0 1*pairAB 2 3)=
    pairAB 0 1*(pairAB 2 3*pairAB 0 1)*pairAB 2 3 by simp [mul_assoc],
   pair_commute 2 3 0 1 (by decide) (by decide) (by decide) (by decide),
   ←mul_assoc,pair_square (by decide: (0:I8)≠1),neg_mul,one_mul,
   neg_mul,pair_square (by decide:(2:I8)≠3),neg_neg]
lemma PiRR_sym:PiRRᵀ=PiRR:=by
 have H(i j:I8)(h:i≠j):(pairAB i j)ᵀ= -(pairAB i j):=by
  rw [pairAB,Matrix.transpose_mul,g_sym,g_sym,g_anti h.symm]
 rw [PiRR,Matrix.transpose_mul,H 2 3 (by decide),H 0 1 (by decide),neg_mul,mul_neg,neg_neg,
     pair_commute 2 3 0 1 (by decide) (by decide) (by decide) (by decide)]
lemma g_same_chiral_zero(i a b:I8)(s:Bool):g i (s,a) (s,b)=0:=by
 unfold g gam
 have H:i.castSucc.val<8:=i.isLt
 simp [PestunLocal.perm,H]
lemma pair_opposite_zero(i j a b:I8)(s:Bool):pairAB i j (s,a) (!s,b)=0:=by
 unfold pairAB
 rw [Matrix.mul_apply,Fintype.sum_prod_type]
 apply Finset.sum_eq_zero
 intro h _
 apply Finset.sum_eq_zero
 intro u _
 cases h <;>cases s <;>simp [g_same_chiral_zero]
lemma pi_opposite_zero(a b:I8)(s:Bool):PiRR (s,a) (!s,b)=0:=by
 unfold PiRR
 rw [Matrix.mul_apply,Fintype.sum_prod_type]
 apply Finset.sum_eq_zero
 intro h _
 apply Finset.sum_eq_zero
 intro u _
 cases h <;>cases s
 · have E:pairAB 2 3 (false,u) (!false,b)=0:=pair_opposite_zero 2 3 u b false
   rw [E,mul_zero]
 · have E:pairAB 0 1 (true,a) (false,u)=0:=pair_opposite_zero 0 1 a u true
   rw [E,zero_mul]
 · have E:pairAB 0 1 (false,a) (true,u)=0:=pair_opposite_zero 0 1 a u false
   rw [E,zero_mul]
 · have E:pairAB 2 3 (true,u) (!true,b)=0:=pair_opposite_zero 2 3 u b true
   rw [E,mul_zero]
-- Positive-chiral physical RR mass in actual 8-spinor real frame.
def PiCh:Matrix I8 I8 ℝ:=fun a b=>PiRR (false,a) (false,b)
lemma PiCh_sym:PiChᵀ=PiCh:=by
 apply Matrix.ext;intro a b
 exact congrFun (congrFun PiRR_sym (false,a)) (false,b)
set_option backward.isDefEq.respectTransparency true in
lemma PiCh_square:PiCh*PiCh=1:=by
 apply Matrix.ext;intro a b
 have H:=congrFun (congrFun PiRR_square (false,a)) (false,b)
 rw [Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool] at H
 have Z:(∑u:I8,PiRR (false,a) (true,u)*PiRR (true,u) (false,b))=0:=by
  apply Finset.sum_eq_zero;intro u _
  have E:PiRR (false,a) (true,u)=0:=pi_opposite_zero a u false
  rw [E,zero_mul]
 rw [Z,zero_add] at H
 simpa only [PiCh,Matrix.mul_apply,Matrix.one_apply,Prod.mk.injEq,true_and] using H
#print axioms PiRR_square
#print axioms PiRR_sym
#print axioms PiCh_square
end AdS5CFT4.SUSY.PPWaveDynamical
