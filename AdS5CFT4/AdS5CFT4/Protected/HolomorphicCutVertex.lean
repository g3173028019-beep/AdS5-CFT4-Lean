import AdS5CFT4.Protected.HolomorphicCyclicCuts
import AdS5CFT4.Perturbative.PlanarReduction
noncomputable section
namespace AdS5CFT4.Protected.HoloTrace
open Finset MvPolynomial Matrix
open AdS5CFT4.Perturbative.HolomorphicFterm (Poly letter Pair Gen H gen low actual_gen)
open AdS5CFT4.Perturbative (entry_list tr_left_list)
open scoped Classical BigOperators
variable {F ι:Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι]
def commOut(a b:F):PM F ι:=letter a*letter b-letter b*letter a
def grad(f:F)(P:Poly F ι):PM F ι:=fun i j=>part f i j P
def ordD(f g:F)(P:Poly F ι):PM F ι:=fun i j=>∑k:ι,part g i k (part f k j P)
def pairD(a b:F)(P:Poly F ι):PM F ι:=ordD a b P-ordD b a P
lemma actual_low_cut_entry(e:Gen F ι)(P:Poly F ι):low e P=(pairD e.1.val.1 e.1.val.2 P) e.2.2 e.2.1:=by
 unfold low pairD ordD part;simp only [sum_sub_distrib,Matrix.sub_apply];rfl
lemma ordD_obs(f g:F)(w:List F):ordD f g (obs w:Poly F ι)=orderedCuts f g w:=by apply Matrix.ext;intro i j;exact orderedCuts_entries f g w i j
lemma grad_obs(f:F)(w:List F):grad f (obs w:Poly F ι)=((rootCuts f w).map (fun c=>word (c.2++c.1))).sum:=by
 apply Matrix.ext;intro i j;rw [grad,entry_list];exact part_obs f i j w
def pairVertex(p:Pair F)(P:Poly F ι):Poly F ι:=(commOut p.val.1 p.val.2*pairD p.val.1 p.val.2 P).trace
theorem actual_H_pairs(P:Poly F ι):H P=∑p:Pair F,pairVertex p P:=by
 unfold H;rw [Fintype.sum_prod_type]
 apply sum_congr rfl;intro p _
 simp only [Fintype.sum_prod_type,actual_gen,actual_low_cut_entry,pairVertex,commOut,Matrix.trace,Matrix.diag,Matrix.mul_apply]
lemma comm_obs(a b:F)(w:List F):(commOut a b*(word w:PM F ι)).trace=obs (a::b::w)-obs (b::a::w):=by
 simp only [commOut,sub_mul,Matrix.trace_sub,obs,word,Matrix.mul_assoc]
def channel(a b f g:F)(w:List F):Poly F ι:=
 ((rootCuts f w).map fun c=>((rootCuts g (c.2++c.1)).map fun d=>obs d.1*(obs (a::b::d.2)-obs (b::a::d.2))).sum).sum
lemma actual_ordered_channel(a b f g:F)(w:List F):(commOut a b*(orderedCuts f g w:PM F ι)).trace=channel a b f g w:=by
 simp only [orderedCuts,tr_left_list,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,comm_obs,channel]
theorem actual_H_single(w:List F):H (obs w:Poly F ι)=∑p:Pair F,(channel p.val.1 p.val.2 p.val.1 p.val.2 w-channel p.val.1 p.val.2 p.val.2 p.val.1 w):=by
 rw [actual_H_pairs];apply sum_congr rfl;intro p _
 simp only [pairVertex,pairD,ordD_obs,mul_sub,Matrix.trace_sub,actual_ordered_channel]
lemma ordD_product(a b:F)(P Q:Poly F ι):ordD a b (P*Q)=Q•ordD a b P+P•ordD a b Q+grad b P*grad a Q+grad b Q*grad a P:=by
 apply Matrix.ext;intro i j
 simp only [ordD,grad,part,pderiv_mul,map_add,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,mul_sum,←sum_add_distrib]
 apply sum_congr rfl;intro k _;ring
def crossD(a b:F)(P Q:Poly F ι):PM F ι:=grad b P*grad a Q+grad b Q*grad a P-grad a P*grad b Q-grad a Q*grad b P
lemma pairD_product(a b:F)(P Q:Poly F ι):pairD a b (P*Q)=Q•pairD a b P+P•pairD a b Q+crossD a b P Q:=by
 apply Matrix.ext;intro i j
 simp only [pairD,ordD_product,crossD,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
 ring
def crossH(P Q:Poly F ι):Poly F ι:=∑p:Pair F,(commOut p.val.1 p.val.2*crossD p.val.1 p.val.2 P Q).trace
theorem actual_H_product(P Q:Poly F ι):H (P*Q)=Q*H P+P*H Q+crossH P Q:=by
 rw [actual_H_pairs,actual_H_pairs,actual_H_pairs]
 simp only [pairVertex,pairD_product,mul_add,Matrix.trace_add,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,sum_add_distrib,←mul_sum,crossH]
#print axioms actual_H_pairs
#print axioms actual_H_single
#print axioms actual_H_product
end AdS5CFT4.Protected.HoloTrace
