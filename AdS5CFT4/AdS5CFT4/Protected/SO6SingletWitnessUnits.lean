import AdS5CFT4.Protected.SO6SingletTwoFlavorRead
/-! Four actual SU matrix-unit witness configurations. All can be
embedded at arbitrary color rank ≥4; no assumed trace basis rank. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix Finset
open AdS5CFT4.Perturbative.SO6 (unit)
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev CM (ι:Type*):=Matrix ι ι ℂ
def dPair(a b:ι):CM ι:=unit a a-unit b b
def pPair(a b:ι):CM ι:=unit a a+unit b b
def sPair(a b:ι):CM ι:=unit a b+unit b a
def rPair(a b:ι):CM ι:=unit a b-unit b a

lemma color_unit_prod(a b c d:ι):
 (unit a b:CM ι)*unit c d=if b=c then unit a d else 0:=by
 by_cases H:b=c
 · subst c;simp [unit,Matrix.single_mul_single_same]
 · simp [unit,H]
lemma color_unit_trace(a b:ι):
 (unit a b:CM ι).trace=if a=b then 1 else 0:=by
 by_cases H:a=b
 · subst b;simp [unit,Matrix.trace_single_eq_same]
 · simp [unit,H]

lemma dPair_trace(a b:ι):(dPair a b).trace=0:=by simp [dPair,Matrix.trace_sub,color_unit_trace]
lemma pPair_trace(a b:ι):(pPair a b).trace=2:=by
 simp [pPair,Matrix.trace_add,color_unit_trace];norm_num
lemma sPair_trace(a b:ι)(H:a≠b):(sPair a b).trace=0:=by
 simp [sPair,Matrix.trace_add,color_unit_trace,H,H.symm]
lemma rPair_trace(a b:ι)(H:a≠b):(rPair a b).trace=0:=by
 simp [rPair,Matrix.trace_sub,color_unit_trace,H,H.symm]
lemma dPair_square(a b:ι)(H:a≠b):dPair a b*dPair a b=pPair a b:=by
 simp [dPair,pPair,sub_mul,mul_sub,color_unit_prod,H,H.symm]
lemma pPair_square(a b:ι)(H:a≠b):pPair a b*pPair a b=pPair a b:=by
 simp [pPair,add_mul,mul_add,color_unit_prod,H,H.symm]
lemma sPair_square(a b:ι)(H:a≠b):sPair a b*sPair a b=pPair a b:=by
 simp [sPair,pPair,add_mul,mul_add,color_unit_prod,H,H.symm]
 abel
lemma rPair_square(a b:ι)(H:a≠b):rPair a b*rPair a b= -pPair a b:=by
 simp [rPair,pPair,sub_mul,mul_sub,color_unit_prod,H,H.symm]
 abel
lemma dsPair(a b:ι)(H:a≠b):dPair a b*sPair a b=rPair a b:=by
 simp [dPair,sPair,rPair,add_mul,neg_mul,mul_add,color_unit_prod,H,H.symm,sub_eq_add_neg]

lemma dPair_disjoint(a b c d:ι)(ac:a≠c)(ad:a≠d)(bc:b≠c)(bd:b≠d):
 dPair a b*dPair c d=0:=by
 simp [dPair,sub_mul,mul_sub,color_unit_prod,ac,ad,bc,bd]
lemma pPair_disjoint(a b c d:ι)(ac:a≠c)(ad:a≠d)(bc:b≠c)(bd:b≠d):
 pPair a b*pPair c d=0:=by
 simp [pPair,add_mul,mul_add,color_unit_prod,ac,ad,bc,bd]

lemma disjoint_diff_square(a b c d:ι)(ab:a≠b)(ac:a≠c)(ad:a≠d)
 (bc:b≠c)(bd:b≠d)(cd:c≠d):
 (dPair a b+dPair c d)*(dPair a b+dPair c d)=pPair a b+pPair c d:=by
 simp [add_mul,mul_add,dPair_square _ _ ab,dPair_square _ _ cd,
     dPair_disjoint _ _ _ _ ac ad bc bd,dPair_disjoint _ _ _ _ ac.symm bc.symm ad.symm bd.symm]
lemma disjoint_proj_square(a b c d:ι)(ab:a≠b)(ac:a≠c)(ad:a≠d)
 (bc:b≠c)(bd:b≠d)(cd:c≠d):
 (pPair a b+pPair c d)*(pPair a b+pPair c d)=pPair a b+pPair c d:=by
 simp [add_mul,mul_add,pPair_square _ _ ab,pPair_square _ _ cd,
    pPair_disjoint _ _ _ _ ac ad bc bd,pPair_disjoint _ _ _ _ ac.symm bc.symm ad.symm bd.symm]

#print axioms dPair_square
#print axioms dsPair
#print axioms disjoint_proj_square
end AdS5CFT4.Protected.SixSinglet
