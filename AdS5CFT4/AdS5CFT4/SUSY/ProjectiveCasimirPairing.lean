import AdS5CFT4.SUSY.LongGapMatrix
import Mathlib.Data.Matrix.Basis

/-! Inverse supertrace pairing for psl(4|4), with no extension
to the outer gl generator assumed. The diagonal lifts are
projected to supertrace zero along I_even. The inverse tensor
reconstructs any traceless matrix up to the actual I center.
Highest-weight orientation is tM(1,0), four flavors, tP(0,1).
This gives the genuine projective quadratic Casimir contraction. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.ProjectiveCasimir
open Matrix BigOperators BPS
open scoped Matrix
abbrev I:=Fin 8
abbrev Mat:=Matrix I I ℂ
def odd(i:I):Bool:=decide (2 ≤ i.val ∧ i.val < 6)
def sign(i:I):ℂ:=if odd i then -1 else 1
def evenIndicator(i:I):ℂ:=if odd i then 0 else 1
def unit(i j:I):Mat:=Matrix.single i j 1
def supertrace(X:Mat):ℂ:=∑i:I,sign i*X i i
def evenId:Mat:=Matrix.diagonal evenIndicator
def proj(X:Mat):Mat:=X-(supertrace X/4) • evenId
def D(i:I):Mat:=proj (unit i i)

theorem sign_sq(i:I):sign i*sign i=1:=by
 unfold sign;split <;>ring
lemma trace_add(X Y:Mat):supertrace (X+Y)=supertrace X+supertrace Y:=by
 unfold supertrace
 simp [Matrix.add_apply,mul_add,Finset.sum_add_distrib]
lemma trace_sub(X Y:Mat):supertrace (X-Y)=supertrace X-supertrace Y:=by
 unfold supertrace
 simp [Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib]
lemma trace_smul(c:ℂ)(X:Mat):supertrace (c • X)=c*supertrace X:=by
 unfold supertrace
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i hi
 simp [Matrix.smul_apply,smul_eq_mul];ring
lemma trace_even:supertrace evenId=4:=by
 norm_num [supertrace,evenId,evenIndicator,sign,odd,Fin.sum_univ_succ]
lemma trace_center:supertrace (1:Mat)=0:=by
 norm_num [supertrace,Matrix.one_apply,sign,odd,Fin.sum_univ_succ]
theorem projection_trace(X:Mat):supertrace (proj X)=0:=by
 rw [proj,trace_sub,trace_smul,trace_even]
 ring
lemma project_if {X:Mat}(H:supertrace X=0):proj X=X:=by simp [proj,H]
lemma proj_add(X Y:Mat):proj (X+Y)=proj X+proj Y:=by
 unfold proj
 rw [trace_add,add_div,add_smul]
 abel
lemma proj_smul(c:ℂ)(X:Mat):proj (c • X)=c • proj X:=by
 unfold proj
 rw [trace_smul,smul_sub,smul_smul]
 congr 1
 ring
lemma proj_zero:proj (0:Mat)=0:=by simp [proj,supertrace]
def projLin:Mat→ₗ[ℂ]Mat where
 toFun:=proj
 map_add':=proj_add
 map_smul':=proj_smul

lemma trace_unit(i j:I):supertrace (unit i j)=if i=j then sign i else 0:=by
 classical
 by_cases H:i=j
 · subst j
   unfold supertrace unit
   simp [Matrix.single,Matrix.of_apply,mul_ite,Finset.sum_ite_eq']
 · unfold supertrace unit
   simp only [Matrix.single,Matrix.of_apply,mul_ite,mul_one,mul_zero,if_neg H]
   apply Finset.sum_eq_zero
   intro k hk
   by_cases A:i=k <;> by_cases B:j=k <;>simp [A,B] <;>exact False.elim (H (A.trans B.symm))
lemma proj_unit(i j:I)(ne:i≠j):proj (unit i j)=unit i j:=by
 apply project_if;rw [trace_unit,if_neg ne]
lemma D_def(i:I):D i=unit i i-(sign i/4) • evenId:=by
 unfold D proj;rw [trace_unit,if_pos rfl]
lemma sum_D:∑i:I,D i=(1:Mat):=by
 unfold D
 change (∑i:I,projLin (unit i i))=1
 rw [←map_sum]
 change proj (∑i:I,Matrix.single i i 1)=1
 rw [Matrix.sum_single_one]
 exact project_if trace_center

lemma matrix_units(X:Mat):∑i:I,∑j:I,X i j • unit i j=X:=by
 simp_rw [unit,Matrix.smul_single,smul_eq_mul,mul_one]
 exact Matrix.sum_sum_single X
lemma trace_mul_unit(X:Mat)(i j:I):supertrace (X*unit j i)=sign i*X i j:=by
 have E(k:I):(X*unit j i) k k=if k=i then X k j else 0:=by
  by_cases H:k=i
  · subst k;simp [unit,mul_single_apply_same]
  · simp [unit,H]
 unfold supertrace
 simp_rw [E,mul_ite,mul_zero]
 simp
lemma projected_units(X:Mat)(h:supertrace X=0):
 ∑i:I,∑j:I,X i j • proj (unit i j)=X:=by
 change (∑i:I,∑j:I,X i j • projLin (unit i j))=X
 simp_rw [←map_smul,←map_sum]
 rw [matrix_units]
 exact project_if h

/-- The inverse bilinear supertrace pairing, evaluated against a
traceless X, returns X modulo the center. The signed duals of the
offdiagonal units are the usual s_i E_ji; the projected D_i handle
the degenerate gl/sl diagonal directions genuinely. -/
theorem inverse_pairing(X:Mat)(hs:supertrace X=0):
 ∑i:I,∑j:I,(sign i*supertrace (X*proj (unit j i))) • proj (unit i j)=
 X-(supertrace (X*evenId)/4) • (1:Mat):=by
 have E(i j:I):supertrace (X*proj (unit j i))=
  sign i*X i j-(if i=j then sign i*supertrace (X*evenId)/4 else 0):=by
  by_cases h:i=j
  · subst j
    rw [show proj (unit i i)=D i from rfl,D_def,mul_sub,Matrix.mul_smul,trace_sub,trace_smul,trace_mul_unit,if_pos rfl]
    ring
  · rw [proj_unit j i (Ne.symm h),trace_mul_unit,if_neg h]
    ring
 have H(i j:I):(sign i*supertrace (X*proj (unit j i))) • proj (unit i j)=
    X i j • proj (unit i j)-
    (if i=j then (supertrace (X*evenId)/4) • D i else 0):=by
  rw [E]
  by_cases h:i=j
  · subst j;rw [if_pos rfl,if_pos rfl,mul_sub,←mul_assoc,sign_sq,one_mul,sub_smul]
    have A:sign i*(sign i*supertrace (X*evenId)/4)=supertrace (X*evenId)/4:=by
     rw [←mul_div_assoc,←mul_assoc,sign_sq,one_mul]
    rw [A];rfl
  · rw [if_neg h,if_neg h,sub_zero,←mul_assoc,sign_sq,one_mul,sub_zero]
 simp_rw [H,Finset.sum_sub_distrib]
 rw [projected_units X hs]
 congr 1
 have F(i:I):(∑j:I,if i=j then (supertrace (X*evenId)/4) • D i else 0)=(supertrace (X*evenId)/4) • D i:=by simp
 simp_rw [F]
 rw [←Finset.smul_sum,sum_D]

#print axioms projection_trace
#print axioms sum_D
#print axioms inverse_pairing
end AdS5CFT4.SUSY.Super.ProjectiveCasimir
