import AdS5CFT4.Protected.StringMassiveSpinTwoSource

/-! Actual orthogonal polarization projection for the 44 massive
symmetric traceless tensor components in nine Euclidean rest
directions. It has the usual rank-four completeness kernel,
proved against arbitrary original matrix components. -/
noncomputable section
namespace AdS5CFT4.Protected.MassiveSew
open Matrix Finset
open scoped Classical

def ttProject(A:Sym):Sym:=(1/2:ℝ) • (A+Aᵀ)-(A.trace/9) • 1

theorem tt_sym(A:Sym):(ttProject A)ᵀ=ttProject A:=by simp [ttProject,add_comm]
theorem tt_trace(A:Sym):(ttProject A).trace=0:=by
 simp [ttProject,trace_sub,trace_smul,trace_add,trace_transpose,trace_one];ring
theorem tt_on_range(A:Sym)(H:Aᵀ=A)(T:A.trace=0):ttProject A=A:=by
 rw [ttProject,H,T]
 ext i j
 simp;ring
theorem tt_idempotent(A:Sym):ttProject (ttProject A)=ttProject A:=tt_on_range _ (tt_sym A) (tt_trace A)

def d(i j:Fin 9):ℝ:=if i=j then 1 else 0
def completeness(i j a b:Fin 9):ℝ:=(d i a*d j b+d i b*d j a)/2-(d i j*d a b)/9

theorem actual_completeness(A:Sym)(i j:Fin 9):
 ttProject A i j=∑a:Fin 9,∑b:Fin 9,completeness i j a b*A a b:=by
 have T1:(∑a:Fin 9,∑b:Fin 9,d i a*d j b*A a b)=A i j:=by
  simp [d,ite_mul,mul_ite]
 have T2:(∑a:Fin 9,∑b:Fin 9,d i b*d j a*A a b)=A j i:=by
  simp [d,ite_mul,mul_ite]
 have T3:(∑a:Fin 9,∑b:Fin 9,d i j*d a b*A a b)=d i j*A.trace:=by
  unfold Matrix.trace Matrix.diag
  simp only [mul_assoc,←mul_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  simp [d,ite_mul]
 have E(a b:Fin 9):completeness i j a b*A a b=
     (d i a*d j b*A a b+d i b*d j a*A a b)/2-(d i j*d a b*A a b)/9:=by
  unfold completeness;ring
 simp only [E,sum_sub_distrib,←sum_div,sum_add_distrib]
 rw [T1,T2,T3]
 simp [ttProject,Matrix.one_apply,d]
 by_cases h:i=j <;>simp [h] <;>ring

lemma pair_comm(A B:Sym):euclideanPair A B=euclideanPair B A:=by
 unfold euclideanPair
 simp_rw [mul_comm]

lemma pair_add(A B C:Sym):euclideanPair A (B+C)=euclideanPair A B+euclideanPair A C:=by
 simp [euclideanPair,mul_add,sum_add_distrib]
lemma pair_sub(A B C:Sym):euclideanPair A (B-C)=euclideanPair A B-euclideanPair A C:=by
 simp [euclideanPair,mul_sub,sum_sub_distrib]
lemma pair_scale(A B:Sym)(c:ℝ):euclideanPair A (c • B)=c*euclideanPair A B:=by
 unfold euclideanPair
 rw [Finset.mul_sum]
 apply sum_congr rfl
 intro i _
 rw [Finset.mul_sum]
 apply sum_congr rfl
 intro j _
 simp only [Matrix.smul_apply,smul_eq_mul]
 ring
lemma pair_transpose(A B:Sym):euclideanPair A Bᵀ=euclideanPair Aᵀ B:=by
 unfold euclideanPair
 rw [sum_comm]
 rfl
lemma pair_identity(A:Sym):euclideanPair A (1:Sym)=A.trace:=by
 simp [euclideanPair,Matrix.trace,Matrix.diag,Matrix.one_apply,mul_ite]

theorem tt_read(H A:Sym)(HS:Hᵀ=H)(HT:H.trace=0):
 euclideanPair H (ttProject A)=euclideanPair H A:=by
 rw [ttProject,pair_sub,pair_scale,pair_add,pair_transpose,HS,pair_scale,pair_identity,HT]
 ring

theorem tt_orthogonal(H A:Sym)(HS:Hᵀ=H)(HT:H.trace=0):
 euclideanPair H (A-ttProject A)=0:=by rw [pair_sub,tt_read H A HS HT,sub_self]

lemma pair_outer(a b c d':Sp):euclideanPair (outer a b) (outer c d')=prod a c*prod b d':=by
 unfold euclideanPair outer prod
 rw [sum_mul]
 apply sum_congr rfl
 intro i _
 rw [mul_sum]
 apply sum_congr rfl
 intro j _
 ring
lemma trace_outer(a b:Sp):(outer a b).trace=prod a b:=rfl

theorem source_trace(E:ℝ)(u e:Sp)(U:prod u u=1)(P:prod e e=1):
 (rawSource E u e).trace=3*E^2:=by
 simp [rawSource,trace_smul,trace_add,trace_outer,U,P];ring

theorem selected_projected_source(E:ℝ)(u e:Sp)(U:prod u u=1)(P:prod e e=1):
 ttProject (rawSource E u e)=E^2 • (outer u u+(2:ℝ) • outer e e-(1/3:ℝ) • 1):=by
 rw [ttProject,source_trace E u e U P]
 ext i j
 simp [rawSource,outer,smul_eq_mul]
 ring

def actualSpinTwoSew(E:ℝ)(u v e:Sp):ℝ:=
 euclideanPair (ttProject (rawSource E u e)) (ttProject (rawSource E v e))

theorem selected_two_vertex(E:ℝ)(u v e:Sp)
 (U:prod u u=1)(V:prod v v=1)(P:prod e e=1)
 (Ue:prod u e=0)(Ve:prod v e=0):
 actualSpinTwoSew E u v e=E^4*((prod u v)^2+3):=by
 unfold actualSpinTwoSew
 rw [tt_read _ _ (tt_sym _) (tt_trace _),selected_projected_source E u e U P,rawSource]
 have A(A B C:Sym):euclideanPair (A+B) C=euclideanPair A C+euclideanPair B C:=by rw [pair_comm (A+B),pair_add,pair_comm C A,pair_comm C B]
 have S(A B C:Sym):euclideanPair (A-B) C=euclideanPair A C-euclideanPair B C:=by rw [pair_comm (A-B),pair_sub,pair_comm C A,pair_comm C B]
 have K(c:ℝ)(A B:Sym):euclideanPair (c • A) B=c*euclideanPair A B:=by rw [pair_comm (c • A),pair_scale,pair_comm B A]
 have I(A:Sym):euclideanPair (1:Sym) A=A.trace:=by rw [pair_comm,pair_identity]
 simp only [A,S,K,I,pair_scale,pair_add,pair_sub,pair_outer,trace_add,trace_smul,trace_outer]
 rw [inner_eq e v,Ue,Ve,V,P]
 ring

#print axioms actual_completeness
#print axioms tt_orthogonal
#print axioms selected_two_vertex
end AdS5CFT4.Protected.MassiveSew
