import AdS5CFT4.Perturbative.NarainCurrentOPE
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Homogeneous Laurent modes of the actual 2×2 sl₂ current
basis. The residue rule from a double pole is m δ_(m+n=0);
the computed Wick normalization is the trace form with level one.
Verify the central cocycle and finite Lie brackets explicitly. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Narain
open Matrix Complex

abbrev M2:=Matrix (Fin 2) (Fin 2) ℂ

def cartan:M2:=!![1/2,0;0,-1/2]
def raising:M2:=!![0,1;0,0]
def lowering:M2:=!![0,0;1,0]
def lieM(A B:M2):M2:=A*B-B*A
def traceForm(A B:M2):ℂ:=(A*B).trace

theorem finite_lie_table:
    lieM cartan raising=raising ∧ lieM cartan lowering= -lowering ∧
    lieM raising lowering= (2:ℂ) • cartan:=by
  constructor
  · ext i j
    fin_cases i <;>fin_cases j <;>norm_num [lieM,cartan,raising,lowering,Matrix.mul_apply,Fin.sum_univ_two]
  constructor
  · ext i j
    fin_cases i <;>fin_cases j <;>norm_num [lieM,cartan,raising,lowering,Matrix.mul_apply,Fin.sum_univ_two]
  · ext i j
    fin_cases i <;>fin_cases j <;>norm_num [lieM,cartan,raising,lowering,Matrix.mul_apply,Fin.sum_univ_two]

theorem trace_table:
    traceForm cartan cartan=1/2 ∧ traceForm raising lowering=1 ∧
    traceForm lowering raising=1 ∧ traceForm cartan raising=0 ∧
    traceForm cartan lowering=0 ∧ traceForm raising raising=0 ∧ traceForm lowering lowering=0:=by
  norm_num [traceForm,cartan,raising,lowering,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two]

theorem trace_lie_cycle(A B C:M2):
    traceForm (lieM A B) C=traceForm (lieM B C) A:=by
  unfold traceForm lieM
  simp only [sub_mul,trace_sub]
  have E:(A*B*C).trace=(B*C*A).trace:=by
    rw [Matrix.mul_assoc A B C,trace_mul_comm A (B*C)]
  have F:(B*A*C).trace=(C*B*A).trace:=by
    rw [trace_mul_comm (B*A) C,Matrix.mul_assoc C B A]
  rw [E,F]

def central(m n:ℤ)(A B:M2):ℂ:=if m+n=0 then (m:ℂ)*traceForm A B else 0

theorem central_antisym(m n:ℤ)(A B:M2):
    central m n A B= -central n m B A:=by
  unfold central
  by_cases h:m+n=0
  · have H:n+m=0:=by omega
    rw [if_pos h,if_pos H]
    unfold traceForm
    rw [trace_mul_comm B A]
    have E:m= -n:=by omega
    simp [E]
  · have H:n+m≠0:=by omega
    simp [h,H]

theorem central_cocycle(m n r:ℤ)(A B C:M2):
    central (m+n) r (lieM A B) C+
      central (n+r) m (lieM B C) A+
      central (r+m) n (lieM C A) B=0:=by
  unfold central
  by_cases h:m+n+r=0
  · have H1:n+r+m=0:=by omega
    have H2:r+m+n=0:=by omega
    simp only [if_pos h,if_pos H1,if_pos H2]
    rw [trace_lie_cycle C A B,trace_lie_cycle A B C]
    have HH:((m:ℂ)+(n:ℂ)+(r:ℂ))=0:=by exact_mod_cast h
    push_cast
    linear_combination 2*traceForm (lieM B C) A*HH
  · have H1:n+r+m≠0:=by omega
    have H2:r+m+n≠0:=by omega
    simp [h,H1,H2]

#print axioms finite_lie_table
#print axioms trace_table
#print axioms central_cocycle
end AdS5CFT4.Perturbative.Narain
