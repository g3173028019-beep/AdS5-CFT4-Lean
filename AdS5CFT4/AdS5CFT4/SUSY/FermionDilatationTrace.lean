import AdS5CFT4.SUSY.FermionDilatationGauge
import Mathlib.Tactic.Module
/-! Actual homogeneous gauge-invariant odd trace polynomials at
finite N. Use gauge derivation and center CAR on the literal
exterior-valued matrix powers. No independence of trace words
is assumed; matrix rank identities are retained. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.FermionD2
open Protected.FermionTrace
theorem count_power(N k:ℕ)(i j:Fin N):
 count N ((mat N^k) i j)=(k:ℂ) • ((mat N^k) i j):=by
 induction k generalizing i j with
 | zero=>by_cases h:i=j <;>simp [Matrix.one_apply,h,count_vac]
 | succ k IH=>
   simp only [pow_succ',Matrix.mul_apply,map_sum,Finset.smul_sum]
   apply Finset.sum_congr rfl
   intro a _
   rw [count_product,IH,mul_smul_comm,Nat.cast_succ]
   module

/-- Gauge Gij acts by the actual adjoint commutator on the full
power of the odd matrix. The interior color endpoint terms cancel. -/
theorem gauge_power{N:ℕ}(i j:Fin N)(k:ℕ)(a b:Fin N):
 gauge i j ((mat N^k) a b)=(if j=a then (mat N^k) i b else 0)-
 (if i=b then (mat N^k) a j else 0):=by
 induction k generalizing a b with
 | zero=> 
   by_cases h:a=b <;>by_cases h1:j=a <;>by_cases h2:i=b <;>
    simp [Matrix.one_apply,gauge_vac,h,h1,h2] <;>grind
 | succ k IH=>
   have E(t:Fin N):gauge i j (mat N a t*(mat N^k) t b)=
     (if j=t then mat N a t*(mat N^k) i b else 0)-
     (if i=b then mat N a t*(mat N^k) t j else 0)+
     (if j=a then mat N i t*(mat N^k) t b else 0)-
     (if i=t then mat N a j*(mat N^k) t b else 0):=by
    rw [gauge_product,IH,mul_sub]
    by_cases h:j=t <;>by_cases p:i=b <;>simp [h,p]
   simp only [pow_succ',Matrix.mul_apply,map_sum,E,Finset.sum_add_distrib,Finset.sum_sub_distrib]
   by_cases h:j=a <;>by_cases p:i=b <;>
    simp [h,p,Finset.sum_ite_eq,Finset.sum_ite_eq'] <;>abel

theorem trace_gauge(N k:ℕ)(i j:Fin N):gauge i j (traceWord N k)=0:=by
 unfold traceWord Matrix.trace
 simp only [Matrix.diag,map_sum,gauge_power,Finset.sum_sub_distrib]
 simp [Finset.sum_ite_eq,Finset.sum_ite_eq']
theorem trace_count(N k:ℕ):count N (traceWord N k)=(k:ℂ) • traceWord N k:=by
 unfold traceWord Matrix.trace
 simp [Matrix.diag,map_sum,count_power,Finset.smul_sum]

lemma center_recurrence(N k:ℕ)(a b:Fin N):
 centerRemove N ((mat N^(k+1)) a b)=
 (mat N^k) a b-∑t:Fin N,mat N a t*centerRemove N ((mat N^k) t b):=by
 simp only [pow_succ',Matrix.mul_apply,map_sum,center_product,Finset.sum_sub_distrib]
 simp [Finset.sum_ite_eq,Finset.sum_ite_eq']
theorem center_powers(N k:ℕ):
 (∀a b:Fin N,centerRemove N ((mat N^(2*k)) a b)=0) ∧
 (∀a b:Fin N,centerRemove N ((mat N^(2*k+1)) a b)=(mat N^(2*k)) a b):=by
 induction k with
 | zero=>
   constructor
   · intro a b;by_cases h:a=b <;>simp [Matrix.one_apply,h,center_vac]
   · intro a b
     rw [center_recurrence]
     simp only [Nat.mul_zero,pow_zero]
     have E(t:Fin N):centerRemove N ((1:Matrix (Fin N) (Fin N) (Fock N)) t b)=0:=by
      by_cases h:t=b <;>simp [Matrix.one_apply,h,center_vac]
     simp [E]
 | succ k IH=>
   have E:∀a b:Fin N, centerRemove N ((mat N^(2*(k+1))) a b)=0:=by
    intro a b
    rw [show 2*(k+1)=2*k+1+1 by omega,center_recurrence]
    simp_rw [IH.2]
    rw [←Matrix.mul_apply,←pow_succ',sub_self]
   constructor
   · exact E
   · intro a b
     rw [center_recurrence]
     simp_rw [E,mul_zero,Finset.sum_const_zero,sub_zero]

/-- Every positive odd trace of length at least three is actually
center independent (the trace derivative is the vanishing even
trace). This is stronger than just one cubic test. -/
theorem trace_center(N m:ℕ):centerRemove N (traceWord N (2*(m+1)+1))=0:=by
 unfold traceWord Matrix.trace
 simp only [Matrix.diag,map_sum,(center_powers N (m+1)).2]
 exact all_even_traces N m
#print axioms count_power
#print axioms gauge_power
#print axioms trace_gauge
#print axioms trace_count
#print axioms trace_center
end AdS5CFT4.SUSY.FermionD2
