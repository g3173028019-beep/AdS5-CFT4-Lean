import AdS5CFT4.SUSY.MultiSymTraceRecursion
import Mathlib.RingTheory.Adjoin.Basic

/-! Completeness of arbitrary polarized traces in the reduced
commuting diagonal algebra. Recursion permits all finite-rank
collisions and uses characteristic zero only in averaging.
No completeness claim about the interacting operator cohomology. -/
noncomputable section
open BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.MultiSym

def traceAlgebra(N:ℕ):Subalgebra ℂ (Poly N):=Algebra.adjoin ℂ (Set.range (moment N))
lemma trace_mem(N:ℕ)(a:Grade):moment N a∈traceAlgebra N:=
 Algebra.subset_adjoin ⟨a,rfl⟩
theorem distinct_mem(N n:ℕ)(b:Fin n→Grade):injMoment N n b∈traceAlgebra N:=by
 induction n with
 | zero =>
   haveI:Unique (Fin 0↪Fin N):=⟨⟨Function.Embedding.ofIsEmpty⟩,fun e=>by ext i;exact Fin.elim0 i⟩
   simp [injMoment]
 | succ n ih =>
   have E:Fin.cons (b 0) (Fin.tail b)=b:=Fin.cons_self_tail b
   nth_rw 1 [←E]
   rw [eq_sub_iff_add_eq.mpr (trace_times_distinct N n (b 0) (Fin.tail b)).symm]
   exact (traceAlgebra N).sub_mem
     ((traceAlgebra N).mul_mem (trace_mem N _) (ih _))
     ((traceAlgebra N).sum_mem (fun j _=>ih _))

lemma moment_invariant(N:ℕ)(a:Grade):WeylInvariant (moment N a):=by
 intro σ
 unfold moment rowMono
 simp only [map_sum,map_mul,map_pow,rename_X]
 exact Equiv.sum_comp σ.symm (fun i:Fin N=>X (i,0)^a 0*X (i,1)^a 1*X (i,2)^a 2)

def invariantAlgebra(N:ℕ):Subalgebra ℂ (Poly N) where
 carrier:={p|WeylInvariant p}
 zero_mem':=by intro σ;simp
 one_mem':=by intro σ;simp
 add_mem':=by intro p q hp hq σ;rw [map_add,hp σ,hq σ]
 mul_mem':=by intro p q hp hq σ;rw [map_mul,hp σ,hq σ]
 algebraMap_mem':=by intro c σ;simp

theorem trace_subset(N:ℕ):traceAlgebra N ≤ invariantAlgebra N:=by
 apply Algebra.adjoin_le
 rintro _ ⟨a,rfl⟩
 exact moment_invariant N a

def rowExponent{N:ℕ}(e:Var N→₀ℕ)(i:Fin N):Grade:=fun j=>e (i,j)
lemma monomial_rows{N:ℕ}(e:Var N→₀ℕ)(c:ℂ):
 monomial e c=C c*∏i:Fin N,rowMono (rowExponent e i) i:=by
 rw [monomial_eq,Finsupp.prod_fintype]
 · congr 1
   rw [Fintype.prod_prod_type]
   apply Finset.prod_congr rfl
   intro i hi
   simp [rowMono,rowExponent,Fin.prod_univ_three,mul_assoc]
 · intro i;simp

lemma orbit_trace{N:ℕ}(e:Var N→₀ℕ)(c:ℂ):
 (∑σ:Equiv.Perm (Fin N),rename (varPerm σ) (monomial e c))=
 C c*injMoment N N (rowExponent e):=by
 classical
 simp_rw [monomial_rows,map_mul,map_prod,rename_C]
 rw [←Finset.mul_sum]
 congr 1
 unfold injMoment rowMono
 let E:Equiv.Perm (Fin N)≃(Fin N↪Fin N):=
   ({toFun:=Equiv.symm,invFun:=Equiv.symm,left_inv:=Equiv.symm_symm,right_inv:=Equiv.symm_symm}:
     Equiv.Perm (Fin N)≃Equiv.Perm (Fin N)).trans (Equiv.embeddingEquivOfFinite (Fin N)).symm
 apply Fintype.sum_equiv E
 intro σ
 simp [varPerm,rename_X]
 rfl

theorem sum_orbit_mem{N:ℕ}(p:Poly N):
 (∑σ:Equiv.Perm (Fin N),rename (varPerm σ) p)∈traceAlgebra N:=by
 classical
 nth_rw 1 [p.as_sum]
 simp_rw [map_sum]
 rw [Finset.sum_comm]
 apply (traceAlgebra N).sum_mem
 intro e he
 rw [orbit_trace]
 exact (traceAlgebra N).mul_mem ((traceAlgebra N).algebraMap_mem _) (distinct_mem N N _)

theorem invariant_trace(N:ℕ)(p:Poly N)(hp:WeylInvariant p):p∈traceAlgebra N:=by
 have H:=sum_orbit_mem p
 have Hp:∀σ:Equiv.Perm (Fin N),rename (varPerm σ) p=p:=hp
 simp_rw [Hp] at H
 rw [Finset.sum_const,Finset.card_univ,←Nat.cast_smul_eq_nsmul ℂ] at H
 have nz:(Fintype.card (Equiv.Perm (Fin N)):ℂ)≠0:=Nat.cast_ne_zero.mpr Fintype.card_ne_zero
 have h:((Fintype.card (Equiv.Perm (Fin N)):ℂ)⁻¹) •
     ((Fintype.card (Equiv.Perm (Fin N)):ℂ) • p)∈traceAlgebra N:=
   (traceAlgebra N).smul_mem H _
 rwa [smul_smul,inv_mul_cancel₀ nz,one_smul] at h

theorem actual_trace_algebra(N:ℕ):traceAlgebra N=invariantAlgebra N:=by
 apply le_antisymm (trace_subset N)
 intro p hp
 exact invariant_trace N p hp
#print axioms distinct_mem
#print axioms actual_trace_algebra
end AdS5CFT4.SUSY.MultiSym
