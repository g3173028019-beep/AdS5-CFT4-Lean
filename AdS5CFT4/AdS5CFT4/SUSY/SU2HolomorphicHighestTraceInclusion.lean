import AdS5CFT4.SUSY.SU2HolomorphicTraceHilbertBound

/-! The actual highest polynomials lie in the actual
homogeneous trace spaces, not merely the upper-bound
monomial space. Graded trace multiplication is verified
on original multitraces and extended linearly. -/
noncomputable section
namespace AdS5CFT4.SUSY.SU2Holomorphic
open MvPolynomial Matrix Finset Set
open scoped BigOperators Matrix

lemma actual_trace_one:1∈actualTraceSpace 0:=by
  apply Submodule.subset_span
  exact ⟨[],rfl,rfl⟩

lemma actual_trace_mul {n m:ℕ}{p q:Three}(P:p∈actualTraceSpace n)(Q:q∈actualTraceSpace m):
    p*q∈actualTraceSpace (n+m):=by
  induction P using Submodule.span_induction with
  |mem x X=>
    rcases X with ⟨w,W,rfl⟩
    induction Q using Submodule.span_induction with
    |mem y Y=>
      rcases Y with ⟨v,V,rfl⟩
      apply Submodule.subset_span
      refine ⟨w++v,?_,?_⟩
      · simp [multiLength,List.map_append,List.sum_append,←W,←V]
      · simp [actualMultiTrace,List.map_append,List.prod_append]
    |zero=>simp
    |add x y _ _ X Y=>rw [mul_add];exact (actualTraceSpace _).add_mem X Y
    |smul a x _ X=>rw [mul_smul_comm];exact (actualTraceSpace _).smul_mem a X
  |zero=>simp
  |add x y _ _ X Y=>rw [add_mul];exact (actualTraceSpace _).add_mem X Y
  |smul a x _ X=>rw [smul_mul_assoc];exact (actualTraceSpace _).smul_mem a X

lemma actual_trace_pow{n:ℕ}{p:Three}(P:p∈actualTraceSpace n)(k:ℕ):
    p^k∈actualTraceSpace (n*k):=by
  induction k with
  |zero=>simpa using actual_trace_one
  |succ k ih=>
    rw [pow_succ,Nat.mul_succ]
    exact actual_trace_mul ih P

lemma gramEntry_trace(i j:Fin 3):gramEntry i j∈actualTraceSpace 2:=by
  have H:(actualMultiTrace [[i,j]])∈actualTraceSpace 2:=
    Submodule.subset_span ⟨[[i,j]],rfl,rfl⟩
  have E:actualMultiTrace [[i,j]]=2*gramEntry i j:=by
    simp [actualMultiTrace,actualWord,actual_trace_pair]
  rw [E] at H
  have J:=(actualTraceSpace 2).smul_mem (1/2:ℂ) H
  have K:((1/2:ℂ) • (2*gramEntry i j):Three)=gramEntry i j:=by
    rw [Algebra.smul_def,MvPolynomial.algebraMap_eq]
    rw [←mul_assoc,←show C (2:ℂ)=(2:Three) by exact map_ofNat C 2,←map_mul]
    norm_num
  rwa [K] at J

lemma gramOne_trace:gramOne∈actualTraceSpace 2:=gramEntry_trace 0 0

lemma gramTwo_trace:gramTwo∈actualTraceSpace 4:=by
  unfold gramTwo
  exact (actualTraceSpace 4).sub_mem
    (actual_trace_mul (gramEntry_trace 0 0) (gramEntry_trace 1 1))
    (actual_trace_pow (gramEntry_trace 0 1) 2)

lemma determinant_trace:determinantState∈actualTraceSpace 3:=by
  have H:(actualMultiTrace [[0,1,2]])∈actualTraceSpace 3:=
    Submodule.subset_span ⟨[[0,1,2]],rfl,rfl⟩
  have E:actualMultiTrace [[0,1,2]]=C (2*Complex.I)*determinantState:=by
    simp [actualMultiTrace,actualWord,←mul_assoc,actual_trace_triple]
  rw [E] at H
  have J:=(actualTraceSpace 3).smul_mem ((2*Complex.I)⁻¹) H
  have K:((2*Complex.I)⁻¹:ℂ) • (C (2*Complex.I)*determinantState)=determinantState:=by
    rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,←mul_assoc,←map_mul,inv_mul_cancel₀ (by simp),
      map_one,one_mul]
  rwa [K] at J

theorem true_highest_trace(a b c:ℕ):highestState a b c∈actualTraceSpace (2*a+4*b+3*c):=by
  unfold highestState
  exact actual_trace_mul (actual_trace_mul (actual_trace_pow gramOne_trace a)
    (actual_trace_pow gramTwo_trace b)) (actual_trace_pow determinant_trace c)

#print axioms actual_trace_mul
#print axioms true_highest_trace
end AdS5CFT4.SUSY.SU2Holomorphic
