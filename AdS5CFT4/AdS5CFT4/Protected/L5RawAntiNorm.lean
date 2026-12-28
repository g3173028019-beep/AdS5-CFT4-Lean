import AdS5CFT4.Protected.L5OpenMatrixNorms
noncomputable section
namespace AdS5CFT4.Protected.L5Mixed
open Finset Matrix MvPolynomial
open AdS5CFT4.Protected.TraceSplit (mat tr)
open AdS5CFT4.Protected.FiniteColorFtermLiteral (Pol)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open scoped Classical
lemma diag_self_power(N m:ℕ):pairGram (1:AMat N) (mat N^m) 1 (mat N^m)=(N:ℂ)*openNorm N m:=by
 have E:=pairGram_first_diag (1:Pol (Ix N)) (mat N^m) (1:AMat N) (mat N^m)
 simp only [one_smul,one_mul,Matrix.trace_one,Fintype.card_fin] at E
 rw [E]
 have Cn:((N:ℕ):Pol (Ix N))=C (N:ℂ):=(map_natCast (C:ℂ→+*Pol (Ix N)) N).symm
 simp only [Cn,inner_scalarR,←mul_sum,Fintype.sum_prod_type]
 rw [sum_comm];rfl
lemma diag_opp_power(N m:ℕ):pairGram (1:AMat N) (mat N^m) (mat N^m) 1=Gaussian.inner (tr N m) (tr N m):=by
 simpa only [one_smul,one_mul,mul_one,tr] using pairGram_opposite_diag (1:Pol (Ix N)) 1 (mat N^m) (mat N^m)
theorem actual_raw_anti_norm(N m:ℕ):Gaussian.inner (antisymPQ (1:AMat N) (mat N^m)) (antisymPQ 1 (mat N^m))=2*((N:ℂ)*openNorm N m-Gaussian.inner (tr N m) (tr N m)):=by
 rw [actual_antisym_gram,diag_self_power,diag_opp_power]
lemma actual_K3_raw(N:ℕ):Gaussian.inner (antisymPQ (1:AMat N) (mat N^1)) (antisymPQ 1 (mat N^1))=2*(N:ℂ)*((N:ℂ)^2-1):=by
 rw [actual_raw_anti_norm,openNorm_one,traceNorm_one];ring
lemma actual_K4_raw(N:ℕ):Gaussian.inner (antisymPQ (1:AMat N) (mat N^2)) (antisymPQ 1 (mat N^2))=2*(N:ℂ)^2*((N:ℂ)^2-1):=by
 rw [actual_raw_anti_norm,openNorm_two,traceNorm_two];ring
lemma actual_S1_raw(N:ℕ):Gaussian.inner (antisymPQ (1:AMat N) (mat N^3)) (antisymPQ 1 (mat N^3))=2*(N:ℂ)^5+4*(N:ℂ)^3-6*N:=by
 rw [actual_raw_anti_norm,openNorm_three,traceNorm_three];ring
#print axioms actual_raw_anti_norm
#print axioms actual_S1_raw
end AdS5CFT4.Protected.L5Mixed
