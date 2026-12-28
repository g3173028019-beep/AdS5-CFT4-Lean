import AdS5CFT4.SUSY.FullMixedQuadraticHamiltonian
/-! Exact change from a measured raw oscillator pair basis
to normalized finite-color trace operators. The input
diagonal factors are nonzero and include the genuine
orientation sign; this converts the physical two-site
kernel without mistaking raw non-unit jet norms for a
Euclidean trace Gram. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators
variable {J:Type*}[Fintype J][DecidableEq J]
def rawDensity{K L:ℕ}(tag:J→LPair K L)(factor:J→ℂ)(M:J→J→ℂ)(u v:LPair K L):ℂ:=
 ∑x:J,∑y:J,if u=tag x ∧ v=tag y then (factor x/factor y)*M y x else 0
def taggedTrace{K L N:ℕ}(tag:J→LPair K L)(factor:J→ℂ)(j:J):Mix K L N:=
 factor j • traceMode (tag j)
lemma raw_density_read{K L:ℕ}(tag:J→LPair K L)(I:Function.Injective tag)(factor:J→ℂ)(M:J→J→ℂ)
 (u:LPair K L)(j:J):
 rawDensity tag factor M u (tag j)=∑x:J,if u=tag x then (factor x/factor j)*M j x else 0:=by
 unfold rawDensity
 apply Finset.sum_congr rfl;intro x _
 by_cases H:u=tag x <;>simp only [H,true_and,false_and,ite_false,ite_true,I.eq_iff,
    Finset.sum_ite_eq,Finset.mem_univ,Finset.sum_const_zero]
lemma raw_density_sum{K L N:ℕ}(tag:J→LPair K L)(I:Function.Injective tag)(factor:J→ℂ)(M:J→J→ℂ)(j:J):
 (∑u:LPair K L,rawDensity tag factor M u (tag j) • traceMode (N:=N) u)=
 ∑x:J,((factor x/factor j)*M j x) • traceMode (tag x):=by
 simp_rw [raw_density_read tag I,Finset.sum_smul,ite_smul,zero_smul]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro x _
 simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
theorem tagged_H{K L N:ℕ}(hN:0<N)(tag:J→LPair K L)(I:Function.Injective tag)
 (factor:J→ℂ)(NZ:∀j,factor j≠0)(flip:J→J)
 (F:∀j,tag (flip j)=swapLabels (tag j))
 (S:∀j,factor (flip j)=koszul (tag j).1 (tag j).2*factor j)
 (M:J→J→ℂ)(j:J):
 Hsu (rawDensity tag factor M) (taggedTrace (N:=N) tag factor j)=
 ∑x:J,(M j x+M (flip j) x) • taggedTrace tag factor x:=by
 unfold taggedTrace
 rw [map_smul,physical_quadratic_H hN]
 rw [←F j]
 simp only [add_smul,Finset.sum_add_distrib]
 have V:(∑u:LPair K L,(koszul (tag j).1 (tag j).2*rawDensity tag factor M u (tag (flip j))) • traceMode (N:=N) u)=
  koszul (tag j).1 (tag j).2 • (∑u:LPair K L,rawDensity tag factor M u (tag (flip j)) • traceMode u):=by
  rw [Finset.smul_sum]
  simp only [smul_smul]
 rw [V,raw_density_sum tag I,raw_density_sum tag I]
 simp only [smul_add,Finset.smul_sum,smul_smul]
 have A(x:J):factor j*((factor x/factor j)*M j x)=M j x*factor x:=by
   field_simp [NZ j] <;>ring
 have B(x:J):factor j*(koszul (tag j).1 (tag j).2*((factor x/factor (flip j))*M (flip j) x))=
   M (flip j) x*factor x:=by
  field_simp [NZ (flip j)]
  rw [S]
  ring
 simp_rw [A,B]
theorem tagged_flip{K L N:ℕ}(tag:J→LPair K L)(factor:J→ℂ)(flip:J→J)
 (F:∀j,tag (flip j)=swapLabels (tag j))
 (S:∀j,factor (flip j)=koszul (tag j).1 (tag j).2*factor j)(j:J):
 taggedTrace (N:=N) tag factor (flip j)=taggedTrace tag factor j:=by
 rw [taggedTrace,taggedTrace,F,S,actual_trace_exchange,smul_smul]
 have C:(koszul (tag j).1 (tag j).2*factor j)*koszul (tag j).1 (tag j).2=factor j:=by
  calc
   _=(koszul (tag j).1 (tag j).2*koszul (tag j).1 (tag j).2)*factor j:=by ring
   _=_:=by rw [k_square,one_mul]
 rw [C]
#print axioms raw_density_sum
#print axioms tagged_H
#print axioms tagged_flip
end AdS5CFT4.SUSY.FullMixed
