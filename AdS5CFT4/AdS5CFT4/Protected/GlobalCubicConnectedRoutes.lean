import AdS5CFT4.Protected.GlobalScalarCubicExchangeFock
noncomputable section
namespace AdS5CFT4.Protected.GlobalCubicExchange
open Real Finset
open scoped BigOperators
lemma annA_zero(n:ℕ):aA (stateBasis 0 n)=0:=by
 funext x;rcases x with ⟨i,j⟩;simp [aA,stateBasis,Prod.mk.injEq]
lemma annA_succ(m n:ℕ):aA (stateBasis (m+1) n)=sqrt ((m:ℝ)+1) • stateBasis m n:=by
 funext x;rcases x with ⟨i,j⟩
 by_cases h:i=m
 · subst i;simp [aA,stateBasis,Prod.mk.injEq,Pi.smul_apply,smul_eq_mul]
 · simp [aA,stateBasis,Prod.mk.injEq,Pi.smul_apply,smul_eq_mul,h]
lemma creA_basis(m n:ℕ):adA (stateBasis m n)=sqrt ((m:ℝ)+1) • stateBasis (m+1) n:=by
 funext x;rcases x with ⟨i,j⟩
 cases i with
 |zero=>simp [adA,stateBasis,Prod.mk.injEq,Pi.smul_apply,smul_eq_mul]
 |succ i=>by_cases h:i=m <;>simp [adA,stateBasis,Prod.mk.injEq,Pi.smul_apply,smul_eq_mul,h,Nat.succ_eq_add_one] <;> try subst i <;>simp
lemma annB_zero(m:ℕ):aB (stateBasis m 0)=0:=by
 funext x;rcases x with ⟨i,j⟩;simp [aB,stateBasis,Prod.mk.injEq]
lemma creB_basis(m n:ℕ):adB (stateBasis m n)=sqrt ((n:ℝ)+1) • stateBasis m (n+1):=by
 funext x;rcases x with ⟨i,j⟩
 cases j with
 |zero=>simp [adB,stateBasis,Prod.mk.injEq,Pi.smul_apply,smul_eq_mul]
 |succ j=>by_cases h:j=n <;>simp [adB,stateBasis,Prod.mk.injEq,Pi.smul_apply,smul_eq_mul,h,Nat.succ_eq_add_one] <;> try subst j <;>simp
lemma annA_scale(c:ℝ)(f:State2):aA (c • f)=c • aA f:=by funext x;simp [aA,Pi.smul_apply,smul_eq_mul];ring
lemma creA_scale(c:ℝ)(f:State2):adA (c • f)=c • adA f:=by funext x;by_cases h:x.1=0 <;>simp [adA,h,Pi.smul_apply,smul_eq_mul] <;>ring
lemma annB_scale(c:ℝ)(f:State2):aB (c • f)=c • aB f:=by funext x;simp [aB,Pi.smul_apply,smul_eq_mul];ring
lemma creB_scale(c:ℝ)(f:State2):adB (c • f)=c • adB f:=by funext x;by_cases h:x.2=0 <;>simp [adB,h,Pi.smul_apply,smul_eq_mul] <;>ring
lemma annA_zeroF:aA 0=0:=by funext x;simp [aA]
lemma creA_zeroF:adA 0=0:=by funext x;simp [adA]
lemma annB_zeroF:aB 0=0:=by funext x;simp [aB]
lemma creB_zeroF:adB 0=0:=by funext x;simp [adB]
lemma sqrt2_mul:sqrt (2:ℝ)*sqrt 2=2:=by rw [←pow_two,sq_sqrt (by norm_num)]
lemma sqrt3_mul:sqrt (3:ℝ)*sqrt 3=3:=by rw [←pow_two,sq_sqrt (by norm_num)]
/-- Exact original cubic source on the vacuum, one-particle and two-particle states. -/
theorem actual_ground_routes:
 normalAAB (stateBasis 0 0)=sqrt 2 • stateBasis 2 1 ∧
 normalAAB (stateBasis 1 0)=(2:ℝ) • stateBasis 1 1+(sqrt 2*sqrt 3) • stateBasis 3 1 ∧
 normalAAB (stateBasis 2 0)=sqrt 2 • stateBasis 0 1+(4:ℝ) • stateBasis 2 1+(2*sqrt 3) • stateBasis 4 1:=by
 constructor
 · funext x
   norm_num [normalAAB,Fintype.sum_prod_type,Fintype.sum_bool,normalWord,normalAA,annA_zero,annA_succ,creA_basis,annB_zero,creB_basis,annA_scale,creA_scale,annB_scale,creB_scale,annA_zeroF,creA_zeroF,annB_zeroF,creB_zeroF,Pi.smul_apply,smul_eq_mul] <;>ring
 constructor
 · funext x
   norm_num [normalAAB,Fintype.sum_prod_type,Fintype.sum_bool,normalWord,normalAA,annA_zero,annA_succ,creA_basis,annB_zero,creB_basis,annA_scale,creA_scale,annB_scale,creB_scale,annA_zeroF,creA_zeroF,annB_zeroF,creB_zeroF,Pi.smul_apply,smul_eq_mul] <;>ring
 · funext x
   norm_num [normalAAB,Fintype.sum_prod_type,Fintype.sum_bool,normalWord,normalAA,annA_zero,annA_succ,creA_basis,annB_zero,creB_basis,annA_scale,creA_scale,annB_scale,creB_scale,annA_zeroF,creA_zeroF,annB_zeroF,creB_zeroF,Pi.smul_apply,smul_eq_mul,sqrt2_mul] <;>ring_nf <;>rw [sq_sqrt (by norm_num:0≤(2:ℝ))] <;>ring
/-- With one excited A mode, its annihilator on the input vacuum gives zero, while both allowed ground shifts remain. B slot here is a spectator A oscillator. -/
def mixedAA(f:State2):State2:=aB (aA f)+adB (aA f)+aB (adA f)+adB (adA f)
theorem actual_mixed_routes:
 mixedAA (stateBasis 0 0)=stateBasis 1 1 ∧
 mixedAA (stateBasis 1 0)=stateBasis 0 1+sqrt 2 • stateBasis 2 1 ∧
 mixedAA (stateBasis 2 0)=sqrt 2 • stateBasis 1 1+sqrt 3 • stateBasis 3 1:=by
 constructor
 · simp [mixedAA,annA_zero,creA_basis,annB_zero,creB_basis,annB_scale,creB_scale,annB_zeroF,creB_zeroF]
 constructor
 · norm_num [mixedAA,annA_succ,creA_basis,annB_zero,creB_basis,annB_scale,creB_scale]
 · norm_num [mixedAA,annA_succ,creA_basis,annB_zero,creB_basis,annB_scale,creB_scale]
#print axioms actual_ground_routes
#print axioms actual_mixed_routes
end AdS5CFT4.Protected.GlobalCubicExchange
