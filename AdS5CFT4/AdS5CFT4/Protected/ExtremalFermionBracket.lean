import AdS5CFT4.Moduli.LLMFullEdgeStrength

/-! # Finite-rank extremal double commutator in the measured fermion space
All traces are the actual sum of one-particle multiplications. In the
double commutator with the annihilator of degree m=q+r, distinct particle
labels cancel before any sea averaging. The four remaining same-particle
terms give a discrete second difference of falling factorials, including
Pauli thresholds at ranks below the total degree. -/
noncomputable section
namespace AdS5CFT4.Protected.ExtremeTrace.Fermion
open Finset MvPolynomial
open AdS5CFT4.Moduli.LLM.Edge
open AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors (P)
open AdS4CFT3.D4FluxActualSchurQuotient (numerator sea)
open Finsupp (single)
open scoped Classical
abbrev End (N:ℕ):=Module.End ℂ (P N)
def comm {N:ℕ} (A B:End N):End N:=A.comp B-B.comp A
def create (N k:ℕ):End N:=LinearMap.mulLeft ℂ (monomialTrace N k)
def atSite {N:ℕ} (i:Fin N) (k:ℕ):End N:=LinearMap.mulLeft ℂ (X i^k)
def localOp {N:ℕ}(j:Fin N)(m q:ℕ):End N:=comm (part j m) (atSite j q)
def nested(N q r:ℕ):End N:=comm (comm (annihilator N (q+r)) (create N q)) (create N r)
def diff (q r n:ℕ):ℂ:=((n+(q+r)).descFactorial (q+r):ℂ)-((n+r).descFactorial (q+r):ℂ)-
 ((n+q).descFactorial (q+r):ℂ)+(n.descFactorial (q+r):ℂ)
lemma diag_comm {N:ℕ}(A:Fin N→End N)(k:ℕ)
 (far:∀i j:Fin N,i≠j→∀F:P N,A j (X i^k*F)=X i^k*A j F):
 comm (∑j,A j) (create N k)=∑j,comm (A j) (atSite j k):=by
 apply LinearMap.ext;intro F
 change (∑j,A j) (monomialTrace N k*F)-monomialTrace N k*(∑j,A j) F=_
 simp only [LinearMap.sum_apply,monomialTrace,sum_mul,map_sum,mul_sum]
 rw [sum_comm (f:=fun j i:Fin N=>(A i) (X j^k*F)),←sum_sub_distrib];apply sum_congr rfl;intro j _
 rw [←sum_sub_distrib,sum_eq_single j]
 · rfl
 · intro i _ ni;rw [far i j ni];ring
 · simp
lemma far_local {N:ℕ}(m q r:ℕ)(i j:Fin N)(e:i≠j)(F:P N):
 localOp j m q (X i^r*F)=X i^r*localOp j m q F:=by
 change part j m (X j^q*(X i^r*F))-X j^q*part j m (X i^r*F)=X i^r*(part j m (X j^q*F)-X j^q*part j m F)
 rw [mul_left_comm (X j^q),separate_coords e,separate_coords e];ring
lemma localizes(N q r:ℕ):nested N q r=∑j,comm (localOp j (q+r) q) (atSite j r):=by
 unfold nested annihilator;rw [diag_comm _ q (fun i j ne F=>separate_coords ne _ _ F)]
 exact diag_comm _ r (far_local (q+r) q r)
lemma mixed_diag {N:ℕ}(j:Fin N)(a b:ℕ)(s:Fin N→₀ℕ)(c:ℂ):
 X j^a*part j (a+b) (X j^b*monomial s c)=monomial s (c*(s j+b).descFactorial (a+b)):=by
 rw [←monomial_single_add,differentiate,←monomial_single_add]
 simp only [Finsupp.add_apply,Finsupp.single_eq_same,add_comm b (s j)]
 by_cases h:a≤s j
 · have idx:single j a+(single j b+s-single j (a+b))=s:=by
     ext l;by_cases eq:j=l
     · subst l;simp only [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same];omega
     · simp [Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_apply,eq]
   rw [idx]
 · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (show s j+b<a+b by omega)]
lemma one_particle {N:ℕ}(j:Fin N)(q r:ℕ)(s:Fin N→₀ℕ)(c:ℂ):
 comm (localOp j (q+r) q) (atSite j r) (monomial s c)=monomial s (c*diff q r (s j)):=by
 let f:=monomial s c
 change (part j (q+r) (X j^q*(X j^r*f))-X j^q*part j (q+r) (X j^r*f))-
  X j^r*(part j (q+r) (X j^q*f)-X j^q*part j (q+r) f)=_
 rw [mul_sub,←mul_assoc,←pow_add,mono_plus,mixed_diag,show q+r=r+q by omega] 
 rw [mixed_diag,←mul_assoc,←pow_add,mono_minus]
 simp only [←map_sub,←map_add,diff,add_comm r q];congr 1;ring
lemma on_monomial {N:ℕ}(q r:ℕ)(s:Fin N→₀ℕ)(c:ℂ):
 nested N q r (monomial s c)=C (∑j,diff q r (s j))*monomial s c:=by
 rw [localizes,LinearMap.sum_apply,map_sum,sum_mul]
 apply sum_congr rfl;intro j _;rw [one_particle,C_mul_monomial];congr 1;ring
theorem on_slater {N:ℕ}(u:Fin N→ℕ)(q r:ℕ):
 nested N q r (numerator u)=C (∑j,diff q r (u j))*numerator u:=by
 rw [monomials,map_sum,mul_sum];apply sum_congr rfl;intro p _;rw [on_monomial]
 simp only [powerExponent,Finsupp.indicator_apply,mem_univ,ite_true,dite_true]
 rw [Equiv.sum_comp p (fun n:Fin N=>diff q r (u n))]
end AdS5CFT4.Protected.ExtremeTrace.Fermion
#print axioms AdS5CFT4.Protected.ExtremeTrace.Fermion.on_slater
