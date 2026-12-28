import AdS5CFT4.Localization.SphereBridgePairWick
import AdS5CFT4.Protected.NormalHermiteMeasure
/-! # Actual correlated finite-colour Gaussian Wick Gram
Every independent real Hermitian coordinate propagates by the
same genuine two-time OU pair. This yields the exact weighted
all-polynomial Hermite Gram at any finite colour count. Reuse
the already measured Wick basis, but do not confuse this with
an un-normal-ordered matrix polynomial or compact 2d YM.
-/
noncomputable section
open Complex MeasureTheory Finset MvPolynomial
open scoped ComplexConjugate Classical
namespace AdS5CFT4.Localization.SphereBridge
open AdS5CFT4.Protected
open SphereGaussianPair (P μ)
variable {ι:Type*}[Fintype ι]
abbrev Ensemble(ι:Type*)[Fintype ι]:Measure (ι→P):=Measure.pi (fun _:ι↦μ)
def leftSource(z:ι→P):ι→ℝ:=fun i↦(z i).1
def rightSource(rho c:ℝ)(z:ι→P):ι→ℝ:=fun i↦rho*(z i).1+c*(z i).2
def pairH(m n:ℕ)(rho c:ℝ)(z:P):ℂ:=
    conj (WickReal.h m z.1)*WickReal.h n (rho*z.1+c*z.2)
theorem pairH_read(m n:ℕ)(rho c:ℝ)(z:P):
    pairH m n rho c z=((h m z.1*h n (rho*z.1+c*z.2):ℝ):ℂ):=by
  simp [pairH,WickReal.h,h,Complex.conj_ofReal,Complex.ofReal_mul]
theorem pairH_i(m n:ℕ)(rho c:ℝ):Integrable (pairH m n rho c) μ:=by
  have I:Integrable (fun z:P↦h m z.1*h n (rho*z.1+c*z.2)) μ:=
    shifted_poly_i (hermiteR m) (hermiteR n) rho c
  exact I.ofReal.congr (Filter.Eventually.of_forall (fun z↦(pairH_read m n rho c z).symm))
theorem pairH_integral(m n:ℕ)(rho c:ℝ)(S:rho^2+c^2=1):
    (∫z:P,pairH m n rho c z ∂μ)=if m=n then ((rho:ℂ)^n)*(n.factorial:ℂ) else 0:=by
  simp_rw [pairH_read]
  rw [integral_complex_ofReal,hermite_pair_read m n rho c S]
  split_ifs <;>push_cast <;>ring
theorem chaos_pair_factor(d e:ι→₀ℕ)(rho c:ℝ)(z:ι→P):
    conj (WickReal.chaos d (leftSource z))*WickReal.chaos e (rightSource rho c z)=
      ∏i,pairH (d i) (e i) rho c (z i):=by
  simp only [WickReal.chaos,map_prod,←prod_mul_distrib]
  rfl
theorem chaos_pair_i(d e:ι→₀ℕ)(rho c:ℝ):
    Integrable (fun z:ι→P↦conj (WickReal.chaos d (leftSource z))*WickReal.chaos e (rightSource rho c z)) (Ensemble ι):=by
  simp_rw [chaos_pair_factor]
  exact Integrable.fintype_prod_dep (fun i↦pairH_i (d i) (e i) rho c)
def degree(d:ι→₀ℕ):ℕ:=∑i,d i
theorem actual_chaos_gram(d e:ι→₀ℕ)(rho c:ℝ)(S:rho^2+c^2=1):
    (∫z:ι→P,conj (WickReal.chaos d (leftSource z))*WickReal.chaos e (rightSource rho c z) ∂Ensemble ι)=
      if d=e then (rho:ℂ)^(degree d)*(Gaussian.multiplicity d:ℂ) else 0:=by
  classical
  simp_rw [chaos_pair_factor]
  rw [integral_fintype_prod_eq_prod]
  simp_rw [pairH_integral _ _ rho c S]
  by_cases H:d=e
  · subst e
    simp [degree,Gaussian.multiplicity,prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  · obtain ⟨i,I⟩:∃i,d i≠e i:=by by_contra! H';exact H (Finsupp.ext H')
    rw [if_neg H]
    exact prod_eq_zero (mem_univ i) (if_neg I)
def polyPairTerm(P Q:MvPolynomial ι ℂ)(d e:ι→₀ℕ)(rho c:ℝ)(z:ι→SphereGaussianPair.P):ℂ:=
    (conj (P.coeff d)*Q.coeff e)*
      (conj (WickReal.chaos d (leftSource z))*WickReal.chaos e (rightSource rho c z))
theorem expand_pair(P Q:MvPolynomial ι ℂ)(rho c:ℝ)(z:ι→SphereGaussianPair.P):
    conj (WickReal.wick P (leftSource z))*WickReal.wick Q (rightSource rho c z)=
      ∑d∈P.support,∑e∈Q.support,polyPairTerm P Q d e rho c z:=by
  rw [WickReal.wick,WickReal.wick,map_sum,Finset.sum_mul]
  simp_rw [Finset.mul_sum,map_mul]
  exact sum_congr rfl (fun _ _↦sum_congr rfl (fun _ _↦by unfold polyPairTerm;ring))
theorem term_i(P Q:MvPolynomial ι ℂ)(d e:ι→₀ℕ)(rho c:ℝ):
    Integrable (polyPairTerm P Q d e rho c) (Ensemble ι):=
  (chaos_pair_i d e rho c).const_mul _
theorem actual_wick_gram(P Q:MvPolynomial ι ℂ)(rho c:ℝ)(S:rho^2+c^2=1):
    (∫z,conj (WickReal.wick P (leftSource z))*WickReal.wick Q (rightSource rho c z) ∂Ensemble ι)=
      ∑d∈P.support,conj (P.coeff d)*Q.coeff d*((rho:ℂ)^(degree d)*(Gaussian.multiplicity d:ℂ)):=by
  classical
  simp_rw [expand_pair]
  rw [integral_finsetSum _ (fun d _↦integrable_finsetSum _ (fun e _↦term_i P Q d e rho c))]
  simp_rw [integral_finsetSum _ (fun e _↦term_i P Q _ e rho c),polyPairTerm,integral_const_mul,actual_chaos_gram _ _ rho c S]
  apply sum_congr rfl
  intro d D
  rw [sum_eq_single d]
  · simp
  · intro e E H;simp [Ne.symm H]
  · intro H;simp [notMem_support_iff.mp H]
#print axioms actual_chaos_gram
#print axioms actual_wick_gram
end AdS5CFT4.Localization.SphereBridge
