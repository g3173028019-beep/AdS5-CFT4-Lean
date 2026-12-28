import AdS5CFT4.Perturbative.SL2ABAState
import AdS5CFT4.Perturbative.SL2PhysicalDescendantGram
import Mathlib.Data.Nat.Choose.Sum
/-! # Genuine two-site finite-spin ABA vector in measured divided-jet Gram.
Extract literal polynomial coefficients and map to independent
singleton tensor occupation states normalized by factorials.
No scalar-product norm formula is used in the proof. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.ABA
open Complex Finset MvPolynomial
open AdS5CFT4.SUSY.Singleton

def expPair(n k:ℕ):Fin 2→₀ℕ:=Finsupp.single 0 k+Finsupp.single 1 (n-k)
def spinCoeff(n:ℕ)(k:Fin (n+1)):ℂ:=(betheVector n).coeff (expPair n k.val)
def measuredState(s t:Finset (Fin 4))(n:ℕ):DoubleFock:=
  degreeVec s t n (fun i=>spinCoeff n i/(i.val.factorial*(n-i.val).factorial:ℂ))

theorem expPair_injective(n:ℕ):Function.Injective (expPair n):=by
  intro k l H
  have E:=congrArg (fun d:Fin 2→₀ℕ=>d 0) H
  simpa [expPair,Finsupp.single_apply,show (0:Fin 2)≠1 by decide] using E

theorem primary_expansion(n:ℕ):primary n=
    ∑i:Fin (n+1),monomial (expPair n i.val) ((n.choose i.val:ℂ)*(-1:ℂ)^(n-i.val)):=by
  rw [primary,sub_eq_add_neg,add_pow,Fin.sum_univ_eq_sum_range (fun i:ℕ=>monomial (expPair n i) ((n.choose i:ℂ)*(-1:ℂ)^(n-i)))]
  refine sum_congr rfl fun i _=>?_
  calc
    _=C ((n.choose i:ℂ)*(-1:ℂ)^(n-i))*((X (0:Fin 2):P)^i*(X (1:Fin 2):P)^(n-i)):=by
      rw [show (-y)^(n-i)=(-1:P)^(n-i)*y^(n-i) by rw [←neg_one_mul y,mul_pow]]
      simp only [x,y,map_mul,map_pow,map_neg,map_one,map_natCast]
      ring
    _=_:=by
      rw [X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul_monomial,C_mul_monomial]
      simp [expPair]

theorem primary_coeff(n:ℕ)(i:Fin (n+1)):
    (primary n).coeff (expPair n i.val)=(n.choose i.val:ℂ)*(-1:ℂ)^(n-i.val):=by
  rw [primary_expansion,MvPolynomial.coeff_sum,sum_eq_single i]
  · simp [coeff_monomial]
  · intro j _ H
    have N:expPair n j.val≠expPair n i.val:=fun E=>H (Fin.ext (expPair_injective n E))
    simp [coeff_monomial,N,Ne.symm N]
  · simp

theorem actual_spinCoeff(n:ℕ)(i:Fin (n+1)):
    spinCoeff n i=amplitude n*((n.choose i.val:ℂ)*(-1:ℂ)^(n-i.val)):=by
  unfold spinCoeff
  rw [(actual_primary_pair n).1,MvPolynomial.coeff_smul,primary_coeff,smul_eq_mul]

theorem measured_complex_gram(s t:Finset (Fin 4))(n:ℕ):
    (doubleGram (measuredState s t n) (measuredState s t n)).re=
      ∑i:Fin (n+1),Complex.normSq (spinCoeff n i):=by
  unfold measuredState
  rw [degree_gram]
  refine sum_congr rfl fun i _=>?_
  rw [degree_weight,Complex.normSq_div,Complex.normSq_mul]
  simp only [Complex.normSq_natCast]
  have A:(i.val.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero i.val
  have B:((n-i.val).factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (n-i.val)
  field_simp [A,B] <;> ring

theorem aba_measured_gram(s t:Finset (Fin 4))(n:ℕ):
    (doubleGram (measuredState s t n) (measuredState s t n)).re=
      Complex.normSq (amplitude n)*((2*n).choose n:ℝ):=by
  rw [measured_complex_gram]
  simp_rw [actual_spinCoeff,Complex.normSq_mul,Complex.normSq_natCast,
    AdS5CFT4.SUSY.Singleton.signed_norm,mul_one,←mul_sum]
  congr 1
  exact_mod_cast (show (∑i:Fin (n+1),n.choose i.val*n.choose i.val)= (2*n).choose n by
    simp_rw [←pow_two]
    rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>(n.choose i)^2)]
    exact Nat.sum_range_choose_sq n)

theorem aba_norm_closed(s t:Finset (Fin 4))(n:ℕ):
    (doubleGram (measuredState s t n) (measuredState s t n)).re=
      (n.factorial:ℝ)^6/((2*n).factorial:ℝ):=by
  rw [aba_measured_gram]
  have H:Complex.normSq (amplitude n)=(n.factorial:ℝ)^8/((2*n).factorial:ℝ)^2:=by
    rw [amplitude_closed,Complex.normSq_div,Complex.normSq_mul,
      AdS5CFT4.SUSY.Singleton.signed_norm,one_mul,map_pow,Complex.normSq_natCast,Complex.normSq_natCast]
    ring
  rw [H]
  have D:((2*n).factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero (2*n)
  have E:((2*n).choose n:ℝ)*(n.factorial:ℝ)*(n.factorial:ℝ)=((2*n).factorial:ℝ):=by
    have H:=Nat.choose_mul_factorial_mul_factorial (show n≤2*n by omega)
    rw [show 2*n-n=n by omega] at H
    exact_mod_cast H
  have F:(n.factorial:ℝ)^8*((2*n).choose n:ℝ)=(n.factorial:ℝ)^6*((2*n).factorial:ℝ):=by
    linear_combination (n.factorial:ℝ)^6*E
  calc
    _=(n.factorial:ℝ)^8*((2*n).choose n:ℝ)/((2*n).factorial:ℝ)^2:=by ring
    _=_:=by rw [F];field_simp [D]

end AdS5CFT4.Perturbative.SL2.ABA
#print axioms AdS5CFT4.Perturbative.SL2.ABA.aba_norm_closed
