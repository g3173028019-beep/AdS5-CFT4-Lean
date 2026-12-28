import AdS5CFT4.Protected.TwoFormFreeFieldStrength
import AdS5CFT4.Protected.GauginoSUFree
import AdS5CFT4.Protected.AdjointGaussian
/-! Actual independent Gaussian two-species colour contraction for
the selected free operator Tr(F⁺ Z). A single field strength in each
word and a separate scalar make the spin-propagator transfer a
linear scalar factor; colour Wick is evaluated from the measured
polynomial, not guessed by substituting N²−1. This is a free seed,
not the completed interacting short multiplet descendant. -/
noncomputable section
namespace AdS5CFT4.Protected.TwoFormFree
open AdS5CFT4.Protected Gaussian AdS5CFT4.Gauge.Anomaly
open Finset MeasureTheory MvPolynomial Complex
open scoped Classical ComplexConjugate BigOperators
abbrev Label(d:ℕ):=Bool×Fin d
def exponent{d:ℕ}(c:Fin d):Label d→₀ℕ:=Finsupp.single (false,c) 1+Finsupp.single (true,c) 1
def seed(d:ℕ):MvPolynomial (Label d) ℂ:=∑c:Fin d,monomial (exponent c) 1
lemma eval_seed(d:ℕ)(X:Label d→ℂ):eval X (seed d)=∑c:Fin d,Gaussian.wave (exponent c) X:=by
 simp only [seed,map_sum,eval_monomial,one_mul,Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Gaussian.wave]
lemma exponent_injective{d:ℕ}:Function.Injective (@exponent d):=by
 intro c e H
 have E:=congrArg (fun f:Label d→₀ℕ=>f (false,c)) H
 by_contra N
 simp [exponent,Finsupp.single_apply,N,Ne.symm N] at E
lemma exponent_degree{d:ℕ}(c:Fin d)(f:Bool)(a:Fin d):exponent c (f,a)=if a=c then 1 else 0:=by
 cases f <;>by_cases H:a=c
 · subst a;simp [exponent]
 · simp [exponent,Finsupp.single_apply,H,Ne.symm H]
 · subst a;simp [exponent]
 · simp [exponent,Finsupp.single_apply,H,Ne.symm H]
lemma multiplicity_word{d:ℕ}(c:Fin d):Gaussian.multiplicity (exponent c)=1:=by
 unfold Gaussian.multiplicity
 rw [Fintype.prod_prod_type]
 simp only [exponent_degree]
 have A(a:Fin d):(if a=c then 1 else 0:ℕ).factorial=1:=by split_ifs <;>rfl
 simp [A]
lemma word_moment{d:ℕ}(c e:Fin d):
 (∫ X,conj (Gaussian.wave (exponent c) X)*Gaussian.wave (exponent e) X ∂Gaussian.ensemble (Label d))=if c=e then 1 else 0:=by
 rw [Gaussian.wave_moment,multiplicity_word]
 by_cases H:c=e
 · subst e;simp
 · have E:exponent c≠exponent e:=fun N=>H (exponent_injective N)
   simp [E,H]
theorem actual_colour_gram(d:ℕ):Gaussian.inner (seed d) (seed d)=(d:ℂ):=by
 unfold Gaussian.inner
 simp_rw [eval_seed,map_sum,Finset.sum_mul,Finset.mul_sum]
 rw [integral_finsetSum _ (fun u _=>integrable_finsetSum _ (fun v _=>Gaussian.integrable_wave (exponent u) (exponent v)))]
 simp_rw [integral_finsetSum _ (fun v _=>Gaussian.integrable_wave _ (exponent v)),word_moment]
 simp
def transferred(d:ℕ)(fieldStrength scalar:ℂ):MvPolynomial (Label d) ℂ:=MvPolynomial.C (fieldStrength*scalar)*seed d
/-- Original free transfer of the two independent actual species
with their separated physical covariances (which need not be positive
in a fixed Euclidean component). -/
theorem actual_transferred_gram(d:ℕ)(fieldStrength scalar:ℂ):
 Gaussian.inner (seed d) (transferred d fieldStrength scalar)=(d:ℂ)*fieldStrength*scalar:=by
 unfold transferred Gaussian.inner
 simp only [map_mul,eval_C]
 have E(X:Label d→ℂ):conj (eval X (seed d))*(fieldStrength*scalar*eval X (seed d))=
   (fieldStrength*scalar)*(conj (eval X (seed d))*eval X (seed d)):=by ring
 simp_rw [E]
 rw [integral_const_mul]
 change (fieldStrength*scalar)*Gaussian.inner (seed d) (seed d)=_
 rw [actual_colour_gram];ring
def freeScalar(t:ℝ):ℝ:=1/(4*Real.pi^2*t^2)
def freeFieldSeed(N:ℕ)(t ε η:ℝ):ℂ:=Gaussian.inner (seed (adjointDim N))
 (transferred (adjointDim N) (chiralFF t ε η:ℂ) (freeScalar t:ℂ))
theorem finite_SU_seed(N:ℕ)(hN:0<N)(t ε η:ℝ)(ht:t≠0):
 freeFieldSeed N t ε η=(((N:ℂ)^2-1)*((ε:ℂ)*(η:ℂ)-1))/(16*(Real.pi:ℂ)^4*(t:ℂ)^6):=by
 rw [freeFieldSeed,actual_transferred_gram,AdS5CFT4.Protected.Gaugino.adjoint_color_cast N hN,actual_chiral_FF t ε η ht,freeScalar]
 push_cast;ring
lemma selected_opposite_SU(N:ℕ)(hN:0<N)(t:ℝ)(ht:t≠0):
 freeFieldSeed N t 1 (-1)= -((N:ℂ)^2-1)/(8*(Real.pi:ℂ)^4*(t:ℂ)^6):=by
 rw [finite_SU_seed N hN t 1 (-1) ht]
 push_cast;ring
end AdS5CFT4.Protected.TwoFormFree
#print axioms AdS5CFT4.Protected.TwoFormFree.actual_colour_gram
#print axioms AdS5CFT4.Protected.TwoFormFree.finite_SU_seed
