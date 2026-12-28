import AdS5CFT4.Localization.OrientifoldCartanSymmetric
/-! # Actual graded basis and the Pfaffian relation
All basis monomials in the independent B/C generators have
degree ∑2i e_i. The D second sector multiplies these by the
actual degree n Pfaffian, with Pf²=e_n(x²). This supplies the
precise charge grading for the invariant-ring Hilbert series.
-/
noncomputable section
open MvPolynomial Finset
namespace AdS5CFT4.Localization.OrientifoldCartan

theorem pf_product(n:ℕ):pf n=∏i:Fin n,(X i:P n):=by
  rw [pf,monic_monomial_eq,Finsupp.prod_fintype _ _ (fun _↦pow_zero _)]
  simp
theorem pf_square(n:ℕ):(pf n)^2=squareMap n (esymm (Fin n) ℂ n):=by
  have H:powersetCard n (univ:Finset (Fin n))={univ}:=by
    simpa using powersetCard_self (univ:Finset (Fin n))
  rw [esymm,H,sum_singleton,←pf_product,pf,monomial_pow,square_monomial]
  simp
theorem generator_degree(n k:ℕ):
    (squareMap n (esymm (Fin n) ℂ k)).IsHomogeneous (2*k):=by
  rw [esymm,map_sum]
  apply IsHomogeneous.sum
  intro s S
  rw [map_prod]
  have E:=IsHomogeneous.prod s (fun i:Fin n↦squareMap n (X i)) (fun _↦(2:ℕ))
    (fun i _↦by simpa [squareMap] using (isHomogeneous_X ℂ i).pow 2)
  have H:s.card=k:=(mem_powersetCard.mp S).2
  simpa [H,Nat.mul_comm] using E

def weight{n:ℕ}(d:Exp n):ℕ:=∑i:Fin n,2*(i.val+1)*d i
def basisState{n:ℕ}(b:Fin 2)(d:Exp n):P n:=sector b (symGen n (monomial d 1))
theorem basisState_degree{n:ℕ}(b:Fin 2)(d:Exp n):
    (basisState b d).IsHomogeneous (weight d+b.val*n):=by
  have H:(monomial (b.val • ones n) 1:P n).IsHomogeneous (b.val*n):=by
    apply isHomogeneous_monomial
    rw [Finsupp.degree_eq_sum]
    simp
    ring
  have J:(squareMap n (symGen n (monomial d 1))).IsHomogeneous (weight d):=by
    simp only [symGen,aeval_monomial,algebraMap_eq,map_mul,map_one,one_mul,map_finsuppProd]
    rw [Finsupp.prod_fintype _ _ (fun _↦by simp)]
    unfold weight
    exact IsHomogeneous.prod univ _ _ (fun i _↦by
      simpa only [map_pow] using (generator_degree n (i.val+1)).pow (d i))
  unfold basisState sector
  rw [Nat.add_comm]
  exact H.mul J
theorem basisState_nonzero{n:ℕ}(b:Fin 2)(d:Exp n):basisState b d≠0:=by
  intro H
  unfold basisState at H
  have Z:sector b (0:P n)=0:=by simp [sector]
  have J:=sector_injective b (H.trans Z.symm)
  have Z0:symGen n (0:P n)=0:=map_zero _
  have A:=genInjective n (J.trans Z0.symm)
  have Q:=congrArg (cf d) A
  simp [cf,MvPolynomial.coeff_monomial] at Q
#print axioms pf_square
#print axioms basisState_degree
#print axioms basisState_nonzero
end AdS5CFT4.Localization.OrientifoldCartan
