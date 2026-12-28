import AdS5CFT4.Localization.SymmetricOccupationShift
import AdS5CFT4.Localization.SymmetricCharacter
import AdS5CFT4.Localization.MassLinear
/-! All-charge genuine measured U(N) Gaussian symmetric Wilson
character via the true marked occupation formula. Every exponential
inclusion-exclusion term is integrable under the actual Weyl measure. -/
noncomputable section
open Real MeasureTheory Finset
namespace AdS5CFT4.Localization.SymmetricOccupationFactorial
open SymmetricCharacter
def shiftedProduct{N:ℕ}(r:Fin N→ℕ)(t:ℝ)(a:cartan N):ℝ:=
  ∏i,(exp (t*a i)-1)^(r i)
def incWeight{N:ℕ}(r:Fin N→ℕ)(j:(i:Fin N)→Fin (r i+1)):ℝ:=
  ∏i,((r i).choose (j i).val:ℝ)*(-1:ℝ)^(r i-(j i).val)
def incSource{N:ℕ}(r:Fin N→ℕ)(t:ℝ)(j:(i:Fin N)→Fin (r i+1)):cartan N:=
  fun i↦(j i).val*t

theorem exp_pow_shift(n:ℕ)(u:ℝ):
    (exp u-1)^n=∑j:Fin (n+1),(n.choose j.val:ℝ)*(-1:ℝ)^(n-j.val)*exp (j.val*u):=by
  rw [sub_eq_add_neg,add_pow,Fin.sum_univ_eq_sum_range (fun j:ℕ↦(n.choose j:ℝ)*(-1:ℝ)^(n-j)*exp (j*u))]
  apply sum_congr rfl;intro j _
  rw [←Real.exp_nat_mul]
  ring

theorem actual_inclusion{N:ℕ}(r:Fin N→ℕ)(t:ℝ)(a:cartan N):
    shiftedProduct r t a=∑j:(i:Fin N)→Fin (r i+1),
      incWeight r j*exp (MassLinear.lin (incSource r t j) a):=by
  unfold shiftedProduct
  simp_rw [exp_pow_shift]
  rw [Fintype.prod_sum]
  apply sum_congr rfl;intro j _
  unfold incWeight incSource MassLinear.lin
  rw [Real.exp_sum,←prod_mul_distrib]
  apply prod_congr rfl;intro i _
  ring

theorem shifted_integrable {N:ℕ}(r:Fin N→ℕ)(t:ℝ):
    Integrable (shiftedProduct r t) (weylMeasure N):=by
  have H:Integrable (fun a:cartan N↦∑j:(i:Fin N)→Fin (r i+1),incWeight r j*exp (MassLinear.lin (incSource r t j) a)) (weylMeasure N):=
    integrable_finsetSum univ (fun j _↦(MassLinear.finite_exp (incSource r t j)).const_mul _)
  exact H.congr (Filter.Eventually.of_forall (fun a↦(actual_inclusion r t a).symm))

theorem exp_source_measure {N:ℕ}(s:cartan N):
    (∫a:cartan N,exp (MassLinear.lin s a) ∂weylMeasure N)=sourceIntegral s:=by
  rw [integral_weylMeasure]
  unfold sourceIntegral sourceWeight MassLinear.lin
  simp_rw [Real.exp_sum]

theorem true_shift_measure {N:ℕ}(r:Fin N→ℕ)(t:ℝ):
    (∫a:cartan N,shiftedProduct r t a ∂weylMeasure N)=
      ∑j:(i:Fin N)→Fin (r i+1),incWeight r j*sourceIntegral (incSource r t j):=by
  simp_rw [actual_inclusion]
  rw [integral_finsetSum _ (fun j _↦(MassLinear.finite_exp (incSource r t j)).const_mul _)]
  simp_rw [integral_const_mul,exp_source_measure]

theorem exact_measured_character (N k:ℕ)(t:ℝ):
    charU N k t=
      (∑r:Fin N→Fin (k+1),(coefficient k (fun i↦(r i).val):ℝ)*
        (∫a:cartan N,shiftedProduct (fun i↦(r i).val) t a ∂weylMeasure N))/partition N:=by
  unfold charU
  simp_rw [←exp_source_measure]
  rw [←integral_finsetSum _ (fun p _↦MassLinear.finite_exp (occupation p t))]
  congr 1
  have E:∀a:cartan N,(∑p:Sym (Fin N) k,exp (MassLinear.lin (occupation p t) a))=
    ∑p:Sym (Fin N) k,∏i,(1+(exp (t*a i)-1))^(p.val.count i):=by
    intro a
    apply sum_congr rfl;intro p _
    unfold MassLinear.lin occupation
    rw [Real.exp_sum]
    apply prod_congr rfl;intro i _
    rw [show 1+(exp (t*a i)-1)=exp (t*a i) by ring,←Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [E,complete_shift]
  rw [integral_finsetSum _ (fun r _↦(shifted_integrable (fun i↦(r i).val) t).const_mul _)]
  simp_rw [integral_const_mul]
  rfl
#print axioms true_shift_measure
#print axioms exact_measured_character
end AdS5CFT4.Localization.SymmetricOccupationFactorial
