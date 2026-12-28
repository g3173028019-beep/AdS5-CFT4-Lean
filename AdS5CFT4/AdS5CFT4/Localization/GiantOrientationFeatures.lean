import AdS5CFT4.Localization.GiantOrientationGram
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Multinomial
/-! The exact coherent determinant kernel has a finite feature realization
by all homogeneous degree-N complex monomials in three angular sources.
The multinomial weights are strictly positive and retain the original
Gaussian determinant factor N!, not a rank count guessed from geometry. -/
noncomputable section
open Complex Finset
open scoped Classical ComplexConjugate
namespace AdS5CFT4.Localization.GiantOrientation
open AdS5CFT4.Protected WickReal.Frame
def occSet(N:ℕ):Finset (Fin 3→ℕ):=piAntidiag univ N
abbrev Occ(N:ℕ):=↥(occSet N)
abbrev Features(N:ℕ):=Occ N→ℂ
def weight{N:ℕ}(d:Occ N):ℝ:=Real.sqrt ((N.factorial:ℝ)*(Nat.multinomial univ d.val:ℝ))
lemma weight_pos{N:ℕ}(d:Occ N):0<weight d:=by
  unfold weight
  exact Real.sqrt_pos.2 (mul_pos (by exact_mod_cast Nat.factorial_pos N) (by exact_mod_cast Nat.multinomial_pos univ d.val))
lemma weight_sq{N:ℕ}(d:Occ N):(weight d:ℂ)^2=(N.factorial:ℂ)*(Nat.multinomial univ d.val:ℂ):=by
  rw [←Complex.ofReal_pow,weight,Real.sq_sqrt (by positivity)]
  push_cast;rfl
def feature(N:ℕ)(a:Mode):Features N:=fun d↦(weight d:ℂ)*∏i:Fin 3,a i^d.val i
def featureInner{N:ℕ}(f g:Features N):ℂ:=∑d:Occ N,conj (f d)*g d
lemma feature_pair{N:ℕ}(a b:Mode)(d:Occ N):
    conj (feature N a d)*feature N b d=(N.factorial:ℂ)*(Nat.multinomial univ d.val:ℂ)*
      ∏i:Fin 3,(conj (a i)*b i)^d.val i:=by
  unfold feature
  simp only [map_mul,map_prod,map_pow,Complex.conj_ofReal,mul_pow,Finset.prod_mul_distrib]
  rw [←weight_sq]
  ring
theorem exact_feature_Gram(N:ℕ)(a b:Mode):
    Gaussian.inner (coherent N a) (coherent N b)=featureInner (feature N a) (feature N b):=by
  rw [true_Gram,pairing,Finset.sum_pow_eq_sum_piAntidiag,featureInner]
  simp_rw [feature_pair]
  rw [Finset.mul_sum]
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro d hd
  ring
theorem finite_occupation_card(N:ℕ):Fintype.card (Occ N)=(N+2).choose 2:=by
  rw [Fintype.card_coe,occSet]
  have H:=Finset.card_finsuppAntidiag_nat_eq_choose (s:=(univ:Finset (Fin 3))) N
  rw [Finset.finsuppAntidiag,Finset.card_map,Finset.card_attach] at H
  simp only [Finset.card_univ,Fintype.card_fin] at H
  rw [H,show 3+N-1=N+2 by omega, ←Nat.choose_symm (by omega)]
  congr 1;omega
#print axioms exact_feature_Gram
#print axioms finite_occupation_card
end AdS5CFT4.Localization.GiantOrientation
