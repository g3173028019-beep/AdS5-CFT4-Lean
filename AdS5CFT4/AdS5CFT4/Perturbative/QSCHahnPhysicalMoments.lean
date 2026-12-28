import AdS5CFT4.Perturbative.QSCHahnMomentCoeffs

/-! Exact first two even power sums of all measured
real leading twist-two QSC/SL(2) roots at each spin.
The fourth sum contains adjacent Jacobi-coefficient
products, not just independent local square terms. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Polynomial Finset
open scoped BigOperators

def moment(n k:ℕ):ℝ:=∑i:Fin n,(rootOrder n i:ℝ)^k

theorem actual_pSum_cast(n k:ℕ):pSum (univ:Finset (Fin n)) (actualRoot n) k=(moment n k:ℂ):=by
  simp [pSum,moment,actualRoot]

theorem physical_newton(n:ℕ):
    (moment n 1:ℂ)=0 ∧
    (moment n 2:ℂ)=2*(betaPrefix n:ℂ) ∧
    (moment n 4:ℂ)=2*(betaPrefix n:ℂ)^2-4*(flipHahn n).coeff 4:=by
  have H:=actual_newton_first4 (univ:Finset (Fin n)) (actualRoot n)
  dsimp only at H
  rw [←flip_actual_product n] at H
  simp only [actual_pSum_cast,flip_coeff1,flip_coeff2,flip_coeff3,zero_mul,zero_add,add_zero,zero_sub] at H
  rcases H with ⟨A,B,_,E⟩
  refine ⟨A,?_,?_⟩
  · linear_combination B
  · rw [show (moment n 2:ℂ)=2*(betaPrefix n:ℂ) by linear_combination B] at E
    linear_combination E

theorem physical_second(n:ℕ):moment n 2=2*betaPrefix n:=by
  exact_mod_cast (physical_newton n).2.1

theorem physical_fourth_rec(n:ℕ):
    moment (n+3) 4=moment (n+2) 4+2*jacBeta (n+1)^2+4*jacBeta n*jacBeta (n+1):=by
  have A:(moment (n+3) 4:ℂ)=(moment (n+2) 4:ℂ)+2*(jacBeta (n+1):ℂ)^2+
      4*(jacBeta n:ℂ)*(jacBeta (n+1):ℂ):=by
    rw [(physical_newton (n+3)).2.2,(physical_newton (n+2)).2.2]
    have K:=flip_coeff_step (n+1) 2
    change (flipHahn (n+3)).coeff 4=(flipHahn (n+2)).coeff 4-
      (jacBeta (n+1):ℂ)*(flipHahn (n+1)).coeff 2 at K
    rw [K,flip_coeff2,betaPrefix_step (n+1),Complex.ofReal_add,betaPrefix_step n,Complex.ofReal_add]
    ring
  exact_mod_cast A

theorem physical_fourth_base:moment 2 4=2*jacBeta 0^2:=by
  have A: (moment 2 4:ℂ)=2*(jacBeta 0:ℂ)^2:=by
    rw [(physical_newton 2).2.2]
    have K:=flip_coeff_step 0 2
    change (flipHahn 2).coeff 4=(flipHahn 1).coeff 4-(jacBeta 0:ℂ)*(flipHahn 0).coeff 2 at K
    rw [K]
    norm_num [betaPrefix,flipHahn,Polynomial.coeff_one,Finset.sum_range_succ]
  exact_mod_cast A

theorem physical_fourth(n:ℕ):
    moment (n+2) 4=2*(∑j∈range (n+1),jacBeta j^2)+
      4*(∑j∈range n,jacBeta j*jacBeta (j+1)):=by
  induction n with
  | zero=>simp [physical_fourth_base,Finset.sum_range_succ]
  | succ n ih=>
    rw [show n+1+2=n+3 by omega,physical_fourth_rec,ih]
    have S:(∑ j∈range (n+1+1),jacBeta j^2)=(∑ j∈range (n+1),jacBeta j^2)+jacBeta (n+1)^2:=sum_range_succ _ _
    have T:(∑ j∈range (n+1),jacBeta j*jacBeta (j+1))=
      (∑ j∈range n,jacBeta j*jacBeta (j+1))+jacBeta n*jacBeta (n+1):=sum_range_succ _ _
    rw [S,T]
    ring

#print axioms physical_second
#print axioms physical_fourth
end AdS5CFT4.Perturbative.QSC.Hahn
