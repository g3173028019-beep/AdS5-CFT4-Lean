import AdS5CFT4.Perturbative.TwistorFiveProjective
import Mathlib.LinearAlgebra.Lagrange
/-! # Finite six-node Lagrange cancellation on the actual degree-four wedge.
This is the analytic/algebraic cancellation needed after six-column
cofactor relations are put into a two-dimensional Gale basis. It is
not yet the proof that a general six-twistor cofactor matrix has that
basis. All odd quantities are genuine exterior products. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Twistor
open Finset Polynomial
def vandWeight (t:Fin 6→ℂ) (i:Fin 6):ℂ:=∏j∈univ.erase i,(t i-t j)
theorem lagrange_six_monomial (t:Fin 6→ℂ) (H:Function.Injective t) {k:ℕ} (K:k≤4):
    ∑i:Fin 6,(t i)^k/vandWeight t i=0:=by
  have D:(X^k:ℂ[X]).degree<(#(univ:Finset (Fin 6)): WithBot ℕ):=by
    simp [degree_X_pow]
    omega
  have E:=Lagrange.coeff_eq_sum (s:=univ) (v:=t) H.injOn D
  have F:(X^k:ℂ[X]).coeff 5=0:=by rw [coeff_X_pow];simp [show (5:ℕ)≠k by omega]
  simpa [vandWeight,F] using E.symm
section Odd
variable {V:Type*}[AddCommGroup V][Module ℂ V]
def wedgePoly (x:ℂ) (A B:Fin 4→V):ExteriorAlgebra ℂ V:=ExteriorAlgebra.ιMulti ℂ 4 (fun a=>x•A a+B a)
theorem wedgePoly_finite (x:ℂ) (A B:Fin 4→V):
    wedgePoly x A B=∑s:Finset (Fin 4),x^s.card•ExteriorAlgebra.ιMulti ℂ 4 (s.piecewise A B):=by
  unfold wedgePoly
  have E:(fun a=>x•A a+B a)=((fun a=>x•A a)+B):=rfl
  rw [E,(ExteriorAlgebra.ιMulti ℂ 4 (M:=V)).map_add_univ]
  apply sum_congr rfl
  intro s _
  have P:s.piecewise (fun a=>x•A a) B=(fun a=>(if a∈s then x else 1)•s.piecewise A B a):=by
    funext a
    by_cases H:a∈s <;>simp [Finset.piecewise,H]
  rw [P,(ExteriorAlgebra.ιMulti ℂ 4 (M:=V)).map_smul_univ,prod_ite_mem_eq,prod_const]
theorem actual_wedge_lagrange (t:Fin 6→ℂ) (H:Function.Injective t) (A B:Fin 4→V):
    ∑i:Fin 6,(vandWeight t i)⁻¹•wedgePoly (t i) A B=0:=by
  simp only [wedgePoly_finite,smul_sum,smul_smul]
  rw [sum_comm]
  apply sum_eq_zero
  intro s _
  rw [←sum_smul]
  have K:s.card≤4:=by exact le_trans (card_le_univ s) (by simp)
  have E:∑i:Fin 6,(vandWeight t i)⁻¹*(t i)^s.card=0:=by
    simpa [div_eq_mul_inv,mul_comm] using lagrange_six_monomial t H K
  rw [E,zero_smul]
end Odd
end AdS5CFT4.Perturbative.Twistor
#print axioms AdS5CFT4.Perturbative.Twistor.lagrange_six_monomial
#print axioms AdS5CFT4.Perturbative.Twistor.actual_wedge_lagrange
