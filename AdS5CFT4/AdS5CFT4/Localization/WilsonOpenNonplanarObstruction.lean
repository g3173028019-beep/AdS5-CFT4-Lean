import AdS5CFT4.Localization.WilsonOpenImpurityFour
import AdS5CFT4.Localization.WilsonOpenChain
/-! The planar nearest-neighbor one-impurity Hamiltonian alone
fails adjointness on the *actual finite-N* free U(N) Gram already
at length four. This is a restricted tree Gram obstruction to
extrapolating the planar operator, not an interacting D2 mixing
matrix or proof of which additional states are required. -/
noncomputable section
open Matrix Finset MeasureTheory
namespace AdS5CFT4.Localization.WilsonOpenPath
open WilsonOpen AdS5CFT4.Protected Gaussian

def basis4(r:Fin 4)(i:Fin 4):ℝ:=if i=r then 1 else 0
def finitePair(N:ℕ)(v u:Fin 4→ℝ):ℂ:=
  ∑i,∑j,(v i:ℂ)*gram4 N i j*(u j:ℂ)

theorem true_pair(N:ℕ)(v u:Fin 4→ℝ):
    finitePair N v u=∑i:Fin 4,∑j:Fin 4,(v i:ℂ)*
      (∫z,markGram (N:=N) i j z ∂ensemble (Bool×(Fin N×Fin N)))*(u j:ℂ):=by
  simp_rw [measured_gram4,finitePair]

lemma column0(i:Fin 4):ham (basis4 0) i=![1,-1,0,0] i:=by
  fin_cases i <;> norm_num [ham,edge,basis4,Fin.sum_univ_three,Equiv.swap_apply_def]
lemma column1(i:Fin 4):ham (basis4 1) i=![-1,2,-1,0] i:=by
  fin_cases i <;> norm_num [ham,edge,basis4,Fin.sum_univ_three,Equiv.swap_apply_def]

theorem actual_asymmetry(N:ℕ):
    finitePair N (ham (basis4 0)) (basis4 1)-
      finitePair N (basis4 0) (ham (basis4 1))=
      3*(N:ℂ)*((N:ℂ)^2-1):=by
  simp only [finitePair,column0,column1,Fin.sum_univ_four]
  norm_num [basis4,gram4,C3,C1]
  ring

theorem not_symmetric_at_finite_rank(N:ℕ)(P:1<N):
    finitePair N (ham (basis4 0)) (basis4 1)≠
      finitePair N (basis4 0) (ham (basis4 1)):=by
  intro E
  have H:=actual_asymmetry N
  rw [E,sub_self] at H
  have Q:0<(3:ℝ)*(N:ℝ)*((N:ℝ)^2-1):=by
    have A:1<(N:ℝ):=by exact_mod_cast P
    have B:(0:ℝ)<N:=by linarith
    have C:0<(N:ℝ)^2-1:=by nlinarith
    exact mul_pos (mul_pos (by norm_num) B) C
  have Z:(3*(N:ℝ)*((N:ℝ)^2-1))=0:=by exact_mod_cast H.symm
  exact Q.ne' Z

#print axioms actual_asymmetry
#print axioms not_symmetric_at_finite_rank
end AdS5CFT4.Localization.WilsonOpenPath
