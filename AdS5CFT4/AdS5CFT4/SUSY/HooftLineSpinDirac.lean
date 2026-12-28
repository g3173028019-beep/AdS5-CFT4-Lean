import AdS5CFT4.SUSY.HooftLineSpinFrame
/-! The polar-frame two-dimensional Euclidean Dirac operator:
Ω_φ=−(1−2u) σ₁σ₂/2, and the physical north connection
D_φ=∂_φ−i p u; no ad hoc spin potential. We use anti-Hermitian
slash D, so the real squared mass operator is −slash D². -/
noncomputable section
open Matrix Complex
namespace AdS5CFT4.SUSY.HooftLine
def polX:Matrix (Fin 2) (Fin 2) ℂ:=!![0,1;1,0]
def polY:Matrix (Fin 2) (Fin 2) ℂ:=!![0,-I;I,0]
def polarSpin(u:ℝ):Matrix (Fin 2) (Fin 2) ℂ:=
 (((omega12 u 1:ℝ):ℂ)/2) • (polX*polY)
def spinDiracJet(p:ℤ)(u:ℝ)(f fu fφ:Fin 2→ℂ):Fin 2→ℂ:=
 (spinA u:ℂ) • (polX*ᵥfu)+(1/(2*(spinA u:ℂ))) •
 (polY*ᵥ(fφ-(I*(north p u:ℂ)) • f+polarSpin u*ᵥf))
theorem physical_pauli:
 polX*polX=1 ∧ polY*polY=1 ∧ polX*polY+polY*polX=0:=by
 constructor
 · ext i j;fin_cases i <;>fin_cases j <;>simp [polX,Matrix.mul_apply,Fin.sum_univ_two]
 constructor
 · ext i j;fin_cases i <;>fin_cases j <;>simp [polY,Matrix.mul_apply,Fin.sum_univ_two,I_mul_I]
 · ext i j;fin_cases i <;>fin_cases j <;>simp [polX,polY,Matrix.mul_apply,Fin.sum_univ_two]
theorem actual_spin_derivative_row {u:ℝ}(h:0<u)(k:u<1)(p:ℤ)(m:ℝ)
 (f fu:Fin 2→ℂ):
 spinDiracJet p u f fu ((I*(m:ℂ)) • f)=
 ![(spinA u:ℂ)*fu 1+((spinB u:ℂ)+(spinC p m u:ℂ))*f 1,
   (spinA u:ℂ)*fu 0+((spinB u:ℂ)-(spinC p m u:ℂ))*f 0]:=by
 have A:(spinA u:ℂ)≠0:=by exact_mod_cast (spinA_pos h k).ne'
 funext i
 fin_cases i <;>
 simp [spinDiracJet,polX,polY,polarSpin,omega12,north,spinB,spinC,
  Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply]
 all_goals (push_cast;field_simp [A];ring_nf;simp [I_mul_I];ring)
#print axioms physical_pauli
#print axioms actual_spin_derivative_row
end AdS5CFT4.SUSY.HooftLine
