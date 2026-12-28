import AdS5CFT4.SUSY.TensorTorusSpinorClifford
import Mathlib.Tactic.Abel
/-! Polarize the measured six-dimensional Clifford square
on actual additive real momenta to obtain the full
anticommutator, not just the on-shell eigenvalue. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.TensorSpin

def add6(p q:Momentum6):Momentum6:=
 ⟨⟨p.p.E+q.p.E,p.p.x+q.p.x,p.p.y+q.p.y,p.p.z+q.p.z⟩,p.u+q.u,p.v+q.v⟩
def dot6(p q:Momentum6):ℝ:=
 -p.p.E*q.p.E+p.p.x*q.p.x+p.p.y*q.p.y+p.p.z*q.p.z+p.u*q.u+p.v*q.v
theorem actual_norm_polar(p q:Momentum6):
 sq6 (add6 p q)=sq6 p+sq6 q+2*dot6 p q:=by
 simp [sq6,add6,dot6,FourMomentum.square];ring
theorem actual_z_add(p q:Momentum6):z6 (add6 p q)=z6 p+z6 q:=by
 ext i j
 fin_cases i <;>fin_cases j <;>simp [add6,z6,skew,eta,etaBar,pauli] <;>ring
lemma dual_add(A B:M4):dual (A+B)=dual A+dual B:=by
 ext i j;fin_cases i <;>fin_cases j <;>simp [dual,skew] <;>ring
theorem actual_gamma_add(p q:Momentum6):gamma6 (add6 p q)=gamma6 p+gamma6 q:=by
 unfold gamma6
 rw [actual_z_add,dual_add]
 ext i j
 cases i <;>cases j <;>simp [Matrix.fromBlocks,add_comm]
theorem actual_gamma_anticommutator(p q:Momentum6):
 gamma6 p*gamma6 q+gamma6 q*gamma6 p=((2*dot6 p q:ℝ):ℂ) • (1:M8):=by
 calc
  _ = (gamma6 p+gamma6 q)*(gamma6 p+gamma6 q)-gamma6 p*gamma6 p-gamma6 q*gamma6 q:=by
   simp only [add_mul,mul_add];abel
  _ = _ := by
   rw [←actual_gamma_add,actual_gamma_square,actual_gamma_square,actual_gamma_square,actual_norm_polar]
   push_cast
   simp only [add_smul];abel
#print axioms actual_z_add
#print axioms actual_gamma_anticommutator
end AdS5CFT4.SUSY.TensorSpin
