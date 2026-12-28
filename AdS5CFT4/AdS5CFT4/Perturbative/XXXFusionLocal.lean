import AdS5CFT4.Perturbative.XXXFusionBasis

/-! At auxiliary rapidity difference +1 for R(u)=u I+P, the actual
two-layer local vertex preserves the embedded singlet. Its scalar
eigenvalue is v(v+2) on each physical site. Symmetric quotient vertex
is computed from the original contractions, with explicit spin-one
matrices (the mixed state is |01>+|10>). -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.Fusion
open Matrix
open scoped Matrix Kronecker

def qdet(v:ℂ):ℂ:=v*(v+2)
def fusedLocal(v:ℂ)(p q:Bool):Matrix Trip Trip ℂ:=
    symOut*localA (v+1) v p q*symIn

theorem local_singlet(v:ℂ)(p q:Bool):
    localA (v+1) v p q*antiIn=(if p=q then qdet v else 0) • antiIn:=by
  ext ⟨a,b⟩ j
  cases j;cases p <;>cases q <;>cases a <;>cases b <;>
    simp [localA,vertex,antiIn,qdet,Matrix.mul_apply,Matrix.smul_apply,Matrix.kronecker_apply,
      Fintype.sum_prod_type,Fintype.sum_bool] <;>ring

theorem local_cross_zero(v:ℂ)(p q:Bool):
    symOut*localA (v+1) v p q*antiIn=0:=by
  rw [Matrix.mul_assoc,local_singlet,Matrix.mul_smul,sym_anti_cross,smul_zero]

def localSpinOne(v:ℂ)(p q:Bool):Matrix Trip Trip ℂ:=
    (v+1) • if p=false then
      if q=false then !![v+2,0,0;0,v+1,0;0,0,v]
      else !![0,0,0;1,0,0;0,2,0]
    else if q=false then !![0,2,0;0,0,1;0,0,0]
      else !![v,0,0;0,v+1,0;0,0,v+2]

theorem actual_spin_one(v:ℂ)(p q:Bool):fusedLocal v p q=localSpinOne v p q:=by
  ext i j;fin_cases i <;>fin_cases j <;>cases p <;>cases q <;>
    simp [fusedLocal,localSpinOne,localA,vertex,symIn,symOut,Matrix.mul_apply,Matrix.smul_apply,
      Matrix.kronecker_apply,Fintype.sum_prod_type,Fintype.sum_bool] <;>ring

#print axioms local_singlet
#print axioms actual_spin_one
end AdS5CFT4.Perturbative.XXX.Fusion
