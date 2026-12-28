import AdS5CFT4.Perturbative.TransferRTT

/-! First auxiliary fusion for the actual rational XXX R matrix.
Explicit (unnormalized) symmetric spin-one and antisymmetric
singlet coordinate embeddings are inverse to their dual projections.
All four physical auxiliary coordinates are resolved: no assumed
abstract representation decomposition. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.Fusion
open Matrix BigOperators
open scoped Matrix Kronecker

abbrev D:=Bool×Bool
abbrev Trip:=Fin 3
abbrev SIn:=Matrix D Trip ℂ
abbrev SOut:=Matrix Trip D ℂ
abbrev AIn:=Matrix D Unit ℂ
abbrev AOut:=Matrix Unit D ℂ

def symIn:SIn:=fun a j=>
    if a.1=false ∧ a.2=false then if j=0 then 1 else 0
    else if a.1=true ∧ a.2=true then if j=2 then 1 else 0
    else if j=1 then 1 else 0
def symOut:SOut:=fun j a=>
    if a.1=false ∧ a.2=false then if j=0 then 1 else 0
    else if a.1=true ∧ a.2=true then if j=2 then 1 else 0
    else if j=1 then 1/2 else 0
def antiIn:AIn:=fun a _=>
    if a.1=false ∧ a.2=true then 1
    else if a.1=true ∧ a.2=false then -1 else 0
def antiOut:AOut:=fun _ a=>
    if a.1=false ∧ a.2=true then 1/2
    else if a.1=true ∧ a.2=false then -1/2 else 0

theorem sym_inverse:symOut*symIn=1:=by
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [symOut,symIn,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,Fintype.sum_bool]

theorem anti_inverse:antiOut*antiIn=1:=by
  ext i j;cases i;cases j
  norm_num [antiOut,antiIn,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,Fintype.sum_bool]

theorem sym_anti_cross:symOut*antiIn=0:=by
  ext i j;fin_cases i <;>cases j <;>
    norm_num [symOut,antiIn,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool]

theorem anti_sym_cross:antiOut*symIn=0:=by
  ext i j;cases i;fin_cases j <;>
    norm_num [antiOut,symIn,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_bool]

theorem actual_resolution:symIn*symOut+antiIn*antiOut=1:=by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;>cases b <;>cases c <;>cases d <;>
    norm_num [symIn,symOut,antiIn,antiOut,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_three]

theorem sym_R_projector:auxR (1:ℂ)=2 • (symIn*symOut):=by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;>cases b <;>cases c <;>cases d <;>
    norm_num [auxR,vertex,symIn,symOut,Matrix.mul_apply,Fin.sum_univ_three,Matrix.smul_apply,nsmul_eq_mul]

theorem anti_R_projector:auxR (-1:ℂ)=(-2:ℂ) • (antiIn*antiOut):=by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;>cases b <;>cases c <;>cases d <;>
    norm_num [auxR,vertex,antiIn,antiOut,Matrix.mul_apply,Matrix.smul_apply]

#print axioms actual_resolution
#print axioms sym_R_projector
#print axioms anti_R_projector
end AdS5CFT4.Perturbative.XXX.Fusion
