import AdS5CFT4.SUSY.DoubletonScalarTower
/-! Actual two singleton tensor Fock. Both ordinary conformal
operators are even, so their diagonal tensor action has the usual
sum and does not require an unverified fermionic coproduct. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton
open Finset
open scoped TensorProduct
abbrev DoubleFock:=Fock ⊗[ℂ] Fock
abbrev DoubleOcc:=Occupation×Occupation
def doubleBasis:Module.Basis DoubleOcc ℂ DoubleFock:=basis.tensorProduct basis
def doubleOp(A:Op):Module.End ℂ DoubleFock:=
 TensorProduct.map A LinearMap.id+TensorProduct.map LinearMap.id A
def colPair(s t:Finset (Fin 4))(n m:ℕ):DoubleFock:=colState s n ⊗ₜ[ℂ] colState t m
def pairOcc(s t:Finset (Fin 4))(n m:ℕ):DoubleOcc:=((colOcc n,s),(colOcc m,t))
theorem colPair_basis(s t:Finset (Fin 4))(n m:ℕ):
 doubleBasis (pairOcc s t n m)=colPair s t n m:=by
 simp [doubleBasis,pairOcc,colPair,colState]
theorem pair_lower(s t:Finset (Fin 4))(n m:ℕ)(i j:Fin 2):
 doubleOp (K i j) (colPair s t n m)=
 if i=0∧j=0 then (n:ℂ)^2 • colPair s t (n-1) m+(m:ℂ)^2 • colPair s t n (m-1)
 else 0:=by
 unfold doubleOp colPair
 rw [LinearMap.add_apply,TensorProduct.map_tmul,TensorProduct.map_tmul,
   LinearMap.id_apply,LinearMap.id_apply,col_lower,col_lower]
 split_ifs <;>simp [TensorProduct.smul_tmul',TensorProduct.tmul_smul]
theorem pair_energy(s t:Finset (Fin 4))(n m:ℕ):
 doubleOp energy (colPair s t n m)=(n+m+2:ℂ) • colPair s t n m:=by
 unfold doubleOp colPair
 rw [LinearMap.add_apply,TensorProduct.map_tmul,TensorProduct.map_tmul,
  LinearMap.id_apply,LinearMap.id_apply,col_energy,col_energy,←TensorProduct.smul_tmul',TensorProduct.tmul_smul,←add_smul]
 congr 1;ring
def spinRaise(a:Bool):Op:=
 let i:BI:=if a then .inl 0 else .inr 0
 let j:BI:=if a then .inl 1 else .inr 1
 bCreate i*bAnnih j
def spinCartan(a:Bool):Op:=
 let i:BI:=if a then .inl 0 else .inr 0
 let j:BI:=if a then .inl 1 else .inr 1
 (1/2:ℂ) • (bosNum i-bosNum j)
theorem col_spinRaise(a:Bool)(s:Finset (Fin 4))(n:ℕ):spinRaise a (colState s n)=0:=by
 cases a <;>simp [spinRaise,colState,Module.End.mul_apply,annih_basis,col_a,col_b]
theorem col_spinCartan(a:Bool)(s:Finset (Fin 4))(n:ℕ):
 spinCartan a (colState s n)=(n/2:ℂ) • colState s n:=by
 cases a <;>
 simp only [spinCartan,colState,Bool.false_eq_true,if_false,if_true,LinearMap.smul_apply,LinearMap.sub_apply,
    bosNum_read,col_a,col_b] <;>norm_num <;>module
theorem pair_spinRaise(a:Bool)(s t:Finset (Fin 4))(n m:ℕ):
 doubleOp (spinRaise a) (colPair s t n m)=0:=by
 simp [doubleOp,colPair,TensorProduct.map_tmul,col_spinRaise]
theorem pair_spinCartan(a:Bool)(s t:Finset (Fin 4))(n m:ℕ):
 doubleOp (spinCartan a) (colPair s t n m)=((n+m)/2:ℂ) • colPair s t n m:=by
 unfold doubleOp colPair
 rw [LinearMap.add_apply,TensorProduct.map_tmul,TensorProduct.map_tmul,
  LinearMap.id_apply,LinearMap.id_apply,col_spinCartan,col_spinCartan,
  ←TensorProduct.smul_tmul',TensorProduct.tmul_smul,←add_smul]
 congr 1;ring
#print axioms colPair_basis
#print axioms pair_lower
#print axioms pair_energy
#print axioms pair_spinRaise
#print axioms pair_spinCartan
end AdS5CFT4.SUSY.Singleton
