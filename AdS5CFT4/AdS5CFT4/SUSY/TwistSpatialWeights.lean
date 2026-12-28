import AdS5CFT4.SUSY.SchurIIBKillingPatch
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
/-! Three actual commuting coordinate-plane Spin(6) rotations
on the positive ambient chirality half. Their simultaneous
eigenbasis is constructed explicitly, yielding the diagonal
R weights +3/2 and -1/2 three times, not a presumed table. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SpatialTwist
open SphereSpin IIBSpin
def eSign(s:Bool):ℂ:=if s then 1 else -1
def rB(i:Fin 3):M:=
 ![upper (γ 0*γ 1),upper (γ 2*γ 3),upper (γ 4*γ 5)] i
def basis(s t:Bool):V4:=
 Sum.elim ![1,eSign t] ![Complex.I*eSign s,Complex.I*eSign s*eSign t]
def weights(s t:Bool):Fin 3→ℂ:=![eSign s*eSign t,eSign t,eSign s]
lemma B0:rB 0=SchurKK.Γ 0*SchurKK.Γ 1:=by
 rw [rB]
 change upper (γ 0*γ 1)=_
 rw [show (0:Fin 6)=(0:Fin 5).castSucc from rfl,show (1:Fin 6)=(1:Fin 5).castSucc from rfl,gamma_cast,gamma_cast]
 ext i j;simp [upper,lift,Matrix.fromBlocks_multiply]
lemma B1:rB 1=SchurKK.Γ 2*SchurKK.Γ 3:=by
 rw [rB]
 change upper (γ 2*γ 3)=_
 rw [show (2:Fin 6)=(2:Fin 5).castSucc from rfl,show (3:Fin 6)=(3:Fin 5).castSucc from rfl,gamma_cast,gamma_cast]
 ext i j;simp [upper,lift,Matrix.fromBlocks_multiply]
lemma B2:rB 2=Complex.I • SchurKK.Γ 4:=by
 rw [rB]
 change upper (γ 4*γ 5)=_
 rw [show (4:Fin 6)=(4:Fin 5).castSucc from rfl,show (5:Fin 6)=Fin.last 5 from rfl,gamma_cast,gamma_last]
 ext i j;simp [upper,lift,sixth,Matrix.fromBlocks_multiply]
theorem weight_eigen(s t:Bool)(i:Fin 3):
 rB i *ᵥ basis s t=(Complex.I*weights s t i) • basis s t:=by
 fin_cases i
 · change rB 0 *ᵥ basis s t=(Complex.I*weights s t 0) • basis s t
   rw [B0]
   cases s <;>cases t <;>ext j <;>rcases j with j|j <;>fin_cases j <;>
    norm_num [basis,weights,eSign,SchurKK.Γ,SchurKK.radial,SchurKK.off,SchurKK.sig,pauli,
      Matrix.mulVec,dotProduct,Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I]
 · change rB 1 *ᵥ basis s t=(Complex.I*weights s t 1) • basis s t
   rw [B1]
   cases s <;>cases t <;>ext j <;>rcases j with j|j <;>fin_cases j <;>
    norm_num [basis,weights,eSign,SchurKK.Γ,SchurKK.off,SchurKK.sig,pauli,
      Matrix.mulVec,dotProduct,Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I]
 · change rB 2 *ᵥ basis s t=(Complex.I*weights s t 2) • basis s t
   rw [B2]
   cases s <;>cases t <;>ext j <;>rcases j with j|j <;>fin_cases j <;>
    norm_num [basis,weights,eSign,SchurKK.Γ,SchurKK.fourth,
      Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I]
def coef(u:V4)(s t:Bool):ℂ:=(u (Sum.inl 0)+eSign t*u (Sum.inl 1)
    -Complex.I*eSign s*u (Sum.inr 0)-Complex.I*eSign s*eSign t*u (Sum.inr 1))/4
lemma bool_sum{A:Type*}[AddCommMonoid A](f:Bool→A):∑i,f i=f false+f true:=by
 rw [show (Finset.univ:Finset Bool)={false,true} by decide]
 simp
theorem basis_complete(u:V4):∑s:Bool,∑t:Bool,coef u s t • basis s t=u:=by
 simp_rw [bool_sum];ext i;rcases i with i|i <;>fin_cases i <;>
 simp [coef,basis,eSign,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
 ring_nf <;>simp [pow_two,Complex.I_mul_I] <;>ring
theorem coefficient_test(s t a b:Bool):coef (basis s t) a b=if s=a ∧ t=b then 1 else 0:=by
 cases s<;>cases t<;>cases a<;>cases b<;>norm_num [coef,basis,eSign,Complex.I_mul_I] <;>ring_nf <;>simp [pow_two,Complex.I_mul_I]
def q(s t:Bool):ℂ:=(∑i:Fin 3,weights s t i)/2
theorem charges(s t:Bool):q s t=if s=true ∧ t=true then (3/2:ℂ) else -1/2:=by
 cases s<;>cases t<;>norm_num [q,weights,eSign,Fin.sum_univ_succ]
#print axioms weight_eigen
#print axioms basis_complete
#print axioms coefficient_test
#print axioms charges
end AdS5CFT4.SUSY.SpatialTwist
