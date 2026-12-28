import AdS5CFT4.SUSY.ClassicalWeylFrame
import AdS5CFT4.SUSY.ClassicalSYMReduction
/-! Exact spinorial lift of the genuine arbitrary-gradient
Lorentz conformal coframe connection, in the existing actual
ten-dimensional positive-chiral MW gamma representation.
The four physical gamma contractions yield 3/2 slash(du),
not the spatial-only FLRW readout. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalWeyl
open IIBSpin ClassicalSYM AdS5CFT4.Moduli.CoulombDilaton
def physIdx(μ:Ix):I10:=labelEquiv.symm (.inl μ)
def gammaLo(μ:Ix):M32:=g10 (physIdx μ)
def gammaUp(μ:Ix):M32:=(sign μ:ℂ) • gammaLo μ
lemma phys_sig(μ:Ix):sig10 (physIdx μ)=(sign μ:ℂ):=by
 fin_cases μ <;>norm_num [physIdx,labelEquiv,sig10,sign]
lemma gammaSq(μ:Ix):gammaLo μ*gammaLo μ=(sign μ:ℂ) • (1:M32):=by
 unfold gammaLo
 rw [g10_sq,phys_sig]
lemma gammaLoUp_cliff(i j:Ix):gammaLo i*gammaUp j+gammaUp j*gammaLo i=
 (if i=j then (2:ℂ) else 0) • (1:M32):=by
 unfold gammaUp gammaLo
 rw [Matrix.mul_smul,Matrix.smul_mul,←smul_add,cliff10]
 by_cases h:i=j
 · subst j
   simp only [↓reduceIte,phys_sig,smul_smul]
   have S:((sign i:ℂ)^2)=1:=by exact_mod_cast sign_sq i
   rw [show (sign i:ℂ)*(2*(sign i:ℂ))=2*((sign i:ℂ)^2) by ring,S,mul_one]
 · have ne:physIdx i≠physIdx j:=fun he=>h (Sum.inl.inj (labelEquiv.symm.injective he))
   simp [h,ne]
lemma up_lo(μ:Ix):gammaUp μ*gammaLo μ=1:=by
 rw [gammaUp,Matrix.smul_mul,gammaSq,smul_smul,←pow_two]
 have S:((sign μ:ℂ)^2)=1:=by exact_mod_cast sign_sq μ
 rw [S,one_smul]
def slashU(v:Vec):M32:=∑j:Ix,(v j:ℂ) • gammaUp j
def spinConn(v:Vec)(μ:Ix):M32:=
 (1/4:ℂ) • ∑i:Ix,∑j:Ix,(omega v μ i j:ℂ) • (gammaUp i*gammaUp j)
theorem actual_spinConn(v:Vec)(μ:Ix):
 spinConn v μ=(1/4:ℂ) • (gammaLo μ*slashU v-slashU v*gammaLo μ):=by
 unfold spinConn slashU omega gammaUp
 fin_cases μ <;>norm_num [flat,δ,sign,Fin.sum_univ_succ,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
   Matrix.mul_add,Matrix.add_mul,smul_add,smul_sub] <;>module
lemma gamma_slash(v:Vec)(μ:Ix):
 gammaLo μ*slashU v+slashU v*gammaLo μ=(2*(v μ:ℂ)) • (1:M32):=by
 unfold slashU
 simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,←Finset.sum_add_distrib,←smul_add]
 simp_rw [gammaLoUp_cliff,smul_smul]
 rw [Finset.sum_eq_single μ]
 · simp [mul_comm]
 · intro j _ h;simp [Ne.symm h]
 · simp
theorem actual_spin_row(v:Vec)(μ:Ix):
 gammaUp μ*spinConn v μ=(1/2:ℂ) • (slashU v-(v μ:ℂ) • gammaUp μ):=by
 have A:gammaUp μ*(gammaLo μ*slashU v)=slashU v:=by rw [←mul_assoc,up_lo,one_mul]
 have B:slashU v*gammaLo μ=(2*(v μ:ℂ)) • (1:M32)-gammaLo μ*slashU v:=by
  have H:=gamma_slash v μ
  exact eq_sub_of_add_eq (by simpa [add_comm] using H)
 rw [actual_spinConn,Matrix.mul_smul,mul_sub,A,B,mul_sub,Matrix.mul_smul,mul_one,A]
 module
theorem actual_spin_contract(v:Vec):
 (∑μ:Ix,gammaUp μ*spinConn v μ)=(3/2:ℂ) • slashU v:=by
 simp_rw [actual_spin_row]
 rw [←Finset.smul_sum,Finset.sum_sub_distrib,Finset.sum_const]
 simp only [Finset.card_univ,Fintype.card_fin]
 change (1/2:ℂ) • ((4:ℕ) • slashU v-slashU v)=(3/2:ℂ) • slashU v
 module
#print axioms phys_sig
#print axioms actual_spinConn
#print axioms actual_spin_contract
end AdS5CFT4.SUSY.ClassicalWeyl
