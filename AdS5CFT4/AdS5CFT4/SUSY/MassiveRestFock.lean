import AdS5CFT4.SUSY.MassiveRestActive
import AdS5CFT4.SUSY.RMultiplet
/-! Actual exterior algebra of the positive-gap oscillators, not
a prescribed number of named states. The mode indexing is the
literal finite positive-gap subset. Creation and contraction
realize its measured normalized CAR on every state, and the
canonical Clifford-vacuum multiplet has dimension 2^r.
Additional vacuum spin or multiplicity would multiply this count. -/
noncomputable section
namespace AdS5CFT4.SUSY.MassiveRest
open Finset
def modeIndex(M:ℝ)(z:Two→ℝ):Active M z ≃ Fin (Fintype.card (Active M z)):=Fintype.equivFin _
abbrev MassiveVector(M:ℝ)(z:Two→ℝ):=Fin (Fintype.card (Active M z))→ℂ
abbrev MassiveFock(M:ℝ)(z:Two→ℝ):=ExteriorAlgebra ℂ (MassiveVector M z)
def fBasis{M:ℝ}{z:Two→ℝ}(r:Active M z):MassiveVector M z:=Pi.single (modeIndex M z r) 1
def fDual{M:ℝ}{z:Two→ℝ}(r:Active M z):Module.Dual ℂ (MassiveVector M z):=LinearMap.proj (modeIndex M z r)
theorem fPair{M:ℝ}{z:Two→ℝ}(r t:Active M z):
 fDual r (fBasis t)=if r=t then 1 else 0:=by
 change (Pi.single (modeIndex M z t) 1 : MassiveVector M z) (modeIndex M z r)=_
 by_cases H:r=t
 · subst t;simp
 · have E:modeIndex M z r≠modeIndex M z t:=fun J=>H ((modeIndex M z).injective J)
   simp [H,E,Pi.single_apply,eq_comm]
def create{M:ℝ}{z:Two→ℝ}(r:Active M z):Module.End ℂ (MassiveFock M z) where
 toFun ψ:=ExteriorAlgebra.ι ℂ (fBasis r)*ψ
 map_add' a b:=mul_add _ a b
 map_smul' c ψ:=mul_smul_comm _ _ _
def annihilate{M:ℝ}{z:Two→ℝ}(r:Active M z):Module.End ℂ (MassiveFock M z):=
 CliffordAlgebra.contractLeft (fDual r)
theorem create_anti{M:ℝ}{z:Two→ℝ}(r t:Active M z):anti (create r) (create t)=0:=by
 apply LinearMap.ext;intro ψ
 change ExteriorAlgebra.ι ℂ (fBasis r)*(ExteriorAlgebra.ι ℂ (fBasis t)*ψ)+
  ExteriorAlgebra.ι ℂ (fBasis t)*(ExteriorAlgebra.ι ℂ (fBasis r)*ψ)=0
 rw [←mul_assoc,←mul_assoc,←add_mul,ExteriorAlgebra.ι_add_mul_swap,zero_mul]
theorem annihilate_anti{M:ℝ}{z:Two→ℝ}(r t:Active M z):anti (annihilate r) (annihilate t)=0:=by
 apply LinearMap.ext;intro ψ
 change CliffordAlgebra.contractLeft (fDual r) (CliffordAlgebra.contractLeft (fDual t) ψ)+
  CliffordAlgebra.contractLeft (fDual t) (CliffordAlgebra.contractLeft (fDual r) ψ)=0
 exact add_eq_zero_iff_eq_neg.mpr (CliffordAlgebra.contractLeft_comm (fDual r) (fDual t) ψ)
theorem fock_car{M:ℝ}{z:Two→ℝ}(r t:Active M z):anti (annihilate r) (create t)=if r=t then 1 else 0:=by
 apply LinearMap.ext;intro ψ
 have H:(anti (annihilate r) (create t)) ψ=fDual r (fBasis t) • ψ:=by
  change CliffordAlgebra.contractLeft (fDual r) (ExteriorAlgebra.ι ℂ (fBasis t)*ψ)+
    ExteriorAlgebra.ι ℂ (fBasis t)*CliffordAlgebra.contractLeft (fDual r) ψ=_
  rw [CliffordAlgebra.contractLeft_ι_mul]
  abel
 rw [H,fPair]
 by_cases E:r=t <;>simp [E]
def massiveBasis(M:ℝ)(z:Two→ℝ):=(Pi.basisFun ℂ (Fin (Fintype.card (Active M z)))).ExteriorAlgebra
theorem massiveFock_dim(M:ℝ)(z:Two→ℝ):Module.finrank ℂ (MassiveFock M z)=2^(active M z).card:=by
 rw [Module.finrank_eq_card_basis (massiveBasis M z)]
 simp
theorem half_multiplet{M:ℝ}(hM:0<M)(z:Two→ℝ)(hz:∀i,z i=M):
 Module.finrank ℂ (MassiveFock M z)=16:=by
 rw [massiveFock_dim,half_active hM z hz];decide
theorem quarter_multiplet{M:ℝ}(hM:0<M)(z:Two→ℝ)(i:Two)(hn:∀j,0≤z j)
 (he:z i=M)(hs:∀j,j≠i→z j<M):Module.finrank ℂ (MassiveFock M z)=64:=by
 rw [massiveFock_dim,quarter_active hM z i hn he hs];decide
theorem long_multiplet{M:ℝ}(hM:0<M)(z:Two→ℝ)(hn:∀i,0≤z i)(hz:∀i,z i<M):
 Module.finrank ℂ (MassiveFock M z)=256:=by
 rw [massiveFock_dim,long_active hM z hn hz];decide
#print axioms fock_car
#print axioms massiveFock_dim
#print axioms half_multiplet
#print axioms quarter_multiplet
#print axioms long_multiplet
end AdS5CFT4.SUSY.MassiveRest
