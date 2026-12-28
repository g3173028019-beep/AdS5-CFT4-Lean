import AdS5CFT4.Protected.IIBFirstMassiveCliffordEight
import AdS5CFT4.Protected.AdjointGaussian
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! One quantum at the first positive frequency in the free
light-cone GS string: eight positive measured bosonic Gaussian
coordinate excitations and eight actual exterior (fermionic)
degree-one excitations. Bosonic normal ordering and fermionic
vacuum cancellation are understood in the standard GS physical
free quantization. This constructs, rather than freely assigning,
the transverse oscillator labels. -/
noncomputable section
namespace AdS5CFT4.Protected.IIBMassive
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.Gaussian (inner inner_coeff multiplicity)
open scoped Classical
abbrev Bosc:=MvPolynomial I8 ℂ
abbrev Fvec:=I8→ℂ
abbrev Fosc:=ExteriorAlgebra ℂ Fvec

def bcreate (i:I8)(v:Bosc):Bosc:=X i*v
def bremove (i:I8)(v:Bosc):Bosc:=pderiv i v
def bnumber (v:Bosc):Bosc:=∑i:I8,bcreate i (bremove i v)
def bfirst(i:I8):Bosc:=bcreate i 1

theorem bCAR(i j:I8)(v:Bosc):bremove i (bcreate j v)-bcreate j (bremove i v)=if i=j then v else 0:=by
 by_cases H:i=j
 · subst j;simp [bremove,bcreate,pderiv_mul]
 · simp [bremove,bcreate,pderiv_mul,H,Ne.symm H]

theorem bone_energy(j:I8):bnumber (bfirst j)=bfirst j:=by
 simp only [bnumber,bfirst,bcreate,bremove,mul_one,pderiv_X,Pi.single_apply,mul_ite,mul_one,mul_zero]
 simp [eq_comm]

theorem bone_Gram(i j:I8):inner (bfirst i) (bfirst j)=if i=j then 1 else 0:=by
 simp only [bfirst,bcreate,mul_one,inner_coeff,support_X,Finset.sum_singleton,coeff_X]
 by_cases H:i=j
 · subst j
   have M:AdS5CFT4.Protected.Gaussian.multiplicity (Finsupp.single i 1)=1:=by
    unfold AdS5CFT4.Protected.Gaussian.multiplicity
    apply Finset.prod_eq_one
    intro j hj
    by_cases H:i=j <;>simp [Finsupp.single_apply,H]
   simp [M]
 · have E:Finsupp.single i 1≠Finsupp.single j 1:=by
    intro E;have Q:=congrArg (fun d:I8→₀ℕ=>d i) E
    simp [H,Ne.symm H] at Q
   simp [H,E,Ne.symm E]

def fbasis(i:I8):Fvec:=fun j=>if i=j then 1 else 0
def fcreate (i:I8)(v:Fosc):Fosc:=ExteriorAlgebra.ι ℂ (fbasis i)*v
def fremove(i:I8):Fosc→ₗ[ℂ]Fosc:=CliffordAlgebra.contractLeft (LinearMap.proj (R:=ℂ) (φ:=fun _:I8=>ℂ) i)
def fnumber(v:Fosc):Fosc:=∑i:I8,fcreate i (fremove i v)
def ffirst(i:I8):Fosc:=fcreate i 1

theorem fCAR(i j:I8)(v:Fosc):fremove i (fcreate j v)+fcreate j (fremove i v)=if i=j then v else 0:=by
 unfold fremove fcreate
 rw [CliffordAlgebra.contractLeft_ι_mul]
 by_cases H:i=j <;>simp [fbasis,H,eq_comm]

theorem fCC(i j:I8)(v:Fosc):fcreate i (fcreate j v)+fcreate j (fcreate i v)=0:=by
 unfold fcreate
 rw [←mul_assoc,←mul_assoc,←add_mul,ExteriorAlgebra.ι_add_mul_swap,zero_mul]

theorem first_remove(i j:I8):fremove i (ffirst j)=if i=j then 1 else 0:=by
 simpa [ffirst,fcreate,fremove] using fCAR i j 1

theorem fone_energy(j:I8):fnumber (ffirst j)=ffirst j:=by
 unfold fnumber
 simp_rw [first_remove]
 simp [ffirst,fcreate,eq_comm]

theorem first_nonzero(j:I8):ffirst j≠0:=by
 intro H
 have E:=first_remove j j
 rw [H,map_zero,if_pos rfl] at E
 exact zero_ne_one E

/-- The inherited degree-one positive metric, before embedding into
the exterior Fock space, is the original polarized transverse metric. -/
def fGram(v w:Fvec):ℂ:=∑i:I8,star (v i)*w i
theorem fone_Gram(i j:I8):fGram (fbasis i) (fbasis j)=if i=j then 1 else 0:=by
 unfold fGram fbasis
 simp only [apply_ite star,star_one,star_zero,ite_mul,one_mul,zero_mul]
 simp [eq_comm]

#print axioms bCAR
#print axioms bone_energy
#print axioms bone_Gram
#print axioms fCAR
#print axioms fone_energy
#print axioms first_nonzero
#print axioms fone_Gram
end AdS5CFT4.Protected.IIBMassive
