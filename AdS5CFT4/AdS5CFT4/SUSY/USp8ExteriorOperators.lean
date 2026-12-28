import AdS5CFT4.SUSY.RMultiplet
import AdS5CFT4.SUSY.MassiveRestAlgebra
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
/-! The actual linear algebra underlying USp(8) primitive
exterior tensors of 5d maximal supergravity. Field assignment
to symplectic traceless forms is physical representation input.
We construct true creation and contraction in Λ(C⁸); the two
halves of Fin 8 are paired internally, not Lorentz indices. -/
noncomputable section
namespace AdS5CFT4.SUSY.USp8
open Finset Matrix
open AdS5CFT4.SUSY.MassiveRest (anti)
abbrev I8:=Fin 8
abbrev U8:=I8→ℂ
abbrev E8:=ExteriorAlgebra ℂ U8
abbrev Op:=Module.End ℂ E8
abbrev Grade(n:ℕ):=⋀[ℂ]^n U8
def p(i:Fin 4):I8:=Fin.castAdd 4 i
def m(i:Fin 4):I8:=Fin.natAdd 4 i
lemma p_inj : Function.Injective p:=Fin.castAdd_injective 4 4
lemma m_inj : Function.Injective m:=Fin.natAdd_injective 4 4
lemma p_ne_m(i j:Fin 4):p i≠m j:=by
 intro h
 have H:=congrArg Fin.val h
 simp [p,m] at H
 omega
def vBasis(i:I8):U8:=Pi.single i 1
def vDual(i:I8):Module.Dual ℂ U8:=LinearMap.proj i
def wedge(v:U8):Op where
 toFun x:=ExteriorAlgebra.ι ℂ v*x
 map_add' _ _:=mul_add _ _ _
 map_smul' _ _:=mul_smul_comm _ _ _
def create(i:I8):Op:=wedge (vBasis i)
def annih(i:I8):Op:=CliffordAlgebra.contractLeft (vDual i)
theorem vPair(i j:I8):vDual i (vBasis j)=if i=j then 1 else 0:=by
 change (Pi.single j 1:U8) i=_
 by_cases H:i=j
 · subst j;simp
 · simp [H,Ne.symm H]
theorem create_anti(i j:I8):anti (create i) (create j)=0:=by
 apply LinearMap.ext;intro x
 change ExteriorAlgebra.ι ℂ (vBasis i)*(ExteriorAlgebra.ι ℂ (vBasis j)*x)+
   ExteriorAlgebra.ι ℂ (vBasis j)*(ExteriorAlgebra.ι ℂ (vBasis i)*x)=0
 rw [←mul_assoc,←mul_assoc,←add_mul,ExteriorAlgebra.ι_add_mul_swap,zero_mul]
theorem annih_anti(i j:I8):anti (annih i) (annih j)=0:=by
 apply LinearMap.ext;intro x
 change CliffordAlgebra.contractLeft (vDual i) (CliffordAlgebra.contractLeft (vDual j) x)+
  CliffordAlgebra.contractLeft (vDual j) (CliffordAlgebra.contractLeft (vDual i) x)=0
 exact add_eq_zero_iff_eq_neg.mpr (CliffordAlgebra.contractLeft_comm (vDual i) (vDual j) x)
theorem mixed_anti(i j:I8):anti (annih i) (create j)=if i=j then 1 else 0:=by
 apply LinearMap.ext;intro x
 have E:(anti (annih i) (create j)) x=vDual i (vBasis j) • x:=by
  change CliffordAlgebra.contractLeft (vDual i) (ExteriorAlgebra.ι ℂ (vBasis j)*x)+
    ExteriorAlgebra.ι ℂ (vBasis j)*CliffordAlgebra.contractLeft (vDual i) x=_
  rw [CliffordAlgebra.contractLeft_ι_mul];abel
 rw [E,vPair]
 by_cases H:i=j <;>simp [H]
lemma mixed_same(i:I8):annih i*create i=1-create i*annih i:=by
 have H:=mixed_anti i i
 simp [anti] at H
 exact eq_sub_of_add_eq H
lemma mixed_diff(i j:I8)(h:i≠j):annih i*create j= -(create j*annih i):=by
 have H:=mixed_anti i j
 simp [anti,h] at H
 exact eq_neg_of_add_eq_zero_left H
def number:Op:=∑i:I8,create i*annih i
def pairRaise(i:Fin 4):Op:=create (p i)*create (m i)
def pairLower(i:Fin 4):Op:=annih (m i)*annih (p i)
def lefschetz:Op:=∑i:Fin 4,pairRaise i
def contract:Op:=∑i:Fin 4,pairLower i
#print axioms p_inj
#print axioms m_inj
#print axioms create_anti
#print axioms annih_anti
#print axioms mixed_anti
end AdS5CFT4.SUSY.USp8
