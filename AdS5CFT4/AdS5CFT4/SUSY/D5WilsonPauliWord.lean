import AdS5CFT4.SUSY.SchurAdS5Gamma
import Mathlib.LinearAlgebra.Matrix.ToLin
/-! Literal Pauli tensor factors in Yamaguchi's AdS2×S2×S4
Killing-spinor coefficient space (hep-th/0603208, App.A).
The five two-component labels are μ,ν,λ (harmonic signs),
τ (IIB doublet), Γ₂/Γ₃ (base spinor). Monomial rows permit
exact sparse action without expanding all 1024 entries.
-/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.D5Wilson

abbrev Bits:=Fin 5→Bool
abbrev Word:=Fin 5→Fin 4
abbrev V:=Bits→ℂ
abbrev M:=Matrix Bits Bits ℂ

def sign(b:Bool):ℂ:=if b then -1 else 1
def yPhase(b:Bool):ℂ:=if b then Complex.I else -Complex.I
def flipOf(k:Fin 4)(b:Bool):Bool:=if k=1∨k=2 then !b else b
def phaseOf(k:Fin 4)(b:Bool):ℂ:=![1,1,yPhase b,sign b] k
def pauliBit(k:Fin 4):Matrix Bool Bool ℂ:=fun b c=>if c=flipOf k b then phaseOf k b else 0
def bitIndex(b:Bool):Fin 2:=if b then 1 else 0
def standardPauli(k:Fin 4):Bispinor:=![1,SchurKK.sig 0,SchurKK.sig 1,SchurKK.sig 2] k
theorem literal_pauli(k:Fin 4)(b c:Bool):
 pauliBit k b c=standardPauli k (bitIndex b) (bitIndex c):=by
 fin_cases k <;>cases b<;>cases c<;>
 norm_num [pauliBit,flipOf,phaseOf,sign,yPhase,bitIndex,standardPauli,SchurKK.sig,pauli,Matrix.one_apply]

def flipWord(w:Word)(b:Bits):Bits:=fun i=>flipOf (w i) (b i)
def phaseWord(w:Word)(b:Bits):ℂ:=∏i:Fin 5,phaseOf (w i) (b i)
def wordMatrix(w:Word):M:=fun b c=>if c=flipWord w b then phaseWord w b else 0
theorem literal_tensor(w:Word)(b c:Bits):
 wordMatrix w b c=∏i:Fin 5,pauliBit (w i) (b i) (c i):=by
 classical
 by_cases E:c=flipWord w b
 · subst c
   simp [wordMatrix,flipWord,pauliBit,phaseWord]
 · rw [wordMatrix,if_neg E]
   symm
   obtain ⟨i,hi⟩:∃i:Fin 5,c i≠flipOf (w i) (b i):=by
    by_contra h
    apply E;ext i
    by_contra ee
    exact h ⟨i,ee⟩
   exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pauliBit,hi])
theorem sparse_action(w:Word)(v:V)(b:Bits):
 (wordMatrix w *ᵥ v) b=phaseWord w b*v (flipWord w b):=by
 classical
 simp [wordMatrix,Matrix.mulVec,dotProduct,ite_mul]
def wOp(w:Word):V→ₗ[ℂ]V:= (wordMatrix w).mulVecLin
lemma wOp_apply(w:Word)(v:V)(b:Bits):wOp w v b=phaseWord w b*v (flipWord w b):=
 sparse_action w v b

def bit5(m n l t g:Bool):Bits:=![m,n,l,t,g]
lemma bit5_eta(b:Bits):bit5 (b 0) (b 1) (b 2) (b 3) (b 4)=b:=by
 ext i;fin_cases i <;>rfl
lemma bit5_inj(m n l t g m' n' l' t' g':Bool)(H:bit5 m n l t g=bit5 m' n' l' t' g'):
 m=m' ∧ n=n' ∧ l=l' ∧ t=t' ∧ g=g':=
 ⟨congrFun H 0,congrFun H 1,congrFun H 2,congrFun H 3,congrFun H 4⟩

#print axioms literal_pauli
#print axioms literal_tensor
#print axioms sparse_action
end AdS5CFT4.SUSY.D5Wilson
