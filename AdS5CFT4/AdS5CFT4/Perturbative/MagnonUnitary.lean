import AdS5CFT4.Perturbative.MagnonCentralCharacter

/-! # Positive Hermitian structure of the constructed magnon module

Conjugating the length-changing coefficients gives genuine adjoint
supercharges in the canonical Hilbert space on the two Bose and two
Fermi states, not just real central eigenvalues compatible with a
shortening polynomial. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep
open Complex
open scoped ComplexConjugate

def herm (v w : State) :=conj (v.1 false)*w.1 false+conj (v.1 true)*w.1 true+
  conj (v.2 false)*w.2 false+conj (v.2 true)*w.2 true

theorem adjoint (a b : ℂ) (i j : Bool) (v w : State) :
    herm (Q a b i j v) w=herm v (S (conj b) (conj a) j i w):=by
  cases i <;>cases j <;>simp [herm,Q,S,sg,δ,map_mul] <;>ring

theorem unitary_short (g p : ℝ) :
    let a:ℂ:=aa g p;let b:=bb g p;
    (∀ i j v w,herm (Q a b i j v) w=herm v (S (conj b) (conj a) j i w)) ∧
    (∀ i j k l v,Q a b i j (S (conj b) (conj a) l k v)+S (conj b) (conj a) l k (Q a b i j v)=
      even 1 ((energy g p:ℂ)/2) i j k l v) ∧
    (∀v,Q a b false false (Q a b true true v)+Q a b true true (Q a b false false v)=mul (charge g p) v) ∧
    (∀v,S (conj b) (conj a) false false (S (conj b) (conj a) true true v)+
       S (conj b) (conj a) true true (S (conj b) (conj a) false false v)=mul (conj (charge g p)) v):=by
  obtain ⟨N,P,K,E⟩:=realization g p
  dsimp only
  refine ⟨adjoint _ _,?_,?_,?_⟩
  · intro i j k l u;rw [QS,N,E]
  · intro u;rw [QQ,P];simp [eps,sg]
  · intro u;rw [SS,K];simp [eps,sg]
end AdS5CFT4.Perturbative.MagnonRep
#print axioms AdS5CFT4.Perturbative.MagnonRep.unitary_short
