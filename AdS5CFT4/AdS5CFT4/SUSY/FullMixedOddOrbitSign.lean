import AdS5CFT4.SUSY.FullMixedLabeledOrbit
import AdS5CFT4.SUSY.FullMixedStableRecovery
/-! For the all-fermion sector, the full geometric label
reordering sign is literally the exterior alternating map
on the actual normalized modes. Thus a graph automorphism
of odd sign makes the whole projected physical trace vanish
at every finite target rank, by stable color recovery. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open scoped Classical TensorProduct
open DerivativeFermion (χ)
def oddMode {K L N:ℕ}(p:Odd L N):MMode K L N:=(Sum.inr p.1,p.2)
def oddVec {L N:ℕ}(p:Odd L N):DerivativeFermion.Vec L N:=
  (fscale p)⁻¹ • DerivativeFermion.basis p

lemma tensor_odd_list {K L N:ℕ}(w:List (Odd L N)):
    fockTensor K L N (wordState (w.map (oddMode (K:=K))))=
      (1:EPoly K N) ⊗ₜ[ℂ] ((w.map (fun p=>ExteriorAlgebra.ι ℂ (oddVec p))).prod):=by
  induction w with
  | nil=>simp [wordState,tensor_vacuum,Algebra.TensorProduct.one_def]
  | cons p w IH=>
    rw [List.map_cons,wordState,tensor_create,IH,List.map_cons,List.prod_cons]
    rcases p with ⟨a,i,j⟩
    simp [oddMode,gen,oddVec,χ,smul_mul_assoc,Algebra.TensorProduct.tmul_mul_tmul]

lemma tensor_odd_tuple {K L N m:ℕ}(f:Fin m→Odd L N):
    fockTensor K L N (wordState (List.ofFn (oddMode (K:=K)∘f)))=
      (1:EPoly K N) ⊗ₜ[ℂ] ExteriorAlgebra.ιMulti ℂ m (oddVec∘f):=by
  rw [←List.map_ofFn,tensor_odd_list,ExteriorAlgebra.ιMulti_apply,List.map_ofFn]
  rfl

theorem actual_odd_permutation {K L N m:ℕ}(f:Fin m→Odd L N)(τ:Equiv.Perm (Fin m)):
    wordState (List.ofFn (oddMode (K:=K)∘f∘τ))=
      Equiv.Perm.sign τ • wordState (List.ofFn (oddMode (K:=K)∘f)):=by
  apply (fockTensor K L N).injective
  change fockTensor K L N (wordState (List.ofFn (oddMode (K:=K)∘(f∘τ))))=_
  rw [tensor_odd_tuple]
  have H:(ExteriorAlgebra.ιMulti ℂ m) (oddVec∘(f∘τ))=
      Equiv.Perm.sign τ • (ExteriorAlgebra.ιMulti ℂ m) (oddVec∘f):=
    (ExteriorAlgebra.ιMulti ℂ m).map_perm (oddVec∘f) τ
  rw [H]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with E|E
  · simp [E,tensor_odd_tuple,TensorProduct.tmul_neg]
  · simp [E,tensor_odd_tuple,TensorProduct.tmul_neg]

def oddGraph {L N m:ℕ}(b:Fin m→Fin L)(ρ:Equiv.Perm (Fin m))(c:Fin m→Fin N):Fin m→Odd L N:=
  fun i=>(b i,c i,c (ρ i))

theorem allodd_orbit_relabel {K L N M m:ℕ}(h:m+2≤N)(hm:0<M)(b:Fin (m+2)→Fin L)
    (ρ τ:Equiv.Perm (Fin (m+2))):
    suPermTrace (N:=M) (Sum.inr (α:=Fin K)∘b∘τ) (reorderTrace ρ τ)=
      Equiv.Perm.sign τ • suPermTrace (N:=M) (Sum.inr (α:=Fin K)∘b) ρ:=by
  have T:colorWord (Sum.inr (α:=Fin K)∘b∘τ) (reorderTrace ρ τ) (fixedColors h τ)=
      oddMode (K:=K)∘oddGraph b ρ (fixedColors h 1)∘τ:=by
    have E:=graph_relabel (Sum.inr (α:=Fin K)∘b) ρ τ (fixedColors h 1)
    exact E
  have W:=actual_odd_permutation (K:=K) (oddGraph b ρ (fixedColors h 1)) τ
  rw [←T] at W
  change wordState (List.ofFn (colorWord (Sum.inr (α:=Fin K)∘b∘τ) (reorderTrace ρ τ) (fixedColors h τ)))=
    Equiv.Perm.sign τ • wordState (List.ofFn (colorWord (Sum.inr (α:=Fin K)∘b) ρ (fixedColors h 1))) at W
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with E|E
  · rw [E,one_smul] at W ⊢
    have R:=congrArg (recover (m:=m+2) hm) W
    rwa [recover_word h hm,recover_word h hm] at R
  · rw [E] at W ⊢
    simp only [Units.neg_smul,one_smul] at W ⊢
    have R:=congrArg (recover (m:=m+2) hm) W
    rwa [map_neg,recover_word h hm,recover_word h hm] at R

theorem odd_automorphism_zero {K L M m:ℕ}(hm:0<M)(b:Fin (m+2)→Fin L)(ρ τ:Equiv.Perm (Fin (m+2)))
    (A:b∘τ=b)(B:reorderTrace ρ τ=ρ)(E:Equiv.Perm.sign τ= -1):
    suPermTrace (N:=M) (Sum.inr (α:=Fin K)∘b) ρ=0:=by
  have R:=allodd_orbit_relabel (K:=K) (N:=m+2) (le_refl _) hm b ρ τ
  rw [A,B,E] at R
  simp at R
  have Z: (2:ℂ) • suPermTrace (N:=M) (Sum.inr (α:=Fin K)∘b) ρ=0:=by
    rw [two_smul]
    conv_lhs => arg 2;rw [R]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp Z).resolve_left (by norm_num)

#print axioms actual_odd_permutation
#print axioms allodd_orbit_relabel
#print axioms odd_automorphism_zero
end AdS5CFT4.SUSY.FullMixed
