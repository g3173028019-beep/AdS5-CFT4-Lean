import AdS5CFT4.SUSY.StressSpinTwoPackets
/-! A fully computable representation of the four exterior
labels, bound to the original measured Fock signs. This avoids
the quotient normalization obstacle in the old concrete Finset
certificate, without replacing the physical supercharge action. -/
noncomputable section
namespace AdS5CFT4.SUSY.Singleton.Stress
open Finset
open scoped TensorProduct

structure FMask where
 b0:Bool
 b1:Bool
 b2:Bool
 b3:Bool
deriving DecidableEq

def maskBit(m:FMask)(i:Fin 4):Bool:=![m.b0,m.b1,m.b2,m.b3] i
def maskSet(m:FMask)(i:Fin 4)(v:Bool):FMask:=
 ⟨if i=0 then v else m.b0,if i=1 then v else m.b1,
   if i=2 then v else m.b2,if i=3 then v else m.b3⟩
def maskRead(m:FMask):Finset (Fin 4):=univ.filter (fun i=>maskBit m i=true)
lemma mask_bit_set(m:FMask)(i j:Fin 4)(v:Bool):
    maskBit (maskSet m i v) j=if i=j then v else maskBit m j:=by
  fin_cases j <;> rfl
lemma mask_mem(m:FMask)(i:Fin 4):i∈maskRead m↔maskBit m i=true:=by
  simp [maskRead]
lemma mask_erase(m:FMask)(i:Fin 4):maskRead (maskSet m i false)=(maskRead m).erase i:=by
  ext j;rw [mask_mem,mask_bit_set,Finset.mem_erase,mask_mem]
  by_cases h:i=j
  · subst j;simp
  · simp [h,Ne.symm h]
lemma mask_insert(m:FMask)(i:Fin 4):maskRead (maskSet m i true)=Insert.insert i (maskRead m):=by
  ext j;rw [mask_mem,mask_bit_set,Finset.mem_insert,mask_mem]
  by_cases h:i=j
  · subst j;simp
  · simp [h,Ne.symm h]
def maskCount(m:FMask):ℕ:=
 (if m.b0 then 1 else 0)+(if m.b1 then 1 else 0)+(if m.b2 then 1 else 0)+(if m.b3 then 1 else 0)
def maskBefore(m:FMask)(i:Fin 4):ℕ:=
 (if (0:Fin 4 ) < i ∧ m.b0 then 1 else 0)+(if (1:Fin 4 ) < i ∧ m.b1 then 1 else 0)+
 (if (2:Fin 4 ) < i ∧ m.b2 then 1 else 0)+(if (3:Fin 4 ) < i ∧ m.b3 then 1 else 0)
lemma mask_count_actual(m:FMask):(maskRead m).card=maskCount m:=by
 rw [maskRead,Finset.card_eq_sum_ones,Finset.sum_filter,Fin.sum_univ_four]
 rfl
lemma mask_before_actual(m:FMask)(i:Fin 4):((maskRead m).filter (fun j => j < i)).card=maskBefore m i:=by
 rw [maskRead,Finset.filter_filter,Finset.card_eq_sum_ones,Finset.sum_filter,Fin.sum_univ_four]
 fin_cases i <;> simp [maskBefore,maskBit]
def maskSign(i:Fin 4)(m:FMask):ℤ:=if maskBit m i then 0 else (-1)^(maskBefore m i)
theorem mask_sign_actual(i:Fin 4)(m:FMask):signInt i (maskRead m)=maskSign i m:=by
 simp only [signInt,mask_mem,mask_before_actual,maskSign]
lemma mask_parity_actual(m:FMask):(-1:ℤ)^(maskRead m).card=(-1:ℤ)^maskCount m:=by rw [mask_count_actual]
def maskPair(i j:Fin 4):FMask:=maskSet (maskSet ⟨false,false,false,false⟩ i true) j true
lemma mask_pair_actual(i j:Fin 4):maskRead (maskPair i j)={j,i}:=by
  rw [maskPair,mask_insert,mask_insert]
  have H:maskRead ⟨false,false,false,false⟩=∅:=by
    ext a;rw [mask_mem];fin_cases a <;>decide
  rw [H]
  simp
#print axioms mask_sign_actual
#print axioms mask_pair_actual
end AdS5CFT4.SUSY.Singleton.Stress
