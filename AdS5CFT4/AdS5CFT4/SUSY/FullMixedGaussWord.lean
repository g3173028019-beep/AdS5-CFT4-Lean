import AdS5CFT4.SUSY.FullMixedContract
/-! Actual finite-N all-letter one-loop operator commutes with
the true Gauss generator; the proof applies to arbitrary
two-letter spin density, not only protected packets or a
planar single trace. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open BigOperators
open SL2Finite (Ix color)
set_option maxHeartbeats 500000
def Cmat{K L N:ℕ}(c:Label K L)(r:Ix N):Op K L N:=create (c,r)
def Amat{K L N:ℕ}(c:Label K L)(r:Ix N):Op K L N:=remove (c,r)
lemma GC_read{K L N:ℕ}(a b:Fin N)(c:Label K L)(r:Ix N):
 comm (G a b) (Cmat c r)=rotate a b (Cmat c) r:=by
 rcases r with ⟨i,j⟩;exact actual_G_create a b c i j
lemma GA_read{K L N:ℕ}(a b:Fin N)(c:Label K L)(r:Ix N):
 comm (G a b) (Amat c r)= -(rotate b a (Amat c) r):=by
 rcases r with ⟨i,j⟩
 rw [Amat,actual_G_remove]
 apply LinearMap.ext;intro w
 simp only [rotate,Amat,LinearMap.neg_apply,LinearMap.sub_apply]
 abel
lemma comm_word{K L N:ℕ}(a b:Fin N)(u v:LPair K L)(r s p q:Ix N):
 comm (G a b) (Cmat u.1 r*Cmat u.2 s*Amat v.2 q*Amat v.1 p)=
 rotate a b (Cmat u.1) r*Cmat u.2 s*Amat v.2 q*Amat v.1 p+
 Cmat u.1 r*rotate a b (Cmat u.2) s*Amat v.2 q*Amat v.1 p-
 Cmat u.1 r*Cmat u.2 s*rotate b a (Amat v.2) q*Amat v.1 p-
 Cmat u.1 r*Cmat u.2 s*Amat v.2 q*rotate b a (Amat v.1) p:=by
 rw [comm_mulR,comm_mulR,comm_mulR,GC_read,GC_read,GA_read,GA_read]
 apply LinearMap.ext;intro w
 simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.neg_apply,Module.End.mul_apply,map_add,map_neg]
 abel
lemma packed_contract{K L N:ℕ}(u v:LPair K L)(h:LPair K L→LPair K L→ℂ):
 (∑r:CPair N,∑s:CPair N,coefficient h (u,r) (v,s) • ordered (u,r) (v,s))=
 ((-1/(2*(N:ℂ))) * h u v) • contract color (Cmat u.1) (Cmat u.2) (Amat v.1) (Amat v.2):=by
 unfold contract
 -- Keep the letter labels fixed: only the two color pairs unfold.
 rw [Fintype.sum_prod_type]
 apply LinearMap.ext;intro w
 simp only [LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum]
 apply Finset.sum_congr rfl;intro r _
 apply Finset.sum_congr rfl;intro s _
 rw [Fintype.sum_prod_type]
 apply Finset.sum_congr rfl;intro p _
 apply Finset.sum_congr rfl;intro q _
 simp only [coefficient,ordered,pairCreate,pairRemove,first,second,Cmat,Amat,Module.End.mul_apply,smul_smul]
theorem by_letters{K L N:ℕ}(h:LPair K L→LPair K L→ℂ):
 H (N:=N) h=∑u:LPair K L,∑v:LPair K L,
   ((-1/(2*(N:ℂ))) * h u v) • contract color (Cmat u.1) (Cmat u.2) (Amat v.1) (Amat v.2):=by
 unfold H
 rw [Fintype.sum_prod_type]
 apply Finset.sum_congr rfl;intro u _
 have E(r:CPair N):(∑v:Packet K L N,coefficient h (u,r) v • ordered (u,r) v)=
  ∑v:LPair K L,∑s:CPair N,coefficient h (u,r) (v,s) • ordered (u,r) (v,s):=Fintype.sum_prod_type _
 simp_rw [E]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro v _
 exact packed_contract u v h
#print axioms comm_word
#print axioms by_letters
end AdS5CFT4.SUSY.FullMixed
