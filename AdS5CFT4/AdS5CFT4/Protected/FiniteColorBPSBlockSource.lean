import AdS5CFT4.Protected.FiniteColorFixedScalarMoments
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open AdS5CFT4.SUSY.FullMixed (Label)
open scoped Classical BigOperators
variable {p q N:ℕ}
def bpsBlockEq(p q:ℕ):Fin (p+1)⊕Fin (q+1)≃Fin (p+q+2):=
 finSumFinEquiv.trans (finCongr (by omega))
def bpsBlockLabel(p q:ℕ)(i:Fin (p+q+2)):Label 2 0:=
 Sum.elim (fun _=>Sum.inl 0) (fun _=>Sum.inl 1) ((bpsBlockEq p q).symm i)
def bpsBlockPerm(s:P (p+1))(t:P (q+1)):P (p+q+2):=
 (bpsBlockEq p q).symm.trans ((Equiv.sumCongr s t).trans (bpsBlockEq p q))
def bpsBlockColors(p q N:ℕ):((Fin (p+1)→Fin N)×(Fin (q+1)→Fin N))≃Coloring N (p+q+2) where
 toFun u i:=Sum.elim u.1 u.2 ((bpsBlockEq p q).symm i)
 invFun u:=(fun i=>u (bpsBlockEq p q (Sum.inl i)),fun i=>u (bpsBlockEq p q (Sum.inr i)))
 left_inv:=by rintro ⟨u,v⟩;apply Prod.ext <;> funext i <;> simp
 right_inv:=by
   intro u;funext i
   obtain ⟨j,rfl⟩:=(bpsBlockEq p q).surjective i
   cases j <;> simp
abbrev BPSEdge(N:ℕ):=Fin N×Fin N
def bpsColorTrace(N:ℕ){n:ℕ}(s:P n):MvPolynomial (BPSEdge N) ℂ:=
 ∑u:Coloring N n,∏i:Fin n,X (u i,u (s i))
def bpsTag(N:ℕ)(l:Label 2 0):MvPolynomial (BPSEdge N) ℂ→ₐ[ℂ]PolyF (Label 2 0) N:=rename (fun e=>(l,e))
lemma bps_word_left(s:P (p+1))(t:P (q+1))(u:Coloring N (p+1))(v:Coloring N (q+1))(i:Fin (p+1)):
 entry (bpsBlockLabel p q) (bpsBlockPerm s t) (bpsBlockColors p q N (u,v)) (bpsBlockEq p q (Sum.inl i))=(Sum.inl (0:Fin 2),u i,u (s i)):=by
 simp [entry,bpsBlockLabel,bpsBlockPerm,bpsBlockColors]
lemma bps_word_right(s:P (p+1))(t:P (q+1))(u:Coloring N (p+1))(v:Coloring N (q+1))(i:Fin (q+1)):
 entry (bpsBlockLabel p q) (bpsBlockPerm s t) (bpsBlockColors p q N (u,v)) (bpsBlockEq p q (Sum.inr i))=(Sum.inl (1:Fin 2),v i,v (t i)):=by
 simp [entry,bpsBlockLabel,bpsBlockPerm,bpsBlockColors]
theorem actual_bps_block_literal(N:ℕ)(s:P (p+1))(t:P (q+1)):
 traceLiteral (N:=N) (bpsBlockLabel p q) (bpsBlockPerm s t)=bpsTag N (Sum.inl 0) (bpsColorTrace N s)*bpsTag N (Sum.inl 1) (bpsColorTrace N t):=by
 unfold traceLiteral wordLiteral bpsColorTrace bpsTag
 simp only [map_sum,map_prod,rename_X]
 rw [←Equiv.sum_comp (bpsBlockColors p q N),Fintype.sum_prod_type,Finset.sum_mul_sum]
 apply sum_congr rfl;intro u _
 apply sum_congr rfl;intro v _
 rw [←Equiv.prod_comp (bpsBlockEq p q),Fintype.prod_sum_type]
 simp only [bps_word_left,bps_word_right]
def bpsBlockCoeff(s:P (p+1))(t:P (q+1))(r:P (p+q+2)):ℂ:=if r=bpsBlockPerm s t then 1 else 0
lemma actual_bps_block_packet(N:ℕ)(s:P (p+1))(t:P (q+1)):
 literalPacket N (bpsBlockLabel p q) (bpsBlockCoeff s t)=bpsTag N (Sum.inl 0) (bpsColorTrace N s)*bpsTag N (Sum.inl 1) (bpsColorTrace N t):=by
 unfold literalPacket bpsBlockCoeff
 rw [sum_eq_single (bpsBlockPerm s t)]
 · simpa using actual_bps_block_literal N s t
 · intro r _ h;simp [h]
 · simp
#print axioms actual_bps_block_literal
#print axioms actual_bps_block_packet
end AdS5CFT4.Protected.MultiFlavorJM
