import AdS5CFT4.Localization.WilsonOpenMeasured
import AdS5CFT4.Localization.WilsonOpenColorCore
import Mathlib.GroupTheory.Perm.Fin
/-! All-length, all-rank genuine Wilson-defect tree color
polynomial. The open chain has L edges. Close its two
endpoints using one extra *fixed* edge, not an additional
Wick-contracted scalar: precisely the two endpoint Kronecker
conditions. An arbitrary sewing of the original L edges
extends by the identity on that last edge; the independent
color loops are exactly cycles of p⁻¹ c p c⁻¹ on L+1 vertices,
where c is the full cycle. -/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace AdS5CFT4.Localization.WilsonOpenPath
open AdS5CFT4.Protected Gaussian WilsonOpenWick WilsonOpenColor
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring edgeWord)

def extendPerm{L:ℕ}(p:Equiv.Perm (Fin L)):Equiv.Perm (Fin (L+1)):=
  p.viaFintypeEmbedding Fin.castSuccEmb
lemma extend_cast{L:ℕ}(p:Equiv.Perm (Fin L))(i:Fin L):
    extendPerm p i.castSucc=(p i).castSucc:=by simp [extendPerm]
lemma extend_last{L:ℕ}(p:Equiv.Perm (Fin L)):
    extendPerm p (Fin.last L)=Fin.last L:=by simp [extendPerm]
lemma rotate_cast{L:ℕ}(i:Fin L):finRotate (L+1) i.castSucc=i.succ:=by
  exact finRotate_of_lt i.isLt
lemma edge_cast{N m:ℕ}(U:Path N m)(i:Fin (m+1)):
    edgeWord (finRotate (m+2)) U i.castSucc=openEdge U i:=by
  unfold edgeWord openEdge
  rw [rotate_cast]
lemma edge_last{N m:ℕ}(U:Path N m):
    edgeWord (finRotate (m+2)) U (Fin.last (m+1))=(U (Fin.last (m+1)),U 0):=by
  unfold edgeWord
  rw [finRotate_last]
theorem closing_equiv{N m:ℕ}(U V:Path N m)(p:Equiv.Perm (Fin (m+1))):
    edgeWord (finRotate (m+2)) U ∘ extendPerm p=edgeWord (finRotate (m+2)) V ↔
      endpoints U V ∧ openEdge U ∘ p=openEdge V:=by
  constructor
  · intro H
    have E:=congrFun H (Fin.last (m+1))
    simp only [Function.comp_apply,extend_last,edge_last,Prod.mk.injEq] at E
    refine ⟨⟨E.2,E.1⟩,?_⟩
    funext i
    have J:=congrFun H i.castSucc
    simpa only [Function.comp_apply,extend_cast,edge_cast] using J
  · rintro ⟨E,H⟩
    funext i
    induction i using Fin.lastCases with
    | last=>
      simp only [Function.comp_apply,extend_last,edge_last,Prod.mk.injEq]
      exact ⟨E.2,E.1⟩
    | cast i=>
      simpa only [Function.comp_apply,extend_cast,edge_cast] using congrFun H i
theorem all_length_color{N m:ℕ}:
    ∫z,openTrace m z ∂ensemble (Fin N×Fin N)=
    ∑p:Equiv.Perm (Fin (m+1)),(N:ℂ)^(cycles (loopPerm (finRotate (m+2)) (finRotate (m+2)) (extendPerm p))):=by
  rw [measured_endpoint]
  have E(U V:Path N m):(if endpoints U V then (sew (openEdge U) (openEdge V):ℂ) else 0)=
      ∑p:Equiv.Perm (Fin (m+1)),
        if edgeWord (finRotate (m+2)) U ∘ extendPerm p=edgeWord (finRotate (m+2)) V then (1:ℂ) else 0:=by
    simp_rw [closing_equiv]
    by_cases H:endpoints U V <;> simp [H,sew,Nat.cast_sum,Nat.cast_ite]
  simp_rw [E]
  conv_lhs=>enter [2,U];rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  have H:=single_match_sum N (finRotate (m+2)) (finRotate (m+2)) (extendPerm p)
  exact_mod_cast H
#print axioms closing_equiv
#print axioms all_length_color
end AdS5CFT4.Localization.WilsonOpenPath
