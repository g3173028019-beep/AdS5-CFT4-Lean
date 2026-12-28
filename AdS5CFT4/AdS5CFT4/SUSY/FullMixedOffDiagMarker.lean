import AdS5CFT4.SUSY.FullMixedColorSubstitution
import AdS5CFT4.SUSY.FullMixedDerangedSpan
/-! The literal off-diagonal specialization removes every
diagonal boson/fermion variable, so the SU traceless
corrections disappear from every clean word. This is compatible
with actual graded word multiplication. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open Finset Matrix
open scoped Classical BigOperators
open SL2Finite (Ix Mat E PE)
def offImage {N:ℕ}(p:Ix N):Mat N ℂ:=if p.1=p.2 then 0 else E p
def offDiag {K L N:ℕ}:Op K L N:=colorMap offImage
lemma off_create {K L N:ℕ}(p:MMode K L N)(v:Mix K L N):
    offDiag (create p v)=if p.2.1=p.2.2 then 0 else create p (offDiag v):=by
  unfold offDiag
  rw [color_create,offImage]
  by_cases H:p.2.1=p.2.2
  · simp [H]
  · rw [if_neg H,if_neg H]
    exact mode_unit (fun r=>create (p.1,r) (colorMap offImage v)) p.2

lemma off_unit_PE {N:ℕ}(p r:Ix N)(H:r.1≠r.2):
    PE (1/(N:ℂ)) p r.1 r.2=E p r.1 r.2:=by
  simp [PE,Matrix.one_apply,H,Ne.symm H]

lemma off_suCreator {K L N:ℕ}(p:MMode K L N)(v:Mix K L N):
    offDiag (suCreator p.1 p.2 v)=offDiag (create p v):=by
  unfold suCreator projectedMode modeLinear
  simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Cmat]
  have Z: (∑r:Ix N,PE (1/(N:ℂ)) p.2 r.1 r.2 • offDiag (create (p.1,r) v))=
      ∑r:Ix N,(E p.2:Mat N ℂ) r.1 r.2 • offDiag (create (p.1,r) v):=by
    apply sum_congr rfl
    intro r _
    by_cases H:r.1=r.2
    · simp [off_create,H]
    · rw [off_unit_PE _ _ H]
  rw [Z]
  change modeLinear (fun r=>offDiag (create (p.1,r) v)) (E p.2)=_
  exact mode_unit _ _

lemma off_word_center {K L N:ℕ}(w:Word K L N):
    offDiag (suWordState w)=offDiag (wordState w):=by
  induction w with
  | nil=>rfl
  | cons p w IH=>rw [suWordState,wordState,off_suCreator,off_create,off_create,IH]

def cleanWord {K L N:ℕ}(w:Word K L N):Prop:=∀p∈w,p.2.1≠p.2.2
lemma clean_cons {K L N:ℕ}(p:MMode K L N)(w:Word K L N):
    cleanWord (p::w)↔p.2.1≠p.2.2∧cleanWord w:=by
  constructor
  · intro H
    exact ⟨H p (List.mem_cons_self),fun q Q=>H q (List.mem_cons_of_mem _ Q)⟩
  · rintro ⟨P,W⟩ q Q
    rcases List.mem_cons.mp Q with E|E
    · subst q;exact P
    · exact W q E

theorem off_word {K L N:ℕ}(w:Word K L N):
    offDiag (wordState w)=if cleanWord w then wordState w else 0:=by
  induction w with
  | nil=>simp [cleanWord,wordState,offDiag,color_vacuum]
  | cons p w IH=>
    rw [wordState,off_create,IH]
    simp only [clean_cons]
    by_cases P:p.2.1=p.2.2 <;>by_cases W:cleanWord w <;>
      simp [P,W]

def cleanGraph {N m:ℕ}(π:Equiv.Perm (Fin m))(c:Fin m→Fin N):Prop:=∀i,c i≠c (π i)
lemma clean_word_iff {K L N m:ℕ}(a:Fin m→Label K L)(π:Equiv.Perm (Fin m))(c:Fin m→Fin N):
    cleanWord (List.ofFn (colorWord a π c))↔cleanGraph π c:=by
  simp [cleanWord,cleanGraph,colorWord,List.mem_ofFn]

theorem off_su_trace {K L N m:ℕ}(a:Fin (m+2)→Label K L)(π:Equiv.Perm (Fin (m+2))):
    offDiag (suPermTrace (N:=N) a π)=
      ∑c:Fin (m+2)→Fin N,if cleanGraph π c then wordState (List.ofFn (colorWord a π c)) else 0:=by
  change offDiag (∑c:Fin (m+2)→Fin N,suWordState (List.ofFn (colorWord a π c)))=_
  simp_rw [map_sum,off_word_center,off_word,clean_word_iff]

#print axioms off_word_center
#print axioms off_su_trace
end AdS5CFT4.SUSY.FullMixed
