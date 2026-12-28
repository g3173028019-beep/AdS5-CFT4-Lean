import AdS5CFT4.Protected.HolomorphicCutVertex
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS.L5Cut
open Matrix Finset MvPolynomial
open AdS5CFT4.Protected.HoloTrace
open AdS5CFT4.Perturbative.HolomorphicFterm (Poly Pair H Hmap)
open scoped Classical BigOperators
variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev W:=List (Fin 2)
def wA:W:=[0,0,0,1,1]
def wB:W:=[0,0,1,0,1]
def Kraw:Poly (Fin 2) ι:=obs wB-obs wA
def onlyPair:Pair (Fin 2):=⟨(0,1),by decide⟩
lemma unique_pair(p:Pair (Fin 2)):p=onlyPair:=by rcases p with ⟨⟨i,j⟩,h⟩;fin_cases i <;>fin_cases j <;> first | rfl | (norm_num at h)
lemma Htwo(w:W):H (obs w:Poly (Fin 2) ι)=channel 0 1 0 1 w-channel 0 1 1 0 w:=by
 rw [actual_H_single,sum_eq_single onlyPair]
 · rfl
 · intro p _ hp;exact False.elim (hp (unique_pair p))
 · simp
variable {R:Type*}[CommRing R]
def readWord(φ:Poly (Fin 2) ι→+*R)(w:W):R:=if w=[] then (Fintype.card ι:R) else if w.length=1 then 0 else φ (obs w)
lemma actual_readWord(φ:Poly (Fin 2) ι→+*R)(T0:∀f:Fin 2,φ (obs [f])=0)(w:W):φ (obs w)=readWord φ w:=by
 cases w with
 |nil=>simp [readWord,obs,word,Matrix.trace]
 |cons a w=>cases w with
   |nil=>simp [readWord,T0]
   |cons b w=>simp [readWord]
def readChan(φ:Poly (Fin 2) ι→+*R)(a b f g:Fin 2)(w:W):R:=
 ((rootCuts f w).map fun c=>((rootCuts g (c.2++c.1)).map fun d=>readWord φ d.1*(readWord φ (a::b::d.2)-readWord φ (b::a::d.2))).sum).sum
lemma actual_readChan(φ:Poly (Fin 2) ι→+*R)(T0:∀f:Fin 2,φ (obs [f])=0)(a b f g:Fin 2)(w:W):φ (channel a b f g w)=readChan φ a b f g w:=by
 simp only [channel,readChan,map_list_sum,List.map_map,Function.comp_def,map_mul,map_sub,actual_readWord φ T0]
lemma rot_read(φ:Poly (Fin 2) ι→+*R)(a b:W):φ (obs (a++b))=φ (obs (b++a)):=congrArg φ (obs_rotate a b)
variable (φ:Poly (Fin 2) ι→+*R)(T0:∀f:Fin 2,φ (obs [f])=0)
include T0
lemma actual_cutA:φ (H (obs wA))=2*(Fintype.card ι:R)*(φ (obs wA)-φ (obs wB)):=by
 rw [Htwo,map_sub,actual_readChan φ T0,actual_readChan φ T0]
 norm_num [readChan,rootCuts,readWord,wA,wB]
 have A1:φ (obs [0,1,1,0,0])=φ (obs [0,0,0,1,1]):=rot_read φ [0,1,1] [0,0]
 have A2:φ (obs [1,0,0,0,1])=φ (obs [0,0,0,1,1]):=rot_read φ [1] [0,0,0,1]
 have B1:φ (obs [1,0,1,0,0])=φ (obs [0,0,1,0,1]):=rot_read φ [1,0,1] [0,0]
 have B2:φ (obs [0,1,0,0,1])=φ (obs [0,0,1,0,1]):=rot_read φ [0,1] [0,0,1]
 have C:φ (obs [1,0])=φ (obs [0,1]):=rot_read φ [1] [0]
 have D:φ (obs [0,1,0])=φ (obs [1,0,0]):=rot_read φ [0] [1,0]
 have E:φ (obs [1,0,0])=φ (obs [0,0,1]):=rot_read φ [1] [0,0]
 simp only [A1,A2,B1,B2,C,D,E];ring
lemma actual_cutB:φ (H (obs wB))=2*(Fintype.card ι:R)*(φ (obs wB)-φ (obs wA)):=by
 rw [Htwo,map_sub,actual_readChan φ T0,actual_readChan φ T0]
 norm_num [readChan,rootCuts,readWord,wA,wB]
 have A1:φ (obs [0,1,1,0,0])=φ (obs [0,0,0,1,1]):=rot_read φ [0,1,1] [0,0]
 have A2:φ (obs [1,0,0,0,1])=φ (obs [0,0,0,1,1]):=rot_read φ [1] [0,0,0,1]
 have B1:φ (obs [1,0,1,0,0])=φ (obs [0,0,1,0,1]):=rot_read φ [1,0,1] [0,0]
 have B2:φ (obs [0,1,0,0,1])=φ (obs [0,0,1,0,1]):=rot_read φ [0,1] [0,0,1]
 have C:φ (obs [1,0])=φ (obs [0,1]):=rot_read φ [1] [0]
 have D:φ (obs [0,1,0])=φ (obs [1,0,0]):=rot_read φ [0] [1,0]
 have E:φ (obs [1,0,0])=φ (obs [0,0,1]):=rot_read φ [1] [0,0]
 simp only [A1,A2,B1,B2,C,D,E];ring
theorem actual_cut_long:φ (H Kraw)=4*(Fintype.card ι:R)*φ Kraw:=by
 unfold Kraw
 change φ (Hmap (obs wB-obs wA))=_
 rw [map_sub,map_sub,map_sub]
 change φ (H (obs wB))-φ (H (obs wA))=_
 rw [actual_cutB φ T0,actual_cutA φ T0]
 ring
#print axioms actual_cutA
#print axioms actual_cutB
#print axioms actual_cut_long
end AdS5CFT4.Protected.TwoLoopBPS.L5Cut
