import AdS5CFT4.Protected.HolomorphicCutVertex
noncomputable section
namespace AdS5CFT4.Protected.L5Actual
open Finset Matrix
open HoloTrace
open AdS5CFT4.Perturbative.HolomorphicFterm (Poly Pair H Hmap letter)
open scoped Classical BigOperators
abbrev W:=List (Fin 3)
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
lemma pair3 {R:Type*} [AddCommMonoid R](f:Fin 3→Fin 3→R):
 (∑p:Pair (Fin 3),f p.val.1 p.val.2)=f 0 1+f 0 2+f 1 2:=by
  have E:(∑p:Pair (Fin 3),f p.val.1 p.val.2)=(∑p:Fin 3×Fin 3,if p.1 < p.2 then f p.1 p.2 else 0):=by
   rw [←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
  rw [E,Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three] <;>ac_rfl
lemma Hthree(w:W):H (obs w:Poly (Fin 3) ι)=
 (channel 0 1 0 1 w-channel 0 1 1 0 w)+(channel 0 2 0 2 w-channel 0 2 2 0 w)+(channel 1 2 1 2 w-channel 1 2 2 1 w):=by
 rw [actual_H_single];exact pair3 (fun a b=>channel a b a b w-channel a b b a w)
def rot:W→W | []=>[] | a::w=>w++[a]
def code(w:W):ℕ:=w.foldl (fun n a=>3*n+a.val) 1
def best:ℕ→W→W
 | 0,w=>w
 | n+1,w=>let v:=best n (rot w);if code w≤code v then w else v
def canon(w:W):W:=best w.length w
lemma obs_rot(w:W):(obs (rot w):Poly (Fin 3) ι)=obs w:=by
 cases w with
 | nil=>rfl
 | cons a w=>exact (obs_rotate [a] w).symm
lemma best_obs(n:ℕ)(w:W):(obs (best n w):Poly (Fin 3) ι)=obs w:=by
 induction n generalizing w with
 | zero=>rfl
 | succ n ih=>unfold best;dsimp only;split <;> first | rfl | exact (ih _).trans (obs_rot _)
variable {R:Type*}[CommRing R]
def rword(φ:Poly (Fin 3) ι→+*R)(w:W):R:=if w=[] then (Fintype.card ι:R) else if w.length=1 then 0 else φ (obs (canon w))
lemma read_word(φ:Poly (Fin 3) ι→+*R)(T0:∀f:Fin 3,φ (obs [f])=0)(w:W):φ (obs w)=rword φ w:=by
 cases w with
 | nil=>simp [rword,obs,word,Matrix.trace]
 | cons a w=>cases w with
   | nil=>simp [rword,T0]
   | cons b w=>simp [rword,canon,best_obs]
def rchannel(φ:Poly (Fin 3) ι→+*R)(a b f g:Fin 3)(w:W):R:=
 ((rootCuts f w).map fun c=>((rootCuts g (c.2++c.1)).map fun d=>rword φ d.1*(rword φ (a::b::d.2)-rword φ (b::a::d.2))).sum).sum
lemma read_channel(φ:Poly (Fin 3) ι→+*R)(T0:∀f:Fin 3,φ (obs [f])=0)(a b f g:Fin 3)(w:W):φ (channel a b f g w)=rchannel φ a b f g w:=by
 simp only [channel,rchannel,map_list_sum,List.map_map,Function.comp_def,map_mul,map_sub,read_word φ T0]
def S1:Poly (Fin 3) ι:=obs [2,1,0,0,0]-obs [2,0,0,0,1]
def S2:Poly (Fin 3) ι:=obs [2,0,1,0,0]-obs [2,0,0,1,0]
def Q:Poly (Fin 3) ι:=obs [0,0]
def K:Poly (Fin 3) ι:=obs [2,1,0]-obs [2,0,1]
def D:Poly (Fin 3) ι:=Q*K
lemma Hsub(P R:Poly (Fin 3) ι):H (P-R)=H P-H R:=Hmap.map_sub P R
variable (φ:Poly (Fin 3) ι→+*R)(T0:∀f:Fin 3,φ (obs [f])=0)
include T0
theorem actual_S1 : φ (H S1)=4*(Fintype.card ι:R)*φ S1-2*(Fintype.card ι:R)*φ S2+4*φ D:=by
 simp only [S1,S2,D,Q,K,Hsub,Hthree,map_sub,map_add,map_mul,read_channel φ T0,read_word φ T0]
 norm_num [rchannel,rootCuts,rword,canon,best,rot,code]
 ring
theorem actual_S2 : φ (H S2)= -2*(Fintype.card ι:R)*φ S1+6*(Fintype.card ι:R)*φ S2-2*φ D:=by
 simp only [S1,S2,D,Q,K,Hsub,Hthree,map_sub,map_add,map_mul,read_channel φ T0,read_word φ T0]
 norm_num [rchannel,rootCuts,rword,canon,best,rot,code]
 ring
#print axioms actual_S1
#print axioms actual_S2
end AdS5CFT4.Protected.L5Actual
