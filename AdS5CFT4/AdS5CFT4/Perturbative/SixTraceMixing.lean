import AdS5CFT4.Perturbative.TraceCutCertificate
import AdS5CFT4.Perturbative.QuarticMixing

/-! # Exact finite-color mixing at length six, two holomorphic impurities

This is the full normal-ordered one-loop coordinate operator in an actual
single and double trace invariant block, not a BMN-limit approximation. The
singleton traces are removed ONLY by a traceless evaluation; all retained
trace joins and splittings are certified. (Known one-loop length-six result
of Beisert–Kristjansen–Staudacher, hep-th/0303060, sec. 4.) -/
noncomputable section
namespace AdS5CFT4.Perturbative.SixMix
open Matrix BMN TraceCut
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {ι R S:Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
abbrev P := Pol ι R

def A : Pol ι R := two 0 4
def B : Pol ι R := two 1 3
def C : Pol ι R := two 2 2
def Z2 : Pol ι R := obs [true,true]
def D : Pol ι R := blockFour*Z2
def E : Pol ι R := alternatingFour*Z2
def U : Pol ι R := A-B
def V : Pol ι R := B-C
def W : Pol ι R := D-E

def d : Diagram := pack (twoWord 0 2) [true,true]
def e : Diagram := pack (twoWord 1 1) [true,true]

set_option maxRecDepth 32768 in
theorem certA : (pos (twoWord 0 4)++[e,e]).Perm (neg (twoWord 0 4)++[d,d]) := by decide
set_option maxRecDepth 32768 in
theorem certB : (pos (twoWord 1 3)++[d,d]).Perm (neg (twoWord 1 3)++[e,e]) := by decide
set_option maxRecDepth 32768 in
theorem certC : (pos (twoWord 2 2)).Perm (neg (twoWord 2 2)) := by decide

theorem split_actions (φ:Pol ι R→+*S) (h:∀f,φ (obs [f])=0) :
    φ (oneLoop A)=2*(Fintype.card ι:S)*φ U+2*φ W ∧
    φ (oneLoop B)=2*(Fintype.card ι:S)*(-φ U+φ V)-2*φ W ∧
    φ (oneLoop C)= -4*(Fintype.card ι:S)*φ V := by
  have a:=certify φ h _ _ _ certA
  have b:=certify φ h _ _ _ certB
  have c:=certify φ h (twoWord 2 2) [] [] (by simpa using certC)
  simp only [d,e,bag,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,actual_pack] at a b c
  have A0:(obs (twoWord 0 2):Pol ι R)=blockFour:=rfl
  have B0:(obs (twoWord 1 1):Pol ι R)=alternatingFour:=rfl
  rw [A0,B0] at a b
  have p:(planarH (twoWord 0 4):Pol ι R)=2*A-2*B:=collision_recurrence 3
  have q:(planarH (twoWord 1 3):Pol ι R)=4*B-2*A-2*C:=bulk_recurrence 0 2
  have r:(planarH (twoWord 2 2):Pol ι R)=4*C-4*B:=by
    rw [bulk_recurrence 1 1,two_flip 3 1]
    unfold B C;ring
  change φ (oneLoop (obs (twoWord 0 4)))=_ ∧ φ (oneLoop (obs (twoWord 1 3)))=_ ∧ φ (oneLoop (obs (twoWord 2 2)))=_
  simp only [planar_and_nonplanar,p,q,r,map_add,map_sub,map_mul,map_natCast,map_ofNat,map_neg,U,V,W,D,E,Z2]
  constructor
  · linear_combination a
  · constructor
    · linear_combination b
    · linear_combination c

/-- A trace join contains four signed concatenations before any reduction. -/
theorem comm_join (u v:Word) :
    (comm (letter false) (letter true)*comm (word u) (word v):Mat ι (Pol ι R)).trace =
      outSign (u++v)-outSign (v++u) := by
  rw [show comm (word u:Mat ι (Pol ι R)) (word v)=word u*word v-word v*word u by rfl,
    mul_sub,Matrix.trace_sub,←word_append,←word_append,tr_comm_word,tr_comm_word]

theorem sign_XZZZ : (outSign [false,true,true,true]:Pol ι R)= B-A := by
  have x:(obs [true,false,false,true,true,true]:Pol ι R)=A := obs_rotate [true] [false,false,true,true,true]
  simp [outSign,x,A,B,two,twoWord,zs]
theorem sign_ZXZZ : (outSign [true,false,true,true]:Pol ι R)= C-B := by
  have x:(obs [true,false,true,false,true,true]:Pol ι R)=B := obs_rotate [true] [false,true,false,true,true]
  simp [outSign,x,B,C,two,twoWord,zs]
theorem sign_ZZXZ : (outSign [true,true,false,true]:Pol ι R)= B-C := by
  have x:(obs [false,true,true,true,false,true]:Pol ι R)=B := two_flip 3 1
  have y:(obs [true,false,true,true,false,true]:Pol ι R)=C := obs_rotate [true] [false,true,true,false,true]
  simp [outSign,x,y,B,C,two,twoWord,zs]
theorem sign_ZZZX : (outSign [true,true,true,false]:Pol ι R)= A-B := by
  have x:(obs [false,true,true,true,true,false]:Pol ι R)=A:= obs_rotate [false,true,true,true,true] [false]
  have y:(obs [true,false,true,true,true,false]:Pol ι R)=B:=obs_rotate [true,false,true,true,true] [false]
  simp [outSign,x,y,A,B,two,twoWord,zs]

theorem ZZ_loop : oneLoop (Z2:Pol ι R)=0 := by
  unfold Z2
  rw [oneLoop_channels]
  simp [channel,cuts]

theorem join_D :
    (comm (letter false) (letter true)*
      (comm (grad false (blockFour:Pol ι R)) (grad true Z2)+
       comm (grad false Z2) (grad true blockFour))).trace =
      4*(B-A)+4*(B-C) := by
  have H: (grad false Z2 : Mat ι (Pol ι R))=0:=by simp [Z2,grad_obs,cuts,←word_append]
  have G: (grad true Z2 : Mat ι (Pol ι R))=word [true]+word [true]:=by simp [Z2,grad_obs,cuts,←word_append]
  have F: (grad false (blockFour:Pol ι R))=word [false,true,true]+word [true,true,false]:=by
    simp [blockFour,grad_obs,cuts,←word_append]
  rw [H,G,F]
  have L (a b c:Mat ι (Pol ι R)):comm (a+b) c=comm a c+comm b c:=by simp [comm,add_mul,mul_add];abel
  have M (a b c:Mat ι (Pol ι R)):comm a (b+c)=comm a b+comm a c:=by simp [comm,add_mul,mul_add];abel
  rw [show comm (0:Mat ι (Pol ι R)) (grad true blockFour)=0 by simp [comm],add_zero]
  simp only [L,M]
  simp only [mul_add,Matrix.trace_add,comm_join,List.cons_append,List.nil_append,sign_XZZZ,sign_ZXZZ,sign_ZZXZ,sign_ZZZX]
  ring

theorem join_E :
    (comm (letter false) (letter true)*
      (comm (grad false (alternatingFour:Pol ι R)) (grad true Z2)+
       comm (grad false Z2) (grad true alternatingFour))).trace =
      8*(C-B) := by
  have H: (grad false Z2 : Mat ι (Pol ι R))=0:=by simp [Z2,grad_obs,cuts,←word_append]
  have G: (grad true Z2 : Mat ι (Pol ι R))=word [true]+word [true]:=by simp [Z2,grad_obs,cuts,←word_append]
  have F: (grad false (alternatingFour:Pol ι R))=word [true,false,true]+word [true,false,true]:=by
    simp [alternatingFour,grad_obs,cuts,←word_append]
  rw [H,G,F]
  have L (a b c:Mat ι (Pol ι R)):comm (a+b) c=comm a c+comm b c:=by simp [comm,add_mul,mul_add];abel
  have M (a b c:Mat ι (Pol ι R)):comm a (b+c)=comm a b+comm a c:=by simp [comm,add_mul,mul_add];abel
  rw [show comm (0:Mat ι (Pol ι R)) (grad true alternatingFour)=0 by simp [comm],add_zero]
  simp only [L,M]
  simp only [mul_add,Matrix.trace_add,comm_join,List.cons_append,List.nil_append,sign_ZXZZ,sign_ZZXZ]
  ring

theorem join_actions :
    oneLoop (D:Pol ι R)=2*(Fintype.card ι:Pol ι R)*W+4*U-4*V ∧
    oneLoop (E:Pol ι R)= -4*(Fintype.card ι:Pol ι R)*W+8*V := by
  constructor
  · rw [D,oneLoop_product,quartic_block_action,ZZ_loop,join_D]
    unfold W D E U V;ring
  · rw [E,oneLoop_product,quartic_alternating_action,ZZ_loop,join_E]
    unfold W D E V;ring

theorem actual_closed (φ:Pol ι R→+*S) (h:∀f,φ (obs [f])=0) :
    φ (oneLoop U)=4*(Fintype.card ι:S)*φ U-2*(Fintype.card ι:S)*φ V+4*φ W ∧
    φ (oneLoop V)= -2*(Fintype.card ι:S)*φ U+6*(Fintype.card ι:S)*φ V-2*φ W ∧
    φ (oneLoop W)=4*φ U-12*φ V+6*(Fintype.card ι:S)*φ W := by
  obtain ⟨a,b,c⟩:=split_actions φ h
  obtain ⟨d,e⟩:=join_actions (ι:=ι) (R:=R)
  have d':=congrArg φ d
  have e':=congrArg φ e
  simp only [map_mul,map_sub,map_add,map_neg,map_natCast,map_ofNat] at d' e'
  constructor
  · conv_lhs => rw [U,oneLoop_sub,map_sub,a,b]
    ring
  · constructor
    · conv_lhs => rw [V,oneLoop_sub,map_sub,b,c]
      ring
    · conv_lhs => rw [W,oneLoop_sub,map_sub,d',e']
      ring

end AdS5CFT4.Perturbative.SixMix
#print axioms AdS5CFT4.Perturbative.SixMix.actual_closed
