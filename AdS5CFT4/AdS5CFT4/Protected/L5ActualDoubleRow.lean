import AdS5CFT4.Protected.L5ActualSingleRows
noncomputable section
namespace AdS5CFT4.Protected.L5Actual
open HoloTrace Matrix
open AdS5CFT4.Perturbative.HolomorphicFterm (Poly H Hmap Pair letter)
open scoped Classical BigOperators
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {R:Type*} [CommRing R]
lemma grad_sub(f:Fin 3)(P S:Poly (Fin 3) ι):grad f (P-S)=grad f P-grad f S:=by
 apply Matrix.ext;intro i j;simp [grad,part]
lemma gQ0:grad 0 (Q:Poly (Fin 3) ι)=word [0]+word [0]:=by
 rw [Q,grad_obs];norm_num [rootCuts]
lemma gQ1:grad 1 (Q:Poly (Fin 3) ι)=0:=by
 rw [Q,grad_obs];norm_num [rootCuts]
lemma gQ2:grad 2 (Q:Poly (Fin 3) ι)=0:=by
 rw [Q,grad_obs];norm_num [rootCuts]
lemma gK1:grad 1 (K:Poly (Fin 3) ι)=word [0,2]-word [2,0]:=by
 rw [K,grad_sub,grad_obs,grad_obs];norm_num [rootCuts]
lemma gK2:grad 2 (K:Poly (Fin 3) ι)=word [1,0]-word [0,1]:=by
 rw [K,grad_sub,grad_obs,grad_obs];norm_num [rootCuts]
lemma comm_words(a b:Fin 3):(commOut a b:PM (Fin 3) ι)=word [a,b]-word [b,a]:=by simp [commOut,word]
lemma trace_word(w:W):(word w:PM (Fin 3) ι).trace=obs w:=rfl
lemma w21(a b c:Fin 3):(word [a,b]:PM (Fin 3) ι)*word [c]=word [a,b,c]:=(word_append [a,b] [c]).symm
lemma w12(a b c:Fin 3):(word [a]:PM (Fin 3) ι)*word [b,c]=word [a,b,c]:=(word_append [a] [b,c]).symm
lemma w23(a b c d e:Fin 3):(word [a,b]:PM (Fin 3) ι)*word [c,d,e]=word [a,b,c,d,e]:=(word_append [a,b] [c,d,e]).symm
def cut01:PM (Fin 3) ι:=word [0,2,0]+word [0,2,0]-word [2,0,0]-word [0,0,2]
def cut02:PM (Fin 3) ι:=word [1,0,0]-word [0,1,0]-word [0,1,0]+word [0,0,1]
lemma cross01_mat:crossD 0 1 (Q:Poly (Fin 3) ι) K=cut01+cut01:=by
 simp only [crossD,gQ1,gQ0,gK1,zero_mul,mul_zero,zero_add,add_zero,sub_zero,sub_mul,mul_sub,mul_add,add_mul,w21,w12,cut01]
 abel
lemma cross02_mat:crossD 0 2 (Q:Poly (Fin 3) ι) K=cut02+cut02:=by
 simp only [crossD,gQ2,gQ0,gK2,zero_mul,mul_zero,zero_add,add_zero,sub_zero,sub_mul,mul_sub,mul_add,add_mul,w21,w12,cut02]
 abel
lemma cross12_zero:crossD 1 2 (Q:Poly (Fin 3) ι) K=0:=by simp [crossD,gQ1,gQ2]
lemma cross01_half:((commOut 0 1:PM (Fin 3) ι)*cut01).trace=S1-(3:ℕ)•S2:=by
 rw [comm_words,cut01]
 simp only [sub_mul,mul_add,mul_sub,Matrix.trace_add,Matrix.trace_sub,w23,trace_word]
 rw [show (obs [0,1,0,2,0]:Poly (Fin 3) ι)=obs [2,0,0,1,0] from obs_rotate [0,1,0] [2,0],
     show (obs [1,0,0,2,0]:Poly (Fin 3) ι)=obs [2,0,1,0,0] from obs_rotate [1,0,0] [2,0],
     show (obs [0,1,2,0,0]:Poly (Fin 3) ι)=obs [2,0,0,0,1] from obs_rotate [0,1] [2,0,0],
     show (obs [1,0,2,0,0]:Poly (Fin 3) ι)=obs [2,0,0,1,0] from obs_rotate [1,0] [2,0,0],
     show (obs [0,1,0,0,2]:Poly (Fin 3) ι)=obs [2,0,1,0,0] from obs_rotate [0,1,0,0] [2],
     show (obs [1,0,0,0,2]:Poly (Fin 3) ι)=obs [2,1,0,0,0] from obs_rotate [1,0,0,0] [2]]
 unfold S1 S2;abel
lemma cross02_half:((commOut 0 2:PM (Fin 3) ι)*cut02).trace=S1-(3:ℕ)•S2:=by
 rw [comm_words,cut02]
 simp only [sub_mul,mul_add,mul_sub,Matrix.trace_add,Matrix.trace_sub,w23,trace_word]
 rw [show (obs [0,2,1,0,0]:Poly (Fin 3) ι)=obs [2,1,0,0,0] from obs_rotate [0] [2,1,0,0],
     show (obs [0,2,0,1,0]:Poly (Fin 3) ι)=obs [2,0,1,0,0] from obs_rotate [0] [2,0,1,0],
     show (obs [0,2,0,0,1]:Poly (Fin 3) ι)=obs [2,0,0,1,0] from obs_rotate [0] [2,0,0,1]]
 unfold S1 S2;abel
variable (φ:Poly (Fin 3) ι→+*R)(T0:∀f:Fin 3,φ (obs [f])=0)
include T0
lemma read_HQ:φ (H Q)=0:=by
 simp only [Q,Hthree,map_sub,map_add,read_channel φ T0]
 norm_num [rchannel,rootCuts,rword,canon,best,rot,code]
lemma read_HK:φ (H K)=6*(Fintype.card ι:R)*φ K:=by
 simp only [K,Hsub,Hthree,map_sub,map_add,read_channel φ T0,read_word φ T0]
 norm_num [rchannel,rootCuts,rword,canon,best,rot,code] <;>ring
lemma read_cross:φ (crossH Q K)=4*φ S1-12*φ S2:=by
 have E:crossH (Q:Poly (Fin 3) ι) K=(commOut 0 1*crossD 0 1 Q K).trace+(commOut 0 2*crossD 0 2 Q K).trace+(commOut 1 2*crossD 1 2 Q K).trace:=by
  unfold crossH
  exact pair3 (fun a b:Fin 3=>(commOut a b*crossD a b (Q:Poly (Fin 3) ι) K).trace)
 rw [E,cross01_mat,cross02_mat,cross12_zero]
 simp only [mul_add,Matrix.trace_add,cross01_half,cross02_half,mul_zero,Matrix.trace_zero,map_add,map_sub,map_nsmul,map_zero,nsmul_eq_mul]
 norm_num <;>ring
theorem actual_D:φ (H D)=4*φ S1-12*φ S2+6*(Fintype.card ι:R)*φ D:=by
 rw [D,actual_H_product]
 simp only [map_add,map_mul,read_HQ φ T0,read_HK φ T0,read_cross φ T0,D]
 ring
#print axioms read_cross
#print axioms actual_D
end AdS5CFT4.Protected.L5Actual
