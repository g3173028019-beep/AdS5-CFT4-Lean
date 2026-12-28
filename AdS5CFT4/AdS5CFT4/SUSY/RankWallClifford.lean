import AdS5CFT4.SUSY.SurfaceSUSYCount
/-! Flat D3-D5 interface at x³=0 with three active Hermitian
scalar residues, in the physical Lorentzian N=4 SYM reduction
convention. The normal and triplet scalar Clifford generators
are Γ₃,Γ₅,Γ₆,Γ₇ (actual GA3, GS0, GS1, GS2). Internal
Clifford labels are not additional SYM physical coordinates.
The Hermitian field-strength convention is Fij=−i[Φi,Φj].
The rank-jump pole solves ∂₃Φi=i[Φj,Φk] so its gaugino
coefficient is Γ₃Γi−ΓjΓk. The exact four-gamma
factor applies to the finite-color variation, not just one spinor.
-/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.RankWall

def wallIx:Fin 5→I10:=![Sum.inl 3,Sum.inr 0,Sum.inr 1,Sum.inr 2,Sum.inl 2]
def W(i:Fin 5):M32:=g10 (wallIx i)
abbrev N:M32:=W 0
abbrev A:M32:=W 1
abbrev B:M32:=W 2
abbrev C:M32:=W 3
abbrev X:M32:=W 4
lemma w_sq(i:Fin 5):W i*W i=1:=by
 rw [W,g10_sq]
 fin_cases i <;>norm_num [wallIx,sig10]
lemma w_anti(i j:Fin 5)(H:i≠j):W i*W j= -(W j*W i):=by
 apply g10_anti
 intro E
 apply H
 fin_cases i <;>fin_cases j <;>simp [wallIx] at E ⊢
lemma w_real(i:Fin 5):realOperator (W i):=Majorana_Clifford (wallIx i)
lemma wp_square(i j:Fin 5)(H:i≠j):(W i*W j)*(W i*W j)= -1:=by
 rw [show (W i*W j)*(W i*W j)=W i*(W j*W i)*W j by noncomm_ring,
   w_anti j i H.symm,mul_neg,neg_mul,show W i*(W i*W j)*W j=(W i*W i)*(W j*W j) by noncomm_ring,
   w_sq,w_sq,one_mul]
lemma w_pair_comm(i j k:Fin 5)(h:i≠j)(hk:i≠k):W i*(W j*W k)=(W j*W k)*W i:=by
 rw [←mul_assoc,w_anti i j h,neg_mul,mul_assoc,w_anti i k hk,mul_neg,neg_neg,←mul_assoc]

def wallH:M32:=(N*A)*(B*C)
lemma wallH_cyc1:wallH=(N*B)*(C*A):=by
 unfold wallH
 calc
  _=N*(A*B)*C:=by noncomm_ring
  _= -(N*B*A*C):=by rw [w_anti 1 2 (by decide)];noncomm_ring
  _= -(N*B*(A*C)):=by noncomm_ring
  _=N*B*(C*A):=by rw [w_anti 1 3 (by decide)];noncomm_ring
  _=_:=by noncomm_ring
lemma wallH_cyc2:wallH=(N*C)*(A*B):=by
 unfold wallH
 calc
  _=N*(A*(B*C)):=by noncomm_ring
  _=N*(A*(-(C*B))):=by rw [w_anti 2 3 (by decide)]
  _= -(N*(A*C)*B):=by noncomm_ring
  _=_:=by rw [w_anti 1 3 (by decide)];noncomm_ring

def scalarΓ:Fin 3→M32:=![A,B,C]
def prefΓ(i:Fin 3):M32:=N*scalarΓ i
def cyclicPair:Fin 3→M32:=![B*C,C*A,A*B]
lemma pref_square(i:Fin 3):prefΓ i*prefΓ i= -(1:M32):=by
 fin_cases i
 · exact wp_square 0 1 (by decide)
 · exact wp_square 0 2 (by decide)
 · exact wp_square 0 3 (by decide)
lemma prefH(i:Fin 3):prefΓ i*wallH= -(cyclicPair i):=by
 fin_cases i
 · change (N*A)*((N*A)*(B*C))= -(B*C)
   rw [←mul_assoc,wp_square 0 1 (by decide),neg_mul,one_mul]
 · change (N*B)*wallH= -(C*A)
   rw [wallH_cyc1,←mul_assoc,wp_square 0 2 (by decide),neg_mul,one_mul]
 · change (N*C)*wallH= -(A*B)
   rw [wallH_cyc2,←mul_assoc,wp_square 0 3 (by decide),neg_mul,one_mul]
theorem variation_factor(i:Fin 3):prefΓ i-cyclicPair i=prefΓ i*(1+wallH):=by
 rw [mul_add,mul_one,prefH,sub_eq_add_neg]
lemma prefGamma_normal(i:Fin 3):prefΓ i*N= -(scalarΓ i):=by
 have Wn(j:Fin 5)(h:j≠0):N*W j*N= -(W j):=by
  rw [mul_assoc,w_anti j 0 h,mul_neg,←mul_assoc,w_sq 0,one_mul]
 fin_cases i
 · exact Wn 1 (by decide)
 · exact Wn 2 (by decide)
 · exact Wn 3 (by decide)

lemma Hnormal_anti:wallH*N= -(N*wallH):=by
 unfold wallH
 calc
  _=(N*A)*((B*C)*N):=by noncomm_ring
  _=(N*A)*(N*(B*C)):=by rw [←w_pair_comm 0 2 3 (by decide) (by decide)]
  _=(N*(A*N))*(B*C):=by noncomm_ring
  _= -((N*(N*A))*(B*C)):=by rw [w_anti 1 0 (by decide)];noncomm_ring
  _=_:=by noncomm_ring
lemma outside_comm(j:I10)(h0:j≠wallIx 0)(h1:j≠wallIx 1)(h2:j≠wallIx 2)(h3:j≠wallIx 3):
 wallH*g10 j=g10 j*wallH:=by
 have E(i:Fin 5)(hi:j≠wallIx i):g10 j*W i= -(W i*g10 j):=g10_anti hi
 have P:g10 j*(N*A)=(N*A)*g10 j:=by
  rw [←mul_assoc,E 0 h0,neg_mul,mul_assoc,E 1 h1,mul_neg,neg_neg,←mul_assoc]
 have Q:g10 j*(B*C)=(B*C)*g10 j:=by
  rw [←mul_assoc,E 2 h2,neg_mul,mul_assoc,E 3 h3,mul_neg,neg_neg,←mul_assoc]
 rw [wallH, mul_assoc,←Q,←mul_assoc,←P,mul_assoc]
lemma Hparallel_comm(j:Fin 5)(h:j≠3)(hr:j≠4):
 wallH*GA j=GA j*wallH:=by
 change wallH*g10 (Sum.inl j)=g10 (Sum.inl j)*wallH
 exact outside_comm (Sum.inl j) (by simpa [wallIx] using h)
   (by simp [wallIx]) (by simp [wallIx]) (by simp [wallIx])

lemma Hsquare:wallH*wallH=1:=by
 have E:(B*C)*(N*A)=(N*A)*(B*C):=by
  calc
   _=((B*C)*N)*A:=by noncomm_ring
   _=(N*(B*C))*A:=by rw [←w_pair_comm 0 2 3 (by decide) (by decide)]
   _=N*((B*C)*A):=by noncomm_ring
   _=N*(A*(B*C)):=by rw [←w_pair_comm 1 2 3 (by decide) (by decide)]
   _=_:=by noncomm_ring
 unfold wallH
 rw [show (N*A*(B*C))*(N*A*(B*C))=(N*A)*((B*C)*(N*A))*(B*C) by noncomm_ring,E,
  show (N*A)*(N*A*(B*C))*(B*C)=((N*A)*(N*A))*((B*C)*(B*C)) by noncomm_ring,
  wp_square 0 1 (by decide),wp_square 2 3 (by decide),neg_mul,mul_neg,neg_neg,one_mul]
lemma Hreal:realOperator wallH:=realOp_mul (realOp_mul (w_real 0) (w_real 1)) (realOp_mul (w_real 2) (w_real 3))

def wallSwap:M32:=N*X
lemma swap_sq:wallSwap*wallSwap= -1:=wp_square 0 4 (by decide)
lemma Hswap_anti:wallH*wallSwap= -(wallSwap*wallH):=by
 rw [wallSwap,←mul_assoc,Hnormal_anti,neg_mul,mul_assoc]
 change -(N*(wallH*GA 2))= -(N*GA 2*wallH)
 rw [Hparallel_comm 2 (by decide) (by decide),←mul_assoc]
lemma swap_real:realOperator wallSwap:=realOp_mul (w_real 0) (w_real 4)

#print axioms variation_factor
#print axioms prefGamma_normal
#print axioms Hsquare
#print axioms Hswap_anti
end AdS5CFT4.SUSY.IIBSpin.RankWall
