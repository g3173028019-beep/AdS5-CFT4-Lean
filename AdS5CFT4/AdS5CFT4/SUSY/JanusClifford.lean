import AdS5CFT4.SUSY.DyonChiral
/-! Gaiotto-Witten planar supersymmetric Janus (0804.2907
§2.1.2). Literal source Clifford labels 3,4,5,6,7,8,9 in
the already calibrated ten-dimensional reduction. The six
scalar labels are internal. B0=Γ456789, B1=Γ3456,
B2=Γ3789 and their actual real Weyl algebra. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Janus
open Matrix BigOperators
open Dyon
def ji:Fin 7→I10:=![Sum.inl 3,Sum.inl 4,Sum.inr 0,Sum.inr 1,Sum.inr 2,Sum.inr 3,Sum.inr 4]
def g(i:Fin 7):M32:=g10 (ji i)
lemma g_sq(i:Fin 7):g i*g i=1:=by
 rw [g,g10_sq]
 fin_cases i <;>norm_num [ji,sig10]
lemma g_anti(i j:Fin 7)(h:i≠j):g i*g j= -(g j*g i):=by
 apply g10_anti
 intro H
 apply h
 fin_cases i <;>fin_cases j <;>simp [ji] at H ⊢
lemma g_real(i:Fin 7):realOperator (g i):=Majorana_Clifford (ji i)
lemma pair_even(i j:Fin 7):evenOp (g i*g j):=by
 unfold evenOp g
 rw [←mul_assoc,chirality_anti10,neg_mul,mul_assoc,chirality_anti10,mul_neg,neg_neg,←mul_assoc]
lemma pair_square(i j:Fin 7)(h:i≠j):(g i*g j)*(g i*g j)= -(1:M32):=by
 rw [show (g i*g j)*(g i*g j)=g i*(g j*g i)*g j by noncomm_ring,g_anti j i h.symm,mul_neg,neg_mul,
  show g i*(g i*g j)*g j=(g i*g i)*(g j*g j) by noncomm_ring,g_sq,g_sq,one_mul]
lemma pair_comm(i j k:Fin 7)(h:i≠j)(H:i≠k):g i*(g j*g k)=(g j*g k)*g i:=by
 rw [←mul_assoc,g_anti i j h,neg_mul,mul_assoc,g_anti i k H,mul_neg,neg_neg,←mul_assoc]
def triple(i j k:Fin 7):M32:=(g i*g j)*g k
lemma triple_square(i j k:Fin 7)(h:i≠j)(H:i≠k)(K:j≠k):
 triple i j k*triple i j k= -(1:M32):=by
 unfold triple
 rw [show (g i*g j*g k)*(g i*g j*g k)=(g i*g j)*(g k*(g i*g j))*g k by noncomm_ring,
  pair_comm k i j H.symm K.symm,
  show (g i*g j)*(g i*g j*g k)*g k=((g i*g j)*(g i*g j))*(g k*g k) by noncomm_ring,
  pair_square i j h,g_sq,mul_one]
lemma triple_anti(i j k l:Fin 7)(hi:l≠i)(hj:l≠j)(hk:l≠k):
 g l*triple i j k= -(triple i j k*g l):=by
 unfold triple
 rw [←mul_assoc,pair_comm l i j hi hj,mul_assoc,g_anti l k hk,mul_neg,←mul_assoc]
def X:M32:=triple 1 2 3
def Y:M32:=triple 4 5 6
abbrev N:M32:=g 0
lemma Xsq:X*X= -(1:M32):=triple_square 1 2 3 (by decide) (by decide) (by decide)
lemma Ysq:Y*Y= -(1:M32):=triple_square 4 5 6 (by decide) (by decide) (by decide)
lemma NX:N*X= -(X*N):=triple_anti 1 2 3 0 (by decide) (by decide) (by decide)
lemma NY:N*Y= -(Y*N):=triple_anti 4 5 6 0 (by decide) (by decide) (by decide)
lemma XY:X*Y= -(Y*X):=by
 have A:g 1*Y= -(Y*g 1):=triple_anti 4 5 6 1 (by decide) (by decide) (by decide)
 have B:g 2*Y= -(Y*g 2):=triple_anti 4 5 6 2 (by decide) (by decide) (by decide)
 have C:g 3*Y= -(Y*g 3):=triple_anti 4 5 6 3 (by decide) (by decide) (by decide)
 unfold X triple
 calc
  _=g 1*g 2*(g 3*Y):=by noncomm_ring
  _= -(g 1*(g 2*Y)*g 3):=by rw [C];noncomm_ring
  _=(g 1*Y)*g 2*g 3:=by rw [B];noncomm_ring
  _=_:=by rw [A];noncomm_ring
def B0:M32:=X*Y
def B1:M32:=N*X
def B2:M32:=N*Y
lemma B0sq:B0*B0= -(1:M32):=by
 unfold B0
 rw [show X*Y*(X*Y)=X*(Y*X)*Y by noncomm_ring,
  show Y*X= -(X*Y) by rw [XY,neg_neg],mul_neg,neg_mul,
  show X*(X*Y)*Y=(X*X)*(Y*Y) by noncomm_ring,Xsq,Ysq,neg_mul,mul_neg,neg_neg,one_mul]
lemma B1sq:B1*B1=1:=by
 unfold B1
 rw [show N*X*(N*X)=N*(X*N)*X by noncomm_ring,
  show X*N= -(N*X) by rw [NX,neg_neg],mul_neg,neg_mul,
  show N*(N*X)*X=(N*N)*(X*X) by noncomm_ring,g_sq,Xsq,one_mul,neg_neg]
lemma B2sq:B2*B2=1:=by
 unfold B2
 rw [show N*Y*(N*Y)=N*(Y*N)*Y by noncomm_ring,
  show Y*N= -(N*Y) by rw [NY,neg_neg],mul_neg,neg_mul,
  show N*(N*Y)*Y=(N*N)*(Y*Y) by noncomm_ring,g_sq,Ysq,one_mul,neg_neg]
lemma B12:B1*B2= -B0:=by
 unfold B1 B2 B0
 rw [show N*X*(N*Y)=N*(X*N)*Y by noncomm_ring,
  show X*N= -(N*X) by rw [NX,neg_neg],mul_neg,neg_mul,←mul_assoc,g_sq,one_mul]
lemma B21:B2*B1=B0:=by
 unfold B2 B1 B0
 rw [show N*Y*(N*X)=N*(Y*N)*X by noncomm_ring,
  show Y*N= -(N*Y) by rw [NY,neg_neg],mul_neg,neg_mul,←mul_assoc,g_sq,one_mul,
  show Y*X= -(X*Y) by rw [XY,neg_neg],neg_neg]
lemma B01:B0*B1=B2:=by
 rw [←B21,mul_assoc,B1sq,mul_one]
lemma B02:B0*B2= -B1:=by
 have H:B0= -(B1*B2):=by rw [B12,neg_neg]
 rw [H,neg_mul,mul_assoc,B2sq,mul_one]
lemma B10:B1*B0= -B2:=by
 rw [←B21,←mul_assoc,B12,neg_mul,B01]
lemma B20:B2*B0=B1:=by
 rw [←B21,←mul_assoc,B2sq,one_mul]
lemma B1N:B1*N= -(N*B1):=by
 unfold B1
 rw [mul_assoc,show X*N= -(N*X) by rw [NX,neg_neg],mul_neg]
lemma B2N:B2*N= -(N*B2):=by
 unfold B2
 rw [mul_assoc,show Y*N= -(N*Y) by rw [NY,neg_neg],mul_neg]
lemma even_B1:evenOp B1:=by
 rw [show B1=(g 0*g 1)*(g 2*g 3) by unfold B1 X triple;noncomm_ring]
 exact evenMul (pair_even 0 1) (pair_even 2 3)
lemma even_B2:evenOp B2:=by
 rw [show B2=(g 0*g 4)*(g 5*g 6) by unfold B2 Y triple;noncomm_ring]
 exact evenMul (pair_even 0 4) (pair_even 5 6)
lemma even_B0:evenOp B0:=by rw [←B21];exact evenMul even_B2 even_B1
lemma real_B1:realOperator B1:=realOp_mul (g_real 0) (realOp_mul (realOp_mul (g_real 1) (g_real 2)) (g_real 3))
lemma real_B2:realOperator B2:=realOp_mul (g_real 0) (realOp_mul (realOp_mul (g_real 4) (g_real 5)) (g_real 6))
lemma real_B0:realOperator B0:=by rw [←B21];exact realOp_mul real_B2 real_B1
def wallVolume:M32:=(GA 0*GA 1)*(GA 2*GA 3)
lemma orientation:wallVolume*B0=chirality:=by
 rw [←volume_chirality]
 unfold wallVolume B0 X Y triple g ji va vs
 change _=_
 noncomm_ring
lemma wallVolume_chiral(v:V32)(h:chirality*ᵥ v=v):wallVolume*ᵥ v= -(B0*ᵥ v):=by
 have H:wallVolume= -(chirality*B0):=by
  rw [←orientation,mul_assoc,B0sq,mul_neg,mul_one,neg_neg]
 rw [H,Matrix.neg_mulVec,show chirality*B0=B0*chirality from even_B0,←Matrix.mulVec_mulVec,h]
#print axioms B0sq
#print axioms B01
#print axioms B02
#print axioms wallVolume_chiral
end AdS5CFT4.SUSY.IIBSpin.Janus
