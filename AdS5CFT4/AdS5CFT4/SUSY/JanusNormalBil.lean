import AdS5CFT4.SUSY.JanusProjector
import AdS5CFT4.SUSY.ClassicalSYMBilinear
/-! Actual absence of a translation normal to the Janus
interface. Use original charge conjugation and four-gamma
transpose, not merely the abstract eight-dimensional count. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Janus
open Matrix ClassicalSYM
lemma g_charge(i:Fin 7):(g i)ᵀ*chargeC= -(chargeC*g i):=charge_intertwine (ji i)
lemma pair_charge(i j:Fin 7)(h:i≠j):(g i*g j)ᵀ*chargeC= -(chargeC*(g i*g j)):=by
 calc
  _=(g j)ᵀ*((g i)ᵀ*chargeC):=by rw [Matrix.transpose_mul,mul_assoc]
  _= -(((g j)ᵀ*chargeC)*g i):=by rw [g_charge i,mul_neg,←mul_assoc]
  _=chargeC*(g j*g i):=by rw [g_charge j,neg_mul,neg_neg,mul_assoc]
  _=_:=by rw [g_anti j i h.symm,mul_neg]
lemma pair_pair_comm(i j k l:Fin 7)(a:i≠k)(b:j≠k)(c:i≠l)(d:j≠l):
 (g i*g j)*(g k*g l)=(g k*g l)*(g i*g j):=by
 calc
  _=((g i*g j)*g k)*g l:=by noncomm_ring
  _=g k*((g i*g j)*g l):=by rw [←pair_comm k i j a.symm b.symm];noncomm_ring
  _=_:=by rw [←pair_comm l i j c.symm d.symm];noncomm_ring
lemma four_charge(i j k l:Fin 7)(h:i≠j)(H:k≠l)(a:i≠k)(b:j≠k)(c:i≠l)(d:j≠l):
 ((g i*g j)*(g k*g l))ᵀ*chargeC=chargeC*((g i*g j)*(g k*g l)):=by
 calc
  _=(g k*g l)ᵀ*((g i*g j)ᵀ*chargeC):=by rw [Matrix.transpose_mul,mul_assoc]
  _= -(((g k*g l)ᵀ*chargeC)*(g i*g j)):=by rw [pair_charge i j h,mul_neg,←mul_assoc]
  _=chargeC*((g k*g l)*(g i*g j)):=by rw [pair_charge k l H,neg_mul,neg_neg,mul_assoc]
  _=_:=by rw [pair_pair_comm i j k l a b c d]
lemma B1_charge:B1ᵀ*chargeC=chargeC*B1:=by
 rw [show B1=(g 0*g 1)*(g 2*g 3) by unfold B1 X triple;noncomm_ring]
 exact four_charge _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
lemma B2_charge:B2ᵀ*chargeC=chargeC*B2:=by
 rw [show B2=(g 0*g 4)*(g 5*g 6) by unfold B2 Y triple;noncomm_ring]
 exact four_charge _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
lemma P_charge(s c:ℝ):(P s c)ᵀ*chargeC=chargeC*P s c:=by
 unfold P
 rw [Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_smul,add_mul,smul_mul_assoc,smul_mul_assoc,
  B1_charge,B2_charge,mul_add,mul_smul_comm,mul_smul_comm]
lemma bil_transform(A B:M32)(u v:V32):
 bil (A*ᵥu) (A*ᵥv) B=bil u v (Aᵀ*B*A):=by
 unfold bil
 calc
  _=(B*ᵥ(A*ᵥv)) ⬝ᵥ (A*ᵥu):=dotProduct_comm _ _
  _=u ⬝ᵥ (Aᵀ*ᵥ(B*ᵥ(A*ᵥv))):=(Matrix.dotProduct_transpose_mulVec A u (B*ᵥ(A*ᵥv))).symm
  _=_:=by rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
theorem no_normal_translation(s c:ℝ)(h:s^2+c^2=1)(u v:V32)
 (hu:P s c*ᵥu=u)(hv:P s c*ᵥv=v):vectorBil u v (Sum.inl 3)=0:=by
 have H:(P s c)ᵀ*(chargeC*N)*P s c= -(chargeC*N):=by
  calc
   _=chargeC*(P s c*N)*P s c:=by
      rw [←mul_assoc,P_charge];noncomm_ring
   _= -(chargeC*N*(P s c*P s c)):=by rw [P_normal];noncomm_ring
   _= _:=by rw [P_square s c h,mul_one]
 have E:=bil_transform (P s c) (chargeC*N) u v
 rw [hu,hv,H] at E
 have J:bil u v (chargeC*N)= -bil u v (chargeC*N):=by
  simpa [bil,Matrix.neg_mulVec,dotProduct_neg] using E
 change bil u v (chargeC*N)=0
 linear_combination J/2
#print axioms P_charge
#print axioms no_normal_translation
end AdS5CFT4.SUSY.IIBSpin.Janus
