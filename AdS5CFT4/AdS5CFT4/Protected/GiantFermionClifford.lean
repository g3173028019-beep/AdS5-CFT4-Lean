import AdS5CFT4.SUSY.SchurIIBMajoranaRRDoublet
import AdS5CFT4.SUSY.SchurGiantKappaVolume

/-! Maximal spherical giant in Lorentz signature. The unit
 orthonormal tangent coframe has one AdS time leg and three
 S5 tangent legs; the remaining two sphere legs are its normal
 plane. We use the same real Majorana-compatible 32x32 product
 Clifford representation and RR orientation as the independently
 verified IIB KSE, and the actual oriented giant D3 volume. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFermion
open Matrix Finset
open AdS5CFT4.SUSY.IIBSpin
open scoped Classical

def T:M32:=GA 0
def S(i:Fin 5):M32:=GS i
def tLower:M32:=-T

def vol4:M32:=tLower*S 0*S 1*S 2

def normalB:M32:=S 3*S 4

def upperT(a:Fin 4):M32:=Fin.cases T (fun i:Fin 3=>S (Fin.castLE (by decide:3≤5) i)) a

def lowerT(a:Fin 4):M32:=Fin.cases tLower (fun i:Fin 3=>S (Fin.castLE (by decide:3≤5) i)) a

lemma T_sq:T*T= -(1:M32):=by simpa [T,g10,sig10] using g10_sq (Sum.inl (0:Fin 5))
lemma S_sq(i:Fin 5):S i*S i=1:=by simpa [S,g10,sig10] using g10_sq (Sum.inr i)
lemma T_S_anti(i:Fin 5):T*S i= -(S i*T):=by
 exact (by simpa only [T,S,g10,Sum.elim_inl,Sum.elim_inr] using (g10_anti (show (Sum.inl (0:Fin 5):I10)≠Sum.inr i from Sum.inl_ne_inr)))
lemma S_anti{i j:Fin 5}(h:i≠j):S i*S j= -(S j*S i):=by
 exact (by simpa only [S,g10,Sum.elim_inr] using (g10_anti (show (Sum.inr i:I10)≠Sum.inr j from fun e=>h (Sum.inr.inj e))))

lemma va_T:va*T=T*va:=by
 rw [aVolume,T,GA,oddA]
 simp [Matrix.fromBlocks_multiply,smul_mul_assoc,mul_smul_comm]
lemma vs_T:vs*T= -(T*vs):=by
 rw [sVolume,T,GA,oddA]
 simp [Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg,smul_mul_assoc,mul_smul_comm,neg_smul]
lemma va_S(i:Fin 5):va*S i= -(S i*va):=by
 rw [aVolume,S,GS,oddS]
 simp [Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I]
lemma vs_S(i:Fin 5):vs*S i=S i*vs:=by
 rw [sVolume,S,GS,oddS]
 simp [Matrix.fromBlocks_multiply,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I]

lemma volume3_square:(S 0*S 1*S 2)*(S 0*S 1*S 2)= -(1:M32):=by
 have E01:=S_anti (by decide:(0:Fin 5)≠1)
 have E02:=S_anti (by decide:(0:Fin 5)≠2)
 have E12:=S_anti (by decide:(1:Fin 5)≠2)
 calc
  _=S 0*S 1*(S 2*S 0)*S 1*S 2:=by noncomm_ring
  _= -(S 0*(S 1*S 0)*S 2*S 1*S 2):=by rw [S_anti (by decide:(2:Fin 5)≠0)];noncomm_ring
  _=S 0*S 0*S 1*(S 2*S 1)*S 2:=by rw [S_anti (by decide:(1:Fin 5)≠0)];noncomm_ring
  _= -((S 0*S 0)*(S 1*S 1)*(S 2*S 2)):=by rw [S_anti (by decide:(2:Fin 5)≠1)];noncomm_ring
  _=_:=by rw [S_sq,S_sq,S_sq,one_mul,one_mul]

lemma normalB_square:normalB*normalB= -(1:M32):=by
 unfold normalB
 rw [show (S 3*S 4)*(S 3*S 4)=S 3*(S 4*S 3)*S 4 by noncomm_ring,S_anti (by decide:(4:Fin 5)≠3)]
 rw [mul_neg,neg_mul,←mul_assoc,S_sq,one_mul,S_sq]

lemma vol4_square:vol4*vol4= -(1:M32):=by
 let U:=S 0*S 1*S 2
 have H:T*U= -(U*T):=by
  unfold U;rw [show T*(S 0*S 1*S 2)=T*S 0*S 1*S 2 by noncomm_ring,T_S_anti 0]
  calc _= -(S 0*(T*S 1)*S 2):=by noncomm_ring
       _=S 0*S 1*(T*S 2):=by rw [T_S_anti 1];noncomm_ring
       _=_:=by rw [T_S_anti 2];noncomm_ring
 change ((-T)*S 0*S 1*S 2)*((-T)*S 0*S 1*S 2)=_
 calc _=(T*U)*(T*U):=by unfold U;noncomm_ring
      _= -(T*T*(U*U)):=by rw [show (T*U)*(T*U)=(T*(U*T))*U by noncomm_ring,show U*T= -(T*U) by rw [H,neg_neg]];noncomm_ring
      _=_:=by rw [T_sq,volume3_square,neg_mul,mul_neg,neg_neg,one_mul]

lemma maximal_volume_vs:vol4*vs=T*normalB:=by
 unfold vol4 tLower vs normalB
 change (-T*S 0*S 1*S 2)*(S 0*S 1*S 2*S 3*S 4)=_
 calc _= -T*((S 0*S 1*S 2)*(S 0*S 1*S 2))*(S 3*S 4):=by noncomm_ring
      _=_:=by rw [volume3_square];noncomm_ring

lemma va_square:va*va= -(1:M32):=by
 rw [aVolume]
 simp [Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg,Matrix.fromBlocks_one,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I]
 ext i j; rcases i with i|i <;>rcases j with j|j <;>simp [Matrix.one_apply]
lemma vs_square:vs*vs=1:=by
 rw [sVolume]
 simp [Matrix.fromBlocks_multiply,Matrix.fromBlocks_one,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I]
lemma vs_on_positive(v:V32)(h:chirality *ᵥ v=v):vs *ᵥ v= -(va *ᵥ v):=by
 have H:=congrArg (fun x:V32=>va *ᵥ x) h
 rw [Matrix.mulVec_mulVec,←volume_chirality,←mul_assoc,va_square,neg_mul,one_mul,Matrix.neg_mulVec] at H
 have E:=congrArg Neg.neg H
 simpa using E

/-- The actual pullback RR slash uses inverse induced Lorentz
 metric in the derivative contraction, hence T with −T for time. -/
def RRSlash(f:ℝ):M32:=(f:ℂ) • (va+vs)
def contractedRR(f:ℝ):M32:=(1/16:ℂ) • ∑a:Fin 4,upperT a*RRSlash f*lowerT a

lemma rr_time(f:ℝ):T*RRSlash f*tLower=(f:ℂ) • (va-vs):=by
 unfold RRSlash tLower
 rw [mul_smul_comm,smul_mul_assoc]
 apply congrArg (fun X:M32=>(f:ℂ) • X)
 rw [mul_add,←va_T,show T*vs= -(vs*T) by rw [vs_T,neg_neg]]
 calc _= -(va*(T*T))+vs*(T*T):=by noncomm_ring
      _=_:=by rw [T_sq];noncomm_ring
lemma rr_space(f:ℝ)(i:Fin 5):S i*RRSlash f*S i=(f:ℂ) • (-va+vs):=by
 unfold RRSlash
 rw [mul_smul_comm,smul_mul_assoc]
 apply congrArg (fun X:M32=>(f:ℂ) • X)
 rw [mul_add,show S i*va= -(va*S i) by rw [va_S,neg_neg],←vs_S]
 calc _= -va*(S i*S i)+vs*(S i*S i):=by noncomm_ring
      _=_:=by rw [S_sq,mul_one,mul_one]

theorem measured_RR_contraction(f:ℝ):contractedRR f=( (f/8:ℝ):ℂ) • (-va+vs):=by
 unfold contractedRR
 simp only [Fin.sum_univ_four]
 change (1/16:ℂ) • (T*RRSlash f*tLower+S 0*RRSlash f*S 0+S 1*RRSlash f*S 1+S 2*RRSlash f*S 2)=_
 simp only [rr_time,rr_space]
 push_cast
 module

/-- On the genuine positive Weyl spinor the contracted five-form is
 -f/4 times the AdS volume, before the kappa-doublet projection. -/
theorem contracted_RR_Weyl(f:ℝ)(v:V32)(h:chirality *ᵥ v=v):
 contractedRR f *ᵥ v=((-f/4:ℝ):ℂ) • (va *ᵥ v):=by
 rw [measured_RR_contraction,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.neg_mulVec,vs_on_positive v h]
 push_cast
 module

#print axioms vol4_square
#print axioms normalB_square
#print axioms maximal_volume_vs
#print axioms measured_RR_contraction
#print axioms contracted_RR_Weyl
end AdS5CFT4.Protected.GiantFermion
