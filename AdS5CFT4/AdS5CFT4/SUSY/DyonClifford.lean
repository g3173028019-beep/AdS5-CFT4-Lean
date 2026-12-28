import AdS5CFT4.SUSY.RankWallCount

/-! The actual Lorentzian N=4 dimensional-reduction gaugino spin
algebra, in the convention E_i=F^{0i}=F_{i0}, B_i=F_{jk} (cyclic),
F_{iφ}=D_iφ. The single scalar Γ_φ is internal; no additional
physical spacetime coordinate is introduced. The inherited
supersymmetry variation δλ=½Γ_IΓ_J F^{IJ}ε is source input (KW,
hep-th/0604151 Eq.2.5). For E=sDφ, B=−cDφ the projector is derived
from the original electric, magnetic and scalar matrices. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.Dyon

def dix:Fin 6→I10:=![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr 0,Sum.inr 1]
def dg(i:Fin 6):M32:=g10 (dix i)
abbrev T:M32:=dg 0
abbrev X:M32:=dg 1
abbrev Y:M32:=dg 2
abbrev Z:M32:=dg 3
abbrev H:M32:=dg 4
abbrev W:M32:=dg 5

lemma dg_sq(i:Fin 6):dg i*dg i=if i=0 then -1 else 1:=by
 rw [dg,g10_sq]
 fin_cases i <;>norm_num [dix,sig10]
lemma dg_anti(i j:Fin 6)(h:i≠j):dg i*dg j= -(dg j*dg i):=by
 apply g10_anti
 intro E
 apply h
 fin_cases i <;>fin_cases j <;>simp [dix] at E ⊢
lemma dg_real(i:Fin 6):realOperator (dg i):=Majorana_Clifford (dix i)
lemma dg_chiral(i:Fin 6):chirality*dg i= -(dg i*chirality):=chirality_anti10 (dix i)
lemma spaceSq(i:Fin 6)(h:i≠0):dg i*dg i=1:=by rw [dg_sq,if_neg h]

def vol3:M32:=X*Y*Z
lemma vol3_swap(k:Fin 6)(h1:k≠1)(h2:k≠2)(h3:k≠3):
 vol3*dg k= -(dg k*vol3):=by
 unfold vol3
 calc
  _=X*Y*(Z*dg k):=by noncomm_ring
  _= -(X*(Y*dg k)*Z):=by rw [dg_anti 3 k h3.symm];noncomm_ring
  _=X*dg k*Y*Z:=by rw [dg_anti 2 k h2.symm];noncomm_ring
  _=_:=by rw [dg_anti 1 k h1.symm];noncomm_ring
lemma spatial_pair_sq(i j:Fin 6)(hi:i≠0)(hj:j≠0)(hij:i≠j):
 (dg i*dg j)*(dg i*dg j)= -1:=by
 rw [show (dg i*dg j)*(dg i*dg j)=dg i*(dg j*dg i)*dg j by noncomm_ring,
    dg_anti j i hij.symm,mul_neg,neg_mul,
    show dg i*(dg i*dg j)*dg j=(dg i*dg i)*(dg j*dg j) by noncomm_ring,
    spaceSq i hi,spaceSq j hj,one_mul]
lemma vol3_sq:vol3*vol3= -1:=by
 have comm:Z*(X*Y)=(X*Y)*Z:=by
  calc _=(Z*X)*Y:=by noncomm_ring
       _= -(X*(Z*Y)):=by rw [dg_anti 3 1 (by decide)];noncomm_ring
       _=_:=by rw [dg_anti 3 2 (by decide)];noncomm_ring
 unfold vol3
 rw [show X*Y*Z*(X*Y*Z)=(X*Y)*(Z*(X*Y))*Z by noncomm_ring,comm,
   show (X*Y)*(X*Y*Z)*Z=((X*Y)*(X*Y))*(Z*Z) by noncomm_ring,
   spatial_pair_sq 1 2 (by decide) (by decide) (by decide),spaceSq 3 (by decide),mul_one]

def electricP:M32:=H*T
def magneticP:M32:=H*vol3
def swapP:M32:=H*W

lemma electric_sq:electricP*electricP=1:=by
 unfold electricP
 rw [show H*T*(H*T)=H*(T*H)*T by noncomm_ring,
  dg_anti 0 4 (by decide),mul_neg,neg_mul,
  show H*(H*T)*T=(H*H)*(T*T) by noncomm_ring,
  spaceSq 4 (by decide),dg_sq 0,if_pos rfl,one_mul,neg_neg]
lemma magnetic_sq:magneticP*magneticP=1:=by
 unfold magneticP
 rw [show H*vol3*(H*vol3)=H*(vol3*H)*vol3 by noncomm_ring,
  vol3_swap 4 (by decide) (by decide) (by decide),mul_neg,neg_mul,
  show H*(H*vol3)*vol3=(H*H)*(vol3*vol3) by noncomm_ring,
  spaceSq 4 (by decide),vol3_sq,one_mul,neg_neg]
lemma swap_sq:swapP*swapP= -1:=spatial_pair_sq 4 5 (by decide) (by decide) (by decide)

lemma electric_magnetic_anti:electricP*magneticP= -(magneticP*electricP):=by
 unfold electricP magneticP
 calc
  _= -(T*vol3):=by
   rw [show H*T*(H*vol3)=H*(T*H)*vol3 by noncomm_ring,
     dg_anti 0 4 (by decide),mul_neg,neg_mul,←mul_assoc,spaceSq 4 (by decide),one_mul]
  _=vol3*T:=by rw [vol3_swap 0 (by decide) (by decide) (by decide)]
  _=_:=by
   rw [show H*vol3*(H*T)=H*(vol3*H)*T by noncomm_ring,
    vol3_swap 4 (by decide) (by decide) (by decide),mul_neg,neg_mul,←mul_assoc,spaceSq 4 (by decide),one_mul,neg_neg]
lemma electric_swap_anti:electricP*swapP= -(swapP*electricP):=by
 unfold electricP swapP
 calc
  _= -(T*W):=by
   rw [show H*T*(H*W)=H*(T*H)*W by noncomm_ring,
      dg_anti 0 4 (by decide),mul_neg,neg_mul,←mul_assoc,spaceSq 4 (by decide),one_mul]
  _= W*T:=by rw [dg_anti 0 5 (by decide),neg_neg]
  _=_:=by
   rw [show H*W*(H*T)=H*(W*H)*T by noncomm_ring,
    dg_anti 5 4 (by decide),mul_neg,neg_mul,←mul_assoc,spaceSq 4 (by decide),one_mul,neg_neg]
lemma magnetic_swap_anti:magneticP*swapP= -(swapP*magneticP):=by
 unfold magneticP swapP
 calc
  _= -(vol3*W):=by
   rw [show H*vol3*(H*W)=H*(vol3*H)*W by noncomm_ring,
    vol3_swap 4 (by decide) (by decide) (by decide),mul_neg,neg_mul,←mul_assoc,spaceSq 4 (by decide),one_mul]
  _= W*vol3:=by rw [vol3_swap 5 (by decide) (by decide) (by decide),neg_neg]
  _=_:=by
   rw [show H*W*(H*vol3)=H*(W*H)*vol3 by noncomm_ring,
    dg_anti 5 4 (by decide),mul_neg,neg_mul,←mul_assoc,spaceSq 4 (by decide),one_mul,neg_neg]

def dyonP(s c:ℝ):M32:=(s:ℂ) • electricP+(c:ℂ) • magneticP
theorem dyon_sq(s c:ℝ)(u:s^2+c^2=1):dyonP s c*dyonP s c=1:=by
 have uc:(s:ℂ)*(s:ℂ)+(c:ℂ)*(c:ℂ)=1:=by exact_mod_cast (by simpa [pow_two] using u)
 unfold dyonP
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,
  electric_sq,magnetic_sq,electric_magnetic_anti,smul_neg]
 simp only [smul_add,smul_neg,smul_smul]
 rw [mul_comm (s:ℂ) (c:ℂ)]
 calc
  _=((s:ℂ)*(s:ℂ)+(c:ℂ)*(c:ℂ)) • (1:M32):=by rw [add_smul];abel
  _=_:=by rw [uc,one_smul]
theorem dyon_swap_anti(s c:ℝ):dyonP s c*swapP= -(swapP*dyonP s c):=by
 unfold dyonP
 simp [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,electric_swap_anti,magnetic_swap_anti,smul_neg,neg_add,add_comm]
lemma dyon_real(s c:ℝ):realOperator (dyonP s c):=
 realOp_add (realOp_real_smul s _ (realOp_mul (dg_real 4) (dg_real 0)))
 (realOp_real_smul c _ (realOp_mul (dg_real 4) (realOp_mul (realOp_mul (dg_real 1) (dg_real 2)) (dg_real 3))))
lemma swap_real:realOperator swapP:=realOp_mul (dg_real 4) (dg_real 5)

def spatialΓ:Fin 3→M32:=![X,Y,Z]
def cycΓ:Fin 3→M32:=![Y*Z,Z*X,X*Y]
lemma spatial_vol(i:Fin 3):spatialΓ i*vol3=cycΓ i:=by
 fin_cases i
 · change X*(X*Y*Z)=Y*Z
   rw [show X*(X*Y*Z)=(X*X)*Y*Z by noncomm_ring,spaceSq 1 (by decide),one_mul]
 · change Y*(X*Y*Z)=Z*X
   rw [show Y*(X*Y*Z)=(Y*X)*Y*Z by noncomm_ring,dg_anti 2 1 (by decide),
    neg_mul,neg_mul,show X*Y*Y*Z=X*(Y*Y)*Z by noncomm_ring,spaceSq 2 (by decide),mul_one,
    dg_anti 1 3 (by decide),neg_neg]
 · change Z*(X*Y*Z)=X*Y
   rw [show Z*(X*Y*Z)=(Z*X)*Y*Z by noncomm_ring,dg_anti 3 1 (by decide),
    neg_mul,neg_mul,show X*Z*Y*Z=X*(Z*Y)*Z by noncomm_ring,dg_anti 3 2 (by decide),
    mul_neg,neg_mul,neg_neg,show X*(Y*Z)*Z=X*Y*(Z*Z) by noncomm_ring,
    spaceSq 3 (by decide),mul_one]
lemma time_spatial(i:Fin 3):T*spatialΓ i= -(spatialΓ i*T):=by
 fin_cases i
 · exact dg_anti 0 1 (by decide)
 · exact dg_anti 0 2 (by decide)
 · exact dg_anti 0 3 (by decide)
def reducedSpin(s c:ℝ)(i:Fin 3):M32:=
 (s:ℂ) • (T*spatialΓ i)-(c:ℂ) • cycΓ i+spatialΓ i*H
theorem variation_factor(s c:ℝ)(i:Fin 3):
 reducedSpin s c i=(spatialΓ i*H)*(1-dyonP s c):=by
 unfold reducedSpin dyonP electricP magneticP
 rw [←spatial_vol i,time_spatial i,mul_sub,mul_one,mul_add,mul_smul_comm,mul_smul_comm,
   show spatialΓ i*H*(H*T)=spatialΓ i*(H*H)*T by noncomm_ring,
   show spatialΓ i*H*(H*vol3)=spatialΓ i*(H*H)*vol3 by noncomm_ring,
   spaceSq 4 (by decide),mul_one]
 simp only [smul_neg]
 abel
#print axioms dyon_sq
#print axioms dyon_swap_anti
#print axioms variation_factor
end AdS5CFT4.SUSY.IIBSpin.Dyon
