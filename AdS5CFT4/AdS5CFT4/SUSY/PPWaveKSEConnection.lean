import AdS5CFT4.SUSY.PPWaveKSEVolume
/-! Source BFHP rescaled five-form coefficients lam=μ/2
(Eq.8,12,13): Ω_u=lam(I+J), Ω_i=−lam Γ_+ Γ_i I_block.
The supercovariant derivative uses iΩ. The nilpotence and
bracket below are measured in the literal null Clifford
matrices, not stipulated integrability identities. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.PlaneWave
open Matrix BigOperators Dyon
def V(i:Trans):M32:=Sum.elim (fun _=>Avol) (fun _=>Svol) i
def W(i:Trans):M32:=Sum.elim (fun _=>Svol) (fun _=>Avol) i
def totalVol:M32:=Avol+Svol
lemma V_sq(i:Trans):V i*V i=1:=by cases i <;>simp [V,A_sq,S_sq]
lemma V_plus(i:Trans):V i*Lplus=Lplus*V i:=by cases i <;>simp [V,A_plus,S_plus]
lemma W_plus(i:Trans):W i*Lplus=Lplus*W i:=by cases i <;>simp [W,A_plus,S_plus]
lemma VW(i:Trans):V i*W i=W i*V i:=by
 rcases i with i|i
 · exact AS
 · exact AS.symm
lemma total_read(i:Trans):totalVol=V i+W i:=by cases i <;>simp [totalVol,V,W,add_comm]
lemma V_tr(i:Trans):V i*Tr i= -(Tr i*V i):=by
 rcases i with i|i
 · exact A_on_A i
 · exact S_on_S i
lemma W_tr(i:Trans):W i*Tr i=Tr i*W i:=by
 rcases i with i|i
 · exact S_on_A i
 · exact A_on_S i
def K(i:Trans):M32:=Lplus*Tr i
lemma K_plus(i:Trans):K i*Lplus=0:=by
 unfold K
 rw [mul_assoc,show Tr i*Lplus= -(Lplus*Tr i) by rw [plus_tr i,neg_neg],
 mul_neg,←mul_assoc,plus_nil,zero_mul,neg_zero]
lemma VK(i:Trans):V i*K i= -(K i*V i):=by
 unfold K
 rw [←mul_assoc,V_plus,mul_assoc,V_tr,mul_neg,←mul_assoc]
lemma WK(i:Trans):W i*K i=K i*W i:=by
 unfold K
 rw [←mul_assoc,W_plus,mul_assoc,W_tr,←mul_assoc]
def Ω(lam:ℝ)(i:Trans):M32:=(-lam:ℂ) • (K i*V i)
def U(lam:ℝ):M32:=(Complex.I*(lam:ℂ)) • totalVol
def A(lam:ℝ)(i:Trans):M32:=Complex.I • Ω lam i
def gravK(lam:ℝ)(i:Trans):M32:=(-2*(lam:ℂ)^2) • K i
lemma KΩzero(lam:ℝ)(i j:Trans):K i*Ω lam j=0:=by
 unfold Ω K
 rw [mul_smul_comm,←mul_assoc,show Lplus*Tr i*(Lplus*Tr j)=(Lplus*Tr i*Lplus)*Tr j by noncomm_ring]
 have H:Lplus*Tr i*Lplus=0:=K_plus i
 rw [H,zero_mul,zero_mul,smul_zero]
lemma ΩΩzero(lam:ℝ)(i j:Trans):Ω lam i*Ω lam j=0:=by
 unfold Ω
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [show (K i*V i)*(K j*V j)=K i*(V i*Lplus)*Tr j*V j by unfold K;noncomm_ring,V_plus]
 rw [show K i*(Lplus*V i)*Tr j*V j=(K i*Lplus)*V i*Tr j*V j by noncomm_ring,K_plus,zero_mul,zero_mul,zero_mul,smul_zero]
lemma A_A_zero(lam:ℝ)(i j:Trans):A lam i*A lam j=0:=by unfold A;rw [smul_mul_assoc,mul_smul_comm,smul_smul,ΩΩzero,smul_zero]
lemma grav_A_zero(lam:ℝ)(i j:Trans):gravK lam i*A lam j=0:=by
 unfold gravK A
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,KΩzero,smul_zero]
lemma comm_total(lam:ℝ)(i:Trans):totalVol*Ω lam i-Ω lam i*totalVol=(2*(lam:ℂ)) • K i:=by
 rw [total_read i]
 unfold Ω
 simp only [mul_smul_comm,smul_mul_assoc]
 calc
  _=(-lam:ℂ) • (-(K i*(V i*V i))+K i*(V i*W i))-
    (-lam:ℂ) • (K i*(V i*V i)+K i*(V i*W i)):=by
   have H:V i*(K i*V i)= -(K i*(V i*V i)):=by rw [←mul_assoc,VK,neg_mul,mul_assoc]
   have G:W i*(K i*V i)=K i*(V i*W i):=by rw [←mul_assoc,WK,mul_assoc,←VW]
   rw [add_mul,mul_add,H,G,mul_assoc,mul_assoc]
  _=_:=by rw [V_sq,mul_one];module
theorem measured_comm(lam:ℝ)(i:Trans):U lam*A lam i-A lam i*U lam=gravK lam i:=by
 unfold U A gravK
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
 rw [show Complex.I*(lam:ℂ)*Complex.I=Complex.I*(Complex.I*(lam:ℂ)) by ring,←smul_sub,comm_total,smul_smul]
 congr 1
 calc
  _=(Complex.I*Complex.I)*(2*(lam:ℂ)^2):=by ring
  _=_:=by rw [Complex.I_mul_I];ring
lemma K_even(i:Trans):evenOp (K i):=by
 have H(a b:I10):evenOp (g10 a*g10 b):=by
  unfold evenOp
  rw [←mul_assoc,chirality_anti10,neg_mul,mul_assoc,chirality_anti10,mul_neg,neg_neg,←mul_assoc]
 unfold K Lplus Tr
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,add_mul]
 exact evenSmul _ (evenAdd (H _ _) (H _ _))
lemma V_even(i:Trans):evenOp (V i):=by
 rcases i with i|i
 · change evenOp Avol;exact A_even
 · change evenOp Svol;exact S_even
lemma A_evenOp(lam:ℝ)(i:Trans):evenOp (A lam i):=
 evenSmul _ (evenSmul _ (evenMul (K_even i) (V_even i)))
lemma U_evenOp(lam:ℝ):evenOp (U lam):=evenSmul _ (evenAdd A_even S_even)
#print axioms ΩΩzero
#print axioms comm_total
#print axioms measured_comm
#print axioms A_evenOp
end AdS5CFT4.SUSY.IIBSpin.PlaneWave
