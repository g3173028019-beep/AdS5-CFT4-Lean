import AdS5CFT4.SUSY.STUBPSGauginoSeed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The literal source Eq.6 angular generators, in the same actual
5d Clifford representation. Derive the two angle-dependent
connections by an exact trig/Clifford conjugation, not a path-order
assumption. This is the reduced local S³ chart (θ,φ,ψ), not a
global spin-frame atlas or an independent derivation of all δψ. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.STUBPS
open AdS5CFT4.SUSY.SchurKK

def Aang:M:=J*R*Γ 2
def Bang:M:=Γ 2*Γ 3
def Cang:M:=J*R*Γ 4
def Dang:M:=J*R*Γ 3
def Eang:M:=Γ 2*Γ 4

lemma pair_comm(i j l:Fin 5)(hi:i≠l)(hj:j≠l):
 (Γ i*Γ j)*Γ l=Γ l*(Γ i*Γ j):=by
 rw [mul_assoc,gamma_anti hj,mul_neg,←mul_assoc,gamma_anti hi,neg_mul,neg_neg,mul_assoc]
lemma JR_comm(i:Fin 5)(h0:i≠0)(h1:i≠1):J*R*Γ i=Γ i*(J*R):=
 pair_comm 0 1 i h0.symm h1.symm
lemma JR_sq:(J*R)*(J*R)= -1:=by
 rw [show (J*R)*(J*R)=J*(R*J)*R by noncomm_ring,
   show R*J= -(J*R) from gamma_anti (i:=1) (j:=0) (by decide),
   mul_neg,neg_mul,show J*(J*R)*R=(J*J)*(R*R) by noncomm_ring,J_sq,R_sq,mul_one]

lemma triple_prod(i j:Fin 5)(h0:i≠0)(h1:i≠1):
 (J*R*Γ i)*(J*R*Γ j)= -(Γ i*Γ j):=by
 rw [show (J*R*Γ i)*(J*R*Γ j)=(J*R)*(Γ i*(J*R))*Γ j by noncomm_ring,
  ←JR_comm i h0 h1,show (J*R)*(J*R*Γ i)*Γ j=((J*R)*(J*R))*(Γ i*Γ j) by noncomm_ring,
  JR_sq,neg_mul,one_mul]
lemma Aang_sq:Aang*Aang= -1:=by rw [Aang,triple_prod 2 2 (by decide) (by decide),gamma_square]
lemma Cang_sq:Cang*Cang= -1:=by rw [Cang,triple_prod 4 4 (by decide) (by decide),gamma_square]
lemma Bang_sq:Bang*Bang= -1:=by
 unfold Bang
 rw [show (Γ 2*Γ 3)*(Γ 2*Γ 3)=Γ 2*(Γ 3*Γ 2)*Γ 3 by noncomm_ring,
  gamma_anti (i:=3) (j:=2) (by decide),mul_neg,neg_mul,
  show Γ 2*(Γ 2*Γ 3)*Γ 3=(Γ 2*Γ 2)*(Γ 3*Γ 3) by noncomm_ring,gamma_square,gamma_square,mul_one]
lemma AB:Aang*Bang=Dang:=by
 unfold Aang Bang Dang
 rw [show (J*R*Γ 2)*(Γ 2*Γ 3)=(J*R)*(Γ 2*Γ 2)*Γ 3 by noncomm_ring,gamma_square,mul_one]
lemma BA:Bang*Aang= -Dang:=by
 unfold Bang Aang Dang
 calc
  _=Γ 2*(Γ 3*(J*R))*Γ 2:=by noncomm_ring
  _=(J*R)*(Γ 2*Γ 3)*Γ 2:=by
   rw [←JR_comm 3 (by decide) (by decide),←mul_assoc,←JR_comm 2 (by decide) (by decide),mul_assoc]
   noncomm_ring
  _=(J*R)*Γ 2*(Γ 3*Γ 2):=by noncomm_ring
  _= -((J*R)*(Γ 2*Γ 2)*Γ 3):=by rw [gamma_anti (i:=3) (j:=2) (by decide)];noncomm_ring
  _=_:=by rw [gamma_square,mul_one]
lemma AC:Aang*Cang= -Eang:=triple_prod 2 4 (by decide) (by decide)
lemma CA:Cang*Aang=Eang:=by
 rw [Cang,Aang,triple_prod 4 2 (by decide) (by decide),gamma_anti (i:=4) (j:=2) (by decide),neg_neg,Eang]
lemma BC:Bang*Cang=Cang*Bang:=by
 unfold Bang Cang
 calc
  _=Γ 2*(Γ 3*(J*R))*Γ 4:=by noncomm_ring
  _=(J*R)*(Γ 2*Γ 3)*Γ 4:=by
   rw [←JR_comm 3 (by decide) (by decide),←mul_assoc,←JR_comm 2 (by decide) (by decide),mul_assoc]
   noncomm_ring
  _=_:=by rw [mul_assoc (J*R) (Γ 2*Γ 3) (Γ 4),pair_comm 2 3 4 (by decide) (by decide),←mul_assoc]
lemma Jtriple(i:Fin 5)(h0:i≠0)(h1:i≠1):J*(J*R*Γ i)=(J*R*Γ i)*J:=by
 calc
  _=R*Γ i:=by rw [show J*(J*R*Γ i)=(J*J)*R*Γ i by noncomm_ring,J_sq,one_mul]
  _=_:=by
   rw [mul_assoc,show Γ i*J= -(J*Γ i) from gamma_anti h0,mul_neg,
    show J*R*(J*Γ i)=J*(R*J)*Γ i by noncomm_ring,
    show R*J= -(J*R) from gamma_anti (i:=1) (j:=0) (by decide),mul_neg,neg_mul,neg_neg,
    show J*(J*R)*Γ i=(J*J)*R*Γ i by noncomm_ring,J_sq,one_mul]
lemma Rtriple(i:Fin 5)(h0:i≠0)(h1:i≠1):R*(J*R*Γ i)=(J*R*Γ i)*R:=by
 calc
  _= -(J*Γ i):=by
   rw [show R*(J*R*Γ i)=(R*J)*R*Γ i by noncomm_ring,
    show R*J= -(J*R) from gamma_anti (i:=1) (j:=0) (by decide),neg_mul,neg_mul,
    show J*R*R*Γ i=J*(R*R)*Γ i by noncomm_ring,R_sq,mul_one]
  _=_:=by rw [mul_assoc,show Γ i*R= -(R*Γ i) from gamma_anti h1,mul_neg,
   show J*R*(R*Γ i)=J*(R*R)*Γ i by noncomm_ring,R_sq,mul_one]

def rot (A:M)(t:ℝ):M:=Real.cos (t/2) • (1:M)+Real.sin (t/2) • A
lemma rot_comm {A B:M}(h:A*B=B*A)(t:ℝ):rot A t*B=B*rot A t:=by
 simp [rot,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,h]
lemma rot_neg_sq {A:M}(h:A*A= -1):(-A)*(-A)= -1:=by rwa [neg_mul_neg]
lemma rot_neg_comm {A B:M}(h:A*B=B*A)(t:ℝ):rot (-A) t*B=B*rot (-A) t:=by
 apply rot_comm
 rw [neg_mul,mul_neg,h]

lemma turn_intertwine (A B:M)(sq:A*A= -1)(anti:A*B= -(B*A))(t:ℝ):
 rot (-A) t*B=(Real.cos t • B-Real.sin t • (A*B))*rot (-A) t:=by
 have ba:B*A= -(A*B):=by rw [anti,neg_neg]
 have aba:A*B*A=B:=by rw [mul_assoc,ba,mul_neg,←mul_assoc,sq,neg_mul,one_mul,neg_neg]
 have hc:Real.cos t*Real.cos (t/2)+Real.sin t*Real.sin (t/2)=Real.cos (t/2):=by
  rw [←Real.cos_sub];congr 1;ring
 have hs:Real.cos t*Real.sin (t/2)-Real.sin t*Real.cos (t/2)= -Real.sin (t/2):=by
  rw [mul_comm (Real.cos t),mul_comm (Real.sin t),←Real.sin_sub,
    show t/2-t= -(t/2) by ring,Real.sin_neg]
 calc
  _=Real.cos (t/2) • B-Real.sin (t/2) • (A*B):=by simp [rot,add_mul,Matrix.smul_mul,smul_neg,sub_eq_add_neg]
  _=(Real.cos t*Real.cos (t/2)+Real.sin t*Real.sin (t/2)) • B+
    (Real.cos t*Real.sin (t/2)-Real.sin t*Real.cos (t/2)) • (A*B):=by
      rw [hc,hs,neg_smul,sub_eq_add_neg]
  _=_:=by
   unfold rot
   simp only [sub_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_one,mul_neg,
     ba,aba,smul_neg,add_smul,sub_smul]
   rw [mul_comm (Real.cos t) (Real.cos (t/2)),mul_comm (Real.sin t) (Real.sin (t/2)),
     mul_comm (Real.cos t) (Real.sin (t/2)),mul_comm (Real.sin t) (Real.cos (t/2))]
   abel

theorem angular_phi_transport(t:ℝ):
 rot (-Aang) t*Bang=(Real.cos t • Bang-Real.sin t • Dang)*rot (-Aang) t:=by
 rw [←AB]
 exact turn_intertwine _ _ Aang_sq (by rw [AB,BA,neg_neg]) _
theorem angular_psi_transport(t:ℝ):
 rot (-Aang) t*Cang=(Real.cos t • Cang+Real.sin t • Eang)*rot (-Aang) t:=by
 have H:=turn_intertwine Aang Cang Aang_sq (by rw [AC,CA]) t
 simpa [AC,smul_neg,sub_neg_eq_add] using H
#print axioms angular_phi_transport
#print axioms angular_psi_transport
end AdS5CFT4.SUSY.STUBPS
