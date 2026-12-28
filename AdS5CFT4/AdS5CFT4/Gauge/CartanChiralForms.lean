import AdS5CFT4.Moduli.STUElectric
/-! Physical three independent Cartan one-forms on the static planar
STU exterior. Coordinates ordered (t,r,x,y,z) fix the orientation.
A¹=a(r,x) dz, A²=b(r) dt, A³=B x dy. The original exterior
derivative gives all components. The alternating 1+2+2 exterior
volume coefficient is evaluated before any radial specialization.
No anomaly coefficient or Maxwell response is fitted. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanChiral
open Real Matrix
abbrev Idx:=Fin 5
abbrev Pnt:=Idx→ℝ
abbrev One:=Idx→ℝ
abbrev Two:=Idx→Idx→ℝ
def spaceD (h:Pnt→ℝ) (P:Pnt) (i:Idx):ℝ:=deriv (fun s=>h (Function.update P i s)) (P i)
def A1 (a:ℝ→ℝ→ℝ) (P:Pnt) (i:Idx):ℝ:=if i=4 then a (P 1) (P 2) else 0
def A2 (b:ℝ→ℝ) (P:Pnt) (i:Idx):ℝ:=if i=0 then b (P 1) else 0
def A3 (B:ℝ) (P:Pnt) (i:Idx):ℝ:=if i=3 then B*P 2 else 0
def exterior (A:Pnt→One) (P:Pnt) (i j:Idx):ℝ:=
  spaceD (fun X=>A X j) P i-spaceD (fun X=>A X i) P j
def ePair (a b:Idx) (i j:Idx):ℝ:=
  (if i=a ∧ j=b then 1 else 0)-(if i=b ∧ j=a then 1 else 0)
def responseForm (p s:ℝ) (i j:Idx):ℝ:=p*ePair 1 4 i j+s*ePair 2 4 i j
def electricForm (p:ℝ) (i j:Idx):ℝ:=p*ePair 1 0 i j
def magneticForm (B:ℝ) (i j:Idx):ℝ:=B*ePair 2 3 i j
theorem A1_exterior {a:ℝ→ℝ→ℝ} {P:Pnt} {p s:ℝ}
    (Ar:HasDerivAt (fun t=>a t (P 2)) p (P 1))
    (Ax:HasDerivAt (a (P 1)) s (P 2)) (i j:Idx):
    exterior (A1 a) P i j=responseForm p s i j:=by
  have dr:spaceD (fun X=>a (X 1) (X 2)) P 1=p:=by
    unfold spaceD;norm_num [Function.update_apply];exact Ar.deriv
  have dx:spaceD (fun X=>a (X 1) (X 2)) P 2=s:=by
    unfold spaceD;norm_num [Function.update_apply];exact Ax.deriv
  have dz(k:Idx)(h1:k≠1)(h2:k≠2):spaceD (fun X=>a (X 1) (X 2)) P k=0:=by
    simp [spaceD,Function.update_of_ne h1.symm,Function.update_of_ne h2.symm]
  fin_cases i <;>fin_cases j <;>norm_num [exterior,A1,responseForm,ePair,dr,dx,dz,Ar.deriv,Ax.deriv,spaceD,deriv_const,Function.update_apply]
theorem A2_exterior {b:ℝ→ℝ} {P:Pnt} {p:ℝ}
    (D:HasDerivAt b p (P 1)) (i j:Idx):
    exterior (A2 b) P i j=electricForm p i j:=by
  have dr:spaceD (fun X=>b (X 1)) P 1=p:=by unfold spaceD;norm_num [Function.update_apply];exact D.deriv
  fin_cases i <;>fin_cases j <;>norm_num [exterior,A2,electricForm,ePair,dr,D.deriv,spaceD,deriv_const,Function.update_apply]
theorem A3_exterior (B:ℝ) (P:Pnt) (i j:Idx):
    exterior (A3 B) P i j=magneticForm B i j:=by
  have dr:spaceD (fun X=>B*X 2) P 2=B:=by
    unfold spaceD;norm_num [Function.update_apply]

  fin_cases i <;>fin_cases j <;>norm_num [exterior,A3,magneticForm,ePair,dr,spaceD,deriv_const,Function.update_apply]
/-- Exact ordered exterior coefficient on four distinct axes. The
six terms are the 2+2 shuffle signs in ascending order. With no
factorials hidden, (dr∧dt)∧(dx∧dy) has oriented (r,t,x,y) component +1. -/
def wedge4 (F G:Two) (i j k l:Idx):ℝ:=
  F i j*G k l-F i k*G j l+F i l*G j k+
    F k l*G i j-F j l*G i k+F j k*G i l
/-- (A∧F∧G)_{01234}, by the five 1+4 shuffle signs. -/
def wedge5 (A:One) (F G:Two):ℝ:=
  A 0*wedge4 F G 1 2 3 4-A 1*wedge4 F G 0 2 3 4+
    A 2*wedge4 F G 0 1 3 4-A 3*wedge4 F G 0 1 2 4+
    A 4*wedge4 F G 0 1 2 3
theorem original_wedges {a:ℝ→ℝ→ℝ} {b:ℝ→ℝ} (B:ℝ) {P:Pnt} {p s e:ℝ}
    (Ar:HasDerivAt (fun t=>a t (P 2)) p (P 1))
    (Ax:HasDerivAt (a (P 1)) s (P 2)) (D:HasDerivAt b e (P 1)):
    wedge5 (A1 a P) (exterior (A2 b) P) (exterior (A3 B) P)= -a (P 1) (P 2)*e*B ∧
    wedge5 (A2 b P) (exterior (A3 B) P) (exterior (A1 a) P)=b (P 1)*B*p ∧
    wedge5 (A3 B P) (exterior (A1 a) P) (exterior (A2 b) P)=B*P 2*e*s:=by
  have E1:exterior (A1 a) P=responseForm p s:=by funext i j;exact A1_exterior Ar Ax i j
  have E2:exterior (A2 b) P=electricForm e:=by funext i j;exact A2_exterior D i j
  have E3:exterior (A3 B) P=magneticForm B:=by funext i j;exact A3_exterior B P i j
  rw [E1,E2,E3]
  norm_num [wedge5,wedge4,A1,A2,A3,responseForm,electricForm,magneticForm,ePair] <;> constructor <;>try ring <;>simp
def originalCS (κ:ℝ) (a:ℝ→ℝ→ℝ) (b:ℝ→ℝ) (B:ℝ) (P:Pnt):ℝ:=
  -κ*(wedge5 (A1 a P) (exterior (A2 b) P) (exterior (A3 B) P)+
    wedge5 (A2 b P) (exterior (A3 B) P) (exterior (A1 a) P)+
    wedge5 (A3 B P) (exterior (A1 a) P) (exterior (A2 b) P))
theorem original_CS_density {κ:ℝ} {a:ℝ→ℝ→ℝ} {b:ℝ→ℝ} (B:ℝ) {P:Pnt} {p s e:ℝ}
    (Ar:HasDerivAt (fun t=>a t (P 2)) p (P 1))
    (Ax:HasDerivAt (a (P 1)) s (P 2)) (D:HasDerivAt b e (P 1)):
    originalCS κ a b B P=κ*B*(a (P 1) (P 2)*e-b (P 1)*p-P 2*e*s):=by
  obtain ⟨X,Y,Z⟩:=original_wedges B Ar Ax D
  rw [originalCS,X,Y,Z];ring
#print axioms A1_exterior
#print axioms original_wedges
#print axioms original_CS_density
end AdS5CFT4.Gauge.CartanChiral
