import AdS5CFT4.Gauge.BulkSoundHamiltonian

/-! # Propagation of the original sound constraints
These identities differentiate the *cleared* scalar, time and longitudinal
momentum constraints. They retain every angular and radial Einstein component;
on four evolution rows the constraints propagate, and conversely the master
and all differentiated constraints test the full second metric jet. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.Raw
open Complex Ix

/-- Three cleared rows 2f Ec, −2if E_ut, −2if E_uz. -/
def hc (w q u:ℂ) (s d:SJet) :=3*u*(f u)^2*d.tt+u*(u^2-3)*f u*(d.zz+d.aa)+
  2*q^2*u*f u*s.tt+4*q*u*w*s.tz+2*u*w^2*s.zz+2*u*(w^2-q^2*f u)*s.aa
def tc (w q u:ℂ) (s d:SJet) :=f u*q*d.tz+f u*w*(d.zz+d.aa)+2*q*u*s.tz+u*w*(s.zz+s.aa)
def zc (w q u:ℂ) (s d:SJet) :=f u*q*d.tt+w*d.tz-f u*q*d.aa-q*u*s.tt

def hc1 (w q u:ℂ) (s d e:SJet) :=3*((f u)^2-4*u^2*f u)*d.tt+3*u*(f u)^2*e.tt+
  ((3*u^2-3)*f u-2*u^2*(u^2-3))*(d.zz+d.aa)+u*(u^2-3)*f u*(e.zz+e.aa)+
  2*q^2*((f u-2*u^2)*s.tt+u*f u*d.tt)+4*q*w*(s.tz+u*d.tz)+2*w^2*(s.zz+u*d.zz)+
  2*((w^2-q^2*f u+2*q^2*u^2)*s.aa+u*(w^2-q^2*f u)*d.aa)
def tc1 (w q u:ℂ) (s d e:SJet) :=q*(f u*e.tz-2*u*d.tz)+
  w*(f u*(e.zz+e.aa)-2*u*(d.zz+d.aa))+2*q*(s.tz+u*d.tz)+w*(s.zz+s.aa+u*(d.zz+d.aa))
def zc1 (w q u:ℂ) (s d e:SJet) :=q*(f u*e.tt-2*u*d.tt)+w*e.tz-
  q*(f u*e.aa-2*u*d.aa)-q*(s.tt+u*d.tt)

/-- The radial-radial Einstein component back from the original Hamiltonian:
Ec = u²f E_uu+(u/f)E_tt−uE_zz−2uE_xx, including both transverse copies. -/
def Euu (w q u:ℂ) (s d e:SJet) := (Ec w q u s d-(u/f u)*E00 w q u s d e+
  u*E11 w q u s d e+2*u*E22 w q u s d e)/(u^2*f u)

theorem cleared_constraints {u:ℂ} (hf:f u≠0) (w q:ℂ) (s d:SJet) :
    hc w q u s d=2*f u*Ec w q u s d ∧ tc w q u s d= -2*I*f u*E0r w q u s d ∧
    zc w q u s d= -2*I*f u*E1r w q u s d := by
  refine ⟨?_,?_,?_⟩ <;> simp only [hc,tc,zc,Ec,E0r,E1r] <;> field_simp [hf] <;> ring_nf <;> simp only [I_sq] <;> ring

local macro "bianchi" : tactic => `(tactic|
  (simp only [hc1,tc1,zc1,Euu,Ec,E0r,E1r,E00,E01,E11,E22] <;>
    field_simp [*] <;> unfold f <;> ring_nf <;> simp only [I_sq] <;> ring))

theorem propagated_h {u:ℂ} (hu:u≠0) (hf:f u≠0) (w q:ℂ) (s d e:SJet) :
    hc1 w q u s d e= -4*u*Ec w q u s d+2*f u*((u^2+1)/(f u)^2*E00 w q u s d e-
      E11 w q u s d e-2*E22 w q u s d e-2*u*(u^2-2)*Euu w q u s d e-
      2*I*u*w/f u*E0r w q u s d-2*I*q*u*E1r w q u s d) := by bianchi

theorem propagated_t {u:ℂ} (hu:u≠0) (hf:f u≠0) (w q:ℂ) (s d e:SJet) :
    tc1 w q u s d e=4*I*u*E0r w q u s d-2*I*f u*(-I*w/(2*u*(f u)^2)*E00 w q u s d e-
      I*q/(u*f u)*E01 w q u s d e-I*w/(2*u*f u)*E11 w q u s d e-I*w/(u*f u)*E22 w q u s d e-
      I*w/2*Euu w q u s d e+(u^2+1)/(u*f u)*E0r w q u s d) := by bianchi

theorem propagated_z {u:ℂ} (hu:u≠0) (hf:f u≠0) (w q:ℂ) (s d e:SJet) :
    zc1 w q u s d e=4*I*u*E1r w q u s d-2*I*f u*(-I*q/(2*u*(f u)^2)*E00 w q u s d e-
      I*w/(u*(f u)^2)*E01 w q u s d e-I*q/(2*u*f u)*E11 w q u s d e+I*q/(u*f u)*E22 w q u s d e+
      I*q/2*Euu w q u s d e+(u^2+1)/(u*f u)*E1r w q u s d) := by bianchi

#print axioms propagated_h
#print axioms propagated_z
end AdS5CFT4.Gauge.BulkSound.Raw
