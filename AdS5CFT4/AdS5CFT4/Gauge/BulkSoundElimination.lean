import AdS5CFT4.Gauge.BulkSoundEinstein

/-! # Exact off-shell elimination from the Einstein equations to the KS master
Four evolution rows and two momentum constraints suffice. The identity
divides by neither q nor w nor 3w²+q²(u²−3): it therefore remains valid
at sound frequencies. The reverse reconstruction of all four potentials
from an arbitrary master solution is not part of a one-way identity. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.Raw
open Complex BulkSound Ix
def Z (w q u:ℂ) (s:SJet) := soundZ w q u s.tt s.tz s.zz s.aa
def Z1 (w q u:ℂ) (s d:SJet) := Z w q u d+2*u*q^2*(s.aa-2*s.tt)
def Z2 (w q u:ℂ) (s d e:SJet) := Z w q u e+4*u*q^2*(d.aa-2*d.tt)+2*q^2*(s.aa-2*s.tt)

theorem offShell_master {u:ℂ} (hu:u≠0) (hf:f u≠0) (w q:ℂ) (s d e:SJet) :
    master w q u (Z w q u s) (Z1 w q u s d) (Z2 w q u s d e) =
    -4*f u*(3*w^2+q^2*(u^2-3))*(q^2*ein w q u s d e t t+2*q*w*ein w q u s d e t z+
      w^2*ein w q u s d e z z+(q^2*(u^2+1)-w^2)*ein w q u s d e x x)+
    16*I*q^2*u^2*w*(f u)^2*constraint w q u s d t-
    16*I*q*u^2*(2*q^2-3*w^2)*(f u)^2*constraint w q u s d z := by
  rw [tt_row hu hf,tz_row hu hf,zz_row hu hf,xx_row hu hf,tr_row hu hf,zr_row hu hf]
  unfold master Z2 Z1 Z soundZ E00 E01 E11 E22 E0r E1r
  field_simp [hf];unfold f;ring_nf;simp [I_sq];ring

theorem hom_from_Einstein {u:ℂ} (hu:u≠0) (hf:f u≠0) {w q:ℂ} {s d e:SJet}
    (E : ∀a b,ein w q u s d e a b=0) (C : ∀a,constraint w q u s d a=0) :
    master w q u (Z w q u s) (Z1 w q u s d) (Z2 w q u s d e)=0 := by
  rw [offShell_master hu hf];simp [E,C]

#print axioms offShell_master
end AdS5CFT4.Gauge.BulkSound.Raw
