import AdS5CFT4.Protected.RoundFiveCartesian
import AdS5CFT4.Protected.KKSourceLegs

/-! # Exact cancellation of the spherical harmonic, Witten, and IIB cubic factors
The *specified* five-dimensional LMRS two-derivative KK vertex is hep-th/9806074
(3.40); it is not inferred by fitting CFT data. The angular and hyperbolic
integrals that multiply this interaction were evaluated independently. The
three positive edge numbers are p=α₃, q=α₁, r=α₂. For an extremal edge 0 the
Gamma factors do not represent a convergent contact integral. -/
noncomputable section
namespace AdS5CFT4.Protected.ChiralKK
open Real Witten.Contact
open RoundFive (sphereTriple sphereTwo)
def angularGamma (d:Charges):ℝ:=2*π^3*
 (Gamma ((d.k₁:ℝ)+1)*Gamma ((d.k₂:ℝ)+1)*Gamma ((d.k₃:ℝ)+1))/
 ((2:ℝ)^d.m*Gamma ((d.m:ℝ)+3)*Gamma ((d.p:ℝ)+1)*Gamma ((d.q:ℝ)+1)*Gamma ((d.r:ℝ)+1))
theorem angular_in_gamma (d:Charges):sphereTriple d.p d.q d.r=angularGamma d:=by
 unfold angularGamma
 rw [show (d.m:ℝ)+3=((d.m+2:ℕ):ℝ)+1 by push_cast;ring]
 simp only [Gamma_nat_eq_factorial]
 unfold sphereTriple RoundFive.magnitude Charges.k₁ Charges.k₂ Charges.k₃ Charges.m
 ring
def spaceGamma (d:Charges):ℝ:=π^2/2*
 (Gamma ((d.m:ℝ)-2)*Gamma (d.p:ℝ)*Gamma (d.q:ℝ)*Gamma (d.r:ℝ))/
 (Gamma (d.k₁:ℝ)*Gamma (d.k₂:ℝ)*Gamma (d.k₃:ℝ))
theorem contact_in_gamma (d:Charges):contactCoefficient d.data=spaceGamma d:=by
 rw [contactCoefficient,d.data_charge.1,d.data_charge.2.1,d.data_charge.2.2.1,d.data_charge.2.2.2]
 norm_num [spaceGamma,Charges.data]
private lemma gamma_five {m:ℝ} (hm:2<m):Gamma (m+3)=
  (m+2)*(m+1)*m*(m-1)*(m-2)*Gamma (m-2):=by
 have h1:=Gamma_add_one (s:=m-2) (by linarith : m-2≠0)
 have h2:=Gamma_add_one (s:=m-1) (by linarith : m-1≠0)
 have h3:=Gamma_add_one (s:=m) (by linarith : m≠0)
 have h4:=Gamma_add_one (s:=m+1) (by linarith : m+1≠0)
 have h5:=Gamma_add_one (s:=m+2) (by linarith : m+2≠0)
 rw [show m-2+1=m-1 by ring] at h1
 rw [show m-1+1=m by ring] at h2
 rw [show m+1+1=m+2 by ring] at h4
 rw [show m+2+1=m+3 by ring] at h5
 rw [h5,h4,h3,h2,h1];ring
def shell (d:Charges):ℝ:=((d.m:ℝ)+2)*(d.m+1)*d.m*(d.m-1)*(d.m-2)
def sites (d:Charges):ℝ:=(d.k₁:ℝ)*d.k₂*d.k₃
def arms (d:Charges):ℝ:=(d.p:ℝ)*d.q*d.r
theorem angular_times_contact (d:Charges):
 sphereTriple d.p d.q d.r*contactCoefficient d.data=
 π^5*sites d/((2:ℝ)^d.m*shell d*arms d):=by
 rw [angular_in_gamma,contact_in_gamma]
 have pp:0<(d.p:ℝ):=by exact_mod_cast d.hp
 have pq:0<(d.q:ℝ):=by exact_mod_cast d.hq
 have pr:0<(d.r:ℝ):=by exact_mod_cast d.hr
 have pm:2<(d.m:ℝ):=by
   have h:(3:ℝ)≤d.m:=by exact_mod_cast d.degrees.2.2.2
   linarith
 have p1:0<(d.k₁:ℝ):=by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) d.degrees.1)
 have p2:0<(d.k₂:ℝ):=by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) d.degrees.2.1)
 have p3:0<(d.k₃:ℝ):=by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) d.degrees.2.2.1)
 unfold angularGamma spaceGamma shell sites arms
 rw [Gamma_add_one pp.ne',Gamma_add_one pq.ne',Gamma_add_one pr.ne',
   Gamma_add_one p1.ne',Gamma_add_one p2.ne',Gamma_add_one p3.ne',gamma_five pm]
 have gm:Gamma ((d.m:ℝ)-2)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
 field_simp [gm,(Gamma_pos_of_pos pp).ne',(Gamma_pos_of_pos pq).ne',(Gamma_pos_of_pos pr).ne',
    (Gamma_pos_of_pos p1).ne',(Gamma_pos_of_pos p2).ne',(Gamma_pos_of_pos p3).ne']
/-- The independent nonlinear IIB KK field redefinition has been carried out
in the LMRS action input. The Gaunt coefficient is still to be multiplied. -/
def cubicVertex (d:Charges):ℝ:=128*(2*(d.m:ℝ))*((d.m:ℝ)^2-1)*((d.m:ℝ)^2-4)*arms d/
 (((d.k₁:ℝ)+1)*(d.k₂+1)*(d.k₃+1))
def quadratic (k:ℕ):ℝ:=32*(k:ℝ)*(k-1)*(k+2)/(k+1)*sphereTwo k
def ratios (d:Charges):ℝ:=sites d/(((d.k₁:ℝ)+1)*(d.k₂+1)*(d.k₃+1))
theorem contracted_vertex (d:Charges):
 cubicVertex d*sphereTriple d.p d.q d.r*contactCoefficient d.data=
 256*π^5*ratios d/(2:ℝ)^d.m:=by
 rw [mul_assoc,angular_times_contact]
 have pp:0<arms d:=by unfold arms;exact mul_pos (mul_pos (by exact_mod_cast d.hp) (by exact_mod_cast d.hq)) (by exact_mod_cast d.hr)
 have pm:2<(d.m:ℝ):=by
   have h:(3:ℝ)≤d.m:=by exact_mod_cast d.degrees.2.2.2
   linarith
 have sh:0<shell d:=by unfold shell;exact mul_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)) (by linarith)
 unfold cubicVertex ratios
 field_simp [sh.ne',pp.ne']
 unfold shell;ring
end AdS5CFT4.Protected.ChiralKK
#print axioms AdS5CFT4.Protected.ChiralKK.angular_times_contact
#print axioms AdS5CFT4.Protected.ChiralKK.contracted_vertex
