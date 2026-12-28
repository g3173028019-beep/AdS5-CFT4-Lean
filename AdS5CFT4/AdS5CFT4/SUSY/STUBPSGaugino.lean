import AdS5CFT4.SUSY.STUBPSProfile
import AdS5CFT4.SUSY.SchurIIBLocalGamma

/-! Actual STU vector-multiplet variation on the real spherical
BPS profile, from hep-th/9807187v3 Eq.4. Lower time gamma has
square −1. The scalar metric is the source very-special metric
G_IJ=δ_IJ/(2X_I²) with I here the upper scalar component label;
in log-tangent coordinates dℓ_i its contraction is (1/2)Σ d_iℓ_i'.
Lower very-special X_I=1/(3X^I), hence tangent −d_i/(3X^I).
The gauging constants are 1/3. All such Lagrangian/supervariation
inputs are explicit; no claim of deriving 5d SUGRA from IIB here. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.STUBPS
open AdS5CFT4.SUSY.SchurKK
open AdS5CFT4.SUSY.IIBSpin (ga scaleA)
abbrev M:=Mat
def T:M:=ga 0
def R:M:=Γ 1
def J:M:=Γ 0
lemma T_eq:T=(-Complex.I) • J:=by simp [T,ga,scaleA,J]
lemma J_sq:J*J=1:=gamma_square 0
lemma R_sq:R*R=1:=gamma_square 1
lemma J_anti:J*R= -(R*J):=gamma_anti (by decide)
lemma RT_anti:R*T= -(T*R):=by
 rw [T_eq,mul_smul_comm,smul_mul_assoc,J_anti,smul_neg,neg_neg]
lemma RJ_T:Complex.I • (R*J)=T*R:=by
 rw [T_eq,smul_mul_assoc,
   show R*J= -(J*R) from gamma_anti (i:=1) (j:=0) (by decide),smul_neg,neg_smul]

def project (k f:ℝ):M:=(-1/(f:ℂ)) • (J+(k:ℂ) • R)
lemma combo_square (k:ℝ):
 (J+(k:ℂ) • R)*(J+(k:ℂ) • R)=(1+(k:ℂ)^2) • (1:M):=by
 simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,smul_smul,smul_add,J_sq,R_sq,J_anti,smul_neg,pow_two]
 rw [add_smul,one_smul]
 abel
theorem projector_square (k f:ℝ)(fp:0<f)(h:f^2=1+k^2):
 project k f*project k f=1:=by
 unfold project
 rw [smul_mul_assoc,mul_smul_comm,smul_smul,combo_square,smul_smul]
 have f0:(f:ℂ)≠0:=by exact_mod_cast fp.ne'
 have hc:(f:ℂ)^2=1+(k:ℂ)^2:=by exact_mod_cast h
 have c:(-1/(f:ℂ))*(-1/(f:ℂ))*(1+(k:ℂ)^2)=1:=by
  rw [←hc];field_simp [f0]
 rw [c,one_smul]

lemma gaugino_matrix_factor (k f:ℝ)(hf:0<f):
 T*R+((f:ℂ)*Complex.I) • R+((k:ℂ)*Complex.I) • (1:M)=
 (((f:ℂ)*Complex.I) • R)*(1-project k f):=by
 have f0:(f:ℂ)≠0:=by exact_mod_cast hf.ne'
 unfold project
 simp only [mul_sub,mul_one,mul_smul_comm,smul_mul_assoc,mul_add,smul_add,smul_smul,R_sq]
 have C:(-1/(f:ℂ))*((f:ℂ)*Complex.I)= -Complex.I:=by field_simp [f0]
 have D:(-1/(f:ℂ))*(k:ℂ)*((f:ℂ)*Complex.I)= -((k:ℂ)*Complex.I):=by field_simp [f0]
 simp only [C,D,neg_smul,RJ_T,←neg_add,sub_neg_eq_add]
 abel

def tangent (d:Fin 3→ℝ):Prop:=∑i,d i=0
def S (Q:Charges)(r:ℝ)(d:Fin 3→ℝ):ℝ:=∑i,d i*elld Q r i
def W (Q:Charges)(r:ℝ)(d:Fin 3→ℝ):ℝ:=∑i,d i*X Q r i
def F (Q:Charges)(r:ℝ)(d:Fin 3→ℝ):ℝ:=∑i,d i*electricFrame Q r i/X Q r i

lemma electric_contraction (Q:Charges)(qp:∀i,0≤Q i)(r:ℝ)(d:Fin 3→ℝ)(dt:tangent d):
 F Q r d= -Real.exp (-U Q r)*S Q r d:=by
 unfold F S tangent at *
 simp_rw [mul_div_assoc,electric_read Q qp r]
 have E:(∑i:Fin 3,d i*(-Real.exp (-U Q r)*(elld Q r i-2*Ud Q r)))=
   -Real.exp (-U Q r)*(∑i:Fin 3,d i*(elld Q r i-2*Ud Q r)):=by
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl;intro i hi;ring
 rw [E]
 simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,dt,zero_mul,sub_zero]

lemma shift_contraction (Q:Charges)(qp:∀i,0≤Q i){r:ℝ}(rp:0<r)(d:Fin 3→ℝ)(dt:tangent d):
 W Q r d= -(r*Real.exp (2*U Q r)/2)*S Q r d:=by
 have C:S Q r d= -(2/r)*(∑i:Fin 3,d i/h Q r i):=by
  unfold S
  simp_rw [elld,harmonic_read Q qp rp]
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  have H:d 0+d 1+d 2=0:=by
    have hd:∑i:Fin 3,d i=0:=dt
    simpa [Fin.sum_univ_three,add_assoc] using hd
  linear_combination (2*Ud Q r+2/r)*H
 rw [C]
 unfold W
 simp_rw [X_eq Q qp r]
 rw [Fin.sum_univ_three,Fin.sum_univ_three]
 field_simp [rp.ne',(hp Q qp r 0).ne',(hp Q qp r 1).ne',(hp Q qp r 2).ne'] <;>ring

/-- Original Eq.4 terms in tangent logs d: first the actual
lower-X electric contraction with Γ^{01}=−T R, then half the
very-special kinetic metric, finally the actual FI shift.
The ordered 01 term is counted twice in the antisymmetric sum. -/
def rawGaugino (Q:Charges)(g r:ℝ)(d:Fin 3→ℝ):M:=
 ((3/4:ℝ)*(∑i:Fin 3,(-d i/(3*X Q r i))*electricFrame Q r i)) • (-(T*R))+
 ((-1/2:ℝ)*f Q g r*Real.exp (-U Q r)*(S Q r d/2)) • (Complex.I • R)+
 ((3/2:ℝ)*g*(W Q r d/3)) • (Complex.I • (1:M))

lemma lower_electric (Q:Charges)(r:ℝ)(d:Fin 3→ℝ):
 (∑i:Fin 3,(-d i/(3*X Q r i))*electricFrame Q r i)= -(F Q r d)/3:=by
 unfold F
 rw [Fin.sum_univ_three,Fin.sum_univ_three]
 ring

theorem actual_gaugino_factor {Q:Charges}{g r:ℝ}(qp:∀i,0≤Q i)(rp:0<r)(d:Fin 3→ℝ)(dt:tangent d):
 rawGaugino Q g r d=
 (-Real.exp (-U Q r)*S Q r d/4:ℝ) •
 ((((f Q g r:ℝ):ℂ)*Complex.I) • R*(1-project (k Q g r) (f Q g r))):=by
 rw [←gaugino_matrix_factor _ _ (fp Q g r)]
 have realS (z:ℝ)(A:M):((z:ℂ)*Complex.I) • A=z • (Complex.I • A):=by
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.ofReal_eq_complex_ofReal,smul_smul]
 rw [realS,realS]
 unfold rawGaugino
 rw [lower_electric,electric_contraction Q qp r d dt,shift_contraction Q qp rp d dt]
 have scale:Real.exp (-U Q r)*k Q g r=g*r*Real.exp (2*U Q r):=by
  unfold k volumeV
  calc _=(g*r)*(Real.exp (-U Q r)*Real.exp (3*U Q r)):=by ring
       _=_:=by rw [←Real.exp_add,show -U Q r+3*U Q r=2*U Q r by ring]
 have E1: -((3/4:ℝ)*(-(-Real.exp (-U Q r)*S Q r d)/3))=
     -Real.exp (-U Q r)*S Q r d/4:=by ring
 have E2:((-1/2:ℝ)*f Q g r*Real.exp (-U Q r)*(S Q r d/2))=
     (-Real.exp (-U Q r)*S Q r d/4)*f Q g r:=by ring
 have E3:((3/2:ℝ)*g*((-(r*Real.exp (2*U Q r)/2)*S Q r d)/3))=
     (-Real.exp (-U Q r)*S Q r d/4)*k Q g r:=by
   calc _= -(g*r*Real.exp (2*U Q r))*S Q r d/4:=by ring
        _=_:=by rw [←scale];ring
 simp only [smul_neg,←neg_smul,smul_add,smul_smul]
 rw [E1,E2,E3]

#print axioms projector_square
#print axioms actual_gaugino_factor
end AdS5CFT4.SUSY.STUBPS
