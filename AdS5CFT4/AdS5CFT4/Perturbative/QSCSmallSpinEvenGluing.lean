import AdS5CFT4.Perturbative.QSCSmallSpinTail
import AdS5CFT4.Perturbative.QSCPMuPointwise
/-! True leading small-spin P-mu gluing for arbitrary finite
positive coupling, even J=2j, from the measured Bessel
Laurent projections. The noninteger-spin continuation choice
mu24=sinh(2pi u) is source input (1402.0871, §3).
The original 2014 source uses the minus sign in tilde P=-mu chi P. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex Finset Matrix
open AdS5CFT4.Perturbative.QSC (Mu Vec Mat matrix chi pf tildeP)
open scoped Topology

def uniformU(g:ℝ)(z:ℂ):ℂ:=(g:ℂ)*(z+z⁻¹)
def spinMu(u:ℂ):Mu:=⟨1,0,-1,Complex.sinh ((2*Real.pi:ℝ)*u),0⟩

theorem spinMu_pf(u:ℂ):pf (spinMu u)=1:=by norm_num [spinMu,pf]

theorem spinMu_period(u:ℂ):spinMu (u+I)=spinMu u:=by
  have E:Complex.sinh ((2*Real.pi:ℝ)*(u+I))=Complex.sinh ((2*Real.pi:ℝ)*u):=by
    unfold Complex.sinh
    rw [show ((2*Real.pi:ℝ):ℂ)*(u+I)=((2*Real.pi:ℝ):ℂ)*u+2*(Real.pi:ℂ)*I by push_cast;ring,
      Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one,neg_add,Complex.exp_add]
    rw [show Complex.exp (-(2*(Real.pi:ℂ)*I))=1 by rw [Complex.exp_neg,Complex.exp_two_pi_mul_I,inv_one],mul_one]
  unfold spinMu
  rw [E]

def Pone(j:ℕ)(ε z:ℂ):ℂ:=ε*(z⁻¹)^j
def Ptwo(c:ℝ)(j:ℕ)(ε z:ℂ):ℂ:= -ε*z^j*oddTail c j z⁻¹
def Pthree(j:ℕ)(ε z:ℂ):ℂ:=ε*((z⁻¹)^j-z^j)
def Pfour(c:ℝ)(j:ℕ)(ε z:ℂ):ℂ:=
  ε*(z^j-(z⁻¹)^j)*oddMinus c z-
    ε*(z^j*oddHead c j z⁻¹+(z⁻¹)^j*oddHead c j z)
def actualP(c:ℝ)(j:ℕ)(ε z:ℂ):Vec:=![Pone j ε z,Ptwo c j ε z,Pthree j ε z,Pfour c j ε z]

theorem Pfour_compact(c:ℝ)(j:ℕ)(ε z:ℂ)(C:0<c):
    Pfour c j ε z=ε*(z^j*oddTail c j z⁻¹-(z⁻¹)^j*(oddMinus c z+oddHead c j z)):=by
  unfold Pfour
  have A:oddMinus c z=oddHead c j z⁻¹+oddTail c j z⁻¹:=head_tail c j z⁻¹ C
  rw [A]
  ring

theorem even_gluing(c:ℝ)(j:ℕ)(ε z:ℂ)(C:0<c)(Z:z≠0):
    Pone j ε z⁻¹= -Pthree j ε z+Pone j ε z ∧
    Ptwo c j ε z⁻¹= -Pfour c j ε z-Ptwo c j ε z-Pone j ε z*Complex.sinh ((c:ℂ)*(z+z⁻¹)) ∧
    Pthree j ε z⁻¹= -Pthree j ε z ∧
    Pfour c j ε z⁻¹=Pfour c j ε z+Pthree j ε z*Complex.sinh ((c:ℂ)*(z+z⁻¹)):=by
  have A:=head_tail c j z C
  have B:=head_tail c j z⁻¹ C
  have S:=sinh_projection c z C Z
  have S':oddPlus c z=oddHead c j z+oddTail c j z:=A
  constructor
  · simp only [Pone,Pthree,inv_inv];ring
  constructor
  · rw [Pfour_compact c j ε z C,S]
    simp only [Ptwo,Pone,inv_inv,oddMinus]
    rw [A,B]
    ring
  constructor
  · simp only [Pthree,inv_inv];ring
  · rw [Pfour_compact c j ε z⁻¹ C,Pfour_compact c j ε z C,S]
    simp only [Pthree,inv_inv,oddMinus]
    rw [A,B]
    ring

theorem xy_same_u(g:ℝ)(z:ℂ):uniformU g z⁻¹=uniformU g z:=by
  unfold uniformU;rw [inv_inv,add_comm z⁻¹ z]

theorem sourceBranch_row(u:ℂ)(p:Vec):
    -(tildeP (spinMu u) p)=
      ![-p 2+p 0,-p 3-p 1-p 0*Complex.sinh ((2*Real.pi:ℝ)*u),
        -p 2,p 3+p 2*Complex.sinh ((2*Real.pi:ℝ)*u)]:=by
  funext i
  fin_cases i <;>
    simp [tildeP,spinMu,matrix,chi,Matrix.mul_apply,Matrix.mulVec,Fin.sum_univ_four,dotProduct] <;>ring

theorem actual_mu_gluing(g:ℝ)(j:ℕ)(ε z:ℂ)(G:0<g)(Z:z≠0):
    actualP (2*Real.pi*g) j ε z⁻¹=
      -(tildeP (spinMu (uniformU g z)) (actualP (2*Real.pi*g) j ε z)):=by
  have C:0<2*Real.pi*g:=by positivity
  obtain ⟨A,B,D,E⟩:=even_gluing (2*Real.pi*g) j ε z C Z
  have H:Complex.sinh ((2*Real.pi:ℝ)*uniformU g z)=
      Complex.sinh (((2*Real.pi*g:ℝ):ℂ)*(z+z⁻¹)):=by
    unfold uniformU
    push_cast
    ring_nf
  rw [sourceBranch_row,H]
  funext i
  fin_cases i
  · simpa [actualP] using A
  · simpa [actualP] using B
  · simpa [actualP] using D
  · simpa [actualP] using E

theorem twist_two_source(c:ℝ)(ε z:ℂ)(Z:z≠0):
    Pfour c 1 ε z=ε*(z-z⁻¹)*oddMinus c z-2*ε*Icoeff c 1:=by
  unfold Pfour oddHead
  simp only [Finset.sum_range_one,Nat.mul_zero,Nat.zero_add,pow_one]
  rw [show z*(Icoeff c 1*z⁻¹)=Icoeff c 1 by
    rw [show z*(Icoeff c 1*z⁻¹)=Icoeff c 1*(z*z⁻¹) by ring,mul_inv_cancel₀ Z,mul_one],
    show z⁻¹*(Icoeff c 1*z)=Icoeff c 1 by
    rw [show z⁻¹*(Icoeff c 1*z)=Icoeff c 1*(z*z⁻¹) by ring,mul_inv_cancel₀ Z,mul_one]]
  ring

#print axioms actual_mu_gluing
end AdS5CFT4.Perturbative.QSC.SmallSpin
