import AdS5CFT4.Moduli.D3PolyakovFrame
import AdS5CFT4.Moduli.CoulombFermionEuclidean
import AdS5CFT4.SUSY.LatitudeEuclideanRotor
/-! Actual Euclidean time/radial Clifford spin lift of the polar
rotation on the smooth D3 cigar. Its lift is minus the identity
after one ordinary SO(2) revolution. Smooth spinors read in the
actual global Cartesian orthonormal frame are single valued; their
polar-frame components are therefore antiperiodic, even though
their global section is smooth. A separately inserted R holonomy
with phase −1 on a selected component can cancel that sign.
No claim of a full twisted supersymmetric bulk solution. -/
noncomputable section
namespace AdS5CFT4.Moduli.Polyakov
open Matrix Complex SUSY.IIBSpin SUSY.IIBSpin.EuInstanton
open scoped BigOperators

def gA:M32:=EΓ (.inl 0)
def gB:M32:=EΓ (.inl 1)
def gen:M32:=gA*gB

lemma gA_square:gA*gA=1:=EΓ_sq _
lemma gB_square:gB*gB=1:=EΓ_sq _
lemma gBA_anti:gB*gA= -(gA*gB):=EΓ_anti _ _ (by decide)

lemma gen_square:gen*gen= -(1:M32):=by
  unfold gen
  calc
    _=gA*(gB*gA)*gB:=by noncomm_ring
    _= -(gA*gA)*(gB*gB):=by rw [gBA_anti];noncomm_ring
    _=_:=by rw [gA_square,gB_square];simp

lemma gA_gen:gA*gen=gB:=by unfold gen;rw [←mul_assoc,gA_square,one_mul]
lemma gen_gA:gen*gA= -gB:=by unfold gen;rw [mul_assoc,gBA_anti,mul_neg,←mul_assoc,gA_square,one_mul]
lemma gen_gB:gen*gB=gA:=by unfold gen;rw [mul_assoc,gB_square,mul_one]
lemma gB_gen:gB*gen= -gA:=by unfold gen;rw [←mul_assoc,gBA_anti,neg_mul,mul_assoc,gB_square,mul_one]

def spin(θ:ℝ):M32:=Latitude.rot (Real.cos (θ/2):ℂ) (-(Real.sin (θ/2):ℂ)) gen

theorem spin_inverse(θ:ℝ):spin θ*spin (-θ)=1:=by
  rw [spin,spin]
  simp only [neg_div,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,neg_neg]
  have G:gen*gen=(-1:ℂ) • (1:M32):=by rw [gen_square,neg_one_smul]
  have E:=Latitude.T_identity θ
  have C:(Real.cos (θ/2):ℂ)*(Real.cos (θ/2):ℂ)-
      (-1:ℂ)*((-(Real.sin (θ/2):ℂ))*(-(Real.sin (θ/2):ℂ)))=1:=by linear_combination E
  simpa only [neg_neg] using Latitude.rot_inverse (Real.cos (θ/2):ℂ)
      (-(Real.sin (θ/2):ℂ)) (-1) gen G C

theorem spin_shift_turn(θ:ℝ):spin (θ+2*Real.pi)= -(spin θ):=by
  unfold spin Latitude.rot
  rw [show (θ+2*Real.pi)/2=θ/2+Real.pi by ring,Real.cos_add_pi,Real.sin_add_pi]
  push_cast
  module

theorem spin_start:spin 0=1:=by simp [spin,Latitude.rot]

theorem spin_one_turn:spin (2*Real.pi)= -(1:M32):=by
  simpa [spin_start] using spin_shift_turn 0

theorem spin_sandwich_raw(k s:ℂ):
    Latitude.rot k (-s) gen*gA*Latitude.rot k s gen=
      (k*k-s*s) • gA+(2*k*s) • gB ∧
    Latitude.rot k (-s) gen*gB*Latitude.rot k s gen=
      (k*k-s*s) • gB-(2*k*s) • gA:=by
  constructor <;>unfold Latitude.rot <;>
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,mul_one,
      gA_gen,gen_gA,gB_gen,gen_gB,mul_neg,neg_mul,smul_neg,smul_add] <;>module

theorem actual_spin_lift(θ:ℝ):
    spin θ*gA*spin (-θ)=(Real.cos θ:ℂ) • gA+(Real.sin θ:ℂ) • gB ∧
    spin θ*gB*spin (-θ)=(Real.cos θ:ℂ) • gB-(Real.sin θ:ℂ) • gA:=by
  unfold spin
  simp only [neg_div,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,neg_neg]
  rw [(spin_sandwich_raw _ _).1,(spin_sandwich_raw _ _).2]
  have C:(Real.cos (θ/2):ℂ)*(Real.cos (θ/2):ℂ)-(Real.sin (θ/2):ℂ)*(Real.sin (θ/2):ℂ)=(Real.cos θ:ℂ):=by
    exact_mod_cast (show Real.cos (θ/2)*Real.cos (θ/2)-Real.sin (θ/2)*Real.sin (θ/2)=Real.cos θ by
      have A:=Real.cos_two_mul (θ/2)
      rw [show 2*(θ/2)=θ by ring] at A
      nlinarith [Real.sin_sq_add_cos_sq (θ/2)])
  have S:2*(Real.cos (θ/2):ℂ)*(Real.sin (θ/2):ℂ)=(Real.sin θ:ℂ):=by
    exact_mod_cast (show 2*Real.cos (θ/2)*Real.sin (θ/2)=Real.sin θ by
      rw [mul_assoc,mul_comm (Real.cos (θ/2)),←mul_assoc,←Real.sin_two_mul,show 2*(θ/2)=θ by ring])
  rw [C,S]
  exact ⟨rfl,rfl⟩

/-- The positive-chiral Weyl condition is not changed by this
Euclidean tangent-plane rotation. -/
theorem actual_spin_chirality(θ:ℝ):chirality*spin θ=spin θ*chirality:=by
  have A(i:I10):chirality*EΓ i= -(EΓ i*chirality):=by
    unfold EΓ
    rw [mul_smul_comm,smul_mul_assoc,chirality_anti10,smul_neg]
  have B:chirality*gen=gen*chirality:=by
    unfold gen gA gB
    rw [←mul_assoc,A,neg_mul,mul_assoc,A,mul_neg,neg_neg,←mul_assoc]
  unfold spin Latitude.rot
  rw [mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_one,one_mul,B]

def polarSpinor(ψ:ℝ→V32)(θ:ℝ):V32:=spin (-θ)*ᵥψ θ

/-- Actual Cartesian frame loop closes at 2π; a single-valued
spinor in that smooth frame is periodic. In the actual rotated
polar frame, however, its components are antiperiodic. -/
theorem actual_polar_antiperiodic(ψ:ℝ→V32)(h:∀θ,ψ (θ+2*Real.pi)=ψ θ)(θ:ℝ):
    polarSpinor ψ (θ+2*Real.pi)= -polarSpinor ψ θ:=by
  have A:spin (-θ-2*Real.pi)= -(spin (-θ)):=by
    have H:=spin_shift_turn (-θ-2*Real.pi)
    rw [show -θ-2*Real.pi+2*Real.pi= -θ by ring] at H
    rw [H,neg_neg]
  unfold polarSpinor
  rw [show -(θ+2*Real.pi)= -θ-2*Real.pi by ring,A,h,Matrix.neg_mulVec]

def twistPolar(ψ:ℝ→V32)(q θ:ℝ):V32:=
    Complex.exp (((q*θ/2:ℝ):ℂ)*Complex.I) • polarSpinor ψ θ

theorem actual_selected_R_twist(ψ:ℝ→V32)(h:∀θ,ψ (θ+2*Real.pi)=ψ θ)(θ:ℝ):
    twistPolar ψ 1 (θ+2*Real.pi)=twistPolar ψ 1 θ:=by
  unfold twistPolar
  rw [actual_polar_antiperiodic ψ h]
  have E:(((1*(θ+2*Real.pi)/2:ℝ):ℂ)*Complex.I)=
      (((1*θ/2:ℝ):ℂ)*Complex.I)+(Real.pi:ℂ)*Complex.I:=by push_cast;ring
  rw [E,Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one,neg_smul,smul_neg,neg_neg]

#print axioms spin_inverse
#print axioms spin_one_turn
#print axioms actual_spin_lift
#print axioms actual_polar_antiperiodic
#print axioms actual_selected_R_twist
end AdS5CFT4.Moduli.Polyakov
