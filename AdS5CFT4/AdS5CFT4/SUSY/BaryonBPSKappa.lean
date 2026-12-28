import AdS5CFT4.SUSY.BaryonBPSClifford
import AdS5CFT4.SUSY.BaryonBPSProfile

/-! True local SO(5) baryon D5 κ with the electric F_{0θ}
component from the original action (hep-th/9907022v3 Eq.2.40).
Encode the IIB real doublet as complex positive chirality:
σ₁= iC, iσ₂=−i, σ₃=C, with the already checked physical
Majorana conjugation C. The electric κ numerator is
r A σ₁ + r' B σ₁ + F K iσ₂. Warp factors cancel in
this SO(5) ansatz. The original θ-polar background spinor
is the real spin rotor exp(θ L/2) applied to a D3/F1 seed.
This isolates the actual polar condition; general global
angular atlas and all supersymmetry solutions are not claimed. -/
noncomputable section
open Matrix Real
namespace AdS5CFT4.SUSY.IIBSpin.Baryon

def polar(c s:ℝ):M32:=(c:ℂ) • (1:M32)+(s:ℂ) • L
def spinor(θ:ℝ)(v:V32):V32:=polar (cos (θ/2)) (sin (θ/2)) *ᵥ v
def seed(v:V32):Prop:=chirality *ᵥ v=v ∧ J *ᵥ v=Complex.I • v ∧ TR *ᵥ majoranaC v=v
def aOp(v:V32):V32:=Complex.I • (A *ᵥ majoranaC v)
def bOp(v:V32):V32:=Complex.I • (B *ᵥ majoranaC v)
def electricOp(v:V32):V32:=(-Complex.I) • (K *ᵥ v)
def numerator(r p f:ℝ)(v:V32):V32:=(r:ℂ) • aOp v+(p:ℂ) • bOp v+(f:ℂ) • electricOp v
def kappa(r p f:ℝ)(v:V32):V32:=((sqrt (r^2+p^2-f^2))⁻¹:ℝ) • numerator r p f v

lemma polar_real(c s:ℝ):realOperator (polar c s):=by
 apply realOp_add (realOp_real_smul _ _ ?_) (realOp_real_smul _ _ L_real)
 intro v;simp
lemma polar_apply(c s:ℝ)(v:V32):polar c s *ᵥ v=(c:ℂ) • v+(s:ℂ) • (L *ᵥ v):=by
 simp [polar,Matrix.add_mulVec,Matrix.smul_mulVec]
lemma polar_inv(c s:ℝ)(u:c^2+s^2=1):polar c (-s)*polar c s=1:=by
 have h:((c:ℂ)*(c:ℂ)+(s:ℂ)*(s:ℂ))=1:=by exact_mod_cast (by simpa [pow_two] using u)
 unfold polar
 simp only [Complex.ofReal_neg,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,
  one_mul,mul_one,L_sq,smul_neg,smul_add,neg_mul,neg_smul,neg_neg]
 rw [mul_comm (c:ℂ) (s:ℂ)]
 calc
  _=(((c:ℂ)*(c:ℂ)+(s:ℂ)*(s:ℂ))) • (1:M32):=by rw [add_smul];abel
  _=_:=by rw [h,one_smul]

lemma seed_C(v:V32)(hv:seed v):majoranaC v=TR *ᵥ v:=by
 have H:=congrArg (fun x:V32=>TR *ᵥ x) hv.2.2
 rw [Matrix.mulVec_mulVec,TR_sq,Matrix.one_mulVec] at H
 exact H
lemma chiral_D3_LK(v:V32)(hχ:chirality *ᵥ v=v)(hJ:J *ᵥ v=Complex.I • v):
 (L*K) *ᵥ v=Complex.I • v:=by
 -- Multiplication by L*K commutes with J by the distinct four-gamma words.
 -- It is enough to commute J across K and L once.
 have JK:J*K=K*J:=by
  unfold J
  have h (i:Fin 5):GA i*K=K*GA i:=
   four_comm (.inl i) (.inr 0) (.inr 1) (.inr 2) (.inr 3)
    (by simp) (by simp) (by simp) (by simp)
  have ht:=TK
  calc
   _=(T*GA 1)*(GA 2*(GA 3*K)):=by noncomm_ring
   _=(T*GA 1)*(GA 2*(K*GA 3)):=by rw [h 3]
   _=(T*GA 1)*((GA 2*K)*GA 3):=by noncomm_ring
   _=(T*GA 1)*((K*GA 2)*GA 3):=by rw [h 2]
   _=T*(GA 1*K)*GA 2*GA 3:=by noncomm_ring
   _=T*(K*GA 1)*GA 2*GA 3:=by rw [h 1]
   _=(T*K)*GA 1*GA 2*GA 3:=by noncomm_ring
   _=_:=by rw [ht];noncomm_ring
 have E: (L*K)*J=J*(L*K):=by rw [mul_assoc,←JK,←mul_assoc,LJ,mul_assoc]
 have H:J *ᵥ ((L*K) *ᵥ v)= -v:=by rw [Matrix.mulVec_mulVec,JLK,Matrix.neg_mulVec,hχ]
 rw [Matrix.mulVec_mulVec,←E,←Matrix.mulVec_mulVec,hJ,Matrix.mulVec_smul] at H
 have D:=congrArg (fun x:V32=>(-Complex.I) • x) H
 simpa only [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul,smul_neg,neg_smul] using D
lemma a_seed(v:V32)(hv:seed v):aOp v=v:=by
 unfold aOp
 rw [seed_C v hv,Matrix.mulVec_mulVec,A_TR,Matrix.neg_mulVec,chiral_D3_LK _ hv.1 hv.2.1,smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg]
lemma b_a(v:V32):bOp v=L *ᵥ aOp v:=by
 unfold aOp bOp
 rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,L_A]
lemma a_rotor(c s:ℝ)(v:V32):aOp (polar c s *ᵥ v)=polar c (-s) *ᵥ aOp v:=by
 unfold aOp
 rw [polar_real c s v,polar_apply c s (majoranaC v),Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
   Matrix.mulVec_mulVec,A_L,Matrix.neg_mulVec,←L_A,←Matrix.mulVec_mulVec,polar_apply c (-s),Matrix.mulVec_smul,Complex.ofReal_neg]
 module
lemma χ_rotor(c s:ℝ)(v:V32)(hχ:chirality *ᵥ v=v):chirality *ᵥ (polar c s *ᵥ v)=polar c s *ᵥ v:=by
 have hL:=L_even
 unfold Dyon.evenOp at hL
 rw [polar_apply,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,hχ,
  Matrix.mulVec_mulVec,hL,←Matrix.mulVec_mulVec,hχ]
lemma J_rotor(c s:ℝ)(v:V32)(hJ:J *ᵥ v=Complex.I • v):J *ᵥ (polar c s *ᵥ v)=Complex.I • (polar c s *ᵥ v):=by
 rw [polar_apply,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,hJ,
  Matrix.mulVec_mulVec,←LJ,←Matrix.mulVec_mulVec,hJ,Matrix.mulVec_smul]
 module
lemma electric_fixed(v:V32)(hχ:chirality *ᵥ v=v)(hJ:J *ᵥ v=Complex.I • v):
 electricOp v= -(L *ᵥ v):=by
 have h:=congrArg (fun w:V32=>L *ᵥ w) (chiral_D3_LK v hχ hJ)
 rw [Matrix.mulVec_mulVec,←Matrix.mul_assoc,L_sq,neg_mul,one_mul,Matrix.neg_mulVec,Matrix.mulVec_smul] at h
 have e:=congrArg (fun w:V32=>Complex.I • w) h
 rw [smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul] at e
 unfold electricOp
 rw [neg_smul,e]

lemma cos_double(θ:ℝ):cos θ= cos (θ/2)*cos (θ/2)-sin (θ/2)*sin (θ/2):=by
 calc
  _=cos (2*(θ/2)):=by congr 1;ring
  _=_:=by rw [cos_two_mul];nlinarith [sin_sq_add_cos_sq (θ/2)]
lemma sin_double(θ:ℝ):sin θ=2*sin (θ/2)*cos (θ/2):=by rw [←sin_two_mul];congr 1;ring
lemma a_spinor(θ:ℝ)(v:V32)(hv:seed v):
 aOp (spinor θ v)=(cos θ:ℂ) • spinor θ v-(sin θ:ℂ) • (L *ᵥ spinor θ v):=by
 have hc:cos θ*cos (θ/2)+sin θ*sin (θ/2)=cos (θ/2):=by
  rw [cos_double θ,sin_double θ]
  linear_combination (cos (θ/2))*(sin_sq_add_cos_sq (θ/2))
 have hs:cos θ*sin (θ/2)-sin θ*cos (θ/2)= -sin (θ/2):=by
  rw [cos_double θ,sin_double θ]
  linear_combination -(sin (θ/2))*(sin_sq_add_cos_sq (θ/2))
 have HC:((cos θ:ℂ)*(cos (θ/2):ℂ)+(sin θ:ℂ)*(sin (θ/2):ℂ))=(cos (θ/2):ℂ):=by exact_mod_cast hc
 have HS:((cos θ:ℂ)*(sin (θ/2):ℂ)-(sin θ:ℂ)*(cos (θ/2):ℂ))= -(sin (θ/2):ℂ):=by exact_mod_cast hs
 rw [spinor,a_rotor,a_seed v hv,polar_apply,polar_apply,Matrix.mulVec_add,Matrix.mulVec_smul,
   Matrix.mulVec_smul,Matrix.mulVec_mulVec,L_sq,Matrix.neg_mulVec,Matrix.one_mulVec,Complex.ofReal_neg]
 calc
  _=(((cos θ:ℂ)*(cos (θ/2):ℂ)+(sin θ:ℂ)*(sin (θ/2):ℂ))) • v+
    (((cos θ:ℂ)*(sin (θ/2):ℂ)-(sin θ:ℂ)*(cos (θ/2):ℂ))) • (L *ᵥ v):=by rw [HC,HS]
  _=_:=by module
lemma b_spinor(θ:ℝ)(v:V32)(hv:seed v):
 bOp (spinor θ v)=(sin θ:ℂ) • spinor θ v+(cos θ:ℂ) • (L *ᵥ spinor θ v):=by
 rw [b_a,a_spinor θ v hv,Matrix.mulVec_sub,Matrix.mulVec_smul,Matrix.mulVec_smul,
   Matrix.mulVec_mulVec,L_sq,Matrix.neg_mulVec,Matrix.one_mulVec]
 module
theorem actual_numerator(θ r p f:ℝ)(v:V32)(hv:seed v):
 numerator r p f (spinor θ v)=((r*cos θ+p*sin θ:ℝ):ℂ) • spinor θ v+
  ((-r*sin θ+p*cos θ-f:ℝ):ℂ) • (L *ᵥ spinor θ v):=by
 have E:electricOp (spinor θ v)= -(L *ᵥ spinor θ v):=
  electric_fixed _ (χ_rotor _ _ v hv.1) (J_rotor _ _ v hv.2.1)
 rw [numerator,a_spinor θ v hv,b_spinor θ v hv,E]
 push_cast
 module

open AdS5CFT4.SUSY.BaryonBPS
/-- Actual positive determinant and original BPS electric
field -> κ fixes every selected rotating seed. -/
theorem real_spike_kappa{C θ:ℝ}(Cp:0<C)(hp:0<θ)(hπ:θ<π)(v:V32)(hv:seed v):
 kappa (radius C θ) (slope C θ) (electric C θ) (spinor θ v)=spinor θ v:=by
 rw [kappa,actual_numerator θ _ _ _ v hv,normalized_DBI Cp hp hπ]
 have z:-radius C θ*sin θ+slope C θ*cos θ-electric C θ=0:=by unfold electric;ring
 rw [z,Complex.ofReal_zero,zero_smul,add_zero]
 have H:radius C θ*cos θ+slope C θ*sin θ=height C θ:=by unfold height;ring
 rw [H]
 have E:(height C θ:ℂ) • spinor θ v=(height C θ) • spinor θ v:=by
  ext i; simp [Complex.real_smul]
 rw [E,smul_smul,inv_mul_cancel₀ (height_pos Cp hp hπ).ne',one_smul]

#print axioms actual_numerator
#print axioms real_spike_kappa
end AdS5CFT4.SUSY.IIBSpin.Baryon
