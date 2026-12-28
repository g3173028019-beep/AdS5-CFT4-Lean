import AdS5CFT4.SUSY.PestunAuxSpinRotor
/-! A concrete OSp(2|4) seed in the literal real chiral
frame, with a fixed R-symmetry complex structure
Λ=Γ^5Γ^6 acting on Γ5678=+1. It equals the selfdual
world rotation (Γ^1Γ^2+Γ^3Γ^4)/2 on ε_s. Insert this
seed into Pestun's actual round-S4 CKS pair Eqs.2.12,
2.13 (also B.5,B.6), and measure its equality to the
regular unnormalized Spin(5) rotor of Eq.B.10.
The differential twistor equation for the general
round metric was already established in PestunS4Twistor;
here we check this real source frame and its auxiliary
transport algebra. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PestunLocal
open AdS5CFT4.SUSY.PestunS4 (X4 sqNorm rootOmega omega omega_id omega_pos)

def lam:M:=gam 4*gam 5
lemma actual_lam_sq:lam*lam=-(1:M):=by
 unfold lam
 have C:=eq_neg_of_add_eq_zero_left (actual_gam_anti 5 4 (by decide))
 calc
  _=gam 4*(gam 5*gam 4)*gam 5:=by simp only [Matrix.mul_assoc]
  _= -(gam 4*gam 4*(gam 5*gam 5)):=by rw [C];noncomm_ring
  _=_:=by rw [actual_gam_sq,actual_gam_sq,mul_one]
lemma lam_comm_gam(i:Fin 9)(H:i≠4)(K:i≠5):lam*gam i=gam i*lam:=by
 have A:=eq_neg_of_add_eq_zero_left (actual_gam_anti 5 i K.symm)
 have B:=eq_neg_of_add_eq_zero_left (actual_gam_anti 4 i H.symm)
 unfold lam
 calc
  _=gam 4*(gam 5*gam i):=by rw [Matrix.mul_assoc]
  _= -(gam 4*gam i*gam 5):=by rw [A];noncomm_ring
  _=_:=by rw [B];noncomm_ring
lemma lam_comm_slash(x:X4):lam*slash x=slash x*lam:=by
 unfold slash
 simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
 apply Finset.sum_congr rfl;intro i _
 fin_cases i <;>rw [lam_comm_gam _ (by decide) (by decide)]
lemma actual_north_lam:lam *ᵥ north= -nu0 6:=by
 unfold lam nu0 north
 simp only [←Matrix.mulVec_mulVec,gam_basis,Matrix.mulVec_smul]
 norm_num [sign,perm,ep,es,Fin.castAdd]
lemma actual_north_world_lam:
 (gam 0*gam 1) *ᵥ north=lam *ᵥ north ∧ (gam 2*gam 3) *ᵥ north=lam *ᵥ north:=by
 unfold lam north
 simp only [←Matrix.mulVec_mulVec,gam_basis,Matrix.mulVec_smul]
 norm_num [sign,perm,ep,es]
def rotateY(x:X4):X4:=![-x 1,x 0,-x 3,x 2]
lemma actual_rotate_norm(x:X4):sqNorm (rotateY x)=sqNorm x:=by
 simp [sqNorm,rotateY,Fin.sum_univ_four];ring
lemma seed_rows:
 gam (world 0) *ᵥ (lam *ᵥ north)=gam (world 1) *ᵥ north ∧
 gam (world 1) *ᵥ (lam *ᵥ north)= -(gam (world 0) *ᵥ north) ∧
 gam (world 2) *ᵥ (lam *ᵥ north)=gam (world 3) *ᵥ north ∧
 gam (world 3) *ᵥ (lam *ᵥ north)= -(gam (world 2) *ᵥ north):=by
 unfold world lam north
 simp only [←Matrix.mulVec_mulVec,gam_basis,Matrix.mulVec_smul]
 norm_num [sign,perm,ep,es,Fin.castAdd]
lemma actual_seed_slash(x:X4):slash x *ᵥ (lam *ᵥ north)=slash (rotateY x) *ᵥ north:=by
 obtain ⟨A,B,C,D⟩:=seed_rows
 unfold slash
 simp only [Fin.sum_univ_four,Matrix.add_mulVec,Matrix.smul_mulVec,A,B,C,D]
 have E0:rotateY x 0= -x 1:=rfl
 have E1:rotateY x 1=x 0:=rfl
 have E2:rotateY x 2= -x 3:=rfl
 have E3:rotateY x 3=x 2:=rfl
 rw [E0,E1,E2,E3]
 module

def epsWave(r:ℝ)(x:X4):V:=rootOmega r x • (north+(1/(2*r):ℝ) • (slash x *ᵥ (lam *ᵥ north)))
def tildeWave(r:ℝ)(x:X4):V:=rootOmega r x • ((1/(2*r):ℝ) • (lam *ᵥ north)-(1/(4*r^2):ℝ) • (slash x *ᵥ north))
def atRotor(r:ℝ)(x:X4):M:=rotor (rotateY x) (rootOmega r x) (rootOmega r x/(2*r))
lemma actual_at_orth{r:ℝ}(R:0<r)(x:X4):
 (atRotor r x)ᵀ*atRotor r x=1 ∧ atRotor r x*(atRotor r x)ᵀ=1:=by
 apply actual_rotor_orth
 rw [actual_rotate_norm,div_pow]
 unfold rootOmega
 rw [Real.sq_sqrt (omega_pos r x).le]
 have E:=omega_id R x
 have F:(2*r)^2=4*r^2:=by ring
 rw [F]
 field_simp [R.ne'];nlinarith only [E]
theorem actual_source_rotor(r:ℝ)(x:X4):epsWave r x=atRotor r x *ᵥ north:=by
 unfold epsWave atRotor rotor axisGen
 rw [actual_seed_slash]
 simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec,
  actual_north_chirality.1,Matrix.mulVec_neg]
 module
lemma actual_tilde_lam(r:ℝ)(R:0<r)(x:X4):tildeWave r x=(1/(2*r):ℝ) • (lam *ᵥ epsWave r x):=by
 have G:lam *ᵥ (slash x *ᵥ (lam *ᵥ north))= -(slash x *ᵥ north):=by
  rw [Matrix.mulVec_mulVec,lam_comm_slash,Matrix.mulVec_mulVec,Matrix.mul_assoc,
   actual_lam_sq,mul_neg,mul_one,Matrix.neg_mulVec]
 unfold tildeWave epsWave
 simp only [Matrix.mulVec_smul,Matrix.mulVec_add,G,smul_add,smul_sub,smul_smul,smul_neg]
 have E:(1/(2*r):ℝ)*(1/(2*r))=1/(4*r^2):=by field_simp [R.ne'];ring
 have E2:(1/(2*r):ℝ)*(rootOmega r x*(1/(2*r)))=rootOmega r x*(1/(4*r^2)):=by
  calc
   _=rootOmega r x*((1/(2*r):ℝ)*(1/(2*r))):=by ring
   _=_:=by rw [E]
 rw [mul_comm (1/(2*r):ℝ) (rootOmega r x),E2]
 module
def nuWave(r:ℝ)(x:X4)(i:Fin 7):V:=atRotor r x *ᵥ nu0 i
lemma lam_comm_at(r:ℝ)(x:X4):lam*atRotor r x=atRotor r x*lam:=by
 unfold atRotor rotor axisGen
 simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
 rw [←Matrix.mul_assoc,lam_comm_slash,Matrix.mul_assoc,lam_comm_gam 8 (by decide) (by decide),←Matrix.mul_assoc]
theorem actual_tilde_aux(r:ℝ)(R:0<r)(x:X4):
 tildeWave r x= -(1/(2*r):ℝ) • nuWave r x 6:=by
 rw [actual_tilde_lam r R x,actual_source_rotor,Matrix.mulVec_mulVec,lam_comm_at,
  ←Matrix.mulVec_mulVec,actual_north_lam,Matrix.mulVec_neg,smul_neg,neg_smul]
 rfl
#print axioms seed_rows
#print axioms actual_source_rotor
#print axioms actual_tilde_aux
end AdS5CFT4.SUSY.PestunLocal
