import AdS5CFT4.SUSY.SchurIIBKillingWave
/-! Actual physical-frame jets of the explicit AdS Killing spinor,
and globally trivialized positive-half round-sphere Killing spinor
from an arbitrary constant 4-component seed. The latter is read in
the north orthonormal coframe when coupled to the checked 10d gamma
representation. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin
open SphereSpin
def aJet(L z:ℝ)(i:Fin 5)(v dv:V4):V4:=
 (z/L:ℝ) • (dv+conn z i *ᵥ v)
theorem radial_phys(a b:V4)(x:Boundary){z L:ℝ}(hL:0<L)(hz:0<z)
 (ha:rGamma *ᵥ a=a)(hb:rGamma *ᵥ b= -b):
 aJet L z rid (wave a b x z) (dRad a b x z)=
 (1/(2*(L:ℂ))) • (gLower rid *ᵥ wave a b x z):=by
 rw [aJet,conn_radial,Matrix.zero_mulVec,add_zero,radial_eq a b x hz ha hb,lower_radial,smul_smul]
 rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
 push_cast
 congr 1
 field_simp [show (z:ℂ)≠0 by exact_mod_cast hz.ne',
             show (L:ℂ)≠0 by exact_mod_cast hL.ne'] <;>rfl
theorem boundary_phys(a b:V4)(x:Boundary){z L:ℝ}(hL:0<L)(hz:0<z)(i:Fin 4)
 (ha:rGamma *ᵥ a=a)(hb:rGamma *ᵥ b= -b):
 aJet L z i.castSucc (wave a b x z) ((z^(-1/2:ℝ):ℝ) • (gLower i.castSucc *ᵥ a))=
 (1/(2*(L:ℂ))) • (gLower i.castSucc *ᵥ wave a b x z):=by
 rw [aJet,boundary_eq a b x hz i ha hb,Matrix.mulVec_add,conn_boundary z _ (boundary_ne i),Matrix.smul_mulVec,
     ←Matrix.mulVec_mulVec]
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
 push_cast
 have E:((z:ℂ)/(L:ℂ))*(1/(2*(z:ℂ)))=1/(2*(L:ℂ)):=by
  field_simp [show (z:ℂ)≠0 by exact_mod_cast hz.ne',
             show (L:ℂ)≠0 by exact_mod_cast hL.ne']
 calc
  _=((z:ℂ)/(L:ℂ)) • ((1/(2*(z:ℂ))) • (gLower i.castSucc *ᵥ wave a b x z)):=by module
  _=_:=by rw [smul_smul,E]
/-- Globally constant positive-half ambient spinor; no assumption
of a globally constant five-dimensional coordinate frame. -/
def liftSeed(u:V4):Spin6→ℂ:=Sum.elim u 0
def sphereSeed(u:V4)(_x:Vec):Spin6→ℂ:=liftSeed u
theorem seed_chiral(u:V4):χ *ᵥ liftSeed u=liftSeed u:=by
 ext i;rcases i with i|i <;>
 simp [χ,liftSeed,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Matrix.one_apply]
theorem constant_derivative(u:V4)(x v:Vec):
 HasDerivAt (fun t:ℝ=>sphereSeed u (x+(t:ℂ) • v)) 0 0:=hasDerivAt_const 0 _
/-- Intrinsic spin covariant derivative of an actual constant seed
is Ω, and the Riemannian Clifford action is c=v·Γ_normal pairing.
This is the global KSE on the real sphere (embedded in Vec). -/
theorem sphere_constant_KSE(u:V4)(x v:Vec):
 Ω x v *ᵥ sphereSeed u x=(1/2:ℂ) • (c x v *ᵥ sphereSeed u x):=by
 rw [Ω,Matrix.smul_mulVec]
def sphereJet(L:ℝ)(u:V4)(i:Fin 5):V4:=
 (1/(L:ℂ)) • upperV (Ω north (axis i.succ) *ᵥ liftSeed u)
theorem sphere_phys{L:ℝ}(hL:0<L)(u:V4)(i:Fin 5):
 sphereJet L u i=(-Complex.I/(2*(L:ℂ))) • (τ i *ᵥ u):=by
 have E:upperV (liftSeed u)=u:=rfl
 have T:=τ_apply i (liftSeed u)
 rw [E] at T
 unfold sphereJet Ω
 rw [Matrix.smul_mulVec]
 ext a
 have Q:=congrFun T a
 simp only [Pi.smul_apply,smul_eq_mul] at Q ⊢
 rw [Q]
 simp [upperV,mul_assoc,div_eq_mul_inv]
 ring_nf
 rw [pow_two,Complex.I_mul_I]
 ring
#print axioms radial_phys
#print axioms boundary_phys
#print axioms constant_derivative
#print axioms sphere_constant_KSE
#print axioms sphere_phys
end AdS5CFT4.SUSY.IIBSpin
