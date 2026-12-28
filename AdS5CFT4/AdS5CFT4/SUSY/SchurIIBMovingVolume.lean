import AdS5CFT4.SUSY.SchurS5MovingClifford
import AdS5CFT4.SUSY.SchurIIBKillingInitial
/-! Off-north coframe transport of the actual sphere Clifford volume
on the positive chirality spin bundle. Volume and RR normalization
are invariant on the real sphere minus the chosen antipodal point,
so the local Killing-spinor readout extends beyond the north pole. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.IIBSpin
open SphereSpin
lemma upper_one:upper (1:Mat6)=1:=by ext i j;simp [upper,Matrix.one_apply]
lemma upper_smul(z:ℂ)(A:Mat6):upper (z • A)=z • upper A:=rfl
lemma even_smul(z:ℂ)(A:Mat6)(h:even A):even (z • A):=by
 unfold even at *
 rw [mul_smul_comm,smul_mul_assoc,h]
def τ8(i:Fin 5):Mat6:=Complex.I • c nvec (axis i.succ)
def τ8at(x:Vec)(i:Fin 5):Mat6:=Complex.I • c x (movingFrame x i)
def τat(x:Vec)(i:Fin 5):M:=upper (τ8at x i)
lemma τ8_even(i:Fin 5):even (τ8 i):=even_smul _ _ (c_even _ _)
lemma τ8at_even(x:Vec)(i:Fin 5):even (τ8at x i):=even_smul _ _ (c_even _ _)
lemma upper_tau8(i:Fin 5):upper (τ8 i)=τ i:=(τ_north i).symm
lemma tau8_move(x:Vec)(i:Fin 5)(h:inner x x=1)(hx:1+x 0≠0):
 move x (τ8 i)=τ8at x i:=by rw [τ8,move_smul,move_intrinsic x i h hx,τ8at]
def word8(g:Fin 5→Mat6):Mat6:=g 0*g 1*g 2*g 3*g 4
lemma word8_even(g:Fin 5→Mat6)(h:∀i,even (g i)):even (word8 g):=by
 unfold word8
 exact even_mul _ _ (even_mul _ _ (even_mul _ _ (even_mul _ _ (h 0) (h 1)) (h 2)) (h 3)) (h 4)
lemma word8_upper(g:Fin 5→Mat6)(h:∀i,even (g i)):
 upper (word8 g)=upper (g 0)*upper (g 1)*upper (g 2)*upper (g 3)*upper (g 4):=by
 unfold word8
 rw [even_upper_mul _ _ (even_mul _ _ (even_mul _ _ (even_mul _ _ (h 0) (h 1)) (h 2)) (h 3)),
     even_upper_mul _ _ (even_mul _ _ (even_mul _ _ (h 0) (h 1)) (h 2)),
     even_upper_mul _ _ (even_mul _ _ (h 0) (h 1)),even_upper_mul _ _ (h 0)]
lemma north_volume:upper (word8 τ8)=1:=by
 rw [word8_upper τ8 τ8_even]
 simp_rw [upper_tau8]
 exact tau_volume
lemma move_product(x:Vec)(h:inner x x=1)(hx:1+x 0≠0):
 word8 (τ8at x)=move x (word8 τ8):=by
 unfold word8
 simp_rw [←tau8_move x _ h hx]
 rw [move_mul x _ _ h hx,move_mul x _ _ h hx,move_mul x _ _ h hx,move_mul x _ _ h hx]
lemma upper_rot_inv(x:Vec)(h:inner x x=1):
 upper (rot x)*upper (rotBack x)=rotScale x • (1:M):=by
 rw [←even_upper_mul _ _ (rot_even x),(rot_inverse x h).1,upper_smul,upper_one]
theorem τat_volume(x:Vec)(h:inner x x=1)(hx:1+x 0≠0):
 τat x 0*τat x 1*τat x 2*τat x 3*τat x 4=1:=by
 have H:rotScale x≠0:=by unfold rotScale;exact mul_ne_zero (by norm_num) hx
 unfold τat
 rw [←word8_upper (τ8at x) (τ8at_even x),move_product x h hx,
     upper_move x _ (word8_even τ8 τ8_even),north_volume,mul_one,upper_rot_inv x h,
     smul_smul,inv_mul_cancel₀ H,one_smul]
/-- Intrinsic Clifford at this actual orthonormal moving frame.
Projecting to the chirality half is multiplicative because c is even. -/
theorem τat_cliff(x:Vec)(h:inner x x=1)(hx:1+x 0≠0)(i j:Fin 5):
 τat x i*τat x j+τat x j*τat x i=if i=j then (2:ℂ) • (1:M) else 0:=by
 unfold τat τ8at
 rw [←even_upper_mul _ _ (even_smul _ _ (c_even _ _)),←even_upper_mul _ _ (even_smul _ _ (c_even _ _))]
 have V(v:Fin 5):inner x (movingFrame x v)=0:=movingTangent x h hx v
 have E(v w:Fin 5):c x (movingFrame x v)*c x (movingFrame x w)=
    -(slash (movingFrame x v)*slash (movingFrame x w)):=by
  unfold c
  rw [show (slash x*slash (movingFrame x v))*(slash x*slash (movingFrame x w))=
    slash x*(slash (movingFrame x v)*slash x)*slash (movingFrame x w) by noncomm_ring,
    tangent_anti x (movingFrame x v) (V v),mul_neg,neg_mul,←mul_assoc,normal_square x h,one_mul]
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,neg_one_smul,E,neg_neg]
 have U(A B:Mat6):upper A+upper B=upper (A+B):=rfl
 rw [U,cliff_symbol,movingGram x h hx]
 split_ifs
 · rw [upper_smul,upper_one,mul_one]
 · simp [upper]
def GSAt(x:Vec)(i:Fin 5):M32:=oddS (τat x i)
theorem GSAt_volume(x:Vec)(h:inner x x=1)(hx:1+x 0≠0):
 GSAt x 0*GSAt x 1*GSAt x 2*GSAt x 3*GSAt x 4=vs:=by
 unfold GSAt
 rw [ss,es,ss,es,τat_volume x h hx,sVolume,oddS,sK_one]
/-- A constant extrinsic sphere seed satisfies the actual covariant
KSE in this physical local orthonormal frame at any covered point. -/
def sphereJetAt(L:ℝ)(x:Vec)(u:V4)(i:Fin 5):V4:=
 (1/(L:ℂ)) • upperV (Ω x (movingFrame x i) *ᵥ liftSeed u)
lemma upper_mulVec_seed(A:Mat6)(u:V4):upperV (A *ᵥ liftSeed u)=upper A *ᵥ u:=by
 ext i
 simp [upperV,upper,liftSeed,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
theorem sphereJetAt_KSE(L:ℝ)(x:Vec)(u:V4)(i:Fin 5):
 sphereJetAt L x u i=(-Complex.I/(2*(L:ℂ))) • (τat x i *ᵥ u):=by
 unfold sphereJetAt Ω τat τ8at
 rw [upper_mulVec_seed,upper_smul,upper_smul,Matrix.smul_mulVec,Matrix.smul_mulVec,smul_smul,smul_smul]
 congr 1
 simp [mul_assoc,Complex.I_mul_I,div_eq_mul_inv,←mul_assoc,mul_comm]
#print axioms τat_volume
#print axioms τat_cliff
#print axioms GSAt_volume
#print axioms sphereJetAt_KSE
end AdS5CFT4.SUSY.IIBSpin
