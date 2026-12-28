import AdS5CFT4.SUSY.SchurGiantCenterFrame
import AdS5CFT4.SUSY.SchurGiantPlaneRotation
/-! Actual center-time integration of the physical IIB Killing
spinor equation, using regular Cartesian center coframe (spin
connection zero there). The fixed internal-plane projector
commutes with this actual evolution; latitude and time dependence
do not reduce its preserved seed space further. Classical BPS
trajectory in the given background; not full nonlinear κ action. -/
noncomputable section
open Matrix BigOperators Real
open scoped Kronecker
namespace AdS5CFT4.SUSY.IIBSpin

def centerGamma:M16:=aK (gLower 0)
lemma centerGamma_square:centerGamma*centerGamma= -1:=by
 unfold centerGamma
 rw [aK_mul,lower_diag]
 have E:(η (0:Fin 5):ℂ) • (1:M)= -(1:M):=by norm_num [η]
 rw [E,show -(1:M)=(-1:ℂ) • (1:M) by simp,aK_smul,aK_one,neg_one_smul]
def centerSpin(L t:ℝ)(v:V16):V16:=
 cos (t/(2*L)) • v+sin (t/(2*L)) • (centerGamma *ᵥ v)
theorem centerSpin_deriv(L t:ℝ)(v:V16):
 HasDerivAt (fun u=>centerSpin L u v)
  ((-(sin (t/(2*L)))/(2*L):ℝ) • v+
    (cos (t/(2*L))/(2*L):ℝ) • (centerGamma *ᵥ v)) t:=by
 unfold centerSpin
 have H:HasDerivAt (fun r:ℝ=>r/(2*L)) (1/(2*L)) t:=(hasDerivAt_id' t).div_const _
 have A:=H.cos
 have B:=H.sin
 convert (A.smul_const v).add (B.smul_const (centerGamma *ᵥ v)) using 1
 module
theorem centerSpinKSE(L t:ℝ)(v:V16):
 HasDerivAt (fun u=>centerSpin L u v)
 ((1/(2*L):ℝ) • (centerGamma *ᵥ centerSpin L t v)) t:=by
 convert centerSpin_deriv L t v using 1
 unfold centerSpin
 rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
     centerGamma_square,Matrix.neg_mulVec,Matrix.one_mulVec]
 module
lemma centerSpin_neg(L t:ℝ)(v:V16):centerSpin L t (-v)= -centerSpin L t v:=by
 simp [centerSpin,Matrix.mulVec_neg,smul_neg,neg_add,add_comm]
theorem centerSpin_inverse(L t:ℝ)(v:V16):centerSpin L (-t) (centerSpin L t v)=v:=by
 unfold centerSpin
 rw [show -t/(2*L)= -(t/(2*L)) by ring,Real.cos_neg,Real.sin_neg]
 simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,centerGamma_square,
  Matrix.neg_mulVec,Matrix.one_mulVec,smul_add,smul_smul,smul_neg,neg_smul]
 calc
  _=(cos (t/(2*L))^2+sin (t/(2*L))^2) • v:=by module
  _=_:=by rw [add_comm,Real.sin_sq_add_cos_sq,one_smul]
lemma giant_center_comm:giantConstantA*centerGamma=centerGamma*giantConstantA:=by
 unfold giantConstantA centerGamma aK
 rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,mul_one,one_mul]
theorem giant_center_intertwine(L t:ℝ)(v:V16):
 giantConstantA *ᵥ centerSpin L t v=centerSpin L t (giantConstantA *ᵥ v):=by
 unfold centerSpin
 rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
     giant_center_comm,←Matrix.mulVec_mulVec]
theorem center_preserves_plane_iff(L t:ℝ)(v:V16):
 giantConstantA *ᵥ centerSpin L t v= -centerSpin L t v↔giantConstantA *ᵥ v= -v:=by
 rw [giant_center_intertwine,←centerSpin_neg]
 constructor
 · intro E
   have F:=congrArg (centerSpin L (-t)) E
   simpa [centerSpin_inverse] using F
 · intro E;rw [E]
theorem genuine_giant_time_seed(L t:ℝ)(m:SV)(hm:SphereSpin.inner m m=1)
 (h0:SphereSpin.inner (SphereSpin.axis 0) m=0)(h1:SphereSpin.inner (SphereSpin.axis 1) m=0)
 (c s:ℝ)(v:V16):
 giantGate (giantPlaneAt (t/L) m hm h0 h1) c s *ᵥ centerSpin L t v=
 centerSpin L t v↔giantConstantA *ᵥ v= -v:=by
 rw [giant_gate_constant_seed,center_preserves_plane_iff]
#print axioms centerSpinKSE
#print axioms centerSpin_inverse
#print axioms genuine_giant_time_seed
end AdS5CFT4.SUSY.IIBSpin
