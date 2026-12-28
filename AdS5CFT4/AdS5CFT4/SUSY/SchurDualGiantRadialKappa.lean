import AdS5CFT4.SUSY.SchurDualGiantKappaVolume
import AdS5CFT4.SUSY.SchurGiantCenterTime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Dual giant: the actual radial Killing transport conjugates the
radius-dependent κ condition into exactly the same fixed plane as
the S5 giant. The radial coframe is e^r=L dα, e^t=coshα dt,
e^i=L sinhα ê^i; all mixed radial Cartan connection one-forms
have only tangential legs, giving ∂αψ=Γ_r ψ/2 in this chosen
global radial frame. Classical background; no claim of all
worldvolume excitations. -/
noncomputable section
open Matrix BigOperators Real
open scoped Kronecker
namespace AdS5CFT4.SUSY.IIBSpin
lemma dualRadial_square:dualRadial*dualRadial=1:=by
 unfold dualRadial
 rw [aK_mul,r_square,aK_one]
lemma dualAR:giantConstantA*dualRadial= -(dualRadial*giantConstantA):=by
 unfold dualRadial giantConstantA aK
 rw [←Matrix.mul_kronecker_mul,←Matrix.mul_kronecker_mul,mul_one,one_mul,
     show gLower 0*rGamma= -(rGamma*gLower 0) by exact lower_anticomm 0 (by decide)]
 ext ⟨i,j⟩ ⟨k,l⟩
 simp [Matrix.kronecker_apply]
def radialLift(α:ℝ):M16:=cosh (α/2) • 1+sinh (α/2) • dualRadial
def radialSpin(α:ℝ)(v:V16):V16:=radialLift α *ᵥ v
lemma radialLift_inverse(α:ℝ):radialLift α*radialLift (-α)=1:=by
 unfold radialLift
 rw [show -α/2= -(α/2) by ring,Real.cosh_neg,Real.sinh_neg]
 simp only [Matrix.add_mul,Matrix.mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,mul_one,
  dualRadial_square]
 calc
  _=(cosh (α/2)^2-sinh (α/2)^2) • (1:M16):=by module
  _=_:=by rw [Real.cosh_sq_sub_sinh_sq,one_smul]
lemma radialLift_inverse_left(α:ℝ):radialLift (-α)*radialLift α=1:=by
 simpa using radialLift_inverse (-α)
lemma radialSpin_read(α:ℝ)(v:V16):radialSpin α v=
 cosh (α/2) • v+sinh (α/2) • (dualRadial *ᵥ v):=by
 unfold radialSpin radialLift
 rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
theorem radialSpinKSE(α:ℝ)(v:V16):
 HasDerivAt (fun t=>radialSpin t v) ((1/2:ℝ) • (dualRadial *ᵥ radialSpin α v)) α:=by
 have H:HasDerivAt (fun t:ℝ=>t/2) (1/2) α:=(hasDerivAt_id' α).div_const 2
 have C:=H.cosh
 have S:=H.sinh
 simp_rw [radialSpin_read]
 rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_mulVec,dualRadial_square,Matrix.one_mulVec]
 convert (C.smul_const v).add (S.smul_const (dualRadial *ᵥ v)) using 1
 module
lemma hyper_cross(α:ℝ):
 cosh α*sinh (α/2)-sinh α*cosh (α/2)= -sinh (α/2) ∧
 cosh α*cosh (α/2)-sinh α*sinh (α/2)=cosh (α/2):=by
 have E:=Real.cosh_sq_sub_sinh_sq (α/2)
 have A:cosh α=cosh (α/2)^2+sinh (α/2)^2:=by
  rw [←Real.cosh_two_mul];congr 1;ring
 have B:sinh α=2*sinh (α/2)*cosh (α/2):=by
  rw [←Real.sinh_two_mul];congr 1;ring
 rw [A,B]
 constructor
 · linear_combination -(sinh (α/2))*E
 · linear_combination cosh (α/2)*E
lemma gate_times_radius(a b:ℝ)(hb:b≠0):
 b • dualGate a b=(a • (1:M16)-giantConstantA)*dualRadial:=by
 unfold dualGate
 rw [smul_smul]
 have H:b*(1/b)=1:=by field_simp
 rw [H,one_smul]
theorem dual_gate_factor{α:ℝ}(hα:0<α):
 sinh α • (dualGate (cosh α) (sinh α)*radialLift α-radialLift α)=
 dualRadial*radialLift (-α)*(1+giantConstantA):=by
 have H:0<sinh α:=Real.sinh_pos_iff.mpr hα
 have E:=hyper_cross α
 rw [smul_sub,←smul_mul_assoc,gate_times_radius _ _ H.ne']
 unfold radialLift
 rw [show -α/2= -(α/2) by ring,Real.cosh_neg,Real.sinh_neg]
 have AR:dualRadial*giantConstantA= -(giantConstantA*dualRadial):=by rw [dualAR,neg_neg]
 simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,smul_mul_assoc,mul_smul_comm,
   smul_smul,one_mul,mul_one,dualRadial_square,smul_add,smul_sub]
 -- Isolate the two real coefficient identities; all remaining
 -- matrix atoms are the actual fixed Clifford matrices.
 calc
  _=(cosh α*sinh (α/2)-sinh α*cosh (α/2)) • (1:M16)
      +(cosh α*cosh (α/2)-sinh α*sinh (α/2)) • dualRadial
      -cosh (α/2) • (giantConstantA*dualRadial)-sinh (α/2) • giantConstantA:=by
       rw [mul_assoc,dualRadial_square,mul_one];module
  _=(-sinh (α/2)) • (1:M16)+cosh (α/2) • dualRadial
      -cosh (α/2) • (giantConstantA*dualRadial)-sinh (α/2) • giantConstantA:=by rw [E.1,E.2]
  _=_:=by rw [AR];module
theorem dual_projection_same{α:ℝ}(hα:0<α)(v:V16):
 dualGate (cosh α) (sinh α) *ᵥ radialSpin α v=radialSpin α v↔
 giantConstantA *ᵥ v= -v:=by
 have H:0<sinh α:=Real.sinh_pos_iff.mpr hα
 constructor
 · intro E
   have Z:(dualGate (cosh α) (sinh α)*radialLift α-radialLift α) *ᵥ v=0:=by
    rw [Matrix.sub_mulVec,←Matrix.mulVec_mulVec]
    change dualGate (cosh α) (sinh α) *ᵥ radialSpin α v-radialSpin α v=0
    rw [E,sub_self]
   have U:((dualRadial*radialLift (-α))*(1+giantConstantA)) *ᵥ v=0:=by
    rw [←dual_gate_factor hα,Matrix.smul_mulVec,Z,smul_zero]
   have J:=congrArg (fun w:V16=>(radialLift α*dualRadial) *ᵥ w) U
   rw [Matrix.mulVec_mulVec,
    show (radialLift α*dualRadial)*(dualRadial*radialLift (-α)*(1+giantConstantA))=
       (radialLift α*(dualRadial*dualRadial)*radialLift (-α))*(1+giantConstantA) by noncomm_ring,
    dualRadial_square,mul_one,radialLift_inverse,one_mul,Matrix.mulVec_zero,Matrix.add_mulVec,Matrix.one_mulVec] at J
   exact eq_neg_of_add_eq_zero_right J
 · intro E
   have U:((dualRadial*radialLift (-α))*(1+giantConstantA)) *ᵥ v=0:=by
    rw [←Matrix.mulVec_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,E,add_neg_cancel,Matrix.mulVec_zero]
   rw [←dual_gate_factor hα,Matrix.smul_mulVec] at U
   have J: (dualGate (cosh α) (sinh α)*radialLift α-radialLift α) *ᵥ v=0:=
     (smul_eq_zero.mp U).resolve_left H.ne'
   rw [Matrix.sub_mulVec,←Matrix.mulVec_mulVec] at J
   exact sub_eq_zero.mp J
theorem dual_giant_full_time_plane{α:ℝ}(hα:0<α)(L t:ℝ)(v:V16):
 dualGate (cosh α) (sinh α) *ᵥ radialSpin α (centerSpin L t v)=
 radialSpin α (centerSpin L t v)↔giantConstantA *ᵥ v= -v:=by
 rw [dual_projection_same hα,center_preserves_plane_iff]
#print axioms radialSpinKSE
#print axioms dual_gate_factor
#print axioms dual_projection_same
#print axioms dual_giant_full_time_plane
end AdS5CFT4.SUSY.IIBSpin
