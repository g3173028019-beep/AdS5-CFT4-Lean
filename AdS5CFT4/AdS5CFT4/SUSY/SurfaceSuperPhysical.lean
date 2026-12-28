import AdS5CFT4.SUSY.SurfaceSuperBasis
/-! Identify the actual Gukov–Witten four-gamma seed projection
with the neutral odd space of the su(2,2|4) supermatrix carrier.
The frame intertwines both independent Clifford rotations, and
its Gram is 2I, so necessity is not just one direction. The
physical frame is a complex basis of the positive Weyl spinor;
one complex coefficient parametrizes two real IIB MW parameters. -/
noncomputable section
open Matrix BigOperators
open scoped Kronecker
namespace AdS5CFT4.SUSY.Super.Surface
open IIBSpin IIBSpin.SurfaceSUSY

abbrev OddIndex:=F4×T4
def physicalFrame:Matrix S16 OddIndex ℂ:=sFrame ⊗ₖ aFrame
def jointWeight:Matrix OddIndex OddIndex ℂ:=JF ⊗ₖ JT
def components(B:SpinFlavor):OddIndex→ℂ:=fun p=>B p.2 p.1
def physicalSeed(B:SpinFlavor):V16:=physicalFrame *ᵥ components B

lemma frame_gram:physicalFrameᴴ*physicalFrame=(2:ℂ) • (1:Matrix OddIndex OddIndex ℂ):=by
 rw [physicalFrame,Matrix.conjTranspose_kronecker,←Matrix.mul_kronecker_mul,s_frame_gram,a_frame_unit,
   Matrix.smul_kronecker,Matrix.one_kronecker_one]
lemma frame_inj:Function.Injective (fun v:OddIndex→ℂ=>physicalFrame *ᵥ v):=by
 intro v w Hh
 have E:=congrArg (fun x:V16=>physicalFrameᴴ *ᵥ x) Hh
 rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,frame_gram,Matrix.smul_mulVec,Matrix.one_mulVec,
   Matrix.smul_mulVec,Matrix.one_mulVec] at E
 exact smul_right_injective (OddIndex→ℂ) (by norm_num : (2:ℂ)≠0) E
lemma frame_surj:Function.Surjective (fun v:OddIndex→ℂ=>physicalFrame *ᵥ v):=by
 have H:Module.finrank ℂ (OddIndex→ℂ)=Module.finrank ℂ V16:=by
  simp [Module.finrank_pi_fintype,OddIndex,S16,F4,T4,S2,SchurKK.Spin,SchurKK.Two]
 exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank H
   (f:=physicalFrame.mulVecLin)).mp frame_inj
theorem physicalSeed_surj:Function.Surjective physicalSeed:=by
 intro v
 rcases frame_surj v with ⟨w,hw⟩
 exact ⟨fun i j=>w (j,i),hw⟩
lemma gate_intertwine:gwH16*physicalFrame= -(physicalFrame*jointWeight):=by
 rw [gwH16,aK,sK,←Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,physicalFrame,
   ←Matrix.mul_kronecker_mul,s_frame_normal,a_frame_normal,
   Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,Complex.I_mul_I,neg_one_smul,
   Matrix.mul_kronecker_mul,jointWeight]
lemma weight_diagonal:jointWeight=diagonal (fun p:OddIndex=>fWeight p.1*tWeight p.2):=by
 rw [jointWeight,JT,JF,Matrix.diagonal_kronecker_diagonal]
lemma f_square(j:F4):fWeight j*fWeight j=1:=by fin_cases j <;>norm_num [fWeight]
lemma joint_fixed(B:SpinFlavor):jointWeight *ᵥ components B=components B ↔ chargedOdd B:=by
 rw [weight_diagonal]
 constructor
 · intro E
   ext i j
   have h:fWeight j*tWeight i*B i j=B i j:=by
    simpa [components,Matrix.mulVec,dotProduct,Matrix.diagonal_apply] using
      congrArg (fun v:OddIndex→ℂ=>v (j,i)) E
   simp only [JT,JF,Matrix.diagonal_mul,Matrix.mul_diagonal]
   calc
    tWeight i*B i j=fWeight j*(fWeight j*tWeight i*B i j):=by
     rw [show fWeight j*(fWeight j*tWeight i*B i j)=
       (fWeight j*fWeight j)*(tWeight i*B i j) by ring,f_square,one_mul]
    _=fWeight j*B i j:=by rw [h]
    _=B i j*fWeight j:=mul_comm _ _
 · intro E
   ext p
   rcases p with ⟨j,i⟩
   have h:tWeight i*B i j=B i j*fWeight j:=by
    simpa [JT,JF,Matrix.diagonal_mul,Matrix.mul_diagonal] using congrArg (fun M:SpinFlavor=>M i j) E
   simp only [components,Matrix.mulVec,dotProduct]
   rw [show (∑ k:OddIndex,diagonal (fun p:OddIndex=>fWeight p.1*tWeight p.2) (j,i) k*
       B k.2 k.1)=fWeight j*tWeight i*B i j by simp [Matrix.diagonal_apply]]
   calc
    fWeight j*tWeight i*B i j=fWeight j*(tWeight i*B i j):=by ring
    _=fWeight j*(B i j*fWeight j):=by rw [h]
    _=B i j*(fWeight j*fWeight j):=by ring
    _=B i j:=by rw [f_square,mul_one]

theorem physical_gate_iff(B:SpinFlavor):
 gwH16 *ᵥ physicalSeed B= -physicalSeed B ↔ chargedOdd B:=by
 rw [physicalSeed,Matrix.mulVec_mulVec,gate_intertwine,Matrix.neg_mulVec,neg_inj,
   ←Matrix.mulVec_mulVec,frame_inj.eq_iff,joint_fixed]

#print axioms frame_gram
#print axioms physicalSeed_surj
#print axioms gate_intertwine
#print axioms physical_gate_iff
end AdS5CFT4.SUSY.Super.Surface
