import AdS5CFT4.SUSY.SurfaceD3SeedDictionary
/-! The genuine previously solved Poincare Killing spinor on the
actual tilted surface embedding, not an independently selected
ansatz. In terms of the true bulk z=y and tilt σ=sinh u,
x⊥=σ y e^{iψ}. Every dependence is kept, including the two
parallel coordinates. Sphere spinors in the actual intrinsic
ambient trivialization are the earlier packed constant seeds. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY

def gwBoundary(t l σ y ψ:ℝ):Boundary:=![t,l,σ*y*cos ψ,σ*y*sin ψ]
def parallel0:M16:=aK (gLower 0)
def parallel1:M16:=aK (gLower 1)
def tiltedPlus(σ ψ:ℝ)(f:V16):V16:=f1Rplus f+(σ:ℂ) • (n16 ψ *ᵥ f1Rplus f)
def parallelMinus(t l:ℝ)(f:V16):V16:=
 f1Rminus f+(t:ℂ) • (parallel0 *ᵥ f1Rplus f)+(l:ℂ) • (parallel1 *ᵥ f1Rplus f)
def gwWave(t l σ y ψ:ℝ)(f:V16):V16:=
 (y^(1/2:ℝ):ℝ) • tiltedPlus σ ψ f+(y^(-1/2:ℝ):ℝ) • parallelMinus t l f

lemma an_read(ψ:ℝ)(a:V4):an ψ *ᵥ a=
 Real.cos ψ • (gLower 2 *ᵥ a)+Real.sin ψ • (gLower 3 *ᵥ a):=by
 rw [an,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec]
 rfl
lemma bx_gw(t l σ y ψ:ℝ)(a:V4):
 bx (gwBoundary t l σ y ψ) a=t • (gLower 0 *ᵥ a)+l • (gLower 1 *ᵥ a)+
 (σ*y:ℝ) • (an ψ *ᵥ a):=by
 unfold bx gwBoundary
 simp [Fin.sum_univ_succ,an_read]
 module
lemma gw_rpow{y:ℝ}(hy:0<y):y^(-1/2:ℝ)*y=y^(1/2:ℝ):=by
 calc
  _=y^(-1/2:ℝ)*y^(1:ℝ):=by rw [Real.rpow_one]
  _=_:=by rw [←Real.rpow_add hy];congr 1;ring
lemma gw_rowWave(t l σ y ψ:ℝ)(hy:0<y)(a:V4):
 seedWave a (gwBoundary t l σ y ψ) y=
 (y^(1/2:ℝ):ℝ) • (pPlus a+σ • (an ψ *ᵥ pPlus a))+
 (y^(-1/2:ℝ):ℝ) • (pMinus a+t • (gLower 0 *ᵥ pPlus a)+l • (gLower 1 *ᵥ pPlus a)):=by
 unfold seedWave wave
 rw [bx_gw]
 simp only [smul_add,smul_smul]
 have E:y^(-1/2:ℝ)*(σ*y)=y^(1/2:ℝ)*σ:=by rw [mul_comm σ y,←mul_assoc,gw_rpow hy]
 rw [E]
 module
theorem packed_gw(t l σ y ψ:ℝ)(hy:0<y)(f:V16):
 packed f (gwBoundary t l σ y ψ) y=left (gwWave t l σ y ψ f):=by
 ext p;rcases p with p|p
 · rcases p with ⟨i,j⟩
   rw [packed_entry]
   change seedWave (seedRow f i) (gwBoundary t l σ y ψ) y j=gwWave t l σ y ψ f (i,j)
   rw [gw_rowWave t l σ y ψ hy]
   unfold gwWave tiltedPlus parallelMinus n16 parallel0 parallel1
   simp only [Pi.add_apply,Pi.smul_apply,aK_rows,f1plus_row]
   rw [←f1plus_row f i,←f1minus_row f i]
   rfl
 · rw [packed_right_zero];rfl
lemma parallel0_radial:ar*parallel0= -(parallel0*ar):=by
 rw [ar,parallel0,aK_mul,aK_mul,show rGamma*gLower 0= -(gLower 0*rGamma) by rw [lower_anticomm 0 (by decide),neg_neg],surface_aK_neg]
lemma parallel1_radial:ar*parallel1= -(parallel1*ar):=by
 rw [ar,parallel1,aK_mul,aK_mul,show rGamma*gLower 1= -(gLower 1*rGamma) by rw [lower_anticomm 1 (by decide),neg_neg],surface_aK_neg]
lemma parallelMinus_eig(t l:ℝ)(f:V16):ar *ᵥ parallelMinus t l f= -parallelMinus t l f:=by
 unfold parallelMinus
 simp only [Matrix.mulVec_add,Matrix.mulVec_smul,rm_eig]
 rw [Matrix.mulVec_mulVec,parallel0_radial,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,rp_eig,
     Matrix.mulVec_mulVec,parallel1_radial,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,rp_eig]
 module
lemma parallelMinus_gate(t l:ℝ)(f:V16)(h:seedGate eqτ *ᵥ f=f):
 seedGate eqτ *ᵥ parallelMinus t l f=parallelMinus t l f:=by
 unfold parallelMinus
 simp only [Matrix.mulVec_add,Matrix.mulVec_smul,gate_rm,h]
 have E0:seedGate eqτ*parallel0=parallel0*seedGate eqτ:=gate_parallel 0 (by decide) (by decide)
 have E1:seedGate eqτ*parallel1=parallel1*seedGate eqτ:=gate_parallel 1 (by decide) (by decide)
 rw [Matrix.mulVec_mulVec,E0,←Matrix.mulVec_mulVec,gate_rp,h,
     Matrix.mulVec_mulVec,E1,←Matrix.mulVec_mulVec,gate_rp,h]
#print axioms packed_gw
#print axioms parallelMinus_eig
#print axioms parallelMinus_gate
end AdS5CFT4.SUSY.IIBSpin.SurfaceSUSY
