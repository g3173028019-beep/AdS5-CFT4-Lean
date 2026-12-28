import AdS5CFT4.SUSY.SchurS5Projection
import Mathlib.Analysis.Calculus.Deriv.Pow
/-! A genuine polarized tower of homogeneous ambient monogenic
spinors. Restricting to the unit round S5 and including the induced
extrinsic spin connection gives the negative intrinsic Dirac branch.
The physical IIB RR and vector-spinor mixing shifts are separate. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SphereSpin
def Z(x:Vec):ℂ:=inner pol x
def mode (w:Spin6→ℂ)(k:ℕ)(x:Vec):Spin6→ℂ:=Z x^k • w
def dmode (w:Spin6→ℂ)(k:ℕ)(x v:Vec):Spin6→ℂ:=((k:ℂ)*Z x^(k-1)*Z v) • w
abbrev spinor:=mode v0
abbrev dspin:=dmode v0
lemma phase_path(x v:Vec)(t:ℝ):Z (x+(t:ℂ) • v)=Z x+(t:ℂ)*Z v:=by
 simp [Z,inner,mul_add,mul_left_comm,Finset.sum_add_distrib,Finset.mul_sum]
lemma phase_derivative(x v:Vec):HasDerivAt (fun t:ℝ=>Z (x+(t:ℂ) • v)) (Z v) 0:=by
 simp_rw [phase_path]
 simpa using ((Complex.ofRealCLM.hasDerivAt (x:=0)).mul_const (Z v)).const_add (Z x)
theorem mode_derivative(w:Spin6→ℂ)(k:ℕ)(x v:Vec)(a:Spin6):
 HasDerivAt (fun t:ℝ=>mode w k (x+(t:ℂ) • v) a) (dmode w k x v a) 0:=by
 have E:=((phase_derivative x v).pow k).mul_const (w a)
 simpa [mode,dmode,mul_assoc,mul_left_comm,mul_comm] using E
theorem spinor_derivative(k:ℕ)(x v:Vec)(a:Spin6):
 HasDerivAt (fun t:ℝ=>spinor k (x+(t:ℂ) • v) a) (dspin k x v a) 0:=
 mode_derivative v0 k x v a
def derivativeSymbol(x:Vec):Mat6:=∑i,Z (tangent x i) • c x (tangent x i)
lemma symbol_formula(x:Vec)(h:inner x x=1):
 derivativeSymbol x=slash x*(slash pol-Z x • slash x):=by
 unfold derivativeSymbol c
 simp_rw [←mul_smul_comm]
 rw [←Finset.mul_sum]
 exact congrArg (fun A:Mat6=>slash x*A) (projected_symbol x pol h)
lemma symbol_action(x:Vec)(w:Spin6→ℂ)(h:inner x x=1)(hw:slash pol *ᵥ w=0):derivativeSymbol x *ᵥ w= -(Z x • w):=by
 rw [symbol_formula x h,mul_sub,mul_smul_comm,normal_square x h,Matrix.sub_mulVec,
     ←Matrix.mulVec_mulVec,hw,Matrix.mulVec_zero,Matrix.smul_mulVec,Matrix.one_mulVec,zero_sub]
lemma dirac_derivative(w:Spin6→ℂ)(k:ℕ)(x:Vec)(h:inner x x=1)(hw:slash pol *ᵥ w=0):
 ∑i,c x (tangent x i) *ᵥ dmode w k x (tangent x i)= -(k:ℂ) • mode w k x:=by
 calc
  _=∑i,((k:ℂ)*Z x^(k-1)) • ((Z (tangent x i) • c x (tangent x i)) *ᵥ w):=by
   apply Finset.sum_congr rfl;intro i hi
   rw [dmode,Matrix.mulVec_smul,Matrix.smul_mulVec,smul_smul]
  _=((k:ℂ)*Z x^(k-1)) • (derivativeSymbol x *ᵥ w):=by
   rw [←Finset.smul_sum,←Matrix.sum_mulVec,derivativeSymbol]
  _=_:=by
   rw [symbol_action x w h hw,smul_neg,smul_smul]
   cases k with
   | zero=>simp [mode]
   | succ k=>
     simp only [mode,Nat.cast_succ,Nat.succ_sub_one,pow_succ,smul_smul,←neg_smul]
     congr 1 <;>ring
def diracMode(w:Spin6→ℂ)(k:ℕ)(x:Vec):Spin6→ℂ:=
 ∑i,c x (tangent x i) *ᵥ (dmode w k x (tangent x i)+Ω x (tangent x i) *ᵥ mode w k x)
theorem negative_mode(w:Spin6→ℂ)(k:ℕ)(x:Vec)(h:inner x x=1)(hw:slash pol *ᵥ w=0):
 diracMode w k x=(-(k:ℂ)-5/2) • mode w k x:=by
 unfold diracMode
 simp_rw [Matrix.mulVec_add,Matrix.mulVec_mulVec]
 rw [Finset.sum_add_distrib,dirac_derivative w k x h hw,←Matrix.sum_mulVec,
     correction_sum x h,Matrix.smul_mulVec,Matrix.one_mulVec,←add_smul]
 congr 1
 ring
abbrev sphereDirac:=diracMode v0
theorem negative_branch(k:ℕ)(x:Vec)(h:inner x x=1):
 sphereDirac k x=(-(k:ℂ)-5/2) • spinor k x:=
 negative_mode v0 k x h null_polarized
theorem eigenspinor_chiral(k:ℕ)(x:Vec):χ *ᵥ spinor k x=spinor k x:=by
 rw [spinor,mode,Matrix.mulVec_smul,positive_chiral]
theorem nonzero_at_unit(k:ℕ):spinor k (axis 0)=v0:=by
 rw [spinor,mode,Z,polarized_phase]
 simp [axis]
theorem unit_test:inner (axis 0) (axis 0)=1:=by rw [inner_axis_right];simp [axis]
#print axioms spinor_derivative
#print axioms negative_branch
#print axioms eigenspinor_chiral
#print axioms nonzero_at_unit
end AdS5CFT4.SUSY.SphereSpin
