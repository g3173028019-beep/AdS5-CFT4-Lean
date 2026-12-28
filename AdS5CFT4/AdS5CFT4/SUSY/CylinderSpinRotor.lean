import AdS5CFT4.SUSY.CylinderClifford
import AdS5CFT4.SUSY.CylinderTimeJet
import Mathlib.Analysis.Complex.Trigonometric
/-! Actual Lorentzian positive-MW rotor for the N=4 conformal
Killing-spinor system on the round Lorentzian cylinder. Here
a=−s/(2R) with s=+1 for left and s=−1 for right frame.
The local odd equation ∇_μ ε=Γ_μ η is the source CKS input. -/
noncomputable section
namespace AdS5CFT4.SUSY.IIBSpin.Cylinder
open Matrix Dyon
open Real
lemma pair_even(i j:I10):evenOp (g10 i*g10 j):=by
 unfold evenOp
 rw [←mul_assoc,chirality_anti10,neg_mul,mul_assoc,chirality_anti10,mul_neg,neg_neg,←mul_assoc]
lemma rotor_even:evenOp rotorGen:=by
 rw [show rotorGen=(T*sp 0)*(sp 1*sp 2) by unfold rotorGen vol;noncomm_ring]
 exact evenMul (pair_even _ _) (pair_even _ _)
lemma rotor_real:realOperator rotorGen:=by
 unfold rotorGen vol sp
 exact realOp_mul (Majorana_Clifford _) (realOp_mul (realOp_mul (Majorana_Clifford _) (Majorana_Clifford _)) (Majorana_Clifford _))
def rotor(a t:ℝ):M32:=(cos (a*t):ℂ) • (1:M32)+(sin (a*t):ℂ) • rotorGen
lemma wave_even(a t:ℝ):evenOp (rotor a t):=evenAdd (evenSmul _ (by unfold evenOp;rw [mul_one,one_mul])) (evenSmul _ rotor_even)
lemma wave_real(a t:ℝ):realOperator (rotor a t):=
 realOp_add (realOp_real_smul _ _ (by intro v;simp)) (realOp_real_smul _ _ rotor_real)
def wave(a t:ℝ)(v:V32):V32:=rotor a t*ᵥ v
lemma wave_read(a t:ℝ)(v:V32):wave a t v=cos (a*t) • v+sin (a*t) • (rotorGen*ᵥ v):=by
 rw [wave,rotor,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec];rfl
lemma wave_zero(a:ℝ)(v:V32):wave a 0 v=v:=by simp [wave_read]
lemma wave_chiral(a t:ℝ)(v:V32)(H:chirality*ᵥ v=v):chirality*ᵥ wave a t v=wave a t v:=by
 rw [wave,Matrix.mulVec_mulVec,show chirality*rotor a t=rotor a t*chirality from wave_even a t,←Matrix.mulVec_mulVec,H]
lemma wave_Majorana(a t:ℝ)(v:V32)(H:majoranaC v=v):majoranaC (wave a t v)=wave a t v:=by
 rw [wave,wave_real a t,H]
lemma rotor_wave(a t:ℝ)(v:V32):rotorGen*ᵥ wave a t v=
 cos (a*t) • (rotorGen*ᵥ v)-sin (a*t) • v:=by
 rw [wave_read,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
 rotor_square,Matrix.neg_mulVec,Matrix.one_mulVec,smul_neg,sub_eq_add_neg]
theorem actual_time_Jet(a t:ℝ)(v:V32)(q:S32):
 HasDerivAt (fun x=>(wave a x v) q) (a • ((rotorGen*ᵥ wave a t v) q)) t:=by
 have A:=AdS5CFT4.SUSY.Cylinder.rotor_derivative a t (v q) ((rotorGen*ᵥ v) q)
 have F:(fun x=>(wave a x v) q)=(fun x:ℝ=>cos (a*x) • v q+sin (a*x) • ((rotorGen*ᵥ v) q)):=by
  funext x
  rw [wave_read,Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
 have E:=congrFun (rotor_wave a t v) q
 simp only [Pi.sub_apply,Pi.smul_apply] at E
 rw [F,E]
 exact A
lemma phase_mode(a t:ℝ)(v:V32)(s:ℝ)(H:rotorGen*ᵥ v=((s:ℂ)*Complex.I) • v):
 wave a t v=((cos (a*t):ℂ)+(sin (a*t):ℂ)*(s:ℂ)*Complex.I) • v:=by
 rw [wave_read,H]
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul,←add_smul,mul_assoc] <;>rfl
theorem positive_phase(a t:ℝ)(v:V32)(H:rotorGen*ᵥ v=Complex.I • v):
 wave a t v=Complex.exp ((a*t:ℝ)*Complex.I) • v:=by
 have E:=phase_mode a t v 1 (by simpa using H)
 rw [E,Complex.exp_ofReal_mul_I]
 push_cast
 simp [mul_assoc]
theorem negative_phase(a t:ℝ)(v:V32)(H:rotorGen*ᵥ v= -(Complex.I • v)):
 wave a t v=Complex.exp ((-(a*t):ℝ)*Complex.I) • v:=by
 have E:=phase_mode a t v (-1) (by simpa [neg_smul] using H)
 rw [E]
 have F:Complex.exp (((-(a*t):ℝ):ℂ)*Complex.I)=(cos (a*t):ℂ)-(sin (a*t):ℂ)*Complex.I:=by
  rw [Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg]
  push_cast;ring
 rw [F]
 congr 1
 push_cast;ring
#print axioms wave_chiral
#print axioms wave_Majorana
#print axioms actual_time_Jet
#print axioms positive_phase
#print axioms negative_phase
end AdS5CFT4.SUSY.IIBSpin.Cylinder
