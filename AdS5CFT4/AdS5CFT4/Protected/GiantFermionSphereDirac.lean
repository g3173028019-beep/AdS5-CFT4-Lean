import AdS5CFT4.Protected.GiantWorldvolumeVectorMode
import AdS5CFT4.Protected.GiantFermionPauli

/-! The genuine spatial spin connection on the maximal D3 worldvolume
unit quaternion S³, in the actual left-invariant orthonormal tangent
frame. The old 4/3 input is only induced sphere geometry/differentiation,
not any ABJM fermion spectrum. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFermion
open AdS5CFT4.SUSY.IIBSpin AdS5CFT4.SUSY.SchurKK
open AdS4CFT3.OneLoop.Frame
open AdS5CFT4.Protected.GiantFluct (seedOrbital seed_diff E_scale)
open Matrix Finset Complex
open scoped Quaternion RealInnerProductSpace
abbrev SpinField:=H→W2

/-- Coefficients ω_jk(E_i)=<e_j,∇_i e_k>; the actual connection of
the quaternion frame has ε_ikj. -/
def intrinsicOmega(i j k:Fin 3):ℝ:=eps i k j

theorem true_intrinsic_connection{q:H}(hq:‖q‖=1)(i j k:Fin 3):
 inner ℝ (AdS4CFT3.OneLoop.Frame.frame j q)
   (AdS4CFT3.OneLoop.Frame.tangentProjection q (fderiv ℝ (AdS4CFT3.OneLoop.Frame.frame k) q (AdS4CFT3.OneLoop.Frame.frame i q)))=
 intrinsicOmega i j k:=by
 rw [frame_connection hq]
 simp only [inner_sum,real_inner_smul_right,frame_orthonormal hq]
 fin_cases j <;>simp [intrinsicOmega,Fin.sum_univ_three]

def intrinsicSpin(i:Fin 3):AdS5CFT4.SUSY.Bispinor:=
 (1/4:ℂ) • ∑j:Fin 3,∑k:Fin 3,(intrinsicOmega i j k:ℂ) • (sig j*sig k)

theorem literal_intrinsic_spin(i:Fin 3):intrinsicSpin i=(-Complex.I/2) • sig i:=by
 fin_cases i <;>ext a b <;>fin_cases a <;>fin_cases b <;>
  norm_num [intrinsicSpin,intrinsicOmega,eps,sig,AdS5CFT4.SUSY.pauli,Fin.sum_univ_three,
   Fin.sum_univ_two,Matrix.mul_apply,Complex.I_mul_I,Complex.I_sq] <;>ring_nf <;>norm_num [Complex.I_sq]

/-- Covariant Dirac operator iσ_i(∂_{e_i}+ω_i) in the positive
Pauli sector selected inside the original Weyl Clifford factor. -/
def bareDirac(F:SpinField)(q:H):W2:=
 ∑i:Fin 3,sig i *ᵥ (fun a=>E i (fun x=>F x a) q)

def spatialDirac(F:SpinField)(q:H):W2:=
 Complex.I • ∑i:Fin 3,sig i *ᵥ ((fun a=>E i (fun x=>F x a) q)+intrinsicSpin i *ᵥ F q)

theorem spatial_dirac_actual(F:SpinField)(q:H):
 spatialDirac F q=Complex.I • bareDirac F q+(3/2:ℂ) • F q:=by
 have H(i:Fin 3):sig i *ᵥ (intrinsicSpin i *ᵥ F q)=(-Complex.I/2) • F q:=by
  rw [literal_intrinsic_spin,Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.mulVec_mulVec,sig_square,Matrix.one_mulVec]
 unfold spatialDirac bareDirac
 simp_rw [Matrix.mulVec_add,H,sum_add_distrib,smul_add]
 simp only [Fin.sum_univ_three]
 simp only [smul_add,smul_smul]
 have E:Complex.I*(-Complex.I/2)=1/2:=by
  calc _= -(Complex.I*Complex.I)/2:=by ring
       _=_:=by norm_num [Complex.I_mul_I]
 rw [E]
 module

def spinSeed(n:ℕ)(q:H):W2:=![0,seedOrbital n 0 1 q]

theorem seed_differentiable(n:ℕ)(a:Fin 2)(q:H):DifferentiableAt ℝ (fun x=>spinSeed n x a) q:=by
 fin_cases a <;>simp [spinSeed,seed_diff,differentiableAt_const]

lemma E_const_zero(i:Fin 3)(q:H):E i (fun _ : H => (0:ℂ)) q=0:=by simp [E]

theorem bare_seed(n:ℕ)(q:H):Complex.I • bareDirac (spinSeed n) q=(n:ℂ) • spinSeed n q:=by
 obtain ⟨h0,h1,h2⟩:=mode_ladders 0 1 0 n q
 simp only [Nat.cast_zero,zero_mul,zero_add,zero_sub] at h0 h1 h2
 ext a
 fin_cases a <;>
  simp [bareDirac,spinSeed,Fin.sum_univ_three,Fin.sum_univ_two,Matrix.mulVec,dotProduct,sig,
   AdS5CFT4.SUSY.pauli,seedOrbital,h0,h1,h2,E_const_zero] <;>
  ring_nf <;>simp [Complex.I_sq] <;>ring

theorem positive_dirac_seed(n:ℕ)(q:H):
 spatialDirac (spinSeed n) q=((n:ℂ)+3/2) • spinSeed n q:=by
 rw [spatial_dirac_actual,bare_seed,add_smul]

theorem seed_not_zero(n:ℕ):spinSeed n (1:H)≠0:=by
 intro h
 have V:=congrFun h (1:Fin 2)
 have B:bCL 0 1 (1:H)=0*(-Complex.I*((1:H).imI:ℂ)-(1:H).imJ)+1*(((1:H).re:ℂ)+Complex.I*(1:H).imK):=rfl
 simp [spinSeed,seedOrbital,mode,B] at V

#print axioms true_intrinsic_connection
#print axioms literal_intrinsic_spin
#print axioms spatial_dirac_actual
#print axioms positive_dirac_seed
#print axioms seed_not_zero
end AdS5CFT4.Protected.GiantFermion
