import AdS5CFT4.Perturbative.PPWaveFock
import AdS5CFT4.Perturbative.PPWaveCircle

/-! # Worldsheet translations, traveling waves and a measured BMN energy

Real cosine and sine modes rotate under a translation of σ; they individually
are not momentum eigenstates. Starting from the generator in their original
canonical coordinates gives two traveling quanta with opposite *proved*
momenta. Their product is the unit radial quadratic in the original measured
Bargmann space. Its actual H expectation is compared to the SYM result. -/
noncomputable section
namespace AdS5CFT4.Perturbative.PPWave
open AdS5CFT4.Protected.Gaussian (inner inner_coeff multiplicity)
open AdS5CFT4.Perturbative.BargmannTransport
open Real MvPolynomial Complex Filter
open scoped Topology ComplexConjugate
set_option linter.unusedSimpArgs false

theorem translate_harmonic (m u v σ a : ℝ) :
    harmonic m u v (σ+a) =
      harmonic m (u*Real.cos (m*a)+v*Real.sin (m*a)) (v*Real.cos (m*a)-u*Real.sin (m*a)) σ := by
  simp only [harmonic,mul_add,Real.sin_add,Real.cos_add]
  ring

/-- Exact derivative of the translated real Fourier amplitudes at zero shift.
Contracting this vector with (pᵤ,pᵥ) gives the canonical translation charge. -/
theorem translation_velocity (m u v : ℝ) :
    HasDerivAt (fun a => u*Real.cos (m*a)+v*Real.sin (m*a)) (m*v) 0 ∧
    HasDerivAt (fun a => v*Real.cos (m*a)-u*Real.sin (m*a)) (-m*u) 0 := by
  constructor
  · change HasDerivAt (harmonic m u v) (m*v) 0
    simpa [harmonic] using harmonic_deriv m u v 0
  · have E : (fun a => v*Real.cos (m*a)-u*Real.sin (m*a)) = harmonic m v (-u) := by
      funext a; unfold harmonic; ring
    rw [E]
    simpa [harmonic] using harmonic_deriv m v (-u) 0

/-- m(vpᵤ−upᵥ) with the same canonical quadrature rescaling as the
worldsheet Hamiltonian (the square roots of ω cancel between directions). -/
def translationCharge (m : ℕ) (p : Fock) : Fock :=
  C ((m:ℂ)/2)*(position' true (momentum' false p)-position' false (momentum' true p))

def rotation (p : Fock) : Fock :=
  C I*(X false*pderiv true p-X true*pderiv false p)

theorem translation_rotation (m : ℕ) (p : Fock) : translationCharge m p=C (m:ℂ)*rotation p := by
  simp only [translationCharge,position',momentum',creation,annihilation,rotation,pderiv_C_mul,
    pderiv_C,pderiv_mul,map_sub,pderiv_X_of_ne,pderiv_comm true false p]
  try simp only [pderiv_C,pderiv_X_of_ne,zero_mul,mul_zero,zero_add,add_zero]
  have t : pderiv true (X false : Fock)=0 := by simp
  have f : pderiv false (X true : Fock)=0 := by simp
  simp only [t,f]
  have hm : (2:Fock)*C ((m:ℂ)/2)=C (m:ℂ) := by
    rw [←map_ofNat (MvPolynomial.C : ℂ→+*Fock) 2,←map_mul];congr 1;ring
  linear_combination (MvPolynomial.C I*(X false*pderiv true p-X true*pderiv false p))*hm

def rightQuantum : Fock := X false-C I*X true
def leftQuantum : Fock := X false+C I*X true
def pairedRealBasis : Fock := C (1/2:ℂ)*(X false^2+X true^2)

theorem imag_square : (MvPolynomial.C I : Fock)^2= -1 := by rw [←map_pow,Complex.I_sq];simp

theorem traveling_momenta (m : ℕ) :
    translationCharge m rightQuantum=C (m:ℂ)*rightQuantum ∧
    translationCharge m leftQuantum= -(C (m:ℂ)*leftQuantum) := by
  simp only [translation_rotation,rotation,rightQuantum,leftQuantum,map_sub,map_add,pderiv_C_mul,
    pderiv_X_self,pderiv_X_of_ne,mul_one,mul_zero,zero_sub,sub_zero,add_zero,zero_add]
  constructor <;> ring_nf <;> simp [imag_square] <;> ring

theorem traveling_pair : C (1/2:ℂ)*rightQuantum*leftQuantum=pairedRealBasis := by
  simp only [rightQuantum,leftQuantum,pairedRealBasis]
  ring_nf
  simp [imag_square]

theorem radial_momentum (m : ℕ) : translationCharge m pairedRealBasis=0 := by
  rw [translation_rotation]
  have h : rotation pairedRealBasis=0 := by
    simp [rotation,pairedRealBasis,pow_two,pderiv_mul,pderiv_C_mul]
    ring
  rw [h,mul_zero]

theorem radial_energy (w : ℝ) : pairedH w pairedRealBasis=C ((2*w:ℝ):ℂ)*pairedRealBasis := by
  have C2 : (C (2:ℂ) : Fock)=(2:Fock) := map_ofNat _ _
  simp [pairedH,normal_ordered,number,creation,annihilation,pairedRealBasis,C2,Complex.ofReal_mul,
    pow_two,pderiv_mul,pderiv_C_mul]
  ring

theorem gram_scalar_right {α : Type*} [Fintype α] [DecidableEq α]
    (p q : MvPolynomial α ℂ) (c : ℂ) : inner p (C c*q)=c*inner p q := by
  simp only [inner_coeff,coeff_C_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem square_gram (i j : Bool) :
    AdS5CFT4.Protected.Gaussian.inner ((X i : Fock)^2) ((X j : Fock)^2) = if i=j then 2 else 0 := by
  have unit (a : Bool) : inner (X a : Fock) (X a)=1 := by
    have H := actual_adjoint a (1:Fock) (X a)
    simpa [inner_coeff,AdS5CFT4.Protected.Gaussian.multiplicity] using H
  rw [pow_two,pow_two,actual_adjoint]
  by_cases h : i=j
  · subst j
    simp [pderiv_mul,BargmannTransport.inner_add_right,unit]; norm_num
  · simp [pderiv_mul,h,Ne.symm h,inner_coeff]

theorem radial_norm : inner pairedRealBasis pairedRealBasis=1 := by
  unfold pairedRealBasis
  rw [gram_scalar_right,←inner_conj,gram_scalar_right]
  simp only [BargmannTransport.inner_add_left,BargmannTransport.inner_add_right,square_gram]
  norm_num
  rw [map_ofNat]
  norm_num

def measuredStringEnergy (m : ℕ) (g : ℝ) : ℝ :=
  (inner pairedRealBasis (pairedH (Real.sqrt (1+g*(m:ℝ)^2)) pairedRealBasis)).re

theorem measured_energy (m : ℕ) : measuredStringEnergy m=BMN.stringPair m := by
  funext g
  unfold measuredStringEnergy BMN.stringPair
  rw [radial_energy,gram_scalar_right,radial_norm,mul_one,Complex.ofReal_re]

theorem measured_BMN_match (m : ℕ) (_ : 0<m) :
    translationCharge m pairedRealBasis=0 ∧ inner pairedRealBasis pairedRealBasis=1 ∧
    Tendsto (fun J : ℕ => BMN.gaugeCoefficient J m) atTop (𝓝 (deriv (measuredStringEnergy m) 0)) :=
  ⟨radial_momentum m,radial_norm,by rw [measured_energy]; exact BMN.oneLoop_ppWave_match m⟩

end AdS5CFT4.Perturbative.PPWave
#print axioms AdS5CFT4.Perturbative.PPWave.traveling_momenta
#print axioms AdS5CFT4.Perturbative.PPWave.measured_BMN_match
