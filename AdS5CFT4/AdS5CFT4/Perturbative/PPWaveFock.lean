import AdS5CFT4.Perturbative.PPWaveWorldsheet
import AdS5CFT4.Perturbative.BargmannTransport

/-! # Realization of the plane-wave pair energy, not a prescribed spectrum

Quantize the two nonzero momentum modes of the specified free quadratic
worldsheet as independent canonical oscillators, in the positive measured
Bargmann realization. Q' = a†+a and P' = i(a†−a) are √2 times dimensionless
canonical Q,P, so H = ω(Q'²+P'²)/4. Normal ordering subtracts the single
oscillator's vacuum contribution ω/2. We do not derive the full superstring
vacuum cancellation or interacting oscillator algebra. -/
noncomputable section
namespace AdS5CFT4.Perturbative.PPWave
open MvPolynomial Complex
open AdS5CFT4.Protected.Gaussian (inner inner_coeff multiplicity)
open AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
abbrev Fock := MvPolynomial Bool ℂ

def creation (i : Bool) (p : Fock) : Fock := X i*p
def annihilation (i : Bool) (p : Fock) : Fock := pderiv i p
def number (i : Bool) (p : Fock) : Fock := creation i (annihilation i p)
def position' (i : Bool) (p : Fock) : Fock := creation i p+annihilation i p
def momentum' (i : Bool) (p : Fock) : Fock := C I*(creation i p-annihilation i p)

theorem measured_ladder_adjoint (i : Bool) (p q : Fock) :
    inner (creation i p) q = inner p (annihilation i q) := actual_adjoint i p q

theorem canonical_commutator (i j : Bool) (p : Fock) :
    annihilation i (creation j p)-creation j (annihilation i p) = if i=j then p else 0 := by
  by_cases h : i=j
  · subst j
    simp [annihilation,creation,pderiv_mul]
  · simp [annihilation,creation,pderiv_mul,h,Ne.symm h]

/-- Hamiltonian in the original canonical coordinates, before any invocation of
integer occupation eigenvalues. -/
def quadraticHamiltonian (w : ℝ) (i : Bool) (p : Fock) : Fock :=
  C ((w:ℂ)/4)*(momentum' i (momentum' i p)+position' i (position' i p))

theorem canonical_square (i : Bool) (p : Fock) :
    momentum' i (momentum' i p)+position' i (position' i p)=4*number i p+2*p := by
  have hi : (MvPolynomial.C I : Fock)^2 = -1 := by rw [←map_pow,Complex.I_sq]; simp
  simp only [momentum',position',number,creation,annihilation,pderiv_C_mul,
    pderiv_mul,map_sub,map_add,pderiv_X_self,pderiv_C,zero_mul,one_mul]
  ring_nf
  simp only [hi]
  ring

theorem normal_ordered (w : ℝ) (i : Bool) (p : Fock) :
    quadraticHamiltonian w i p - C ((w:ℂ)/2)*p = C (w:ℂ)*number i p := by
  rw [quadraticHamiltonian,canonical_square]
  have h4 : (4:Fock)*MvPolynomial.C ((w:ℂ)/4)=MvPolynomial.C (w:ℂ) := by
    rw [←map_ofNat (MvPolynomial.C : ℂ→+*Fock) 4,←map_mul];congr 1;ring
  have h2 : (2:Fock)*MvPolynomial.C ((w:ℂ)/4)=MvPolynomial.C ((w:ℂ)/2) := by
    rw [←map_ofNat (MvPolynomial.C : ℂ→+*Fock) 2,←map_mul];congr 1;ring
  linear_combination number i p * h4 + p*h2

/-- Spectrum above the actual mode vacuum, determined from H rather than
declared as ω(N₊+N₋). -/
def pairedH (w : ℝ) (p : Fock) : Fock :=
  (quadraticHamiltonian w false p-C ((w:ℂ)/2)*p) +
  (quadraticHamiltonian w true p-C ((w:ℂ)/2)*p)

def level (m : ℕ) (p : Fock) : Fock := C (m:ℂ)*(number false p - number true p)
def pairVector : Fock := X false*X true

theorem norm_pair : inner pairVector pairVector=1 := by
  have h : inner (X true : Fock) (X true) = 1 := by
    have H := actual_adjoint true (1:Fock) (X true)
    simpa [inner_coeff,AdS5CFT4.Protected.Gaussian.multiplicity] using H
  unfold pairVector
  rw [actual_adjoint]
  simpa [pderiv_mul] using h

theorem pair_occupations :
    number false pairVector=pairVector ∧ number true pairVector=pairVector := by
  simp [number,creation,annihilation,pairVector,pderiv_mul,mul_comm]

theorem level_match (m : ℕ) : level m pairVector=0 := by simp [level,pair_occupations]

theorem pair_energy (w : ℝ) : pairedH w pairVector = C ((2*w : ℝ):ℂ)*pairVector := by
  rw [pairedH,normal_ordered,normal_ordered,pair_occupations.1,pair_occupations.2]
  push_cast
  simp only [map_mul,map_ofNat]
  ring

/-- At m>0 these are the distinct traveling string modes ±m; the zero-mode
subspace is not identified with two independent oscillators at the same site. -/
theorem genuine_worldsheet_pair (m : ℕ) (_ : 0<m) {g w : ℝ} (hg : 0≤1+g*(m:ℝ)^2)
    (hw : 0≤w) (heq : ∀ t σ, waveResidual g (standing m w) t σ=0) :
    level m pairVector=0 ∧ inner pairVector pairVector=1 ∧
    pairedH w pairVector = C ((BMN.stringPair m g : ℝ):ℂ)*pairVector := by
  have h := (standing_frequency hg hw).mp heq
  exact ⟨level_match m,norm_pair,by simpa [BMN.stringPair,h] using pair_energy w⟩

end AdS5CFT4.Perturbative.PPWave
#print axioms AdS5CFT4.Perturbative.PPWave.normal_ordered
#print axioms AdS5CFT4.Perturbative.PPWave.genuine_worldsheet_pair
