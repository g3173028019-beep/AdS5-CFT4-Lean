import AdS5CFT4.Gauge.GlobalDiracFrame
import AdS5CFT4.SUSY.SchurAdS5Gamma
/-! A genuine Lorentzian 4-component Clifford representation
adapted to the spherical radial Hamiltonian. γᵗ=iσ₃⊗1,
γʳ=−σ₁⊗1 and γᵃ=σ₂⊗σᵃ have the actual signature (−,+,+,+,+).
The intrinsic S³ Pauli connection is derived from the original
quaternion-frame omega, and the radial warp contraction from
the same original Cartan connection. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalDirac
open Matrix Complex AdS5CFT4.SUSY AdS5CFT4.SUSY.SchurKK
open RNDirac (Ix)
open AdS4CFT3.OneLoop.Frame (eps)
open scoped BigOperators

def gRad:Mat:=fromBlocks 0 (-(1:Bispinor)) (-(1:Bispinor)) 0
def gTime:Mat:=fromBlocks (Complex.I • (1:Bispinor)) 0 0 (-Complex.I • (1:Bispinor))
def gAngle(i:Fin 3):Mat:=fromBlocks 0 (-Complex.I • sig i) (Complex.I • sig i) 0
def gamma:Ix→Mat:=![gRad,gAngle 0,gAngle 1,gAngle 2,gTime]
theorem actual_gamma_angle(i:Fin 3):gamma (angularIndex i)=gAngle i:=by fin_cases i <;>rfl
theorem gamma_sq(i:Ix):gamma i*gamma i=(RNDirac.eta i:ℂ) • (1:Mat):=by
  fin_cases i <;>simp [gamma,gRad,gTime,gAngle,RNDirac.eta,Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_one,Matrix.fromBlocks_zero,Matrix.fromBlocks_smul,sig_square,
    smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I]
  all_goals ext i j;rcases i with i|i <;>rcases j with j|j <;>simp [Matrix.fromBlocks,Matrix.one_apply]
theorem gamma_cliff(i j:Ix):gamma i*gamma j+gamma j*gamma i=
    if i=j then (2*(RNDirac.eta i:ℂ)) • (1:Mat) else 0:=by
  by_cases E:i=j
  · subst j;rw [gamma_sq];simp [two_smul, mul_smul]
  · fin_cases i <;>fin_cases j <;>simp at E
    all_goals simp [gamma,gRad,gTime,gAngle,RNDirac.eta,Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_add,Matrix.fromBlocks_one,Matrix.fromBlocks_zero,Matrix.fromBlocks_smul,
      sig_cliff,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I]
theorem gamma_anti {i j:Ix}(E:i≠j):gamma i*gamma j= -(gamma j*gamma i):=by
  have H:=gamma_cliff i j
  rw [if_neg E] at H
  exact eq_neg_of_add_eq_zero_left H
theorem gamma_pair {i:Ix}(hi:i≠0):
    gamma i*(gamma i*gamma 0-gamma 0*gamma i)=(2*(RNDirac.eta i:ℂ)) • gamma 0:=by
  have E:=gamma_anti hi
  have G:=gamma_sq i
  have A:gamma i*(gamma i*gamma 0)=(RNDirac.eta i:ℂ) • gamma 0:=by
    rw [←mul_assoc,G,smul_mul_assoc,one_mul]
  have B:gamma i*(gamma 0*gamma i)=-(RNDirac.eta i:ℂ) • gamma 0:=by
    rw [←mul_assoc,E,neg_mul,mul_assoc,G,mul_smul_comm,mul_one,neg_smul]
  rw [mul_sub,A,B]
  module

def radialSpin(A AD BD:ℝ)(μ:Ix):Mat:=(1/4:ℂ) •
    ∑a:Ix,∑b:Ix,(omegaRadial A AD BD μ a b:ℂ) • (gamma a*gamma b)
def angularSpin(μ:Ix):Mat:=(1/4:ℂ) •
    ∑a:Ix,∑b:Ix,(omegaAngular μ a b:ℂ) • (gamma a*gamma b)
def fullSpin(A AD BD:ℝ)(μ:Ix):Mat:=(1/4:ℂ) •
    ∑a:Ix,∑b:Ix,(omega A AD BD μ a b:ℂ) • (gamma a*gamma b)
theorem full_spin_split(A AD BD:ℝ)(μ:Ix):
    fullSpin A AD BD μ=radialSpin A AD BD μ+angularSpin μ:=by
  unfold fullSpin omega radialSpin angularSpin
  simp only [ofReal_add,add_smul,Finset.sum_add_distrib,smul_add]

def radCoef(A AD BD:ℝ)(μ:Ix):ℝ:=RNDirac.eta μ*scale AD BD μ/A
theorem actual_radial_spin(A AD BD:ℝ)(μ:Ix):
    radialSpin A AD BD μ=if μ=0 then 0 else ((radCoef A AD BD μ:ℂ)/4) •
       (gamma μ*gamma 0-gamma 0*gamma μ):=by
  fin_cases μ <;>simp [radialSpin,omegaRadial,radCoef,RNDirac.eta,scale,Fin.sum_univ_succ,smul_sub,smul_smul] <;>module

def radialContract(A B AD BD:ℝ):Mat:=
    ∑μ:Ix,(inverseViel A B μ μ:ℂ) • (gamma μ*radialSpin A AD BD μ)
theorem actual_warp_contract {A B:ℝ}(ap:0<A)(bp:0<B)(AD BD:ℝ):
    radialContract A B AD BD=((AD/(2*A^2)+3*BD/(2*A*B):ℝ):ℂ) • gamma 0:=by
  have E(μ:Ix):gamma μ*radialSpin A AD BD μ=
      if μ=0 then 0 else (((radCoef A AD BD μ:ℝ):ℂ)/4*(2*(RNDirac.eta μ:ℂ))) • gamma 0:=by
    by_cases h:μ=0
    · subst μ;simp [actual_radial_spin]
    · rw [actual_radial_spin,if_neg h,if_neg h,Matrix.mul_smul,gamma_pair h,smul_smul]
  unfold radialContract
  simp_rw [E]
  norm_num [Fin.sum_univ_succ,inverseViel,scale,RNDirac.eta,radCoef,smul_smul]
  push_cast
  simp only [←neg_smul,←add_smul]
  congr 1
  field_simp [ofReal_ne_zero.mpr ap.ne',ofReal_ne_zero.mpr bp.ne'] <;>ring

/-- Intrinsic unit-S³ spin connection in the two-component Pauli
representation, whose angular modes are chosen via eigenvalue κ.
This is the actual angular contribution to the five-dimensional
spin connection, identical in both radial blocks. -/
def sphereSpin(i:Fin 3):Bispinor:=(1/4:ℂ) •
    ∑a:Fin 3,∑b:Fin 3,(eps i b a:ℂ) • (sig a*sig b)
theorem angular_spin_zero :
    angularSpin 0=0∧angularSpin 4=0:=by
  constructor <;>norm_num [angularSpin,omegaAngular,ae,Fin.sum_univ_succ]
def diagLift:Bispinor→ₗ[ℂ] Mat where
  toFun A:=fromBlocks A 0 0 A
  map_add' :=by
    intro A B
    simp [Matrix.fromBlocks_add]
  map_smul' :=by
    intro a A
    simp [Matrix.fromBlocks_smul]

theorem angle_product(i j:Fin 3):gAngle i*gAngle j=diagLift (sig i*sig j):=by
  simp [gAngle,diagLift,Matrix.fromBlocks_multiply,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I]

theorem actual_angular_spin(i:Fin 3):
    angularSpin (angularIndex i)=fromBlocks (sphereSpin i) 0 0 (sphereSpin i):=by
  change angularSpin (angularIndex i)=diagLift (sphereSpin i)
  unfold angularSpin sphereSpin
  simp only [map_smul,map_sum]
  fin_cases i <;>norm_num [angularIndex,omegaAngular,ae,Fin.sum_univ_succ,Fin.sum_univ_three,eps,gamma,
      angle_product]

#print axioms gamma_sq
#print axioms gamma_cliff
#print axioms actual_warp_contract
#print axioms actual_angular_spin
end AdS5CFT4.Gauge.GlobalDirac
