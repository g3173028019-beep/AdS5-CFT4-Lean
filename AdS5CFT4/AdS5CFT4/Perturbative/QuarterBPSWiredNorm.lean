import AdS5CFT4.Perturbative.QuarterBPSGram
import AdS5CFT4.Perturbative.PPWaveTranslation

/-! # The finite-rank mixed scalar Gram, including the center subtraction.
Every term is a literal physical Gaussian polynomial defined by its four
color arrows. The shape census was independently proved before this evaluation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Quarter
open Matrix Finset MvPolynomial
open AdS5CFT4.Protected
open BargmannTransport
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (MatrixPoly)
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 700000
def qC (z : ℂ) : Fin 7 → ℂ := ![1,-1,0,0,-z⁻¹,-z⁻¹,2*z⁻¹]
def kC : Fin 7 → ℂ := ![0,0,1,-1,0,0,0]
def pC (z : ℂ) : Fin 7 → ℂ := ![1,-1,-2*z⁻¹,2*z⁻¹,-z⁻¹,-z⁻¹,2*z⁻¹]


def wiredPacket (N : ℕ) (c : Fin 7 → ℂ) : MatrixPoly (N+N) :=
  ∑ a : Fin 7, C (c a)*basis N a

def wiredQ (N : ℕ) := wiredPacket N (qC N)
def wiredK (N : ℕ) := wiredPacket N kC
def wiredP (N : ℕ) := wiredPacket N (pC N)

theorem wired_packet_gram (N : ℕ) (c d : Fin 7 → ℂ) :
    Gaussian.inner (wiredPacket N c) (wiredPacket N d)=
      ∑ a : Fin 7,∑ b : Fin 7,conj (c a)*d b*gram N a b := by
  unfold wiredPacket
  rw [inner_sum_left]
  apply sum_congr rfl
  intro a _
  rw [inner_sum_right]
  apply sum_congr rfl
  intro b _
  rw [←inner_conj,PPWave.gram_scalar_right,map_mul,inner_conj,
      PPWave.gram_scalar_right,basis_gram]
  ring

theorem wired_P_norm (N : ℕ) (hN : N≠0) :
    Gaussian.inner (wiredP N) (wiredP N)=6*((N:ℂ)^2-1)*((N:ℂ)^2-4) := by
  rw [wiredP,wired_packet_gram]
  have hn : (N:ℂ)≠0 := by exact_mod_cast hN
  simp [gram,countCode,pC,Fin.sum_univ_succ,map_inv₀]
  field_simp
  ring

theorem wired_K_norm (N : ℕ) :
    Gaussian.inner (wiredK N) (wiredK N)=3*(N:ℂ)^2*((N:ℂ)^2-1) := by
  rw [wiredK,wired_packet_gram]
  simp [gram,countCode,kC,Fin.sum_univ_succ]
  ring

theorem wired_P_K_orthogonal (N : ℕ) :
    Gaussian.inner (wiredP N) (wiredK N)=0 := by
  rw [wiredP,wiredK,wired_packet_gram]
  simp [gram,countCode,pC,kC,Fin.sum_univ_succ,map_inv₀]
  by_cases h : (N:ℂ)=0
  · simp [h]
  rw [show (starRingEnd ℂ) (2:ℂ)=2 from map_ofNat _ _]
  field_simp
  ring


end AdS5CFT4.Perturbative.Quarter
#print axioms AdS5CFT4.Perturbative.Quarter.wired_P_norm
#print axioms AdS5CFT4.Perturbative.Quarter.wired_K_norm
#print axioms AdS5CFT4.Perturbative.Quarter.wired_P_K_orthogonal
