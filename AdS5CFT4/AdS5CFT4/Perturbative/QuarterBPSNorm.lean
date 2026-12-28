import AdS5CFT4.Perturbative.QuarterBPSReadout
import AdS5CFT4.Perturbative.QuarterBPSWiredNorm
import AdS5CFT4.Perturbative.PPWaveTranslation
import AdS5CFT4.Perturbative.TracelessVertex
import AdS5CFT4.Perturbative.SU2TraceD2

/-! # Finite-N traceless [2,0,2] scalar protected candidate.
The singlet trace determinant Q is formed from the actual centered matrices;
K=Tr(XXZZ−XZXZ) is center-independent. Its nonplanar one-loop subtraction
P=Q−(2/N)K is chosen by the full color action, not guessed from the free norm.
Compute that norm in the measured Gaussian measure and retain the rank-two
null relation. No all-loop protection is inferred. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Quarter
open Matrix Finset MvPolynomial
open AdS5CFT4.Protected
open BargmannTransport
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
abbrev V (N : ℕ) := Pol (Fin N) ℂ

def packet (N : ℕ) (c : Fin 7 → ℂ) : V N :=
  ∑ a : Fin 7, C (c a)*traces N a

def Q (N : ℕ) := packet N (qC N)
def K (N : ℕ) := packet N kC
def P (N : ℕ) := packet N (pC N)


theorem packet_rename (N : ℕ) (c : Fin 7 → ℂ) :
    rename (embed N) (packet N c)=wiredPacket N c := by
  simp [packet,wiredPacket, map_sum,map_mul,rename_C,trace_is_wiring]

theorem K_trace (N : ℕ) : K N=blockFour-alternatingFour := by
  simp [K,packet,kC,traces,Fin.sum_univ_succ]
  ring

theorem Q_trace (N : ℕ) :
    Q N=obs [false,false]*obs [true,true]-obs [false,true]*obs [false,true]-
      C ((N:ℂ)⁻¹)*(obs [false,false]*obs [true]*obs [true]+
        obs [true,true]*obs [false]*obs [false]-2*obs [false,true]*obs [false]*obs [true]) := by
  simp [Q,packet,qC,traces,Fin.sum_univ_succ,map_mul,map_neg,map_ofNat]
  ring

theorem P_trace (N : ℕ) : P N=Q N-C (2*(N:ℂ)⁻¹)*K N := by
  simp [P,Q,K,packet,pC,qC,kC,Fin.sum_univ_succ,map_neg,map_mul]
  ring

theorem center_cross_zero (N : ℕ) :
    oneLoop ((obs [false,false] : V N)*obs [true]*obs [true])=0 ∧
    oneLoop ((obs [true,true] : V N)*obs [false]*obs [false])=0 ∧
    oneLoop ((obs [false,true] : V N)*obs [false]*obs [true])=0 := by
  simp [trace_factor,oneLoop_channels,channel,cuts]

theorem actual_protected (N : ℕ) (hN : N≠0) : oneLoop (P N)=0 := by
  have hn : (N:ℂ)≠0 := by exact_mod_cast hN
  have hz : oneLoop ((2 : V N)*obs [false,true]*obs [false]*obs [true])=0 := by
    rw [trace_factor,trace_factor,show (2 : V N)=C (2:ℂ) by exact (map_ofNat _ _).symm,BMN.loop_scale]
    simp [oneLoop_channels,channel,cuts]
  have zz := center_cross_zero N
  have hq : oneLoop (Q N)=12*K N := by
    rw [Q_trace]
    simp only [oneLoop_sub,oneLoop_add,BMN.loop_scale,zz.1,zz.2.1,hz,
      double_trace_XX_ZZ,double_trace_XZ_XZ,sub_zero,add_zero,mul_zero,K_trace]
    ring
  have hk : oneLoop (K N)=6*(N:V N)*K N := by
    rw [K_trace,quartic_konishi,Fintype.card_fin]
  rw [P_trace,oneLoop_sub,BMN.loop_scale,hq,hk,←map_natCast (C : ℂ →+* V N)]
  have hm : C ((2:ℂ)*(N:ℂ)⁻¹) * C (N:ℂ) = (2:V N) := by
    rw [←map_mul,mul_assoc,inv_mul_cancel₀ hn,mul_one,map_ofNat]
  linear_combination -6*K N*hm

-- The exact free norm is obtained from actual finite-color sewings, not a
-- planar leading term. It vanishes precisely at the two small-rank exclusions.

theorem P_norm (N : ℕ) (hN : N≠0) :
    Gaussian.inner (P N) (P N)=6*((N:ℂ)^2-1)*((N:ℂ)^2-4) := by
  rw [P,←gaussian_rename_isometry (embed N),packet_rename]
  exact wired_P_norm N hN

theorem K_norm (N : ℕ) :
    Gaussian.inner (K N) (K N)=3*(N:ℂ)^2*((N:ℂ)^2-1) := by
  rw [K,←gaussian_rename_isometry (embed N),packet_rename]
  exact wired_K_norm N

theorem P_K_orthogonal (N : ℕ) :
    Gaussian.inner (P N) (K N)=0 := by
  rw [P,K,←gaussian_rename_isometry (embed N),packet_rename]
  exact wired_P_K_orthogonal N

theorem rank_two_removed : P 2=0 := by
  apply (Gaussian.inner_self_zero_iff (P 2)).mp
  rw [P_norm 2 (by decide)]
  norm_num

theorem rank_three_and_up (N : ℕ) (h : 3≤N) : P N≠0 := by
  intro e
  have q:=P_norm N (by omega)
  have hz : Gaussian.inner (0 : V N) 0=0 := by simp [Gaussian.inner_coeff]
  rw [e,hz] at q
  have hn : (3:ℝ)≤N := by exact_mod_cast h
  have h1 : (N:ℝ)^2-1≠0 := by
    have h4 : (0:ℝ) < (N:ℝ)^2-1 := by nlinarith
    exact ne_of_gt h4
  have h2 : (N:ℝ)^2-4≠0 := by
    have h4 : (0:ℝ) < (N:ℝ)^2-4 := by nlinarith
    exact ne_of_gt h4
  have h1' : (N:ℂ)^2-1≠0 := by exact_mod_cast h1
  have h2' : (N:ℂ)^2-4≠0 := by exact_mod_cast h2
  exact mul_ne_zero (mul_ne_zero (by norm_num : (6:ℂ)≠0) h1') h2' q.symm

end AdS5CFT4.Perturbative.Quarter
#print axioms AdS5CFT4.Perturbative.Quarter.actual_protected
#print axioms AdS5CFT4.Perturbative.Quarter.P_norm
#print axioms AdS5CFT4.Perturbative.Quarter.rank_two_removed
#print axioms AdS5CFT4.Perturbative.Quarter.rank_three_and_up
