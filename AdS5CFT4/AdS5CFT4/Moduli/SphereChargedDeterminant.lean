import AdS5CFT4.Moduli.SphereChargedHagedorn
import AdS5CFT4.Moduli.SphereHolonomy
/-! Genuine finite-color, finite-letter-cutoff thermal holonomy
log determinant with the measured single-R fugacity. The existing
unitary Haar/oscillator pair kernel is reused; integer winding
scales both β and βμ_R, not just the temperature. -/
noncomputable section
namespace AdS5CFT4.Moduli.ChargedLetters
open Real Filter Set Finset
open AdS5CFT4.Moduli.Holonomy
open scoped Topology

def shellLogs{N:ℕ}(U:Fin N→ℂ)(b χ:ℝ)(j:ℕ):ℝ:=
  -(∑i∈boseSpecies,deg j i*oscLog U (fug b χ j i))+
    ∑i∈fermiSpecies,deg j i*oscLog U (-fug b χ j i)
def cutoffCost(b χ r:ℝ)(n K:ℕ):ℝ:=
  r^n-(∑j∈range K,bosonShell (exp (-((n:ℝ)*b))) ((n:ℝ)*b*χ) j)+(-1:ℝ)^n*(∑j∈range K,fermionShell (exp (-((n:ℝ)*b))) ((n:ℝ)*b*χ) j)
def determinantAction{N:ℕ}(U:Fin N→ℂ)(b χ r:ℝ)(K:ℕ):ℝ:=haarAbel U r+∑j∈range K,shellLogs U b χ j

theorem charged_shell_log_modes{N:ℕ}(U:Fin N→ℂ)(hU:∀i,‖U i‖=1)
    {b χ:ℝ}(bp:0 < b)(H:|χ|<1)(j:ℕ):
    HasSum (fun n:ℕ=>(-bosonShell (exp (-((n:ℝ)*b))) ((n:ℝ)*b*χ) j+
      (-1:ℝ)^n*fermionShell (exp (-((n:ℝ)*b))) ((n:ℝ)*b*χ) j)*‖tracePow U n‖^2/n)
      (shellLogs U b χ j):=by
  have P(i:Fin 6):|fug b χ j i|<1:=by
    rw [abs_of_pos (fug_range bp H j i).1];exact (fug_range bp H j i).2
  have B:=hasSum_sum (s:=boseSpecies) (fun i _=>(oscillator_modes U hU (P i)).mul_left (deg j i))
  have F:=hasSum_sum (s:=fermiSpecies) (fun i _=>(oscillator_modes U hU (show |-(fug b χ j i)|<1 by rw [abs_neg];exact P i)).mul_left (deg j i))
  have L:=B.neg.add F
  convert L using 1
  · funext n
    rw [←species_bose_trace ((n:ℝ)*b) χ j,←species_fermi_trace ((n:ℝ)*b) χ j]
    have E(i:Fin 6):(-fug b χ j i)^n=(-1:ℝ)^n*(fug b χ j i)^n:=by rw [←mul_pow];simp
    simp only [Pi.neg_apply,Pi.add_apply,Finset.sum_apply,E,fug_winding]
    have A: (∑i∈boseSpecies,deg j i*(fug (↑n*b) χ j i/n*‖tracePow U n‖^2))=(∑i∈boseSpecies,deg j i*fug (↑n*b) χ j i)*‖tracePow U n‖^2/n:=by
      rw [Finset.sum_mul,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _;ring
    have C: (∑i∈fermiSpecies,deg j i*((-1:ℝ)^n*fug (↑n*b) χ j i/n*‖tracePow U n‖^2))=(-1:ℝ)^n*(∑i∈fermiSpecies,deg j i*fug (↑n*b) χ j i)*‖tracePow U n‖^2/n:=by
      rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _;ring
    rw [A,C]
    ring
  · rfl

theorem actual_charged_determinant_modes{N:ℕ}(U:Fin N→ℂ)(hU:∀i,‖U i‖=1)
    {b χ r:ℝ}(bp:0 < b)(H:|χ|<1)(hr:|r|<1)(K:ℕ):
    HasSum (fun n:ℕ=>(cutoffCost b χ r n K*‖tracePow U n‖^2-r^n*N)/n)
      (determinantAction U b χ r K):=by
  have E:=(haar_modes U hU hr).add (hasSum_sum (s:=range K) (fun j _=>charged_shell_log_modes U hU bp H j))
  convert E using 1
  · funext n
    simp only [Pi.add_apply,Finset.sum_apply,cutoffCost]
    simp only [←Finset.sum_div,←Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.mul_sum]
    ring
  · rfl

#print axioms actual_charged_determinant_modes
end AdS5CFT4.Moduli.ChargedLetters
