import AdS5CFT4.Perturbative.QuarterBPSReadout
import AdS5CFT4.Perturbative.QuarterBPSWiredNorm
import AdS5CFT4.Perturbative.BMNTopology

/-! # One-loop protected subtraction directly in the measured trace basis.
This short proof uses the seven independent literal trace-action identities
before summing the coefficients. It does not require the separate expanded
central-field readout or any assumption about a free trace basis's rank. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Quarter
open MvPolynomial Finset
open AdS5CFT4.Protected
set_option linter.unusedSimpArgs false

def physicalP (N : ℕ) : Pol (Fin N) ℂ :=
  ∑ a : Fin 7, C (pC N a)*traces N a

def actionCoeff (N : ℕ) : Fin 7 → ℂ :=
  ![8,-4,2*(N:ℂ),-4*(N:ℂ),0,0,0]

theorem action_each (N : ℕ) (a : Fin 7) :
    oneLoop (traces N a) = C (actionCoeff N a)*(blockFour-alternatingFour) := by
  fin_cases a <;> dsimp [traces,actionCoeff] <;>
    simp [double_trace_XX_ZZ,double_trace_XZ_XZ,quartic_block_action,
      quartic_alternating_action,trace_factor,oneLoop_channels,channel,cuts,map_mul,map_neg,map_natCast] <;> simp [map_ofNat] <;> ring

theorem actual_zero (N : ℕ) (h : N≠0) : oneLoop (physicalP N)=0 := by
  unfold physicalP
  simp only [BMN.loop_sum,BMN.loop_scale,action_each,←mul_assoc,←map_mul,←Finset.sum_mul,←map_sum]
  have eq : (∑ a : Fin 7, pC N a*actionCoeff N a)=0 := by
    have hn : (N:ℂ)≠0:=by exact_mod_cast h
    simp [pC,actionCoeff,Fin.sum_univ_succ]
    field_simp
    ring
  rw [eq,map_zero,zero_mul]

theorem actual_norm (N : ℕ) (h : N≠0) :
    Gaussian.inner (physicalP N) (physicalP N)=6*((N:ℂ)^2-1)*((N:ℂ)^2-4) := by
  have E : rename (embed N) (physicalP N)=wiredP N := by
    simp [physicalP,wiredP,wiredPacket,map_sum,map_mul,rename_C,trace_is_wiring]
  rw [←BargmannTransport.gaussian_rename_isometry (embed N),E]
  exact wired_P_norm N h

theorem rank_two_null : physicalP 2=0 := by
  apply (Gaussian.inner_self_zero_iff (physicalP 2)).mp
  rw [actual_norm 2 (by decide)]
  norm_num

theorem rank_three_nonzero (N : ℕ) (h : 3≤N) : physicalP N≠0 := by
  intro e
  have q:=actual_norm N (by omega)
  have hz : Gaussian.inner (0:Pol (Fin N) ℂ) 0=0 := by simp [Gaussian.inner_coeff]
  rw [e,hz] at q
  have hn : (3:ℝ)≤N := by exact_mod_cast h
  have h1:(N:ℝ)^2-1≠0:=ne_of_gt (by nlinarith [sq_nonneg ((N:ℝ)-3)])
  have h2:(N:ℝ)^2-4≠0:=ne_of_gt (by nlinarith [sq_nonneg ((N:ℝ)-3)])
  have c1 : (N:ℂ)^2-1≠0:=by exact_mod_cast h1
  have c2 : (N:ℂ)^2-4≠0:=by exact_mod_cast h2
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (6:ℂ)≠0) c1) c2) q.symm

end AdS5CFT4.Perturbative.Quarter
#print axioms AdS5CFT4.Perturbative.Quarter.actual_zero
#print axioms AdS5CFT4.Perturbative.Quarter.actual_norm
#print axioms AdS5CFT4.Perturbative.Quarter.rank_two_null
#print axioms AdS5CFT4.Perturbative.Quarter.rank_three_nonzero
