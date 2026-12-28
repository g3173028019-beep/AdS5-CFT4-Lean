import AdS5CFT4.Perturbative.TwistTwoOPEEvenSquare
import AdS5CFT4.Perturbative.TwistTwoDoubleLogMoments
import AdS5CFT4.Perturbative.TwistTwoLightconeGraphSum

/-! Actual all-even-spin weak two-loop highest double logarithm.
The independently established physical tree/block readout
TwistTwoOPEBlockWeight.actual_tree_weight (historical receipt)
identifies a_j^(0) block_j,m−j=2 legWeight_{m,j}. With half-
twist shift δh=2H_j in a=λ/(8π²), its exponential log²
coefficient is therefore 4 legWeight H_j². No mixing or OPE
completeness outside the selected twist-two channel is assumed
proved here. Avoid reimporting its very broad old color closure. -/
noncomputable section
namespace AdS5CFT4.Perturbative.TwistTwoOPE
open Real Filter Set Finset
open scoped Topology
open KonishiLadder

def spectralDoubleLog(m:ℕ):ℝ:=
  4*(∑ j∈range (m+1),if Even j then legWeight m j*(_root_.harmonic j:ℝ)^2 else 0)

theorem harmonic_cast(m:ℕ):H1 m=(_root_.harmonic m:ℝ):=by
  simp [H1,_root_.harmonic,one_div,Rat.cast_sum,Rat.cast_inv,Nat.cast_add]

theorem actual_source_spectral_moment(m:ℕ):sourceCoeff m=spectralDoubleLog m:=by
  cases m with
  | zero=>simp [source_coeff_zero,spectralDoubleLog,harmonic]
  | succ n=>
    unfold spectralDoubleLog
    rw [source_moments_exact,actual_even_harmonic_square (n+1) (Nat.succ_pos _),harmonic_cast]
    simp only [hsq,H2,Nat.cast_add,Nat.cast_one]

theorem physical_all_even_spin(x:ℝ)(X:0<x)(U:x<1/2):
    ∃ D:ℝ,HasSum (fun m:ℕ=>x^m*spectralDoubleLog m) D ∧
      Tendsto (fun r=>chargedF2 x r/(log r)^2) (𝓝[>] 0) (𝓝 D):=by
  refine ⟨(x*Li 2 x+(Li 1 x)^2/2)/(1-x),?_,physical_double_log x X U⟩
  simpa only [actual_source_spectral_moment] using actual_source_series (x:=x) X.le (by linarith)

#print axioms actual_source_spectral_moment
#print axioms physical_all_even_spin
end AdS5CFT4.Perturbative.TwistTwoOPE
