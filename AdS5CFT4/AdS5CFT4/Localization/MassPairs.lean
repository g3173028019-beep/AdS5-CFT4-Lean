import AdS5CFT4.Localization.MassLinear
import Mathlib.Data.Nat.Choose.Cast
import AdS5CFT4.Localization.Center
/-! # Exact finite-rank colour factor for the first integrated-correlator coefficient
The ordered pair sum is under the measured Δ²-weighted Gaussian. Treating
the eigenvalues as independent gives an incorrect colour dependence. -/
open MeasureTheory ProbabilityTheory Finset Real Filter
noncomputable section
namespace AdS5CFT4.Localization.MassPairs
open MassLinear

def traceX {N} (x : cartan N) := ∑ i,x i
def pair {N} (d : ℕ) (x : cartan N) := ∑ i,∑ j,(x i-x j)^d
def P (N d : ℕ) := (∫ x,pair d x ∂weylMeasure N)/partition N

theorem trace_lin (N : ℕ) : traceX (N:=N)=lin (fun _ ↦1) := by funext x;simp [traceX,lin]
theorem coord_lin {N} (i : Fin N) : (fun x : cartan N ↦x i)=lin (singleSource i 1) := by
  funext x;simp [lin,singleSource,ite_mul]
theorem gap_lin {N} (i j : Fin N) : (fun x : cartan N ↦x i-x j)=lin (fun k ↦singleSource i 1 k-singleSource j 1 k) := by
  funext x;simp [lin,sub_mul,sum_sub_distrib,singleSource,ite_mul]
theorem int_coord {N} (i : Fin N) (d : ℕ) : Integrable (fun x : cartan N ↦(x i)^d) (weylMeasure N) := by
  simpa only [←coord_lin] using power (singleSource i 1) d
theorem int_gap {N} (i j : Fin N) (d : ℕ) : Integrable (fun x : cartan N ↦(x i-x j)^d) (weylMeasure N) := by
  simpa only [←gap_lin] using power (fun k ↦singleSource i 1 k-singleSource j 1 k) d
theorem int_pair (N d : ℕ) : Integrable (pair (N:=N) d) (weylMeasure N) :=
  integrable_finsetSum univ (fun i _ ↦integrable_finsetSum univ (fun j _ ↦int_gap i j d))

theorem coordinate_sq {N : ℕ} (hN : 0<N) :
    ∫ x : cartan N,(∑ i,(x i)^2) ∂weylMeasure N = (N:ℝ)^2*partition N := by
  rw [integral_finsetSum univ (fun i _ ↦int_coord i 2)]
  have H := rankMoment_cutoff N 2
  have A : tiltedMoment 2 0=1 := by simpa using tiltedMoment_recurrence 0 0
  norm_num [rankMoment,rankCoeff,Finset.sum_range_succ,A,Nat.cast_choose_two] at H
  have A' : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  field_simp [A',(partition_pos N).ne'] at H
  linear_combination H

theorem trace_gauss (N : ℕ) : mgf (traceX (N:=N)) (weylMeasure N)=fun t ↦exp (N*t^2/2)*partition N := by
  funext t
  rw [trace_lin,mgf_eq]
  simpa [partition] using sourceIntegral_common_shift (0 : cartan N) t

theorem trace_sq (N : ℕ) : ∫ x : cartan N,(traceX x)^2 ∂weylMeasure N=(N:ℝ)*partition N := by
  have H := iteratedDeriv_mgf_zero (X:=traceX (N:=N)) (μ:=weylMeasure N)
    (by rw [trace_lin,expSet];simp) 2
  rw [trace_gauss] at H
  have D (z : ℝ) : HasDerivAt (fun t : ℝ ↦ exp (N*t^2/2)*partition N)
      (exp (N*z^2/2)*(N*z)*partition N) z := by
    apply (((((hasDerivAt_id' z).pow 2).const_mul (N:ℝ)).div_const 2).exp.mul_const (partition N)).congr_deriv
    simp only [Pi.pow_apply,id_eq];ring
  have D2 := ((D 0).fun_mul ((hasDerivAt_id' (0:ℝ)).const_mul (N:ℝ)))
  have E : deriv (fun t : ℝ ↦exp (N*t^2/2)*partition N)=
      fun t ↦(exp (N*t^2/2)*partition N)*(N*t) := by funext z;rw [(D z).deriv];ring
  simp only [Pi.pow_apply] at H
  symm at H
  rw [H,show 2=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,E,D2.deriv]
  simp [mul_comm]

theorem pair_two {N} (x : cartan N) :
    pair 2 x=2*N*(∑ i,(x i)^2)-2*(traceX x)^2 := by
  have E (i j : Fin N) : (x i-x j)^2=(x i)^2+(x j)^2-2*(x i*x j) := by ring
  simp only [pair,E,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,←Finset.mul_sum,←Finset.sum_mul,traceX]
  ring

theorem measured_pair_two {N : ℕ} (hN : 0<N) : P N 2=2*N*((N:ℝ)^2-1) := by
  have I := integrable_finsetSum (univ : Finset (Fin N)) (fun i _ ↦int_coord i 2)
  have J : Integrable (fun x : cartan N ↦(traceX x)^2) (weylMeasure N) := by rw [trace_lin];exact power _ _
  unfold P
  simp_rw [pair_two]
  rw [integral_sub (I.const_mul (2*(N:ℝ))) (J.const_mul 2),integral_const_mul,integral_const_mul,coordinate_sq hN,trace_sq]
  field_simp [(partition_pos N).ne'] <;> ring
#print axioms measured_pair_two
end AdS5CFT4.Localization.MassPairs
