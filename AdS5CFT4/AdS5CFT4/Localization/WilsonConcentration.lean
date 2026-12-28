import AdS5CFT4.Localization.DoubleWilson
import AdS5CFT4.Localization.Planar

/-! # L² concentration, not only a limit of mean moments
The exact connected trace controls the random normalized Laplace transform
of the empirical eigenvalue measure. A nonnegative exchange trace, with
the true Hermite norm factors, bounds the variance by W_N(2t)/N. -/
open Finset Real Filter Set MeasureTheory Matrix
open scoped Topology BigOperators Matrix
noncomputable section
namespace AdS5CFT4.Localization.WilsonConcentration
open ExteriorWilson DoubleWilson

def traceExp {N : ℕ} (t : ℝ) (x : cartan N) := ∑ i,exp (t*x i)
def fluct (N : ℕ) (t m : ℝ) :=
  (∫ x : cartan N, weylWeight x*(traceExp t x/(N:ℝ)-m)^2 ∂gaussianCartan N)/partition N

private theorem moment_integrable (N : ℕ) (t : ℝ) :
    Integrable (fun x : cartan N ↦ weylWeight x*traceExp t x) (gaussianCartan N) := by
  simp only [traceExp,Finset.mul_sum,←sourceWeight_single]
  exact integrable_finsetSum _ (fun j _ ↦ integrable_sourceWeight _)

private theorem square_integrable (N : ℕ) (t : ℝ) :
    Integrable (fun x : cartan N ↦ weylWeight x*traceExp t x*traceExp t x) (gaussianCartan N) := by
  have e (x : cartan N) : weylWeight x*traceExp t x*traceExp t x=
      ∑ j : Fin N,∑ k,sourceWeight (WilsonExchange.mark j k t t) x := by
    simp only [traceExp,Finset.mul_sum,Finset.sum_mul,sourceWeight,WilsonExchange.mark,Pi.add_apply,
      add_mul,exp_add,Finset.prod_mul_distrib]
    have p (i : Fin N) : (∏ j,exp (singleSource i t j*x j))=exp (t*x i) := by
      rw [Finset.prod_eq_single i];simp [singleSource];intro j _ hj;simp [singleSource,hj];simp
    simp only [p,mul_assoc]
    exact Finset.sum_comm
  simp_rw [e];exact integrable_finsetSum _ (fun _ _ ↦ integrable_finsetSum _ (fun _ _ ↦ integrable_sourceWeight _))

private theorem norm_integrable (N : ℕ) : Integrable (fun x : cartan N ↦ weylWeight x) (gaussianCartan N) := by
  have e : sourceWeight (0:cartan N)=fun x ↦ weylWeight x := by funext x;simp [sourceWeight]
  rw [←e];exact integrable_sourceWeight _

theorem fluct_split {N : ℕ} (hN : 0<N) (t m : ℝ) :
    fluct N t m=connected N t t/(N:ℝ)^2+(wilson N t-m)^2 := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have hz := (partition_pos N).ne'
  have E (x : cartan N) : weylWeight x*(traceExp t x/(N:ℝ)-m)^2 =
      weylWeight x*traceExp t x*traceExp t x/(N:ℝ)^2-
      (2*m/(N:ℝ))*(weylWeight x*traceExp t x)+weylWeight x*m^2 := by ring
  have Z : (∫ x : cartan N,weylWeight x ∂gaussianCartan N)=partition N := by
    simp [partition,sourceIntegral,sourceWeight]
  have T : (∫ x : cartan N,weylWeight x*traceExp t x ∂gaussianCartan N)=
      (N:ℝ)*partition N*wilson N t := by
    simp only [traceExp,Finset.mul_sum,←sourceWeight_single]
    rw [integral_finsetSum _ (fun _ _ ↦ integrable_sourceWeight _),wilson]
    change (∑ j : Fin N,sourceIntegral (singleSource j t))=_
    field_simp
  have TT : (∫ x : cartan N,weylWeight x*traceExp t x*traceExp t x ∂gaussianCartan N)=
      doubleTrace N t t*partition N := by rw [doubleTrace,div_mul_cancel₀ _ hz];rfl
  simp only [fluct,E]
  have hi : Integrable (fun x : cartan N ↦ weylWeight x*traceExp t x*traceExp t x/(N:ℝ)^2-
    (2*m/(N:ℝ))*(weylWeight x*traceExp t x)) (gaussianCartan N) :=
    ((square_integrable N t).div_const _).sub ((moment_integrable N t).const_mul _)
  rw [integral_add hi ((norm_integrable N).mul_const (m^2)),
    integral_sub ((square_integrable N t).div_const ((N:ℝ)^2)) ((moment_integrable N t).const_mul (2*m/(N:ℝ))),
    integral_div,integral_const_mul,integral_mul_const,Z,T,TT,connected]
  field_simp;ring

theorem variance_bound {N : ℕ} (hN : 0<N) (t : ℝ) :
    0≤fluct N t (wilson N t) ∧ fluct N t (wilson N t)≤wilson N (2*t)/N := by
  constructor
  · apply div_nonneg _ (partition_pos N).le
    exact integral_nonneg (fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · rw [fluct_split hN,sub_self,zero_pow (by decide : 2≠0),add_zero,connected_exact hN,
      ←one_trace hN,←two_mul]
    have tr : 0≤(occupied N t*occupied N t).trace := by
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,occupied_apply]
      apply sum_nonneg;intro i _;apply sum_nonneg;intro j _
      rw [hermiteGram_comm (i:ℕ) (j:ℕ)]
      exact (show 0≤(hermiteGram j i t)^2/((i.val.factorial:ℝ)*j.val.factorial) by positivity).trans_eq (by ring)
    apply (div_le_div_of_nonneg_right (sub_le_self _ tr) (sq_nonneg _)).trans_eq
    have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
    field_simp

theorem empirical_Laplace_L2 {u : ℝ} (hu : 0≤u) :
    Tendsto (fun N : ℕ ↦ fluct N (sqrt (u/N)) (besselRatio u)) atTop (𝓝 0) := by
  have H := wilson_planar_limit (4*u) (by positivity)
  have rep (N : ℕ) : sqrt ((4*u)/(N:ℝ))=2*sqrt (u/N) := by
    rw [show 4*u/(N:ℝ)=4*(u/N) by ring,Real.sqrt_mul (by norm_num)];norm_num
  simp only [rep] at H
  have B := H.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
  simp only [mul_zero] at B
  have V : Tendsto (fun N : ℕ ↦ fluct N (sqrt (u/N)) (wilson N (sqrt (u/N)))) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ B
    · filter_upwards [eventually_ge_atTop 1] with N h using (variance_bound h _).1
    · filter_upwards [eventually_ge_atTop 1] with N h
      exact (variance_bound h _).2.trans_eq (by ring)
  have S := V.add (((wilson_planar_limit u hu).sub_const (besselRatio u)).pow 2)
  simp only [sub_self,zero_pow (by decide : 2≠0),add_zero] at S
  apply S.congr';filter_upwards [eventually_ge_atTop 1] with N h
  simp [fluct_split h]

#print axioms empirical_Laplace_L2
end AdS5CFT4.Localization.WilsonConcentration
