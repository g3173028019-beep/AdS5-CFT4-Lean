import AdS5CFT4.Localization.WilsonBoundaryCauchyLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
/-! Euler sine product on the imaginary axis and the actual
cell-by-cell integral-versus-sum difference. This is a direct
route to the measured boundary constant without a Gamma/Binet
assumption. Every finite difference is nonnegative and monotone. -/
noncomputable section
open Real Complex Set MeasureTheory Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryDressing

def cellSum(q:ℝ)(N:ℕ):ℝ:=∑n∈Finset.range N,poleLog q (n+1)
def cellGap(q:ℝ)(N:ℕ):ℝ:=(∫x in (0:ℝ)..N,poleLog q x)-cellSum q N

lemma sine_factor(q:ℝ)(n:ℕ):1+sineTerm ((q:ℂ)*I) n=(↑(1+q^2/((n+1:ℕ):ℝ)^2:ℝ):ℂ):=by
  unfold sineTerm
  push_cast
  rw [mul_pow,Complex.I_sq]
  ring

lemma sine_product {q:ℝ}(Q:0<q):
    Tendsto (fun N:ℕ=>∏n∈Finset.range N,(1+q^2/((n+1:ℕ):ℝ)^2)) atTop
      (𝓝 (BoundaryFlavor.sinhc (π*q))):=by
  have N:(q:ℂ)*I≠0:=mul_ne_zero (Complex.ofReal_ne_zero.mpr Q.ne') Complex.I_ne_zero
  have H:=tendsto_euler_sin_prod' N
  have E:Complex.sin (π*((q:ℂ)*I))/(π*((q:ℂ)*I))=(BoundaryFlavor.sinhc (π*q):ℂ):=by
    rw [←mul_assoc,Complex.sin_mul_I,mul_div_mul_right _ _ Complex.I_ne_zero,
      BoundaryFlavor.sinhc,if_neg (mul_ne_zero Real.pi_ne_zero Q.ne')]
    push_cast
    rfl
  rw [E] at H
  have T:=Complex.continuous_re.continuousAt.tendsto.comp H
  rw [Complex.ofReal_re] at T
  apply T.congr'
  exact Eventually.of_forall (fun n=>by
    change (∏i∈Finset.range n,(1+sineTerm ((q:ℂ)*I) i)).re=_
    simp_rw [sine_factor]
    rw [←Complex.ofReal_prod,Complex.ofReal_re])

lemma log_cell_limit{q:ℝ}(Q:0<q):
    Tendsto (cellSum q) atTop (𝓝 (Real.log (BoundaryFlavor.sinhc (π*q)))):=by
  have H:=(Real.continuousAt_log (BoundaryFlavor.sinhc_pos (π*q)).ne').tendsto.comp (sine_product Q)
  apply H.congr'
  exact Eventually.of_forall (fun n=>by
    change Real.log (∏i∈Finset.range n,(1+q^2/((i+1:ℕ):ℝ)^2))=_
    rw [Real.log_prod (fun i _=>(show 0<1+q^2/((i+1:ℕ):ℝ)^2 by positivity).ne')]
    unfold cellSum poleLog
    simp [Nat.cast_add])

lemma pole_integral(q:ℝ)(Q:0<q):(∫x in Ioi (0:ℝ),poleLog q x)=π*q:=by
  have H:=actual_pole_energy q Q
  rw [integral_div] at H
  have E:2*π≠0:=by positivity
  have J: (∫x in Ioi (0:ℝ),poleLog q x)=(q/2)*(2*π):=(div_eq_iff E).mp H
  rw [J]
  ring

lemma pole_cell_limit{q:ℝ}(Q:0<q):
    Tendsto (fun N:ℕ=>(∫x in (0:ℝ)..N,poleLog q x)) atTop (𝓝 (π*q)):=by
  rw [←pole_integral q Q]
  exact (intervalIntegral_tendsto_integral_Ioi 0 (actual_pole_integrable q Q) tendsto_id).comp tendsto_natCast_atTop_atTop

lemma cellGap_limit{q:ℝ}(Q:0<q):
    Tendsto (cellGap q) atTop (𝓝 (-remLog (2*π*q))) :=by
  have T:=(pole_cell_limit Q).sub (log_cell_limit Q)
  rw [log_sinhc_split (by positivity :0≤π*q),show 2*(π*q)=2*π*q by ring,
    show π*q-(π*q+remLog (2*π*q))= -remLog (2*π*q) by ring] at T
  exact T

lemma pole_antitone(q:ℝ){x y:ℝ}(X:0<x)(H:x≤y):poleLog q y≤poleLog q x:=by
  unfold poleLog
  exact Real.log_le_log (by positivity) (add_le_add_right
    (div_le_div_of_nonneg_left (sq_nonneg q) (sq_pos_of_pos X) (pow_le_pow_left₀ X.le H 2)) 1)

lemma interval_pole_int{q:ℝ}(Q:0<q){a b:ℝ}(A:0≤a)(B:a≤b):IntervalIntegrable (poleLog q) volume a b:=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le B).mpr ((actual_pole_integrable q Q).mono_set (fun x X=>A.trans_lt X.1))

lemma interval_pole_lower{q a b:ℝ}(Q:0<q)(A:0≤a)(B:a≤b):
    (b-a)*poleLog q b≤∫x in a..b,poleLog q x:=by
  have I:IntegrableOn (poleLog q) (Ioc a b):=(intervalIntegrable_iff_integrableOn_Ioc_of_le B).mp (interval_pole_int Q A B)
  have J:IntegrableOn (fun _:ℝ=>poleLog q b) (Ioc a b):=integrableOn_const (by simp [Real.volume_Ioc])
  have H:(∫x in Ioc a b,poleLog q b)≤∫x in Ioc a b,poleLog q x:=by
    apply integral_mono_ae J I
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x X
    exact pole_antitone q (A.trans_lt X.1) X.2
  rw [←intervalIntegral.integral_of_le B,←intervalIntegral.integral_of_le B,intervalIntegral.integral_const,smul_eq_mul] at H
  exact H

lemma gap_increment{q:ℝ}(Q:0<q)(N:ℕ):0≤cellGap q (N+1)-cellGap q N:=by
  have A:0≤(N:ℝ):=Nat.cast_nonneg _
  have B:(N:ℝ)≤((N+1:ℕ):ℝ):=by exact_mod_cast Nat.le_succ N
  have I:=interval_pole_int Q A B
  have J:=interval_pole_int Q (by norm_num:0≤(0:ℝ)) A
  unfold cellGap cellSum
  rw [Finset.sum_range_succ,←intervalIntegral.integral_add_adjacent_intervals J I]
  have H:=interval_pole_lower Q A B
  push_cast at H ⊢
  rw [show (N:ℝ)+1-N=1 by ring,one_mul] at H
  linarith

lemma cellGap_mono{q:ℝ}(Q:0<q):Monotone (cellGap q):=monotone_nat_of_le_succ (fun N=>sub_nonneg.mp (gap_increment Q N))
lemma cellGap_nonneg{q:ℝ}(Q:0<q)(N:ℕ):0≤cellGap q N:=by
  have H:=cellGap_mono Q (Nat.zero_le N)
  simpa [cellGap,cellSum] using H

#print axioms cellGap_limit
#print axioms cellGap_nonneg
end AdS5CFT4.Localization.BoundaryDressing
