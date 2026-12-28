import AdS5CFT4.Localization.AdjointWilsonMeasure
import AdS5CFT4.Localization.WilsonConcentration
/-! # Actual adjoint W_N and finite-rank mixed-sign exchange bound
The SU(N) adjoint character is the true U(N) trace at t times
the trace at −t minus the singlet, exactly centre-neutral.
The historical measured two-trace Hermite determinant formula
is reused for these literal sources. A weighted entrywise
Cauchy bound, using the genuine factorial normalization,
controls the opposite-sign connected contribution by O(N) at
fixed scaled coupling. It is enough for true planar factorization;
no stronger all-genus remainder is presumed.
-/
open Matrix Finset MeasureTheory Real
noncomputable section
namespace AdS5CFT4.Localization.AdjointWilsonFactorization
open AdjointWilsonWeights AdjointWilsonMeasure ExteriorWilson DoubleWilson WilsonConcentration
variable (N:ℕ) [NeZero N]

theorem exact_readout (N0:2≤N)(t:ℝ):
    AdjointWilsonMeasure.wilson N t=(doubleTrace N t (-t)-1)/((N:ℝ)^2-1):=by
  have Z:Integrable (fun _:cartan N ↦(1:ℝ)) (weylMeasure N):=by
    simpa [MassLinear.lin] using MassLinear.finite_exp (0:cartan N)
  have I:Integrable (fun x:cartan N ↦(∑i,exp (t*x i))*(∑j,exp (-t*x j))) (weylMeasure N):=by
    have E(x:cartan N): (∑i,exp (t*x i))*(∑j,exp (-t*x j))=character N t x+1:=by rw [matrix_weights];ring
    simp_rw [E]
    exact (character_i N t).add Z
  unfold AdjointWilsonMeasure.wilson
  simp_rw [matrix_weights]
  rw [integral_sub I Z,MassLinear.measure_one N,integral_weylMeasure]
  -- The original same-circle measure is exactly the Weyl weighted Gaussian.
  have E:(∫x:cartan N,weylWeight x*((∑i,exp (t*x i))*(∑j,exp (-t*x j))) ∂gaussianCartan N)=
      doubleTrace N t (-t)*partition N:=by
    rw [doubleTrace,div_mul_cancel₀ _ (partition_pos N).ne']
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [E]
  have D:0<(N:ℝ)^2-1:=by
    have P:(2:ℝ)≤N:=by exact_mod_cast N0
    nlinarith [sq_nonneg ((N:ℝ)-2)]
  field_simp [D.ne',(partition_pos N).ne'] <;>ring

theorem fundamental_even(N:ℕ)(t:ℝ):AdS5CFT4.Localization.wilson N (-t)=AdS5CFT4.Localization.wilson N t:=by
  rw [wilson_associated,wilson_associated,neg_sq]

theorem exact_factor (N0:2≤N)(t:ℝ):
    AdjointWilsonMeasure.wilson N t=
      (AdS5CFT4.Localization.wilson N t)^2+
        (connected N t (-t)+(AdS5CFT4.Localization.wilson N t)^2-1)/((N:ℝ)^2-1):=by
  rw [exact_readout N N0,connected,fundamental_even]
  have D:0<(N:ℝ)^2-1:=by
    have P:(2:ℝ)≤N:=by exact_mod_cast N0
    nlinarith [sq_nonneg ((N:ℝ)-2)]
  field_simp [D.ne'] <;>ring

def pairing(N:ℕ)(s t:ℝ):ℝ:=
  ∑i:Fin N,∑j:Fin N,hermiteGram i j s*hermiteGram i j t/((i.val.factorial:ℝ)*j.val.factorial)

theorem trace_pair(N:ℕ)(s t:ℝ):
    (occupied N s*occupied N t).trace=pairing N s t:=by
  unfold pairing Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,occupied_apply]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [hermiteGram_comm (j:ℕ) (i:ℕ)]
  ring

theorem pair_bound(N:ℕ)(s t:ℝ):
    |pairing N s t|≤(pairing N s s+pairing N t t)/2:=by
  have H(i j:Fin N)(sign:ℝ)(S:sign^2=1):
      sign*2*(hermiteGram i j s*hermiteGram i j t/((i.val.factorial:ℝ)*j.val.factorial))≤
        hermiteGram i j s*hermiteGram i j s/((i.val.factorial:ℝ)*j.val.factorial)+
        hermiteGram i j t*hermiteGram i j t/((i.val.factorial:ℝ)*j.val.factorial):=by
    have D:0<(i.val.factorial:ℝ)*j.val.factorial:=by positivity
    rw [←add_div,←mul_div_assoc]
    apply (div_le_div_iff_of_pos_right D).2
    nlinarith only [sq_nonneg (hermiteGram i j s-sign*hermiteGram i j t),
      congrArg (fun z:ℝ ↦z*(hermiteGram i j t)^2) S]
  rw [abs_le]
  constructor
  · have H0:=sum_le_sum (fun i (_:i∈univ) ↦sum_le_sum
      (fun j (_:j∈univ) ↦H i j (-1) (by norm_num)))
    simp only [sum_add_distrib,←mul_sum] at H0
    unfold pairing
    linarith only [H0]
  · have H0:=sum_le_sum (fun i (_:i∈univ) ↦sum_le_sum
      (fun j (_:j∈univ) ↦H i j 1 (by norm_num)))
    simp only [sum_add_distrib,←mul_sum] at H0
    unfold pairing
    linarith only [H0]

theorem trace_sq_bound(N:ℕ)(N0:0<N)(t:ℝ):
    (occupied N t*occupied N t).trace≤(N:ℝ)*AdS5CFT4.Localization.wilson N (2*t):=by
  have H:0≤fluct N t (AdS5CFT4.Localization.wilson N t):=(variance_bound N0 t).1
  rw [fluct_split N0,sub_self,zero_pow (by decide : 2≠0),add_zero,connected_exact N0,←one_trace N0,←two_mul] at H
  have P:(0:ℝ)<(N:ℝ)^2:=by positivity
  have Q:= (le_div_iff₀ P).1 H
  exact sub_nonneg.mp (by simpa only [zero_mul] using Q)

theorem trace_zero(N:ℕ):(occupied N 0).trace=N:=by
  simp [Matrix.trace,WilsonExchange.occupied_zero]

theorem opposite_bound(N:ℕ)(N0:0<N)(t:ℝ):
    |connected N t (-t)|≤(N:ℝ)*(1+AdS5CFT4.Localization.wilson N (2*t)):=by
  rw [connected_exact N0,add_neg_cancel,trace_zero]
  calc
    _≤|(N:ℝ)|+|(occupied N t*occupied N (-t)).trace|:=abs_sub _ _
    _≤(N:ℝ)+((occupied N t*occupied N t).trace+(occupied N (-t)*occupied N (-t)).trace)/2:=by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      apply add_le_add_right
      simpa only [trace_pair] using pair_bound N t (-t)
    _≤_:=by
      have A:=trace_sq_bound N N0 t
      have B:=trace_sq_bound N N0 (-t)
      rw [show 2*(-t)= -(2*t) by ring,fundamental_even] at B
      linarith only [A,B]

#print axioms exact_factor
#print axioms opposite_bound
end AdS5CFT4.Localization.AdjointWilsonFactorization
