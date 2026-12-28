import AdS5CFT4.Gauge.FuchsTaylorSeries
import AdS5CFT4.Gauge.FuchsTaylorEvaluate
/-! Removal of a simple zero and construction of its actual
analytic primitive by convergent series. This isolates the
regular part of a logarithmic tortoise coordinate; no horizon
smoothness or antiderivative is postulated. -/
noncomputable section
namespace AdS5CFT4.Gauge.FuchsTaylor
open Real Filter
open scoped Topology
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
theorem series_shift_bound{c:ℕ→E}{M R:ℝ}(B:∀n,‖c n‖≤M*R^n):
    ∀n,‖c (n+1)‖≤(M*R)*R^n:=by
  intro n;simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using B (n+1)
theorem series_shift_read{c:ℕ→E}{M R:ℝ}(mp:0<M)(rp:0<R)(B:∀n,‖c n‖≤M*R^n)
    {t:ℝ}(H:R*‖t‖<1):
    seriesEval c t=c 0+t • seriesEval (fun n=>c (n+1)) t:=by
  rw [series_tail mp rp B H]
  congr 1
  simp only [seriesEval,pow_succ,mul_comm _ t,mul_smul]
  exact (series_summable (mul_pos mp rp) rp (series_shift_bound B) H).tsum_const_smul t
theorem analytic_divided_difference{f:ℝ→E}{h:ℝ}(H:AnalyticAt ℝ f h):
    ∃q:ℝ→E,AnalyticAt ℝ q 0∧∃δ>0,∀t:ℝ,‖t‖<δ→f (h+t)=f h+t • q t:=by
  obtain ⟨c,c0,M,R,mp,rp,B,ρ,ρp,S⟩:=analytic_coefficients H
  refine ⟨seriesEval (fun n=>c (n+1)),actual_series_analytic (mul_pos mp rp) rp (series_shift_bound B),
    min ρ (1/(2*R)),lt_min ρp (by positivity),?_⟩
  intro t ht
  have T:‖t‖<1/(2*R):=ht.trans_le (min_le_right ..)
  have U:R*‖t‖<1:=by have J:=(lt_div_iff₀ (by positivity:0<2*R)).mp T;nlinarith
  rw [←(S t (ht.trans_le (min_le_left ..))).tsum_eq]
  change seriesEval c t=f h+t • seriesEval (fun n=>c (n+1)) t
  rw [series_shift_read mp rp B U,c0]
def primitiveCoeff(c:ℕ→E):ℕ→E
  | 0 => 0
  | n+1 =>  (1/((n+1:ℕ):ℝ)) • c n
theorem primitive_coeff_bound{c:ℕ→E}{M R:ℝ}(mp:0<M)(rp:0<R)(B:∀n,‖c n‖≤M*R^n):
    ∀n,‖primitiveCoeff c n‖≤(M/R)*R^n:=by
  intro n;cases n with
  |zero=>simpa [primitiveCoeff] using (div_nonneg mp.le rp.le)
  |succ n=>
    unfold primitiveCoeff
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have L:1/((n+1:ℕ):ℝ)≤1:=(div_le_one (by positivity)).mpr (by push_cast; linarith)
    calc
      _ ≤ ‖c n‖:=mul_le_of_le_one_left (norm_nonneg _) L
      _ ≤ M*R^n:=B n
      _ = _ :=by rw [pow_succ];field_simp [rp.ne']
theorem primitive_D(c:ℕ→E):seriesD (primitiveCoeff c)=c:=by
  funext n
  simp only [seriesD,primitiveCoeff,smul_smul]
  rw [mul_one_div_cancel (by positivity),one_smul]
theorem actual_analytic_primitive{f:ℝ→E}{h:ℝ}(H:AnalyticAt ℝ f h):
    ∃P:ℝ→E,AnalyticAt ℝ P 0∧P 0=0∧∃δ>0,
       ∀t:ℝ,‖t‖<δ→HasDerivAt P (f (h+t)) t:=by
  obtain ⟨c,c0,M,R,mp,rp,B,ρ,ρp,S⟩:=analytic_coefficients H
  have PB:=primitive_coeff_bound mp rp B
  refine ⟨seriesEval (primitiveCoeff c),actual_series_analytic (div_pos mp rp) rp PB,
    (series_eval_zero _).trans rfl,min ρ (1/(4*R)),lt_min ρp (by positivity),?_⟩
  intro t ht
  have D:=actual_series_deriv (div_pos mp rp) rp PB (ht.trans_le (min_le_right ..))
  rw [primitive_D] at D
  have T:seriesEval c t=f (h+t):=(S t (ht.trans_le (min_le_left ..))).tsum_eq
  exact T ▸ D
#print axioms analytic_divided_difference
#print axioms actual_analytic_primitive
end AdS5CFT4.Gauge.FuchsTaylor
