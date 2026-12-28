import AdS5CFT4.Localization.DefectFiniteArea
import Mathlib.Analysis.Polynomial.Basic
/-! # Finite-rank protected length-one/two area moments
The genuine SU(N) differentiations give the two imaginary-twisted
single-letter even moments and the length-two normal-ordering norm.
For N≥2 the normalized 112 coefficient squared has a finite weak
limit (N²−2)/(N²−1), and a fixed-N strong limit 2. The positivity of
the higher Gram matrix at arbitrary N,coupling is not asserted; the
selected coefficient has positive limits at both ends. All physical
operator identifications are the cited equatorial localization input.
-/
open Real Polynomial Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DefectFiniteOPE
open DefectFiniteLoop DefectFiniteArea
theorem Ppos {N:ℕ}(N0:0< N){z:ℝ}(H:0≤z):0<(P N).eval z:=by
  rw [P_eval];exact div_pos (assoc_positive N0 H) (by exact_mod_cast N0)
theorem cpos {N:ℕ}(N0:2≤ N):0<c N:=by
  rw [c_form (by omega)]
  exact div_pos (sub_pos.mpr (by exact_mod_cast (show 1<N by omega))) (by positivity)
theorem Pderiv_eval(N:ℕ)(z:ℝ):(P N).derivative.eval z=assocSlope N z/(N:ℝ):=by
  have Q:HasDerivAt (fun x:ℝ ↦(P N).eval x) ((P N).derivative.eval z) z:=(P N).hasDerivAt z
  simp_rw [P_eval] at Q
  exact Q.unique ((assoc_hasDerivAt N z).div_const (N:ℝ))
theorem w0pos {N:ℕ}(N0:0< N){z:ℝ}(H:0≤z):0<W N 0 z:=mul_pos (exp_pos _) (Ppos N0 H)
theorem w1pos {N:ℕ}(N0:2≤ N){z:ℝ}(H:0≤z):0<W N 1 z:=by
  unfold W D;simp only [show D N 0=P N by rfl,eval_add,eval_mul,eval_C]
  rw [Pderiv_eval]
  have A:0≤assocSlope N z/(N:ℝ):=div_nonneg (assocSlope_nonneg N H) (by positivity)
  exact mul_pos (exp_pos _) (add_pos_of_nonneg_of_pos A (mul_pos (cpos N0) (Ppos (by omega) H)))
def m2(N:ℕ)(z:ℝ):ℝ:= -(iteratedDeriv 2 (area N z) 0)/(W N 0 z)
def m4(N:ℕ)(z:ℝ):ℝ:=iteratedDeriv 4 (area N z) 0/(W N 0 z)
def R(N:ℕ)(z:ℝ):ℝ:=3*(W N 2 z*W N 0 z)/(W N 1 z)^2-1
theorem m2_formula(N:ℕ)(z:ℝ):m2 N z=z/(2*π^2)*W N 1 z/W N 0 z:=by
  unfold m2;rw [area2_zero];ring
theorem m4_formula(N:ℕ)(z:ℝ):m4 N z=3*z^2/(4*π^4)*W N 2 z/W N 0 z:=by
  unfold m4;rw [area4_zero]
theorem actual_ratio {N:ℕ}(N0:2≤ N){z:ℝ}(H:0< z):
    m4 N z/(m2 N z)^2-1=R N z:=by
  rw [m4_formula,m2_formula];unfold R
  field_simp [H.ne',pi_ne_zero,(w0pos (N:=N) (by omega) H.le).ne',(w1pos N0 H.le).ne'] <;>ring
theorem weak_value {N:ℕ}(N0:2≤ N):
    R N 0=((N:ℝ)^2-2)/((N:ℝ)^2-1):=by
  unfold R
  rw [w2_zero N0,w1_zero (by omega),w0_zero (by omega)]
  have A:1<(N:ℝ):=by exact_mod_cast (show 1<N by omega)
  have B:0<(N:ℝ)^2-1:=by nlinarith only [mul_pos (sub_pos.mpr A) (show 0<(N:ℝ)+1 by linarith)]
  field_simp [B.ne',show (N:ℝ)≠0 by positivity] <;>ring
theorem R_cont0 {N:ℕ}(N0:2≤ N):ContinuousAt (R N) 0:=by
  have C0:ContinuousAt (W N 0) 0:=(W_cont N 0).continuousAt
  have C1:ContinuousAt (W N 1) 0:=(W_cont N 1).continuousAt
  have C2:ContinuousAt (W N 2) 0:=(W_cont N 2).continuousAt
  exact (((C2.mul C0).const_mul 3).div (C1.pow 2) (pow_ne_zero _ (w1pos N0 (by norm_num)).ne')).sub_const 1
theorem weak {N:ℕ}(N0:2≤ N):
    Tendsto (fun z:ℝ ↦m4 N z/(m2 N z)^2-1) (𝓝[>] 0) (𝓝 (((N:ℝ)^2-2)/((N:ℝ)^2-1))):=by
  rw [←weak_value N0]
  apply ((R_cont0 N0).tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z H
  exact (actual_ratio N0 H).symm
theorem poly_ne {N:ℕ}(N0:0< N):P N≠0:=by intro H;have E:=p0 N0;rw [H] at E;simp at E
theorem deriv_decay {N:ℕ}(N0:0< N):
    Tendsto (fun z:ℝ ↦(P N).derivative.eval z/(P N).eval z) atTop (𝓝 0):=
  (Polynomial.isLittleO_atTop_of_degree_lt (P N).derivative (P N) (degree_derivative_lt (poly_ne N0))).tendsto_div_nhds_zero
theorem second_decay {N:ℕ}(N0:0< N):
    Tendsto (fun z:ℝ ↦(P N).derivative.derivative.eval z/(P N).eval z) atTop (𝓝 0):=
  (Polynomial.isLittleO_atTop_of_degree_lt (P N).derivative.derivative (P N) (degree_derivative_le.trans_lt (degree_derivative_lt (poly_ne N0)))).tendsto_div_nhds_zero
theorem first_ratio {N:ℕ}(N0:0< N){z:ℝ}(H:0≤z):
    W N 1 z/W N 0 z=c N+(P N).derivative.eval z/(P N).eval z:=by
  unfold W D;simp only [show D N 0=P N by rfl,eval_add,eval_mul,eval_C]
  field_simp [(Ppos N0 H).ne',exp_ne_zero] <;>ring
theorem second_ratio {N:ℕ}(N0:0< N){z:ℝ}(H:0≤z):
    W N 2 z/W N 0 z=(c N)^2+2*c N*((P N).derivative.eval z/(P N).eval z)+(P N).derivative.derivative.eval z/(P N).eval z:=by
  unfold W;rw [d₂,show D N 0=P N by rfl]
  simp only [eval_add,eval_mul,eval_C]
  field_simp [(Ppos N0 H).ne',exp_ne_zero] <;>ring
theorem first_atTop {N:ℕ}(N0:0< N):
    Tendsto (fun z:ℝ ↦W N 1 z/W N 0 z) atTop (𝓝 (c N)):=by
  have H:Tendsto (fun z:ℝ ↦c N+(P N).derivative.eval z/(P N).eval z) atTop (𝓝 (c N)):=by simpa using (deriv_decay N0).const_add (c N)
  apply H.congr';filter_upwards [eventually_ge_atTop (0:ℝ)] with z Z
  exact (first_ratio N0 Z).symm
theorem second_atTop {N:ℕ}(N0:0< N):
    Tendsto (fun z:ℝ ↦W N 2 z/W N 0 z) atTop (𝓝 ((c N)^2)):=by
  have H:Tendsto (fun z:ℝ ↦(c N)^2+2*c N*((P N).derivative.eval z/(P N).eval z)+(P N).derivative.derivative.eval z/(P N).eval z)
      atTop (𝓝 ((c N)^2)):=by
    simpa using (((deriv_decay N0).const_mul (2*c N)).const_add ((c N)^2)).add (second_decay N0)
  apply H.congr';filter_upwards [eventually_ge_atTop (0:ℝ)] with z Z
  exact (second_ratio N0 Z).symm
theorem R_atTop {N:ℕ}(N0:2≤ N):Tendsto (R N) atTop (𝓝 2):=by
  have E:3*(c N)^2/(c N)^2-1=2:=by field_simp [(cpos N0).ne'] <;> norm_num
  have H:=(((second_atTop (by omega : 0<N)).const_mul 3).div ((first_atTop (by omega : 0<N)).pow 2) (pow_ne_zero _ (cpos N0).ne')).sub_const 1
  rw [E] at H
  apply H.congr';filter_upwards [eventually_ge_atTop (0:ℝ)] with z Z
  unfold R
  change 3*(W N 2 z/W N 0 z)/(W N 1 z/W N 0 z)^2-1=_
  field_simp [(w0pos (N:=N) (by omega) Z).ne',(w1pos N0 Z).ne'] <;>ring
theorem strong {N:ℕ}(N0:2≤ N):
    Tendsto (fun z:ℝ ↦m4 N z/(m2 N z)^2-1) atTop (𝓝 2):=by
  apply (R_atTop N0).congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with z H
  exact (actual_ratio N0 H).symm
#print axioms actual_ratio
#print axioms weak
#print axioms strong
end AdS5CFT4.Localization.DefectFiniteOPE
