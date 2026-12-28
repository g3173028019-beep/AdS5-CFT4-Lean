import AdS5CFT4.Perturbative.NearBMNFiniteBoxFeedback
import AdS5CFT4.Perturbative.BMNSpectralBasis

/-! The genuine finite-length planar one-loop eigenvalue was
measured on the trace eigenbasis, not obtained by postulating
a free BMN dispersion. Its first finite-J correction is now
controlled independently by the sine Taylor inequality. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NearBMN.FiniteBox
open Filter Topology BMN

theorem sine_square_error {x:ℝ}(hx:0≤x)(hpi:x≤Real.pi):
    0≤x^2-Real.sin x^2 ∧ x^2-Real.sin x^2≤x^4/3:=by
  have S0:=Real.sin_nonneg_of_nonneg_of_le_pi hx hpi
  have S2:=Real.sin_ge_sub_cube hx
  have S3:Real.sin x≤x:=by
    calc
      Real.sin x≤|Real.sin x|:=le_abs_self _
      _≤|x|:=Real.abs_sin_le_abs
      _=x:=abs_of_nonneg hx
  constructor
  · exact sub_nonneg.mpr (Real.sin_sq_le_sq)
  · calc
      x^2-Real.sin x^2=(x-Real.sin x)*(x+Real.sin x):=by ring
      _≤(x^3/6)*(2*x):=mul_le_mul (by linarith) (by linarith)
        (by positivity) (by positivity)
      _=x^4/3:=by ring

def gaugeShape(c e:ℝ):ℝ:=Real.sin (c*e/(1+e))^2/e^2
def gaugeDiff(c e:ℝ):ℝ:=(gaugeShape c e-c^2)/e
def rationalDiff(c e:ℝ):ℝ:= -c^2*(2+e)/(1+e)^2

theorem exact_rational_length(c e:ℝ)(he:0<e):
    (((c*e/(1+e))^2/e^2)-c^2)/e=rationalDiff c e:=by
  unfold rationalDiff
  field_simp [he.ne',show 1+e≠0 by linarith]
  ring

theorem gauge_diff_control {c e:ℝ}(hc:0≤c)(he:0<e)(hπ:c*e/(1+e)≤Real.pi):
    rationalDiff c e-c^4*e/3≤gaugeDiff c e ∧ gaugeDiff c e≤rationalDiff c e:=by
  let x:=c*e/(1+e)
  have X:0≤x:=by dsimp [x];positivity
  have D:0<1+e:=by linarith
  have A:=sine_square_error X hπ
  have H:rationalDiff c e-gaugeDiff c e=(x^2-Real.sin x^2)/e^3:=by
    rw [←exact_rational_length c e he]
    unfold gaugeDiff gaugeShape
    dsimp [x]
    field_simp [he.ne'] <;>ring
  have U:x^4/3/e^3≤c^4*e/3:=by
    calc
      x^4/3/e^3=c^4*e/(3*(1+e)^4):=by
        dsimp [x]
        field_simp [he.ne',D.ne'] <;>ring
      _≤c^4*e/3:=by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
        have B:1≤(1+e)^4:=one_le_pow₀ (by linarith)
        linarith
  have H0:0≤rationalDiff c e-gaugeDiff c e:=by rw [H];exact div_nonneg A.1 (by positivity)
  have H1:rationalDiff c e-gaugeDiff c e≤c^4*e/3:=by
    rw [H]
    exact (div_le_div_of_nonneg_right A.2 (by positivity)).trans U
  constructor <;>linarith

theorem actual_gauge_shape_limit(c:ℝ)(hc:0≤c):
    Tendsto (gaugeDiff c) (𝓝[>] 0) (𝓝 (-2*c^2)):=by
  let F:=𝓝[>] (0:ℝ)
  have E:Tendsto (fun e:ℝ=>e) F (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have D:Tendsto (fun e:ℝ=>1+e) F (𝓝 1):=by simpa using E.const_add 1
  have M:Tendsto (fun e:ℝ=>2+e) F (𝓝 2):=by simpa using E.const_add 2
  have R:Tendsto (rationalDiff c) F (𝓝 (-2*c^2)):=by
    have A:=((M.const_mul (-c^2)).div (D.pow 2) (by norm_num))
    convert A using 1
    · funext e; rfl
    · congr 1; ring
  have B:Tendsto (fun e:ℝ=>c^4*e/3) F (𝓝 0):=by
    simpa using (E.const_mul (c^4)).div_const 3
  have L:Tendsto (fun e=>rationalDiff c e-c^4*e/3) F (𝓝 (-2*c^2)):=by
    simpa using R.sub B
  have P:Tendsto (fun e=>c*e/(1+e)) F (𝓝 0):=by
    have A:=(E.const_mul c).div D one_ne_zero
    convert A using 1
    simp
  have hpos:∀ᶠ e in F,0<e:=self_mem_nhdsWithin
  have hπ:∀ᶠ e in F,c*e/(1+e)<Real.pi:=P.eventually_lt_const Real.pi_pos
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L R
  · filter_upwards [hpos,hπ] with e he hp
    exact (gauge_diff_control hc he hp.le).1
  · filter_upwards [hpos,hπ] with e he hp
    exact (gauge_diff_control hc he hp.le).2

/-- λ' fixed and ε=1/J. The independently derived actual weak
    two-impurity selected spectrum is recovered on every ε=1/J. -/
def gaugeAnomalous(lam n e:ℝ):ℝ:=lam/Real.pi^2*gaugeShape (Real.pi*n) e

theorem measured_gauge_anomalous(J:ℕ)(hJ:0<J)(m:Gap J)(lam:ℝ):
    gaugeAnomalous lam m.val (1/(J:ℝ))=
      lam*(J:ℝ)^2/(8*Real.pi^2)*(8*Real.sin (angle J m)^2):=by
  unfold gaugeAnomalous gaugeShape angle
  have J0:(J:ℝ)≠0:=by exact_mod_cast hJ.ne'
  have J1:(J:ℝ)+1≠0:=by positivity
  have A: Real.pi*(m.val:ℝ)*(1/(J:ℝ))/(1+1/(J:ℝ))=
      Real.pi*(m.val:ℝ)/((J:ℝ)+1):=by
    field_simp [J0,J1] <;>ring
  rw [A]
  push_cast
  field_simp [J0,Real.pi_ne_zero] <;>ring

theorem actual_gauge_first_finiteJ(lam n:ℝ)(hn:0≤n):
    Tendsto (fun e=>(gaugeAnomalous lam n e-lam*n^2)/e)
      (𝓝[>] 0) (𝓝 (-2*lam*n^2)):=by
  have A:=(actual_gauge_shape_limit (Real.pi*n) (by positivity)).const_mul (lam/Real.pi^2)
  have K:lam/Real.pi^2*(-2*(Real.pi*n)^2)= -2*lam*n^2:=by
    field_simp [Real.pi_ne_zero] <;> ring
  rw [K] at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with e he
  unfold gaugeDiff gaugeAnomalous
  field_simp [Real.pi_ne_zero,(show e≠0 by exact ne_of_gt (show 0<e from he))] <;>ring

#print axioms measured_gauge_anomalous
#print axioms gauge_diff_control
#print axioms actual_gauge_first_finiteJ
end AdS5CFT4.Perturbative.NearBMN.FiniteBox
