import AdS5CFT4.Perturbative.CircularFluctSpectrum
import AdS5CFT4.Perturbative.CircularFluctLL

/-! # Same physical low-frequency instability in the independent LL limit

At fixed m,n and J/√λ=ω→∞, target time is κτ and slow target time
λt/J²=κτ/ω². The scaled square of the physical low angular frequency
tends to n²(n²−4m²)/4, the independently derived coherent-spin LL
squared frequency (not a finite-length anomalous dimension). -/
noncomputable section
namespace AdS5CFT4.Perturbative.CircularFluct
open Filter Real
open scoped Topology

def scaledLow (ω m n : ℝ) := ω^4/(ω^2+m^2)*low ω m n

theorem high_ratio {ω:ℝ} (w:0<ω) (m n:ℝ) :
    high ω m n / ω^2 = (n/ω)^2+2+2*Real.sqrt (1+(n/ω)^2*(1+(m/ω)^2)) := by
  have base : 0≤1+(n/ω)^2*(1+(m/ω)^2) := by positivity
  have E : discr ω m n=ω^2*Real.sqrt (1+(n/ω)^2*(1+(m/ω)^2)) := by
    have F:ω^4+n^2*(ω^2+m^2)=ω^4*(1+(n/ω)^2*(1+(m/ω)^2)) := by
      field_simp [w.ne'] <;> ring
    unfold discr
    rw [F,Real.sqrt_mul (by positivity),show ω^4=(ω^2)^2 by ring,Real.sqrt_sq (sq_nonneg ω)]
  rw [high,E]
  field_simp [w.ne'] <;> ring

theorem actual_slow_scaling {ω κ T J:ℝ} (w:0<ω) (T0:0<T)
    (m n:ℝ) (H:J=T*ω) (K:κ^2=ω^2+m^2) :
    (J^2/T^2)^2/κ^2*low ω m n=scaledLow ω m n := by
  rw [H,K,scaledLow]
  field_simp [T0.ne'] <;> ring

theorem slow_limit (m n:ℝ) :
    Tendsto (fun ω:ℝ=>scaledLow ω m n) atTop (𝓝 (LL.LLfreq m n)) := by
  have I:Tendsto (fun ω:ℝ=>ω⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero
  let F:=fun x:ℝ=>n^2*(n^2-4*m^2) /
    ((1+(m*x)^2)*((n*x)^2+2+2*Real.sqrt (1+(n*x)^2*(1+(m*x)^2))))
  have C:ContinuousAt F 0:=by unfold F;fun_prop (disch:=norm_num)
  have L : Tendsto (fun ω:ℝ=>F (ω⁻¹)) atTop (𝓝 (F 0)):=C.tendsto.comp I
  have eq:∀ᶠ ω:ℝ in atTop, F (ω⁻¹)=scaledLow ω m n := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with ω w
    have H:=high_ratio w m n
    simp only [div_eq_mul_inv] at H
    unfold F
    rw [←H,scaledLow,low_factor w]
    have K:0<ω^2+m^2:=by positivity
    have Q:high ω m n≠0:=(high_pos w m n).ne'
    have E:1+(m*ω⁻¹)^2=(ω^2+m^2)/ω^2:=by field_simp [w.ne'] <;> ring
    rw [E]
    field_simp [w.ne',K.ne',Q] <;> ring
  have R:=L.congr' eq
  simpa [F,LL.LLfreq,show (2:ℝ)+2=4 by norm_num] using R

end AdS5CFT4.Perturbative.CircularFluct
#print axioms AdS5CFT4.Perturbative.CircularFluct.actual_slow_scaling
#print axioms AdS5CFT4.Perturbative.CircularFluct.slow_limit
