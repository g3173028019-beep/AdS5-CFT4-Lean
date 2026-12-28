import AdS5CFT4.Perturbative.DoubleMagnonCharges
import AdS5CFT4.Perturbative.DoubleMagnonDelay
import AdS5CFT4.Perturbative.DoubleMagnonPohlmeyer

/-! # The delay is seen by the real energy-minus-spin density

The invariant stretching can vanish at impact. Away from impact the
Noether density and stretching profiles agree in the large-time limit,
with a uniform error bound at every position. Thus the shift can be
located by actual target-space charge packets, not just the reduced field. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Double
open Real Filter
open scoped Topology
set_option linter.unusedSimpArgs false

theorem balance {s v : ℝ} (V : 0<v) (S : s^2+v^2=1) (T U : ℝ) :
    totalCurrent s v T U-s*scaledDensity v T U=
      2*s*v^2*(v^2*cosh U^2-sinh (v*T)^2)/(D v (cosh U) (sinh (v*T)))^2:=by
  rw [current V S]
  let x:=sinh U;let y:=cosh U;let m:=sinh (v*T)
  have X : y^2-x^2=1:=cosh_sq_sub_sinh_sq U
  have Z : D v y m≠0:=(denominator V U T).ne'
  change readNumerator s v x y m/D v y m^2-s*(2*v*m*y/D v y m)^2=2*s*v^2*(v^2*y^2-m^2)/D v y m^2
  field_simp [Z];unfold readNumerator D Dx;grobner

theorem collision {s v : ℝ} (V : 0<v) (S : s^2+v^2=1) (U : ℝ) :
    scaledDensity v 0 U=0 ∧ totalCurrent s v 0 U=2*s*GiantMagnon.h U^2:=by
  have B:=balance V S 0 U
  have R : scaledDensity v 0 U=0:=by simp [scaledDensity]
  refine ⟨R,?_⟩;rw [R,mul_zero,sub_zero] at B
  rw [B];simp [D,GiantMagnon.h];field_simp [V.ne'] <;>ring

theorem uniform_tail {s v : ℝ} (P : 0<s) (V : 0<v) (S : s^2+v^2=1) (T U : ℝ) :
    |totalCurrent s v T U-s*scaledDensity v T U|≤2*s*GiantMagnon.h (v*T)^2:=by
  rw [balance V S]
  let y:=cosh U;let m:=sinh (v*T);let b:=cosh (v*T)
  have Y : 1≤y:=one_le_cosh U
  have B : 0<b:=cosh_pos _
  have E : b^2-m^2=1:=cosh_sq_sub_sinh_sq _
  have Z : 0<D v y m:=denominator V U T
  have D1 : v^2*b^2≤D v y m:=by unfold D;nlinarith [mul_nonneg (sq_nonneg v) (show 0≤y^2-1 by nlinarith),mul_nonneg (sq_nonneg m) (sq_nonneg s),congrArg (fun c:ℝ=>m^2*c) S,congrArg (fun c:ℝ=>v^2*c) E]
  have A : |v^2*y^2-m^2|≤D v y m:=by unfold D;exact abs_le.2 ⟨by nlinarith [mul_nonneg (sq_nonneg v) (sq_nonneg y)],by nlinarith [sq_nonneg m]⟩
  change |2*s*v^2*(v^2*y^2-m^2)/D v y m^2|≤2*s*(1/b)^2
  rw [abs_div,abs_of_pos (sq_pos_of_pos Z),abs_mul,abs_of_pos (by positivity : 0<2*s*v^2)]
  apply (div_le_iff₀ (sq_pos_of_pos Z)).2
  calc
    2*s*v^2*|v^2*y^2-m^2|≤2*s*v^2*D v y m:=by gcongr
    _ ≤ 2*s*(1/b)^2*D v y m^2:=by
      field_simp [B.ne'];nlinarith [mul_nonneg (mul_nonneg (by positivity:0≤2*s) Z.le) (sub_nonneg.2 D1)]

theorem current_asymptotes {s v : ℝ} (P : 0<s) (V : 0<v) (S : s^2+v^2=1) (d : ℝ) :
    Tendsto (fun T=>totalCurrent s v T (v*T+d)) atBot (𝓝 (s*pulse v (-exp d))) ∧
    Tendsto (fun T=>totalCurrent s v T (v*T+d)) atTop (𝓝 (s*pulse v (exp (-d)))):=by
  have A:=scattering_profiles V d
  have X (L : Filter ℝ) (H : Tendsto (fun T=>GiantMagnon.h (v*T)) L (𝓝 0)) :
      Tendsto (fun T=>totalCurrent s v T (v*T+d)-s*scaledDensity v T (v*T+d)) L (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _=>norm_nonneg _) (fun T=>uniform_tail P V S T (v*T+d))
    simpa using (H.pow 2).const_mul (2*s)
  have Hpos:=X _ (far.2.2.1.comp (tendsto_id.const_mul_atTop V))
  have Hneg:=X _ (far.2.2.2.comp (tendsto_id.const_mul_atBot V))
  exact ⟨by simpa only [Pi.add_def,sub_add_cancel,zero_add] using Hneg.add (A.1.const_mul s),
         by simpa only [Pi.add_def,sub_add_cancel,zero_add] using Hpos.add (A.2.const_mul s)⟩

end AdS5CFT4.Perturbative.GiantMagnon.Double
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Double.current_asymptotes
