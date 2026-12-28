import AdS5CFT4.SUSY.StringFlatSpectralDensity

/-! # Direct dispersion from a finite spectral window
At nonreal z the finite AdS sum is an ordinary finite set of pole
resolvents, not an analytic continuation of a guessed limit. Its weak
limit is explicitly integral(log difference) with the expected
threshold. The endpoint z=−1 belongs only to the chosen finite window;
it must not be advertised as a threshold of the full amplitude. -/
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section
namespace AdS5CFT4.SUSY.StringDispersion
open StringFlat

def den (z:ℂ)(x:ℝ):=(z+x)⁻¹
def C (d:ℕ)(z:ℂ):=∫x in (0:ℝ)..1,(x:ℂ)^d*den z x
def reg:ℕ→ℂ→ℂ
| 0,_=>0
| n+1,z=>1/((n:ℂ)+1)-z*reg n z

theorem nozero {z:ℂ}(h:z.im≠0)(x:ℝ):z+x≠0:=by
  intro q;have H:=congrArg Complex.im q;simp at H;exact h H

theorem dc {z:ℂ}(h:z.im≠0):Continuous (den z):=by unfold den;exact (continuous_const.add Complex.continuous_ofReal).inv₀ (nozero h)

theorem first {z:ℂ}(h:z.im≠0):
    C 0 z=Complex.log (z+1)-Complex.log z:=by
  have D (x:ℝ):HasDerivAt (fun x:ℝ↦Complex.log (z+x)) (den z x) x:=by
    have sl:z+x∈Complex.slitPlane:=Or.inr (by simpa using h)
    simpa [Function.comp_def,den] using
      ((Complex.hasDerivAt_log sl).comp (x:ℂ) ((hasDerivAt_id (x:ℂ)).const_add z)).comp_ofReal
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1) (fun x _↦D x) ((dc h).intervalIntegrable ..)
  simpa [C] using F

theorem monomial (n:ℕ):(∫x in (0:ℝ)..1,(x:ℂ)^n)=1/((n:ℂ)+1):=by
  simp_rw [←Complex.ofReal_pow];rw [intervalIntegral.integral_ofReal,integral_pow];simp

theorem regular {z:ℂ}(h:z.im≠0)(d:ℕ):
    C d z=reg d z+(-z)^d*(Complex.log (z+1)-Complex.log z):=by
  induction d with
  | zero=>simpa [reg] using first h
  | succ d ih=>
    have K (x:ℝ):(x:ℂ)^(d+1)*den z x=(x:ℂ)^d-z*((x:ℂ)^d*den z x):=by
      unfold den;field_simp [nozero h x];ring
    have A:Continuous (fun x:ℝ↦(x:ℂ)^d):=by fun_prop
    have B:Continuous (fun x:ℝ↦z*((x:ℂ)^d*den z x)):=continuous_const.mul (A.mul (dc h))
    unfold C;simp_rw [K];rw [intervalIntegral.integral_sub (a:=(0:ℝ)) (b:=1)
      (f:=fun x:ℝ↦(x:ℂ)^d) (g:=fun x:ℝ↦z*((x:ℂ)^d*den z x)) (A.intervalIntegrable ..) (B.intervalIntegrable ..),intervalIntegral.integral_const_mul,monomial,
      ←C,ih,reg,pow_succ];ring

theorem window {z:ℂ}(h:z.im≠0):
    Tendsto (mass 4 T (den z)) atTop (𝓝 (-(63/2)*2^4*(reg 4 z+(-z)^4*(Complex.log (z+1)-Complex.log z)))) ∧
    Tendsto (mass 7 B (den z)) atTop (𝓝 (-(4455/4)*2^7*(reg 7 z+(-z)^7*(Complex.log (z+1)-Complex.log z)))):=by
  have H:=measures (dc h)
  have FT (x:ℝ):headT (2*x)*den z x=(-(63/2)*2^4)*((x:ℂ)^4*den z x):=by unfold headT;ring
  have FB (x:ℝ):headB (2*x)*den z x=(-(4455/4)*2^7)*((x:ℂ)^7*den z x):=by unfold headB;ring
  simp_rw [FT,FB,intervalIntegral.integral_const_mul] at H;exact (regular h 4) ▸ (regular h 7) ▸ H

#print axioms regular
#print axioms window
end AdS5CFT4.SUSY.StringDispersion
