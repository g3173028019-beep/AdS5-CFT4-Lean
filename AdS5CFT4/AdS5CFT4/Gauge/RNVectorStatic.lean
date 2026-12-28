import AdS5CFT4.Gauge.RNVectorRows

/-! # Exact zero-frequency coupled vector solution on the charged D3 brane
This is the limit of the nonzero-frequency momentum constraint, not the
spurious static solution A=constant with an independently adjusted momentum.
Solving the genuine mass-potential equation produces a horizon suppression
sT/(ε+P) and a nonzero canonical boundary current from unit potential. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVector
open AdS5CFT4.Moduli Black Charge Filter
open scoped Topology
def screen (m a:ℝ):=a^2/(2*m)
def zeroGauge (m a r:ℝ):=1-screen m a/r^2
def zeroMetric (L m a r:ℝ):=a*L^2/(2*r^4)-a*L^2*screen m a/(3*r^6)
def staticFlux (L m a r:ℝ):=2*screen m a*(1/L^2-m/r^4+a^2/(3*r^6))
private theorem ipow (c:ℝ) (k:ℕ) {r:ℝ} (p:0<r):
    HasDerivAt (fun t:ℝ=>c/t^k) (-(k:ℝ)*c/r^(k+1)) r:=by
  apply ((hasDerivAt_const r c).fun_div ((hasDerivAt_id' r).pow k) (pow_ne_zero k p.ne')).congr_deriv
  cases k with
  | zero=>norm_num
  | succ k=>simp only [Pi.pow_apply,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.cast_succ];field_simp [p.ne'];ring

theorem zero_jets {r:ℝ} (p:0<r) (L m a:ℝ):
    HasDerivAt (zeroGauge m a) (2*screen m a/r^3) r ∧
    HasDerivAt (zeroMetric L m a) (-2*a*L^2*zeroGauge m a r/r^5) r:=by
  constructor
  · apply ((hasDerivAt_const r (1:ℝ)).sub (ipow (screen m a) 2 p)).congr_deriv;ring
  · have d:=(ipow (a*L^2/2) 4 p).sub (ipow (a*L^2*screen m a/3) 6 p)
    convert d using 1
    · funext t;simp only [zeroMetric,Pi.sub_apply,Pi.add_apply];ring
    · unfold zeroGauge;field_simp [p.ne'];ring
theorem zero_equation {r m:ℝ} (p:0<r) (pm:0<m) (L a:ℝ):
    r*blackF L m a r*deriv (zeroGauge m a) r=staticFlux L m a r ∧
    HasDerivAt (staticFlux L m a) (4*a^2/r^5*zeroGauge m a r) r:=by
  constructor
  · rw [(zero_jets p L m a).1.deriv];unfold staticFlux blackF;field_simp [p.ne'] <;>ring
  · have d:=(((hasDerivAt_const r (1/L^2)).sub (ipow m 4 p)).add (ipow (a^2/3) 6 p)).const_mul (2*screen m a)
    convert d using 1
    · funext t;simp only [staticFlux,Pi.sub_apply,Pi.add_apply];ring
    · unfold zeroGauge screen;field_simp [p.ne',pm.ne'];ring

theorem zero_uv (L m a:ℝ):
    Tendsto (zeroGauge m a) atTop (𝓝 1) ∧ Tendsto (zeroMetric L m a) atTop (𝓝 0) ∧
    Tendsto (staticFlux L m a) atTop (𝓝 (2*screen m a/L^2)):=by
  have q (c:ℝ) (n:ℕ) (hn:0<n):Tendsto (fun t:ℝ=>c/t^n) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop hn.ne')
  refine ⟨?_,?_,?_⟩
  · change Tendsto (fun r:ℝ=>1-screen m a/r^2) _ _;simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (q (screen m a) 2 (by decide))
  · have d:=(q (a*L^2/2) 4 (by decide)).sub (q (a*L^2*screen m a/3) 6 (by decide))
    simp only [sub_zero] at d;apply d.congr;intro t;unfold zeroMetric;ring
  · have d:=(((tendsto_const_nhds (x:=1/L^2)).sub (q m 4 (by decide))).add (q (a^2/3) 6 (by decide))).const_mul (2*screen m a)
    simp only [sub_zero,add_zero] at d;convert d using 1
    · funext t;simp only [staticFlux,Pi.sub_apply,Pi.add_apply];ring
    · congr 1;ring

theorem thermo_factor {L H G:ℝ} (hL:0<L) (hH:0<H) (hG:0<G) (a:ℝ):
    zeroGauge (horizonM L H a) a H =
      Tcharged L H a*horizonEntropy L H G/(energyR L G H a+pressR L G H a) ∧
    L^2/(16*Real.pi*G)*((2*screen (horizonM L H a) a)/L^3)=
      rhoR L G a^2/(energyR L G H a+pressR L G H a):=by
  rw [horizon_entropy_exact hL hH]
  have m:0<horizonM L H a:=by unfold horizonM;positivity
  have w:energyR L G H a+pressR L G H a = horizonM L H a/(4*Real.pi*G*L^3):=by
    unfold energyR pressR;ring
  rw [w];unfold zeroGauge screen Tcharged rhoR
  constructor
  · field_simp [hL.ne',hH.ne',hG.ne',m.ne',Real.pi_ne_zero];unfold horizonM;field_simp [hL.ne',hH.ne'];ring
  · field_simp [hL.ne',hG.ne',m.ne',Real.pi_ne_zero];ring
#print axioms zero_equation
#print axioms thermo_factor
end AdS5CFT4.Gauge.RNVector
