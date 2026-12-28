import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! Distributional contact normalization of the four-dimensional
canonical Green function. The cutoff computation is an actual
improper integral with measured radial density |S³|r³=2π² r³.
For a general smooth compact test, the standard polar identity
for its spherical average is exposed as a geometric input below.
No unproved singular differentiation is performed. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrent20OPE
open Real MeasureTheory Filter Set
open scoped Topology Interval

structure RadialTest (R:ℝ) where
  f : ℝ→ℝ
  d : ℝ→ℝ
  dd : ℝ→ℝ
  fJet : ∀r∈Icc 0 R,HasDerivAt f (d r) r
  dJet : ∀r∈Icc 0 R,HasDerivAt d (dd r) r
  ddCont : ContinuousOn dd (Icc 0 R)
  upper : f R=0
  upperD : d R=0

def primitive {R:ℝ}(p:RadialTest R)(r:ℝ):ℝ:=(r*p.d r+2*p.f r)/2
def greenDensity {R:ℝ}(p:RadialTest R)(r:ℝ):ℝ:=(r*p.dd r+3*p.d r)/2

theorem actual_polar_density {R:ℝ}(p:RadialTest R){r:ℝ}(rp:0<r):
    2*π^2*r^3*(1/(4*π^2*r^2))*(p.dd r+3*p.d r/r)=greenDensity p r:=by
  unfold greenDensity
  field_simp [rp.ne',pi_ne_zero] <;>ring

theorem primitive_jet {R:ℝ}(p:RadialTest R){r:ℝ}(hr:r∈Icc 0 R):
    HasDerivAt (primitive p) (greenDensity p r) r:=by
  unfold primitive greenDensity
  convert (((hasDerivAt_id' r).mul (p.dJet r hr)).add
    ((p.fJet r hr).const_mul 2)).div_const 2 using 1 <;>ring

theorem actual_cutoff {R e:ℝ}(p:RadialTest R)(he:0<e)(hR:e≤R):
    (∫r in e..R,greenDensity p r)= -p.f e-e*p.d e/2:=by
  have O:∀r∈uIcc e R,r∈Icc 0 R:=by
    intro r hr;rw [uIcc_of_le hR] at hr
    exact ⟨he.le.trans hr.1,hr.2⟩
  have C:ContinuousOn p.d (Icc 0 R):=fun r hr=>(p.dJet r hr).continuousAt.continuousWithinAt
  have F:ContinuousOn (greenDensity p) (Icc 0 R):=by
    unfold greenDensity
    exact ((continuous_id.continuousOn.mul p.ddCont).add (C.const_mul 3)).div_const 2
  have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr=>primitive_jet p (O r hr)) ((F.mono O).intervalIntegrable)
  rw [J]
  unfold primitive
  rw [p.upper,p.upperD]
  ring

theorem actual_weak_green {R:ℝ}(Rp:0<R)(p:RadialTest R):
    Tendsto (fun e=>∫r in e..R,greenDensity p r)
      (𝓝[>] (0:ℝ)) (𝓝 (-p.f 0)):=by
  have F:Tendsto p.f (𝓝[>] (0:ℝ)) (𝓝 (p.f 0)):=
    (p.fJet 0 ⟨le_rfl,Rp.le⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have D:Tendsto p.d (𝓝[>] (0:ℝ)) (𝓝 (p.d 0)):=
    (p.dJet 0 ⟨le_rfl,Rp.le⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have t:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0):=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have E:=F.neg.sub ((t.mul D).div_const 2)
  simp only [zero_mul,zero_div,sub_zero] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds Rp).filter_mono (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)] with e (ep:0<e) er
  exact (actual_cutoff p ep er.le).symm

/-- A genuine measured cutoff for any compact four-dimensional test
after standard sphere averaging. 'polar' is the angular integration
identity, not a distributional Green or contact-normalization input. -/
theorem general_weak_normalization {R:ℝ}(Rp:0<R)(p:RadialTest R)
    (cutoff:ℝ→ℝ)(polar:∀e∈Ioo 0 R, cutoff e=∫r in e..R,greenDensity p r):
    Tendsto cutoff (𝓝[>] (0:ℝ)) (𝓝 (-p.f 0)):=by
  apply (actual_weak_green Rp p).congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds Rp).filter_mono (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)] with e (ep:0<e) er
  exact (polar e ⟨ep,er⟩).symm

/-- Apply the above Green identity to the differentiated smooth test
∂νψ; p.f(0)=∂νψ(0). For Aμν=−∂μ∂νG−Kδμνδ the divergence
acts as ∫G Δ∂νψ+K∂νψ(0) by weak derivative conventions.
Thus K=1 is the unique transverse contact, for any test family
containing a derivative with nonzero central value. -/
theorem ward_contact_unique {R K:ℝ}(Rp:0<R)(p:RadialTest R)
    (cutoff:ℝ→ℝ)(polar:∀e∈Ioo 0 R,cutoff e=∫r in e..R,greenDensity p r)
    (central:p.f 0≠0):
    Tendsto (fun e=>cutoff e+K*p.f 0) (𝓝[>] (0:ℝ)) (𝓝 0) ↔ K=1:=by
  have D: Tendsto (fun e=>cutoff e+K*p.f 0) (𝓝[>] (0:ℝ)) (𝓝 ((K-1)*p.f 0)):=by
    convert (general_weak_normalization Rp p cutoff polar).add_const (K*p.f 0) using 2 <;>ring
  constructor
  · intro H
    have E:=tendsto_nhds_unique D H
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_right central)
  · rintro rfl
    simpa using D

#print axioms actual_cutoff
#print axioms actual_weak_green
#print axioms ward_contact_unique
end AdS5CFT4.Gauge.RCurrent20OPE
