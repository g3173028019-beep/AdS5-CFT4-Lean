import AdS5CFT4.Protected.BoundaryPhotonMetric

/-! The literal source-polarized Maxwell density divergence
for the true Euclidean Fourier mode. With actual curl in the
Poincaré metric, the only nonzero radial/spatial flux slots are
02 and 12 up to antisymmetry. Their genuine derivatives cancel
by the independently checked Schwinger Bessel equation. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryPhoton
open Real Complex Matrix Finset
open scoped BigOperators

def tensorFlux(L q:ℝ)(p:Y)(m n:Ix):ℂ:=
    (densityMetric L (p 0)*metricInv L (p 0) m m*metricInv L (p 0) n n:ℝ)*field q p m n
lemma metric_flux_factor(L z:ℝ)(hL:0<L)(hz:0<z)(m n:Ix):
    densityMetric L z*metricInv L z m m*metricInv L z n n=L/z:=by
  rw [actual_densityMetric L z hL hz];simp [metricInv];field_simp [hL.ne',hz.ne'] <;> ring
lemma actual_flux_read(L q:ℝ)(hL:0<L)(hq:0<q)(p:Y)(hz:0<p 0)(m n:Ix):
    tensorFlux L q p m n=((L/p 0:ℝ):ℂ)*((if n=2 then partialProfile q p m else 0)-(if m=2 then partialProfile q p n else 0)):=by
  rw [tensorFlux,metric_flux_factor L (p 0) hL hz m n,actual_curl q hq p hz m n]

def radialFlux(L q z x:ℝ):ℂ:=((L/z*slope q z:ℝ):ℂ)*phase q x
def spatialFlux(L q z x:ℝ):ℂ:=((L/z*profile q z:ℝ):ℂ)*(q:ℂ)*Complex.I*phase q x
lemma radialFlux_read(L q:ℝ)(hL:0<L)(hq:0<q)(p:Y)(hz:0<p 0):tensorFlux L q p 0 2=radialFlux L q (p 0) (p 1):=by
  rw [actual_flux_read L q hL hq p hz];simp [partialProfile,radialFlux];push_cast;ring
lemma spatialFlux_read(L q:ℝ)(hL:0<L)(hq:0<q)(p:Y)(hz:0<p 0):tensorFlux L q p 1 2=spatialFlux L q (p 0) (p 1):=by
  rw [actual_flux_read L q hL hq p hz];simp [partialProfile,spatialFlux];push_cast;ring
lemma radialFlux_z(L q z x:ℝ)(hq:0<q)(hz:0<z):
    HasDerivAt (fun s=>radialFlux L q s x) (((L*(acceleration q z/z-slope q z/z^2):ℝ):ℂ)*phase q x) z:=by
  have A:HasDerivAt (fun s:ℝ=>L/s) (-L/z^2) z:=by
    convert (hasDerivAt_const z L).fun_div (hasDerivAt_id z) hz.ne' using 1 <;>simp
  convert ((A.mul (actual_slope_jet hq hz)).ofReal_comp.mul_const (phase q x)) using 1
  · rfl
  · push_cast;ring
lemma spatialFlux_x(L q z x:ℝ):
    HasDerivAt (spatialFlux L q z) (((-L/z*q^2*profile q z:ℝ):ℂ)*phase q x) x:=by
  convert (phase_jet q x).const_mul (((L/z*profile q z:ℝ):ℂ)*(q:ℂ)*Complex.I) using 1
  · rfl
  · simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_pow]
    ring_nf
    simp [Complex.I_sq]

theorem actual_transverse_Maxwell_divergence(L q z x:ℝ)(hq:0<q)(hz:0<z):
    deriv (fun s=>radialFlux L q s x) z+deriv (spatialFlux L q z) x=0:=by
  rw [(radialFlux_z L q z x hq hz).deriv,(spatialFlux_x L q z x).deriv]
  have E:acceleration q z=slope q z/z+q^2*profile q z:=by linarith [actual_Maxwell_radial hq hz]
  rw [E]
  have R:L*((slope q z/z+q^2*profile q z)/z-slope q z/z^2)=L/z*q^2*profile q z:=by field_simp [hz.ne'];ring
  rw [R];push_cast;ring
#print axioms actual_flux_read
#print axioms actual_transverse_Maxwell_divergence
end AdS5CFT4.Protected.BoundaryPhoton
