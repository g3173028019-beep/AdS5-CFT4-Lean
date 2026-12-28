import AdS5CFT4.Moduli.D3DilatonMatching
import AdS5CFT4.Moduli.EqualRHopfHarmonic

/-! Higher angular modes of the actual full asymptotically flat D3
minimally coupled scalar. The previous coincident s-wave derivation uses
the same literal ten-dimensional metric and flux normalization; the
angular contribution here uses the independently verified actual
round S5 geodesic Hessian trace. This is not the pure AdS correlator
with its different boundary condition. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Partial
open Real Complex Matrix Filter
open scoped Topology
open AdS5CFT4.Moduli.EqualR.HopfWave
open AdS5CFT4.Protected ShapeTensor S5Spectral
open MvPolynomial

theorem angular_kinetic_weight {H r:ℝ}(hp:0<H)(rp:0<r)(i:Fin 10)(hi:5 ≤ i.val):
    volumeRadial H r*(diagEntry H r i)⁻¹=r^3:=by
  rw [(metric_density hp rp).2]
  have E:i≠0:=by intro e;subst i;norm_num at hi
  rw [diagEntry,if_neg E,if_neg (by omega : ¬i.val < 4)]
  have E':i.val≠4:=by omega
  rw [if_neg E']
  field_simp [(Real.sqrt_pos.2 hp).ne',rp.ne']
  <;>ring

def angularEigen(ℓ:ℕ):ℂ:=(ℓ:ℂ)*((ℓ:ℂ)+4)
def physicalResidual(ℓ:ℕ)(L ω:ℝ)(f:ℝ→ℂ)(r:ℝ):ℂ:=
    residual L ω f r-angularEigen ℓ*(r:ℂ)^3*f r
def rhoPartial(ℓ:ℕ)(a x:ℝ)(u du ddu:ℂ):ℂ:=
    rhoRes a x u du ddu-angularEigen ℓ*u

/-- Actual product separation in any round tangent frame: the angular
density r³ obtained by the metric above multiplies the genuine
geodesic Laplacian on the unit S5. The radial/time divergence is already
the original ten-dimensional metric density, not an assumed flat wave. -/
theorem geometric_angular_separation (p:EqualR.HopfWave.P)(x:EqualR.V)
    (F:ShapeTensor.Frame x)(ℓ:ℕ)(hom:p.IsHomogeneous ℓ)(harm:KK.Polarization.lap p=0)
    (L ω r:ℝ)(f:ℝ→ℂ):
    residual L ω f r*S5Spectral.evalReal p x+(r:ℂ)^3*f r*sphereRough p x F=
      physicalResidual ℓ L ω f r*S5Spectral.evalReal p x:=by
  rw [geometric_Lap_all p x F ℓ hom,harm]
  simp [physicalResidual,angularEigen,S5Spectral.evalReal]
  ring

theorem dimensionless_partial_wave {f df:ℝ→ℂ}{r ω:ℝ}(rp:0<r)(wp:0<ω)
    (ℓ:ℕ)(L:ℝ)(fd:∀x,HasDerivAt f (df x) x)(dd:ℂ)(fdd:HasDerivAt df dd (ω*r)):
    physicalResidual ℓ L ω (fun R=>f (ω*R)) r=
      (r:ℂ)^3*rhoPartial ℓ (ω*L) (ω*r) (f (ω*r)) (df (ω*r)) dd:=by
  rw [physicalResidual,rho_wave rp wp L fd dd fdd,rhoPartial]
  ring

theorem exact_Kelvin_partial (ℓ:ℕ){a x:ℝ}(ap:0<a)(xp:0<x)(u v w:ℂ):
    rhoPartial ℓ a x (amp a x*u) (kSlope a x u v) (kCurv a x u v w)=
      amp a x*rhoPartial ℓ a (invRad a x) u v w:=by
  rw [rhoPartial,inversion_residual ap xp,rhoPartial]
  ring

/-- The exact self-dual matching identity retains the angular
centrifugal term through the physical outer solution, not through any
new arbitrary phase in the Kelvin inversion. -/
theorem self_measure_partial (ℓ:ℕ){a:ℝ}(ap:0<a)(f fp:ℂ):
    let G:=(a:ℂ)^(ℓ+4)*f
    let aGp:=((ℓ:ℂ)+4)*G+(a:ℂ)^(ℓ+5)*fp
    (a:ℂ)^(2*ℓ+4)*connection a f fp=(2*G*aGp-(2*(ℓ:ℂ)+4)*G^2)/(2*I):=by
  have nz:(a:ℂ)≠0:=by exact_mod_cast ap.ne'
  have E:=self_measure ap f fp
  dsimp at E ⊢
  have Z: (a:ℂ)^(2*ℓ+4)=(a:ℂ)^(2*ℓ)*(a:ℂ)^4:=by rw [pow_add]
  rw [Z,mul_assoc,E]
  simp only [pow_add,pow_mul]
  ring

theorem partial_connection_limit (ℓ:ℕ){f fp:ℝ→ℂ}{C:ℂ}
    (g:Tendsto (fun a:ℝ=>(a:ℂ)^(ℓ+4)*f a) (𝓝[>]0) (𝓝 C))
    (s:Tendsto (fun a:ℝ=>((ℓ:ℂ)+4)*((a:ℂ)^(ℓ+4)*f a)+(a:ℂ)^(ℓ+5)*fp a) (𝓝[>]0) (𝓝 0)):
    Tendsto (fun a:ℝ=>(a:ℂ)^(2*ℓ+4)*connection a (f a) (fp a)) (𝓝[>]0)
      (𝓝 (I*((ℓ:ℂ)+2)*C^2)):=by
  have L:=(((g.const_mul 2).mul s).sub ((g.pow 2).const_mul (2*(ℓ:ℂ)+4))).div_const (2*I)
  have E:(2*C*0-(2*(ℓ:ℂ)+4)*C^2)/(2*I)=I*((ℓ:ℂ)+2)*C^2:=by
    field_simp
    linear_combination -(2*(ℓ:ℂ)+4)*C^2*Complex.I_sq
  rw [E] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with a ha
  exact (self_measure_partial ℓ ha (f a) (fp a)).symm

theorem partial_probability_limit (ℓ:ℕ){f fp:ℝ→ℂ}{C:ℂ}(nz:C≠0)
    (g:Tendsto (fun a:ℝ=>(a:ℂ)^(ℓ+4)*f a) (𝓝[>]0) (𝓝 C))
    (s:Tendsto (fun a:ℝ=>((ℓ:ℂ)+4)*((a:ℂ)^(ℓ+4)*f a)+(a:ℂ)^(ℓ+5)*fp a) (𝓝[>]0) (𝓝 0)):
    Tendsto (fun a:ℝ=>absorption a (f a) (fp a)/a^(4*ℓ+8)) (𝓝[>]0)
      (𝓝 (1/(((ℓ:ℝ)+2)^2*‖C‖^4))) :=by
  have L:=partial_connection_limit ℓ g s
  have ne:‖I*((ℓ:ℂ)+2)*C^2‖^2≠0:=by
    have h:(ℓ:ℂ)+2≠0:=by exact_mod_cast (by positivity:0<(ℓ:ℝ)+2).ne'
    simp [h,nz]
  have M:‖I*((ℓ:ℂ)+2)*C^2‖^2=((ℓ:ℝ)+2)^2*‖C‖^4:=by
    have E:((ℓ:ℂ)+2)=(((ℓ:ℝ)+2:ℝ):ℂ):=by push_cast;rfl
    rw [norm_mul,norm_mul,norm_I,one_mul,norm_pow,E,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (show 0<(ℓ:ℝ)+2 by positivity)]
    ring
  have L':=(L.norm.pow 2).inv₀ ne
  rw [M,←one_div] at L'
  apply L'.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ))] with a ha
  have ap:0<a:=ha
  simp [absorption,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ap,div_eq_mul_inv,
    show 4*ℓ+8=2*(2*ℓ+4) by omega,pow_mul]
  ring

#print axioms geometric_angular_separation
#print axioms exact_Kelvin_partial
#print axioms partial_probability_limit
end AdS5CFT4.Moduli.Absorb.Partial
