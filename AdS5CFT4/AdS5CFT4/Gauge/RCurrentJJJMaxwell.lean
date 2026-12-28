import AdS5CFT4.Gauge.RCurrentJJJActualModes
import AdS5CFT4.Protected.BoundaryPhotonMaxwellEq
/-! Verify the genuine five-dimensional Maxwell divergence for
arbitrary four-momentum and transverse polarization used by the
two Witten legs. The previously verified one-axis Schwinger radial
profile is reused, but the arbitrary polarization spatial curl,
radial constraint and density divergence are derived explicitly. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentJJJ
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Protected.BoundaryPhoton

def radialPair(q:ℝ)(p e:Vec)(ν:Fin 4)(z:ℝ)(x:Vec):ℂ:=
  ((AdS5CFT4.Protected.BoundaryPhoton.slope q z/z*e ν:ℝ):ℂ)*phase p x
def spatialPair(q:ℝ)(p e:Vec)(μ ν:Fin 4)(z:ℝ)(x:Vec):ℂ:=
  ((profile q z/z*wedge p e μ ν:ℝ):ℂ)*Complex.I*phase p x

theorem actual_radial_flux_matches(q:ℝ)(p e:Vec)(ν:Fin 4)(z:ℝ)(x:Vec)(X:MatC):
    ((1/z:ℝ):ℂ)•(phase p x•linearCurl
      (transPart p e (profile q z) (AdS5CFT4.Protected.BoundaryPhoton.slope q z) X) 0 ν.succ)=
      radialPair q p e ν z x•X:=by
  change ((1/z:ℝ):ℂ)•(phase p x•((((AdS5CFT4.Protected.BoundaryPhoton.slope q z)*e ν:ℝ):ℂ)•X-0))=_
  simp only [sub_zero,smul_smul,radialPair]
  apply congrArg (fun c:ℂ=>c•X)
  push_cast
  ring
theorem actual_spatial_flux_matches(q:ℝ)(p e:Vec)(μ ν:Fin 4)(z:ℝ)(x:Vec)(X:MatC):
    ((1/z:ℝ):ℂ)•(phase p x•linearCurl
      (transPart p e (profile q z) (AdS5CFT4.Protected.BoundaryPhoton.slope q z) X) μ.succ ν.succ)=
      spatialPair q p e μ ν z x•X:=by
  rw [actual_spatial_linearCurl]
  simp only [smul_smul,spatialPair]
  apply congrArg (fun c:ℂ=>c•X)
  push_cast
  ring

theorem actual_radialPair_jet(q:ℝ)(hq:0<q)(p e:Vec)(ν:Fin 4){z:ℝ}(hz:0<z)(x:Vec):
    HasDerivAt (fun r=>radialPair q p e ν r x)
      ((((acceleration q z/z-AdS5CFT4.Protected.BoundaryPhoton.slope q z/z^2)*e ν:ℝ):ℂ)*phase p x) z:=by
  unfold radialPair
  have H:=((actual_slope_jet hq hz).div (hasDerivAt_id z) hz.ne').mul_const (e ν)
  apply (H.ofReal_comp.mul_const (phase p x)).congr_deriv
  simp only [id_eq]
  push_cast
  field_simp [hz.ne'] <;> ring

theorem actual_spatialPair_jet(q:ℝ)(p e:Vec)(μ ν:Fin 4)(z:ℝ)(x:Vec):
    HasDerivAt (fun t=>spatialPair q p e μ ν z (step x μ t))
      (-((profile q z/z*(p μ*wedge p e μ ν):ℝ):ℂ)*phase p x) 0:=by
  unfold spatialPair
  apply ((actual_phase_jet p x μ).const_mul (((profile q z/z*wedge p e μ ν:ℝ):ℂ)*Complex.I)).congr_deriv
  push_cast
  calc
    _=(Complex.I*Complex.I)*((profile q z:ℂ)/(z:ℂ)*(p μ:ℂ)*(wedge p e μ ν:ℂ)*phase p x):=by ring
    _=_:=by rw [Complex.I_mul_I];ring

theorem spatial_contraction(p e:Vec)(ν:Fin 4):
    ∑μ:Fin 4,p μ*wedge p e μ ν=dot p p*e ν-p ν*dot p e:=by
  unfold dot wedge
  simp [Fin.sum_univ_four]
  ring

theorem actual_transverse_Maxwell(q:ℝ)(hq:0<q)(p e:Vec)(tr:dot p e=0)(norm:dot p p=q^2)
    (ν:Fin 4){z:ℝ}(hz:0<z)(x:Vec):
    deriv (fun r=>radialPair q p e ν r x) z+
      ∑μ:Fin 4,deriv (fun t=>spatialPair q p e μ ν z (step x μ t)) 0=0:=by
  rw [(actual_radialPair_jet q hq p e ν hz x).deriv]
  simp_rw [(actual_spatialPair_jet q p e _ ν z x).deriv]
  have E:acceleration q z=AdS5CFT4.Protected.BoundaryPhoton.slope q z/z+q^2*profile q z:=by
    linarith [actual_Maxwell_radial hq hz]
  have S:(∑μ:Fin 4,-((profile q z/z*(p μ*wedge p e μ ν):ℝ):ℂ)*phase p x)=
      -((profile q z/z*(dot p p*e ν-p ν*dot p e):ℝ):ℂ)*phase p x:=by
    rw [←spatial_contraction]
    simp only [Fin.sum_univ_four]
    push_cast
    ring
  rw [S,E,norm,tr]
  push_cast
  field_simp [show (z:ℂ)≠0 by exact_mod_cast hz.ne']
  ring

theorem actual_radial_constraint(q:ℝ)(p e:Vec)(tr:dot p e=0){z:ℝ}(x:Vec):
    ∑μ:Fin 4,deriv (fun t=> -radialPair q p e μ z (step x μ t)) 0=0:=by
  have D(μ:Fin 4):deriv (fun t=> -radialPair q p e μ z (step x μ t)) 0=
      -((AdS5CFT4.Protected.BoundaryPhoton.slope q z/z*e μ:ℝ):ℂ)*
        ((p μ:ℂ)*Complex.I*phase p x):=by
    let k:ℂ:=((AdS5CFT4.Protected.BoundaryPhoton.slope q z/z*e μ:ℝ):ℂ)
    have Eq:(fun t=> -radialPair q p e μ z (step x μ t))=(fun t=> -k*phase p (step x μ t)):=by
      funext t;unfold radialPair k;ring
    rw [Eq,((actual_phase_jet p x μ).const_mul (-k)).deriv]
  simp_rw [D]
  have E:(∑μ:Fin 4,-((AdS5CFT4.Protected.BoundaryPhoton.slope q z/z*e μ:ℝ):ℂ)*
      ((p μ:ℂ)*Complex.I*phase p x))=
      -((AdS5CFT4.Protected.BoundaryPhoton.slope q z/z*dot p e:ℝ):ℂ)*Complex.I*phase p x:=by
    simp [dot,Fin.sum_univ_four]
    push_cast
    ring
  rw [E,tr]
  simp
#print axioms actual_radial_flux_matches
#print axioms actual_spatial_flux_matches
#print axioms actual_transverse_Maxwell
#print axioms actual_radial_constraint
end AdS5CFT4.Gauge.RCurrentJJJ
