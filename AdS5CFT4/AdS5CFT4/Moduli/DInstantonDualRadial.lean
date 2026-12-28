import AdS5CFT4.Moduli.DInstantonDualExterior
/-! The inner normal flux of the newly derived volume-action divergence
through a constant transverse radius is exactly the original
Localization cutoff density H⁻¹z⁻³∂zH. This is proved by the actual
Fréchet derivative along the chart path; neither boundary value nor a
smeared angular response is substituted. The z⁵ factor is the area
scaling of the five-dimensional Euclidean linking sphere. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.DualInstanton
open Real Filter Set Finset
open scoped BigOperators
open AdS5CFT4.Localization.DInstantonCoordinates AdS5CFT4.Localization.DInstantonLaplacian
open AdS5CFT4.Localization.DInstantonBPS

def radialPoint(x:Fin 4→ℝ)(ω:Fin 6→ℝ)(z:ℝ):X:=Sum.elim x (fun i=>z*ω i)
def radialDirection(ω:Fin 6→ℝ):X:=Sum.elim (fun _=>0) ω

theorem radial_s(x:Fin 4→ℝ)(ω:Fin 6→ℝ)(hn:∑i,(ω i)^2=1)(z:ℝ):s (radialPoint x ω z)=z^2:=by
  simp only [s,form,w,radialPoint,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,zero_mul,one_mul,Finset.sum_const_zero,
    zero_add,mul_pow,←Finset.mul_sum,hn,mul_one]

theorem partial_from_fderiv {u:X→ℝ}{x:X}(h:DifferentiableAt ℝ u x)(i:I):
    derivative i u x=fderiv ℝ u x (Pi.single i 1):=by
  exact (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (true_line_jet x i) (line0 x i).symm).deriv

theorem radial_path_jet(x:Fin 4→ℝ)(ω:Fin 6→ℝ)(z:ℝ):HasDerivAt (radialPoint x ω) (radialDirection ω) z:=by
  have eq:radialPoint x ω=fun z=>radialPoint x ω 0+z•radialDirection ω:=by
    funext z i
    cases i <;>simp [radialPoint,radialDirection,Pi.add_apply,Pi.smul_apply]
  rw [eq]
  simpa using (((hasDerivAt_id z).smul_const (radialDirection ω)).const_add (radialPoint x ω 0))

theorem genuine_radial_derivative {u:X→ℝ}(x:Fin 4→ℝ)(ω:Fin 6→ℝ)(z:ℝ)
    (h:DifferentiableAt ℝ u (radialPoint x ω z)):
    deriv (fun t=>u (radialPoint x ω t)) z=∑i:Fin 6,ω i*derivative (Sum.inr i) u (radialPoint x ω z):=by
  have e:radialDirection ω=∑i:I,(radialDirection ω i)•Pi.single i 1:=by
    ext j
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul]
  change deriv (u ∘ radialPoint x ω) z=_
  rw [(h.hasFDerivAt.comp_hasDerivAt z (radial_path_jet x ω z)).deriv,e,map_sum]
  simp_rw [ContinuousLinearMap.map_smul,smul_eq_mul,←partial_from_fderiv h]
  simp [Fintype.sum_sum_type,radialDirection]

def innerRadialFlux(a:X)(g c:ℝ)(x:Fin 4→ℝ)(ω:Fin 6→ℝ)(z:ℝ):ℝ:=
  -z^5*∑i,ω i*boundaryCurrent a g c (Sum.inr i) (radialPoint x ω z)

theorem actual_inner_radial_flux {a:X}{g c z:ℝ}(x:Fin 4→ℝ)(ω:Fin 6→ℝ)(hn:∑i,(ω i)^2=1)
    (zp:0<z)(G:0<g)(C:0≤c)(Q:q a (radialPoint x ω z)≠0):
    innerRadialFlux a g c x ω z=
      deriv (fun t=>field a g c (radialPoint x ω t)) z/(z^3*field a g c (radialPoint x ω z)):=by
  let y:=radialPoint x ω z
  have S:s y=z^2:=radial_s x ω hn z
  have sp:s y≠0:=by rw [S];positivity
  have hp:0<field a g c y:=AdS5CFT4.Localization.DInstantonBPS.positive G C
  have diff:DifferentiableAt ℝ (field a g c) y:=(field_C2 Q).differentiableAt (by norm_num)
  rw [genuine_radial_derivative x ω z diff]
  unfold innerRadialFlux
  change -z^5*∑i,ω i*boundaryCurrent a g c (Sum.inr i) y=
      (∑i,ω i*derivative (Sum.inr i) (field a g c) y)/(z^3*field a g c y)
  simp_rw [boundaryCurrent,dualCurrent,current_formula sp,S]
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [zp.ne',hp.ne']
  <;>ring
#print axioms genuine_radial_derivative
#print axioms actual_inner_radial_flux
end AdS5CFT4.Moduli.IIB.DualInstanton
