import AdS5CFT4.Gauge.SO5UpliftNewton
/-! Original ten-dimensional minimally coupled scalar (linear τ
fluctuation about constant τ and vanishing three-form) on the exact
SO(5) nonround metric. The external separation □₅ψ=m²ψ and the
round S4 angular eigenvalue −ℓ(ℓ+3) are the chosen physical harmonic
conditions. The radial derivative comes directly from actual
sqrt(|g|) g^θθ ∂θ; the measure is the physical EH density.
No spin-two mixing or complete spectrum is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO5Uplift
open Real Set Filter
open scoped Topology
def volDensity(a t:ℝ):ℝ:=exp (5*LA a t+LB a t+4*LC a t)
def radialDensity(a t:ℝ):ℝ:=volDensity a t/E (LB a t)
theorem actual_density_ratios {a t:ℝ}(ha:0<a)(hn:3*a^6=1)(ht:t∈Ioo 0 π):
    volDensity a t/E (LA a t)=sin t^4 ∧
    radialDensity a t=3*a^2*sin t^4 ∧
    E (LA a t)/E (LC a t)=a*Delta a t/sin t^2:=by
  have E0:volDensity a t/E (LA a t)=EHweight a t:=by
    unfold volDensity E EHweight;rw [←exp_sub];congr 1 <;> ring
  rw [exact_EH_weight ha hn ht] at E0
  refine ⟨E0,?_,?_⟩
  · unfold radialDensity
    calc
      _= (volDensity a t/E (LA a t))*(E (LA a t)/E (LB a t)):=by
        field_simp [(Epos _).ne'] <;> ring
      _= _:=by
        rw [E0,external_scale ha,radial_scale ha]
        field_simp [ha.ne',(sqrt_pos.2 (Delta_pos ha t)).ne'] <;> ring
  · rw [external_scale ha,sphere_scale ha ht]
    field_simp [ha.ne',(sqrt_pos.2 (Delta_pos ha t)).ne',(sine_pos ht).ne']
    rw [sq_sqrt (Delta_pos ha t).le]
    <;>ring

def rawTenScalar(a m l:ℝ)(R R':ℝ→ℝ)(t:ℝ):ℝ:=
    m*R t/E (LA a t)+deriv (fun u=>radialDensity a u*R' u) t/volDensity a t-
    l*(l+3)*R t/E (LC a t)
def weightedMode(a m l P P' P'' t:ℝ):ℝ:=
    m*P+3*a^2*(P''+4*cos t/sin t*P')-a*Delta a t/sin t^2*l*(l+3)*P
theorem actual_radial_density_deriv {a t:ℝ}(ha:0<a)(hn:3*a^6=1)(ht:t∈Ioo 0 π)
    (Rp:ℝ→ℝ)(Pdd:ℝ)(h:HasDerivAt Rp Pdd t):
    deriv (fun u=>radialDensity a u*Rp u) t=
      3*a^2*(sin t^4*Pdd+4*sin t^3*cos t*Rp t):=by
  have e:(fun u=>radialDensity a u*Rp u)=ᶠ[𝓝 t]
      (fun u=>3*a^2*sin u^4*Rp u):=by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    rw [(actual_density_ratios ha hn hu).2.1]
  rw [e.deriv_eq]
  have d:=(((hasDerivAt_sin t).pow 4).const_mul (3*a^2)).mul h
  change deriv ((fun y=>3*a^2*(sin ^ 4) y)*Rp) t=_
  rw [d.deriv]
  simp only [Pi.pow_apply]
  norm_num <;>ring
theorem actual_original_scalar {a t:ℝ}(ha:0<a)(hn:3*a^6=1)(ht:t∈Ioo 0 π)
    (m l:ℝ)(R Rp:ℝ→ℝ)(Pdd:ℝ)(h:HasDerivAt Rp Pdd t)
    (j:HasDerivAt R (Rp t) t):
    E (LA a t)*rawTenScalar a m l R Rp t=weightedMode a m l (R t) (Rp t) Pdd t:=by
  obtain ⟨u,v,w⟩:=actual_density_ratios ha hn ht
  have vol:0<volDensity a t:=exp_pos _
  have z:sin t≠0:=(sine_pos ht).ne'
  have e:E (LA a t)≠0:=(Epos _).ne'
  have f:E (LC a t)≠0:=(Epos _).ne'
  have q:E (LA a t)/volDensity a t=(sin t^4)⁻¹:=by rw [←u,inv_div]
  unfold rawTenScalar weightedMode
  rw [actual_radial_density_deriv ha hn ht Rp Pdd h]
  calc
    _=m*R t+(E (LA a t)/volDensity a t)*
      (3*a^2*(sin t^4*Pdd+4*sin t^3*cos t*Rp t))-
      E (LA a t)/E (LC a t)*(l*(l+3)*R t):=by field_simp [e,f,vol.ne'] <;> ring
    _= _:=by rw [q,w];field_simp [z] <;> ring
def roundMode(l P P' P'' t:ℝ):ℝ:=P''+4*cos t/sin t*P'-l*(l+3)/sin t^2*P
def splitMass(a k l:ℝ):ℝ:=3*a^2*k*(k+4)-2*a^2*l*(l+3)
theorem angular_split {a t:ℝ}(ha:0<a)(ht:t∈Ioo 0 π)(m l P P' P'' :ℝ):
    weightedMode a m l P P' P'' t=(m+2*a^2*l*(l+3))*P+3*a^2*roundMode l P P' P'' t:=by
  unfold weightedMode roundMode Delta
  field_simp [(sine_pos ht).ne']
  rw [show cos t^2=1-sin t^2 by linarith [sin_sq_add_cos_sq t]]
  ring
theorem split_harmonic {a t:ℝ}(ha:0<a)(hn:3*a^6=1)(ht:t∈Ioo 0 π)
    (k l:ℝ)(R Rp:ℝ→ℝ)(Pdd:ℝ)(h:HasDerivAt Rp Pdd t)
    (j:HasDerivAt R (Rp t) t)
    (round:roundMode l (R t) (Rp t) Pdd t= -k*(k+4)*R t):
    rawTenScalar a (splitMass a k l) l R Rp t=0:=by
  have E:=actual_original_scalar ha hn ht (splitMass a k l) l R Rp Pdd h j
  rw [angular_split ha ht,round] at E
  unfold splitMass at E
  have Z:(splitMass a k l+2*a^2*l*(l+3))*R t+3*a^2*(-k*(k+4)*R t)=0:=by unfold splitMass <;> ring
  unfold splitMass at Z
  rw [Z] at E
  exact (mul_eq_zero.mp E).resolve_left (Epos _).ne'
#print axioms actual_density_ratios
#print axioms actual_original_scalar
#print axioms split_harmonic
end AdS5CFT4.Gauge.SO5Uplift
