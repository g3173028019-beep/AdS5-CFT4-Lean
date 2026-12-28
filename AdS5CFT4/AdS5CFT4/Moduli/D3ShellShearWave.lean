import AdS5CFT4.Moduli.D3ShellShearEinstein
import AdS5CFT4.Moduli.D3UniformShellPhysicalModes
/-! Selected actual time-harmonic shear. Its genuine time and radial
jets match the already verified uniform-shell scalar radial operator,
not an identification of unrelated spectral formulas. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell.Shear
open Real Filter Set
open scoped Topology

def harmonicMode(u:ℝ→ℝ)(ω:ℝ):Field:=fun t r=>u r*cos (ω*t)
def shellA(Q R:ℝ)(r:ℝ):ℝ:=log (radialWarp Q R r)/4

theorem harmonic_time(u:ℝ→ℝ)(ω t r:ℝ):
    ft (harmonicMode u ω) t r= -u r*ω*sin (ω*t):=by
  have J:=(((hasDerivAt_id' t).const_mul ω).cos).const_mul (u r)
  unfold ft harmonicMode
  rw [J.deriv]
  ring

theorem harmonic_time2(u:ℝ→ℝ)(ω t r:ℝ):
    ftt (harmonicMode u ω) t r= -ω^2*u r*cos (ω*t):=by
  unfold ftt
  simp_rw [harmonic_time]
  have J:=(((hasDerivAt_id' t).const_mul ω).sin).const_mul (-u r*ω)
  rw [J.deriv]
  ring

theorem harmonic_radial(u:ℝ→ℝ)(ω t r:ℝ)(hu:DifferentiableAt ℝ u r):
    fr (harmonicMode u ω) t r=deriv u r*cos (ω*t):=
  (hu.hasDerivAt.mul_const _).deriv

theorem harmonic_radial2(u:ℝ→ℝ)(ω t r:ℝ)(hu:∀ᶠ s in 𝓝 r,DifferentiableAt ℝ u s)
    (huu:DifferentiableAt ℝ (deriv u) r):
    frr (harmonicMode u ω) t r=deriv (deriv u) r*cos (ω*t):=by
  unfold frr
  have E:(fr (harmonicMode u ω) t)=ᶠ[𝓝 r]fun s=>deriv u s*cos (ω*t):=by
    filter_upwards [hu] with s hs
    exact harmonic_radial u ω t s hs
  rw [E.deriv_eq,(huu.hasDerivAt.mul_const _).deriv]

theorem actual_shear_scalar_endpoint {Q R r:ℝ}(qp:0<Q)(Rp:0<R)(rp:0<r)
    (u:ℝ→ℝ)(ω t:ℝ)(hu:∀ᶠ s in 𝓝 r,DifferentiableAt ℝ u s)
    (huu:DifferentiableAt ℝ (deriv u) r):
    traceFreeOp (shellA Q R) (harmonicMode u ω) t r=
      exp (-2*shellA Q R r)*cos (ω*t)/(r^5)*divergenceOp 0 Q R (ω^2) u r:=by
  have Hp:=radialWarp_pos qp Rp r
  have E:exp (2*shellA Q R r)=sqrt (radialWarp Q R r):=by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos Hp]
    unfold shellA;congr 1;ring
  have M:exp (-2*shellA Q R r)=1/sqrt (radialWarp Q R r):=by
    rw [show -2*shellA Q R r= -(2*shellA Q R r) by ring,Real.exp_neg,E,one_div]
  have J:HasDerivAt (fun x=>x^5*deriv u x)
      (5*r^4*deriv u r+r^5*deriv (deriv u) r) r:=by
    simpa [Pi.mul_apply] using ((hasDerivAt_id' r).fun_pow 5).fun_mul huu.hasDerivAt
  rw [traceFreeOp,harmonic_time2,harmonic_radial2 u ω t r hu huu,
    harmonic_radial u ω t r (Filter.Eventually.self_of_nhds hu),E,M,divergenceOp,J.deriv]
  simp only [Nat.cast_zero,zero_add,zero_mul,sub_zero]
  field_simp [rp.ne',(sqrt_pos.mpr Hp).ne']
  rw [sq_sqrt Hp.le]
  ring

/-- Physical shell source matching uses genuine radial slope. The
same weight R^5 appears on both sides of the scalar formulation,
so exact Israel zero shear stress and the literal wave matching
condition are equivalent for the chosen fixed shell. -/
theorem scalar_matching_iff_Israel {h Q R:ℝ}(hp:0<Israel.shellValue h Q R)(rp:0<R)
    (uo ui:ℝ→ℝ){duo dui ε:ℝ}(en:ε≠0)(ho:HasDerivAt uo duo R)(hi:HasDerivAt ui dui R):
    Israel.shearJunction h Q R uo ui ε=Israel.junction h Q R↔R^5*dui=R^5*duo:=by
  rw [Israel.actual_shear_match_iff hp rp uo ui en ho hi]
  constructor
  · intro h;rw [h]
  · intro h;exact ((mul_left_cancel₀ (pow_ne_zero 5 rp.ne')) h).symm

theorem actual_TT_gap {Q R m2:ℝ}(qp:0<Q)(rp:0<R)
    (U V:RegularBessel 0 (spectralK Q R m2))
    (h:insideProfile R U.u R=exteriorProfile R V.u R)
    {ε:ℝ}(en:ε≠0)
    (matchStress:Israel.shearJunction 0 Q R (exteriorProfile R V.u) (insideProfile R U.u) ε=
      Israel.junction 0 Q R)
    (nonzero:(∃x∈Ioo (0:ℝ) 1,U.u x≠0)∨(∃x∈Ioo (0:ℝ) 1,V.u x≠0))
    (hi:HasDerivAt (insideProfile R U.u) (insideSlope R U.u U.du R) R)
    (ho:HasDerivAt (exteriorProfile R V.u) (exteriorSlope R V.u V.du R) R):
    4*R^2/Q≤m2 ∧ 0<m2:=by
  have hp:Israel.shellValue 0 Q R>0:=Israel.shell_value_pos (by norm_num) qp rp
  have m:=(scalar_matching_iff_Israel hp rp _ _ en ho hi).mp matchStress
  have J:=shell_physical_gap qp rp U V ⟨h,m⟩ nonzero
  norm_num at J
  exact J

#print axioms actual_shear_scalar_endpoint
#print axioms scalar_matching_iff_Israel
#print axioms actual_TT_gap
end AdS5CFT4.Moduli.UniformShell.Shear
