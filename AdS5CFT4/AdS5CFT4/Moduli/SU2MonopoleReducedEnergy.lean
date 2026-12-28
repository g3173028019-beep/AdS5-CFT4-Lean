import AdS5CFT4.Moduli.SU2MonopoleAsymptotic
import AdS5CFT4.Moduli.D3BIonFluxDictionary
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Independent Prasad–Sommerfield radial energy in the pure N=4 one-scalar
SU(2) sector. The normalization is 1/gYM² Tr(B²+(DΦ)²), so the
W mass is the Higgs eigenvalue gap v and the magnetic mass is
4πv/gYM². Finite-color trace algebra and reduced radial energy are independently
verified; full Cartesian reduction is a separate receipt. -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole
open Real Matrix Filter Set MeasureTheory
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot)
open scoped Topology BigOperators

def radialTensor(n:Vec)(A C:ℝ)(i a:Fin 3):ℝ:=A*n i*n a+C*(δ i a-n i*n a)
def frob(M:Fin 3→Vec):ℝ:=∑i:Fin 3,∑a:Fin 3,(M i a)^2
theorem radial_frob_raw(n:Vec)(A C:ℝ):
    frob (radialTensor n A C)=A^2*(AdS5CFT4.Moduli.D3BornInfeld.sq n)^2+2*A*C*(AdS5CFT4.Moduli.D3BornInfeld.sq n-(AdS5CFT4.Moduli.D3BornInfeld.sq n)^2)+C^2*(3-2*AdS5CFT4.Moduli.D3BornInfeld.sq n+(AdS5CFT4.Moduli.D3BornInfeld.sq n)^2):=by
  norm_num [frob,radialTensor,δ,AdS5CFT4.Moduli.D3BornInfeld.sq,dot,Fin.sum_univ_succ]
  ring
theorem radial_frob {n:Vec}(h:AdS5CFT4.Moduli.D3BornInfeld.sq n=1)(A C:ℝ):
    frob (radialTensor n A C)=A^2+2*C^2:=by
  rw [radial_frob_raw,h];ring
theorem color_square(v:Vec):(Matrix.trace (colour v*colour v)).re=AdS5CFT4.Moduli.D3BornInfeld.sq v/2:=by
  have e:=congrArg Complex.re (actual_colour_norm v v)
  norm_num [Complex.mul_re,AdS5CFT4.Moduli.D3BornInfeld.sq] at e
  unfold AdS5CFT4.Moduli.D3BornInfeld.sq
  linarith
theorem trace_frob(F:Fin 3→Vec):
    (∑i:Fin 3,(Matrix.trace (colour (F i)*colour (F i))).re)=frob F/2:=by
  simp_rw [color_square,AdS5CFT4.Moduli.D3BornInfeld.sq,dot]
  norm_num [frob,Fin.sum_univ_succ]
  ring

def radialDensity(v r:ℝ):ℝ:=((1-PSK v r^2)/r^2)^2+2*(PSH v r*PSK v r/r)^2
def sphericalPoint(r θ φ:ℝ):Vec:=![r*sin θ*cos φ,r*sin θ*sin φ,r*cos θ]
def sphericalTangent(r θ φ:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  !![sin θ*cos φ,sin θ*sin φ,cos θ;
    r*cos θ*cos φ,r*cos θ*sin φ,-r*sin θ;
    -r*sin θ*sin φ,r*sin θ*cos φ,0]
theorem spherical_jacobian(r θ φ:ℝ):
    (sphericalTangent r θ φ).det=r^2*sin θ:=by
  rw [Matrix.det_fin_three]
  norm_num [sphericalTangent]
  have e:sin θ^2+cos θ^2=1:=sin_sq_add_cos_sq θ
  have f:sin φ^2+cos φ^2=1:=sin_sq_add_cos_sq φ
  linear_combination r^2*sin θ*(sin φ^2+cos φ^2)*e + r^2*sin θ*f
theorem spherical_radius {r:ℝ}(rp:0≤r)(θ φ:ℝ):radius (sphericalPoint r θ φ)=r:=by
  unfold radius
  apply (sqrt_eq_iff_eq_sq (AdS5CFT4.Moduli.D3BornInfeld.sq_nonnegative _) rp).mpr
  norm_num [sphericalPoint,AdS5CFT4.Moduli.D3BornInfeld.sq,dot]
  linear_combination r^2*sin θ^2*cos_sq_add_sin_sq φ+r^2*cos_sq_add_sin_sq θ
theorem spherical_nonzero {r:ℝ}(rp:0<r)(θ φ:ℝ):sphericalPoint r θ φ≠0:=by
  intro h
  have e:=spherical_radius rp.le θ φ
  rw [h] at e
  simp [radius,AdS5CFT4.Moduli.D3BornInfeld.sq,dot] at e
  linarith
theorem actual_boundary_jet {v r:ℝ}(vp:0<v)(rp:0<r):
    HasDerivAt (PSBoundary v) (r^2*radialDensity v r) r:=by
  apply ((PSH_jet vp rp).mul (((PSK_jet vp rp).pow 2).const_sub 1)).congr_deriv
  unfold radialDensity
  simp only [Pi.pow_apply]
  field_simp [rp.ne'];ring
theorem density_nonneg(v r:ℝ):0≤r^2*radialDensity v r:=by unfold radialDensity;positivity
theorem boundary_at_origin(v:ℝ):PSBoundary v 0=0:=by simp [PSBoundary,PSK,PSH]
theorem boundary_right_cont {v:ℝ}(vp:0<v):ContinuousWithinAt (PSBoundary v) (Ici 0) 0:=by
  have h:ContinuousWithinAt (PSBoundary v) (Ioi 0) 0:=by
    change Tendsto (PSBoundary v) (𝓝[>]0) (𝓝 (PSBoundary v 0))
    rw [boundary_at_origin]
    exact PSBoundary_zero vp
  rw [←insert_Ioi]
  exact h.insert
theorem measured_total_radial_energy {v:ℝ}(vp:0<v):
    (∫r in Ioi (0:ℝ),r^2*radialDensity v r)=v:=by
  have e:=integral_Ioi_of_hasDerivAt_of_nonneg (boundary_right_cont vp)
    (fun r hr=>actual_boundary_jet vp hr) (fun r _=>density_nonneg v r) (PSBoundary_infty vp)
  rw [boundary_at_origin,sub_zero] at e
  exact e

def mass(v g2:ℝ):ℝ:=∫r in Ioi (0:ℝ),4*π/g2*(r^2*radialDensity v r)
theorem true_magnetic_mass {v:ℝ}(vp:0<v)(g2:ℝ):mass v g2=4*π*v/g2:=by
  unfold mass
  rw [integral_const_mul,measured_total_radial_energy vp]
  ring
theorem D_string_mass_dictionary {v g2 gs α:ℝ}(vp:0<v)(gp:0<gs)(ap:0<α)
    (dict:g2=4*π*gs):
    mass v g2=AdS5CFT4.Moduli.stringTension α*
      sqrt (AdS5CFT4.Moduli.stringFactorSq 0 (-1) 0 (1/gs))*(AdS5CFT4.Moduli.stringScale α*v):=by
  rw [true_magnetic_mass vp,dict,one_div]
  rw [AdS5CFT4.Moduli.pure_magnetic_stringFactor (-1) (inv_pos.mpr gp)]
  norm_num [AdS5CFT4.Moduli.stringTension,AdS5CFT4.Moduli.stringScale]
  field_simp [gp.ne',ap.ne',pi_ne_zero]

#print axioms radial_frob
#print axioms measured_total_radial_energy
#print axioms D_string_mass_dictionary
end AdS5CFT4.Moduli.SU2Monopole
