import AdS5CFT4.Gauge.GPPZInertPotential
import AdS5CFT4.Gauge.ROpticalPolynomial
import AdS5CFT4.Moduli.RGGPPZTensorRadial
/-! Genuine GPPZ inert fluctuation tower. Reuse the existing generic
terminating Gauss polynomial with c=2 and b=n+3 (it previously
served an entirely different real-time Maxwell ODE). No new
coefficient recurrence is copied. Here its real restriction is
pulled back through the independently verified GPPZ warp and its
nonzero inert Hessian. Physical η=Z³F(v), v=gap. -/
noncomputable section
namespace AdS5CFT4.Gauge.GPPZInert
open Real Complex Polynomial Set Filter
open AdS5CFT4.Moduli.RGWall.GPPZ
open scoped Topology
def pol(n:ℕ):Polynomial ℂ:=ROptics.polynomial n ((n:ℂ)+3)
def F(n:ℕ)(v:ℝ):ℝ:=((pol n).eval (v:ℂ)).re
def F1(n:ℕ)(v:ℝ):ℝ:=((pol n).derivative.eval (v:ℂ)).re
def F2(n:ℕ)(v:ℝ):ℝ:=((pol n).derivative.derivative.eval (v:ℂ)).re

theorem F_jet(n:ℕ)(v:ℝ):HasDerivAt (F n) (F1 n v) v:=
  ((pol n).hasDerivAt (v:ℂ)).real_of_complex
theorem F1_jet(n:ℕ)(v:ℝ):HasDerivAt (F1 n) (F2 n v) v:=
  ((pol n).derivative.hasDerivAt (v:ℂ)).real_of_complex

theorem IR_pol(n:ℕ):F n 0=1:=by
  unfold F pol
  simp [ROptics.boundary_polynomial]

theorem actual_poly(n:ℕ)(v:ℝ):
    v*(1-v)*F2 n v+(2-4*v)*F1 n v+(n:ℝ)*((n:ℝ)+3)*F n v=0:=by
  have E:=ROptics.gauss_equation n ((n:ℂ)+3) (v:ℂ)
  have J: (v:ℂ)*(1-(v:ℂ))*((pol n).derivative.derivative.eval (v:ℂ))+
      (2-4*(v:ℂ))*((pol n).derivative.eval (v:ℂ))+(n:ℂ)*((n:ℂ)+3)*(pol n).eval (v:ℂ)=0:=by
    unfold pol
    linear_combination E
  have H:=congrArg Complex.re J
  norm_num [Complex.mul_re,Complex.add_re,Complex.sub_re] at H
  unfold F F1 F2
  linear_combination H

def mass2(n:ℕ)(L:ℝ):ℝ:=4*(n:ℝ)*((n:ℝ)+3)/L^2

def η(n:ℕ)(L u:ℝ):ℝ:=Z L u^3*F n (gap L u)
def η1(n:ℕ)(L u:ℝ):ℝ:= -3/L*Z L u^3*F n (gap L u)+2*Z L u^5/L*F1 n (gap L u)
def η2(n:ℕ)(L u:ℝ):ℝ:=9/L^2*Z L u^3*F n (gap L u)-
  16*Z L u^5/L^2*F1 n (gap L u)+4*Z L u^7/L^2*F2 n (gap L u)

theorem η_jet(n:ℕ)(L u:ℝ):HasDerivAt (η n L) (η1 n L u) u:=by
  unfold η η1
  apply (((z_jet L u).pow 3).mul ((F_jet n _).comp u (gap_jet L u))).congr_deriv
  norm_num
  ring

theorem η1_jet(n:ℕ)(L u:ℝ):HasDerivAt (η1 n L) (η2 n L u) u:=by
  unfold η1 η2
  have A:=(((z_jet L u).pow 3).const_mul (-3/L)).mul ((F_jet n _).comp u (gap_jet L u))
  have B:=((((z_jet L u).pow 5).const_mul 2).div_const L).mul ((F1_jet n _).comp u (gap_jet L u))
  apply (A.add B).congr_deriv
  norm_num
  ring

/-- True separated radial equation of the inert scalar. The physical
metric factor and local varying Hessian are both exact independent
calculations. The new polynomial is used only after substituting
the actual coefficients from the original background. -/
theorem actual_radial_equation {L u:ℝ}(hl:0<L)(hu:0<u)(n:ℕ):
    η2 n L u+4*D L u*η1 n L u+(mass2 n L*Real.exp (-2*warp L u)-inertMass L u)*η n L u=0:=by
  rw [(Tensor.exp_warp hl hu).1,actual_mass_profile hl hu]
  have E:=actual_poly n (gap L u)
  have h:Z L u^2=1-gap L u:=by unfold gap;ring
  unfold η η1 η2 D mass2
  rw [show Z L u^5=(Z L u)^3*(Z L u)^2 by ring,
    show Z L u^7=(Z L u)^3*(Z L u)^2*(Z L u)^2 by ring,h]
  field_simp [hl.ne',(gap_pos hl hu).ne']
  linear_combination 4*Z L u^3*(1-gap L u)*E

theorem original_radial_derivatives {L u:ℝ}(hl:0<L)(hu:0<u)(n:ℕ):
    deriv (deriv (η n L)) u+4*D L u*deriv (η n L) u+
      (mass2 n L*Real.exp (-2*warp L u)-inertMass L u)*η n L u=0:=by
  rw [show deriv (η n L)=η1 n L from funext (fun t=>(η_jet n L t).deriv),(η1_jet n L u).deriv]
  exact actual_radial_equation hl hu n
#print axioms F_jet
#print axioms actual_poly
#print axioms original_radial_derivatives
end AdS5CFT4.Gauge.GPPZInert
