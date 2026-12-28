import AdS5CFT4.Moduli.D3KKShockHarmonic
/-! Unit point-source, selected S5 harmonic shock. Literal exterior
coordinate rescaling xhat=Hx/L² in ChaosKruskal fixes the physical
inverse range of the projected Green function. The mode propagation
speed is defined as the zero of its late-time ray exponent, not a
claim of a separate butterfly bound for each mode of an exact OTOC. -/
noncomputable section
namespace AdS5CFT4.Moduli.KKShock
open Real Filter Set
open AdS5CFT4.Gauge.Chaos (yukawa yD yDD screen kap shock unit_flux ray_growth screened_eq)
open scoped Topology
def massHat(l:ℕ):ℝ:=sqrt (modeSq l)
def mass(L H:ℝ)(l:ℕ):ℝ:=massHat l*H/L^2
def front(l:ℕ):ℝ:=2/massHat l

theorem mode_positive(l:ℕ):0<modeSq l:=by
  unfold modeSq
  positivity
theorem massHat_pos(l:ℕ):0<massHat l:=sqrt_pos.mpr (mode_positive l)
theorem massHat_sq(l:ℕ):(massHat l)^2=modeSq l:=sq_sqrt (mode_positive l).le

/-- The exact independently checked 3d radial Green equation.
The conversion of the Cartesian trace to radial derivatives is the
standard smooth radial Laplacian identity off the origin; a separate
Cartesian calculation remains candidate pending. -/
theorem modal_radial_offsource(l:ℕ){r:ℝ}(hr:0<r):
    yDD (massHat l) r+2/r*yD (massHat l) r-modeSq l*yukawa (massHat l) r=0:=by
  have E:=screened_eq (massHat l) hr
  rw [massHat_sq] at E
  linarith

theorem scaled_yukawa {L H R:ℝ}(hl:0<L)(hh:0<H)(hr:0<R)(l:ℕ):
    yukawa (massHat l) (H/L^2*R)=L^2/H*yukawa (mass L H l) R:=by
  unfold yukawa mass
  rw [show -massHat l*(H/L^2*R)=-(massHat l*H/L^2)*R by ring]
  field_simp [hl.ne',hh.ne',hr.ne',pi_ne_zero]

theorem physical_unit_flux(L H:ℝ)(l:ℕ):
    Tendsto (fun r=> -(4*π*r^2)*deriv (yukawa (mass L H l)) r) (𝓝[>] 0) (𝓝 1):=unit_flux _
theorem mass_zero(L H:ℝ):mass L H 0=screen L H:=by simp [mass,massHat,modeSq,screen]

theorem front_pos(l:ℕ):0<front l:=div_pos (by norm_num) (massHat_pos _)
theorem front_sq(l:ℕ):(front l)^2=4/modeSq l:=by
  unfold front
  rw [div_pow,massHat_sq];norm_num
theorem front_monotone {j l:ℕ}(h:j<l):front l<front j:=by
  have H:(j:ℝ)<(l:ℝ):=by exact_mod_cast h
  have J:0≤(j:ℝ):=by positivity
  have E:modeSq j<modeSq l:=by unfold modeSq; nlinarith
  unfold front
  exact div_lt_div_of_pos_left (by norm_num) (massHat_pos _) (sqrt_lt_sqrt (mode_positive j).le E)
theorem front_zero_first:(front 0)^2=(2/3:ℝ) ∧ (front 1)^2=4/11:=by
  rw [front_sq,front_sq]
  norm_num [modeSq]

theorem physical_ray {L H c:ℝ}(hl:0<L)(hh:0<H)(hc:0<c)(l:ℕ):
    Tendsto (fun t:ℝ=>log (shock (kap L H) (mass L H l) t (c*t))/t) atTop
      (𝓝 (kap L H-mass L H l*c)) ∧
      (kap L H-mass L H l*c=0 ↔ c=front l):=by
  refine ⟨ray_growth hc _ _,?_⟩
  have Hn:massHat l≠0:=(massHat_pos _).ne'
  unfold kap mass front
  constructor
  · intro E
    apply (eq_div_iff Hn).2
    have Z: H*(2-massHat l*c)/L^2=0:=by
      convert E using 1 <;> ring
    field_simp [hl.ne'] at Z
    have A:2-massHat l*c=0:=(mul_eq_zero.mp (by simpa using Z : H*(2-massHat l*c)=0)).resolve_left hh.ne'
    linarith
  · rintro rfl
    field_simp [hl.ne',Hn] <;> ring

#print axioms modal_radial_offsource
#print axioms scaled_yukawa
#print axioms physical_unit_flux
#print axioms front_monotone
#print axioms physical_ray
end AdS5CFT4.Moduli.KKShock
