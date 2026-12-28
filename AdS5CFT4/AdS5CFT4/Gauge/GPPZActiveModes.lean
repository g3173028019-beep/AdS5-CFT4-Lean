import AdS5CFT4.Gauge.GPPZActiveReduced
import AdS5CFT4.Gauge.GPPZInertNormLimit
/-! Exact active spin-zero modes of the selected GPPZ reduced
scalar/metric system. The previously verified inert Jacobi modes
can be reused mathematically: the independently derived active
effective mass differs by exactly 8 e^{-2A}/L², not by a fitted
spectral shift. No copy of the common polynomial or norm theorem. -/
noncomputable section
namespace AdS5CFT4.Gauge.GPPZActive
open Real Set Filter
open AdS5CFT4.Moduli.RGWall.GPPZ
open scoped Topology Interval

def massSq(n:ℕ)(L:ℝ):ℝ:=4*((n:ℝ)+1)*((n:ℝ)+2)/L^2
abbrev mode:=GPPZInert.η

theorem active_mass_shift {L u:ℝ}(hl:0<L)(hu:0<u)(n:ℕ):
    massSq n L*exp (-2*warp L u)+(Z L u^2+3)/(L^2*gap L u)=
    GPPZInert.mass2 n L*exp (-2*warp L u)-GPPZInert.inertMass L u:=by
  rw [(Tensor.exp_warp hl hu).1,GPPZInert.actual_mass_profile hl hu]
  unfold massSq GPPZInert.mass2
  field_simp [hl.ne',(gap_pos hl hu).ne']
  unfold gap
  ring

theorem actual_master_mode {L u:ℝ}(hl:0<L)(hu:0<u)(n:ℕ):
    master L u (massSq n L) (mode n L u) (deriv (mode n L) u)
       (deriv (deriv (mode n L)) u)=0:=by
  unfold master
  rw [active_mass_shift hl hu n]
  exact GPPZInert.original_radial_derivatives hl hu n

theorem actual_constraints_and_scalar {L u:ℝ}(hl:0<L)(hu:0<u)(n:ℕ):
    let a:=mode n L
    let b:=fun t=>lapse L t (a t)
    let c:=fun t=>shiftDiv L t (a t) (deriv a t)
    momentum L u (a u) (b u)=0 ∧
    hamiltonian L u (a u) (deriv a u) (b u) (c u)=0 ∧
    scalar L u (massSq n L) (a u) (deriv a u) (deriv (deriv a) u)
      (b u) (deriv b u) (c u)=0:=by
  dsimp
  have h:=true_lapse_jet (L:=L) (GPPZInert.η_jet n L u)
  have E:(deriv (mode n L)) u=GPPZInert.η1 n L u:=(GPPZInert.η_jet n L u).deriv
  rw [h.deriv,←E]
  exact (reduced_equivalence hl hu _ _ _ _ _ _).mpr
    ⟨rfl,rfl,actual_master_mode hl hu n⟩

theorem actual_mass_positive {L:ℝ}(hl:0<L)(n:ℕ):0<massSq n L:=by
  unfold massSq
  positivity

theorem regular_source_free {L:ℝ}(hl:0<L)(n:ℕ):
    Tendsto (mode n L) (𝓝[>] (0:ℝ)) (𝓝 1) ∧
    Tendsto (fun u=>mode n L u/Z L u^3) atTop (𝓝 (GPPZInert.F n 1)):=by
  exact ⟨GPPZInert.bounded_IR n L,GPPZInert.source_free hl n⟩

/-- The master radial equation has the actual integrating factor
e^{4A}, hence its Sturm spectral weight is e^{2A}. This norm is
the measured radial weight, not an asserted independent full
gauge-fixed action/one-point normalization. -/
theorem divergence_form {L u:ℝ}(hl:0<L)(hu:0<u)(q:ℝ)
    {a da:ℝ→ℝ}{a2:ℝ}(h:HasDerivAt a (da u) u)(h1:HasDerivAt da a2 u):
    deriv (fun t=>exp (4*warp L t)*da t) u+
      exp (4*warp L u)*(Z L u^2+3)/(L^2*gap L u)*a u+
      q*exp (2*warp L u)*a u=
      exp (4*warp L u)*master L u q (a u) (da u) a2:=by
  rw [((((warp_jet hl hu).const_mul 4).exp).fun_mul h1).deriv]
  unfold master
  have E:exp (4*warp L u)*exp (-2*warp L u)=exp (2*warp L u):=by
    rw [←exp_add]
    congr 1
    ring
  linear_combination -q*a u*E
theorem lowest_actual {L:ℝ}(hl:0<L)(u:ℝ):
    massSq 0 L=8/L^2 ∧ mode 0 L u=Z L u^3 ∧
      (∫v in (0:ℝ)..1,GPPZInert.innerDensity L 0 0 v)=L/12:=by
  refine ⟨?_,(GPPZInert.zero_mode L u).2,GPPZInert.zero_norm L⟩
  unfold massSq
  norm_num

#print axioms active_mass_shift
#print axioms actual_constraints_and_scalar
#print axioms actual_mass_positive
#print axioms regular_source_free
#print axioms divergence_form
#print axioms lowest_actual
end AdS5CFT4.Gauge.GPPZActive
