import AdS5CFT4.Perturbative.FiniteMagnonProfile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Actual angular fields and finite-size Virasoro/Euler equations.
Recover θ=arccos z in its regular interior and integrate ψ' from the exact
first integral of the cyclic angle. All conditions apply through both radial
turns; no division by dz or unproved turning-point differentiability. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FiniteMagnon.Params
open Real MeasureTheory
set_option linter.unusedSimpArgs false
variable (p : Params)

def D (u : ℝ) := 1-p.z u^2
def S (u : ℝ) := Real.sqrt (p.D u)
def d := 1/p.w^2
def theta (u : ℝ) := Real.arccos (p.z u)
def thRate (u : ℝ) := -p.dz u/p.S u
def twistRate (u : ℝ) := p.v*p.w*(p.d-p.D u)/(c p.v*p.D u)
def twist (u : ℝ) := ∫ x in 0..u,p.twistRate x
def phiTau (u : ℝ) := p.w-p.v*p.twistRate u

theorem Dpos (u : ℝ) : 0<p.D u:=by unfold D;linarith [(p.zbounds u).2.2.2]
theorem Spos (u : ℝ) : 0<p.S u:=Real.sqrt_pos.2 (p.Dpos u)
theorem Ssq (u : ℝ) : p.S u^2=p.D u:=Real.sq_sqrt (p.Dpos u).le
theorem theta_sin (u : ℝ) : sin (p.theta u)=p.S u:=Real.sin_arccos _
theorem theta_cos (u : ℝ) : cos (p.theta u)=p.z u:=by
  have H:=p.zbounds u
  exact Real.cos_arccos (by linarith [H.1]) (by nlinarith [H.2.2.2,H.1])

theorem theta_jet (u : ℝ) : HasDerivAt p.theta (p.thRate u) u := by
  have H:=p.zbounds u
  have a : p.z u≠ -1:=by linarith [H.1]
  have b : p.z u≠1:=by intro eq;rw [eq] at H;norm_num at H
  convert (Real.hasDerivAt_arccos a b).comp u (p.z_jet u) using 1
  · rfl
  · unfold thRate S D;ring

theorem twist_cont : Continuous p.twistRate := by
  have Z:Continuous p.z:=continuous_iff_continuousAt.mpr (fun u=>(p.z_jet u).continuousAt)
  have D:Continuous p.D:=continuous_const.sub (Z.pow 2)
  unfold twistRate
  exact (continuous_const.mul (continuous_const.sub D)).div (continuous_const.mul D)
    (fun u=>mul_ne_zero p.cpos.ne' (p.Dpos u).ne')

theorem twist_jet (u : ℝ) : HasDerivAt p.twist (p.twistRate u) u :=
  intervalIntegral.integral_hasDerivAt_right (p.twist_cont.intervalIntegrable 0 u)
    p.twist_cont.aestronglyMeasurable.stronglyMeasurableAtFilter p.twist_cont.continuousAt

theorem radial_square (u : ℝ) :
    c p.v^2*p.thRate u^2=p.w^2*(p.d-p.D u)*(p.D u-p.v^2*p.d)/p.D u := by
  rw [thRate,div_pow,neg_sq,p.Ssq,p.first_integral,rate]
  unfold d D lower upper
  field_simp [p.cpos.ne',p.wpos.ne',show 1-p.z u^2≠0 from (p.Dpos u).ne']
  ring

theorem phi_scaling (u : ℝ) :
    c p.v*p.twistRate u=p.v*p.w*(p.d-p.D u)/p.D u ∧
    c p.v*p.phiTau u=p.w*(p.D u-p.v^2*p.d)/p.D u := by
  simp only [phiTau,twistRate,c]
  constructor <;> field_simp [(p.Dpos u).ne',p.cpos.ne',show 1-p.v^2≠0 from p.cpos.ne'] <;> ring

theorem cyclic_current (u : ℝ) : p.D u*(p.v*p.phiTau u+p.twistRate u)=p.v/p.w := by
  unfold phiTau twistRate d c
  field_simp [p.wpos.ne',(p.Dpos u).ne',show 1-p.v^2≠0 from p.cpos.ne']
  ring

theorem actual_virasoro (u : ℝ) :
    -p.v*p.thRate u^2+p.D u*p.phiTau u*p.twistRate u=0 ∧
    -1+(1+p.v^2)*p.thRate u^2+p.D u*(p.phiTau u^2+p.twistRate u^2)=0 := by
  obtain ⟨h1,h2⟩:=p.phi_scaling u
  have nz:(c p.v)^2≠0:=pow_ne_zero _ p.cpos.ne'
  constructor
  · refine (mul_eq_zero.mp (show c p.v^2 * _ = 0 from ?_)).resolve_left nz
    calc
      c p.v^2*(-p.v*p.thRate u^2+p.D u*p.phiTau u*p.twistRate u)=
        -p.v*(c p.v^2*p.thRate u^2)+p.D u*(c p.v*p.phiTau u)*(c p.v*p.twistRate u):=by ring
      _=0:=by rw [p.radial_square,h1,h2];field_simp [(p.Dpos u).ne'];ring
  · refine (mul_eq_zero.mp (show c p.v^2 * _ = 0 from ?_)).resolve_left nz
    calc
      c p.v^2*(-1+(1+p.v^2)*p.thRate u^2+p.D u*(p.phiTau u^2+p.twistRate u^2))=
        -c p.v^2+(1+p.v^2)*(c p.v^2*p.thRate u^2)+
          p.D u*((c p.v*p.phiTau u)^2+(c p.v*p.twistRate u)^2):=by ring
      _=0:=by rw [p.radial_square,h1,h2];unfold d c;field_simp [(p.Dpos u).ne',p.wpos.ne'];ring

theorem S_jet (u : ℝ) : HasDerivAt p.S (-p.z u*p.dz u/p.S u) u := by
  have H:HasDerivAt p.D (-2*p.z u*p.dz u) u:=by
    convert ((p.z_jet u).pow 2).const_sub 1 using 1 <;> (try funext x) <;> simp [D] <;> ring
  convert H.sqrt (p.Dpos u).ne' using 1
  all_goals first | rfl | (simp only [S];field_simp [(p.Spos u).ne'] <;> ring)

theorem phi_square_difference (u : ℝ) :
    c p.v*(p.phiTau u^2-p.twistRate u^2)=p.w^2*(p.D u^2-p.v^2*p.d^2)/p.D u^2 := by
  unfold phiTau twistRate c
  field_simp [(p.Dpos u).ne',show 1-p.v^2≠0 from p.cpos.ne']
  ring

theorem theta_current_jet (u : ℝ) :
    HasDerivAt p.thRate (-p.w^2*p.z u*(p.D u^2-p.v^2*p.d^2)/(c p.v^2*p.S u^3)) u := by
  have J:=((p.z_acc u).neg.div (p.S_jet u) (p.Spos u).ne')
  convert J using 1
  · rfl
  · have H:=p.first_integral u
    have hz := p.Ssq u
    -- Denominators are regular at both simple radial turns.
    simp only [Pi.neg_apply,neg_neg]
    field_simp [(p.Spos u).ne',p.cpos.ne',p.wpos.ne']
    rw [hz,H]
    unfold lower upper rate d D c
    field_simp [p.wpos.ne',show 1-p.v^2≠0 from p.cpos.ne']
    ring

theorem true_radial_Euler (u : ℝ) :
    (p.v^2-1)*deriv p.thRate u-p.S u*p.z u*(p.phiTau u^2-p.twistRate u^2)=0 := by
  rw [(p.theta_current_jet u).deriv]
  have H:=p.phi_square_difference u
  have E:p.phiTau u^2-p.twistRate u^2=
    (p.w^2*(p.D u^2-p.v^2*p.d^2)/p.D u^2)/c p.v := by
      apply (eq_div_iff p.cpos.ne').mpr;simpa [mul_comm] using H
  rw [E,←p.Ssq]
  unfold c
  field_simp [(p.Spos u).ne',show 1-p.v^2≠0 from p.cpos.ne']
  ring

end AdS5CFT4.Perturbative.FiniteMagnon.Params
#print axioms AdS5CFT4.Perturbative.FiniteMagnon.Params.actual_virasoro
#print axioms AdS5CFT4.Perturbative.FiniteMagnon.Params.true_radial_Euler
#print axioms AdS5CFT4.Perturbative.FiniteMagnon.Params.twist_jet
