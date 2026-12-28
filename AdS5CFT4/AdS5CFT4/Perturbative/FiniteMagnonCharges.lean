import AdS5CFT4.Perturbative.FiniteMagnonEOM
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Finite-size giant magnon Noether charges, actual angle twist and radial period.
A single radial period is generally angularly twisted, not an independent
level-matched closed-string state. Integrate the literal same-segment energy
minus spin, obtain complete regular elliptic-integral expressions without
assuming the infinite-volume dispersion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FiniteMagnon.Params
open Real Set MeasureTheory
open scoped Topology
set_option linter.unusedSimpArgs false
variable (p : Params)

def qz (q : ℝ) := Pulse.speed p.A p.B q
def qD (q : ℝ) := 1-p.qz q^2

theorem qz_sq (q : ℝ) :
    p.qz q^2=upper p.v p.w-(upper p.v p.w-lower p.w)*sin q^2:=by
  rw [qz,Pulse.speed_sq p.h,Pulse.radicand,p.Asq,p.Bsq]
theorem qz_bounds (q : ℝ) :
    0<p.qz q ∧ lower p.w≤p.qz q^2 ∧ p.qz q^2≤upper p.v p.w ∧ p.qz q^2<1 := by
  have hi:sin q^2≤1:=by nlinarith [Real.sin_sq_add_cos_sq q]
  have J:=mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr p.order.2.1.le)
  have K:=mul_nonneg (sub_nonneg.mpr p.order.2.1.le) (sq_nonneg (sin q))
  refine ⟨Pulse.speed_pos p.h _,?_,?_,?_⟩ <;> rw [p.qz_sq]
  · linarith
  · linarith
  · linarith [p.order.2.2]

theorem qz_cont : Continuous p.qz:=continuous_iff_continuousAt.mpr (fun q=>(Pulse.speed_jet p.h q).continuousAt)
theorem qD_cont : Continuous p.qD:=continuous_const.sub (p.qz_cont.pow 2)
theorem qD_pos (q : ℝ) : 0<p.qD q:=by unfold qD;linarith [(p.qz_bounds q).2.2.2]

def E (T : ℝ) := T/(2*π)*p.length
def J (T : ℝ) := T/(2*π)*(∫ u in 0..p.length,p.D u*p.phiTau u)
def momentum := p.twist p.length

/-- Local induced Lorentzian scalar density and true cyclic-angle momentum. -/
def density (T u k x y t s : ℝ) := T/(4*π)*(-k^2+x^2-y^2+p.D u*(t^2-s^2))

theorem local_charge (T u k x y t s : ℝ) :
    HasDerivAt (fun a=>p.density T u a x y t s) (-T*k/(2*π)) k ∧
    HasDerivAt (fun a=>p.density T u k x y a s) (T/(2*π)*p.D u*t) t := by
  constructor
  · convert ((((hasDerivAt_id k).pow 2).neg.add_const (x^2-y^2+p.D u*(t^2-s^2))).const_mul (T/(4*π))) using 1 <;>
      (try funext a) <;> simp [density] <;> field_simp [Real.pi_ne_zero] <;> try ring <;> simp
  · convert ((((hasDerivAt_id t).pow 2).sub_const (s^2)).const_mul (p.D u)).const_add (-k^2+x^2-y^2) |>.const_mul (T/(4*π)) using 1 <;>
      (try funext a) <;> simp [density] <;> field_simp [Real.pi_ne_zero] <;> try ring <;> simp

theorem phase_integral (g : ℝ→ℝ) (hg : Continuous g) :
    (∫ u in 0..p.length,g (p.phase u)*(p.z u*rate p.v p.w))=∫ q in 0..π,g q := by
  have Z:Continuous p.z:=continuous_iff_continuousAt.mpr (fun u=>(p.z_jet u).continuousAt)
  have I:=intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=p.length)
    (g:=g) (fun u _=>p.phase_jet u) (Z.mul continuous_const).continuousOn hg
  rw [p.phase_zero,p.phase_end] at I
  exact I

def k := (c p.v-p.w+p.v^2/p.w)/p.w
def excessDensity (q : ℝ) := p.qz q+p.k/p.qz q
def momentumDensity (q : ℝ) := p.v*(p.qz q^2-lower p.w)/(p.qz q*p.qD q)

theorem excess_cont : Continuous p.excessDensity := p.qz_cont.add
  (continuous_const.div p.qz_cont (fun q=>(p.qz_bounds q).1.ne'))
theorem momentum_cont : Continuous p.momentumDensity :=
  (continuous_const.mul ((p.qz_cont.pow 2).sub continuous_const)).div (p.qz_cont.mul p.qD_cont)
    (fun q=>mul_ne_zero (p.qz_bounds q).1.ne' (p.qD_pos q).ne')

theorem excess_density (u : ℝ) :
    p.excessDensity (p.phase u)*(p.z u*rate p.v p.w)=1-p.D u*p.phiTau u := by
  unfold excessDensity k rate
  change (p.z u+((c p.v-p.w+p.v^2/p.w)/p.w)/p.z u)*(p.z u*(p.w/c p.v))=_
  simp only [phiTau,twistRate,d,D,c]
  field_simp [(p.zbounds u).1.ne',p.wpos.ne',show 1-p.z u^2≠0 from (p.Dpos u).ne',
    show 1-p.v^2≠0 from p.cpos.ne']
  ring

theorem momentum_density (u : ℝ) :
    p.momentumDensity (p.phase u)*(p.z u*rate p.v p.w)=p.twistRate u := by
  unfold momentumDensity
  change p.v*(p.z u^2-lower p.w)/(p.z u*p.D u)*(p.z u*rate p.v p.w)=_
  unfold lower twistRate rate d D
  field_simp [(p.zbounds u).1.ne',p.wpos.ne',show 1-p.z u^2≠0 from (p.Dpos u).ne',p.cpos.ne']
  ring

theorem actual_excess (T : ℝ) : p.E T-p.J T=T/(2*π)*(∫ q in 0..π,p.excessDensity q) := by
  have D:Continuous p.D:=continuous_const.sub
    ((continuous_iff_continuousAt.mpr (fun u=>(p.z_jet u).continuousAt)).pow 2)
  have F:Continuous p.phiTau:=continuous_const.sub (continuous_const.mul p.twist_cont)
  rw [←p.phase_integral p.excessDensity p.excess_cont]
  simp_rw [p.excess_density]
  rw [E,J]
  change _=T/(2*π)*(∫ u in 0..p.length,1-(p.D*p.phiTau) u)
  rw [intervalIntegral.integral_sub intervalIntegrable_const ((D.mul F).intervalIntegrable _ _),intervalIntegral.integral_const]
  simp <;> ring

theorem actual_momentum : p.momentum=∫ q in 0..π,p.momentumDensity q := by
  rw [←p.phase_integral p.momentumDensity p.momentum_cont]
  simp_rw [p.momentum_density]
  rfl

end AdS5CFT4.Perturbative.FiniteMagnon.Params
#print axioms AdS5CFT4.Perturbative.FiniteMagnon.Params.actual_excess
#print axioms AdS5CFT4.Perturbative.FiniteMagnon.Params.actual_momentum
