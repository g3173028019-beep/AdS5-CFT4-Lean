import AdS5CFT4.Perturbative.PulsatingOrbit

/-! # True finite-size travelling giant-magnon profile, including the turns.
Take t=τ, φ=ωτ+ψ(u), u=σ−vτ, 0<v<1<ω, z=cosθ. The finite-size
radial equation is (1−v²)² z'²=ω²(z²-a)(b-z²), with
a=1−1/ω², b=1−v²/ω². A regular phase ξ passes through both endpoints.
Use the actual inverse clock already proved for a positive square-root
speed; no Jacobi-elliptic function identities are assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.FiniteMagnon
open Real Filter Set
open scoped Topology
set_option linter.unusedSimpArgs false

def lower (w : ℝ) := 1-1/w^2
def upper (v w : ℝ) := 1-v^2/w^2
def c (v : ℝ) := 1-v^2
def rate (v w : ℝ) := w/c v

structure Params where
  v : ℝ
  w : ℝ
  vpos : 0<v
  vlt : v<1
  wgt : 1<w

namespace Params
variable (p : Params)
theorem wpos : 0<p.w:=by linarith [p.wgt]
theorem cpos : 0<c p.v:=by
  unfold c;nlinarith [mul_pos p.vpos (sub_pos.mpr p.vlt)]
theorem order : 0<lower p.w ∧ lower p.w<upper p.v p.w ∧ upper p.v p.w<1 := by
  have hw:p.w^2>1:=by nlinarith [p.wgt,sq_nonneg (p.w-1)]
  have hc:=p.cpos
  unfold c at hc
  have wn:p.w^2>0:=sq_pos_of_pos p.wpos
  unfold lower upper
  refine ⟨by linarith [(div_lt_one wn).mpr hw],?_,?_⟩
  · linarith [(div_lt_div_of_pos_right (show p.v^2<1 by linarith) wn)]
  · linarith [div_pos (sq_pos_of_pos p.vpos) wn]
def A := Real.sqrt (upper p.v p.w)
def B := Real.sqrt (upper p.v p.w-lower p.w)
theorem Asq : p.A^2=upper p.v p.w:=Real.sq_sqrt (by linarith [p.order.1,p.order.2.1])
theorem Bsq : p.B^2=upper p.v p.w-lower p.w:=Real.sq_sqrt (sub_nonneg.mpr p.order.2.1.le)
theorem h : p.B^2<p.A^2 := by rw [p.Asq,p.Bsq];linarith [p.order.1]

def phase (u : ℝ) := Pulse.angle p.h (rate p.v p.w*u)
def z (u : ℝ) := Pulse.speed p.A p.B (p.phase u)
def dz (u : ℝ) := -p.B^2*sin (p.phase u)*cos (p.phase u)*rate p.v p.w

theorem zsq (u : ℝ) : p.z u^2=upper p.v p.w-(upper p.v p.w-lower p.w)*sin (p.phase u)^2 := by
  rw [z,Pulse.speed_sq p.h,Pulse.radicand,p.Asq,p.Bsq]

theorem zbounds (u : ℝ) : 0<p.z u ∧ lower p.w≤p.z u^2 ∧ p.z u^2≤upper p.v p.w ∧ p.z u^2<1 := by
  have hi:sin (p.phase u)^2≤1:=by nlinarith [Real.sin_sq_add_cos_sq (p.phase u)]
  have J:=mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr p.order.2.1.le)
  have K:=mul_nonneg (sub_nonneg.mpr p.order.2.1.le) (sq_nonneg (sin (p.phase u)))
  refine ⟨Pulse.speed_pos p.h _,?_,?_,?_⟩ <;> rw [p.zsq]
  · linarith
  · linarith
  · linarith [p.order.2.2]

theorem phase_jet (u : ℝ) : HasDerivAt p.phase (p.z u*rate p.v p.w) u := by
  have J : HasDerivAt (fun x=>rate p.v p.w*x) (rate p.v p.w) u:=by
    simpa [mul_comm] using (hasDerivAt_id u).const_mul (rate p.v p.w)
  exact (Pulse.angle_jet p.h _).comp u J

theorem z_jet (u : ℝ) : HasDerivAt p.z (p.dz u) u := by
  have J:=(Pulse.speed_jet p.h (p.phase u)).comp u (p.phase_jet u)
  convert J using 1
  · rfl
  · unfold dz z;field_simp [(Pulse.speed_pos p.h _).ne']

theorem first_integral (u : ℝ) :
    (p.dz u)^2=rate p.v p.w^2*(p.z u^2-lower p.w)*(upper p.v p.w-p.z u^2) := by
  rw [dz,p.zsq,p.Bsq]
  rw [show upper p.v p.w-(upper p.v p.w-lower p.w)*sin (p.phase u)^2-lower p.w=
      (upper p.v p.w-lower p.w)*cos (p.phase u)^2 by
    linear_combination -(upper p.v p.w-lower p.w)*(Real.sin_sq_add_cos_sq (p.phase u))]
  ring

theorem z_acc (u : ℝ) :
    HasDerivAt p.dz (rate p.v p.w^2*p.z u*(lower p.w+upper p.v p.w-2*p.z u^2)) u := by
  have J:=(((p.phase_jet u).sin.mul (p.phase_jet u).cos).const_mul (-(p.B^2)*rate p.v p.w))
  convert J using 1
  · funext t;unfold dz;simp only [Pi.mul_apply];ring
  · rw [p.zsq,p.Bsq]
    linear_combination (rate p.v p.w^2*p.z u*(upper p.v p.w-lower p.w))*(Real.sin_sq_add_cos_sq (p.phase u))

def halfPeriod := Pulse.clock p.A p.B π
def length := p.halfPeriod/rate p.v p.w
theorem half_pos : 0<p.halfPeriod := by
  have H:Pulse.clock p.A p.B 0<Pulse.clock p.A p.B π:=(Pulse.clock_mono p.h) Real.pi_pos
  simpa [halfPeriod,Pulse.clock] using H

theorem rate_pos : 0<rate p.v p.w:=div_pos p.wpos p.cpos
theorem length_pos : 0<p.length:=div_pos p.half_pos p.rate_pos

theorem phase_zero : p.phase 0=0:=by
  apply (Pulse.clock_mono p.h).injective
  rw [phase,mul_zero,Pulse.clock_inverse]
  simp [Pulse.clock]
theorem phase_end : p.phase p.length=π:=by
  apply (Pulse.clock_mono p.h).injective
  rw [phase,Pulse.clock_inverse,length,mul_div_cancel₀ _ p.rate_pos.ne']
  rfl

theorem half_clock (x : ℝ) : Pulse.clock p.A p.B (x+π)=Pulse.clock p.A p.B x+p.halfPeriod := by
  have H:Function.Periodic (Pulse.clockRate p.A p.B) π:=fun q=>by simp [Pulse.clockRate,Pulse.speed,Pulse.radicand,Real.sin_add_pi]
  simpa [Pulse.clock,halfPeriod] using H.intervalIntegral_add_eq_add 0 x (fun a b=>(Pulse.rate_cont p.h).intervalIntegrable a b)
theorem phase_step (u : ℝ) : p.phase (u+p.length)=p.phase u+π:=by
  apply (Pulse.clock_mono p.h).injective
  rw [phase,phase,Pulse.clock_inverse,p.half_clock,Pulse.clock_inverse,length,mul_add,mul_div_cancel₀ _ p.rate_pos.ne']
theorem radial_periodic : Function.Periodic p.z p.length := by
  intro u
  rw [z,z,p.phase_step]
  simp [Pulse.speed,Pulse.radicand,Real.sin_add_pi]

end Params
end AdS5CFT4.Perturbative.FiniteMagnon
#print axioms AdS5CFT4.Perturbative.FiniteMagnon.Params.first_integral
#print axioms AdS5CFT4.Perturbative.FiniteMagnon.Params.z_acc
#print axioms AdS5CFT4.Perturbative.FiniteMagnon.Params.radial_periodic
