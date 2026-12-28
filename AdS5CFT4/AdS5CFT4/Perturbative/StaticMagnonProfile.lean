import AdS5CFT4.Perturbative.PulsatingOrbit
/-! # True p=π stationary finite-size string in the smooth embedded S²
Use a signed equatorial radius r=k sin ξ, z=√(1−k² sin² ξ), 0<k<1,
ξ=clock⁻¹(σ/k). X=(r cos(τ/k),r sin(τ/k),z) has a genuine half-period
azimuthal π twist, smooth through r=0 where an unsigned polar chart
fails. Verify actual derivatives, Virasoro and constrained sphere EOM.
The classical conformal-gauge R×S² action is the existing physical input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StaticMagnon
open Real Set Filter
open scoped Topology

structure Modulus where
  k:ℝ
  pos:0<k
  lt_one:k<1
namespace Modulus
variable (p:Modulus)

theorem hs:p.k^2<(1:ℝ)^2:=by nlinarith [mul_pos p.pos (sub_pos.mpr p.lt_one)]
def Z(q:ℝ):ℝ:=Pulse.speed 1 p.k q
theorem Z_pos(q:ℝ):0<p.Z q:=Pulse.speed_pos p.hs q
theorem Z_sq(q:ℝ):p.Z q^2=1-p.k^2*sin q^2:=by rw [Z,Pulse.speed_sq p.hs,Pulse.radicand];norm_num
def phase(s:ℝ):ℝ:=Pulse.angle p.hs ((1/p.k)*s)
def r(s:ℝ):ℝ:=p.k*sin (p.phase s)
def z(s:ℝ):ℝ:=p.Z (p.phase s)
def dr(s:ℝ):ℝ:=p.z s*cos (p.phase s)
def dz(s:ℝ):ℝ:= -p.r s*cos (p.phase s)

theorem phase_jet(s:ℝ):HasDerivAt p.phase (p.z s*(1/p.k)) s:=by
  have A:HasDerivAt (fun x:ℝ=>(1/p.k)*x) (1/p.k) s:=by
    simpa using (hasDerivAt_id s).const_mul (1/p.k)
  exact (Pulse.angle_jet p.hs _).comp s A

theorem circle(s:ℝ):p.r s^2+p.z s^2=1:=by
  rw [r,z,p.Z_sq]
  ring
theorem r_jet(s:ℝ):HasDerivAt p.r (p.dr s) s:=by
  have A:=((p.phase_jet s).sin.const_mul p.k)
  have E:p.k*(cos (p.phase s)*(p.z s*(1/p.k)))=p.dr s:=by
    unfold dr;field_simp [p.pos.ne'] <;>ring
  rw [E] at A
  exact A
theorem z_jet(s:ℝ):HasDerivAt p.z (p.dz s) s:=by
  have A:=(Pulse.speed_jet p.hs (p.phase s)).comp s (p.phase_jet s)
  have E: -p.k^2*sin (p.phase s)*cos (p.phase s)/Pulse.speed 1 p.k (p.phase s)*(p.z s*(1/p.k))=p.dz s:=by
    unfold dz r z Z
    field_simp [p.pos.ne',(Pulse.speed_pos p.hs _).ne'] <;>ring
  rw [E] at A
  exact A

theorem dr_jet(s:ℝ):HasDerivAt p.dr ( -p.r s*cos (p.phase s)^2-p.r s*p.z s^2/p.k^2) s:=by
  have A:=(p.z_jet s).mul (p.phase_jet s).cos
  convert A using 1
  · rfl
  · unfold dz r
    field_simp [p.pos.ne'] <;>ring
theorem dz_jet(s:ℝ):HasDerivAt p.dz ( -p.z s*cos (p.phase s)^2+p.z s*p.r s^2/p.k^2) s:=by
  have A:=((p.r_jet s).mul (p.phase_jet s).cos).neg
  convert A using 1
  · funext t;unfold dz;simp [Pi.mul_apply]
  · unfold dr r
    field_simp [p.pos.ne'] <;>ring

def X(t s:ℝ):Fin 3→ℝ:=![p.r s*cos (t/p.k),p.r s*sin (t/p.k),p.z s]
def Xt(t s:ℝ):Fin 3→ℝ:=![-p.r s*sin (t/p.k)/p.k,p.r s*cos (t/p.k)/p.k,0]
def Xs(t s:ℝ):Fin 3→ℝ:=![p.dr s*cos (t/p.k),p.dr s*sin (t/p.k),p.dz s]
def dot(v w:Fin 3→ℝ):ℝ:=∑i,v i*w i

theorem embedding_unit(t s:ℝ):dot (p.X t s) (p.X t s)=1:=by
  simp [dot,X,Fin.sum_univ_three]
  have C:=p.circle s
  linear_combination p.r s^2*Real.sin_sq_add_cos_sq (t/p.k)+C
theorem spatial_norm(t s:ℝ):dot (p.Xs t s) (p.Xs t s)=cos (p.phase s)^2:=by
  simp [dot,Xs,Fin.sum_univ_three,dr,dz]
  have C:=p.circle s
  linear_combination p.z s^2*cos (p.phase s)^2*Real.sin_sq_add_cos_sq (t/p.k)+
    cos (p.phase s)^2*C

theorem time_norm(t s:ℝ):dot (p.Xt t s) (p.Xt t s)=sin (p.phase s)^2:=by
  simp [dot,Xt,Fin.sum_univ_three,r]
  field_simp [p.pos.ne'] <;>
    linear_combination sin (p.phase s)^2*Real.sin_sq_add_cos_sq (t/p.k)
theorem cross_zero(t s:ℝ):dot (p.Xt t s) (p.Xs t s)=0:=by
  simp [dot,Xt,Xs,Fin.sum_univ_three]
  ring
theorem Virasoro(t s:ℝ):dot (p.Xt t s) (p.Xs t s)=0∧
    dot (p.Xt t s) (p.Xt t s)+dot (p.Xs t s) (p.Xs t s)=1:=by
  rw [p.cross_zero,p.time_norm,p.spatial_norm,Real.sin_sq_add_cos_sq]
  exact ⟨rfl,rfl⟩

/-- From the measured second derivatives, the radial and axial
coefficients of ∂τ²X−∂σ²X equal the constrained sigma-model source. -/
theorem radial_EOM(s:ℝ):
    -p.r s/p.k^2-(-p.r s*cos (p.phase s)^2-p.r s*p.z s^2/p.k^2)=
       (cos (p.phase s)^2-sin (p.phase s)^2)*p.r s:=by
  have C:=p.circle s
  rw [r] at C ⊢
  field_simp [p.pos.ne']
  linear_combination sin (p.phase s)*C
theorem axial_EOM(s:ℝ):
    -(-p.z s*cos (p.phase s)^2+p.z s*p.r s^2/p.k^2)=
      (cos (p.phase s)^2-sin (p.phase s)^2)*p.z s:=by
  rw [r]
  field_simp [p.pos.ne'] <;>ring

def length:=p.k*Pulse.clock 1 p.k π
theorem length_pos:0<p.length:=by
  have H:Pulse.clock 1 p.k 0<Pulse.clock 1 p.k π:=(Pulse.clock_mono p.hs) Real.pi_pos
  have J:0<Pulse.clock 1 p.k π:=by simpa [Pulse.clock] using H
  exact mul_pos p.pos J
theorem phase_zero:p.phase 0=0:=by
  apply (Pulse.clock_mono p.hs).injective
  rw [phase,mul_zero,Pulse.clock_inverse]
  simp [Pulse.clock]
theorem phase_end:p.phase p.length=π:=by
  apply (Pulse.clock_mono p.hs).injective
  rw [phase,Pulse.clock_inverse,length]
  field_simp [p.pos.ne']
theorem half_clock(q:ℝ):Pulse.clock 1 p.k (q+π)=Pulse.clock 1 p.k q+Pulse.clock 1 p.k π:=by
  have H:Function.Periodic (Pulse.clockRate 1 p.k) π:=fun q=>by simp [Pulse.clockRate,Pulse.speed,Pulse.radicand,Real.sin_add_pi]
  simpa [Pulse.clock] using H.intervalIntegral_add_eq_add 0 q (fun a b=>(Pulse.rate_cont p.hs).intervalIntegrable a b)
theorem phase_step(s:ℝ):p.phase (s+p.length)=p.phase s+π:=by
  apply (Pulse.clock_mono p.hs).injective
  rw [phase,phase,Pulse.clock_inverse,p.half_clock,Pulse.clock_inverse,length]
  field_simp [p.pos.ne'] <;>ring
theorem actual_twist(s t:ℝ):p.X t (s+p.length)=![ -(p.X t s 0),-(p.X t s 1),p.X t s 2]:=by
  have R:p.r (s+p.length)= -p.r s:=by rw [r,p.phase_step,Real.sin_add_pi,r];ring
  have Z:p.z (s+p.length)=p.z s:=by
    simp [z,Z,p.phase_step,Pulse.speed,Pulse.radicand,Real.sin_add_pi]
  funext i
  fin_cases i <;>simp [X,R,Z] <;>ring

end Modulus
end AdS5CFT4.Perturbative.StaticMagnon
#print axioms AdS5CFT4.Perturbative.StaticMagnon.Modulus.Virasoro
#print axioms AdS5CFT4.Perturbative.StaticMagnon.Modulus.radial_EOM
#print axioms AdS5CFT4.Perturbative.StaticMagnon.Modulus.actual_twist
