import AdS5CFT4.Perturbative.GKPFermionZeroMode

/-! Actual zero-frequency fundamental solutions, Wronskian and
periodic monodromy of the two quadratic GS fermion scalar channels.
A positive explicit period integral excludes a second periodic
solution at eigenvalue zero. This is not a formal determinant
factor or a claim about the regulated one-loop energy. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set MeasureTheory Filter
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

def invSq(p:Modulus)(s x:ℝ):ℝ:=exp (-2*s*rho p x)
def primitive(p:Modulus)(s x:ℝ):ℝ:=∫y in 0..x,invSq p s y
def secondWave(p:Modulus)(s x:ℝ):ℝ:=zeroWave p s x*primitive p s x
def secondVelocity(p:Modulus)(s x:ℝ):ℝ:=zeroVelocity p s x*primitive p s x+zeroWave p (-s) x

theorem invSq_cont(p:Modulus)(s:ℝ):Continuous (invSq p s):=
  continuous_exp.comp (continuous_const.mul (continuous_iff_continuousAt.mpr (fun x=>(actual_rho_jet p x).continuousAt)))

theorem inverse_wave_identity(p:Modulus)(s x:ℝ):
    zeroWave p s x*invSq p s x=zeroWave p (-s) x:=by
  unfold zeroWave invSq
  rw [←exp_add]
  congr 1
  ring

theorem opposite_wave_identity(p:Modulus)(s x:ℝ):zeroWave p s x*zeroWave p (-s) x=1:=by
  unfold zeroWave
  rw [←exp_add,show s*rho p x+(-s)*rho p x=0 by ring,exp_zero]

theorem primitive_jet(p:Modulus)(s x:ℝ):HasDerivAt (primitive p s) (invSq p s x) x:=by
  unfold primitive
  exact intervalIntegral.integral_hasDerivAt_right ((invSq_cont p s).intervalIntegrable 0 x)
    (invSq_cont p s).stronglyMeasurable.stronglyMeasurableAtFilter (invSq_cont p s).continuousAt

theorem second_wave_jet(p:Modulus)(s x:ℝ):HasDerivAt (secondWave p s) (secondVelocity p s x) x:=by
  have D:HasDerivAt (secondWave p s)
      (zeroVelocity p s x*primitive p s x+zeroWave p s x*invSq p s x) x:=
    (zero_wave_jet p s x).mul (primitive_jet p s x)
  rw [inverse_wave_identity] at D
  exact D

theorem second_wave_second(p:Modulus){s:ℝ}(S:s^2=1)(x:ℝ):
    HasDerivAt (secondVelocity p s) (fermionV p s x*secondWave p s x) x:=by
  have D:=((zero_wave_second p S x).mul (primitive_jet p s x)).add (zero_wave_jet p (-s) x)
  convert D using 1
  · funext y;rfl
  · unfold secondWave zeroVelocity
    rw [show s*radialVelocity p x*zeroWave p s x*invSq p s x=
      s*radialVelocity p x*(zeroWave p s x*invSq p s x) by ring,inverse_wave_identity]
    ring

theorem actual_wronskian(p:Modulus)(s x:ℝ):
    zeroWave p s x*secondVelocity p s x-zeroVelocity p s x*secondWave p s x=1:=by
  unfold secondVelocity secondWave
  calc _=zeroWave p s x*zeroWave p (-s) x:=by ring
       _=1:=opposite_wave_identity p s x

theorem monodromy_entry_pos(p:Modulus)(s:ℝ):0<primitive p s (2*π):=by
  unfold primitive
  exact intervalIntegral.integral_pos (by positivity [pi_pos]) (invSq_cont p s).continuousOn
    (fun _ _=>(exp_pos _).le) ⟨0,⟨le_rfl,by positivity [pi_pos]⟩,exp_pos _⟩

theorem second_wave_zero(p:Modulus)(s:ℝ):secondWave p s 0=0:=by simp [secondWave,primitive]
theorem second_velocity_zero(p:Modulus)(s:ℝ):secondVelocity p s 0=zeroWave p (-s) 0:=by
  simp [secondVelocity,primitive]

theorem actual_monodromy(p:Modulus)(s:ℝ):
    secondWave p s (2*π)=secondWave p s 0+primitive p s (2*π)*zeroWave p s 0 ∧
    secondVelocity p s (2*π)=secondVelocity p s 0+primitive p s (2*π)*zeroVelocity p s 0:=by
  have P:=zero_wave_period p s 0
  have Q:=zero_velocity_period p s 0
  have R:=zero_wave_period p (-s) 0
  rw [zero_add] at P Q R
  constructor
  · rw [second_wave_zero,secondWave,P]
    ring
  · rw [second_velocity_zero,secondVelocity,Q,R]
    ring

theorem constant_jet {f:ℝ→ℝ}(F:∀x,HasDerivAt f 0 x)(x:ℝ):f x=f 0:=by
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=x) (fun t _=>F t)
    (intervalIntegrable_const (c:=(0:ℝ)))
  simp at E
  exact sub_eq_zero.mp E.symm

theorem actual_periodic_zero_unique(p:Modulus){s:ℝ}(S:s^2=1){f v:ℝ→ℝ}
    (F:∀x,HasDerivAt f (v x) x)(D:∀x,HasDerivAt v (fermionV p s x*f x) x)
    (P:f (2*π)=f 0):∃c:ℝ,∀x,f x=c*zeroWave p s x:=by
  let W:ℝ→ℝ:=fun x=>zeroWave p s x*v x-zeroVelocity p s x*f x
  have W0:∀x,HasDerivAt W 0 x:=by
    intro x
    convert ((zero_wave_jet p s x).mul (D x)).sub ((zero_wave_second p S x).mul (F x)) using 1
    ring
  let g:ℝ→ℝ:=fun x=>f x*zeroWave p (-s) x
  have J:∀x,HasDerivAt g (W 0*invSq p s x) x:=by
    intro x
    have H:W x=W 0:=constant_jet W0 x
    rw [←H]
    convert (F x).mul (zero_wave_jet p (-s) x) using 1
    unfold W zeroVelocity
    rw [show (zeroWave p s x*v x-s*radialVelocity p x*zeroWave p s x*f x)*invSq p s x=
      (v x-s*radialVelocity p x*f x)*(zeroWave p s x*invSq p s x) by ring,inverse_wave_identity]
    ring
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=2*π) (fun x _=>J x)
    (((invSq_cont p s).const_mul (W 0)).intervalIntegrable _ _)
  have P0:=zero_wave_period p (-s) 0
  rw [zero_add] at P0
  have P1:g (2*π)=g 0:=by unfold g;rw [P,P0]
  rw [intervalIntegral.integral_const_mul,P1,sub_self] at E
  have M:W 0=0:=(mul_eq_zero.mp E).resolve_right (monodromy_entry_pos p s).ne'
  have G(x:ℝ):g x=g 0:=constant_jet (fun x=>by simpa only [M,zero_mul] using J x) x
  use g 0
  intro x
  rw [←G x]
  unfold g
  rw [mul_assoc,mul_comm (zeroWave p (-s) x),opposite_wave_identity,mul_one]

#print axioms second_wave_second
#print axioms actual_wronskian
#print axioms actual_monodromy
#print axioms actual_periodic_zero_unique
end AdS5CFT4.Perturbative.GKP.Lame
