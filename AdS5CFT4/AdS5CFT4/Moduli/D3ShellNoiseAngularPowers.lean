import AdS5CFT4.Moduli.D3ShellAngular
/-! Exact positive-radius angular inverse-power moments for the
squared six-dimensional Green kernel. The recurrence is derived
from a genuine integration by parts on the full angular circle,
not from a formal differentiation under an integral sign. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.Shell.Noise
open Real Set MeasureTheory Filter LLM
open scoped Topology Interval

def circleMoment(a b:ℝ)(k:ℕ):ℝ:=∫θ in (0:ℝ)..2*π,(denAngle a b θ)⁻¹^k

theorem angular_cont {a b:ℝ}(hb:0≤b)(ab:b<a)(k:ℕ):
    Continuous (fun θ=>(denAngle a b θ)⁻¹^k):=by
  have D:Continuous (denAngle a b):=by unfold denAngle;fun_prop
  exact (D.inv₀ (fun θ=>(angle_positive hb ab θ).ne')).pow k

theorem moment_one {a b d:ℝ}(hb:0≤b)(ab:b<a)(dp:0<d)(sq:d^2=a^2-b^2):
    circleMoment a b 1=2*π/d:=by
  simpa [circleMoment] using inv_angular hb ab dp sq

theorem moment_two {a b d:ℝ}(hb:0≤b)(ab:b<a)(dp:0<d)(sq:d^2=a^2-b^2):
    circleMoment a b 2=2*π*a/d^3:=by
  have E(θ:ℝ):((denAngle a b θ)⁻¹)^2=1/(denAngle a b θ)^2:=by rw [inv_pow];ring
  simpa only [circleMoment,E] using (squared_angular hb ab dp sq).1

def primitive(a b:ℝ)(k:ℕ)(θ:ℝ):ℝ:=sin θ/(denAngle a b θ)^k

theorem primitive_jet {a b:ℝ}(hb:0≤b)(ab:b<a)(k:ℕ)(θ:ℝ):
    HasDerivAt (primitive a b (k+1))
      (cos θ/(denAngle a b θ)^(k+1)-
        (k+1:ℕ)*b*sin θ^2/(denAngle a b θ)^(k+2)) θ:=by
  have D:HasDerivAt (denAngle a b) (b*sin θ) θ:=by
    unfold denAngle
    convert ((hasDerivAt_cos θ).const_mul b).const_sub a using 1 <;>ring
  have E:=((D.fun_pow (k+1)))
  have H:=((hasDerivAt_sin θ).div E (pow_ne_zero _ (angle_positive hb ab θ).ne'))
  apply H.congr_deriv
  simp only [Nat.add_sub_cancel, Nat.cast_add,Nat.cast_one]
  rw [show k+2=k+1+1 by omega,pow_succ]
  field_simp [(angle_positive hb ab θ).ne']
  ring

theorem moment_recurrence {a b d:ℝ}(bp:0<b)(ab:b<a)(dp:0<d)(sq:d^2=a^2-b^2)(k:ℕ):
    ((k+1:ℕ):ℝ)*d^2*circleMoment a b (k+2)=
      (2*(k:ℝ)+1)*a*circleMoment a b (k+1)-(k:ℝ)*circleMoment a b k:=by
  let D:=denAngle a b
  let drv:ℝ→ℝ:=fun θ=>cos θ/(D θ)^(k+1)-((k+1:ℕ):ℝ)*b*sin θ^2/(D θ)^(k+2)
  have DC:Continuous D:=by unfold D denAngle;fun_prop
  have dn:∀θ,D θ≠0:=fun θ=>(angle_positive bp.le ab θ).ne'
  have C:Continuous drv:=by
    unfold drv
    fun_prop (disch:=exact fun θ=>pow_ne_zero _ (dn θ))
  have J:∀θ,HasDerivAt (primitive a b (k+1)) (drv θ) θ:=primitive_jet bp.le ab k
  have I:(∫θ in (0:ℝ)..2*π,drv θ)=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=primitive a b (k+1)) (fun θ _=>J θ) (C.intervalIntegrable _ _)]
    simp [primitive,Real.sin_two_mul]
  have eq(θ:ℝ):b*drv θ=
      ((k+1:ℕ):ℝ)*d^2*((D θ)⁻¹)^(k+2)-
      (2*(k:ℝ)+1)*a*((D θ)⁻¹)^(k+1)+(k:ℝ)*((D θ)⁻¹)^k:=by
    unfold drv
    have e:b^2*sin θ^2= -d^2+2*a*D θ-(D θ)^2:=by
      dsimp [D,denAngle]
      nlinarith only [sq,congrArg (fun x:ℝ=>b^2*x) (sin_sq_add_cos_sq θ)]
    have h:b*cos θ=a-D θ:=by unfold D denAngle;ring
    have W:b*(cos θ/(D θ)^(k+1)-((k+1:ℕ):ℝ)*b*sin θ^2/(D θ)^(k+2))=
        ((b*cos θ)*D θ-((k+1:ℕ):ℝ)*(b^2*sin θ^2))/(D θ)^(k+2):=by
      rw [pow_add (D θ) k 1,pow_add (D θ) k 2,pow_one]
      field_simp [dn θ] <;>ring
    rw [W,h,e]
    simp_rw [inv_pow]
    rw [pow_add (D θ) k 2,pow_add (D θ) k 1,pow_one]
    field_simp [dn θ]
    push_cast
    ring
  have R:(∫θ in (0:ℝ)..2*π,b*drv θ)=
    ∫θ in (0:ℝ)..2*π,((k+1:ℕ):ℝ)*d^2*((D θ)⁻¹)^(k+2)-
      (2*(k:ℝ)+1)*a*((D θ)⁻¹)^(k+1)+(k:ℝ)*((D θ)⁻¹)^k:=by simp_rw [eq]
  have p:= (angular_cont bp.le ab (k+2)).const_mul (((k+1:ℕ):ℝ)*d^2)
  have q:= (angular_cont bp.le ab (k+1)).const_mul ((2*(k:ℝ)+1)*a)
  have r:= (angular_cont bp.le ab k).const_mul (k:ℝ)
  dsimp [D] at R
  rw [intervalIntegral.integral_const_mul,I,mul_zero] at R
  have pq:IntervalIntegrable
      (fun θ=>((k+1:ℕ):ℝ)*d^2*((denAngle a b θ)⁻¹)^(k+2)-
      (2*(k:ℝ)+1)*a*((denAngle a b θ)⁻¹)^(k+1)) volume 0 (2*π):=
    (p.sub q).intervalIntegrable ..
  rw [intervalIntegral.integral_add pq (r.intervalIntegrable 0 (2*π)),
    intervalIntegral.integral_sub (p.intervalIntegrable 0 (2*π)) (q.intervalIntegrable 0 (2*π)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at R
  change 0=((k+1:ℕ):ℝ)*d^2*circleMoment a b (k+2)-
    (2*(k:ℝ)+1)*a*circleMoment a b (k+1)+(k:ℝ)*circleMoment a b k at R
  linarith

theorem moment_three {a b d:ℝ}(bp:0<b)(ab:b<a)(dp:0<d)(sq:d^2=a^2-b^2):
    circleMoment a b 3=π*(2*a^2+b^2)/d^5:=by
  have H:=moment_recurrence bp ab dp sq 1
  norm_num at H
  rw [moment_two bp.le ab dp sq,moment_one bp.le ab dp sq] at H
  field_simp [dp.ne'] at H ⊢
  linear_combination (norm:=ring_nf) H-π*sq

theorem moment_four {a b d:ℝ}(bp:0<b)(ab:b<a)(dp:0<d)(sq:d^2=a^2-b^2):
    circleMoment a b 4=π*a*(2*a^2+3*b^2)/d^7:=by
  have H:=moment_recurrence bp ab dp sq 2
  norm_num at H
  rw [moment_three bp ab dp sq,moment_two bp.le ab dp sq] at H
  field_simp [dp.ne'] at H ⊢
  linear_combination (norm:=ring_nf) H/3-4*π*a*sq/3

#print axioms primitive_jet
#print axioms moment_recurrence
#print axioms moment_three
#print axioms moment_four
end AdS5CFT4.Moduli.Multi.Shell.Noise
