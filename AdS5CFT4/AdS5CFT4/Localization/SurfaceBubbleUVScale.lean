import AdS5CFT4.Localization.SurfaceBubbleMaster
/-! Actual UV scaling of the original finite-source surface
bubbling master solution, with t=1/R and the reference
AdS3×S1 slicing of AdS5×S5. Rationalizing before removing the
cutoff is necessary because both terms in the original z cancel
at the source-subtracted leading order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS5CFT4.Localization.SurfaceBubbleUV
open SurfaceBubble

-- b is the projection of the transverse source position onto
-- the two-plane part of the unit six-dimensional direction.
def A(a b l c t:ℝ):ℝ:=1-2*b*t+(l+a^2+c^2)*t^2
def D(a b l c t:ℝ):ℝ:=(A a b l c t)^2-4*a^2*c^2*t^2*(1+t^2)
def S(a b l c t:ℝ):ℝ:=sqrt (D a b l c t)
def kernel(a b l c t:ℝ):ℝ:=2*a^2/(S a b l c t*(A a b l c t+S a b l c t))

def physicalU(X Y vx vy t:ℝ):ℝ:=(vx/t-X)^2+(vy/t-Y)^2
def physicalY(c t:ℝ):ℝ:=c*sqrt (1+t^2)/t

theorem scaledA(a X Y vx vy c t:ℝ)(T:t ≠ 0)(U:vx^2+vy^2+c^2=1):
    t^2*bigA a (physicalU X Y vx vy t) (physicalY c t)=
      A a (vx*X+vy*Y) (X^2+Y^2) c t:=by
  unfold bigA physicalU physicalY A
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity : 0≤1+t^2)]
  field_simp [T]
  linear_combination U

theorem scaledD(a X Y vx vy c t:ℝ)(T:t ≠ 0)(U:vx^2+vy^2+c^2=1):
    t^4*disc a (physicalU X Y vx vy t) (physicalY c t)=
      D a (vx*X+vy*Y) (X^2+Y^2) c t:=by
  unfold disc D
  rw [←scaledA a X Y vx vy c t T U]
  unfold physicalY
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity : 0≤1+t^2)]
  field_simp [T] <;> ring

theorem scaledRoot(a X Y vx vy c t:ℝ)(T:t ≠ 0)(U:vx^2+vy^2+c^2=1)
    (H:0<D a (vx*X+vy*Y) (X^2+Y^2) c t):
    t^2*root a (physicalU X Y vx vy t) (physicalY c t)=
      S a (vx*X+vy*Y) (X^2+Y^2) c t:=by
  unfold S root
  rw [←scaledD a X Y vx vy c t T U,sqrt_mul (by positivity),show t^4=(t^2)^2 by ring,sqrt_sq (sq_nonneg t)]

theorem kernel_cont(a b l c:ℝ):ContinuousAt (kernel a b l c) 0:=by
  unfold kernel
  have H:Continuous (S a b l c):=by unfold S D A;fun_prop
  apply continuousAt_const.div
  · apply H.continuousAt.mul
    apply (show Continuous (A a b l c) by unfold A;fun_prop).continuousAt.add H.continuousAt
  · change S a b l c 0*(A a b l c 0+S a b l c 0) ≠ 0
    norm_num [S,D,A]

theorem kernel_zero(a b l c:ℝ):kernel a b l c 0=a^2:=by norm_num [kernel,S,D,A] <;> ring

theorem localPositive(a b l c:ℝ):
    ∀ᶠt:ℝ in 𝓝 0,0<D a b l c t ∧ 0<A a b l c t:=by
  have E:Continuous (D a b l c):=by unfold D A;fun_prop
  have F:Continuous (A a b l c):=by unfold A;fun_prop
  have P:D a b l c 0=1:=by norm_num [D,A]
  have Q:A a b l c 0=1:=by norm_num [A]
  exact (E.continuousAt.eventually (Ioi_mem_nhds (show 0<D a b l c 0 by rw [P];norm_num))).and
    (F.continuousAt.eventually (Ioi_mem_nhds (show 0<A a b l c 0 by rw [Q];norm_num)))

theorem actual_scaled_source(a X Y vx vy c t:ℝ)(T:t ≠ 0)(C:0<c)(U:vx^2+vy^2+c^2=1)
    (P:0<D a (vx*X+vy*Y) (X^2+Y^2) c t)(Q:0<A a (vx*X+vy*Y) (X^2+Y^2) c t):
    source a (physicalU X Y vx vy t) (physicalY c t)/(physicalY c t)^2=
      t^4*kernel a (vx*X+vy*Y) (X^2+Y^2) c t:=by
  let b:=vx*X+vy*Y
  let l:=X^2+Y^2
  have K:0<S a b l c t:=sqrt_pos.mpr P
  have J:0<A a b l c t+S a b l c t:=add_pos Q K
  have E:S a b l c t^2=D a b l c t:=sq_sqrt P.le
  have F:(physicalY c t)^2=c^2*(1+t^2)/t^2:=by
    unfold physicalY
    rw [div_pow,mul_pow,sq_sqrt (by positivity)]
  have H0:bigA a (physicalU X Y vx vy t) (physicalY c t)=A a b l c t/t^2:=by
    apply (eq_div_iff (pow_ne_zero _ T)).2
    rw [mul_comm];exact scaledA a X Y vx vy c t T U
  have H1:root a (physicalU X Y vx vy t) (physicalY c t)=S a b l c t/t^2:=by
    apply (eq_div_iff (pow_ne_zero _ T)).2
    rw [mul_comm];exact scaledRoot a X Y vx vy c t T U P
  unfold source
  rw [H0,H1,F]
  change _=t^4*(2*a^2/(S a b l c t*(A a b l c t+S a b l c t)))
  have CF:1+t^2 ≠ 0:=by positivity
  field_simp [T,C.ne',CF,K.ne',J.ne']
  unfold D at E
  linear_combination -E

#print axioms scaledD
#print axioms actual_scaled_source
end AdS5CFT4.Localization.SurfaceBubbleUV
