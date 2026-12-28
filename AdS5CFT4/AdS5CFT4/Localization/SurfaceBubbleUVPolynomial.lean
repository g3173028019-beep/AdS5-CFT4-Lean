import AdS5CFT4.Localization.SurfaceBubbleUVScale
/-! Exact polynomial residuals for the cubic asymptotic jet of
the actual scaled source. We keep the fourth-order remainder
explicit and do not use a guessed formal series. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.SurfaceBubbleUV

def v(a l c:ℝ):ℝ:=l+a^2+c^2
def h(a c:ℝ):ℝ:=a^2*c^2

def rootPoly(a b l c t:ℝ):ℝ:=
    A a b l c t-2*h a c*t^2-4*h a c*b*t^3
def rootRemainder(a b l c t:ℝ):ℝ:=
    4*h a c*((v a l c-h a c-4*b^2-1)+
      (2*b*v a l c-4*h a c*b)*t-4*h a c*b^2*t^2)

theorem root_residual(a b l c t:ℝ):
    D a b l c t-(rootPoly a b l c t)^2=t^4*rootRemainder a b l c t:=by
  simp only [D,A,rootPoly,rootRemainder,v,h]
  ring

def r1(b:ℝ):ℝ:= -4*b
def r2(a b l c:ℝ):ℝ:=4*b^2+2*v a l c-3*h a c
def r3(a b l c:ℝ):ℝ:= -4*b*v a l c
def denPoly(a b l c t:ℝ):ℝ:=
    1+r1 b*t+r2 a b l c*t^2+r3 a b l c*t^3
def denRemainder(a b l c t:ℝ):ℝ:=
    (v a l c)^2-3*h a c*v a l c+2*(h a c)^2+12*b^2*h a c+
      (8*b*(h a c)^2-6*b*h a c*v a l c)*t+8*b^2*(h a c)^2*t^2

theorem denominator_residual(a b l c t:ℝ):
    rootPoly a b l c t*(A a b l c t+rootPoly a b l c t)/2-
      denPoly a b l c t=t^4*denRemainder a b l c t:=by
  simp only [rootPoly,A,denPoly,denRemainder,v,h,r1,r2,r3]
  ring

def q1(b:ℝ):ℝ:=4*b
def q2(a b l c:ℝ):ℝ:=12*b^2-2*v a l c+3*h a c
def q3(a b l c:ℝ):ℝ:=32*b^3-12*b*v a l c+24*h a c*b
def Q(a b l c t:ℝ):ℝ:=1+q1 b*t+q2 a b l c*t^2+q3 a b l c*t^3
def invRemainder(a b l c t:ℝ):ℝ:=
    -(r1 b*q3 a b l c+r2 a b l c*q2 a b l c+r3 a b l c*q1 b+
      (r2 a b l c*q3 a b l c+r3 a b l c*q2 a b l c)*t+r3 a b l c*q3 a b l c*t^2)

theorem inverse_residual(a b l c t:ℝ):
    1-denPoly a b l c t*Q a b l c t=t^4*invRemainder a b l c t:=by
  simp only [denPoly,Q,invRemainder,r1,r2,r3,q1,q2,q3]
  ring

def denActual(a b l c t:ℝ):ℝ:=S a b l c t*(A a b l c t+S a b l c t)/2
def rootError(a b l c t:ℝ):ℝ:=rootRemainder a b l c t/(S a b l c t+rootPoly a b l c t)
def denError(a b l c t:ℝ):ℝ:=
    denRemainder a b l c t+
      rootError a b l c t*(A a b l c t+S a b l c t+rootPoly a b l c t)/2
def kernelError(a b l c t:ℝ):ℝ:=
    a^2*(invRemainder a b l c t-denError a b l c t*Q a b l c t)/denActual a b l c t

theorem rootError_cont(a b l c:ℝ):ContinuousAt (rootError a b l c) 0:=by
  unfold rootError
  apply (show Continuous (rootRemainder a b l c) by unfold rootRemainder;fun_prop).continuousAt.div
  · apply (show Continuous (S a b l c) by unfold S D A;fun_prop).continuousAt.add
    exact (show Continuous (rootPoly a b l c) by unfold rootPoly A;fun_prop).continuousAt
  · change S a b l c 0+rootPoly a b l c 0 ≠ 0
    norm_num [S,D,A,rootPoly]

theorem denActual_cont(a b l c:ℝ):Continuous (denActual a b l c):=by unfold denActual S D A;fun_prop

theorem denError_cont(a b l c:ℝ):ContinuousAt (denError a b l c) 0:=by
  unfold denError
  apply (show Continuous (denRemainder a b l c) by unfold denRemainder;fun_prop).continuousAt.add
  exact ((rootError_cont a b l c).mul (show Continuous (fun t:ℝ=>A a b l c t+S a b l c t+rootPoly a b l c t) by
    simp only [A,S,D,rootPoly];fun_prop).continuousAt).div_const 2

theorem kernelError_cont(a b l c:ℝ):ContinuousAt (kernelError a b l c) 0:=by
  unfold kernelError
  apply ContinuousAt.div
  · apply continuousAt_const.mul
    exact (show Continuous (invRemainder a b l c) by unfold invRemainder;fun_prop).continuousAt.sub
      ((denError_cont a b l c).mul (show Continuous (Q a b l c) by unfold Q;fun_prop).continuousAt)
  · exact (denActual_cont a b l c).continuousAt
  · change denActual a b l c 0 ≠ 0
    norm_num [denActual,S,D,A]

theorem exact_root(a b l c t:ℝ)(H:0<D a b l c t)(J:S a b l c t+rootPoly a b l c t ≠ 0):
    S a b l c t-rootPoly a b l c t=t^4*rootError a b l c t:=by
  have E:(S a b l c t)^2=D a b l c t:=by unfold S;exact sq_sqrt H.le
  unfold rootError
  field_simp [J]
  linear_combination E+root_residual a b l c t

theorem exact_den(a b l c t:ℝ)(H:0<D a b l c t)(J:S a b l c t+rootPoly a b l c t ≠ 0):
    denActual a b l c t-denPoly a b l c t=t^4*denError a b l c t:=by
  unfold denActual denError
  have E:=exact_root a b l c t H J
  have F:=denominator_residual a b l c t
  linear_combination (A a b l c t+S a b l c t+rootPoly a b l c t)/2*E+F

theorem exact_kernel(a b l c t:ℝ)(H:0<D a b l c t)(J:S a b l c t+rootPoly a b l c t ≠ 0)
    (K:denActual a b l c t ≠ 0):
    kernel a b l c t=a^2*Q a b l c t+t^4*kernelError a b l c t:=by
  have E:kernel a b l c t=a^2/denActual a b l c t:=by unfold kernel denActual;rw [div_div_eq_mul_div];ring
  rw [E]
  unfold kernelError
  field_simp [K]
  linear_combination a^2*inverse_residual a b l c t-
    a^2*Q a b l c t*exact_den a b l c t H J

theorem eventual_exact(a b l c:ℝ):
    ∀ᶠt:ℝ in 𝓝 0,kernel a b l c t=a^2*Q a b l c t+t^4*kernelError a b l c t:=by
  have C:Continuous (fun t:ℝ=>S a b l c t+rootPoly a b l c t):=by simp only [S,D,A,rootPoly];fun_prop
  have G:S a b l c 0+rootPoly a b l c 0 ≠ 0:=by norm_num [S,D,A,rootPoly]
  have F:∀ᶠt:ℝ in 𝓝 0,S a b l c t+rootPoly a b l c t ≠ 0:=
    C.continuousAt.eventually_ne G
  have L:∀ᶠt:ℝ in 𝓝 0,denActual a b l c t ≠ 0:=
    (denActual_cont a b l c).continuousAt.eventually_ne (by norm_num [denActual,S,D,A])
  filter_upwards [localPositive a b l c,F,L] with t H J K
  exact exact_kernel a b l c t H.1 J K

#print axioms exact_kernel
#print axioms kernelError_cont
#print axioms eventual_exact
end AdS5CFT4.Localization.SurfaceBubbleUV
