import AdS5CFT4.Gauge.TwistedIRVectorForms
/-! Original exterior equations of the equal magnetic STU product:
d(*F_i)+F_j∧F_k=0 in the previously checked oriented Cartan IIB
sign convention. Fixed internal field, homogeneous external
A_t(r),A_x(r). The perturbation has no O(ε) metric/scalar
backreaction from the orthogonal external/internal blocks.
Here the actual signed four-form slots are independently evaluated. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.IR.Vector
open Real Filter Set
open scoped BigOperators Topology
def profile(L a:ℝ)(u v:ℝ→ℝ)(r y:ℝ)(i j k:Fin 5):ℝ:=
    hodge L r y (u r) (v r) (-L*a/y^2) i j k
theorem actual_profile_components {L y:ℝ}(hl:0<L)(hy:0<y)(a r:ℝ)(u v:ℝ→ℝ):
    profile L a u v r y 0 1 2= -exp (2*A0 L r)*L*a/areaScale L∧
    profile L a u v r y 1 3 4= -areaScale L/y^2*v r∧
    profile L a u v r y 2 3 4= -areaScale L/y^2*u r∧
    profile L a u v r y 0 1 3=0∧profile L a u v r y 0 1 4=0∧
    profile L a u v r y 0 2 3=0∧profile L a u v r y 0 2 4=0∧
    profile L a u v r y 0 3 4=0∧profile L a u v r y 1 2 3=0∧profile L a u v r y 1 2 4=0:=by
  unfold profile
  obtain ⟨A,H,J,R⟩:=actual_hodge_components hl hy r (u r) (v r) (-L*a/y^2)
  refine ⟨?_,H,J,R⟩
  rw [A];field_simp [hy.ne',(Wpos hl).ne'] <;>ring
def dStar(L a:ℝ)(u v:ℝ→ℝ)(r y:ℝ)(i j k l:Fin 5):ℝ:=
    pder (ix i) (fun r y=>profile L a u v r y j k l) r y-
    pder (ix j) (fun r y=>profile L a u v r y i k l) r y+
    pder (ix k) (fun r y=>profile L a u v r y i j l) r y-
    pder (ix l) (fun r y=>profile L a u v r y i j k) r y
def wedge(L:ℝ)(a b u v U V y:ℝ)(i j k l:Fin 5):ℝ:=
    let F:=fun i j=>field u v (-L*a/y^2) (ix i) (ix j)
    let G:=fun i j=>field U V (-L*b/y^2) (ix i) (ix j)
    F i j*G k l-F i k*G j l+F i l*G j k+F k l*G i j-F j l*G i k+F j k*G i l
theorem actual_wedge_rows(L a b u v U V y:ℝ):
    wedge L a b u v U V y 0 1 3 4= -L/y^2*(b*u+a*U)∧
    wedge L a b u v U V y 0 2 3 4= -L/y^2*(b*v+a*V)∧
    wedge L a b u v U V y 0 1 2 3=0∧wedge L a b u v U V y 0 1 2 4=0∧
    wedge L a b u v U V y 1 2 3 4=0:=by
  norm_num [wedge,field,ix,eps] <;>repeat' constructor <;>ring
theorem actual_exterior_rows {L r y du dv:ℝ}{u v:ℝ→ℝ}(hl:0<L)(hy:0<y)(a:ℝ)
    (U:HasDerivAt u du r)(V:HasDerivAt v dv r):
    dStar L a u v r y 0 1 3 4= -areaScale L/y^2*dv∧
    dStar L a u v r y 0 2 3 4= -areaScale L/y^2*du∧
    dStar L a u v r y 0 1 2 3=0∧dStar L a u v r y 0 1 2 4=0∧
    dStar L a u v r y 1 2 3 4=0:=by
  have E1:(fun t=>profile L a u v t y 1 3 4)=(fun t=> -areaScale L/y^2*v t):=
    funext fun t=>(actual_profile_components hl hy a t u v).2.1
  have E2:(fun t=>profile L a u v t y 2 3 4)=(fun t=> -areaScale L/y^2*u t):=
    funext fun t=>(actual_profile_components hl hy a t u v).2.2.1
  have E3:(fun t=>profile L a u v t y 1 2 3)=(fun _=>0):=
    funext fun t=>(actual_profile_components hl hy a t u v).2.2.2.2.2.2.2.2.1
  have E4:(fun t=>profile L a u v t y 1 2 4)=(fun _=>0):=
    funext fun t=>(actual_profile_components hl hy a t u v).2.2.2.2.2.2.2.2.2
  have H0:(fun t=>profile L a u v r t 0 1 2)=ᶠ[𝓝 y] (fun _=>-exp (2*A0 L r)*L*a/areaScale L):=
    (eventually_gt_nhds hy).mono fun t ht=>(actual_profile_components hl ht a r u v).1
  have H1:(fun t=>profile L a u v r t 0 1 3)=ᶠ[𝓝 y] (fun _=>0):=
    (eventually_gt_nhds hy).mono fun t ht=>(actual_profile_components hl ht a r u v).2.2.2.1
  have H2:(fun t=>profile L a u v r t 0 2 3)=ᶠ[𝓝 y] (fun _=>0):=
    (eventually_gt_nhds hy).mono fun t ht=>(actual_profile_components hl ht a r u v).2.2.2.2.2.1
  have H3:(fun t=>profile L a u v r t 1 2 3)=ᶠ[𝓝 y] (fun _=>0):=
    (eventually_gt_nhds hy).mono fun t ht=>(actual_profile_components hl ht a r u v).2.2.2.2.2.2.2.2.1
  norm_num [dStar,pder,ix,E1,E2,E3,E4,(U.const_mul (-areaScale L/y^2)).deriv,(V.const_mul (-areaScale L/y^2)).deriv,
    ((hasDerivAt_const y _).congr_of_eventuallyEq H0).deriv,
    ((hasDerivAt_const y _).congr_of_eventuallyEq H1).deriv,
    ((hasDerivAt_const y _).congr_of_eventuallyEq H2).deriv,
    ((hasDerivAt_const y _).congr_of_eventuallyEq H3).deriv]
#print axioms actual_wedge_rows
#print axioms actual_exterior_rows
end AdS5CFT4.Gauge.TwistedMagnetic.IR.Vector
