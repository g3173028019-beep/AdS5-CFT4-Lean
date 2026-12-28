import AdS5CFT4.Gauge.R4CurrentLowRows
/-! Uniqueness of the *actual selected low-frequency coefficients*
on the whole radial interval, with boundary unit source and regular
RR mode. A possible homogeneous RR solution is excluded by its
positive radial energy, rather than silently dropping it. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Current
open Real Set Filter
open scoped Topology

theorem actual_f_jet (u:ℝ):HasDerivAt f (-2*u) u:=by
  convert (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_pow 2 u) using 1
  · rfl
  · ring

def energyWork (v w:ℝ→ℝ)(u:ℝ):ℝ:=f u*v u*w u
theorem homogeneous_rr_work {v w z:ℝ→ℝ} {u:ℝ}(hu:u∈Ioo (0:ℝ) 1)
    (V:HasDerivAt v (w u) u)(W:HasDerivAt w (z u) u)
    (eqn:rrOp u (v u) (w u) (z u)=0):
    HasDerivAt (energyWork v w) (f u*(w u)^2+6*(v u)^2/u^2) u:=by
  have E:=((actual_f_jet u).fun_mul V).fun_mul W
  convert E using 1
  · rfl
  · unfold rrOp at eqn
    have H:=congrArg (fun x:ℝ=>v u*x) eqn
    linear_combination -H

theorem homogeneous_rr_unique {v w z:ℝ→ℝ}
    (V:ContinuousOn v (Icc (0:ℝ) 1))(W:ContinuousOn w (Icc (0:ℝ) 1))
    (B:v 0=0)
    (dv:∀u∈Ioo (0:ℝ) 1,HasDerivAt v (w u) u)
    (dw:∀u∈Ioo (0:ℝ) 1,HasDerivAt w (z u) u)
    (eqn:∀u∈Ioo (0:ℝ) 1,rrOp u (v u) (w u) (z u)=0):
    ∀u∈Ioo (0:ℝ) 1,v u=0:=by
  have cF:Continuous f:=by unfold f;fun_prop
  have C:ContinuousOn (energyWork v w) (Icc (0:ℝ) 1):=
    (cF.continuousOn.mul V).mul W
  have M:MonotoneOn (energyWork v w) (Icc (0:ℝ) 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) C
    · intro u hu
      rw [interior_Icc] at hu
      exact (homogeneous_rr_work hu (dv u hu) (dw u hu) (eqn u hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(homogeneous_rr_work hu (dv u hu) (dw u hu) (eqn u hu)).deriv]
      have F:0<f u:=interior_f hu
      positivity
  have H0:energyWork v w 0=0:=by unfold energyWork;rw [B];ring
  have H1:energyWork v w 1=0:=by unfold energyWork f;ring
  have Z:∀u∈Icc (0:ℝ) 1,energyWork v w u=0:=by
    intro u hu
    have lo:=M (left_mem_Icc.mpr zero_le_one) hu hu.1
    have hi:=M hu (right_mem_Icc.mpr zero_le_one) hu.2
    rw [H0] at lo;rw [H1] at hi;linarith
  intro u hu
  have C':HasDerivAt (energyWork v w) 0 u:=by
    have he:(fun _ :ℝ=>0)=ᶠ[𝓝 u] energyWork v w:=by
      filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
      exact (Z x (Ioo_subset_Icc_self hx)).symm
    exact (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq he.symm
  have E: f u*(w u)^2+6*(v u)^2/u^2=0:=
    (homogeneous_rr_work hu (dv u hu) (dw u hu) (eqn u hu)).unique C'
  have n:0≤f u*(w u)^2:=mul_nonneg (interior_f hu).le (sq_nonneg _)
  have n2:0≤6*(v u)^2/u^2:=by positivity
  have D:6*(v u)^2/u^2=0:=by linarith
  exact (sq_eq_zero_iff.mp ((mul_eq_zero.mp
    ((div_eq_zero_iff.mp D).resolve_right (pow_ne_zero 2 hu.1.ne'))).resolve_left (by norm_num)))

/-- Among RR functions with regular endpoint first derivatives and
source-free boundary, the true explicit polynomial is unique. -/
theorem regular_rr_unique {C CD CDD:ℝ→ℝ}
    (V:ContinuousOn C (Icc (0:ℝ) 1))(W:ContinuousOn CD (Icc (0:ℝ) 1))
    (B:C 0=0)
    (dv:∀u∈Ioo (0:ℝ) 1,HasDerivAt C (CD u) u)
    (dw:∀u∈Ioo (0:ℝ) 1,HasDerivAt CD (CDD u) u)
    (eqn:∀u∈Ioo (0:ℝ) 1,rrOp u (C u) (CD u) (CDD u)=rrSrc u):
    ∀u∈Ioo (0:ℝ) 1,C u=rrSol u:=by
  have cv:Continuous rrSol:=by unfold rrSol;fun_prop
  have cw:Continuous rrD:=by unfold rrD;fun_prop
  have E:=homogeneous_rr_unique
    (v:=fun u=>C u-rrSol u ) (w:=fun u=>CD u-rrD u ) (z:=fun u=>CDD u-rrDD u)
    (V.sub cv.continuousOn) (W.sub cw.continuousOn)
    (by rw [B];norm_num [rrSol])
    (fun u hu=>(dv u hu).sub (actual_rr_jet u).1)
    (fun u hu=>(dw u hu).sub (actual_rr_jet u).2)
    (by
      intro u hu
      have r:=actual_rr_eq hu
      have E:deriv rrSol=rrD:=funext fun t=>(actual_rr_jet t).1.deriv
      rw [E,(actual_rr_jet u).2.deriv] at r
      have s:=eqn u hu
      unfold rrOp at *
      linear_combination s-r)
  intro u hu
  exact sub_eq_zero.mp (E u hu)
#print axioms homogeneous_rr_work
#print axioms homogeneous_rr_unique
#print axioms regular_rr_unique
end AdS5CFT4.Gauge.R4Current
