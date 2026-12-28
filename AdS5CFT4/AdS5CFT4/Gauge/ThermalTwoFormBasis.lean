import AdS5CFT4.Gauge.ThermalTwoFormCompact
/-! Complete solution space of the selected static homogeneous
compact topological two-form equation on 0<x<1. Two integration
constants are extracted by the true differential first integrals;
the log branch is not conjectured from a formal Frobenius series. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalTwoForm
open Real Filter Set
open scoped Topology

def logBranch(x:ℝ):ℝ:= -x-Real.log (1-x)
def W(U:ℝ→ℝ)(x:ℝ):ℝ:=(1-x)/x*(U x+x*deriv U x)
def wD(U:ℝ→ℝ)(x:ℝ):ℝ:=compactOp x (U x) (deriv U x) (deriv (deriv U) x)/x^2

theorem logBranch_jet {x:ℝ}(hx:x<1):HasDerivAt logBranch (x/(1-x)) x:=by
  have J:= (hasDerivAt_log (sub_pos.mpr hx).ne').comp x ((hasDerivAt_id' x).const_sub 1)
  convert (((hasDerivAt_id' x).neg).sub J) using 1
  · funext t;rfl
  · field_simp [(sub_pos.mpr hx).ne'] <;>ring

theorem true_W_jet (U:ℝ→ℝ){x:ℝ}(hx:0<x)(d1:DifferentiableAt ℝ U x)
    (d2:DifferentiableAt ℝ (deriv U) x):
    HasDerivAt (W U) (wD U x) x:=by
  have A:HasDerivAt (fun t:ℝ=>(1-t)/t) (-1/x^2) x:=by
    apply (((hasDerivAt_id' x).const_sub 1).fun_div (hasDerivAt_id' x) hx.ne').congr_deriv
    field_simp [hx.ne'] <;>ring
  have B:=d1.hasDerivAt.add ((hasDerivAt_id' x).fun_mul d2.hasDerivAt)
  apply (A.fun_mul B).congr_deriv
  unfold wD compactOp
  simp only [Pi.add_apply]
  field_simp [hx.ne'] <;>ring

structure Solution(U:ℝ→ℝ):Prop where
  d1:∀x∈Ioo (0:ℝ) 1,DifferentiableAt ℝ U x
  d2:∀x∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (deriv U) x
  eom:∀x∈Ioo (0:ℝ) 1,compactOp x (U x) (deriv U x) (deriv (deriv U) x)=0

theorem actual_basis (U:ℝ→ℝ)(h:Solution U):
    ∃c d:ℝ,∀x∈Ioo (0:ℝ) 1,x*U x=c+d*logBranch x:=by
  let d:=W U (1/2)
  have C:∀x∈Ioo (0:ℝ) 1,W U x=d:=by
    intro x hx
    apply isOpen_Ioo.is_const_of_deriv_eq_zero (s:=Ioo (0:ℝ) 1) isPreconnected_Ioo _ _ hx (by norm_num)
    · intro y hy;exact (true_W_jet U hy.1 (h.d1 y hy) (h.d2 y hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(true_W_jet U hy.1 (h.d1 y hy) (h.d2 y hy)).deriv]
      unfold wD;rw [h.eom y hy,zero_div];rfl
  let J:=fun x:ℝ=>x*U x-d*logBranch x
  have DJ:∀x∈Ioo (0:ℝ) 1,HasDerivAt J 0 x:=by
    intro x hx
    have Z:= C x hx
    unfold W at Z
    have E:U x+x*deriv U x=d*x/(1-x):=by
      field_simp [hx.1.ne',(sub_pos.mpr hx.2).ne'] at Z ⊢
      nlinarith
    have D:=(((hasDerivAt_id' x).fun_mul (h.d1 x hx).hasDerivAt).sub ((logBranch_jet hx.2).const_mul d))
    apply D.congr_deriv
    simp only [one_mul];rw [E];ring
  refine ⟨J (1/2),d,?_⟩
  intro x hx
  have H:J x=J (1/2):=
    isOpen_Ioo.is_const_of_deriv_eq_zero (s:=Ioo (0:ℝ) 1) isPreconnected_Ioo
      (fun y hy=>(DJ y hy).differentiableAt.differentiableWithinAt)
      (fun y hy=>(DJ y hy).deriv) hx (by norm_num)
  unfold J at H ⊢
  linarith

def mode1(x:ℝ):ℝ:=1/x
def mode2(x:ℝ):ℝ:=logBranch x/x
theorem mode1_jet {x:ℝ}(hx:0<x):HasDerivAt mode1 (-1/x^2) x:=by
  unfold mode1
  simpa [div_eq_mul_inv] using hasDerivAt_inv hx.ne'
theorem mode2_jet {x:ℝ}(hx:x∈Ioo (0:ℝ) 1):
    HasDerivAt mode2 (x/(1-x)/x-logBranch x/x^2) x:=by
  apply ((logBranch_jet hx.2).fun_div (hasDerivAt_id' x) hx.1.ne').congr_deriv
  field_simp [hx.1.ne',(sub_pos.mpr hx.2).ne'] <;>ring

theorem mode1_second {x:ℝ}(hx:0<x):DifferentiableAt ℝ (deriv mode1) x:=by
  have E:deriv mode1=ᶠ[𝓝 x](fun t=>-1/t^2):=
    (eventually_gt_nhds hx).mono (fun t ht=>(mode1_jet ht).deriv)
  have D:DifferentiableAt ℝ (fun t:ℝ=>-1/t^2) x:=
    ((differentiableAt_const (c:=(-1:ℝ))).div ((differentiableAt_id (𝕜:=ℝ) (x:=x)).pow 2) (pow_ne_zero 2 hx.ne'))
  exact D.congr_of_eventuallyEq E

theorem mode2_second {x:ℝ}(hx:x∈Ioo (0:ℝ) 1):DifferentiableAt ℝ (deriv mode2) x:=by
  have T:∀ᶠ t in 𝓝 x,t∈Ioo (0:ℝ) 1:=isOpen_Ioo.mem_nhds hx
  have E:deriv mode2=ᶠ[𝓝 x](fun t=>t/(1-t)/t-logBranch t/t^2):=
    T.mono (fun t ht=>(mode2_jet ht).deriv)
  have D:DifferentiableAt ℝ (fun t:ℝ=>t/(1-t)/t-logBranch t/t^2) x:=by
    exact ((differentiableAt_id.div ((differentiableAt_const _).sub differentiableAt_id) (sub_pos.mpr hx.2).ne').div
      differentiableAt_id hx.1.ne').sub ((logBranch_jet hx.2).differentiableAt.div
      ((differentiableAt_id (𝕜:=ℝ) (x:=x)).pow 2) (pow_ne_zero 2 hx.1.ne'))
  exact D.congr_of_eventuallyEq E

theorem measured_mode_W {x:ℝ}(hx:x∈Ioo (0:ℝ) 1):W mode1 x=0 ∧ W mode2 x=1:=by
  rw [W,W,(mode1_jet hx.1).deriv,(mode2_jet hx).deriv]
  unfold mode1 mode2
  constructor <;>field_simp [hx.1.ne',(sub_pos.mpr hx.2).ne'] <;>ring

theorem actual_modes :Solution mode1 ∧ Solution mode2:=by
  have m1(x:ℝ)(hx:x∈Ioo 0 1):HasDerivAt (W mode1) 0 x:=
    (hasDerivAt_const x 0).congr_of_eventuallyEq
      ((show ∀ᶠ t in 𝓝 x,t∈Ioo (0:ℝ) 1 from isOpen_Ioo.mem_nhds hx).mono (fun t ht=>(measured_mode_W ht).1))
  have m2(x:ℝ)(hx:x∈Ioo 0 1):HasDerivAt (W mode2) 0 x:=
    (hasDerivAt_const x 1).congr_of_eventuallyEq
      ((show ∀ᶠ t in 𝓝 x,t∈Ioo (0:ℝ) 1 from isOpen_Ioo.mem_nhds hx).mono (fun t ht=>(measured_mode_W ht).2))
  constructor
  · refine ⟨fun x hx=>(mode1_jet hx.1).differentiableAt,fun x hx=>mode1_second hx.1,?_⟩
    intro x hx
    have E: wD mode1 x=0:= (true_W_jet mode1 hx.1 (mode1_jet hx.1).differentiableAt (mode1_second hx.1)).unique (m1 x hx)
    unfold wD at E
    exact (div_eq_zero_iff.mp E).resolve_right (pow_ne_zero _ hx.1.ne')
  · refine ⟨fun x hx=>(mode2_jet hx).differentiableAt,fun x hx=>mode2_second hx,?_⟩
    intro x hx
    have E: wD mode2 x=0:= (true_W_jet mode2 hx.1 (mode2_jet hx).differentiableAt (mode2_second hx)).unique (m2 x hx)
    unfold wD at E
    exact (div_eq_zero_iff.mp E).resolve_right (pow_ne_zero _ hx.1.ne')
#print axioms true_W_jet
#print axioms actual_basis
#print axioms actual_modes
end AdS5CFT4.Gauge.ThermalTwoForm
