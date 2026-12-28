import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
/-! Genuine local late-time Bjorken temperature solution. With
x=τ^(−2/3), Y=τ^(1/3)T, the second-gradient nonlinear temperature
equation becomes the nonsingular ODE Y'=-A-Bx/Y at x=0,Y=Λ>0.
Picard-Lindelöf constructs an actual positive solution. The quadratic
late-time coefficient is a true asymptotic limit, not a formal series. -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
open Real Set Filter
open scoped Topology
def lateA:ℝ:=1/(6*Real.pi)
def lateB:ℝ:=(1-Real.log 2)/(18*Real.pi^2)
def lateRHS (x Y:ℝ):ℝ:= -lateA-lateB*x/Y
def lateVector (P:ℝ×ℝ):ℝ×ℝ:=(1,lateRHS P.1 P.2)
theorem lateVector_smooth {L:ℝ} (h:0<L):ContDiffAt ℝ 1 lateVector (0,L):=by
  unfold lateVector lateRHS
  exact contDiffAt_const.prodMk (contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_fst).div contDiffAt_snd h.ne'))
theorem late_solution_exists {L:ℝ} (h:0<L):
    ∃Y:ℝ→ℝ,Y 0=L ∧ ∃δ:ℝ,0<δ ∧ ∀x∈Ioo (-δ) δ,0<Y x ∧ HasDerivAt Y (lateRHS x (Y x)) x:=by
  obtain ⟨α,A,ε,ep,D⟩:=(lateVector_smooth h).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have d(t:ℝ) (ht:t∈Ioo (-ε) ε):HasDerivAt α (lateVector (α t)) t:=D t (by simpa using ht)
  have F(t:ℝ) (ht:t∈Ioo (-ε) ε):HasDerivAt (fun x=>(α x).1) 1 t:=by
    simpa [lateVector] using (d t ht).hasFDerivAt.fst.hasDerivAt
  have R:EqOn (fun x=>(α x).1) (fun x:ℝ=>x) (Ioo (-ε) ε):=by
    apply isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
      (fun t ht=>(F t ht).differentiableAt.differentiableWithinAt)
      differentiableOn_id
    · intro t ht;rw [(F t ht).deriv];simp
    · exact (show (0:ℝ)∈Ioo (-ε) ε from ⟨by linarith,ep⟩)
    · exact congrArg Prod.fst A
  let Y:ℝ→ℝ:=fun x=>(α x).2
  have Y0:Y 0=L:=congrArg Prod.snd A
  have G(t:ℝ) (ht:t∈Ioo (-ε) ε):HasDerivAt Y (lateRHS t (Y t)) t:=by
    have E:HasDerivAt Y (lateRHS (α t).1 (Y t)) t:=by
      simpa [Y,lateVector] using (d t ht).hasFDerivAt.snd.hasDerivAt
    have r:(α t).1=t:=R ht
    simpa only [r] using E
  have C:ContinuousAt Y 0:=(G 0 ⟨by linarith,ep⟩).continuousAt
  have P:∀ᶠ x in 𝓝 (0:ℝ),0<Y x:=C.tendsto.eventually (Ioi_mem_nhds (by rw [Y0];exact h))
  obtain ⟨r,rp,S⟩:=Metric.eventually_nhds_iff.mp P
  let δ:=min ε r
  have dp:0<δ:=lt_min ep rp
  refine ⟨Y,Y0,δ,dp,?_⟩
  intro x hx
  have A0:x∈Ioo (-ε) ε:=⟨by linarith [min_le_left ε r,hx.1],hx.2.trans_le (min_le_left _ _)⟩
  have X:dist x 0<r:=by rw [Real.dist_eq,sub_zero,abs_lt];constructor<;>linarith [min_le_right ε r,hx.1,hx.2]
  exact ⟨S X,G x A0⟩
theorem late_first_coefficient {L:ℝ} {Y:ℝ→ℝ} (Y0:Y 0=L) {δ:ℝ} (dp:0<δ)
    (D:∀x∈Ioo (-δ) δ,0<Y x ∧ HasDerivAt Y (lateRHS x (Y x)) x):
    HasDerivAt Y (-lateA) 0:=by
  have A:=(D 0 ⟨by linarith,dp⟩).2
  simpa [lateRHS] using A
theorem late_second_coefficient {L:ℝ} (h:0<L) {Y:ℝ→ℝ} (Y0:Y 0=L) {δ:ℝ} (dp:0<δ)
    (D:∀x∈Ioo (-δ) δ,0<Y x ∧ HasDerivAt Y (lateRHS x (Y x)) x):
    Tendsto (fun x:ℝ=>(Y x-L+lateA*x)/x^2) (𝓝[>] (0:ℝ))
      (𝓝 (-(1-Real.log 2)/(36*Real.pi^2*L))) :=by
  have C:Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 L):=by
    have A:=(late_first_coefficient Y0 dp D).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    rw [Y0] at A;exact A
  have X:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have f:Tendsto (fun x:ℝ=>Y x-L+lateA*x) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [sub_self,mul_zero,add_zero] using (C.sub_const L).add (X.const_mul lateA)
  have g:Tendsto (fun x:ℝ=>x^2) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa using X.pow 2
  have dF(x:ℝ) (hx:x∈Ioo (0:ℝ) δ):
    HasDerivAt (fun t=>Y t-L+lateA*t) (-lateB*x/Y x) x:=by
    apply (((D x ⟨by linarith [hx.1],hx.2⟩).2.sub_const L).add ((hasDerivAt_id' x).const_mul lateA)).congr_deriv
    unfold lateRHS;ring
  have dG(x:ℝ) (hx:x∈Ioo (0:ℝ) δ):HasDerivAt (fun t:ℝ=>t^2) (2*x) x:=by simpa using hasDerivAt_pow 2 x
  have B:Tendsto (fun x:ℝ=> -lateB/(2*Y x)) (𝓝[>] (0:ℝ)) (𝓝 (-(1-Real.log 2)/(36*Real.pi^2*L))):=by
    have V:Tendsto (fun x:ℝ=> -lateB/(2*Y x)) (𝓝[>] (0:ℝ)) (𝓝 (-lateB/(2*L))):=
      (tendsto_const_nhds (x:= -lateB)).div (C.const_mul 2) (mul_ne_zero (by norm_num) h.ne')
    convert V using 1
    unfold lateB;ring
  have Q:Tendsto (fun x:ℝ=>(-lateB*x/Y x)/(2*x)) (𝓝[>] (0:ℝ)) (𝓝 (-(1-Real.log 2)/(36*Real.pi^2*L))):=by
    apply B.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds dp)] with x (hx:0<x) hδ
    have n:(Y x)≠0:=(D x ⟨by linarith,hδ⟩).1.ne'
    field_simp [hx.ne',n] <;> ring
  exact HasDerivAt.lhopital_zero_right_on_Ioo dp dF dG (fun x hx=>mul_ne_zero (by norm_num) hx.1.ne') f g Q
#print axioms late_solution_exists
#print axioms late_second_coefficient
end AdS5CFT4.Gauge.Bjorken
