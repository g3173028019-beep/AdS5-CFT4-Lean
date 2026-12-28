import AdS5CFT4.Moduli.LocalizedSphere8
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! # Actual double positive-energy mass-shell chart in ten dimensions

For future timelike total momentum in its rest frame (Q,0),
p=(t,rω) with ω in the unit S⁸. The two on-shell constraints
are a=t²-r², b=(Q-t)²-r². Resolve them by a genuine invertible
radial chart; retain the transverse r⁸ volume Jacobian and derive
the exact determinant, rather than inserting a guessed density.

Physics input later: D'Hoker–Green arXiv:1906.01652 App C
Eqs (C.1)–(C.8) two-particle unitarity below massive thresholds.
Here only the original Lorentz mass-shell geometry is used.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.IIBCut
open Real Metric MeasureTheory Set Matrix
open AdS5CFT4.Moduli.Localized (Ambient9 Sphere8 sphere8Measure sphere8_area)
open scoped Matrix ENNReal

abbrev P10 := ℝ × Ambient9
def massSq (p:P10) : ℝ := p.1^2-‖p.2‖^2
def total (Q:ℝ) : P10 := (Q,0)
def onShell (Q:ℝ) (p:P10) : Prop :=
  0<p.1 ∧ 0<(total Q-p).1 ∧ massSq p=0 ∧ massSq (total Q-p)=0
def momentum (Q:ℝ)(ω:Sphere8):P10 := (Q/2,(Q/2) • ω.val)

theorem shell_iff_radius {Q:ℝ}(hq:0<Q)(p:P10):
    onShell Q p ↔ p.1=Q/2 ∧ ‖p.2‖=Q/2 := by
  unfold onShell massSq total
  simp only [Prod.fst_sub,Prod.snd_sub,zero_sub,norm_neg]
  constructor
  · rintro ⟨ht,hu,ha,hb⟩
    have H:Q*(Q-2*p.1)=0:=by nlinarith [ha,hb]
    have H:= (mul_eq_zero.mp H).resolve_left hq.ne'
    have e:p.1=Q/2:=by linarith
    rw [e] at ha
    exact ⟨e,(sq_eq_sq₀ (norm_nonneg p.2) (by positivity)).mp (by linarith [ha])⟩
  · rintro ⟨ht,hr⟩
    rw [ht,hr]
    refine ⟨by linarith,by linarith,by ring,?_⟩
    ring

theorem momentum_shell {Q:ℝ}(hq:0<Q)(ω:Sphere8):onShell Q (momentum Q ω):=by
  rw [shell_iff_radius hq]
  refine ⟨rfl,?_⟩
  simp only [momentum,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith:0<Q/2),
    mem_sphere_zero_iff_norm.mp ω.property,mul_one]

def shellVars (Q:ℝ) (x:ℝ×ℝ):ℝ×ℝ := (x.1^2-x.2^2,(Q-x.1)^2-x.2^2)
def source (Q:ℝ) : Set (ℝ×ℝ) := {x|0<x.1 ∧ x.1<Q ∧ 0<x.2}
def shellTime (Q:ℝ)(c:ℝ×ℝ):ℝ := (Q^2+c.1-c.2)/(2*Q)
def radSq (Q:ℝ)(c:ℝ×ℝ):ℝ := shellTime Q c^2-c.1
def shellInv (Q:ℝ)(c:ℝ×ℝ):ℝ×ℝ := (shellTime Q c,sqrt (radSq Q c))
def target (Q:ℝ) : Set (ℝ×ℝ) := {c|0<shellTime Q c ∧ shellTime Q c<Q ∧ 0<radSq Q c}

theorem source_meas (Q:ℝ):MeasurableSet (source Q):=by
  unfold source
  exact (measurableSet_lt (measurable_const (a:=(0:ℝ))) (measurable_fst (α:=ℝ) (β:=ℝ))).inter
    ((measurableSet_lt (measurable_fst (α:=ℝ) (β:=ℝ)) (measurable_const (a:=Q))).inter (measurableSet_lt (measurable_const (a:=(0:ℝ))) (measurable_snd (α:=ℝ) (β:=ℝ))))

theorem shellTime_vars {Q:ℝ}(hq:0<Q)(x:ℝ×ℝ):shellTime Q (shellVars Q x)=x.1:=by
  unfold shellTime shellVars
  dsimp
  field_simp [hq.ne'];ring

theorem radSq_vars {Q:ℝ}(hq:0<Q)(x:ℝ×ℝ):radSq Q (shellVars Q x)=x.2^2:=by
  rw [radSq,shellTime_vars hq]
  simp [shellVars]

theorem vars_target {Q:ℝ}(hq:0<Q){x:ℝ×ℝ}(hx:x∈source Q):shellVars Q x∈target Q:=by
  rcases hx with ⟨h1,h2,h3⟩
  exact ⟨by rwa [shellTime_vars hq],by rwa [shellTime_vars hq],by rw [radSq_vars hq]; positivity⟩

theorem inv_source {Q:ℝ}{c:ℝ×ℝ}(hc:c∈target Q):shellInv Q c∈source Q:=
  ⟨hc.1,hc.2.1,sqrt_pos.mpr hc.2.2⟩

theorem inv_vars {Q:ℝ}(hq:0<Q){x:ℝ×ℝ}(hx:x∈source Q):shellInv Q (shellVars Q x)=x:=by
  ext
  · exact shellTime_vars hq x
  · simp [shellInv,radSq_vars hq,Real.sqrt_sq hx.2.2.le]

theorem vars_inv {Q:ℝ}(hq:0<Q){c:ℝ×ℝ}(hc:c∈target Q):shellVars Q (shellInv Q c)=c:=by
  ext
  · change shellTime Q c^2-(sqrt (radSq Q c))^2=c.1
    rw [sq_sqrt hc.2.2.le,radSq]
    ring
  · change (Q-shellTime Q c)^2-(sqrt (radSq Q c))^2=c.2
    rw [sq_sqrt hc.2.2.le,radSq]
    unfold shellTime
    field_simp [hq.ne']
    ring

theorem shell_inj {Q:ℝ}(hq:0<Q):InjOn (shellVars Q) (source Q):=by
  intro x hx y hy e
  rw [←inv_vars hq hx,←inv_vars hq hy,e]

theorem zero_target {Q:ℝ}(hq:0<Q):(0:ℝ×ℝ)∈target Q:=by
  have e:shellTime Q (0:ℝ×ℝ)=Q/2:=by unfold shellTime;simp;field_simp [hq.ne']
  have p:0<Q/2:=by linarith
  refine ⟨by rwa [e],by rw [e];linarith,?_⟩
  simp [radSq,e,p.ne'];positivity

theorem inv_zero {Q:ℝ}(hq:0<Q):shellInv Q 0=(Q/2,Q/2):=by
  have p:0<Q/2:=by linarith
  have e:shellTime Q (0:ℝ×ℝ)=Q/2:=by unfold shellTime;simp;field_simp [hq.ne']
  simp [shellInv,radSq,e,sqrt_sq p.le]

def shellDeriv (Q:ℝ)(x:ℝ×ℝ):ℝ×ℝ →L[ℝ] ℝ×ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![2*x.1,-2*x.2;2*(x.1-Q),-2*x.2]).toContinuousLinearMap

theorem shell_jet (Q:ℝ)(x:ℝ×ℝ):HasFDerivAt (shellVars Q) (shellDeriv Q x) x:=by
  unfold shellDeriv shellVars
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have hx:HasFDerivAt (fun y:ℝ×ℝ=>y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x:=hasFDerivAt_fst
  have hy:HasFDerivAt (fun y:ℝ×ℝ=>y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x:=hasFDerivAt_snd
  convert! ((hx.pow 2).sub (hy.pow 2)).prodMk (((hx.const_sub Q).pow 2).sub (hy.pow 2)) using 2 <;>
    simp [smul_smul,sub_smul,sub_eq_add_neg,add_smul,neg_smul] <;> ext v <;> simp <;> ring

theorem det_shell (Q:ℝ)(x:ℝ×ℝ):(shellDeriv Q x).det= -4*Q*x.2:=by
  unfold shellDeriv
  simp only [LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]
  ring

theorem abs_det_shell {Q:ℝ}(hq:0<Q){x:ℝ×ℝ}(hx:x∈source Q):
    |(shellDeriv Q x).det|=4*Q*x.2:=by
  rw [det_shell,show -4*Q*x.2=-(4*Q*x.2) by ring,abs_neg,abs_of_pos (mul_pos (by positivity) hx.2.2)]

/-- Pushforward radial Lebesgue volume density through the two literal
mass-shell functions. It is evaluated at the shell center later. -/
def shellDensity (Q:ℝ)(c:ℝ×ℝ):ℝ := (shellInv Q c).2^7/(4*Q)
theorem density_pull {Q:ℝ}(hq:0<Q){x:ℝ×ℝ}(hx:x∈source Q):
    |(shellDeriv Q x).det| * shellDensity Q (shellVars Q x)=x.2^8:=by
  rw [abs_det_shell hq hx,shellDensity,inv_vars hq hx]
  field_simp [hq.ne']

theorem density_center {Q:ℝ}(hq:0<Q):shellDensity Q 0=(Q/2)^6/8:=by
  rw [shellDensity,inv_zero hq]
  field_simp [hq.ne']
  ring

#print axioms shell_iff_radius
#print axioms shell_jet
#print axioms density_pull
#print axioms density_center
end AdS5CFT4.Perturbative.IIBCut
