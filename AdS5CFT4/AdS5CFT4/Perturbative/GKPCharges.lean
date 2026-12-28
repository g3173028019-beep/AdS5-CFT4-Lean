import AdS5CFT4.Perturbative.GKPWorldsheet
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Period normalization and the actual folded Noether charges

The global coordinate σ(θ) is a strictly increasing chart of the closed
worldsheet, not a folded radial coordinate with a cut at its turning point.
The Hamiltonian energy and AdS spin integrate the time-plane and spatial-plane
SO(2) currents against dσ. All four folded arcs are included.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP
open Real Set MeasureTheory Filter Penrose
open scoped Interval Topology
set_option linter.unusedSimpArgs false

def quarter (f : ℝ→ℝ) := ∫ θ in 0..π/2,f θ
def I0 (q : ℝ) := quarter (fun θ=>q/c q θ)
def I2 (q : ℝ) := quarter (fun θ=>q*(r q θ)^2/c q θ)
def kappa (q : ℝ) := 2/π*I0 q
def ratio (q : ℝ) := Real.sqrt (1+1/q^2)
def omega (q : ℝ) := kappa q *ratio q
def sigma (q θ : ℝ) := ∫ s in 0..θ,jac q (kappa q) s

theorem cont_c (q : ℝ) : Continuous (c q) :=by unfold c r;fun_prop
theorem ratio_sq (q : ℝ) : (ratio q)^2=1+1/q^2 := Real.sq_sqrt (by positivity)
theorem omega_sq (q : ℝ) : (omega q)^2=(kappa q)^2*(1+1/q^2) := by rw [omega,mul_pow,ratio_sq]
theorem quarter_pos (q : ℝ) (h : 0<q) : 0<I0 q := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (continuous_const.div (cont_c q) (fun x=>(c_pos q x).ne')).intervalIntegrable _ _
  · exact fun x _=>div_pos h (c_pos q x)
  · positivity
theorem kappa_pos {q : ℝ} (h : 0<q) : 0<kappa q :=mul_pos (by positivity) (quarter_pos q h)

theorem fourfold (F : ℝ→ℝ) (cf : Continuous F)
    (shift : ∀x,F (x+π)=F x) (refln : ∀ x,F (π-x)=F x) :
    (∫ θ in 0..2*π,F θ)=4*quarter F := by
  have periodic : Function.Periodic F π :=shift
  have h :=periodic.intervalIntegral_add_eq_add 0 π (fun a b =>cf.intervalIntegrable a b)
  have sub:=intervalIntegral.integral_comp_sub_left (a:=0) (b:=π/2) F π
  simp only [refln,sub_zero,show π-π/2=π/2 by ring] at sub
  have A:=intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable (μ:=volume) 0 (π/2))
    (cf.intervalIntegrable (μ:=volume) (π/2) π)
  unfold quarter
  rw [show 2*π=π+π by ring,h,zero_add]
  linarith

theorem cont_jac {q : ℝ} (Q : 0<q) : Continuous (jac q (kappa q)) :=
  continuous_const.div (continuous_const.mul (cont_c q)) (fun θ=>mul_ne_zero (kappa_pos Q).ne' (c_pos q θ).ne')
theorem sigma_deriv {q : ℝ} (Q : 0<q) (θ : ℝ) : HasDerivAt (sigma q) (jac q (kappa q) θ) θ :=
  intervalIntegral.integral_hasDerivAt_right ((cont_jac Q).intervalIntegrable 0 θ)
     (cont_jac Q).aestronglyMeasurable.stronglyMeasurableAtFilter (cont_jac Q).continuousAt
theorem sigma_monotone {q : ℝ} (Q : 0<q) : StrictMono (sigma q) :=
  strictMono_of_deriv_pos (fun θ=>by rw [(sigma_deriv Q θ).deriv];exact jac_pos Q (kappa_pos Q) θ)

theorem c_shift (q θ : ℝ) : c q (θ+π)=c q θ :=by simp [c,r,Real.sin_add_pi]
theorem c_reflect (q θ : ℝ) : c q (π-θ)=c q θ :=by simp [c,r,Real.sin_pi_sub]
theorem chart_period {q : ℝ} (Q : 0<q) (θ : ℝ) : sigma q (θ+2*π)=sigma q θ+2*π := by
  have p : Function.Periodic (jac q (kappa q)) π:=fun x=>by simp [jac,c_shift]
  have p2 : Function.Periodic (jac q (kappa q)) (2*π) :=by simpa [two_mul] using p.add_period p
  have h:=p2.intervalIntegral_add_eq_add 0 θ (fun a b=>(cont_jac Q).intervalIntegrable a b)
  have M :=fourfold (jac q (kappa q)) (cont_jac Q) p (fun x=>by simp [jac,c_reflect])
  have eq (x : ℝ) : jac q (kappa q) x=(q/c q x)/(kappa q) :=by unfold jac;ring
  have cyc : (∫ a in 0..2*π,jac q (kappa q) a)=2*π := by
    rw [M,quarter];simp only [eq,intervalIntegral.integral_div]
    change 4*(I0 q/kappa q)=2*π
    unfold kappa
    field_simp [Real.pi_ne_zero,(quarter_pos q Q).ne'];ring
  simpa [sigma,zero_add,cyc] using h

def ed (q t θ : ℝ) := -amb (frame (kappa q) (omega q) t 0 (c q θ) 0 0) (Vt q (kappa q) (omega q) t θ)
def sd (q t θ : ℝ) := amb (frame (kappa q) (omega q) t 0 0 0 (r q θ)) (Vt q (kappa q) (omega q) t θ)
def energy (T q t : ℝ) := T/(2*π)*(∫ θ in 0..2*π,ed q t θ*jac q (kappa q) θ)
def spin (T q t : ℝ) := T/(2*π)*(∫ θ in 0..2*π,sd q t θ*jac q (kappa q) θ)

theorem measured (T : ℝ) {q : ℝ} (Q : 0<q) (t : ℝ) :
    energy T q t=2*T/π*(I0 q+I2 q) ∧ spin T q t=2*T/π*ratio q*I2 q := by
  let f:=fun θ=>q/c q θ
  let g:=fun θ=>q*(r q θ)^2/c q θ
  have cf : Continuous f:=continuous_const.div (cont_c q) (fun x=>(c_pos q x).ne')
  have cg : Continuous g:= (continuous_const.mul ((continuous_const.mul Real.continuous_sin).pow 2)).div
    (cont_c q) (fun x=>(c_pos q x).ne')
  have Ef (x : ℝ) : ed q t x*jac q (kappa q) x=f x+g x :=by
    simp only [ed,Vt,frame_pair,jac,f,g];field_simp [(kappa_pos Q).ne',(c_pos q x).ne']
    linear_combination (kappa q)*(c_sq q x)
  have Sf (x : ℝ) : sd q t x*jac q (kappa q) x=ratio q*g x :=by
    simp only [sd,Vt,frame_pair,jac,f,g,omega]
    field_simp [(kappa_pos Q).ne',(c_pos q x).ne'];ring
  have F:=fourfold f cf (fun x=>by simp [f,c_shift]) (fun x=>by simp [f,c_reflect])
  have G:=fourfold g cg (fun x=>by simp [g,c_shift,r,Real.sin_add_pi]) (fun x=>by simp [g,c_reflect,r,Real.sin_pi_sub])
  unfold energy spin
  simp only [Ef,Sf,intervalIntegral.integral_add (cf.intervalIntegrable 0 (2*π)) (cg.intervalIntegrable 0 (2*π)),
    intervalIntegral.integral_const_mul,F,G]
  change _*(4*I0 q+4*I2 q)=_ ∧ _*(ratio q*(4*I2 q))=_
  constructor <;> ring

end AdS5CFT4.Perturbative.GKP
#print axioms AdS5CFT4.Perturbative.GKP.chart_period
#print axioms AdS5CFT4.Perturbative.GKP.measured
