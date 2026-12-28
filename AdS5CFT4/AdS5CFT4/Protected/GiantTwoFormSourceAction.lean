import AdS5CFT4.Protected.GiantBIHopfField
import AdS5CFT4.Moduli.D3ElectromagneticFrame
/-! Mixed closed/open gauge source in the actual maximal spherical
D3 probe. The round body orientation is the already checked
dη=−2 *₃η (dimensionless time/radius one), so all WZ signs use −2.
The Einstein-frame y=e^(−φ)>0 and axion zero are fixed. NS pullback
B=b dt∧η+β dη, RR C=c dt∧η+γ dη, f=2πα' A coefficient. The full
selected original DBI determinant and mixed C₂∧(F+B) term are
differentiated before taking the quadratic action. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantTwoForm
open GiantFluct GiantBI
open AdS5CFT4.Moduli.D3BornInfeld
open AdS5CFT4.Moduli.D3BIon (halfWedge)
open Real Matrix

abbrev Form:=Matrix (Fin 4) (Fin 4) ℝ

def form(e a:ℝ):Form:=F4 (axis e) (axis (-2*a))
def wedgeCross(A B:Form):ℝ:=halfWedge (A+B)-halfWedge A-halfWedge B

theorem original_wedge_cross(e a c γ:ℝ):
 wedgeCross (form c γ) (form e a)= -2*(c*a+γ*e):=by
 unfold wedgeCross halfWedge form
 simp [F4,axis]
 ring

lemma literal_form_add(e a b β:ℝ):form e a+form b β=form (e+b) (a+β):=by
 ext i j;fin_cases i <;>fin_cases j <;>simp [form,F4,axis] <;>ring

def quadratic(y f v b β c γ:ℝ):ℝ:=
 y*((v+b)^2-4*(f+β)^2)/2-2*(c*(f+β)+γ*(v+b))

def originalAction(α y f v b β c γ amp:ℝ):ℝ:=
 rawD3 α y 0 (axis (amp*(v+b))) (axis (-2*amp*(f+β)))+
 μ3 α*wedgeCross (form (amp*c) (amp*γ)) (form (amp*(v+b)) (amp*(f+β)))

lemma rad_read{y:ℝ}(hy:0<y)(e a amp:ℝ):
 einsteinRad y (axis (amp*e)) (axis (-2*amp*a))=
 1+amp^2*(y*(4*a^2-e^2))+amp^4*(-4*y^2*e^2*a^2):=by
 rw [explicit_einstein_rad hy]
 unfold AdS5CFT4.Moduli.D3BornInfeld.sq AdS5CFT4.Moduli.D3BornInfeld.dot
 simp [axis]
 ring

lemma square_jet:Jet (fun amp:ℝ=>amp^2) ⟨0,0,1⟩:=by
 simpa [pow_two,jmul] using jet_mul jet_id jet_id
lemma fourth_jet:Jet (fun amp:ℝ=>amp^4) ⟨0,0,0⟩:=by
 convert jet_mul square_jet square_jet using 1
 · funext amp;ring
 · simp [jmul]

lemma rad_jet{y:ℝ}(hy:0<y)(e a:ℝ):
 Jet (fun amp=>einsteinRad y (axis (amp*e)) (axis (-2*amp*a))) ⟨1,0,y*(4*a^2-e^2)⟩:=by
 simp_rw [rad_read hy]
 have H:=jet_add (jet_add (jet_const 1) (jet_mul square_jet (jet_const (y*(4*a^2-e^2)))))
   (jet_mul fourth_jet (jet_const (-4*y^2*e^2*a^2)))
 simpa [jadd,jmul,jconst] using H

theorem true_action_jet{α y:ℝ}(ha:0<α)(hy:0<y)(f v b β c γ:ℝ):
 Jet (originalAction α y f v b β c γ) ⟨0,0,μ3 α*quadratic y f v b β c γ⟩:=by
 have E(amp:ℝ):originalAction α y f v b β c γ amp=
  μ3 α*(1-sqrt (einsteinRad y (axis (amp*(v+b))) (axis (-2*amp*(f+β))))+
       amp^2*(-2*(c*(f+β)+γ*(v+b)))):=by
  unfold originalAction
  rw [actual_frame_lagrangian hy ha,original_wedge_cross]
  unfold einsteinLag lagrangian einsteinRad
  ring
 rw [funext E]
 have H:=jet_mul (jet_const (μ3 α))
   (jet_add (jet_sub (jet_const 1) (jet_sqrt (rad_jet hy (v+b) (f+β)) (by norm_num)))
    (jet_mul square_jet (jet_const (-2*(c*(f+β)+γ*(v+b))))))
 convert H using 1
 simp only [jmul,jconst,jadd,jsub,jneg,jsqrt,quadratic,sqrt_one]
 congr 1 <;>ring

#print axioms original_wedge_cross
#print axioms true_action_jet
end AdS5CFT4.Protected.GiantTwoForm
