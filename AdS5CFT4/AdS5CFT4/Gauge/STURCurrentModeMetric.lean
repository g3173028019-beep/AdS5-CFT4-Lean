import AdS5CFT4.Gauge.STUIncoherentFlux
import AdS5CFT4.Gauge.STUTensorCompact
/-! Actual compact (y=h/r) clock, kinetic, temporal and induced
metric-constraint mass coefficients of the three coupled homogeneous
R-current fluctuations. Physical inputs: the original consistent
5D STU truncation and the positive-temperature branch. No equal-
charge approximation or finite-frequency spectral existence used. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrentMode
open Real AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.STUIncoherent
open AdS5CFT4.Gauge.STUTensor
open scoped BigOperators

def exterior:Set ℝ:=Set.Ioo 0 1
def black (Q:Charge)(h y:ℝ):ℝ:=(1-y)*lapseC Q 1 h y
def H (Q:Charge)(h y:ℝ)(i:Fin 3):ℝ:=1+a Q h i*y^2
def α (Q:Charge)(h y:ℝ)(i:Fin 3):ℝ:=h/y*(H Q h y i)^2/sqrt (g Q h y)
def K (Q:Charge)(h y:ℝ)(i:Fin 3):ℝ:=α Q h y i*black Q h y
def W (Q:Charge)(h y:ℝ)(i:Fin 3):ℝ:=α Q h y i/black Q h y
def mass (Q:Charge)(h y:ℝ):ℝ:=4*horizonM Q h*y^3/(h^4*g Q h y)

theorem black_positive {Q:Charge}{h y:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+s1 Q h-s3 Q h)(hy:y∈Set.Ico 0 1):0<black Q h y:=by
  unfold black lapseC
  exact mul_pos (sub_pos.mpr hy.2) (by positivity [g_pos qp h y,b_pos qp h temp hy.1 hy.2.le,hy.1])

theorem physical_positive {Q:Charge}{h y:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+s1 Q h-s3 Q h)(hy:y∈exterior)(i:Fin 3):
    0<K Q h y i ∧ 0<W Q h y i ∧ 0<mass Q h y:=by
  have B:=black_positive hp qp temp ⟨hy.1.le,hy.2⟩
  have A:0<α Q h y i:=by
    unfold α H a
    positivity [g_pos qp h y,qp i,hy.1]
  refine ⟨mul_pos A B,div_pos A B,?_⟩
  unfold mass
  positivity [horizonM_pos hp qp,hy.1,g_pos qp h y]

theorem actual_alpha {Q:Charge}{h y:ℝ}(hp:0<h)(yp:0<y)(qp:∀i,0≤Q i)(i:Fin 3):
    STUIncoherent.alpha Q (h/y) i=α Q h y i:=by
  have rp:0<h/y:=div_pos hp yp
  have E:B Q (h/y) i=(h/y)^2*H Q h y i:=by
    unfold B H a
    field_simp [hp.ne',yp.ne'] <;>ring
  have G:rootP Q (h/y)^3=(h/y)^3*sqrt (g Q h y):=by
    have J:=actual_mass_compact (Q:=Q) (by norm_num:0<(1:ℝ)) hp qp yp
    unfold massC area at J
    norm_num at J
    field_simp [yp.ne'] <;>linear_combination -J
  unfold STUIncoherent.alpha STUCritical.fluxH STUIncoherent.Z STUIncoherent.X
  rw [STUDC.gaugeWeight_value rp qp i,STUDC.spatial_root (Q:=Q) (r:=h/y) (by norm_num:0<(1:ℝ))]
  have N:rootP Q (h/y)≠0:=(root_pos Q (h/y)).ne'
  calc
    _=(B Q (h/y) i)^2/rootP Q (h/y)^3:=by field_simp [N]
    _=_:=by rw [E,G];unfold α;field_simp [hp.ne',yp.ne',(sqrt_pos.mpr (g_pos qp h y)).ne'] <;>ring

theorem actual_kinetic {Q:Charge}{h y:ℝ}(hp:0<h)(yp:0<y)(qp:∀i,0≤Q i)(i:Fin 3):
    y^2/h*kinetic Q (horizonM Q h) (h/y) i=K Q h y i:=by
  have L:=actual_lapse_compact (Q:=Q) (by norm_num:0<(1:ℝ)) hp qp yp
  unfold K
  rw [←actual_alpha hp yp qp i]
  change y^2/h*(STUIncoherent.alpha Q (h/y) i*fEF Q (horizonM Q h) 1 (h/y)/cEF Q (h/y))=
    STUIncoherent.alpha Q (h/y) i*black Q h y
  unfold black
  rw [L]
  ring

theorem actual_constraint_mass {Q:Charge}{h y:ℝ}(hp:0<h)(yp:0<y)(qp:∀i,0≤Q i)
    (v:Vec)(i:Fin 3):
    h/y^2*massAction Q (horizonM Q h) (h/y) v i=
      mass Q h y*sqrt (Q i)*overlap Q v:=by
  have rp:0<h/y:=div_pos hp yp
  rw [physical_mass_action (horizonM_pos hp qp) rp qp]
  have A:P Q (h/y)=(h/y)^6*g Q h y:=by
    unfold P B g a
    field_simp [hp.ne',yp.ne'] <;>ring
  rw [A]
  unfold mass
  field_simp [hp.ne',yp.ne',(g_pos qp h y).ne'] <;>ring

#print axioms physical_positive
#print axioms actual_alpha
#print axioms actual_kinetic
#print axioms actual_constraint_mass
end AdS5CFT4.Gauge.STURCurrentMode
