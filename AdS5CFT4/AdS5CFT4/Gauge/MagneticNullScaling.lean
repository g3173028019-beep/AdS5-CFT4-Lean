import AdS5CFT4.Gauge.MagneticNullIR
import AdS5CFT4.Gauge.MagneticNullExterior

/-! Exact local null scaling isometry of the selected charged IR branch
without the homogeneous metric terms. It is NOT the full magnetic
critical thermal exponent, which additionally needs global matching. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticNull
open Real

theorem pure_null_entry (A mu e0 rho:ℝ):
    P0 A rho*h0 A mu e0 0 0 rho= -cost A mu e0*exp (2*mu*rho):=by
  unfold P0 h0
  simp
  rw [show exp (2*A*rho)*(cost A mu e0*exp (kappa A mu*rho)) =
      cost A mu e0*(exp (2*A*rho)*exp (kappa A mu*rho)) by ring,←exp_add]
  congr 2
  unfold kappa
  ring

def scale (A mu s:ℝ) (i:I):ℝ:=
  if i=u then exp (-mu*s) else if i=v then exp ((mu-2*A)*s) else 1

theorem scale_actual_jet (A mu s:ℝ) (i:I) (z:ℝ) :
    HasDerivAt (fun x=>scale A mu s i*x) (scale A mu s i) z:=by
  simpa using (hasDerivAt_id z).const_mul (scale A mu s i)

/-- Pull back the full metric under ρ↦ρ+s, u↦exp(−μs)u,
v↦exp((μ−2A)s)v with fixed transverse plane. -/
theorem metric_scale (A mu W e0 rho s:ℝ) (i j:I) :
    metric5 (P0 A (rho+s)) W (h0 A mu e0 0 0 (rho+s)) i j*
      scale A mu s i*scale A mu s j =
    metric5 (P0 A rho) W (h0 A mu e0 0 0 rho) i j := by
  have cases5 (i:I):i=r∨i=u∨i=v∨i=x∨i=y:=by
    rcases i with i|i
    · cases i;exact Or.inl rfl
    · rcases i with i|i <;>fin_cases i <;>simp [r,u,v,x,y]
  rcases cases5 i with rfl|rfl|rfl|rfl|rfl <;>
    rcases cases5 j with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [metric5,q,lorentz,scale,r,u,v,x,y]
  · rw [pure_null_entry,pure_null_entry]
    rw [show -cost A mu e0*exp (2*mu*(rho+s))*exp (-(mu*s))*exp (-(mu*s))=
        -cost A mu e0*(exp (2*mu*(rho+s))*exp (-(mu*s))*exp (-(mu*s))) by ring,
        ←exp_add,←exp_add]
    congr 2
    ring
  · unfold P0
    rw [←exp_add,←exp_add]
    congr 1
    ring
  · unfold P0
    rw [←exp_add,←exp_add]
    congr 1
    ring

theorem field_scale (A mu e0 B rho s:ℝ) (i j:I):
    F (E0 mu e0 (rho+s)) B i j*scale A mu s i*scale A mu s j=F (E0 mu e0 rho) B i j:=by
  have cases5 (i:I):i=r∨i=u∨i=v∨i=x∨i=y:=by
    rcases i with i|i
    · cases i;exact Or.inl rfl
    · rcases i with i|i <;>fin_cases i <;>simp [r,u,v,x,y]
  rcases cases5 i with rfl|rfl|rfl|rfl|rfl <;>
    rcases cases5 j with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [F,scale,r,u,v,x,y,E0] <;>
    simp only [mul_assoc,←exp_add] <;>try congr 2 <;>ring

theorem physical_scaling_exponent {L:ℝ} (hL:0<L):
    (4/L)/(sqrt 3/L)=4/sqrt 3:=by
  field_simp [hL.ne',sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<3)]

#print axioms pure_null_entry
#print axioms metric_scale
#print axioms field_scale
end AdS5CFT4.Gauge.MagneticNull
