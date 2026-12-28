import AdS5CFT4.Gauge.MagneticNullSparse
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Literal original F=E dρ∧du+B dx∧dy, finite null electric
amplitude and finite metric h. Its electric norm is exactly zero,
and the only additional trace-reversed stress is R_uu. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticNull
open Matrix Real

def raise (P W h E B:ℝ) (i j:I):ℝ:=
  ∑ k:I,∑ l:I,inverse5 P W h i k*inverse5 P W h j l*F E B k l

def expectedRaise (P W E B:ℝ) (i j:I):ℝ:=
  if i=r ∧ j=v then E/P else if i=v ∧ j=r then -E/P else
  if i=x ∧ j=y then B/W^2 else if i=y ∧ j=x then -B/W^2 else 0

theorem actual_raise (P W h E B:ℝ) (i j:I) :
    raise P W h E B i j=expectedRaise P W E B i j:=by
  unfold raise
  rw [sum5 (fun k=>∑l:I,inverse5 P W h i k*inverse5 P W h j l*F E B k l)]
  simp_rw [row_r,row_u,row_v,row_x,row_y,col_sum,mul_zero,Finset.sum_const_zero]
  simp_rw [inv_r,inv_u,inv_x,inv_y]
  rcases cases5 i with rfl|rfl|rfl|rfl|rfl <;>
    rcases cases5 j with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [expectedRaise,r,u,v,x,y] <;>ring

def normF (P W h E B:ℝ):ℝ:=∑i:I,∑j:I,F E B i j*raise P W h E B i j

theorem true_null_norm (P W h E B:ℝ) : normF P W h E B=2*(B/W)^2:=by
  unfold normF
  simp_rw [actual_raise]
  norm_num [F,expectedRaise,r,u,v,x,y,Fintype.sum_sum_type,Fin.sum_univ_two]
  ring

def pairStress (P W h E B:ℝ) (i j:I):ℝ:=
  ∑ k:I,∑ l:I,F E B i k*inverse5 P W h k l*F E B j l

def expectedStress (W E B:ℝ) (i j:I):ℝ:=
  if i=u ∧ j=u then E^2 else if (i=x∧j=x)∨(i=y∧j=y) then B^2/W else 0

theorem true_pair_stress (P W h E B:ℝ) (i j:I) :
    pairStress P W h E B i j=expectedStress W E B i j:=by
  rcases cases5 i with rfl|rfl|rfl|rfl|rfl <;>
    rcases cases5 j with rfl|rfl|rfl|rfl|rfl <;>
    unfold pairStress <;>
    simp only [row_r,row_u,row_v,row_x,row_y,mul_zero,zero_mul,Finset.sum_const_zero,pair_sum] <;>
    norm_num [expectedStress,inverse5,qi,lorentzInv,r,u,v,x,y] <;>ring

def traceReversed (P W h E B:ℝ) (i j:I):ℝ:=
  (pairStress P W h E B i j-metric5 P W h i j*normF P W h E B/6)/2

theorem true_stress_split (P W h E B:ℝ) (i j:I) :
    traceReversed P W h E B i j=expectedStress W E B i j/2-
      metric5 P W h i j*(B/W)^2/6:=by
  rw [traceReversed,true_pair_stress,true_null_norm]
  ring

/-- Original Hodge components with positive density P W and orientation
(ρ,u,v,x,y).  The electric component has sign minus from the ordered
complement (u,x,y,ρ,v); the only magnetic component is (ρ,u,v). -/
def starElectric (P W h E B:ℝ):ℝ:= -sqrt (-(q P W h).det)*raise P W h E B r v
def starMagnetic (P W h E B:ℝ):ℝ:= sqrt (-(q P W h).det)*raise P W h E B x y

theorem actual_hodge {P W:ℝ} (hp:0<P) (hw:0<W) (h E B:ℝ) :
    starElectric P W h E B= -W*E ∧ starMagnetic P W h E B=P*B/W:=by
  rw [starElectric,starMagnetic,actual_density hp hw,actual_raise,actual_raise]
  norm_num [expectedRaise,r,u,v,x,y]
  constructor <;>field_simp <;>ring

/-- Signed 2+2 exterior component on (ρ,u,x,y). -/
def wedge (E B:ℝ):ℝ:=
  2*(F E B r u*F E B x y-F E B r x*F E B u y+
    F E B r y*F E B u x)

theorem actual_wedge (E B:ℝ):wedge E B=2*B*E:=by
  norm_num [wedge,F,r,u,v,x,y]
  ring

#print axioms true_null_norm
#print axioms true_pair_stress
#print axioms actual_hodge
#print axioms actual_wedge
end AdS5CFT4.Gauge.MagneticNull
