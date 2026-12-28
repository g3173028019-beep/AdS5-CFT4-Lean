import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! Actual Lorentzian Poincare AdS5 metric and Maxwell canonical
electric density. Coordinates (t,z,x1,x2,x3); coupling parameter g2
is the five-dimensional Maxwell coupling squared. Curvature is split
into independent velocities F_ta=E_a and a fixed spatial two-form.
The original Lorentzian action is -√(-det g) F_MN F^MN/(4g2). -/
noncomputable section
namespace AdS5CFT4.Gauge.Dressing
open Matrix Real Finset
open scoped BigOperators
abbrev Ix:=Fin 5
abbrev Spatial:=Fin 4
abbrev Vec:=Spatial→ℝ

def eta (i:Ix):ℝ:= if i=0 then -1 else 1
def metric (L z:ℝ):Matrix Ix Ix ℝ:=diagonal (fun i=>(L/z)^2*eta i)
def inv (L z:ℝ):Matrix Ix Ix ℝ:=diagonal (fun i=>(z/L)^2*eta i)
def volume (L z:ℝ):ℝ:=sqrt (-(metric L z).det)
def F (E:Vec)(B:Spatial→Spatial→ℝ):Ix→Ix→ℝ:=
  Fin.cases (Fin.cases 0 E) (fun i=>Fin.cases (-E i) (B i))
def raised (L z:ℝ)(E:Vec)(B:Spatial→Spatial→ℝ)(i j:Ix):ℝ:=
  ∑k:Ix,∑l:Ix,inv L z i k*inv L z j l*F E B k l
def action (L z g2:ℝ)(E:Vec)(B:Spatial→Spatial→ℝ):ℝ:=
  -volume L z/(4*g2)*∑i:Ix,∑j:Ix,F E B i j*raised L z E B i j
def electricFactor (L z g2:ℝ):ℝ:=L/(z*g2)
def electricMomentum (L z g2:ℝ)(E:Vec)(i:Spatial):ℝ:=electricFactor L z g2*E i

theorem true_inverse {L z:ℝ}(hL:0<L)(hz:0<z):metric L z*inv L z=1:=by
  rw [metric,inv,Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
  congr 1
  funext i
  by_cases h:i=0 <;>simp [eta,h] <;>field_simp [hL.ne',hz.ne'] <;>ring

theorem true_volume {L z:ℝ}(hL:0<L)(hz:0<z):volume L z=(L/z)^5:=by
  rw [volume,metric,Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ,eta]
  rw [show (L/z)^2*((L/z)^2)^4=((L/z)^5)^2 by ring]
  simp [Real.sqrt_sq (show 0≤(L/z)^5 by positivity)]

theorem true_raised (L z:ℝ)(E:Vec)(B:Spatial→Spatial→ℝ)(i j:Ix):
    raised L z E B i j=(z/L)^4*eta i*eta j*F E B i j:=by
  unfold raised inv
  simp [Matrix.diagonal_apply]
  ring <;> simp

theorem actual_split (L z:ℝ)(E:Vec)(B:Spatial→Spatial→ℝ):
    (∑i:Ix,∑j:Ix,F E B i j*raised L z E B i j)=
      (z/L)^4*(-2*∑i:Spatial,E i^2+∑i:Spatial,∑j:Spatial,B i j^2):=by
  simp_rw [true_raised]
  simp only [Fin.sum_univ_succ (n:=4)]
  simp only [F,Fin.cases_zero,Fin.cases_succ,eta,Fin.succ_ne_zero,if_false,if_true]
  simp [Fin.sum_univ_four]
  ring

theorem true_action {L z g2:ℝ}(hL:0<L)(hz:0<z)(hg:0<g2)(E:Vec)(B:Spatial→Spatial→ℝ):
    action L z g2 E B= electricFactor L z g2/2*(∑i:Spatial,E i^2)-
      electricFactor L z g2/4*(∑i:Spatial,∑j:Spatial,B i j^2):=by
  rw [action,true_volume hL hz,actual_split]
  unfold electricFactor
  field_simp [hL.ne',hz.ne',hg.ne']
  ring

theorem true_density {L z g2:ℝ}(hL:0<L)(hz:0<z)(hg:0<g2)
    (E:Vec)(B:Spatial→Spatial→ℝ)(i:Spatial):
    -volume L z/g2*raised L z E B 0 i.succ=electricMomentum L z g2 E i:=by
  rw [true_volume hL hz,true_raised]
  unfold electricMomentum electricFactor
  simp [F,eta]
  field_simp [hL.ne',hz.ne',hg.ne'] <;>ring

theorem true_electric_jet {L z g2:ℝ}(hL:0<L)(hz:0<z)(hg:0<g2)
    (E J:Vec)(B:Spatial→Spatial→ℝ):
    HasDerivAt (fun ε:ℝ=>action L z g2 (fun i=>E i+ε*J i) B)
      (∑i:Spatial,electricMomentum L z g2 E i*J i) 0:=by
  have H(ε:ℝ):action L z g2 (fun i=>E i+ε*J i) B=
      action L z g2 E B+ε*(∑i:Spatial,electricMomentum L z g2 E i*J i)+
      ε^2*(electricFactor L z g2/2*∑i:Spatial,J i^2):=by
    rw [true_action hL hz hg,true_action hL hz hg]
    simp [Fin.sum_univ_four,electricMomentum]
    ring
  simp_rw [H]
  have R:=(((hasDerivAt_id' (0:ℝ)).mul_const (∑i:Spatial,electricMomentum L z g2 E i*J i)).const_add
     (action L z g2 E B)).fun_add ((hasDerivAt_pow 2 (0:ℝ)).mul_const
     (electricFactor L z g2/2*∑i:Spatial,J i^2))
  simpa using R

#print axioms true_inverse
#print axioms true_density
#print axioms true_electric_jet
end AdS5CFT4.Gauge.Dressing
