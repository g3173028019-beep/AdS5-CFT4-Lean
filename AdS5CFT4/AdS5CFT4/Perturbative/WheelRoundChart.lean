import AdS5CFT4.Perturbative.WheelAngularBox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Round four-dimensional coordinates underlying the wheel chart

The north pole, second focus and integrated direction are actual unit
vectors in ℝ⁴. Tangent vectors, diagonal metric, positive volume and the
azimuth-to-u substitution fix the measure used in the angular integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Wheel.Round
open Real Finset MeasureTheory
open scoped Interval
set_option linter.unusedSimpArgs false
abbrev V:=Fin 4→ℝ
def target (b c d:ℝ) : V:=![cos b,sin b*cos c,sin b*sin c*cos d,sin b*sin c*sin d]
def frame (b c d:ℝ) : Fin 4→V:= ![target b c d,
  ![-sin b,cos b*cos c,cos b*sin c*cos d,cos b*sin c*sin d],
  ![0,-sin b*sin c,sin b*cos c*cos d,sin b*cos c*sin d],
  ![0,0,-sin b*sin c*sin d,sin b*sin c*cos d] ]
def inner (v w:V) :=∑i,v i*w i
def diag (b c:ℝ):Fin 4→ℝ:=![1,1,sin b^2,sin b^2*sin c^2]

theorem metric (b c d:ℝ) (i j:Fin 4) :
    inner (frame b c d i) (frame b c d j)=if i=j then diag b c i else 0:=by
  have C (s:ℝ):cos s^2=1-sin s^2:=by nlinarith [sin_sq_add_cos_sq s]
  fin_cases i <;>fin_cases j <;>norm_num [inner,frame,target,diag,Fin.sum_univ_succ] <;>ring_nf <;>simp only [C] <;>ring

theorem coordinate_jets (b c d:ℝ) (i:Fin 4) :
    HasDerivAt (fun s=>target s c d i) (frame b c d 1 i) b ∧
    HasDerivAt (fun s=>target b s d i) (frame b c d 2 i) c ∧
    HasDerivAt (fun s=>target b c s i) (frame b c d 3 i) d:=by
  fin_cases i
  · exact ⟨hasDerivAt_cos b,hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  · refine ⟨(hasDerivAt_sin b).mul_const _,?_,hasDerivAt_const _ _⟩
    apply ((hasDerivAt_cos c).const_mul _).congr_deriv;change sin b * (-sin c)= -sin b*sin c;ring
  · refine ⟨((hasDerivAt_sin b).mul_const _).mul_const _,((hasDerivAt_sin c).const_mul _).mul_const _,?_⟩
    apply ((hasDerivAt_cos d).const_mul _).congr_deriv;change (sin b*sin c)*(-sin d)= -sin b*sin c*sin d;ring
  · exact ⟨((hasDerivAt_sin b).mul_const _).mul_const _,((hasDerivAt_sin c).const_mul _).mul_const _,(hasDerivAt_sin d).const_mul _⟩

theorem volume_density (b c:ℝ) (h:0≤sin c) :
    sqrt ((diag b c 1)*(diag b c 2)*(diag b c 3))=sin b^2*sin c:=by
  change sqrt (1*sin b^2*(sin b^2*sin c^2))=_
  rw [show 1*sin b^2*(sin b^2*sin c^2)=(sin b^2*sin c)^2 by ring,Real.sqrt_sq (by positivity)]

def north : V:=![1,0,0,0]
def focus (a:ℝ) : V:=![cos a,sin a,0,0]
def distSq (r s:ℝ) (v w:V):=∑i,(r*v i-s*w i)^2
theorem two_distances (r s a b c d:ℝ) :
    distSq r s north (target b c d)=r^2+s^2-2*r*s*cos b ∧
    distSq r s (focus a) (target b c d)=r^2+s^2-2*r*s*dot a b (cos c):=by
  have C (v:ℝ):cos v^2=1-sin v^2:=by nlinarith [sin_sq_add_cos_sq v]
  constructor <;>simp [distSq,north,focus,target,dot,Fin.sum_univ_succ] <;>ring_nf <;>simp only [C] <;>ring

theorem cosine_volume (f:ℝ→ℝ) (F:Continuous f): (∫c in (0:ℝ)..π,sin c*f (cos c))=∫u in (-1:ℝ)..1,f u:=by
  have T:=intervalIntegral.integral_comp_mul_deriv (a:=(0:ℝ)) (b:=π) (g:=f) (fun s _=>hasDerivAt_cos s)
    (by fun_prop) F
  rw [cos_zero,cos_pi] at T
  rw [intervalIntegral.integral_symm (a:=(-1:ℝ)) (b:=1)] at T
  apply neg_injective;rw [←intervalIntegral.integral_neg,←T]
  apply intervalIntegral.integral_congr;intro u _;dsimp;ring

theorem latitude_volume (b a:ℝ) (f:ℝ→ℝ) (F:Continuous f) :
    (1/(2*π^2))*(∫c in (0:ℝ)..π,∫d in (0:ℝ)..2*π,sin b^2*sin c*f (dot a b (cos c)))=
      (1/π)*sin b^2*(∫u in (-1:ℝ)..1,f (dot a b u)):=by
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have J:=cosine_volume (fun u=>f (dot a b u)) (F.comp (by unfold dot;fun_prop))
  rw [←J]
  have E:(∫c in (0:ℝ)..π,2*π*(sin b^2*sin c*f (dot a b (cos c))))=
      (2*π*sin b^2)*(∫c in (0:ℝ)..π,sin c*f (dot a b (cos c))):=by
    rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro s _;dsimp;ring
  rw [E];field_simp [pi_ne_zero]

end AdS5CFT4.Perturbative.Wheel.Round
#print axioms AdS5CFT4.Perturbative.Wheel.Round.two_distances
#print axioms AdS5CFT4.Perturbative.Wheel.Round.latitude_volume
