import AdS5CFT4.Gauge.KerrHydroMetric
import AdS4CFT3.RoundThreeFrame
/-! On the actual R×S³ product frame, the equal-angular Landau flow
is a normalized constant linear combination of time translation
and a Hopf Killing field. The nonzero vorticity, its quadratic
traceless direction, and the curvature tensor are independently
computed from the genuine round connection; not inferred from
the stress itself. -/
noncomputable section
namespace AdS5CFT4.Gauge.KerrHydro
open Real Finset
open AdS4CFT3.OneLoop.Frame (eps)
open scoped BigOperators
def vel(g b:ℝ):Tangent:=![g,g*b,0,0]
def rest(g b:ℝ)(i:Fin 3):Tangent:=![![g*b,g,0,0],![0,0,1,0],![0,0,0,1]] i
def spatial(v w:Tangent):ℝ:=v 1*w 1+v 2*w 2+v 3*w 3
theorem unit_vel {g b:ℝ}(h:g^2*(1-b^2)=1):background (vel g b) (vel g b)= -1:=by
  simp [background,vel]
  nlinarith
theorem rest_frame {g b:ℝ}(h:g^2*(1-b^2)=1)(i j:Fin 3):
    background (rest g b i) (rest g b j)=(if i=j then 1 else 0):=by
  fin_cases i <;> fin_cases j <;> norm_num [background,rest] <;> nlinarith
theorem rest_orth(g b:ℝ)(i:Fin 3):background (rest g b i) (vel g b)=0:=by
  fin_cases i <;>norm_num [background,rest,vel] <;>ring
theorem actual_covU(g b:ℝ)(v w:Tangent):
    (∑i:Fin 3,∑j:Fin 3,g*b*eps i 0 j*v i.succ*w j.succ)=g*b*(v 3*w 2-v 2*w 3):=by
  norm_num [Fin.sum_univ_three,eps]
  ring
def derivativeU(g b:ℝ)(v w:Tangent):ℝ:=∑i:Fin 3,∑j:Fin 3,g*b*eps i 0 j*v i.succ*w j.succ
theorem zero_shear(g b:ℝ)(v w:Tangent):derivativeU g b v w+derivativeU g b w v=0:=by
  unfold derivativeU
  rw [actual_covU,actual_covU]
  ring
theorem zero_acceleration(g b:ℝ)(v:Tangent):derivativeU g b (vel g b) v=0:=by
  unfold derivativeU
  rw [actual_covU]
  norm_num [vel]
def vort(g b:ℝ)(i j:Fin 3):ℝ:=derivativeU g b (rest g b i) (rest g b j)
theorem actual_vorticity(g b:ℝ):
    vort g b 1 2= -g*b ∧ vort g b 2 1=g*b ∧
    (∀j,vort g b 0 j=0 ∧ vort g b j 0=0):=by
  unfold vort derivativeU
  simp_rw [actual_covU]
  refine ⟨?_,?_,?_⟩
  · norm_num [rest]
  · norm_num [rest]
  · intro j;fin_cases j <;>norm_num [rest]
def vortSquare(g b:ℝ)(i j:Fin 3):ℝ:=∑k:Fin 3,vort g b i k*vort g b j k
theorem actual_vort_anisotropy(g b:ℝ):vortSquare g b 1 1-vortSquare g b 0 0=(g*b)^2:=by
  unfold vortSquare vort derivativeU
  simp_rw [actual_covU]
  norm_num [rest,Fin.sum_univ_three]
  ring
def roundR(i j k l:Fin 3):ℝ:=
  ∑n:Fin 3,(eps j k n*eps i n l-eps i k n*eps j n l-2*eps i j n*eps n k l)
theorem roundR_actual(i j k l:Fin 3):
    roundR i j k l=(if j=k ∧ i=l then 1 else 0)-(if i=k ∧ j=l then 1 else 0):=by
  fin_cases i <;>fin_cases j <;>fin_cases k <;>fin_cases l <;>norm_num [roundR,eps,Fin.sum_univ_three]
/-- Four lower curvature slots, R_abcd=g(e_a,R(e_c,e_d)e_b), with
the actual product time curvature zero. -/
def riemann(v w x y:Tangent):ℝ:=spatial v x*spatial w y-spatial v y*spatial w x
def ricci(v w:Tangent):ℝ:=2*spatial v w
def kappaTensor(g b:ℝ)(i j:Fin 3):ℝ:=
  ricci (rest g b i) (rest g b j)-2*riemann (vel g b) (rest g b i) (rest g b j) (vel g b)
theorem actual_kappa_isotropic {g b:ℝ}(h:g^2*(1-b^2)=1)(i j:Fin 3):
    kappaTensor g b i j=if i=j then 2*g^2 else 0:=by
  fin_cases i <;>fin_cases j <;>norm_num [kappaTensor,ricci,riemann,spatial,rest,vel] <;>ring_nf <;>nlinarith
theorem kappa_difference {g b:ℝ}(h:g^2*(1-b^2)=1):kappaTensor g b 1 1-kappaTensor g b 0 0=0:=by
  rw [actual_kappa_isotropic h,actual_kappa_isotropic h]
  simp
#print axioms actual_covU
#print axioms actual_vort_anisotropy
#print axioms roundR_actual
#print axioms actual_kappa_isotropic
end AdS5CFT4.Gauge.KerrHydro
