import AdS5CFT4.Moduli.D3DilatonConformalRicci
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Real conformal curvature along Weyl path g_t=e^{−2tτ}η.
The Euler combination uses the standard independent algebraic
identity E4=(2/3)R²−2Ric² when the Weyl tensor is zero. We verify
the actual volume, inverse contractions, path polynomial and
literal t integral, not merely the final flat WZ coefficient.
If a full Riemann/Weyl kernel is not supplied, conformal flatness
is the explicit standard geometric input for the Euler readout. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombDilaton
open Real Matrix Finset MeasureTheory
open scoped BigOperators Interval
def confMat(u:Scalar4)(x:Vec):Mat:=fun i j=>confMetric u x i j
theorem actual_conformal_volume(u:Scalar4)(x:Vec):
    Real.sqrt (-(confMat u x).det)=Real.exp (4*u.field x):=by
  have h:confMat u x=exp (2*u.field x) • η:=by
    ext i j;change exp (2*u.field x)*flat i j=exp (2*u.field x)*η i j
    rw [flat_eq]
  rw [h,Matrix.det_smul]
  simp [η,Matrix.det_diagonal,sign,Fintype.card_fin,Fin.prod_univ_succ]
  rw [show exp (2*u.field x)^4=(exp (4*u.field x))^2 by
    rw [show exp (4*u.field x)=exp (2*u.field x)*exp (2*u.field x) by
      rw [←Real.exp_add];congr 1;ring]
    ring,Real.sqrt_sq (by positivity)]

def weightedRicSquare(u:Scalar4)(x:Vec):ℝ:=
    Real.exp (4*u.field x)*∑i:Ix,∑j:Ix,confInverse u x i i*confInverse u x j j*(actualRicci u x i j)^2

theorem actual_weighted_Ric(u:Scalar4)(x:Vec):
    weightedRicSquare u x=∑i:Ix,∑j:Ix,sign i*sign j*(actualRicci u x i j)^2:=by
  unfold weightedRicSquare
  rw [mul_sum]
  apply sum_congr rfl;intro i _
  rw [mul_sum]
  apply sum_congr rfl;intro j _
  have h:exp (4*u.field x)*(exp (-2*u.field x))^2=1:=by
    rw [pow_two,←exp_add,←exp_add,show 4*u.field x+(-2*u.field x+ -2*u.field x)=0 by ring,exp_zero]
  unfold confInverse flat δ
  simp only [ite_true,one_mul]
  calc _=(exp (4*u.field x)*(exp (-2*u.field x))^2)*(sign i*sign j*(actualRicci u x i j)^2):=by ring
       _=_:=by rw [h,one_mul]

theorem actual_weighted_scalar(u:Scalar4)(x:Vec):
    exp (4*u.field x)*(actualR u x)^2=36*(box (u.h x)+minkNorm (u.d x))^2:=by
  rw [true_scalar_curvature]
  have h:exp (4*u.field x)*(exp (-2*u.field x))^2=1:=by
    rw [pow_two,←exp_add,←exp_add,show 4*u.field x+(-2*u.field x+ -2*u.field x)=0 by ring,exp_zero]
  calc _=(exp (4*u.field x)*(exp (-2*u.field x))^2)*(36*(box (u.h x)+minkNorm (u.d x))^2):=by ring
       _=_:=by rw [h,one_mul]

def eulerFlatDensity(u:Scalar4)(x:Vec):ℝ:=
    (2/3)*exp (4*u.field x)*(actualR u x)^2-2*weightedRicSquare u x
/-- Exact Euler density readout under the explicit conformally flat
algebraic identity for the supplied Riemann norm of the metric. -/
theorem Euler_density_from_conformal_flat (u:Scalar4)(x:Vec)(riemSq:ℝ)
    (identity:riemSq=2*(∑i:Ix,∑j:Ix,confInverse u x i i*confInverse u x j j*(actualRicci u x i j)^2)-
        (actualR u x)^2/3):
    Real.sqrt (-(confMat u x).det)*(riemSq-
        4*(∑i:Ix,∑j:Ix,confInverse u x i i*confInverse u x j j*(actualRicci u x i j)^2)+
        (actualR u x)^2)=eulerFlatDensity u x:=by
  rw [actual_conformal_volume,identity]
  unfold eulerFlatDensity weightedRicSquare
  ring

def hessNorm(H:Mat):ℝ:=∑i:Ix,∑j:Ix,sign i*sign j*(H i j)^2
def mixedHess(v:Vec)(H:Mat):ℝ:=∑i:Ix,∑j:Ix,sign i*sign j*v i*v j*H i j
lemma scale_box(H:Mat)(s:ℝ):box (fun i j=>s*H i j)=s*box H:=by
  unfold box;rw [mul_sum];apply sum_congr rfl;intro i _;ring

theorem actual_path_Ric(T:Scalar4)(x:Vec)(t:ℝ)(i j:Ix):
    actualRicci (scalarScale (-t) T) x i j=
      2*t*T.h x i j+t*flat i j*box (T.h x)+
      2*t^2*(T.d x i*T.d x j-flat i j*minkNorm (T.d x)):=by
  rw [true_conformal_Ricci]
  change -2*(-t*T.h x i j)-flat i j*box (fun a b=>-t*T.h x a b)+
    2*((-t*T.d x i)*(-t*T.d x j)-flat i j*minkNorm (fun a=>-t*T.d x a))=_
  rw [scale_box,mink_scale]
  ring

theorem path_euler(T:Scalar4)(x:Vec)(t:ℝ):
    eulerFlatDensity (scalarScale (-t) T) x=
      8*t^2*((box (T.h x))^2-hessNorm (T.h x))-
      16*t^3*mixedHess (T.d x) (T.h x)-
      8*t^3*minkNorm (T.d x)*box (T.h x):=by
  unfold eulerFlatDensity
  rw [show (2/3:ℝ)*exp (4*(scalarScale (-t) T).field x)*(actualR (scalarScale (-t) T) x)^2=
    (2/3)*(exp (4*(scalarScale (-t) T).field x)*(actualR (scalarScale (-t) T) x)^2) by ring,
    actual_weighted_scalar,actual_weighted_Ric]
  simp_rw [actual_path_Ric]
  change (2/3)*(36*(box (fun i j=>-t*T.h x i j)+minkNorm (fun i=>-t*T.d x i))^2)-_=_
  rw [scale_box,mink_scale]
  simp [box,minkNorm,hessNorm,mixedHess,flat,δ,sign,Fin.sum_univ_succ]
  ring

def transgression(T:Scalar4)(x:Vec):ℝ:=∫t in (0:ℝ)..1,T.field x*eulerFlatDensity (scalarScale (-t) T) x

theorem actual_path_integral(T:Scalar4)(x:Vec):
    transgression T x=(8/3)*T.field x*((box (T.h x))^2-hessNorm (T.h x))-
      4*T.field x*mixedHess (T.d x) (T.h x)-
      2*T.field x*minkNorm (T.d x)*box (T.h x):=by
  unfold transgression
  have e:(fun t:ℝ=>T.field x*eulerFlatDensity (scalarScale (-t) T) x)=
      fun t=> (8*T.field x*((box (T.h x))^2-hessNorm (T.h x)))*t^2-
      (16*T.field x*mixedHess (T.d x) (T.h x)+8*T.field x*minkNorm (T.d x)*box (T.h x))*t^3:=by
    funext t;rw [path_euler];ring
  rw [e,intervalIntegral.integral_sub (by exact (by fun_prop:Continuous (fun t:ℝ=> (8*T.field x*((box (T.h x))^2-hessNorm (T.h x)))*t^2)).intervalIntegrable ..)
    (by exact (by fun_prop:Continuous (fun t:ℝ=> (16*T.field x*mixedHess (T.d x) (T.h x)+8*T.field x*minkNorm (T.d x)*box (T.h x))*t^3)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_pow,integral_pow]
  norm_num
  ring
#print axioms actual_conformal_volume
#print axioms Euler_density_from_conformal_flat
#print axioms path_euler
#print axioms actual_path_integral
end AdS5CFT4.Moduli.CoulombDilaton
