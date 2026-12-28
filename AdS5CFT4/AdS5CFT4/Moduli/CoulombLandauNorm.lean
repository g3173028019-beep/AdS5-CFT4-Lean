import AdS5CFT4.Moduli.CoulombLandauOriginal
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
/-! The very same Gaussian W mode is genuinely normalizable in
the magnetic plane. Adding a long longitudinal/Euc-time packet
makes it square-integrable in all four coordinates, with exact
free kinetic expectation ε per combined normalized mode. -/
noncomputable section
namespace AdS5CFT4.Moduli.LandauW
open Gauge MeasureTheory Set Real Finset
open scoped BigOperators

def rho(B ε:ℝ)(x:Point):ℝ:=∏i:Space,exp (-weights B ε i*(x i)^2)
def rhoMass(B ε:ℝ):ℝ:=∏i:Space,sqrt (π/weights B ε i)

theorem actual_packet_normSq(B ε:ℝ)(x:Point):Complex.normSq ((packet B ε).val x)=rho B ε x:=by
  rw [packet_value,Complex.normSq_ofReal,rho,←exp_sum,←exp_add]
  congr 1
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _;ring

theorem positive_weights{B ε:ℝ}(bp:0<B)(ep:0<ε)(i:Space):0<weights B ε i:=by unfold weights;split_ifs <;>positivity

theorem actual_rho_integrable{B ε:ℝ}(bp:0<B)(ep:0<ε):Integrable (rho B ε):=by
  change Integrable (fun x:Point=>∏i:Space,exp (-weights B ε i*(x i)^2)) (Measure.pi (fun _:Space=>(volume:Measure ℝ)))
  exact Integrable.fintype_prod (f:=fun i x=>exp (-weights B ε i*x^2)) (μ:=fun _:Space=>(volume:Measure ℝ)) (fun i=>integrable_exp_neg_mul_sq (positive_weights bp ep i))

theorem actual_four_dimensional_norm(B ε:ℝ):(∫x:Point,rho B ε x)=rhoMass B ε:=by
  have J:=integral_fintype_prod_volume_eq_prod (E:=fun _:Space=>ℝ) (fun i x=>exp (-weights B ε i*x^2))
  unfold rho rhoMass
  calc
    _=∏i:Space,∫x:ℝ,exp (-weights B ε i*x^2):=J
    _=_:=by apply Finset.prod_congr rfl;intro i _;exact integral_gaussian _

theorem positive_rho_mass{B ε:ℝ}(bp:0<B)(ep:0<ε):0<rhoMass B ε:=
  Finset.prod_pos (fun i _=>sqrt_pos.mpr (div_pos pi_pos (positive_weights bp ep i)))

theorem explicit_rho_mass{B ε:ℝ}(bp:0<B)(ep:0<ε):rhoMass B ε=2*π^2/(B*ε):=by
  unfold rhoMass
  norm_num [Fin.prod_univ_succ,weights]
  calc _=sqrt (π/ε)^2*sqrt (π/(B/2))^2:=by ring
    _=_:=by rw [sq_sqrt (by positivity),sq_sqrt (by positivity)];ring

def transversePoint(x:ℝ×ℝ):Point:=![0,x.1,x.2,0]
theorem actual_transverse_norm{B:ℝ}(bp:0<B):
    (∫x:ℝ×ℝ,Complex.normSq ((packet B 0).val (transversePoint x)))=2*π/B:=by
  simp_rw [actual_packet_normSq]
  have h(x:ℝ×ℝ):rho B 0 (transversePoint x)=exp (-(B/2)*x.1^2)*exp (-(B/2)*x.2^2):=by
    norm_num [rho,Fin.prod_univ_succ,weights,transversePoint]
  simp_rw [h]
  have J:=integral_prod_mul (μ:=(volume:Measure ℝ)) (ν:=volume) (fun x:ℝ=>exp (-(B/2)*x^2)) (fun x:ℝ=>exp (-(B/2)*x^2))
  simp_rw [integral_gaussian] at J
  rw [←sq,sq_sqrt (by positivity)] at J
  have H:(∫x:ℝ×ℝ,exp (-(B/2)*x.1^2)*exp (-(B/2)*x.2^2))=π/(B/2):=by simpa [MeasureTheory.MeasureSpace.volume] using J
  rw [H]
  ring

def momentFun(a x:ℝ):ℝ:=x^2*exp (-a*x^2)
theorem moment_integrable{a:ℝ}(ap:0<a):Integrable (momentFun a):=by
  change Integrable (fun x:ℝ=>x^2*exp (-a*x^2))
  simpa [rpow_two] using (integrable_rpow_mul_exp_neg_mul_sq ap (s:=2) (by norm_num))

theorem true_moment_factor{a:ℝ}(ap:0<a):(∫x:ℝ,momentFun a x)=sqrt (π/a)/(2*a):=by
  have G:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=3/2) (r:=a) (by norm_num) ap
  let f:=fun y:ℝ=>y^((3:ℝ)/2-1)*exp (-(a*y))
  have S:=integral_comp_rpow_Ioi_of_pos (g:=f) (p:=2) (by norm_num)
  have T:(∫x:ℝ in Ioi 0,(2*x^(2-1:ℝ)) • f (x^(2:ℝ)))=∫x:ℝ in Ioi 0,2*momentFun a x:=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have h:0<x:=hx
    unfold f momentFun
    dsimp only
    rw [show (2:ℝ)-1=1 by norm_num,rpow_one,show (3:ℝ)/2-1=1/2 by norm_num,
      ←rpow_mul h.le,show (2:ℝ)*(1/2)=1 by norm_num,rpow_one,rpow_two]
    simp only [smul_eq_mul];ring_nf
  rw [T,integral_const_mul] at S
  change (∫ x:ℝ in Ioi 0,f x)=(1/a)^((3:ℝ)/2)*Real.Gamma (3/2) at G
  rw [G] at S
  have E:∫x:ℝ,momentFun a x=2*(∫x:ℝ in Ioi 0,momentFun a x):=by
    have q:(∫x:ℝ in Iic 0,momentFun a x)=∫x:ℝ in Ioi 0,momentFun a x:=by
      calc _=(∫x:ℝ in Ioi 0,momentFun a (-x)):=by simpa using (integral_comp_neg_Ioi 0 (momentFun a)).symm
        _=_:=by simp [momentFun]
    rw [←integral_add_compl measurableSet_Ioi (moment_integrable ap),compl_Ioi,q];ring
  rw [E,S,show (3:ℝ)/2=1/2+1 by ring,Real.Gamma_add_one (by norm_num),Real.Gamma_one_half_eq,
    Real.rpow_add (by positivity),Real.rpow_one,←sqrt_eq_rpow,Real.sqrt_div (show (0:ℝ)≤1 by norm_num),sqrt_one]
  rw [Real.sqrt_div pi_pos.le]
  ring

def weightedRho(B ε:ℝ)(j:Space)(x:Point):ℝ:=x j^2*rho B ε x

theorem weighted_rho_product(B ε:ℝ)(j:Space)(x:Point):weightedRho B ε j x=
    ∏i:Space,if i=j then momentFun (weights B ε i) (x i) else exp (-weights B ε i*(x i)^2):=by
  unfold weightedRho rho
  have h(i:Space):(if i=j then momentFun (weights B ε i) (x i) else exp (-weights B ε i*(x i)^2))=
    (if i=j then x i^2 else 1)*exp (-weights B ε i*(x i)^2):=by split_ifs <;>simp [momentFun]
  simp_rw [h,Finset.prod_mul_distrib]
  simp

theorem weighted_rho_integrable{B ε:ℝ}(bp:0<B)(ep:0<ε)(j:Space):Integrable (weightedRho B ε j):=by
  change Integrable (fun x:Point=>weightedRho B ε j x) (Measure.pi (fun _:Space=>(volume:Measure ℝ)))
  simp_rw [weighted_rho_product]
  apply Integrable.fintype_prod (f:=fun i:Space=>fun x:ℝ=>if i=j then momentFun (weights B ε i) x else exp (-weights B ε i*x^2))
  intro i
  by_cases h:i=j
  · subst i;simp only [if_pos rfl];exact moment_integrable (positive_weights bp ep j)
  · simp only [if_neg h];exact integrable_exp_neg_mul_sq (positive_weights bp ep i)

theorem actual_weighted_moment{B ε:ℝ}(bp:0<B)(ep:0<ε)(j:Space):
    (∫x:Point,weightedRho B ε j x)=rhoMass B ε/(2*weights B ε j):=by
  simp_rw [weighted_rho_product]
  rw [integral_fintype_prod_volume_eq_prod (E:=fun _:Space=>ℝ) (fun i x=>if i=j then momentFun (weights B ε i) x else exp (-weights B ε i*x^2))]
  have h(i:Space):(∫x:ℝ,if i=j then momentFun (weights B ε i) x else exp (-weights B ε i*x^2))=
    (if i=j then (1/(2*weights B ε i)) else 1)*sqrt (π/weights B ε i):=by
    by_cases e:i=j
    · subst i;simp only [if_pos rfl];change (∫x:ℝ,momentFun (weights B ε j) x)=_;rw [true_moment_factor (positive_weights bp ep j)];simp;ring
    · simp only [if_neg e,one_mul];exact integral_gaussian _
  simp_rw [h,Finset.prod_mul_distrib]
  simp [rhoMass];ring
#print axioms actual_packet_normSq
#print axioms actual_transverse_norm
#print axioms actual_four_dimensional_norm
#print axioms true_moment_factor
#print axioms actual_weighted_moment
end AdS5CFT4.Moduli.LandauW
