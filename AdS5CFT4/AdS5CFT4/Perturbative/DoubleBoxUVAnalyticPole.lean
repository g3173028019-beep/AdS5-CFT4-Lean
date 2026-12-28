import AdS5CFT4.Perturbative.DoubleBoxUVSevenShell
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
/-! The analytic radial regularization of the true UV logarithm.
For fixed propagator powers a+b=4, analytically continuing the
Riesz coefficient and the angular surface factor to d=7−2ε gives
the conventional DR local vacuum coefficient. There is no
fractional-dimensional Euclidean measure here: the analytic
Gamma continuation and UV vacuum replacement are explicit inputs
for comparison with hep-th/9802162v2 Appendix C. The tail integral,
continuity, residue limit and exact numerical constants follow. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DoubleBoxUV
open Real MeasureTheory Filter Set
open scoped Topology

def analyticCoeff (a b d:ℝ):ℝ :=
  2*π^d*(Gamma (a+b-d/2)*Gamma (d/2-a)*Gamma (d/2-b)) /
    (Gamma (d/2)*Gamma a*Gamma b*Gamma (d-a-b)*(2*π)^(2*d))

def radialTail(d:ℝ):ℝ := ∫ r in Ioi (1:ℝ),r^(2*d-15)
def analyticVacuum(a b e:ℝ):ℝ :=
  analyticCoeff a b (7-2*e)*radialTail (7-2*e)

theorem radial_tail(e:ℝ)(he:0<e):radialTail (7-2*e)=1/(4*e):=by
  unfold radialTail
  rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,one_rpow]
  rw [show 2*(7-2*e)-15+1= -(4*e) by ring,neg_div_neg_eq]

theorem gamma_cont_pos {z:ℝ}(h:0<z):ContinuousAt Real.Gamma z :=
  (Real.differentiableAt_Gamma (fun n=>by have N:(0:ℝ)≤n:=Nat.cast_nonneg n;linarith)).continuousAt

theorem gamma_comp {f:ℝ→ℝ}{x:ℝ}(hc:ContinuousAt f x)(hp:0<f x):
    ContinuousAt (fun d=>Gamma (f d)) x:=(gamma_cont_pos hp).comp' hc

theorem analyticCoeff_cont(a b:ℝ)(ha:0<a)(hb:0<b)
    (hA:a<7/2)(hB:b<7/2)(hs:(7:ℝ)/2<a+b)(ht:a+b<7):
    ContinuousAt (fun d=>analyticCoeff a b d) 7:=by
  have A:ContinuousAt (fun d:ℝ=>Gamma (a+b-d/2)) 7:=gamma_comp (by fun_prop (disch:=norm_num)) (by linarith)
  have B:ContinuousAt (fun d:ℝ=>Gamma (d/2-a)) 7:=gamma_comp (by fun_prop (disch:=norm_num)) (by linarith)
  have C:ContinuousAt (fun d:ℝ=>Gamma (d/2-b)) 7:=gamma_comp (by fun_prop (disch:=norm_num)) (by linarith)
  have D:ContinuousAt (fun d:ℝ=>Gamma (d/2)) 7:=gamma_comp (by fun_prop (disch:=norm_num)) (by norm_num)
  have F:ContinuousAt (fun d:ℝ=>Gamma (d-a-b)) 7:=gamma_comp (by fun_prop) (by linarith)
  have P:ContinuousAt (fun d:ℝ=>π^d) 7:=(continuous_const_rpow pi_ne_zero).continuousAt
  have Q:ContinuousAt (fun d:ℝ=>(2*π)^(2*d)) 7:=
    ((continuous_const_rpow (show 2*π≠0 by positivity)).continuousAt).comp' (by fun_prop)
  unfold analyticCoeff
  apply ((P.const_mul 2).mul (A.mul B |>.mul C)).div ((((D.mul continuousAt_const).mul continuousAt_const).mul F).mul Q)
  have U:Gamma ((7:ℝ)/2)≠0:=(Gamma_pos_of_pos (by norm_num)).ne'
  have V:Gamma ((7:ℝ)-a-b)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  have W:(2*π)^(2*(7:ℝ))≠0:=(rpow_pos_of_pos (by positivity) _).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero U (Gamma_pos_of_pos ha).ne')
    (Gamma_pos_of_pos hb).ne') V) W

theorem gammaSevenHalf:Gamma (7/2:ℝ)=15*sqrt π/8:=by
  rw [show (7/2:ℝ)=5/2+1 by norm_num,Gamma_add_one (by norm_num),gammaFiveHalf]
  ring

theorem analytic_at_planar:analyticCoeff 3 1 7=π/(5*(4*π)^7):=by
  unfold analyticCoeff
  norm_num
  rw [Gamma_one_half_eq,gammaFiveHalf,gammaSevenHalf]
  have G:0<sqrt π:=sqrt_pos.mpr pi_pos
  field_simp [pi_ne_zero,G.ne']
  have H:(sqrt π)^2=π:=sq_sqrt pi_nonneg
  linear_combination 491520*H

theorem analytic_at_crossed:analyticCoeff 2 2 7=2*π/(15*(4*π)^7):=by
  unfold analyticCoeff
  norm_num
  rw [Gamma_one_half_eq,gammaThreeHalf,gammaSevenHalf]
  have G:0<sqrt π:=sqrt_pos.mpr pi_pos
  field_simp [pi_ne_zero,G.ne']
  have H:(sqrt π)^2=π:=sq_sqrt pi_nonneg
  linear_combination 131072*H

theorem true_residue(a b:ℝ)
    (ha:0<a)(hb:0<b)(hA:a<7/2)(hB:b<7/2)(hs:(7:ℝ)/2<a+b)(ht:a+b<7):
    Tendsto (fun e=>e*analyticVacuum a b e) (𝓝[>] (0:ℝ)) (𝓝 (analyticCoeff a b 7/4)):=by
  let F:=𝓝[>] (0:ℝ)
  have E:Tendsto (fun e:ℝ=>e) F (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have D:Tendsto (fun e:ℝ=>7-2*e) F (𝓝 7):=by simpa using (E.const_mul 2).const_sub 7
  have C:=((analyticCoeff_cont a b ha hb hA hB hs ht).tendsto.comp D).div_const 4
  apply C.congr'
  filter_upwards [show ∀ᶠ e in F,0<e from self_mem_nhdsWithin] with e he
  change analyticCoeff a b (7-2*e)/4 = e*analyticVacuum a b e
  unfold analyticVacuum
  rw [radial_tail e he]
  field_simp [he.ne']

theorem planar_pole:
    Tendsto (fun e=>e*analyticVacuum 3 1 e) (𝓝[>] (0:ℝ)) (𝓝 (π/(20*(4*π)^7))):=by
  have H:=true_residue 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [analytic_at_planar] at H
  convert H using 2;ring

theorem crossed_pole:
    Tendsto (fun e=>e*analyticVacuum 2 2 e) (𝓝[>] (0:ℝ)) (𝓝 (π/(30*(4*π)^7))):=by
  have H:=true_residue 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [analytic_at_crossed] at H
  convert H using 2;ring

end AdS5CFT4.Perturbative.DoubleBoxUV
#print axioms AdS5CFT4.Perturbative.DoubleBoxUV.planar_pole
#print axioms AdS5CFT4.Perturbative.DoubleBoxUV.crossed_pole
