import AdS5CFT4.Perturbative.InclusiveBPSVirtualTriangle
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! Actual dimensionally regularized scalar bubble in the
positive Euclidean invariant Q. The D=4-2ε loop Gaussian
continuation, Wick rotation and measure convention of
1410.6309 App.C are the physical DR inputs. On 0<ε<1
the Schwinger integral is a real positive integral. Unlike
the massless on-shell triangle it has an integrable
Feynman-parameter endpoint and an ultraviolet Γ(ε) pole. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MinimalFF
open Real Set MeasureTheory Filter
open scoped Topology
open AdS5CFT4.Perturbative.InclusiveBPS (betaDensity beta_mass beta_L1)

def bubbleTime(e Q x:ℝ):ℝ:=∫t in Ioi (0:ℝ),t^(e-1)*exp (-(Q*x*(1-x)*t))
def bubble(e Q:ℝ):ℝ:=∫x in Ioo (0:ℝ) 1,bubbleTime e Q x

theorem true_bubble_time {e Q x:ℝ}(he:0<e)(hQ:0<Q)(hx:x∈Ioo (0:ℝ) 1):
    bubbleTime e Q x=Gamma e*Q^(-e)*betaDensity (1-e) (1-e) x:=by
  have P:0<Q*x*(1-x):=mul_pos (mul_pos hQ hx.1) (sub_pos.mpr hx.2)
  unfold bubbleTime betaDensity
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) P,
    one_div,Real.inv_rpow P.le,←Real.rpow_neg P.le,
    Real.mul_rpow (mul_nonneg hQ.le hx.1.le) (by linarith [hx.2]),
    Real.mul_rpow hQ.le hx.1.le,show 1-e-1= -e by ring]
  ring

theorem actual_bubble_L1 {e Q:ℝ}(he:0<e)(h1:e<1)(hQ:0<Q):
    IntegrableOn (bubbleTime e Q) (Ioo 0 1):=by
  apply ((beta_L1 (sub_pos.mpr h1) (sub_pos.mpr h1)).const_mul (Gamma e*Q^(-e))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (true_bubble_time he hQ hx).symm

theorem actual_bubble_exact {e Q:ℝ}(he:0<e)(h1:e<1)(hQ:0<Q):
    bubble e Q=Gamma e*Q^(-e)*Gamma (1-e)^2/Gamma (2-2*e):=by
  unfold bubble
  calc
    _=∫x in Ioo (0:ℝ) 1,(Gamma e*Q^(-e))*betaDensity (1-e) (1-e) x:=by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      exact true_bubble_time he hQ hx
    _=_:=by
      rw [integral_const_mul,beta_mass (sub_pos.mpr h1) (sub_pos.mpr h1)]
      rw [show 1-e+(1-e)=2-2*e by ring]
      ring

theorem Gamma_cont_pos {x:ℝ}(hx:0<x):ContinuousAt Real.Gamma x:=
  (Real.differentiableAt_Gamma (fun n=>by have N:(0:ℝ)≤n:=Nat.cast_nonneg n;linarith)).continuousAt

theorem actual_bubble_UV_residue(Q:ℝ)(hQ:0<Q):
    Tendsto (fun e=>e*bubble e Q) (𝓝[>] 0) (𝓝 1):=by
  let F:=𝓝[>] (0:ℝ)
  have E:Tendsto (fun e:ℝ=>e) F (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:Tendsto (fun e:ℝ=>e+1) F (𝓝 1):=by simpa using E.add_const 1
  have B:Tendsto (fun e:ℝ=>1-e) F (𝓝 1):=by simpa using E.const_sub 1
  have C:Tendsto (fun e:ℝ=>2-2*e) F (𝓝 2):=by simpa using (E.const_mul 2).const_sub 2
  have D:Tendsto (fun e=>Q^(-e)) F (𝓝 1):=by
    have H:Continuous (fun e:ℝ=>Q^(-e)):=by fun_prop (disch:=positivity)
    simpa [Function.comp_def] using H.continuousAt.tendsto.comp E
  have G1:Tendsto (fun e=>Gamma (e+1)) F (𝓝 1):=by
    simpa [Real.Gamma_one,Function.comp_def] using (Gamma_cont_pos one_pos).tendsto.comp A
  have G2:Tendsto (fun e=>Gamma (1-e)) F (𝓝 1):=by
    simpa [Real.Gamma_one,Function.comp_def] using (Gamma_cont_pos one_pos).tendsto.comp B
  have G3:Tendsto (fun e=>Gamma (2-2*e)) F (𝓝 1):=by
    simpa [Real.Gamma_two,Function.comp_def] using (Gamma_cont_pos (by norm_num:0<(2:ℝ))).tendsto.comp C
  have T:Tendsto (fun e=>Gamma (e+1)*Q^(-e)*Gamma (1-e)^2/Gamma (2-2*e)) F (𝓝 1):=by
    convert ((G1.mul D).mul (G2.pow 2)).div G3 one_ne_zero using 1
    norm_num
  apply T.congr'
  filter_upwards [show ∀ᶠ e in F,0<e from self_mem_nhdsWithin,E.eventually_lt_const zero_lt_one] with e he h1
  rw [actual_bubble_exact he h1 hQ,Real.Gamma_add_one he.ne']
  ring

#print axioms true_bubble_time
#print axioms actual_bubble_exact
#print axioms actual_bubble_UV_residue
end AdS5CFT4.Perturbative.MinimalFF
