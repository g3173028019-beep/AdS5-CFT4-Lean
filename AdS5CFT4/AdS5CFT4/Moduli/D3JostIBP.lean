import AdS5CFT4.Moduli.D3JostDerivatives
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The rotated-Laplace kernel is a Jost solution, rather than an
ansatz giving only numerical endpoint amplitudes. A total derivative
in t yields the confluent hypergeometric recurrence. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Jost
open Complex Real Set Filter MeasureTheory
open scoped Topology
def prim(x t:ℝ):ℂ:=((Real.exp (-t)*t^(5/2:ℝ):ℝ):ℂ)*(axis x t)^((1/2:ℝ):ℂ)
def recur(x t:ℝ):ℂ:=(x:ℂ)*factor (-(1/2)) x t+(2*I*(x:ℂ)-3)*factor (1/2) x t-I*factor p x t

theorem half_raised (z:ℂ)(nz:z≠0):
    z^((1/2:ℝ):ℂ)=z^((-(1/2):ℝ):ℂ)*z ∧
    z^(p:ℂ)=z^((-(1/2):ℝ):ℂ)*z^2 :=by
  constructor
  · rw [show ((1/2:ℝ):ℂ)=((-(1/2):ℝ):ℂ)+1 by push_cast;ring,Complex.cpow_add _ _ nz,Complex.cpow_one]
  · rw [show (p:ℂ)=((-(1/2):ℝ):ℂ)+2 by norm_num [p],Complex.cpow_add _ _ nz];norm_num

theorem total_derivative {x t:ℝ}(hx:0<x)(ht:0<t):HasDerivAt (prim x) (-recur x t) t :=by
  have ar:HasDerivAt (fun z:ℂ↦2*(x:ℂ)+I*z) I (t:ℂ):=by
    simpa using ((hasDerivAt_id (t:ℂ)).const_mul I).const_add (2*(x:ℂ))
  have d:=(ar.cpow_const (c:=((1/2:ℝ):ℂ)) (positive_re hx t)).comp_ofReal
  have expd:HasDerivAt (fun y:ℝ↦Real.exp (-y)) (-(Real.exp (-t))) t :=by
    simpa using (hasDerivAt_id t).fun_neg.exp
  have rp:HasDerivAt (fun s:ℝ↦s^(5/2:ℝ)) ((5/2)*t^p) t :=by
    simpa only [show 5/2-(1:ℝ)=p by norm_num [p]] using Real.hasDerivAt_rpow_const (p:=5/2) (Or.inl ht.ne')
  have pow : t^(5/2:ℝ)=t^p*t:=by rw [show (5/2:ℝ)=p+1 by norm_num [p],Real.rpow_add ht,Real.rpow_one]
  have realJet : HasDerivAt (fun s:ℝ↦Real.exp (-s)*s^(5/2:ℝ))
      (base t*(5/2-t)) t :=by
    apply (expd.fun_mul rp).congr_deriv
    rw [pow,base]; ring
  have sm: ((1/2:ℝ):ℂ)-1=((-(1/2):ℝ):ℂ):=by norm_num
  have sJet:HasDerivAt (fun u:ℝ↦(axis x u)^((1/2:ℝ):ℂ))
      (((1/2:ℝ):ℂ)*(axis x t)^((-(1/2):ℝ):ℂ)*I) t := by
    rw [←sm];exact d
  have zne:axis x t≠0:=Complex.slitPlane_ne_zero (positive_re hx t)
  have e:=half_raised (axis x t) zne
  apply (realJet.ofReal_comp.fun_mul sJet).congr_deriv
  change ((base t*(5/2-t):ℝ):ℂ)*(axis x t)^((1/2:ℝ):ℂ)+
    ((Real.exp (-t)*t^(5/2:ℝ):ℝ):ℂ)*(((1/2:ℝ):ℂ)*(axis x t)^((-(1/2):ℝ):ℂ)*I)= -recur x t
  have coef:Real.exp (-t)*t^(5/2:ℝ)=base t*t:=by rw [pow,base];ring
  simp only [recur,factor,e.1,e.2,coef,Complex.ofReal_mul,Complex.ofReal_sub]
  unfold axis;push_cast;ring_nf; simp [Complex.I_sq,Complex.I_pow_three]; ring

theorem primitive_zero(x:ℝ):prim x 0=0:=by norm_num [prim,Real.zero_rpow]
theorem primitive_top {x:ℝ}(hx:0<x):Tendsto (prim x) atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have z:Tendsto (fun t:ℝ↦t^(3:ℝ)*Real.exp (-t)) atTop (𝓝 0):=by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℝ) 1 (by norm_num)
  apply squeeze_zero' (Eventually.of_forall (fun _↦norm_nonneg _)) _ (by simpa using z.const_mul 2)
  filter_upwards [eventually_ge_atTop (max 1 (2*x))] with t h
  have t1:1≤t:=(le_max_left _ _).trans h
  have tx:2*x≤t:=(le_max_right _ _).trans h
  have ht:0<t:=by linarith
  have nn:‖axis x t‖≤4*t:=by
    apply (norm_add_le _ _).trans
    simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,abs_of_pos ht];linarith
  have b:‖axis x t‖^(1/2:ℝ)≤2*t^(1/2:ℝ):=by
    apply (Real.rpow_le_rpow (norm_nonneg _) nn (by norm_num : 0≤(1/2:ℝ))).trans_eq
    rw [Real.mul_rpow (by norm_num) ht.le,←Real.sqrt_eq_rpow];norm_num
  rw [prim,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    Complex.norm_cpow_real]
  calc
    _ ≤ (Real.exp (-t)*t^(5/2:ℝ))*(2*t^(1/2:ℝ)):=mul_le_mul_of_nonneg_left b (by positivity)
    _ = 2*(t^(3:ℝ)*Real.exp (-t)):=by rw [show (3:ℝ)=5/2+1/2 by norm_num,Real.rpow_add ht];ring
    _ ≤ _ :=by norm_num

theorem recurrence {x:ℝ}(hx:0<x):
    (x:ℂ)*J (-(1/2)) x+(2*I*(x:ℂ)-3)*J (1/2) x-I*J p x=0 :=by
  have negI:=factor_integrable (q:=-(1/2)) hx (by norm_num) (by norm_num)
  have posI:=factor_integrable (q:=1/2) hx (by norm_num) (by norm_num)
  have pI:=factor_integrable (q:=p) hx (by norm_num[p]) (by norm_num[p])
  have ri:IntegrableOn (recur x) (Ioi 0):=
    ((negI.const_mul _).add (posI.const_mul _)).sub (pI.const_mul _)
  have ax:ContinuousAt (axis x) 0:=by unfold axis;fun_prop
  have cp:ContinuousAt (fun z:ℂ↦z^((1/2:ℝ):ℂ)) (axis x 0):=
    (Complex.hasStrictDerivAt_cpow_const (positive_re hx 0)).hasDerivAt.continuousAt
  have ct:ContinuousAt (prim x) 0 := by
    apply ContinuousAt.mul _ (cp.comp ax);fun_prop (disch:=norm_num)
  have eq:=integral_Ioi_of_hasDerivAt_of_tendsto ct.continuousWithinAt (fun t ht↦total_derivative hx ht)
    ri.neg (primitive_top hx)
  rw [primitive_zero,sub_zero,integral_neg] at eq
  have t:(∫ t in Ioi (0:ℝ), recur x t)=0:=by simpa using eq
  have ia:=negI.const_mul (x:ℂ)
  have ib:=posI.const_mul (2*I*(x:ℂ)-3)
  have ic:=pI.const_mul I
  have iab:IntegrableOn (fun t↦(x:ℂ)*factor (-(1/2)) x t+(2*I*(x:ℂ)-3)*factor (1/2) x t) (Ioi 0):=ia.add ib
  unfold recur at t;rw [integral_sub iab ic,integral_add ia ib] at t
  simpa only [J,integral_const_mul] using t

#print axioms recurrence
end AdS5CFT4.Moduli.Absorb.Jost
