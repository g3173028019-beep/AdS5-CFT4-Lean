import AdS5CFT4.Perturbative.MirrorPoleRealPeriod

/-! Higher-order rational mirror pole atoms have exact endpoint
primitives. The actual common symmetric real cutoff integral of each
order n+1, n≥1, tends to zero. This is a direct real-axis step toward
binding a finite rational partial fraction expansion to residues. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MirrorPolePeriod
open Complex Set Filter MeasureTheory
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

theorem atom_zero_limit(a b:ℝ){f:Filter ℝ}
    (H:Tendsto (fun x:ℝ=>x⁻¹) f (𝓝 0))(N:∀ᶠ x:ℝ in f,x≠0):
    Tendsto (atom a b) f (𝓝 0):=by
  have T:Tendsto (fun x:ℝ=>((x⁻¹:ℝ):ℂ)) f (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp H
  have G:Tendsto (fun x:ℝ=>((x⁻¹:ℝ):ℂ)/(1-((a:ℂ)+(b:ℂ)*I)*((x⁻¹:ℝ):ℂ))) f (𝓝 0):=by
    have J:Tendsto (fun x:ℝ=>1-((a:ℂ)+(b:ℂ)*I)*((x⁻¹:ℝ):ℂ)) f (𝓝 1):=by
      simpa only [mul_zero,sub_zero] using tendsto_const_nhds.sub (T.const_mul ((a:ℂ)+(b:ℂ)*I))
    have K:=T.div J one_ne_zero
    rw [zero_div] at K
    exact K.congr (fun x=>rfl)
  refine G.congr' ?_
  filter_upwards [N] with x X
  have Y:(x:ℂ)≠0:=by exact_mod_cast X
  unfold atom
  push_cast
  rw [show (1-((a:ℂ)+(b:ℂ)*I)*(x:ℂ)⁻¹)=((x:ℂ)-(a:ℂ)-(b:ℂ)*I)/(x:ℂ) by field_simp [Y];ring]
  rw [div_div_eq_mul_div,inv_mul_cancel₀ Y,one_div]

theorem atom_derivative(a b x:ℝ)(B:b≠0):
    HasDerivAt (atom a b) (-(atom a b x)^2) x:=by
  have H:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 x:=by simpa using (hasDerivAt_id x).ofReal_comp
  have T:HasDerivAt (fun y:ℝ=>(y:ℂ)-(a:ℂ)-(b:ℂ)*I) 1 x:=
    (H.sub_const _).sub_const _
  have J:=T.inv (denom_nonzero a x B)
  have E:-(atom a b x)^2= -1/((x:ℂ)-(a:ℂ)-(b:ℂ)*I)^2:=by
    unfold atom
    simp [inv_pow,div_eq_mul_inv]
  rw [E]
  exact J

theorem higher_primitive(a b:ℝ)(B:b≠0)(n:ℕ)(N:0<n)(x:ℝ):
    HasDerivAt (fun x:ℝ=>-(atom a b x)^n/(n:ℂ)) ((atom a b x)^(n+1)) x:=by
  have H:=((atom_derivative a b x B).pow n).neg.div_const (n:ℂ)
  convert H using 1
  have J:(n:ℂ)≠0:=by exact_mod_cast N.ne'
  field_simp [J] <;>rw [show n+1=n-1+2 by omega,pow_add] <;>ring

theorem actual_higher_interval(a b l h:ℝ)(B:b≠0)(n:ℕ)(N:0<n):
    (∫x in l..h,(atom a b x)^(n+1))=
      -(atom a b h)^n/(n:ℂ)+ (atom a b l)^n/(n:ℂ):=by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _=>higher_primitive a b B n N x)
    (((atom_cont a b B).pow (n+1)).intervalIntegrable l h)]
  ring

theorem actual_higher_period(a b:ℝ)(B:b≠0)(n:ℕ)(N:0<n):
    Tendsto (fun r:ℝ=>∫x in -r..r,(atom a b x)^(n+1)) atTop (𝓝 0):=by
  have T:=atom_zero_limit a b tendsto_inv_atTop_zero (eventually_ne_atTop 0)
  have U:=atom_zero_limit a b tendsto_inv_atBot_zero (eventually_ne_atBot 0)
  have E:=(T.pow n).neg.div_const (n:ℂ)
  have F:=((U.comp tendsto_neg_atTop_atBot).pow n).div_const (n:ℂ)
  simpa only [actual_higher_interval _ _ _ _ B n N,Function.comp_def,zero_pow N.ne',
    neg_zero,zero_div,zero_add] using E.add F

#print axioms actual_higher_period
end AdS5CFT4.Perturbative.MirrorPolePeriod
