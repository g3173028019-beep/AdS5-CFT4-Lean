import AdS5CFT4.Localization.MassLaplacianKernel
/-! Minimal unchanged pure analytic proof extraction from MassStrongShape; original source preserved. No rank-three or older ABJM source needed.
# Actual scaled Barnes kernel primitive and derivative bound
At x=1/h each original Matsubara term is h φ(hp). The real
half-line primitive has endpoint difference 1/4. A uniform
integrable derivative envelope will control the truly infinite
Riemann sums rather than assuming exchange of the limits.
-/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.MovingBarnes
open MassKernel MassLaplacianKernel
def den(r:ℝ):ℝ:=1+r^2
def shape(r:ℝ):ℝ:=3*r^3*(r^2-1)/(den r)^4
def primitive(r:ℝ):ℝ:=-3/(2*den r)+9/(4*(den r)^2)-1/(den r)^3
def slope(r:ℝ):ℝ:=3*(-3*r^6+10*r^4-3*r^2)/(den r)^5
theorem den_pos(r:ℝ):0 < den r:=by unfold den;positivity
theorem den_deriv(r:ℝ):HasDerivAt den (2*r) r:=by
  change HasDerivAt (fun x:ℝ↦1+x^2) _ _
  simpa using ((hasDerivAt_id' r).pow 2).const_add 1
theorem primitive_deriv(r:ℝ):HasDerivAt primitive (shape r) r:=by
  have H:=den_deriv r
  have P:=den_pos r
  have A:= (hasDerivAt_const r (-3:ℝ)).div (H.const_mul 2) (by positivity)
  have B:= (hasDerivAt_const r (9:ℝ)).div ((H.pow 2).const_mul 4) (by change (4*(den r)^2:ℝ) ≠0;positivity)
  have C:= (hasDerivAt_const r (1:ℝ)).div (H.pow 3) (pow_ne_zero _ P.ne')
  apply ((A.add B).sub C).congr_deriv
  unfold shape
  simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply]
  field_simp [P.ne']
  unfold den
  ring
theorem shape_deriv(r:ℝ):HasDerivAt shape (slope r) r:=by
  have R:=hasDerivAt_id' r
  have H:=den_deriv r
  have P:=den_pos r
  have A:=(((R.pow 3).const_mul 3).mul ((R.pow 2).sub_const 1))
  apply (A.div (H.pow 4) (pow_ne_zero _ P.ne')).congr_deriv
  unfold slope
  try simp only [id_eq,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply]
  field_simp [P.ne']
  unfold den
  ring
theorem shape_continuous:Continuous shape:=continuous_iff_continuousAt.mpr (fun r↦(shape_deriv r).continuousAt)
theorem primitive_continuous:Continuous primitive:=continuous_iff_continuousAt.mpr (fun r↦(primitive_deriv r).continuousAt)
theorem primitive_zero:primitive 0= -1/4:=by norm_num [primitive,den]
theorem primitive_tail:Tendsto primitive atTop (𝓝 0):=by
  have H:Tendsto den atTop atTop:=tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by decide:2≠0))
  have I:Tendsto (fun r:ℝ↦(den r)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp H
  have J:=(I.const_mul (-3/2:ℝ)).add (((I.pow 2).const_mul (9/4:ℝ))) |>.sub (I.pow 3)
  simp only [mul_zero,zero_pow (by decide:2≠0),zero_pow (by decide:3≠0),add_zero,sub_zero] at J
  apply J.congr
  intro r
  unfold primitive
  field_simp [(den_pos r).ne']
theorem slope_bound{r:ℝ}(R:0 ≤ r):|slope r|≤96/(1+r)^2:=by
  have U:=den_pos r
  have D:1≤den r:=by unfold den;linarith [sq_nonneg r]
  have S:r^2≤den r:=by unfold den;linarith
  have A:r^6≤(den r)^3:=by
    rw [show r^6=(r^2)^3 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) S _
  have B:r^4≤(den r)^3:=by
    calc
      _=(r^2)^2:=by ring
      _≤(den r)^2:=pow_le_pow_left₀ (sq_nonneg _) S _
      _≤(den r)^3:=pow_le_pow_right₀ D (by decide)
  have C:r^2≤(den r)^3:=S.trans (by simpa using pow_le_pow_right₀ D (by decide:1≤3))
  have a:0≤3*r^6:=by positivity
  have b:0≤10*r^4:=by positivity
  have c:0≤3*r^2:=by positivity
  have V:|(-3:ℝ)*r^6+10*r^4-3*r^2|≤16*(den r)^3:=abs_le.2
    ⟨by linarith only [A,B,C,b],by linarith only [A,B,C,a,c]⟩
  unfold slope
  rw [abs_div,abs_of_pos (pow_pos U _),abs_mul,abs_of_nonneg (by norm_num:0 ≤ (3:ℝ))]
  calc
    _≤3*(16*(den r)^3)/(den r)^5:=by gcongr
    _=48/(den r)^2:=by field_simp [U.ne'];norm_num
    _≤96/(1+r)^2:=by
      apply (div_le_div_iff₀ (pow_pos U _) (by positivity)).2
      have Q:(1+r)^2≤2*(den r)^2:=by
        have H:(1+r)^2≤2*den r:=by unfold den;nlinarith [sq_nonneg (r-1)]
        have E:den r≤(den r)^2:=by simpa using pow_le_pow_right₀ D (by decide:1≤2)
        linarith
      linarith only [Q]
theorem scaled_term(h:ℝ)(H:0 < h)(j:ℕ):term j (1/h)=h*shape (h*p j):=by
  unfold term shape den
  have P:=p_pos j
  have A:0 < p j^2+(1/h)^2:=by positivity
  have B:0 < 1+(h*p j)^2:=by positivity
  field_simp [H.ne',A.ne',B.ne']
  ring
#print axioms primitive_deriv
#print axioms shape_deriv
#print axioms primitive_tail
#print axioms slope_bound
#print axioms scaled_term
end AdS5CFT4.Localization.MovingBarnes
