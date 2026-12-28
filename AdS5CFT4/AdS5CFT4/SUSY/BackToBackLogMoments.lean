import AdS5CFT4.SUSY.BackToBackGammaJets
import Mathlib.Analysis.SpecialFunctions.Exponential
/-! # Nonzero-recoil logarithmic moments through two loops
The regulated Fourier generator from the genuine heat transform is
G(η,L)=−η exp(−η L+reg η), L=log y. The cubic regular log and exponential
jet give the genuine quartic coefficient. The hard, cusp and collinear
coefficients through two loops are physical inputs in arXiv:1311.6800,
equations (16–17); endpoint distributions are not inferred. -/
open Real Filter Finset Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.RecoilGamma
open AdS5CFT4.Localization.IIBR4Constant
def cubic:ℝ:= -(2/3:ℝ)*zeta 3
def gen(q L:ℝ):ℝ:= -q*exp (-q*L+reg q)
theorem moment3:Tendsto (fun q:ℝ↦reg q/q^3) (𝓝[≠] (0:ℝ)) (𝓝 cubic):=by
  have bound {q:ℝ}(h:|q|≤1/2)(n:q≠0):
      |reg q/q^3-cubic+2/5*q^2*zeta 5|≤4*|q|^4*zeta 7:=by
    have t:=band h
    have E:reg q/q^3-cubic+2/5*q^2*zeta 5=(reg q+2/3*q^3*zeta 3+2/5*q^5*zeta 5)/q^3:=by
      unfold cubic;field_simp [n] <;>ring
    rw [E,abs_div,abs_pow,div_le_iff₀ (by positivity)];convert t using 1 <;>ring
  have T: Tendsto (fun q:ℝ↦4*|q|^4*zeta 7) (𝓝[≠] 0) (𝓝 0):=by
    simpa using (by fun_prop:Continuous (fun q:ℝ↦4*|q|^4*zeta 7)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[≠] (0:ℝ)≤𝓝 0)
  have A:ContinuousAt (fun q:ℝ↦|q|) 0:=continuous_abs.continuousAt
  have sm:∀ᶠ q:ℝ in 𝓝 0,|q|<1/2:=A.tendsto.eventually (isOpen_Iio.mem_nhds (show |(0:ℝ)|∈Iio (1/2:ℝ) by norm_num))
  have H:∀ᶠ q:ℝ in 𝓝[≠] 0,|q|≤1/2:=(sm.filter_mono nhdsWithin_le_nhds).mono (fun _ h↦h.le)

  have W:Tendsto (fun q:ℝ↦reg q/q^3-cubic+2/5*q^2*zeta 5) (𝓝[≠] 0) (𝓝 0):=by
    apply squeeze_zero_norm' _ T
    filter_upwards [H,self_mem_nhdsWithin] with q h n
    exact bound h n
  have U:Tendsto (fun q:ℝ↦2/5*q^2*zeta 5) (𝓝[≠] 0) (𝓝 0):=by
    simpa using (by fun_prop:Continuous (fun q:ℝ↦2/5*q^2*zeta 5)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[≠] (0:ℝ)≤𝓝 0)
  have F:=((W.sub U).const_add cubic)
  convert F using 1
  · ext q;ring
  · ring
theorem exp_cubic_bound(x:ℝ):
    |exp x-(1+x+x^2/2+x^3/6)|≤|x|^4*exp |x|:=by
  have H:=Complex.norm_exp_sub_sum_le_norm_mul_exp (x:ℂ) 4
  have S:(∑i∈range 4,(x:ℂ)^i/i.factorial)=((1+x+x^2/2+x^3/6:ℝ):ℂ):=by
    norm_num [sum_range_succ] <;> push_cast <;>ring
  rw [S,←Complex.ofReal_exp,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs] at H
  exact H
def poly3(q L:ℝ):ℝ:=1-L*q+L^2*q^2/2-L^3*q^3/6
theorem exp_peano(L:ℝ):Tendsto (fun q:ℝ↦(exp (-q*L)-poly3 q L)/q^3) (𝓝[≠] (0:ℝ)) (𝓝 0):=by
  have E:Tendsto (fun q:ℝ↦|L|^4 * |q| * exp |q*L|) (𝓝[≠] 0) (𝓝 0):=by
    simpa using (by fun_prop:Continuous (fun q:ℝ↦|L|^4 * |q| * exp |q*L|)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[≠] (0:ℝ)≤𝓝 0)
  apply squeeze_zero_norm' _ E
  filter_upwards [self_mem_nhdsWithin] with q h
  have Q:q≠0:=h
  rw [Real.norm_eq_abs,abs_div,abs_pow,div_le_iff₀ (pow_pos (abs_pos.mpr Q) 3)]
  have B:=exp_cubic_bound (-(q*L))
  rw [abs_neg,show 1+ -(q*L)+(-(q*L))^2/2+(-(q*L))^3/6=poly3 q L by unfold poly3;ring] at B
  rw [show -q*L= -(q*L) by ring]
  refine B.trans_eq ?_
  rw [abs_mul,mul_pow];ring

theorem generator_jet(L:ℝ):
    Tendsto (fun q:ℝ↦(gen q L+q-L*q^2+L^2*q^3/2)/q^4)
      (𝓝[≠] (0:ℝ)) (𝓝 (L^3/6+2/3*zeta 3)):=by
  have C:Tendsto (fun q:ℝ↦q^3) (𝓝[≠] 0) (𝓝 0):=by simpa using ((by fun_prop:Continuous (fun q:ℝ↦q^3)).continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds:𝓝[≠] (0:ℝ)≤𝓝 0)
  have R:Tendsto reg (𝓝[≠] (0:ℝ)) (𝓝 0):=by
    have T:=moment3.mul C
    simp only [mul_zero] at T;apply T.congr'
    filter_upwards [self_mem_nhdsWithin] with q n;exact div_mul_cancel₀ _ (pow_ne_zero _ n)
  have B:Tendsto (fun q:ℝ↦(|reg q/q^3|)*|reg q|) (𝓝[≠] 0) (𝓝 0):=by simpa using moment3.abs.mul R.abs
  have D:Tendsto (fun q:ℝ↦(exp (reg q)-1-reg q)/q^3) (𝓝[≠] 0) (𝓝 0):=by
    apply squeeze_zero_norm' _ B
    have h:∀ᶠ q in 𝓝[≠] (0:ℝ),|reg q|≤1:= (R.abs.eventually (isOpen_Iio.mem_nhds (show |(0:ℝ)|∈Iio (1:ℝ) by norm_num))).mono (fun _ p↦p.le)
    filter_upwards [h,self_mem_nhdsWithin] with q hq n
    rw [Real.norm_eq_abs,abs_div,abs_pow]
    calc _≤(reg q)^2/|q|^3:=div_le_div_of_nonneg_right (abs_exp_sub_one_sub_id_le hq) (by positivity)
         _=_:=by rw [←sq_abs,abs_div,abs_pow];ring
  have V:Tendsto (fun q:ℝ↦(exp (reg q)-1)/q^3) (𝓝[≠] 0) (𝓝 cubic):=by
    have Z:=D.add moment3
    convert Z using 1
    · ext q;ring
    · ring
  have T:Tendsto (fun q:ℝ↦exp (-q*L)) (𝓝[≠] 0) (𝓝 1):=by
    simpa using (by fun_prop:Continuous (fun q:ℝ↦exp (-q*L))).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[≠] (0:ℝ)≤𝓝 0)
  have U:=((exp_peano L).add (T.mul V)).const_mul (-1)
  have F:=U.const_add (L^3/6)
  have E:L^3/6+(-1:ℝ)*(0+1*cubic)=L^3/6+2/3*zeta 3:=by unfold cubic;ring
  rw [E] at F
  apply F.congr'
  filter_upwards [self_mem_nhdsWithin] with q h
  have Q:q≠0:=h
  unfold gen poly3;rw [exp_add];field_simp [Q] <;>ring
def M1:ℝ:= -1
def M2(L:ℝ):ℝ:=2*L
def M4(L:ℝ):ℝ:=4*L^3+16*zeta 3
theorem quartic(L:ℝ):24*(L^3/6+2/3*zeta 3)=M4 L:=by unfold M4;ring
def F1(L:ℝ):ℝ:= -(1/2:ℝ)*M2 L
def F2(L:ℝ):ℝ:=M4 L/8+(π^2/24)*M2 L+(3/2)*zeta 3*M1+(-π^2/6)*F1 L
theorem coefficients(L:ℝ):F1 L= -L ∧ F2 L=(L^3+π^2*L/2+zeta 3)/2:=by
  simp [F1,F2,M1,M2,M4] <;>ring
#print axioms generator_jet
#print axioms coefficients
end AdS5CFT4.SUSY.RecoilGamma
