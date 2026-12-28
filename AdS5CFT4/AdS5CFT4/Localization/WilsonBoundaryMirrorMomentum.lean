import AdS5CFT4.Localization.WilsonBoundaryMirrorRatio
/-! The source rapidity/mirror momentum relation (70) and all
positive-integer bound-state charges. The asymptotic Y_{a,0}
residue includes the actual length suppression and twist factor.
No use of the full interacting boundary TBA equations. -/
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing

def qScale(g:ℝ)(a:ℕ)(q:ℝ):ℝ:=Real.sqrt (1+16*g^2/((a:ℝ)^2+q^2))/2
def rapidity(g:ℝ)(a:ℕ)(q:ℝ):ℝ:=q*qScale g a q
def twist(a:ℕ)(φ θ:ℝ):ℝ:=4*(Real.cos φ-Real.cos θ)^2*Real.sin (a*φ)^2/Real.sin φ^2
def Yasym(g:ℝ)(a L:ℕ)(φ θ q:ℝ):ℂ:=
  mirrorRatio g a (rapidity g a q)*
    (mirrorMinus g a (rapidity g a q)/mirrorPlus g a (rapidity g a q))^(2*L+2)*twist a φ θ

lemma qScale_pos(g:ℝ)(a:ℕ)(q:ℝ):0<qScale g a q:=by unfold qScale;positivity
lemma qScale_cont(g:ℝ)(a:ℕ)(A:0<a):Continuous (qScale g a):=by
  unfold qScale
  have A':0<(a:ℝ):=by exact_mod_cast A
  have H:Continuous (fun q:ℝ=>1+16*g^2/((a:ℝ)^2+q^2)):=
    continuous_const.add (continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun q=>(show 0<(a:ℝ)^2+q^2 by positivity).ne'))
  exact (Real.continuous_sqrt.comp H).div_const 2
lemma rapidity_limit(g:ℝ)(a:ℕ)(A:0<a):Tendsto (rapidity g a) (𝓝 0) (𝓝 0):=by
  have H:Continuous (rapidity g a):=continuous_id.mul (qScale_cont g a A)
  simpa [rapidity] using H.continuousAt.tendsto (x:=0)
lemma rapidity_punctured(g:ℝ)(a:ℕ)(A:0<a):Tendsto (rapidity g a) (𝓝[≠] 0) (𝓝[≠] 0):=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(rapidity_limit g a A).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with q Q
  exact mul_ne_zero (show q≠0 from Q) (qScale_pos g a q).ne'

def residueQ(g:ℝ)(a:ℕ):ℂ:=residueU g a/(qScale g a 0:ℂ)^2

theorem double_pole_q {g:ℝ}(G:0<g)(a:ℕ)(A:0<a):
    Tendsto (fun q:ℝ=>(q:ℂ)^2*mirrorRatio g a (rapidity g a q)) (𝓝[≠] 0) (𝓝 (residueQ g a)):=by
  have H: Tendsto (fun q:ℝ=>(rapidity g a q:ℂ)^2*mirrorRatio g a (rapidity g a q)) (𝓝[≠] 0) (𝓝 (residueU g a)):=
    (double_pole_u G a A).comp (rapidity_punctured g a A)
  have T: Tendsto (fun q:ℝ=>(qScale g a q:ℂ)^2) (𝓝[≠] 0) (𝓝 ((qScale g a 0:ℂ)^2)):=
    (((Complex.continuous_ofReal.comp (qScale_cont g a A)).pow 2).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  apply (H.div T (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (qScale_pos g a 0).ne'))).congr'
  exact Eventually.of_forall (fun q=>by
    change ((rapidity g a q:ℂ)^2*mirrorRatio g a (rapidity g a q))/(qScale g a q:ℂ)^2=_
    unfold rapidity
    push_cast
    field_simp [(Complex.ofReal_ne_zero.mpr (qScale_pos g a q).ne')]
    <;> ring)

lemma residue_q_formula(g:ℝ)(a:ℕ):
    residueQ g a=((a:ℝ)^2/(1+16*g^2/(a:ℝ)^2):ℝ)*Complex.exp (4*P g (mirrorPlus g a 0)+2*mean g):=by
  unfold residueQ residueU qScale
  rw [zero_pow (by norm_num),add_zero]
  have H:0≤1+16*g^2/(a:ℝ)^2:=by positivity
  push_cast
  rw [div_pow,←Complex.ofReal_pow,Real.sq_sqrt H]
  push_cast
  rw [show (1+16*(g:ℂ)^2/(a:ℂ)^2)/(2:ℂ)^2=(1+16*(g:ℂ)^2/(a:ℂ)^2)/4 by norm_num]
  rw [div_div_eq_mul_div]
  ring

lemma residueU_positive {g:ℝ}(a:ℕ)(A:0<a):
    ∃r:ℝ,0<r ∧ residueU g a=(r:ℂ):=by
  let p:=4*P g (mirrorPlus g a 0)+2*mean g
  have H:conj p=p:=by unfold p;rw [map_add,map_mul,map_mul,map_ofNat,map_ofNat,P_plus_real,mean_real]
  have P:((p.re):ℂ)=p:=by
    apply Complex.ext <;>simp
    have E:=congrArg Complex.im H
    simp only [Complex.conj_im] at E
    linarith
  have A':0<(a:ℝ):=by exact_mod_cast A
  refine ⟨(a:ℝ)^2/4*Real.exp p.re,by positivity,?_⟩
  unfold residueU
  change (a:ℂ)^2/4*Complex.exp p=_
  rw [←P]
  push_cast
  rfl

lemma ratio_zero {g a:ℝ}(G:0<g)(A:0<a):
    mirrorMinus g a 0/mirrorPlus g a 0=(↑((Y g a)⁻¹):ℂ)^2:=by
  rw [minus_zero,mirrorPlus_zero]
  push_cast
  field_simp [Complex.I_ne_zero,Complex.ofReal_ne_zero.mpr (Y_pos G A).ne']
  <;> ring

theorem asymptotic_Y_residue {g:ℝ}(G:0<g)(a L:ℕ)(A:0<a)(φ θ:ℝ):
    Tendsto (fun q:ℝ=>(q:ℂ)^2*Yasym g a L φ θ q) (𝓝[≠] 0)
      (𝓝 (residueQ g a*((↑((Y g a)⁻¹):ℂ)^2)^(2*L+2)*(twist a φ θ:ℂ))):=by
  have A':0<(a:ℝ):=by exact_mod_cast A
  have C:ContinuousAt (fun u=>mirrorMinus g a u/mirrorPlus g a u) 0:=
    (mirrorMinus_cont G A').div (mirrorPlus_cont g a) (plus_ne G A')
  have T:=((C.pow (2*L+2)).tendsto.comp (rapidity_limit g a A)).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  change Tendsto (fun q:ℝ=>(mirrorMinus g a (rapidity g a q)/mirrorPlus g a (rapidity g a q))^(2*L+2)) (𝓝[≠] 0)
    (𝓝 ((mirrorMinus g a 0/mirrorPlus g a 0)^(2*L+2))) at T
  rw [ratio_zero G A'] at T
  have H:=((double_pole_q G a A).mul T).mul_const (twist a φ θ:ℂ)
  apply H.congr'
  exact Eventually.of_forall (fun q=>by change _ * _ * _ = _;unfold Yasym;ring)

#print axioms double_pole_q
#print axioms residueU_positive
#print axioms asymptotic_Y_residue
end AdS5CFT4.Localization.BoundaryDressing
