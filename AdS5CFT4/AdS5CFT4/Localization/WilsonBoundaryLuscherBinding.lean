import AdS5CFT4.Localization.WilsonBoundaryWeakLuscher
/-! Bind the signed contribution used in (42) to the actual mirror
residue (69). The sign itself is the source's analytic prescription;
the squared amplitude and all normalizations are proved. -/
noncomputable section
open Complex Real Filter Set MeasureTheory Finset
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing

lemma Y_rad{g a:ℝ}(G:0<g)(A:0<a):Y g a=a/(4*g)*(1+rad (g/a)):=by
  have H:0<a/(2*g):=by positivity
  have U:Real.sqrt (4+(a/(2*g))^2)=a/(2*g)*rad (g/a):=by
    have B:0≤a/(2*g)*rad (g/a):=mul_nonneg H.le (rad_ge _ |>.trans' zero_le_one)
    have E:(a/(2*g)*rad (g/a))^2=4+(a/(2*g))^2:=by
      rw [mul_pow,rad_sq]
      field_simp [G.ne',A.ne']
      ring
    have D:=Real.sq_sqrt (show 0≤4+(a/(2*g))^2 by positivity)
    nlinarith [Real.sqrt_nonneg (4+(a/(2*g))^2)]
  unfold Y
  rw [U]
  ring
lemma propagation_bind{g:ℝ}(G:0<g)(a:ℕ)(A:0<a):
    prop (g/a)=(Y g a)⁻¹^2:=by
  have A':0<(a:ℝ):=by exact_mod_cast A
  rw [prop_factor,Y_rad G A']
  field_simp [G.ne',A'.ne',(show 1+rad (g/a)≠0 by positivity [rad_pos (g/a)])]
  <;> ring

lemma cast_real_of_conj{x:ℂ}(H:conj x=x):((x.re):ℂ)=x:=by
  apply Complex.ext <;>simp
  have E:=congrArg Complex.im H
  simp only [Complex.conj_im] at E
  linarith
lemma F_squared(g:ℝ)(a:ℕ):
    ((signedF g a:ℂ)^2)=Complex.exp (4*P g (mirrorPlus g a 0)+2*mean g):=by
  unfold signedF commonF relativeF
  push_cast
  rw [cast_real_of_conj (P_plus_real _ _),cast_real_of_conj (mean_real _),←Complex.exp_add,←Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring
lemma residueQ_bind(g:ℝ)(a:ℕ):
    residueQ g a=((↑((a:ℝ)/rad (g/a)):ℂ)^2)*((signedF g a:ℂ)^2):=by
  rw [residue_q_formula,F_squared]
  have H:rad (g/a)≠0:=(rad_pos _).ne'
  congr 1
  norm_cast
  rw [div_pow,rad_sq,div_pow]
  push_cast
  ring

def signedAmplitude(g:ℝ)(a L:ℕ)(φ θ:ℝ):ℝ:=
    2*(Real.cos φ-Real.cos θ)*Real.sin (a*φ)/Real.sin φ*
      (-1:ℝ)^a*((a:ℝ)/rad (g/a))*signedF g a*prop (g/a)^(L+1)

theorem squared_amplitude{g:ℝ}(G:0<g)(a L:ℕ)(A:0<a)(φ θ:ℝ):
    (↑(signedAmplitude g a L φ θ)^2:ℂ)=
      residueQ g a*((↑((Y g a)⁻¹):ℂ)^2)^(2*L+2)*(twist a φ θ:ℂ):=by
  rw [residueQ_bind]
  unfold signedAmplitude twist
  rw [propagation_bind G a A]
  push_cast
  simp only [mul_pow,div_pow]
  rw [show ((-1:ℂ)^a)^2=1 by rw [←pow_mul,mul_comm a 2,pow_mul];norm_num]
  rw [show (2*L+2:ℕ)=2*(L+1) by omega,pow_mul]
  ring

theorem true_signed_pole{g:ℝ}(G:0<g)(a L:ℕ)(A:0<a)(φ θ:ℝ):
    Tendsto (fun q:ℝ=>(q:ℂ)^2*Yasym g a L φ θ q) (𝓝[≠] 0)
      (𝓝 ((signedAmplitude g a L φ θ:ℂ)^2)):=by
  rw [squared_amplitude G a L A φ θ]
  exact asymptotic_Y_residue G a L A φ θ

lemma Lzero_readout(g:ℝ)(a:ℕ)(φ θ:ℝ):pref φ θ*sourceTerm g φ a= -signedAmplitude g a 0 φ θ/2:=by
  unfold pref sourceTerm signedAmplitude
  norm_num
  ring

#print axioms true_signed_pole
#print axioms Lzero_readout
end AdS5CFT4.Localization.BoundaryDressing
