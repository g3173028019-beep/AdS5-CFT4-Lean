import AdS5CFT4.Localization.WilsonBoundaryMirrorRoots
/-! The actual local pair of mirror roots satisfies both Zhukovsky
mass relations with the physical exterior/interior choice.
The measured contour limits follow at the regular roots off the circle. -/
noncomputable section
open Complex Real Filter Set MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.BoundaryDressing

lemma Y_pos{g a:ℝ}(G:0<g)(A:0<a):0<Y g a:=zero_lt_one.trans (Y_gt G A)
lemma plus_norm_gt{g a:ℝ}(G:0<g)(A:0<a):1<‖mirrorPlus g a 0‖:=by
  rw [mirrorPlus_norm,abs_of_pos (Y_pos G A)]
  exact Y_gt G A
lemma plus_ne{g a:ℝ}(G:0<g)(A:0<a):mirrorPlus g a 0≠0:=by
  intro E
  have H:=plus_norm_gt G A
  rw [E,norm_zero] at H
  linarith

lemma minus_zero_neg_inv(g a:ℝ):mirrorMinus g a 0= -(mirrorPlus g a 0)⁻¹:=by
  unfold mirrorMinus
  rw [mirrorPlus_zero,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul,inv_neg]
lemma minus_zero(g a:ℝ):mirrorMinus g a 0=I*(↑((Y g a)⁻¹):ℂ):=by
  rw [minus_zero_neg_inv,mirrorPlus_zero,mul_inv_rev,Complex.ofReal_inv,Complex.inv_I]
  ring
lemma minus_norm_lt{g a:ℝ}(G:0<g)(A:0<a):‖mirrorMinus g a 0‖<1:=by
  unfold mirrorMinus
  apply inv_interior
  simpa using plus_norm_gt G A

lemma mirrorMinus_cont{g a:ℝ}(G:0<g)(A:0<a):ContinuousAt (mirrorMinus g a) 0:=by
  unfold mirrorMinus
  exact (Complex.continuous_conj.continuousAt.comp (mirrorPlus_cont g a)).inv₀
    (by simp [plus_ne G A])

lemma W_conj(x:ℂ):W (conj x)=conj (W x):=by unfold W;rw [map_add,map_inv₀]

lemma sheets{g a:ℝ}(G:0<g)(A:0<a):
    ∀ᶠ u in 𝓝 (0:ℝ),1<‖mirrorPlus g a u‖ ∧ ‖mirrorMinus g a u‖<1 ∧
      W (mirrorPlus g a u)=mirrorW g a u ∧ W (mirrorMinus g a u)=conj (mirrorW g a u):=by
  have R:Continuous (discr g a):=by unfold discr mirrorW;fun_prop
  have E:0<(discr g a 0).re:=by rw [discr_zero,Complex.ofReal_re];positivity
  have D:∀ᶠ u in 𝓝 (0:ℝ),0<(discr g a u).re:=
    ((Complex.continuous_re.comp R).continuousAt).eventually (lt_mem_nhds E)
  have U:∀ᶠ u in 𝓝 (0:ℝ),1<‖mirrorPlus g a u‖:=
    (continuous_norm.continuousAt.comp (mirrorPlus_cont g a)).eventually (lt_mem_nhds (plus_norm_gt G A))
  filter_upwards [D,U] with u D U
  have H:=mirror_shell D
  refine ⟨U,inv_interior (by simpa using U),H,?_⟩
  rw [mirrorMinus,W_inv,W_conj,H]

lemma P_plus_cont{g a:ℝ}(G:0<g)(A:0<a):ContinuousAt (fun u=>P g (mirrorPlus g a u)) 0:=
  (P_cont g (plus_norm_gt G A).ne').comp (mirrorPlus_cont g a)
lemma P_minus_cont{g a:ℝ}(G:0<g)(A:0<a):ContinuousAt (fun u=>P g (mirrorMinus g a u)) 0:=
  (P_cont g (minus_norm_lt G A).ne).comp (mirrorMinus_cont G A)
lemma P_plus_real(g a:ℝ):conj (P g (mirrorPlus g a 0))=P g (mirrorPlus g a 0):=by
  rw [mirrorPlus_zero,imaginary_real]
lemma P_zero_relation{g a:ℝ}(G:0<g)(A:0<a):
    P g (mirrorMinus g a 0)= -mean g-P g (mirrorPlus g a 0):=by
  rw [minus_zero_neg_inv,parity]
  linear_combination inversion g (plus_ne G A) (plus_norm_gt G A).ne'

#print axioms sheets
#print axioms P_zero_relation
end AdS5CFT4.Localization.BoundaryDressing
