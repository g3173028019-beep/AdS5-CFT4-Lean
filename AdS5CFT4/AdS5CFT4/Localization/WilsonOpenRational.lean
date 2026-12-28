import AdS5CFT4.Localization.WilsonOpenInverseRoot
/-! The actual reflection-rational factor in Eq.56:
[(1+(x⁻)⁻²)/(1+(x⁺)⁻²)]². In the global inverse-root disk
its real denominator is uniformly positive, hence its actual
unwrapped real phase is Lipschitz without phase-cut ambiguities. -/
noncomputable section
open Real Complex Set Filter
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.WilsonOpen
open Perturbative.BES Perturbative.MagnonRep

def Q(g p:ℝ):ℂ:=1+(invPlus g p)^2
def ratGap(g:ℝ):ℝ:=1-rad g^2
def rat(g p:ℝ):ℝ:= -4*Real.arctan ((Q g p).im/(Q g p).re)
def ratCap(g:ℝ):ℝ:=8*(ampCap g+1)*(1/ratGap g+2/ratGap g^2)

lemma ratGap_pos(g:ℝ):0<ratGap g:=by unfold ratGap;nlinarith [mul_pos (sub_pos.mpr (rad_lt g)) (show 0<1+rad g by positivity [rad_pos g])]
lemma Q_re(g p:ℝ):ratGap g≤(Q g p).re:=by
  have H:=Complex.abs_re_le_norm ((invPlus g p)^2)
  rw [norm_pow] at H
  have R:=pow_le_pow_left₀ (norm_nonneg (invPlus g p)) (invplus_rad g p) 2
  unfold Q ratGap
  rw [Complex.add_re,Complex.one_re]
  linarith [(abs_le.mp H).1]
lemma Q_ne(g p:ℝ):Q g p≠0:=by
  intro E
  have A:=Q_re g p
  rw [E,Complex.zero_re] at A
  linarith [ratGap_pos g]
lemma Q_im_bound(g p:ℝ):|(Q g p).im|≤2:=by
  refine (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_one,norm_pow]
  have U:‖invPlus g p‖≤1:=(invplus_rad g p).trans (rad_lt g).le
  nlinarith [mul_nonneg (sub_nonneg.mpr U) (show 0≤1+‖invPlus g p‖ by positivity)]
lemma Q_diff(g p q:ℝ):‖Q g p-Q g q‖≤2*(ampCap g+1)*|p-q|:=by
  unfold Q
  rw [show 1+(invPlus g p)^2-(1+(invPlus g q)^2)=(invPlus g p-invPlus g q)*(invPlus g p+invPlus g q) by ring,norm_mul]
  have H:‖invPlus g p+invPlus g q‖≤2:=(norm_add_le _ _).trans (by linarith [invplus_rad g p,invplus_rad g q,rad_lt g])
  exact (mul_le_mul (invplus_lip g p q) H (norm_nonneg _) (by positivity [ampCap_nonneg g])).trans_eq (by ring)

lemma quotient_ratGap{a b c d u:ℝ}(U:0<u)(C:u≤c)(D:u≤d)(B:|b|≤2):
    |a/c-b/d|≤|a-b|/u+2*|c-d|/u^2:=by
  have C0:0<c:=U.trans_le C
  have D0:0<d:=U.trans_le D
  rw [show a/c-b/d=(a-b)/c+b*(d-c)/(c*d) by field_simp [C0.ne',D0.ne'];ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_of_pos C0,abs_div,abs_mul,abs_of_pos (mul_pos C0 D0),abs_sub_comm d c]
  have J:u^2≤c*d:=by simpa [pow_two] using mul_le_mul C D U.le C0.le
  exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) U C)
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right B (abs_nonneg _)) (mul_nonneg C0.le D0.le)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) J))

theorem actual_rat_lip(g p q:ℝ):|rat g p-rat g q|≤ratCap g*|p-q|:=by
  have A:|(Q g p).im-(Q g q).im|≤2*(ampCap g+1)*|p-q|:=by rw [←Complex.sub_im];exact (Complex.abs_im_le_norm _).trans (Q_diff _ _ _)
  have B:|(Q g p).re-(Q g q).re|≤2*(ampCap g+1)*|p-q|:=by rw [←Complex.sub_re];exact (Complex.abs_re_le_norm _).trans (Q_diff _ _ _)
  have V:=div_le_div_of_nonneg_right A (ratGap_pos g).le
  have W:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left B (show 0≤(2:ℝ) by norm_num)) (by positivity:0≤ratGap g^2)
  have E:|Real.arctan ((Q g p).im/(Q g p).re)-Real.arctan ((Q g q).im/(Q g q).re)|≤
      2*(ampCap g+1)*|p-q| / ratGap g+2*(2*(ampCap g+1)*|p-q|)/ratGap g^2:=
    (Perturbative.BetheFiniteG.arctan_diff _ _).trans
      ((quotient_ratGap (ratGap_pos g) (Q_re g p) (Q_re g q) (Q_im_bound g q)).trans (add_le_add V W))
  unfold rat
  rw [←mul_sub,abs_mul,abs_of_neg (by norm_num:(-4:ℝ)<0),neg_neg]
  exact (mul_le_mul_of_nonneg_left E (show 0≤(4:ℝ) by norm_num)).trans_eq (by unfold ratCap;ring)

lemma ratCap_nonneg(g:ℝ):0≤ratCap g:=by unfold ratCap;positivity [ampCap_nonneg g,ratGap_pos g]

lemma actual_rat(g p:ℝ):
    phase (rat g p)=((1+(invMinus g p)^2)/(1+(invPlus g p)^2))^2:=by
  have X:Perturbative.BetheFiniteG.W g (p,-p)=1+(invMinus g p)^2:=by
    rw [Perturbative.BetheFiniteG.actual_W,Perturbative.BetheFiniteG.invPlus_flip]
    simp only [Prod.fst,Prod.snd,mul_neg,sub_neg_eq_add,pow_two]
  have T:1+(invMinus g p)^2=conj (Q g p):=by unfold Q;rw [map_add,map_one,map_pow,invminus_conj]
  have Y:Perturbative.BetheFiniteG.W g (-p,p)=Q g p:=by
    rw [Perturbative.BetheFiniteG.W_exchange g (p,-p),X,T,Complex.conj_conj]
  have E:Perturbative.BetheFiniteG.Wr g (p,-p)=(Q g p).re:=by
    rw [←(Perturbative.BetheFiniteG.W_components g (p,-p)).1,X,T,Complex.conj_re]
  have F:Perturbative.BetheFiniteG.Wi g (p,-p)= - (Q g p).im:=by
    rw [←(Perturbative.BetheFiniteG.W_components g (p,-p)).2,X,T,Complex.conj_im]
  have Z:Perturbative.BetheFiniteG.extra g (p,-p)=rat g p:=by
    unfold Perturbative.BetheFiniteG.extra rat
    rw [E,F,neg_div,Real.arctan_neg];ring
  rw [←Z,Perturbative.BetheFiniteG.extra_phase g (p,-p) (by rw [E];exact (ratGap_pos g).trans_le (Q_re g p)),X,Y,Q]

lemma zero_rat(g:ℝ):rat g 0=0:=by simp [rat,Q,invPlus,ρ]
lemma pi_rat(g:ℝ):rat g π=0:=by
  have A:invPlus g π= -(amplitude g π:ℂ)*I:=by
    change (amplitude g π:ℂ)*phase (-(π/2))=_
    rw [Perturbative.BetheFiniteG.phase_components_real,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]
    push_cast;ring
  unfold rat Q
  rw [A,mul_pow,Complex.I_sq]
  simp [Complex.add_im,Complex.mul_im,pow_two]

#print axioms actual_rat
#print axioms actual_rat_lip
end AdS5CFT4.Localization.WilsonOpen
