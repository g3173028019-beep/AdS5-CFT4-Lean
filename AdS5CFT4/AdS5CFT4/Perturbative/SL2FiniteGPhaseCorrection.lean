import AdS5CFT4.Perturbative.BETHEFiniteGRapidityGaudin

/-! Sector-correct physical scalar SL(2) scattering phase of the
hexagon source (1505.06745, Eq.3 and App.I), not the SU(2) BDS factor.
The h/h_rev source identity adds the ratio of actual exterior Z
factors squared. We keep that physical formula explicit; no full
matrix scattering or all-loop norm theorem is inferred. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Complex BES MagnonRep Set Filter
open scoped Topology ComplexConjugate

def W(g:ℝ)(z:ℝ×ℝ):ℂ:=1-((amplitude g z.1*amplitude g z.2:ℝ):ℂ)*phase ((z.1-z.2)/2)
def Wr(g:ℝ)(z:ℝ×ℝ):ℝ:=1-amplitude g z.1*amplitude g z.2*Real.cos ((z.1-z.2)/2)
def Wi(g:ℝ)(z:ℝ×ℝ):ℝ:= -(amplitude g z.1*amplitude g z.2*Real.sin ((z.1-z.2)/2))
def extra(g:ℝ)(z:ℝ×ℝ):ℝ:= 4*Real.arctan (Wi g z/Wr g z)
def angleSL2(g:ℝ)(z:ℝ×ℝ):ℝ:=pairAngle g z - 4*theta g z.1 z.2 + extra g z
def factorSL2(g:ℝ)(z:ℝ×ℝ):ℂ:=pairFactor g z.1 z.2 * phase (-4*theta g z.1 z.2) * (W g z/W g (z.2,z.1))^2

theorem actual_W(g:ℝ)(z:ℝ×ℝ):W g z=1-invMinus g z.1*invPlus g z.2:=by
  unfold W amplitude invMinus invPlus
  push_cast
  rw [show (z.1-z.2)/2=z.1/2+ -(z.2/2) by ring,phase_add]
  ring

theorem W_components(g:ℝ)(z:ℝ×ℝ):(W g z).re=Wr g z ∧ (W g z).im=Wi g z:=by
  have E(t:ℝ):phase t=(Real.cos t:ℂ)+(Real.sin t:ℂ)*I:=by
    unfold phase
    rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  unfold W Wr Wi
  rw [E]
  constructor <;> simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im] <;> ring

theorem W_exchange(g:ℝ)(z:ℝ×ℝ):W g (z.2,z.1)=conj (W g z):=by
  apply Complex.ext
  · rw [(W_components g _).1,Complex.conj_re,(W_components g z).1]
    unfold Wr
    simp only [show (z.2-z.1)/2= -((z.1-z.2)/2) by ring,Real.cos_neg]
    ring
  · rw [(W_components g _).2,Complex.conj_im,(W_components g z).2]
    unfold Wi
    simp only [show (z.2-z.1)/2= -((z.1-z.2)/2) by ring,Real.sin_neg]
    ring

theorem Wr_bound{g G:ℝ}(H:|g| ≤ G){z:ℝ×ℝ}(P:z∈jointChart G):
    (3:ℝ)/4 ≤ Wr g z:=by
  have A:=amp_small_chart H (pairChart_closed_bound P.1)
  have B:=amp_small_chart H (pairChart_closed_bound P.2)
  have T:|amplitude g z.1*amplitude g z.2*Real.cos ((z.1-z.2)/2)| ≤ 1/4:=by
    rw [abs_mul,abs_mul]
    have Q:=mul_le_mul A B (abs_nonneg _) (by norm_num:0 ≤ (1:ℝ)/2)
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans (by linarith)
  unfold Wr
  linarith [(abs_le.mp T).2]

theorem extra_phase(g:ℝ)(z:ℝ×ℝ)(P:0<Wr g z):
    phase (extra g z)=(W g z/W g (z.2,z.1))^2:=by
  let x:=Wr g z
  let y:=Wi g z
  have E:W g z=(x:ℂ)+(y:ℂ)*I:=by
    exact (Complex.re_add_im (W g z)).symm.trans (by rw [(W_components g z).1,(W_components g z).2])
  have N:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr P.ne'
  have M:(x:ℂ)+(y:ℂ)*I≠0:=by
    intro H;have Q:=congrArg Complex.re H;simp at Q
    exact P.ne' Q
  have K:(x:ℂ)-(y:ℂ)*I≠0:=by
    intro H;have Q:=congrArg Complex.re H;simp at Q
    exact P.ne' Q
  have R:(1:ℂ)-I*((y/x:ℝ):ℂ)≠0:=by
    intro H;have Q:=congrArg Complex.re H;simp at Q
  have L:phase (2*Real.arctan (y/x))=W g z/conj (W g z):=by
    rw [physical_rational_phase,E]
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    have S: (x:ℂ)+(y:ℂ)* -I=(x:ℂ)-(y:ℂ)*I:=by ring
    rw [S]
    field_simp [N,K,R] <;>ring
  unfold extra
  change phase (4*Real.arctan (y/x))=_
  rw [show 4*Real.arctan (y/x)=2*Real.arctan (y/x)+2*Real.arctan (y/x) by ring,
    phase_add,L,W_exchange,pow_two]

theorem actual_SL2_phase(g G:ℝ)(z:ℝ×ℝ)(H:|g| ≤ G)(P:z∈jointChart G)
    (N:rapidity g z.1-rapidity g z.2≠0):
    phase (angleSL2 g z)=factorSL2 g z:=by
  unfold angleSL2 factorSL2
  rw [phase_add,sub_eq_add_neg,phase_add,pair_angle_actual _ _ N,
    extra_phase _ _ (by linarith [Wr_bound H P]),show -(4*theta g z.1 z.2)= -4*theta g z.1 z.2 by ring]

theorem amp_odd(g p:ℝ):amplitude g (-p)= -amplitude g p:=by
  unfold amplitude ρ
  rw [energy_even,show -p/2= -(p/2) by ring,Real.sin_neg]
  ring

def pairExtra(g p:ℝ):ℝ:= 4*Real.arctan ((amplitude g p)^2*Real.sin p/(1+(amplitude g p)^2*Real.cos p))
def anglePairSL2(g p:ℝ):ℝ:=scatteringAngle g p - 4*theta g p (-p) + pairExtra g p

theorem opposite_extra(g p:ℝ):extra g (p,-p)=pairExtra g p:=by
  unfold extra Wr Wi pairExtra
  rw [amp_odd,show (p- -p)/2=p by ring]
  ring_nf

theorem opposite_SL2{g p:ℝ}(P:0<p)(Q:p ≤ 1):
    angleSL2 g (p,-p)=anglePairSL2 g p:=by
  unfold angleSL2 anglePairSL2
  rw [opposite_angle_match P Q,opposite_extra]

#print axioms actual_SL2_phase
#print axioms opposite_SL2
end AdS5CFT4.Perturbative.BetheFiniteG
