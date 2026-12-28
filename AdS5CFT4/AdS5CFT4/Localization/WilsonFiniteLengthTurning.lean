import AdS5CFT4.Localization.WilsonFiniteLengthEExpansion
/-! Actual finite turning point of 1203.1913 App.C (130–137).
Use exact ε = (γ²−1)/γ², A = ρ₀²/ε≥1,
ℓ = γε√[A(A−1)]. This extends the physical small-ε chart
throughout its genuine positive domain. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.WilsonFiniteLength

def Valid(e a:ℝ):Prop:=1≤a ∧ 0<e ∧ e*a<1
def gam(e:ℝ):ℝ:=(Real.sqrt (1-e))⁻¹
def ell(e a:ℝ):ℝ:=gam e*e*Real.sqrt (a*(a-1))
def S(e a:ℝ):ℝ:=1-e*a
def P(e a:ℝ):ℝ:=Real.sqrt (1+e*(a-1))
def compD(e a:ℝ):ℝ:=e*(2*a-1)/(1+e*(a-1))
def r0(e a:ℝ):ℝ:=Real.sqrt (e*a)
def rho(e a t:ℝ):ℝ:=Real.sqrt (e*a+S e a*Real.sin t^2)
def rhoD(e a t:ℝ):ℝ:=S e a*Real.sin t*Real.cos t/rho e a t
def rad(e a x:ℝ):ℝ:= -(ell e a)^2-(gam e^2-1)*x^2+gam e^2*x^4

lemma a_pos{e a:ℝ}(V:Valid e a):0<a:=zero_lt_one.trans_le V.1
lemma e_pos{e a:ℝ}(V:Valid e a):0<e:=V.2.1
lemma ea_pos{e a:ℝ}(V:Valid e a):0<e*a:=mul_pos (e_pos V) (a_pos V)
lemma e_lt{e a:ℝ}(V:Valid e a):e<1:=
  (show e≤e*a by nlinarith [mul_nonneg (e_pos V).le (sub_nonneg.mpr V.1)]).trans_lt V.2.2
lemma S_pos{e a:ℝ}(V:Valid e a):0<S e a:=sub_pos.2 V.2.2
lemma P_pos{e a:ℝ}(V:Valid e a):0<P e a:=by unfold P;positivity [mul_nonneg (e_pos V).le (sub_nonneg.mpr V.1)]
lemma P_sq{e a:ℝ}(V:Valid e a):P e a^2=1+e*(a-1):=Real.sq_sqrt (by nlinarith [mul_nonneg (e_pos V).le (sub_nonneg.mpr V.1)])
lemma gam_pos{e a:ℝ}(V:Valid e a):0<gam e:=inv_pos.2 (Real.sqrt_pos.2 (sub_pos.2 (e_lt V)))
lemma gam_sq{e a:ℝ}(V:Valid e a):gam e^2=(1-e)⁻¹:=by
  unfold gam
  rw [inv_pow,Real.sq_sqrt (sub_nonneg.2 (e_lt V).le)]
lemma comp_pos{e a:ℝ}(V:Valid e a):0<compD e a:=by
  unfold compD
  have U:0<2*a-1:=by linarith [V.1]
  have W:0<1+e*(a-1):=by nlinarith [mul_nonneg (e_pos V).le (sub_nonneg.mpr V.1)]
  exact div_pos (mul_pos (e_pos V) U) W
lemma comp_lt{e a:ℝ}(V:Valid e a):compD e a<1:=by
  unfold compD
  have W:0<1+e*(a-1):=by nlinarith [mul_nonneg (e_pos V).le (sub_nonneg.mpr V.1)]
  rw [div_lt_one W]
  nlinarith [V.2.2]
lemma comp_relation{e a:ℝ}(V:Valid e a):
    P e a^2*compD e a=e*(2*a-1) ∧ P e a^2*(1-compD e a)=S e a:=by
  have H:0<1+e*(a-1):=by nlinarith [mul_nonneg (e_pos V).le (sub_nonneg.mpr V.1)]
  have J:P e a^2*compD e a=e*(2*a-1):=by
    rw [P_sq V,compD]
    field_simp [H.ne']
  refine ⟨J,?_⟩
  rw [mul_sub,J,mul_one,P_sq V,S]
  ring

lemma rad_factor{e a:ℝ}(V:Valid e a)(x:ℝ):
    rad e a x=gam e^2*(x^2-e*a)*(x^2+e*(a-1)):=by
  have H:Real.sqrt (a*(a-1))^2=a*(a-1):=Real.sq_sqrt (mul_nonneg (a_pos V).le (sub_nonneg.mpr V.1))
  have G:gam e^2-1=gam e^2*e:=by
    rw [gam_sq V]
    field_simp [show 1-e≠0 by linarith [e_lt V]]
    ring
  unfold rad ell
  rw [mul_pow,mul_pow,H,G]
  ring

lemma rho_pos{e a:ℝ}(V:Valid e a)(t:ℝ):0<rho e a t:=by
  unfold rho
  exact Real.sqrt_pos.2 (by positivity [ea_pos V,S_pos V])
lemma rho_sq{e a:ℝ}(V:Valid e a)(t:ℝ):
    rho e a t^2=e*a+S e a*Real.sin t^2:=Real.sq_sqrt (by positivity [ea_pos V,S_pos V])
lemma rho_cont(e a:ℝ):Continuous (rho e a):=by unfold rho;fun_prop
lemma rho_zero(e a:ℝ):rho e a 0=r0 e a:=by simp [rho,r0]
lemma rho_end(e a:ℝ):rho e a (π/2)=1:=by unfold rho S;rw [Real.sin_pi_div_two];ring_nf;norm_num
lemma rho_actual{e a:ℝ}(V:Valid e a)(t:ℝ):
    HasDerivAt (rho e a) (rhoD e a t) t:=by
  have H:HasDerivAt (fun z:ℝ=>e*a+S e a*Real.sin z^2) (S e a*(2*Real.sin t*Real.cos t)) t:=by
    convert (((Real.hasDerivAt_sin t).pow 2).const_mul (S e a)).const_add (e*a) using 1 <;> ring
  have J:=H.sqrt (show e*a+S e a*Real.sin t^2≠0 by positivity [ea_pos V,S_pos V])
  change HasDerivAt (rho e a) (S e a*(2*Real.sin t*Real.cos t)/(2*rho e a t)) t at J
  have W:S e a*(2*Real.sin t*Real.cos t)/(2*rho e a t)=rhoD e a t:=by
    unfold rhoD
    field_simp [(rho_pos V t).ne']
  rwa [W] at J

lemma rho_other{e a:ℝ}(V:Valid e a)(t:ℝ):
    rho e a t^2+e*(a-1)=P e a^2*q (compD e a) t:=by
  rw [rho_sq V]
  unfold q
  have H:Real.cos t^2=1-Real.sin t^2:=by nlinarith [Real.sin_sq_add_cos_sq t]
  rw [H]
  have J:=comp_relation V
  calc
    _=e*(2*a-1)+S e a*Real.sin t^2:=by ring
    _=P e a^2*compD e a+(P e a^2*(1-compD e a))*Real.sin t^2:=by rw [J.1,J.2]
    _=_:=by ring

lemma rho_complement{e a:ℝ}(V:Valid e a){t:ℝ}(T:t∈Icc 0 (π/2)):
    Real.sqrt (1-rho e a t^2)=Real.sqrt (S e a)*Real.cos t:=by
  have C:0≤Real.cos t:=Real.cos_nonneg_of_mem_Icc ⟨by linarith [T.1,Real.pi_pos],T.2⟩
  have H:1-rho e a t^2=S e a*Real.cos t^2:=by
    rw [rho_sq V]
    unfold S
    linear_combination (1-e*a)*(Real.sin_sq_add_cos_sq t).symm
  rw [H,Real.sqrt_mul (S_pos V).le,Real.sqrt_sq C]

lemma rad_sqrt{e a:ℝ}(V:Valid e a){t:ℝ}(T:t∈Icc 0 (π/2)):
    Real.sqrt (rad e a (rho e a t))=
      gam e*Real.sqrt (S e a)*Real.sin t*P e a*Real.sqrt (q (compD e a) t):=by
  have N:0≤Real.sin t:=Real.sin_nonneg_of_mem_Icc ⟨T.1,T.2.trans (by linarith [Real.pi_pos])⟩
  have Q:0<q (compD e a) t:=q_pos (comp_pos V) t
  have F:rho e a t^2-e*a=S e a*Real.sin t^2:=by rw [rho_sq V];ring
  rw [rad_factor V,F,rho_other V]
  rw [Real.sqrt_mul (mul_nonneg (sq_nonneg (gam e)) (mul_nonneg (S_pos V).le (sq_nonneg (Real.sin t)))),
      Real.sqrt_mul (sq_nonneg (gam e)),Real.sqrt_mul (S_pos V).le,
      Real.sqrt_mul (sq_nonneg (P e a)),Real.sqrt_sq (gam_pos V).le,Real.sqrt_sq N,
      Real.sqrt_sq (P_pos V).le]
  ring

#print axioms rad_factor
#print axioms rho_actual
#print axioms rad_sqrt
end AdS5CFT4.Localization.WilsonFiniteLength
