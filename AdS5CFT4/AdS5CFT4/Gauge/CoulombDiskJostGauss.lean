import AdS5CFT4.SUSY.GaussEquation
import AdS5CFT4.Gauge.ROpticalGaussSum
/-! Actual Gauss horizon series of the preserved Coulomb-disk
spin-one Schrödinger equation, after the source-singular
(1-s)^(-1/2) factor. Its connection has C−a−b=2.
Independent proof of its Gamma value by a difference of two
verified gap-one telescoping sums, using the actual Mathlib
Pochhammer series. No Gauss endpoint formula is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskJost
open Complex Real Filter Set Finset
open AdS5CFT4.SUSY.Blocks (gauss slope gauss_radius gauss_ode gauss_normalization)
open AdS5CFT4.Gauge.ROptics.Source (rise rise_first rise_succ rn clear term connection partial_limit)
open scoped Topology BigOperators ENNReal
def aParam:ℂ:= -1/2
def bParam(p:ℝ):ℂ:= -1/2-(p:ℂ)*I
def cParam(p:ℝ):ℂ:=1-(p:ℂ)*I
def coefficient2(a b:ℂ)(n:ℕ):ℂ:=rise a n*rise b n/(rise (2+a+b) n*(n.factorial:ℂ))
theorem actual_coeff_shift (a b:ℂ)(n:ℕ):
    (a-b)*coefficient2 a b n=a*term (a+1) b n-b*term a (b+1) n:=by
  have R(a:ℂ):a*rise (a+1) n=rise a n*(a+n):=by
    rw [add_comm a (1:ℂ),←rise_first a n,rise_succ]
  unfold coefficient2 term
  rw [show 1+(a+1)+b=2+a+b by ring,show 1+a+(b+1)=2+a+b by ring]
  have E:(a-b)*(rise a n*rise b n)=a*(rise (a+1) n*rise b n)-b*(rise a n*rise (b+1) n):=by
    rw [←mul_assoc a (rise (a+1) n),R a,show b*(rise a n*rise (b+1) n)=rise a n*(b*rise (b+1) n) by ring,R b]
    ring
  simp only [div_eq_mul_inv]
  linear_combination (rise (2+a+b) n*(n.factorial:ℂ))⁻¹*E
def connection2(a b:ℂ):ℂ:=Gamma (2+a+b)/(Gamma (a+2)*Gamma (b+2))
theorem clear_positive {c:ℂ}(p:0<c.re):clear c:=by
  intro n e
  have E:=congrArg Complex.re e
  simp at E
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]
theorem param_clear(p:ℝ):clear (1+aParam)∧clear (1+bParam p)∧clear (2+aParam)∧
    clear (2+bParam p)∧clear (cParam p):=by
  refine ⟨clear_positive ?_,clear_positive ?_,clear_positive ?_,clear_positive ?_,clear_positive ?_⟩ <;>
    norm_num [aParam,bParam,cParam,Complex.mul_re]
theorem actual_gap2_params(a b:ℂ)(ab:a≠b)
    (ha:clear (1+a))(hb:clear (1+b))(hA:clear (2+a))(hB:clear (2+b))(hc:clear (2+a+b)):
    Tendsto (fun n=>∑j∈Finset.range n,coefficient2 a b j) atTop (𝓝 (connection2 a b)):=by
  have c1:clear (1+(a+1)+b):=by convert hc using 1;ring
  have c2:clear (1+a+(b+1)):=by convert hc using 1;ring
  have A:=partial_limit (a:=a+1) (b:=b) (by convert hA using 1;ring) hb c1
  have B:=partial_limit (a:=a) (b:=b+1) ha (by convert hB using 1;ring) c2
  have X:=((A.const_mul a).sub (B.const_mul b)).div_const (a-b)
  have G: a*connection (a+1) b-b*connection a (b+1)=(a-b)*connection2 a b:=by
    have d:1+a≠0:=by simpa using ha 0
    have e:1+b≠0:=by simpa using hb 0
    have gA:Gamma (a+2)=(1+a)*Gamma (1+a):=by
      rw [show a+2=(1+a)+1 by ring,Gamma_add_one _ d]
    have gB:Gamma (b+2)=(1+b)*Gamma (1+b):=by
      rw [show b+2=(1+b)+1 by ring,Gamma_add_one _ e]
    unfold connection connection2
    rw [show 1+(a+1)+b=2+a+b by ring,show 1+a+(b+1)=2+a+b by ring,
      show 1+(a+1)=a+2 by ring,show 1+(b+1)=b+2 by ring,gA,gB]
    field_simp [d,e,Gamma_ne_zero ha,Gamma_ne_zero hb];ring
  have T:Tendsto (fun n=>(a*(∑j∈Finset.range n,term (a+1) b j)-
      b*(∑j∈Finset.range n,term a (b+1) j))/(a-b)) atTop (𝓝 (connection2 a b)):=by
    have Z:(a*connection (a+1) b-b*connection a (b+1))/(a-b)=connection2 a b:=by
      rw [G];field_simp [sub_ne_zero.mpr ab]
    rw [Z] at X
    exact X
  apply T.congr
  intro n
  symm
  apply (eq_div_iff (sub_ne_zero.mpr ab)).2
  rw [mul_comm,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _=>actual_coeff_shift a b j)
theorem rise_poch(c:ℂ)(n:ℕ):rise c n=(ascPochhammer ℂ n).eval c:=by
  induction n with
  | zero =>simp [rise]
  | succ n ih=>rw [rise_succ,ih,ascPochhammer_succ_eval]
theorem actual_series_coeff(a b:ℂ)(n:ℕ):
    (gauss a b (2+a+b)).coeff n=coefficient2 a b n:=by
  simp only [gauss,ordinaryHypergeometricSeries,FormalMultilinearSeries.coeff_ofScalars,ordinaryHypergeometricCoefficient]
  unfold coefficient2
  simp only [rise_poch,div_eq_mul_inv,mul_inv_rev]
  ring
def series(p:ℝ):AdS5CFT4.SUSY.Blocks.ScalarSeries:=gauss aParam (bParam p) (cParam p)
def H(p s:ℝ):ℂ:=(series p).sum (s:ℂ)
def H1(p s:ℝ):ℂ:=(slope (series p)).sum (s:ℂ)
def H2(p s:ℝ):ℂ:=(slope (slope (series p))).sum (s:ℂ)
def uvAmp(p:ℝ):ℂ:=connection2 aParam (bParam p)
theorem c_relation(p:ℝ):cParam p=2+aParam+bParam p:=by unfold cParam aParam bParam;ring
theorem actual_gauss_Abel {p:ℝ}(pp:0<p):
    Tendsto (H p) (𝓝[<] (1:ℝ)) (𝓝 (uvAmp p)):=by
  obtain ⟨A,B,C,D,E⟩:=param_clear p
  have ab:aParam≠bParam p:=by intro h;have Q:=congrArg Complex.im h;simp [aParam,bParam,Complex.mul_im] at Q;linarith
  have P:=actual_gap2_params aParam (bParam p) ab A B C D (by rwa [←c_relation])
  have T:Tendsto (fun s:ℝ=>∑' j,coefficient2 aParam (bParam p) j*(s:ℂ)^j) (𝓝[<] 1) (𝓝 (uvAmp p)):=
    (Complex.tendsto_tsum_powerSeries_nhdsWithin_lt P).comp tendsto_map
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num:(0:ℝ)<1))] with s hs sp
  have R:AdS5CFT4.SUSY.Blocks.Regular (cParam p):=by intro n h;exact E n (eq_neg_of_add_eq_zero_left h)
  have X:‖(s:ℂ)‖ₑ<1:=by apply ENNReal.coe_lt_coe.mpr;change ‖(s:ℂ)‖<1;simpa [Complex.norm_real,abs_of_pos (show 0<s from sp)] using (show s<1 from hs)
  have N:‖(s:ℂ)‖ₑ<(series p).radius:=X.trans_le (gauss_radius _ _ _ R)
  have Z:HasSum (fun n=>(s:ℂ)^n*(series p).coeff n) (H p s):=AdS5CFT4.SUSY.Blocks.powers _ N
  rw [←Z.tsum_eq]
  apply tsum_congr
  intro n
  unfold series
  rw [c_relation,actual_series_coeff]
  ring
#print axioms actual_gap2_params
#print axioms actual_gauss_Abel
end AdS5CFT4.Gauge.CoulombDiskJost
