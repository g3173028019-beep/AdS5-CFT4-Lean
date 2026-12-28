import AdS5CFT4.Gauge.CoulombDiskJostGauss
import AdS5CFT4.Gauge.CoulombDiskCurrentStatic
/-! The actual Coulomb-disk preserved current radial potential
in the common Schrödinger variable is k²[1+3/sinh²(2kz)].
For above-gap ω²=k²(1+4p²), s=e^(−4kz),
ψ=s^(−ip/2)(1−s)^(−1/2) H(s) solves its actual ODE.
The same convergent Gauss function supplies both endpoints. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskJost
open Complex Set Filter FormalMultilinearSeries
open AdS5CFT4.SUSY.Blocks (Regular gauss_radius gauss_ode slope_deriv slope_radius)
open AdS5CFT4.Moduli.RGWall.Disk.CB (k kpos)
open AdS5CFT4.Gauge.CoulombDiskCurrent (commonV)
open scoped Topology ENNReal
theorem actual_H_jet(p:ℝ){s:ℝ}(h: -1<s)(h1:s<1):
    HasDerivAt (H p) (H1 p s) s∧HasDerivAt (H1 p) (H2 p s) s∧
      (s:ℂ)*(1-(s:ℂ))*H2 p s+(cParam p-(aParam+bParam p+1)*(s:ℂ))*H1 p s-aParam*bParam p*H p s=0:=by
  have R:Regular (cParam p):=by intro n e;exact (param_clear p).2.2.2.2 n (eq_neg_of_add_eq_zero_left e)
  have X:‖(s:ℂ)‖ₑ<1:=by
    apply ENNReal.coe_lt_coe.mpr
    change ‖(s:ℂ)‖<1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
    exact ⟨h,h1⟩
  have B:‖(s:ℂ)‖ₑ<(series p).radius:=X.trans_le (gauss_radius _ _ _ R)
  refine ⟨(slope_deriv _ B).comp_ofReal,(slope_deriv _ (B.trans_le (slope_radius _))).comp_ofReal,?_⟩
  exact gauss_ode aParam (bParam p) (cParam p) R X
theorem H_normalization(p:ℝ):H p 0=1:=by
  unfold H series
  rw [Complex.ofReal_zero]
  exact AdS5CFT4.SUSY.Blocks.gauss_normalization _ _ _
def α(p:ℝ):ℂ:= -(p:ℂ)*I/2
def prefactor(p s:ℝ):ℂ:=
  exp (α p*(Real.log s:ℂ)-(Real.log (1-s):ℂ)/2)
def lpref(p s:ℝ):ℂ:=α p/(s:ℂ)+1/(2*(1-(s:ℂ)))
def dlpref(p s:ℝ):ℂ:= -α p/(s:ℂ)^2+1/(2*(1-(s:ℂ))^2)
theorem actual_prefactor_jet(p:ℝ){s:ℝ}(sp:0<s)(su:s<1):
    HasDerivAt (prefactor p) (prefactor p s*lpref p s) s:=by
  have A:=((Real.hasDerivAt_log sp.ne').ofReal_comp).const_mul (α p)
  have B:=(((hasDerivAt_id' s).const_sub (1:ℝ)).log (sub_ne_zero.mpr su.ne')).ofReal_comp
  apply ((A.fun_sub (B.div_const 2)).cexp).congr_deriv
  unfold prefactor lpref
  push_cast
  field_simp [ofReal_ne_zero.mpr sp.ne',show (1-(s:ℂ))≠0 by exact_mod_cast sub_ne_zero.mpr su.ne'];ring
theorem actual_lpref_jet(p:ℝ){s:ℝ}(sp:0<s)(su:s<1):HasDerivAt (lpref p) (dlpref p s) s:=by
  have A:=((hasDerivAt_const s (α p)).div (hasDerivAt_id' s).ofReal_comp (ofReal_ne_zero.mpr sp.ne'))
  have B:=((hasDerivAt_const s (1:ℂ)).div ((((hasDerivAt_id' s).ofReal_comp).const_sub 1).const_mul 2)
    (by exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (by exact_mod_cast su.ne'))))
  apply (A.fun_add B).congr_deriv
  unfold dlpref
  simp
  field_simp [ofReal_ne_zero.mpr sp.ne',show (1-(s:ℂ))≠0 by exact_mod_cast sub_ne_zero.mpr su.ne'] <;>ring
def compactOp(p s:ℝ)(A V W:ℂ):ℂ:=
    (s:ℂ)^2*W+(s:ℂ)*V+((p:ℂ)^2/4-3*(s:ℂ)/(4*(1-(s:ℂ))^2))*A
theorem actual_compact_factor(p:ℝ){s:ℝ}(sp:0<s)(su:s<1)(A V W:ℂ):
    compactOp p s A (V+lpref p s*A) (W+2*lpref p s*V+(lpref p s^2+dlpref p s)*A)=
    (s:ℂ)/(1-(s:ℂ))*((s:ℂ)*(1-(s:ℂ))*W+(cParam p-(aParam+bParam p+1)*(s:ℂ))*V-aParam*bParam p*A):=by
  have E:(α p)^2= -(p:ℂ)^2/4:=by unfold α;ring_nf;rw [I_sq];ring
  unfold compactOp lpref dlpref aParam bParam cParam
  unfold α at *
  field_simp [ofReal_ne_zero.mpr sp.ne',show (1-(s:ℂ))≠0 by exact_mod_cast sub_ne_zero.mpr su.ne']
  ring_nf at *
  simp [I_sq] at *
  <;>ring
def compactField(p s:ℝ):ℂ:=prefactor p s*H p s
def compactD(p s:ℝ):ℂ:=prefactor p s*(H1 p s+lpref p s*H p s)
def compactDD(p s:ℝ):ℂ:=prefactor p s*(H2 p s+2*lpref p s*H1 p s+(lpref p s^2+dlpref p s)*H p s)
theorem actual_compact_jets(p:ℝ){s:ℝ}(sp:0<s)(su:s<1):
    HasDerivAt (compactField p) (compactD p s) s∧HasDerivAt (compactD p) (compactDD p s) s∧
      compactOp p s (compactField p s) (compactD p s) (compactDD p s)=0:=by
  obtain ⟨A,B,C⟩:=actual_H_jet p (by linarith) su
  have P:=actual_prefactor_jet p sp su
  have Q:=actual_lpref_jet p sp su
  refine ⟨?_,?_,?_⟩
  · apply (P.fun_mul A).congr_deriv
    unfold compactD;ring
  · apply (P.fun_mul (B.fun_add (Q.fun_mul A))).congr_deriv
    unfold compactDD;ring
  · have E:=actual_compact_factor p sp su (H p s) (H1 p s) (H2 p s)
    rw [C,mul_zero] at E
    unfold compactOp at E ⊢
    unfold compactD compactDD compactField
    linear_combination prefactor p s*E
def compactCoord(κ z:ℝ):ℝ:=Real.exp (-4*κ*z)
theorem compactCoord_pos(κ z:ℝ):0<compactCoord κ z:=Real.exp_pos _
theorem compactCoord_lt {κ z:ℝ}(kp:0<κ)(zp:0<z):compactCoord κ z<1:=by
  unfold compactCoord
  exact Real.exp_lt_one_iff.mpr (by nlinarith)
theorem compactCoord_jet(κ z:ℝ):HasDerivAt (compactCoord κ) (-4*κ*compactCoord κ z) z:=by
  apply (((hasDerivAt_id' z).const_mul (-4*κ)).exp).congr_deriv
  unfold compactCoord;ring
def jost(κ p z:ℝ):ℂ:=compactField p (compactCoord κ z)
def jostD(κ p z:ℝ):ℂ:=compactD p (compactCoord κ z)*(-4*(κ:ℂ)*(compactCoord κ z:ℂ))
def jostDD(κ p z:ℝ):ℂ:=16*(κ:ℂ)^2*((compactCoord κ z:ℂ)^2*compactDD p (compactCoord κ z)+
    (compactCoord κ z:ℂ)*compactD p (compactCoord κ z))
theorem actual_jost_jets {κ z:ℝ}(kp:0<κ)(zp:0<z)(p:ℝ):
    HasDerivAt (jost κ p) (jostD κ p z) z∧HasDerivAt (jostD κ p) (jostDD κ p z) z:=by
  have A:=actual_compact_jets p (compactCoord_pos κ z) (compactCoord_lt kp zp)
  have B:=compactCoord_jet κ z
  constructor
  · apply (A.1.scomp z B).congr_deriv
    unfold jostD;push_cast;simp;ring
  · apply (((A.2.1.scomp z B)).fun_mul ((B.ofReal_comp).const_mul (-4*(κ:ℂ)))).congr_deriv
    unfold jostDD;push_cast;simp;ring
theorem actual_hyperbolic_weight {κ z:ℝ}(kp:0<κ)(zp:0<z):
    4*Real.sinh (κ*z)^2*Real.cosh (κ*z)^2 = (1-compactCoord κ z)^2/(4*compactCoord κ z):=by
  have E:compactCoord κ z=(Real.exp (κ*z))⁻¹^4:=by
    unfold compactCoord
    rw [show -4*κ*z= -(4*(κ*z)) by ring,Real.exp_neg,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.exp_nat_mul]
    norm_num
  rw [Real.sinh_eq,Real.cosh_eq,Real.exp_neg,E]
  field_simp [(Real.exp_pos (κ*z)).ne'];ring
theorem actual_physical_potential {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z):
    commonV L a z=k L a^2*(1+12*compactCoord (k L a) z/(1-compactCoord (k L a) z)^2):=by
  have H:=actual_hyperbolic_weight (kpos hl ha) hz
  have P:0<compactCoord (k L a) z:=compactCoord_pos _ _
  have Q:1-compactCoord (k L a) z≠0:=sub_ne_zero.mpr (compactCoord_lt (kpos hl ha) hz).ne'
  unfold commonV
  rw [H]
  field_simp [P.ne',Q];ring
theorem actual_jost_original_sch {L a z ω:ℝ}(hl:0<L)(ha:0<a)(hz:0<z)(p:ℝ)
    (M:ω^2=k L a^2*(1+4*p^2)):
    jostDD (k L a) p z+((ω^2-commonV L a z:ℝ):ℂ)*jost (k L a) p z=0:=by
  let κ:=k L a
  let s:=compactCoord κ z
  have P:=compactCoord_pos κ z
  have Q:=compactCoord_lt (kpos hl ha) hz
  have E:compactOp p s (compactField p s) (compactD p s) (compactDD p s)=0:=
    (actual_compact_jets p P Q).2.2
  rw [actual_physical_potential hl ha hz,M]
  change jostDD κ p z+((κ^2*(1+4*p^2)-κ^2*(1+12*s/(1-s)^2):ℝ):ℂ)*jost κ p z=0
  have N:(1-(s:ℂ))≠0:=by exact_mod_cast sub_ne_zero.mpr Q.ne'
  calc
    _=16*(κ:ℂ)^2*compactOp p s (compactField p s) (compactD p s) (compactDD p s):=by
      unfold jostDD jost compactOp
      change 16*(κ:ℂ)^2*((s:ℂ)^2*compactDD p s+(s:ℂ)*compactD p s)+
        ((κ^2*(1+4*p^2)-κ^2*(1+12*s/(1-s)^2):ℝ):ℂ)*compactField p s=_
      push_cast
      field_simp [N];ring
    _=_:=by rw [E,mul_zero]
#print axioms actual_compact_jets
#print axioms actual_jost_jets
#print axioms actual_jost_original_sch
end AdS5CFT4.Gauge.CoulombDiskJost
