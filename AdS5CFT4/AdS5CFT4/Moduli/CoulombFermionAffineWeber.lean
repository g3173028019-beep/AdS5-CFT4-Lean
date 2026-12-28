import AdS5CFT4.Moduli.CoulombFermionAffineHamiltonian
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
noncomputable section
namespace AdS5CFT4.Moduli.FermionAffine
open Real Complex Set Filter
open scoped Topology ComplexConjugate
def κ(v b:ℝ):ℝ:=b^2/(2*v)
def par(v b:ℝ):ℂ:= -(1/2:ℂ)+Complex.I*(κ v b:ℂ)
def slope(v:ℝ):ℂ:=(1+Complex.I)*(Real.sqrt v:ℂ)
def Z(v t:ℝ):ℂ:=slope v*(t:ℂ)
def N(v b:ℝ):ℂ:=(Real.exp (-Real.pi*κ v b/4):ℝ)
def phase(v b t:ℝ):ℂ:=Complex.exp (Complex.I*((v*t^2/2+κ v b*Real.log (Real.sqrt (2*v)*t):ℝ):ℂ))
lemma phase_norm(v b t:ℝ):‖phase v b t‖=1:=by
 unfold phase
 rw [Complex.norm_exp]
 simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_self,Real.exp_zero]
lemma phase_norm_sq(v b t:ℝ):Complex.normSq (phase v b t)=1:=by rw [←Complex.sq_norm,phase_norm];norm_num
/-- Holomorphic parabolic-cylinder solution data (DLMF 12.2.2). -/
structure WeberJet(a:ℂ) where
 U:ℂ→ℂ
 D:ℂ→ℂ
 DD:ℂ→ℂ
 first:∀z,HasDerivAt U (D z) z
 second:∀z,HasDerivAt D (DD z) z
 ode:∀z,DD z=(z^2/4+a)*U z
lemma slope_sq {v:ℝ}(vp:0<v):slope v^2=(2:ℂ)*Complex.I*(v:ℂ):=by
 unfold slope
 rw [mul_pow,show ((Real.sqrt v:ℝ):ℂ)^2=(v:ℂ) by exact_mod_cast Real.sq_sqrt vp.le]
 ring_nf;rw [Complex.I_sq];ring
lemma shifted_factor {v:ℝ}(vp:0<v)(b t:ℝ):
 (-slope v)^2*(((-slope v)*(t:ℂ))^2/4+par v b)= -shiftedFreq v b t:=by
 rw [neg_sq,mul_pow,neg_sq,slope_sq vp]
 unfold par κ shiftedFreq
 push_cast
 have h:(v:ℂ)≠0:=by exact_mod_cast vp.ne'
 field_simp [h]
 ring_nf;rw [Complex.I_sq];ring
lemma affine_jet {a:ℂ}(F:WeberJet a)(s c:ℂ)(t:ℝ):
 HasDerivAt (fun u:ℝ=>c*F.U (s*(u:ℂ))) (c*F.D (s*(t:ℂ))*s) t:=by
 have J:HasDerivAt (fun z:ℂ=>s*z) s (t:ℂ):=by simpa using ((hasDerivAt_id' (t:ℂ)).const_mul s)
 have H:=((F.first (s*(t:ℂ))).comp (t:ℂ) J).comp_ofReal.const_mul c
 convert H using 1
 · rfl
 · ring
lemma affine_second {a:ℂ}(F:WeberJet a)(s c:ℂ)(t:ℝ):
 HasDerivAt (fun u:ℝ=>c*F.D (s*(u:ℂ))*s) (c*F.DD (s*(t:ℂ))*s^2) t:=by
 have J:HasDerivAt (fun z:ℂ=>s*z) s (t:ℂ):=by simpa using ((hasDerivAt_id' (t:ℂ)).const_mul s)
 have H:=(((F.second (s*(t:ℂ))).comp (t:ℂ) J).comp_ofReal.const_mul c).mul_const s
 convert H using 1
 · rfl
 · ring
def incoming {v:ℝ}(vp:0<v)(b:ℝ)(F:WeberJet (par v b)):UpperMode v b where
 f:=fun t=>N v b*F.U ((-slope v)*(t:ℂ))
 df:=fun t=>N v b*F.D ((-slope v)*(t:ℂ))*(-slope v)
 ddf:=fun t=>N v b*F.DD ((-slope v)*(t:ℂ))*(-slope v)^2
 first:=affine_jet F (-slope v) (N v b)
 second:=affine_second F (-slope v) (N v b)
 ode:=fun t=>by
   rw [F.ode]
   calc
    _=(-slope v)^2*(((-slope v)*(t:ℂ))^2/4+par v b)*(N v b*F.U ((-slope v)*(t:ℂ))):=by ring
    _=_:=by rw [shifted_factor vp]
def sourceCoeff(v b:ℝ):ℂ:=Complex.I*Complex.exp (Complex.I*(Real.pi:ℂ)*par v b)
def sourceMix(v b:ℝ):ℂ:=(Real.sqrt (2*Real.pi):ℂ)/Complex.Gamma (1/2+par v b)*
 Complex.exp (Complex.I*(Real.pi:ℂ)*(par v b/2-1/4))
/-- Explicit DLMF source 12.2.19 upper sign, 12.8.2 recurrence and
leading ray asymptotic 12.9.1. No transition probability is assumed. -/
structure Branches(v b:ℝ) where
 W:WeberJet (par v b)
 other:ℂ→ℂ
 raised:ℂ→ℂ
 connection:∀z,W.U z=sourceCoeff v b*W.U (-z)+sourceMix v b*other (Complex.I*z)
 recurrence:∀z,W.D z= -(z/2)*W.U z-(par v b+1/2)*raised z
 outLimit:Tendsto (fun t=>phase v b t*(N v b*W.U (Z v t))) atTop (𝓝 1)
 otherLimit:Tendsto (fun t=>other (-Complex.I*Z v t)) atTop (𝓝 0)
 raisedLimit:Tendsto (fun t=>raised (Z v t)) atTop (𝓝 0)
lemma sourceCoeff_exact(v b:ℝ):sourceCoeff v b=(Real.exp (-Real.pi*κ v b):ℂ):=by
 unfold sourceCoeff par
 rw [show Complex.I*(Real.pi:ℂ)*(-(1/2:ℂ)+Complex.I*(κ v b:ℂ))=
    ((-Real.pi*κ v b:ℝ):ℂ)+(-(Real.pi:ℂ)/2)*Complex.I by push_cast;ring_nf;rw [Complex.I_sq];ring,
    Complex.exp_add,Complex.exp_neg_pi_div_two_mul_I,←Complex.ofReal_exp]
 ring_nf;rw [Complex.I_sq];ring
lemma sourceCoeff_norm {v:ℝ}(vp:0<v)(b:ℝ):Complex.normSq (sourceCoeff v b)=Real.exp (-Real.pi*b^2/v):=by
 rw [sourceCoeff_exact,Complex.normSq_ofReal,pow_two,←Real.exp_add]
 congr 1;unfold κ;field_simp [vp.ne'] <;>ring
lemma lower_in_exact {v b:ℝ}(vp:0<v)(bp:b≠0)(S:Branches v b)(t:ℝ):
 lower (incoming vp b S.W) t=
 (N v b*Complex.I*slope v*(par v b+1/2)/(b:ℂ))*S.raised ((-slope v)*(t:ℂ)):=by
 change (Complex.I*(N v b*S.W.D ((-slope v)*(t:ℂ))*(-slope v))-((v*t:ℝ):ℂ)*(N v b*S.W.U ((-slope v)*(t:ℂ))))/(b:ℂ)=_
 rw [S.recurrence]
 have H:(b:ℂ)≠0:=by exact_mod_cast bp
 push_cast
 field_simp [H]
 ring_nf
 rw [slope_sq vp]
 ring_nf
 rw [Complex.I_sq]
 ring
lemma out_norm_limit {v b:ℝ}(S:Branches v b):
 Tendsto (fun t=>Complex.normSq (N v b*S.W.U (Z v t))) atTop (𝓝 1):=by
 have H:=Complex.continuous_normSq.continuousAt.tendsto.comp S.outLimit
 simpa [Function.comp_def,Complex.normSq_mul,phase_norm_sq] using H
lemma lower_in_limit {v b:ℝ}(vp:0<v)(bp:b≠0)(S:Branches v b):
 Tendsto (fun t=>lower (incoming vp b S.W) t) atBot (𝓝 0):=by
 have A:=S.raisedLimit.comp (tendsto_neg_atBot_atTop:Tendsto (fun t:ℝ=> -t) atBot atTop)
 have B:Tendsto (fun t:ℝ=>S.raised ((-slope v)*(t:ℂ))) atBot (𝓝 0):=by
   apply A.congr;intro t
   simp [Function.comp_def,Z]
 have T:=B.const_mul (N v b*Complex.I*slope v*(par v b+1/2)/(b:ℂ))
 rw [mul_zero] at T
 exact T.congr (fun t=>(lower_in_exact vp bp S t).symm)
theorem normalized_incoming {v b:ℝ}(vp:0<v)(bp:b≠0)(S:Branches v b)(t:ℝ):
 normRead (fromUpper bp (incoming vp b S.W)) t=1:=by
 let M:=fromUpper bp (incoming vp b S.W)
 have T:=(out_norm_limit S).comp (tendsto_neg_atBot_atTop:Tendsto (fun t:ℝ=> -t) atBot atTop)
 have F:Tendsto (fun t=>Complex.normSq (M.f t)) atBot (𝓝 1):=by
   apply T.congr;intro t
   simp [Function.comp_def,M,fromUpper,incoming,Z]
 have G:Tendsto (fun t=>Complex.normSq (M.g t)) atBot (𝓝 0):=by
   have E:=Complex.continuous_normSq.continuousAt.tendsto.comp (lower_in_limit vp bp S)
   simpa [Function.comp_def,M,fromUpper] using E
 have A:Tendsto (normRead M) atBot (𝓝 1):=by
   change Tendsto (fun t=>Complex.normSq (M.f t)+Complex.normSq (M.g t)) atBot (𝓝 1)
   simpa using F.add G
 have B:Tendsto (normRead M) atBot (𝓝 (normRead M 0)):=
   tendsto_const_nhds.congr (fun s=>(actual_norm_const M s).symm)
 exact (actual_norm_const M t).trans (tendsto_nhds_unique B A)
lemma other_phase_limit {v b:ℝ}(S:Branches v b):
 Tendsto (fun t=>phase v b t*(N v b*S.other (-Complex.I*Z v t))) atTop (𝓝 0):=by
 rw [tendsto_zero_iff_norm_tendsto_zero]
 have T:=(continuous_norm.continuousAt.tendsto.comp S.otherLimit).const_mul ‖N v b‖
 simpa [Function.comp_def,norm_mul,phase_norm] using T
lemma outgoing_component {v b:ℝ}(vp:0<v)(S:Branches v b):
 Tendsto (fun t=>phase v b t*(incoming vp b S.W).f t) atTop (𝓝 (sourceCoeff v b)):=by
 have T:=(S.outLimit.const_mul (sourceCoeff v b)).add ((other_phase_limit S).const_mul (sourceMix v b))
 simp only [mul_one,mul_zero,add_zero] at T
 apply T.congr;intro t
 change sourceCoeff v b*(phase v b t*(N v b*S.W.U (Z v t)))+sourceMix v b*(phase v b t*(N v b*S.other (-Complex.I*Z v t)))=phase v b t*(N v b*S.W.U ((-slope v)*(t:ℂ)))
 rw [show (-slope v)*(t:ℂ)= -Z v t by simp [Z],S.connection (-Z v t),neg_neg]
 simp only [mul_neg,neg_mul];ring
/-- Selected fermionic crossing, prescribed background; source relations
and asymptotic inputs explicit, not full interacting production. -/
theorem actual_fermion_transition {v b:ℝ}(vp:0<v)(bp:b≠0)(S:Branches v b):
 Tendsto (fun t=>Complex.normSq ((fromUpper bp (incoming vp b S.W)).f t)) atTop (𝓝 (Real.exp (-Real.pi*b^2/v))):=by
 have H:=Complex.continuous_normSq.continuousAt.tendsto.comp (outgoing_component vp S)
 simpa [Function.comp_def,Complex.normSq_mul,phase_norm_sq,fromUpper,sourceCoeff_norm vp b] using H
#print axioms shifted_factor
#print axioms lower_in_exact
#print axioms normalized_incoming
#print axioms actual_fermion_transition
end AdS5CFT4.Moduli.FermionAffine
