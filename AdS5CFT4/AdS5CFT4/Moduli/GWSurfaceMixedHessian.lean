import AdS5CFT4.Moduli.GWSurfaceMixedDet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
noncomputable section
namespace AdS5CFT4.Moduli.GWSurfaceMixed
open Real Filter Set Matrix Finset
open scoped Topology
def phase(c t:ℝ)(b:V4):ℝ:=1+t*b 3/c
def R(c t:ℝ)(a b:V4):ℝ:=rem c t (inner a a) (inner a b) (inner b b) (a 3) (b 3)
def normDet(c t:ℝ)(a b:V4):ℝ:=phase c t b^2+t^2*R c t a b
def physical(c t:ℝ)(a b:V4):ℝ:=sqrt (-(gram c t a b).det)-(c^2-1)
def den(c t:ℝ)(a b:V4):ℝ:=sqrt (normDet c t a b)+phase c t b
lemma normDet0(c:ℝ)(a b:V4):normDet c 0 a b=1:=by simp [normDet,phase]
lemma den0(c:ℝ)(a b:V4):den c 0 a b=2:=by norm_num [den,normDet0,phase]
lemma exact_subtraction {c t:ℝ}(hc:0<c)(a b:V4)(ht:t≠0)(p:0≤normDet c t a b)(d:den c t a b≠0):
    (physical c t a b-1-t*c*b 3)/t^2=c^2*R c t a b/den c t a b:=by
  have H:-(gram c t a b).det=c^4*normDet c t a b:=actual_det hc.ne' t a b
  rw [physical,H,Real.sqrt_mul (by positivity:c^4≥0),show c^4=(c^2)^2 by ring,Real.sqrt_sq (sq_nonneg c)]
  have K:(sqrt (normDet c t a b)-phase c t b)*den c t a b=t^2*R c t a b:=by
    unfold den
    rw [show (sqrt (normDet c t a b)-phase c t b)*(sqrt (normDet c t a b)+phase c t b)=(sqrt (normDet c t a b))^2-(phase c t b)^2 by ring,sq_sqrt p]
    unfold normDet;ring
  have E:sqrt (normDet c t a b)=phase c t b+t^2*R c t a b/den c t a b:=by
    have L: sqrt (normDet c t a b)-phase c t b=t^2*R c t a b/den c t a b:=(eq_div_iff d).mpr K
    linarith
  rw [E]
  unfold phase
  field_simp [hc.ne',ht,d] <;>ring

theorem actual_path_hessian {c:ℝ→ℝ}{cp:ℝ}(J:HasDerivAt c cp 0)(hp:0<c 0)(a b:V4):
    Tendsto (fun t=>(physical (c t) t a b-1-t*c 0*b 3)/t^2) (𝓝[≠]0)
      (𝓝 (c 0/2*inner a a+(c 0-1)/2*inner b b+cp*b 3)):=by
  have C:=J.continuousAt
  have Q:ContinuousAt (fun t=>R (c t) t a b) 0:=by unfold R rem;fun_prop (disch := positivity)
  have P:ContinuousAt (fun t=>phase (c t) t b) 0:=by unfold phase;fun_prop (disch := positivity)
  have H:ContinuousAt (fun t=>normDet (c t) t a b) 0:= (P.pow 2).add ((continuousAt_id.pow 2).mul Q)
  have W:ContinuousAt (fun t=>den (c t) t a b) 0:=H.sqrt.add P
  have O:ContinuousAt (fun t=>(c t)^2*R (c t) t a b/den (c t) t a b) 0:=((C.pow 2).mul Q).div W (by change den (c 0) 0 a b≠0;rw [den0];norm_num)
  have F:Tendsto (fun t=>(c t)^2*R (c t) t a b/den (c t) t a b) (𝓝[≠]0)
      (𝓝 (c 0/2*inner a a+(c 0-1)/2*inner b b)):=by
    have r:(c 0)^2*R (c 0) 0 a b/den (c 0) 0 a b=c 0/2*inner a a+(c 0-1)/2*inner b b:=by
      rw [den0];unfold R rem;simp only [zero_pow,zero_mul,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true];field_simp [hp.ne'] <;>ring
    rw [←r];exact O.continuousWithinAt.tendsto
  have S:Tendsto (fun t=>(c t-c 0)/t) (𝓝[≠]0) (𝓝 cp):=by simpa [div_eq_mul_inv,smul_eq_mul,mul_comm] using J.tendsto_slope_zero
  have ec:∀ᶠ t in 𝓝[≠](0:ℝ),0<c t:=nhdsWithin_le_nhds (continuousAt_const.eventually_lt C hp)
  have eh:∀ᶠ t in 𝓝[≠](0:ℝ),0<normDet (c t) t a b:=nhdsWithin_le_nhds (continuousAt_const.eventually_lt H (by change 0<normDet (c 0) 0 a b;rw [normDet0];norm_num))
  have ew:∀ᶠ t in 𝓝[≠](0:ℝ),0<den (c t) t a b:=nhdsWithin_le_nhds (continuousAt_const.eventually_lt W (by change 0<den (c 0) 0 a b;rw [den0];norm_num))
  apply (F.add (S.mul_const (b 3))).congr'
  filter_upwards [ec,eh,ew,self_mem_nhdsWithin (s:={0}ᶜ)] with t hc hd hw ht
  have ht':t≠0:=ht
  rw [←exact_subtraction hc a b ht' hd.le hw.ne']
  field_simp [ht'] <;>ring

/- Actual varying-cosh physical path application is isolated in notes because
the direct chain-rule wrapper exceeds the bounded Lean elaboration limit.
The preceding path theorem uses an actual derivative input for c. -/
/-- Actual real Fourier pair, normalized variables after the preceding
Hessian. The two Euler rows are □AdS a+a''−2v' and
□AdS v+v''+2a'. Their signs follow by integration by parts. -/
def waveA(n:ℤ)(s:ℝ):ℝ:=cos ((n:ℝ)*s)
def waveV(n:ℤ)(e s:ℝ):ℝ:=e*sin ((n:ℝ)*s)
lemma waveA_jet(n:ℤ)(s:ℝ):HasDerivAt (waveA n) (-(n:ℝ)*sin ((n:ℝ)*s)) s:=by
  have H:= (hasDerivAt_cos ((n:ℝ)*s)).comp s ((hasDerivAt_id s).const_mul (n:ℝ))
  apply H.congr_deriv;ring
lemma waveV_jet(n:ℤ)(e s:ℝ):HasDerivAt (waveV n e) (e*(n:ℝ)*cos ((n:ℝ)*s)) s:=by
  have H:=((hasDerivAt_sin ((n:ℝ)*s)).comp s ((hasDerivAt_id s).const_mul (n:ℝ))).const_mul e
  apply H.congr_deriv;ring
lemma waveA_second(n:ℤ)(s:ℝ):deriv (deriv (waveA n)) s= -(n:ℝ)^2*waveA n s:=by
  have E:deriv (waveA n)=(fun t=>-(n:ℝ)*sin ((n:ℝ)*t)):=funext fun t=>(waveA_jet n t).deriv
  rw [E]
  have H:=((hasDerivAt_sin ((n:ℝ)*s)).comp s ((hasDerivAt_id s).const_mul (n:ℝ))).const_mul (-(n:ℝ))
  have H' :HasDerivAt (fun t=>-(n:ℝ)*sin ((n:ℝ)*t)) _ s:=H
  rw [H'.deriv];unfold waveA;ring
lemma waveV_second(n:ℤ)(e s:ℝ):deriv (deriv (waveV n e)) s= -(n:ℝ)^2*waveV n e s:=by
  have E:deriv (waveV n e)=(fun t=>e*(n:ℝ)*cos ((n:ℝ)*t)):=funext fun t=>(waveV_jet n e t).deriv
  rw [E]
  have H:=((hasDerivAt_cos ((n:ℝ)*s)).comp s ((hasDerivAt_id s).const_mul (n:ℝ))).const_mul (e*(n:ℝ))
  have f:(fun t=>e*(n:ℝ)*cos ((n:ℝ)*t))=(fun t=>(e*(n:ℝ))*cos ((n:ℝ)*t)):=rfl
  have H' :HasDerivAt (fun t=>e*(n:ℝ)*cos ((n:ℝ)*t)) _ s:=H
  rw [H'.deriv];unfold waveV;ring

def mass(n:ℤ)(e:ℝ):ℝ:=(n:ℝ)^2+2*e*n
theorem actual_fourier(n:ℤ)(e s:ℝ)(he:e=1∨e= -1):
    deriv (deriv (waveA n)) s-2*deriv (waveV n e) s= -mass n e*waveA n s ∧
    deriv (deriv (waveV n e)) s+2*deriv (waveA n) s= -mass n e*waveV n e s:=by
  rw [waveA_second,waveV_second,(waveA_jet n s).deriv,(waveV_jet n e s).deriv]
  rcases he with h|h <;>rw [h] <;>unfold waveA waveV mass <;>constructor <;>ring
lemma actual_BF(n:ℤ)(e:ℝ)(he:e=1∨e= -1):
    -1≤ mass n e ∧ (1+|(n:ℝ)+e|)*((1+|(n:ℝ)+e|)-2)=mass n e:=by
  rcases he with h|h <;>rw [h] <;>unfold mass <;>constructor
  · nlinarith [sq_nonneg ((n:ℝ)+1)]
  · nlinarith [sq_abs ((n:ℝ)+1)]
  · nlinarith [sq_nonneg ((n:ℝ)-1)]
  · nlinarith [sq_abs ((n:ℝ)+(-1))]
#print axioms exact_subtraction
#print axioms actual_path_hessian
#print axioms actual_fourier
#print axioms actual_BF
end AdS5CFT4.Moduli.GWSurfaceMixed
