import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Protected.BassoDebye
open Real
def rad(l x:ℝ):ℝ:=sqrt (x^2+l^2)
def h(l x:ℝ):ℝ:=rad l x-x
def c(l x:ℝ):ℝ:=l^2/(2*(x^2+l^2))
def app(l x:ℝ):ℝ:=h l x-c l x
def phi(l x u:ℝ):ℝ:=l^2/(2*(x+1)+u)
lemma rsq(l x:ℝ):(rad l x)^2=x^2+l^2:=Real.sq_sqrt (by positivity)
lemma rge(l:ℝ){x:ℝ}(hx:0≤x):x≤rad l x:=by
 unfold rad;exact (Real.le_sqrt hx (by positivity)).2 (by linarith [sq_nonneg l])
lemma rpos(l:ℝ){x:ℝ}(hx:0<x):0<rad l x:=hx.trans_le (rge l hx.le)
lemma hn(l:ℝ){x:ℝ}(hx:0≤x):0≤h l x:=sub_nonneg.mpr (rge l hx)
lemma root(l x:ℝ):h l x*(rad l x+x)=l^2:=by unfold h;nlinarith only [rsq l x]
lemma c_nonneg(l x:ℝ):0≤c l x:=by unfold c;positivity
lemma c_le(l:ℝ){x:ℝ}(hx:0<x):c l x≤1/2:=by unfold c;apply (div_le_iff₀ (by positivity)).2;nlinarith [sq_nonneg x]
lemma app_nonneg(l:ℝ){x:ℝ}(hx:1≤x):0≤app l x:=by
 have R:=rge l (by linarith:x≥0)
 have P:=rpos l (by linarith:0<x)
 have E:c l x=h l x*(rad l x+x)/(2*(rad l x)^2):=by rw [root,rsq];rfl
 have U:rad l x+x≤2*(rad l x)^2:=by nlinarith [mul_nonneg (show 0≤rad l x from P.le) (show 0≤rad l x-1 by linarith)]
 unfold app;rw [E];apply sub_nonneg.mpr;apply (div_le_iff₀ (by positivity)).2
 exact mul_le_mul_of_nonneg_left U (hn l (by linarith))
lemma dstep(l:ℝ){x:ℝ}(hx:0≤x):0≤rad l (x+1)-rad l x ∧ rad l (x+1)-rad l x≤1:=by
 have A:=Real.sqrt_le_sqrt (show x^2+l^2≤(x+1)^2+l^2 by nlinarith)
 have B:rad l (x+1)≤rad l x+1:=by
  unfold rad at *
  apply (Real.sqrt_le_iff).2
  have R:=rge l hx;have P:=rsq l x
  exact ⟨by positivity,by unfold rad at R P;nlinarith⟩
 unfold rad at *;constructor <;>linarith
lemma hdiff(l:ℝ){x:ℝ}(hx:0≤x):0≤h l x-h l (x+1) ∧ h l x-h l (x+1)≤1:=by obtain ⟨A,B⟩:=dstep l hx;unfold h;constructor <;>linarith
lemma delta0(l:ℝ){x:ℝ}(hx:0<x):0≤h l x/rad l x-(h l x-h l (x+1)) ∧ h l x/rad l x-(h l x-h l (x+1))≤1/(2*x):=by
 let g:=rad l (x+1)-rad l x
 have Q:2*rad l x*g+g^2=2*x+1:=by dsimp [g];nlinarith only [rsq l x,rsq l (x+1)]
 have P:=rpos l hx
 have H: h l x/rad l x-(h l x-h l (x+1))=(1-g^2)/(2*rad l x):=by
  unfold h;field_simp [P.ne'];dsimp [g] at Q ⊢;nlinarith only [Q]
 obtain ⟨a,b⟩:=dstep l hx.le
 change 0≤g at a;change g≤1 at b
 have C:0≤1-g^2:=by nlinarith [mul_nonneg a (show 0≤1-g by linarith)]
 rw [H];refine ⟨div_nonneg C (by positivity),?_⟩
 calc _≤1/(2*rad l x):=div_le_div_of_nonneg_right (by nlinarith [sq_nonneg g]) (by positivity)
  _≤_:=one_div_le_one_div_of_le (by positivity) (by linarith [rge l hx.le])
lemma corr_diff(l:ℝ){x:ℝ}(hx:0<x):0≤c l x-c l (x+1) ∧ c l x-c l (x+1)≤1/x:=by
 have P:0<x^2+l^2:=by positivity
 have Q:0<(x+1)^2+l^2:=by positivity
 have E:c l x-c l (x+1)=(l^2/(x^2+l^2))*((2*x+1)/(2*((x+1)^2+l^2))):=by unfold c;field_simp [P.ne',Q.ne'] <;>ring
 have U:0≤l^2/(x^2+l^2):=by positivity
 have V:l^2/(x^2+l^2)≤1:=(div_le_iff₀ P).2 (by nlinarith [sq_nonneg x])
 have W:0≤(2*x+1)/(2*((x+1)^2+l^2)):=by positivity
 have M:(2*x+1)/(2*((x+1)^2+l^2))≤1/x:=by
  apply (div_le_div_iff₀ (by positivity) hx).2;nlinarith [sq_nonneg l]
 rw [E];refine ⟨mul_nonneg U W,?_⟩
 calc _≤1*((2*x+1)/(2*((x+1)^2+l^2))):=mul_le_mul_of_nonneg_right V W
  _≤_:=by simpa using M
/-- Real recurrence residual for the first corrected WKB root. -/
theorem exact_residual(l:ℝ){x:ℝ}(hx:1≤x):|app l x-phi l x (app l (x+1))|≤2/x:=by
 have X:0<x:=by linarith
 have H:=hn l X.le
 have P:=rpos l X
 let B:=rad l x+x
 let W:=2-(h l x-h l (x+1))-c l (x+1)
 let F:=h l x/rad l x-(h l x-h l (x+1))+(c l x-c l (x+1))
 let D:=2*(x+1)+app l (x+1)
 have DW:D=B+W:=by unfold D B W app h;ring
 obtain ⟨d0,d1⟩:=hdiff l X.le
 have W0:0≤W:=by dsimp [W];linarith [c_le l (show 0<x+1 by linarith)]
 have W2:W≤2:=by dsimp [W];linarith [c_nonneg l (x+1)]
 obtain ⟨a,b⟩:=delta0 l X
 obtain ⟨e,f⟩:=corr_diff l X
 have F0:0≤F:=by dsimp [F];linarith
 have F1:F≤3/(2*x):=by dsimp [F];linarith only [b,f,show 1/(2*x)+1/x=3/(2*x) by ring]
 have BD:2*x≤D:=by rw [DW];dsimp [B];linarith [rge l X.le]
 have DP:0<D:=by linarith
 have HD:h l x≤D:=by rw [DW];dsimp[B];unfold h;linarith
 have HB:h l x*B=l^2:=root l x
 have C:2*rad l x*c l x=l^2/rad l x:=by unfold c;rw [←rsq];field_simp [P.ne'] <;>ring
 have K:h l x*(2-h l x/rad l x)-2*rad l x*c l x=0:=by rw [C];field_simp [P.ne'];unfold h;nlinarith only [rsq l x]
 have N:app l x*D-l^2=h l x*F-c l x*W:=by
  rw [DW];unfold app F W B;unfold h at HB K ⊢;linear_combination HB+K
 have E:app l x-phi l x (app l (x+1))=(h l x*F-c l x*W)/D:=by
  unfold phi;change app l x-l^2/D=_;field_simp [DP.ne'];exact N
 rw [E,abs_div,abs_of_pos DP];apply (div_le_iff₀ DP).2
 have HF:h l x*F≤D*(3/(2*x)):=(mul_le_mul_of_nonneg_left F1 H).trans (mul_le_mul_of_nonneg_right HD (by positivity))
 have CW:c l x*W≤1:=by calc _≤c l x*2:=mul_le_mul_of_nonneg_left W2 (c_nonneg l x)
  _≤1:=by linarith [c_le l X]
 have O:1≤D/(2*x):=(le_div_iff₀ (by positivity)).2 (by linarith)
 have M:0≤D/x:=by positivity
 have Pos:D/(2*x)≤2/x*D:=by calc _=(D/x)/2:=by ring
  _≤2*(D/x):=by linarith
  _=_:=by ring
 apply abs_le.2
 constructor
 · linarith only [mul_nonneg H F0,mul_nonneg (c_nonneg l x) W0,CW,O,Pos]
 · linarith only [HF,mul_nonneg (c_nonneg l x) W0,CW,O,show D*(3/(2*x))+D/(2*x)=2/x*D by ring]
#print axioms app_nonneg
#print axioms exact_residual
end AdS5CFT4.Protected.BassoDebye
