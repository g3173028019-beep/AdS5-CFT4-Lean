import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.RomansSE5
open Real Finset
open scoped BigOperators
abbrev I:=Fin 5
def e(a i:I):ℝ:=if i=a then 1 else 0
def two(a b i j:I):ℝ:=e a i*e b j-e a j*e b i
def omR(i j:I):ℝ:=two 0 2 i j-two 1 3 i j
def omI(i j:I):ℝ:=two 0 3 i j+two 1 2 i j
def three(om:I→I→ℝ)(i j k:I):ℝ:=e 4 i*om j k+e 4 j*om k i+e 4 k*om i j
/-- Original components of internal G3 with η_phys=e5 and Ω_phys=(e1+i e2)∧(e3+i e4). -/
def F(γ:ℝ)(i j k:I):ℝ:= -γ*three omR i j k
def H(γ:ℝ)(i j k:I):ℝ:= -γ*three omI i j k
def contract(γ:ℝ)(i j:I):ℝ:=∑p:I,∑q:I,(F γ i p q*F γ j p q+H γ i p q*H γ j p q)
theorem actual_G3_contract(γ:ℝ)(i j:I):contract γ i j=(if i=j then (if i=4 then 8 else 4)*γ^2 else 0):=by
  fin_cases i <;> fin_cases j <;> norm_num [contract,F,H,three,omR,omI,two,e,Fin.sum_univ_succ] <;>ring
def normG(γ:ℝ):ℝ:=∑i:I,contract γ i i
lemma actual_G3_norm(γ:ℝ):normG γ=24*γ^2:=by
  unfold normG;simp_rw [actual_G3_contract];norm_num [Fin.sum_univ_succ] <;>ring
theorem actual_null_tau(γ:ℝ):
    (∑i:I,∑j:I,∑k:I,((F γ i j k)^2-(H γ i j k)^2))=0 ∧
    (∑i:I,∑j:I,∑k:I,F γ i j k*H γ i j k)=0:=by
  constructor <;> norm_num [F,H,three,omR,omI,two,e,Fin.sum_univ_succ] <;>ring
/-- Original trace-reversed IIB real H3+F3 stress (Gauntlett–Varela arXiv:1003.5642 App.A.10).
F5 internal +f²/4, external −f²/4, explicit physical input. -/
def src(f γ:ℝ)(i j:I):ℝ:=contract γ i j/4+(if i=j then f^2/4-normG γ/48 else 0)
def ext(f γ:ℝ):ℝ:=f^2/4+normG γ/48
lemma actual_src_rows(f γ:ℝ):src f γ 0 0=f^2/4+γ^2/2 ∧ src f γ 4 4=f^2/4+3*γ^2/2 ∧ ext f γ=f^2/4+γ^2/2:=by
  constructor
  · simp [src,actual_G3_contract,actual_G3_norm] <;>ring
  constructor <;> simp [src,ext,actual_G3_contract,actual_G3_norm] <;>ring
/-- Actual two-form wedge, in ordered-component convention.
Closed Page F5+C2∧H for constant C0=0, source conventions dF5=−F3∧H,
dC2=F3. Maxwell alone misses this term. -/
def wedgeSquare(α:I→I→ℝ):ℝ:=2*(α 0 1*α 2 3-α 0 2*α 1 3+α 0 3*α 1 2)
lemma actual_omega_square:wedgeSquare omI=2:=by norm_num [wedgeSquare,omI,two,e]
def xi(γ b c:ℝ):ℝ:=γ*b^2*c/6
def pageCS(γ b c:ℝ):ℝ:=(-2*xi γ b c)*(-6*xi γ b c)*wedgeSquare omI
theorem actual_page_CS(γ b c:ℝ):pageCS γ b c=(2/3)*γ^2*b^4*c^2:=by rw [pageCS,actual_omega_square];unfold xi;ring
theorem actual_shape_unique{s Q G:ℝ}(sp:0<s)(Gn:0≤G)(wave:Q*s=9)
    (horizontal:6-2*s=Q/4+G/2)(fibre:4*s=Q/4+3*G/2):s=3/2 ∧ G=3 ∧ Q=6:=by
  have A:Q=36-20*s:=by linarith
  rw [A] at wave
  have P:(2*s-3)*(10*s-3)=0:=by nlinarith
  rcases mul_eq_zero.mp P with h|h
  · have E:s=3/2:=by linarith
    exact ⟨E,by linarith,by linarith⟩
  · have E:s=3/10:=by linarith
    exfalso;linarith
/-- Romans AdS5×squashed SE5, Gauntlett–Varela arXiv:1003.5642 eqs3.3–8,3.36 App.A/B.
Ricci input ordinary KE4+Hopf connection. App.B.6 last row at selected N0=iM0
gives 4 exp(−4U+Z)=3; App.B.2 f=4 exp(−4U−V+Z), c=exp V, so fc=3.
Classical ratio uses original EH measure Vol(SE)=b⁴c Vol(unit), G10 fixed. -/
theorem actual_fixed_Page_dictionary(b c f γ ℓ R:ℝ)(bp:0<b)(cp:0<c)(lp:0<ℓ)(rp:0<R)
    (wave:f*c=3)(horiz:6/b^2-2*c^2/b^4=src f γ 0 0)(fibre:4*c^2/b^4=src f γ 4 4)
    (ads:4/ℓ^2=ext f γ)(page:f*b^4*c+pageCS γ b c=4*R^4):
    c^2=(3/2)*b^2 ∧ γ^2*b^2=3 ∧ ℓ^2=4*b^2/3 ∧ b^4=(2/3)*R^4 ∧
      ℓ^3*b^4*c/R^8=16*sqrt 2/27:=by
  have hs:=actual_src_rows f γ
  rw [hs.1] at horiz;rw [hs.2.1] at fibre;rw [hs.2.2] at ads
  have u:(f^2*b^2)*(c^2/b^2)=9:=by
    calc _=(f*c)^2:=by field_simp [bp.ne'] <;>ring
         _=9:=by rw [wave];norm_num
  have A:6-2*(c^2/b^2)=(f^2*b^2)/4+(γ^2*b^2)/2:=by
    calc _=b^2*(6/b^2-2*c^2/b^4):=by field_simp [bp.ne'] <;>ring
         _=_:=by rw [horiz];ring
  have B:4*(c^2/b^2)=(f^2*b^2)/4+3*(γ^2*b^2)/2:=by
    calc _=b^2*(4*c^2/b^4):=by field_simp [bp.ne'] <;>ring
         _=_:=by rw [fibre];ring
  obtain ⟨S,G,Q⟩:=actual_shape_unique (by positivity:0<c^2/b^2) (by positivity:0≤γ^2*b^2) u A B
  have C:c^2=(3/2)*b^2:=(div_eq_iff (pow_ne_zero 2 bp.ne')).mp S
  have X:b^2*(f^2/4+γ^2/2)=3:=by nlinarith [G,Q]
  have Y:4*b^2/ℓ^2=3:=by rw [show 4*b^2/ℓ^2=b^2*(4/ℓ^2) by ring,ads];exact X
  have L:ℓ^2=4*b^2/3:=by have h:4*b^2=3*ℓ^2:=(div_eq_iff (pow_ne_zero 2 lp.ne')).mp Y;linarith
  have Pc:γ^2*b^4*c^2=(9/2)*b^4:=by
    calc _=(γ^2*b^2)*(b^2*c^2):=by ring
         _=_:=by rw [G,C];ring
  rw [actual_page_CS,show (2/3)*γ^2*b^4*c^2=(2/3)*(γ^2*b^4*c^2) by ring,Pc,show f*b^4*c=(f*c)*b^4 by ring,wave] at page
  have P:b^4=(2/3)*R^4:=by linarith
  have ratio:(ℓ^3*b^4*c/R^8)^2=(16*sqrt 2/27)^2:=by
    calc _=(ℓ^2)^3*b^8*c^2/R^16:=by ring
         _=(32/9)*(b^4)^4/R^16:=by rw [L,C];ring
         _=512/729:=by rw [P];field_simp [rp.ne'];ring
         _=_:=by rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ))];norm_num
  exact ⟨C,G,L,P,(sq_eq_sq₀ (by positivity) (by positivity)).mp ratio⟩
#print axioms actual_G3_contract
#print axioms actual_null_tau
#print axioms actual_page_CS
#print axioms actual_fixed_Page_dictionary
end AdS5CFT4.Moduli.RomansSE5
