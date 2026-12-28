import Mathlib
/-! Fixed constant-axion, G3=0 nonsupersymmetric Janus. Einstein
frame ds²=du²+exp(2A)ds²_AdS4. The earlier original Einstein and
dilaton equations are exact background inputs, not a BPS ansatz.
a=(e-chi*m)^2 and b=m² are nonnegative charge-square coefficients.
The fixed slice string NG coefficient is sqrt W. A positivity
identity at arbitrary u proves uniqueness for every charge mix. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS5CFT4.Moduli.JanusDyonString
structure Profile where
 A : ℝ→ℝ
 d : ℝ→ℝ
 phi : ℝ→ℝ
 p : ℝ→ℝ
 A1:∀u,HasDerivAt A (d u) u
 d1:∀u,HasDerivAt d (exp (-2*A u)-(p u)^2/6) u
 phi1:∀u,HasDerivAt phi (p u) u
 p1:∀u,HasDerivAt p (-4*d u*p u) u
namespace Profile
def plus(B:Profile)(a u:ℝ):ℝ:=a*exp (4*B.A u+B.phi u)
def minus(B:Profile)(b u:ℝ):ℝ:=b*exp (4*B.A u-B.phi u)
def W(B:Profile)(a b u:ℝ):ℝ:=B.plus a u+B.minus b u
def W1(B:Profile)(a b u:ℝ):ℝ:=
 (4*B.d u+B.p u)*B.plus a u+(4*B.d u-B.p u)*B.minus b u
lemma plus_jet(B:Profile)(a u:ℝ):HasDerivAt (B.plus a) ((4*B.d u+B.p u)*B.plus a u) u:=by
 convert ((((B.A1 u).const_mul 4).add (B.phi1 u)).exp.const_mul a) using 1
 · funext y;unfold plus; rfl
 · simp only [plus,Pi.add_apply];ring
lemma minus_jet(B:Profile)(b u:ℝ):HasDerivAt (B.minus b) ((4*B.d u-B.p u)*B.minus b u) u:=by
 convert ((((B.A1 u).const_mul 4).sub (B.phi1 u)).exp.const_mul b) using 1
 · funext y;unfold minus; rfl
 · simp only [minus,Pi.sub_apply];ring
theorem W_jet(B:Profile)(a b u:ℝ):HasDerivAt (B.W a b) (B.W1 a b u) u:=
 (B.plus_jet a u).add (B.minus_jet b u)
theorem actual_positive_source(B:Profile)(a b u:ℝ):HasDerivAt (B.W1 a b)
 (4*B.d u*B.W1 a b u+(4*exp (-2*B.A u)+(B.p u)^2/3)*B.W a b u) u:=by
 have I:=(((B.d1 u).const_mul 4).add (B.p1 u)).mul (B.plus_jet a u)
 have J:=(((B.d1 u).const_mul 4).sub (B.p1 u)).mul (B.minus_jet b u)
 convert I.add J using 1
 · rfl
 · simp only [W1,W,Pi.add_apply,Pi.sub_apply];ring

def drift(B:Profile)(a b u:ℝ):ℝ:=exp (-4*B.A u)*B.W1 a b u
theorem actual_drift_jet(B:Profile)(a b u:ℝ):HasDerivAt (B.drift a b)
 (exp (-4*B.A u)*(4*exp (-2*B.A u)+(B.p u)^2/3)*B.W a b u) u:=by
 convert (((B.A1 u).const_mul (-4)).exp.mul (B.actual_positive_source a b u)) using 1
 · rfl
 · ring
lemma W_pos(B:Profile){a b:ℝ}(ha:0≤a)(hb:0≤b)(hn:0<a+b)(u:ℝ):0<B.W a b u:=by
 unfold W plus minus
 rcases lt_or_eq_of_le ha with h|h
 · exact add_pos_of_pos_of_nonneg (mul_pos h (exp_pos _)) (mul_nonneg hb (exp_pos _).le)
 · have H:0<b:=by linarith
   exact add_pos_of_nonneg_of_pos (mul_nonneg ha (exp_pos _).le) (mul_pos H (exp_pos _))

theorem drift_strict(B:Profile){a b:ℝ}(ha:0≤a)(hb:0≤b)(hn:0<a+b):StrictMono (B.drift a b):=by
 apply strictMono_of_deriv_pos
 intro u
 rw [(B.actual_drift_jet a b u).deriv]
 exact mul_pos (mul_pos (exp_pos _) (by positivity)) (B.W_pos ha hb hn u)

theorem unique_stationary_min(B:Profile){a b:ℝ}(ha:0≤a)(hb:0≤b)(hn:0<a+b)
 (ht:Tendsto (B.W a b) atTop atTop)(hl:Tendsto (B.W a b) atBot atTop):
 ∃!u:ℝ,B.W1 a b u=0 ∧ ∀v:ℝ,B.W a b u≤B.W a b v:=by
 obtain ⟨hi,HH⟩:=eventually_atTop.mp (tendsto_atTop.mp ht (B.W a b 0+1))
 obtain ⟨lo,HL⟩:=eventually_atBot.mp (tendsto_atTop.mp hl (B.W a b 0+1))
 let L:ℝ:=min lo (-1)
 let R:ℝ:=max hi 1
 have hL:L≤0:=le_trans (min_le_right _ _) (by norm_num)
 have hR:0≤R:=le_trans (by norm_num) (le_max_right _ _)
 have C:ContinuousOn (B.W a b) (Icc L R):=fun u _=>(B.W_jet a b u).continuousAt.continuousWithinAt
 obtain ⟨u,hu,hmin⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (hL.trans hR)) C
 have H0:B.W a b u≤B.W a b 0:=hmin ⟨hL,hR⟩
 have Hmin:∀v,B.W a b u≤B.W a b v:=by
   intro v
   by_cases h1:L≤v
   · by_cases h2:v≤R
     · exact hmin ⟨h1,h2⟩
     · have T:=HH v ((le_max_left hi 1).trans (le_of_not_ge h2))
       linarith
   · have T:=HL v ((le_of_not_ge h1).trans (min_le_left lo (-1)))
     linarith
 have Z:B.W1 a b u=0:=by
   rw [←(B.W_jet a b u).deriv]
   exact (show IsLocalMin (B.W a b) u from Filter.Eventually.of_forall Hmin).deriv_eq_zero
 refine ⟨u,⟨Z,Hmin⟩,?_⟩
 intro v hv
 apply (B.drift_strict ha hb hn).injective
 simp [drift,hv.1,Z]
#print axioms actual_positive_source
#print axioms actual_drift_jet
#print axioms unique_stationary_min
end Profile
end AdS5CFT4.Moduli.JanusDyonString
