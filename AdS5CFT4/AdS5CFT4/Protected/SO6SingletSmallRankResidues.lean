import AdS5CFT4.Protected.SO6SingletSmallRankPoles
/-! True low-rank normalized OPE spectral residues. In rank
three the roots are defined by the exact polynomial, not by
floating point approximations. The residues are all strictly
positive and the unphysical generic-rank trace modes are absent. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet.SmallRank
open Filter Set
open scoped Topology

def numer3(t:ℝ):ℝ:=39*t^2-803*t+3580
def residue3(a b c:ℝ):ℝ:=numer3 a/(39*(a-b)*(a-c))

theorem actual_pole3(a b c:ℝ)(ha:P3 a=0)(hb:P3 b=0)(hc:P3 c=0)
 (ab:a≠b)(ac:a≠c)(bc:b≠c):
 Tendsto (fun t=>(t-a)*(numer3 t/(39*P3 t))) (𝓝[≠] a) (𝓝 (residue3 a b c)):=by
 have D:39*(a-b)*(a-c)≠0:=by positivity [sub_ne_zero.mpr ab,sub_ne_zero.mpr ac]
 have H:ContinuousAt (fun t:ℝ=>numer3 t/(39*(t-b)*(t-c))) a:=by
   have N:Continuous numer3:=by unfold numer3;fun_prop
   have K:Continuous (fun t:ℝ=>39*(t-b)*(t-c)):=by fun_prop
   exact N.continuousAt.div K.continuousAt D
 have T:Tendsto (fun t:ℝ=>numer3 t/(39*(t-b)*(t-c))) (𝓝[≠] a) (𝓝 (residue3 a b c)):=H.continuousWithinAt
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin] with t ht
 have ht':t≠a:=ht
 rw [actual_factor a b c ha hb hc ab ac bc]
 by_cases tb:t=b
 · simp [tb]
 · by_cases tc:t=c
   · simp [tc]
   · field_simp [sub_ne_zero.mpr ht',sub_ne_zero.mpr tb,sub_ne_zero.mpr tc]

lemma numerator_left{a:ℝ}(h:a∈Ioo (-2:ℝ) (-1)):0<numer3 a:=by
 unfold numer3;nlinarith [h.2,sq_nonneg a]
lemma numerator_mid{b:ℝ}(h:b∈Ioo (69/10:ℝ) 7):numer3 b<0:=by
 have E:0≤b*(7-b):=mul_nonneg (by linarith [h.1]) (by linarith [h.2])
 unfold numer3;nlinarith [h.1,E]
lemma numerator_right{c:ℝ}(h:c∈Ioo (143/10:ℝ) 15):0<numer3 c:=by
 have E:0≤(c-143/10)*(39*(c+143/10)-803):=
   mul_nonneg (by linarith [h.1]) (by linarith [h.1])
 unfold numer3;nlinarith [E]

theorem positive_weights3(a b c:ℝ)
 (ha:a∈Ioo (-2:ℝ) (-1))(hb:b∈Ioo (69/10:ℝ) 7)(hc:c∈Ioo (143/10:ℝ) 15):
 0<residue3 a b c ∧ 0<residue3 b a c ∧ 0<residue3 c a b:=by
 have ab:a<b:=by linarith [ha.2,hb.1]
 have bc:b<c:=by linarith [hb.2,hc.1]
 have ac:=ab.trans bc
 refine ⟨?_,?_,?_⟩
 · unfold residue3
   exact div_pos (numerator_left ha)
     (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr ab)) (sub_neg.mpr ac))
 · unfold residue3
   exact div_pos_of_neg_of_neg (numerator_mid hb)
     (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sub_pos.mpr ab)) (sub_neg.mpr bc))
 · unfold residue3
   exact div_pos (numerator_right hc)
     (mul_pos (mul_pos (by norm_num) (sub_pos.mpr ac)) (sub_pos.mpr bc))

/-- Generic-rank roots that are removed by the true trace quotient. -/
def genericChar(u t:ℝ):ℝ:=t^4-25*t^3+(188-160*u)*t^2-(384-1760*u)*t-7680*u
theorem ghosts2(t:ℝ):genericChar (1/4) t=P2 t*(t^2-12*t+40):=by unfold genericChar P2;ring
theorem ghosts3(t:ℝ):genericChar (1/9) t=P3 t*(t-16/3):=by unfold genericChar P3;ring
theorem absent_complex_pair(t:ℝ):0<t^2-12*t+40:=by nlinarith [sq_nonneg (t-6)]

#print axioms actual_pole3
#print axioms positive_weights3
#print axioms ghosts2
#print axioms ghosts3
end AdS5CFT4.Protected.SixSinglet.SmallRank
