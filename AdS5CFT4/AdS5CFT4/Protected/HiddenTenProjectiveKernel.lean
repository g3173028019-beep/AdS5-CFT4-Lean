import AdS5CFT4.Protected.HiddenTenAffineIntegral
import AdS5CFT4.Protected.HiddenTenChargeJet
import AdS5CFT4.Protected.UnequalFourProjective

/-! Literal positive projective D integral with independent six
distances. The actual hidden ten-dimensional auxiliary shift acts
on these same Schwinger distances, not on an invented amplitude.
Integer weights suffice for the seed and its selected raised
jets. The physical separated original bulk integrability is a
stated input of the projective transport. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen
open Real MeasureTheory Finset Set Filter
open AdS5CFT4.Protected.Witten.Contact.Four.Mellin
open AdS5CFT4.Protected.Witten.Contact.Four
open scoped Classical Topology

abbrev Wt:=Vertex→ℕ
abbrev Dist:=Edge→ℝ

def param(t:Shape):Vertex→ℝ:=![1,t.1,t.2.1,t.2.2]
def pairParam(e:Edge)(t:Shape):ℝ:=param t (ends e).1*param t (ends e).2
def weight(w:Wt)(t:Shape):ℝ:=∏i:Vertex,(param t i)^(w i-1)
def Qpos(q:Dist)(t:Shape):ℝ:=∑e:Edge,q e*pairParam e t
def shiftDistance(q:Dist)(e:Edge)(s:ℝ):Dist:=fun j=>q j-if j=e then s else 0
def projectiveDensity(w:Wt)(n:ℕ)(q:Dist)(t:Shape):ℝ:=weight w t/(Qpos q t)^(n+1)
def relative(q:Dist)(e:Edge)(t:Shape):ℝ:=pairParam e t/Qpos q t

lemma param_pos(t:Shape)(H:t∈cone)(i:Vertex):0<param t i:=by
 obtain ⟨A,B,C⟩:=H
 simp only [Set.mem_Ioi] at A B C
 fin_cases i <;>simp [param,A,B,C]
lemma pair_pos(e:Edge)(t:Shape)(H:t∈cone):0<pairParam e t:=mul_pos (param_pos t H _) (param_pos t H _)
lemma Qpos_positive(q:Dist)(P:∀e,0<q e)(t:Shape)(H:t∈cone):0<Qpos q t:=by
 unfold Qpos
 exact Finset.sum_pos (fun e _=>mul_pos (P e) (pair_pos e t H)) Finset.univ_nonempty

lemma relative_bound(q:Dist)(P:∀e,0<q e)(e:Edge)(t:Shape)(H:t∈cone):|relative q e t|≤(q e)⁻¹:=by
 have Z:=Qpos_positive q P t H
 have E:0<pairParam e t:=pair_pos e t H
 have B:q e*pairParam e t≤Qpos q t:=by
  unfold Qpos
  exact single_le_sum (fun j _=>mul_nonneg (P j).le (pair_pos j t H).le) (mem_univ e)
 unfold relative
 rw [abs_of_nonneg (div_nonneg E.le Z.le)]
 rw [inv_eq_one_div]
 exact (div_le_div_iff₀ Z (P e)).mpr (by simpa [mul_comm] using B)

lemma shift_Q(q:Dist)(e:Edge)(s:ℝ)(t:Shape):
 Qpos (shiftDistance q e s) t=Qpos q t-s*pairParam e t:=by
 unfold Qpos shiftDistance
 simp_rw [sub_mul,sum_sub_distrib,ite_mul,zero_mul]
 simp

lemma factor_affine(w:Wt)(n:ℕ)(q:Dist)(P:∀e,0<q e)(e:Edge)(s:ℝ)(t:Shape)(H:t∈cone):
 projectiveDensity w n (shiftDistance q e s) t=
 affineKernel n (projectiveDensity w n q t) (relative q e t) s:=by
 have Z:=Qpos_positive q P t H
 rw [projectiveDensity,shift_Q,affineKernel,projectiveDensity,relative]
 rw [show 1-s*(pairParam e t/Qpos q t)=(Qpos q t-s*pairParam e t)/Qpos q t by field_simp [Z.ne']]
 rw [div_pow]
 by_cases E:Qpos q t-s*pairParam e t=0
 · simp [E]
 · field_simp [Z.ne',E] <;>ring

def raisedWeight(w:Wt)(e:Edge):Wt:=fun i=>w i + (if i=(ends e).1 then 1 else 0)+(if i=(ends e).2 then 1 else 0)
lemma distinct_ends(e:Edge):(ends e).1≠(ends e).2:=by fin_cases e <;>decide
lemma weight_raise(w:Wt)(W:∀i,0<w i)(e:Edge)(t:Shape):
 weight (raisedWeight w e) t=weight w t*pairParam e t:=by
 have E(i:Vertex):(raisedWeight w e i-1)=(w i-1)+(if i=(ends e).1 then 1 else 0)+(if i=(ends e).2 then 1 else 0):=by
  unfold raisedWeight
  have H:=W i
  omega
 unfold weight pairParam
 simp_rw [E,pow_add]
 rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
 simp [pow_ite]
 ring

lemma raised_actual(w:Wt)(W:∀i,0<w i)(n:ℕ)(q:Dist)(P:∀e,0<q e)(e:Edge)(t:Shape)(H:t∈cone):
 projectiveDensity w n q t*relative q e t=projectiveDensity (raisedWeight w e) (n+1) q t:=by
 rw [projectiveDensity,relative,projectiveDensity,weight_raise w W,pow_succ _ (n+1)]
 field_simp [(Qpos_positive q P t H).ne']
 <;>ring

def J(w:Wt)(n:ℕ)(q:Dist):ℝ:=(n.factorial:ℝ)*∫t,projectiveDensity w n q t ∂triples

theorem actual_distance_derivative(w:Wt)(W:∀i,0<w i)(n:ℕ)(q:Dist)(P:∀e,0<q e)(e:Edge)
 (I:Integrable (projectiveDensity w n q) triples):
 Integrable (projectiveDensity (raisedWeight w e) (n+1) q) triples ∧
 HasDerivAt (fun s=>J w n (shiftDistance q e s)) (J (raisedWeight w e) (n+1) q) 0:=by
 have Mb:Measurable (projectiveDensity w n q):=by unfold projectiveDensity weight Qpos pairParam param;fun_prop
 have Mr:Measurable (relative q e):=by unfold relative Qpos pairParam param;fun_prop
 have R:∀ᵐ t ∂triples,|relative q e t|≤(q e)⁻¹:=cone_ae.mono (fun t ht=>relative_bound q P e t ht)
 have T:=measured_at_zero n (projectiveDensity w n q) (relative q e) ((q e)⁻¹) (inv_pos.mpr (P e)) Mb Mr I R
 have D:∀ᵐ t ∂triples,projectiveDensity w n q t*relative q e t=projectiveDensity (raisedWeight w e) (n+1) q t:=
  cone_ae.mono (fun t ht=>raised_actual w W n q P e t ht)
 refine ⟨T.1.congr D,?_⟩
 have E:(fun s=>∫t,affineKernel n (projectiveDensity w n q t) (relative q e t) s ∂triples)=
  (fun s=>∫t,projectiveDensity w n (shiftDistance q e s) t ∂triples):=by
  funext s
  exact integral_congr_ae (cone_ae.mono (fun t ht=>(factor_affine w n q P e s t ht).symm))
 rw [E,integral_congr_ae D] at T
 unfold J
 have F:=T.2.const_mul (n.factorial:ℝ)
 convert F using 1
 rw [Nat.factorial_succ]
 push_cast;ring

#print axioms actual_distance_derivative
end AdS5CFT4.Protected.HiddenTen
