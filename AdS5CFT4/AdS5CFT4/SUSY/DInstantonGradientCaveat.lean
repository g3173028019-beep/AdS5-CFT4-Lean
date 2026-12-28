import AdS5CFT4.SUSY.DInstantonScalarKSE

/-! The localized charge-one H⁵×S⁵ Green profile does have
regular stationary points: same longitudinal coordinates and
opposite transverse sphere point at equal radius. The necessary
dilatino half-projection is correctly stated only for nonzero
gradient; vanishing at this point does not give extra global
Killing spinors. This check uses the literal Green derivatives. -/
noncomputable section
open Real BigOperators
namespace AdS5CFT4.SUSY.EuInstanton
open AdS5CFT4.Localization.DInstantonCoordinates

def antipode(a:X):X:=Sum.elim (fun i=>a (.inl i)) (fun j=> -a (.inr j))
lemma anti_s(a:X):s (antipode a)=s a:=by
 simp [s,form,w,antipode,Fintype.sum_sum_type]
lemma anti_q(a:X):q a (antipode a)=4*s a:=by
 unfold q form s
 simp only [Fintype.sum_sum_type,antipode,Sum.elim_inl,Sum.elim_inr,one_mul,sub_self,zero_pow,
  Finset.sum_const_zero,zero_add,w,zero_mul,one_mul]
 have E(j:Fin 6):(-a (.inr j)-a (.inr j))^2=4*(a (.inr j))^2:=by ring
 simp_rw [E]
 rw [←Finset.mul_sum]
 simp [form,Fintype.sum_sum_type]
theorem gradient_antipode(a:X)(g c:ℝ)(Sa:0<s a)(i:I):
 dφ a (antipode a) g c i=0:=by
 have Q:4*s a≠0:=mul_ne_zero (by norm_num) Sa.ne'
 unfold dφ dH
 rw [anti_s,anti_q]
 rcases i with i|j
 · simp [ds,dq,antipode,w]
 · simp only [ds,dq,antipode,Sum.elim_inr,w,mul_one]
   suffices E:2*s a*(2* -a (.inr j))/(4*s a)^4 -
    4*s a^2*(2*(-a (.inr j)-a (.inr j)))/(4*s a)^5=0 by rw [E,mul_zero,zero_div]
   field_simp [Sa.ne']<;>ring
theorem regular_antipode(a:X)(Sa:0<s a):0<s (antipode a) ∧ q a (antipode a)≠0:=by
 rw [anti_s,anti_q]
 exact ⟨Sa,mul_ne_zero (by norm_num) Sa.ne'⟩
#print axioms gradient_antipode
#print axioms regular_antipode
end AdS5CFT4.SUSY.EuInstanton
