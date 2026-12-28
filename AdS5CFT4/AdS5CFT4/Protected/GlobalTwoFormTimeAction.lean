import AdS5CFT4.Protected.GlobalTwoFormPhysical
/-! Genuine Lorentz time-component of the first-order IIB two-form
quadratic action in the original global coframe. The time-derivative
coefficient is obtained by contraction with the inverse metric and
volume, not by assigning the phase-space wedge normalization. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm
open Complex Finset
open AdS5CFT4.Protected.KK.ThreeForm (Slot Idx Coeff)
open scoped ComplexConjugate
def globalWeight(a b:ℝ)(J:Slot):ℝ:=
 (if (0:Idx)∈J then -1 else 1)*vol a b/(∏j∈J,frameScale a b j^2)
def globalPair(a b:ℝ)(B C:Coeff):ℂ:=
 ∑J:Slot,(globalWeight a b J:ℂ)*conj (B J)*C J

lemma weight_t(a b:ℝ)(A:0<a)(B:0<b):globalWeight a b tSlot= -b:=by
 unfold globalWeight tSlot vol frameScale
 norm_num [prod_insert]
 field_simp [A.ne',B.ne'] <;>ring
lemma weight_r(a b:ℝ)(A:0<a)(B:0<b):globalWeight a b rSlot=b:=by
 unfold globalWeight rSlot vol frameScale
 norm_num [prod_insert]
 field_simp [A.ne',B.ne'] <;>ring
lemma weight_s(a b:ℝ)(A:0<a)(B:0<b):globalWeight a b sSlot=a^2/b:=by
 unfold globalWeight sSlot vol frameScale
 norm_num [prod_insert]
 field_simp [A.ne',B.ne'] <;>ring

theorem original_pair_read(a b:ℝ)(A:0<a)(B:0<b)(f g h x y z:ℂ):
 globalPair a b (two f g h) (two x y z)=
 -(b:ℂ)*conj f*x+(b:ℂ)*conj g*y+((a^2/b:ℝ):ℂ)*conj h*z:=by
 have T:rSlot≠tSlot:=by decide
 have S:sSlot≠tSlot:=by decide
 have R:sSlot≠rSlot:=by decide
 unfold globalPair
 let slots:Finset Slot:={tSlot,rSlot,sSlot}
 rw [←Finset.sum_subset (s₁:=slots) (s₂:=univ)]
 · simp [slots,two,T,S,R,Ne.symm T,Ne.symm S,Ne.symm R,weight_t a b A B,
     weight_r a b A B,weight_s a b A B];ring
 · simp
 · intro J _ H
   have Q:J≠tSlot∧J≠rSlot∧J≠sSlot:=by simpa [slots] using H
   simp [two,Q.1,Q.2.1,Q.2.2]

def timeMass(a b:ℝ)(dg dh:ℂ):Coeff:=fun J=>I*star a b (three dg dh 0) J
def spatialWedge(g h dg dh:ℂ):ℂ:=conj g*dh+conj h*dg

lemma actual_time_mass(a b:ℝ)(A:0<a)(B:0<b)(dg dh:ℂ):
 timeMass a b dg dh=two 0 (-I*dh/(b:ℂ)) (-I*(b:ℂ)/(a:ℂ)^2*dg):=by
 funext J
 rw [timeMass,actual_star a b A B]
 unfold two
 split_ifs <;>ring

theorem original_time_kinetic(a b:ℝ)(A:0<a)(B:0<b)(f g h dg dh:ℂ):
 (globalPair a b (two f g h) (timeMass a b dg dh)+
  globalPair a b (timeMass a b dg dh) (two f g h))/2=
 -I/2*(spatialWedge g h dg dh-spatialWedge dg dh g h):=by
 rw [actual_time_mass a b A B,original_pair_read a b A B,original_pair_read a b A B]
 unfold spatialWedge
 simp only [map_div₀,map_mul,map_neg,map_zero,Complex.conj_I,Complex.conj_ofReal,map_pow,
   zero_mul,mul_zero,zero_add,add_zero]
 push_cast
 field_simp [show (a:ℂ)≠0 by exact_mod_cast A.ne',show (b:ℂ)≠0 by exact_mod_cast B.ne']
 ring

theorem negative_branch_amplitude(a b K g h:ℝ)(A:0<a)(B:0<b)(f w dw:ℂ):
 -(K:ℂ)*(globalPair a b (two f ((g:ℂ)*w) ((h:ℂ)*w)) (timeMass a b ((g:ℂ)*dw) ((h:ℂ)*dw))+
  globalPair a b (timeMass a b ((g:ℂ)*dw) ((h:ℂ)*dw)) (two f ((g:ℂ)*w) ((h:ℂ)*w)))/2=
 I*(K:ℂ)*(g:ℂ)*(h:ℂ)*(conj w*dw-conj dw*w):=by
 rw [mul_div_assoc,original_time_kinetic a b A B]
 unfold spatialWedge
 simp only [map_mul,Complex.conj_ofReal]
 ring

#print axioms original_pair_read
#print axioms original_time_kinetic
#print axioms negative_branch_amplitude
end AdS5CFT4.Protected.GlobalTwoForm
