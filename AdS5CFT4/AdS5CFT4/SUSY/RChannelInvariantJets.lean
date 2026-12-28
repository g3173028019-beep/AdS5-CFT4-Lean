import AdS5CFT4.SUSY.RChannelRotationGram

/-! Actual first and second paired-rotation jets of the two
normalized bilinear R invariants, with genuine complex null
polarizations. The normalization denominator is independently
invariant by pair_denominator. The six-index case is not assumed:
the differential symbol and drift come from finite sums. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.RChannel
variable {ι:Type*}[Fintype ι][DecidableEq ι]

def N(u v w z:Vec ι):ℂ:=dot u v*dot w z
def sig(u v w z:Vec ι):ℂ:=dot u w*dot v z/N u v w z
def tau(u v w z:Vec ι):ℂ:=dot u z*dot v w/N u v w z
def dsig(i j:ι)(u v w z:Vec ι):ℂ:=
 (dot v z/N u v w z)*G i j u w+(dot u w/N u v w z)*G i j v z
def dtau(i j:ι)(u v w z:Vec ι):ℂ:=dsig i j u v z w
def ddsig(i j:ι)(u v w z:Vec ι):ℂ:=
 (dot v z/N u v w z)*dot (rot i j (rot i j u)) w+
 (dot u w/N u v w z)*dot (rot i j (rot i j v)) z+
 (2/N u v w z)*G i j u w*G i j v z
def ddtau(i j:ι)(u v w z:Vec ι):ℂ:=ddsig i j u v z w

lemma sum2_add(f g:ι→ι→ℂ):
 (∑i:ι,∑j:ι,(f i j+g i j))=(∑i:ι,∑j:ι,f i j)+(∑i:ι,∑j:ι,g i j):=by
 simp_rw [Finset.sum_add_distrib]
lemma sum2_scale(a:ℂ)(f:ι→ι→ℂ):
 (∑i:ι,∑j:ι,a*f i j)=a*(∑i:ι,∑j:ι,f i j):=by simp_rw [←Finset.mul_sum]
lemma linear_gram(A B C D:ℂ)(f g h k:ι→ι→ℂ):
 (∑i:ι,∑j:ι,(A*f i j+B*g i j)*(C*h i j+D*k i j))=
 A*C*(∑i:ι,∑j:ι,f i j*h i j)+A*D*(∑i:ι,∑j:ι,f i j*k i j)+
 B*C*(∑i:ι,∑j:ι,g i j*h i j)+B*D*(∑i:ι,∑j:ι,g i j*k i j):=by
 have E(i j:ι):(A*f i j+B*g i j)*(C*h i j+D*k i j)=
  A*C*(f i j*h i j)+A*D*(f i j*k i j)+B*C*(g i j*h i j)+B*D*(g i j*k i j):=by ring
 simp_rw [E,Finset.sum_add_distrib,←Finset.mul_sum]

lemma reversed_sig(u v w z:Vec ι):sig u v z w=tau u v w z:=by
 unfold sig tau N;rw [dot_comm z w]
lemma reversed_tau(u v w z:Vec ι):tau u v z w=sig u v w z:=by
 unfold sig tau N;rw [dot_comm z w]

theorem sigma_gram(u v w z:Vec ι)(hu:dot u u=0)(hv:dot v v=0)(hw:dot w w=0)(hz:dot z z=0)
 (hn:N u v w z≠0):
 (∑i:ι,∑j:ι,(dsig i j u v w z)^2)=4*sig u v w z*(1-sig u v w z-tau u v w z):=by
 simp only [dsig,pow_two]
 rw [linear_gram]
 simp only [biv_gram,hu,hv,hw,hz,zero_mul,zero_sub]
 simp only [dot_comm z u,dot_comm z v,dot_comm w u,dot_comm w v,dot_comm v u,dot_comm z w]
 simp only [sig,tau,N] at hn ⊢
 have A:=left_ne_zero_of_mul hn
 have B:=right_ne_zero_of_mul hn
 field_simp [A,B] <;>ring

theorem tau_gram(u v w z:Vec ι)(hu:dot u u=0)(hv:dot v v=0)(hw:dot w w=0)(hz:dot z z=0)
 (hn:N u v w z≠0):
 (∑i:ι,∑j:ι,(dtau i j u v w z)^2)=4*tau u v w z*(1-sig u v w z-tau u v w z):=by
 have n:N u v z w≠0:=by unfold N at hn ⊢;rwa [dot_comm z w]
 simp_rw [dtau]
 rw [sigma_gram u v z w hu hv hz hw n,reversed_sig u v w z,reversed_tau u v w z]
 ring

theorem cross_gram(u v w z:Vec ι)(hu:dot u u=0)(hv:dot v v=0)(hw:dot w w=0)(hz:dot z z=0)
 (hn:N u v w z≠0):
 (∑i:ι,∑j:ι,dsig i j u v w z*dtau i j u v w z)= -8*sig u v w z*tau u v w z:=by
 simp only [dsig,dtau]
 rw [linear_gram]
 simp only [biv_gram,hu,hv,hw,hz,zero_mul,mul_zero,zero_sub]
 simp only [sig,tau,N] at hn ⊢
 simp only [dot_comm z u,dot_comm z v,dot_comm w u,dot_comm w v,dot_comm v u,dot_comm z w]
 have A:=left_ne_zero_of_mul hn
 have B:=right_ne_zero_of_mul hn
 field_simp [A,B] <;>ring

theorem sigma_drift(u v w z:Vec ι)(hn:N u v w z≠0):
 (∑i:ι,∑j:ι,ddsig i j u v w z)=
 4*(1-tau u v w z)-4*((Fintype.card ι:ℂ)-1)*sig u v w z:=by
 unfold ddsig
 simp only [Finset.sum_add_distrib,mul_assoc (2/N u v w z),←Finset.mul_sum]
 rw [rot2_sum,rot2_sum,biv_gram]
 rw [dot_comm w v]
 simp only [sig,tau,N] at hn ⊢
 have A:=left_ne_zero_of_mul hn
 have B:=right_ne_zero_of_mul hn
 field_simp [A,B] <;>ring

theorem tau_drift(u v w z:Vec ι)(hn:N u v w z≠0):
 (∑i:ι,∑j:ι,ddtau i j u v w z)=
 4*(1-sig u v w z)-4*((Fintype.card ι:ℂ)-1)*tau u v w z:=by
 have n:N u v z w≠0:=by unfold N at hn ⊢;rwa [dot_comm z w]
 simp_rw [ddtau]
 rw [sigma_drift u v z w n,reversed_tau u v w z,reversed_sig u v w z]

/-- A general second-jet of a composite F(sigma,tau) under a pair
rotation has the actual chain-rule coefficients below. Summing
with the physical 1/4 factor produces Nirschl–Osborn (B.6). -/
def chain2(i j:ι)(u v w z:Vec ι)(Fs Ft Fss Fst Ftt:ℂ):ℂ:=
 Fss*(dsig i j u v w z)^2+2*Fst*(dsig i j u v w z*dtau i j u v w z)+
 Ftt*(dtau i j u v w z)^2+Fs*ddsig i j u v w z+Ft*ddtau i j u v w z

theorem physical_symbol(u v w z:Vec ι)(hu:dot u u=0)(hv:dot v v=0)(hw:dot w w=0)(hz:dot z z=0)
 (hn:N u v w z≠0)(Fs Ft Fss Fst Ftt:ℂ):
 (1/4:ℂ)*(∑i:ι,∑j:ι,chain2 i j u v w z Fs Ft Fss Fst Ftt)=
 (1-sig u v w z-tau u v w z)*(sig u v w z*Fss+tau u v w z*Ftt+Fs+Ft)-
 4*sig u v w z*tau u v w z*Fst-
 ((Fintype.card ι:ℂ)-2)*(sig u v w z*Fs+tau u v w z*Ft):=by
 unfold chain2
 simp_rw [Finset.sum_add_distrib,←Finset.mul_sum]
 rw [sigma_gram u v w z hu hv hw hz hn,tau_gram u v w z hu hv hw hz hn,
  cross_gram u v w z hu hv hw hz hn,sigma_drift u v w z hn,tau_drift u v w z hn]
 ring

#print axioms sigma_gram
#print axioms cross_gram
#print axioms sigma_drift
#print axioms physical_symbol
end AdS5CFT4.SUSY.RChannel
