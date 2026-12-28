import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Literal flat scalar stress tensor and the massless de Donder
rank-four projector. Arbitrary finite diagonal pseudo-Euclidean
metric with signs squared equal one. This is a massless trace
subtraction (d−2), not the old massive Spin(9) projector. -/
noncomputable section
namespace AdS5CFT4.Protected.TauFlat
open Finset
abbrev Vec (n:ℕ):=Fin n→ℝ
abbrev Mat (n:ℕ):=Fin n→Fin n→ℝ
def lorentz (n:ℕ):Vec n:=fun i=>if i.val=0 then -1 else 1
lemma lorentz_sq (n:ℕ)(i:Fin n):(lorentz n i)^2=1:=by unfold lorentz;split <;>norm_num
def eta {n:ℕ}(g:Vec n):Mat n:=fun i j=>if i=j then g i else 0
def dot {n:ℕ}(g a b:Vec n):ℝ:=∑ i,g i*a i*b i
def outer {n:ℕ}(a b:Vec n):Mat n:=fun i j=>a i*b j
def tr {n:ℕ}(g:Vec n)(T:Mat n):ℝ:=∑ i,g i*T i i
def pair {n:ℕ}(g:Vec n)(S T:Mat n):ℝ:=∑ i,∑ j,g i*g j*S i j*T i j
def stress {n:ℕ}(g a b:Vec n):Mat n:=outer a b+outer b a-dot g a b • eta g
lemma dot_comm {n:ℕ}(g a b:Vec n):dot g a b=dot g b a:=by unfold dot;apply sum_congr rfl;intro i _;ring
lemma dot_add_right {n:ℕ}(g a b c:Vec n):dot g a (b+c)=dot g a b+dot g a c:=by unfold dot;simp [Pi.add_apply,mul_add,sum_add_distrib]
lemma dot_zero_right {n:ℕ}(g a:Vec n):dot g a 0=0:=by simp [dot]
lemma stress_sym {n:ℕ}(g a b:Vec n)(i j:Fin n):stress g a b i j=stress g a b j i:=by
 unfold stress outer eta
 simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
 by_cases H:i=j
 · subst j;rfl
 · simp [H,Ne.symm H];ring
lemma tr_add {n:ℕ}(g:Vec n)(A B:Mat n):tr g (A+B)=tr g A+tr g B:=by simp [tr,Pi.add_apply,mul_add,sum_add_distrib]
lemma tr_sub {n:ℕ}(g:Vec n)(A B:Mat n):tr g (A-B)=tr g A-tr g B:=by simp [tr,Pi.sub_apply,mul_sub,sum_sub_distrib]
lemma tr_scale {n:ℕ}(g:Vec n)(c:ℝ)(A:Mat n):tr g (c • A)=c*tr g A:=by
 unfold tr;rw [mul_sum];apply sum_congr rfl;intro i _;simp [Pi.smul_apply,smul_eq_mul];ring
lemma tr_outer {n:ℕ}(g a b:Vec n):tr g (outer a b)=dot g a b:=by unfold tr outer dot;apply sum_congr rfl;intro i _;ring
lemma tr_eta {n:ℕ}(g:Vec n)(hg:∀i,g i^2=1):tr g (eta g)=n:=by
 unfold tr eta;simp only [ite_true,←pow_two,hg];simp
lemma pair_comm {n:ℕ}(g:Vec n)(A B:Mat n):pair g A B=pair g B A:=by unfold pair;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
lemma pair_add {n:ℕ}(g:Vec n)(A B C:Mat n):pair g A (B+C)=pair g A B+pair g A C:=by simp [pair,Pi.add_apply,mul_add,sum_add_distrib]
lemma pair_sub {n:ℕ}(g:Vec n)(A B C:Mat n):pair g A (B-C)=pair g A B-pair g A C:=by simp [pair,Pi.sub_apply,mul_sub,sum_sub_distrib]
lemma pair_scale {n:ℕ}(g:Vec n)(A B:Mat n)(c:ℝ):pair g A (c • B)=c*pair g A B:=by
 unfold pair;rw [mul_sum];apply sum_congr rfl;intro i _;rw [mul_sum];apply sum_congr rfl;intro j _;simp [Pi.smul_apply,smul_eq_mul];ring
lemma pair_add_left {n:ℕ}(g:Vec n)(A B C:Mat n):pair g (A+B) C=pair g A C+pair g B C:=by rw [pair_comm g (A+B),pair_add,pair_comm g C A,pair_comm g C B]
lemma pair_sub_left {n:ℕ}(g:Vec n)(A B C:Mat n):pair g (A-B) C=pair g A C-pair g B C:=by rw [pair_comm g (A-B),pair_sub,pair_comm g C A,pair_comm g C B]
lemma pair_scale_left {n:ℕ}(g:Vec n)(A B:Mat n)(c:ℝ):pair g (c • A) B=c*pair g A B:=by rw [pair_comm g (c • A),pair_scale,pair_comm g B A]
lemma pair_outer {n:ℕ}(g a b c d:Vec n):pair g (outer a b) (outer c d)=dot g a c*dot g b d:=by
 unfold pair outer dot;rw [sum_mul];apply sum_congr rfl;intro i _;rw [mul_sum];apply sum_congr rfl;intro j _;ring
lemma pair_eta {n:ℕ}(g:Vec n)(hg:∀i,g i^2=1)(A:Mat n):pair g A (eta g)=tr g A:=by
 unfold pair eta tr
 apply sum_congr rfl;intro i _
 simp [mul_ite]
 have E:g i*g i=1:=by simpa [pow_two] using hg i
 calc _= (g i*g i)*(g i*A i i):=by ring
      _=_:=by rw [E,one_mul]
lemma eta_pair {n:ℕ}(g:Vec n)(hg:∀i,g i^2=1)(A:Mat n):pair g (eta g) A=tr g A:=by rw [pair_comm,pair_eta g hg]
theorem source_trace {n:ℕ}(g a b:Vec n)(hg:∀i,g i^2=1):tr g (stress g a b)=(2-(n:ℝ))*dot g a b:=by
 unfold stress;rw [tr_sub,tr_add,tr_outer,tr_outer,tr_scale,tr_eta g hg,dot_comm g b a];ring
theorem source_pair {n:ℕ}(g a b c d:Vec n)(hg:∀i,g i^2=1):
 pair g (stress g a b) (stress g c d)=2*(dot g a c*dot g b d+dot g a d*dot g b c)+((n:ℝ)-4)*dot g a b*dot g c d:=by
 unfold stress
 simp only [pair_sub_left,pair_add_left,pair_scale_left,pair_sub,pair_add,pair_scale,pair_outer,pair_eta g hg,eta_pair g hg,tr_outer,tr_eta g hg]
 rw [tr_sub,tr_add,tr_outer,tr_outer,tr_scale,tr_eta g hg,dot_comm g b a,dot_comm g d c];ring

def projector {n:ℕ}(g:Vec n)(i j k l:Fin n):ℝ:=
 (eta g i k*eta g j l+eta g i l*eta g j k)/2-eta g i j*eta g k l/((n:ℝ)-2)
def projected {n:ℕ}(g:Vec n)(T:Mat n):Mat n:=fun i j=>∑ k,∑ l,projector g i j k l*T k l
lemma actual_projected {n:ℕ}(g:Vec n)(T:Mat n)(i j:Fin n):projected g T i j=
 g i*g j*(T i j+T j i)/2-eta g i j*tr g T/((n:ℝ)-2):=by
 have A:(∑k:Fin n,∑l:Fin n,eta g i k*eta g j l*T k l)=g i*g j*T i j:=by simp [eta,ite_mul,mul_ite]
 have B:(∑k:Fin n,∑l:Fin n,eta g i l*eta g j k*T k l)=g i*g j*T j i:=by simp [eta,ite_mul,mul_ite]
 have C:(∑k:Fin n,∑l:Fin n,eta g i j*eta g k l*T k l)=eta g i j*tr g T:=by
   simp only [mul_assoc,←mul_sum]
   congr 1;unfold tr eta; simp [ite_mul]
 have E(k l:Fin n):projector g i j k l*T k l=
  (eta g i k*eta g j l*T k l+eta g i l*eta g j k*T k l)/2-eta g i j*eta g k l*T k l/((n:ℝ)-2):=by unfold projector;ring
 unfold projected
 simp only [E,sum_sub_distrib,←sum_div,sum_add_distrib]
 rw [A,B,C];ring

def sewing {n:ℕ}(g:Vec n)(S T:Mat n):ℝ:=∑i,∑j,S i j*projected g T i j
lemma sewing_read {n:ℕ}(g:Vec n)(S T:Mat n)(sym:∀i j,T i j=T j i):
 sewing g S T=pair g S T-tr g S*tr g T/((n:ℝ)-2):=by
 have E(i j:Fin n):S i j*projected g T i j=g i*g j*S i j*T i j-(S i j*eta g i j*tr g T)/((n:ℝ)-2):=by
   rw [actual_projected,sym j i];ring
 have A:(∑i:Fin n,∑j:Fin n,S i j*eta g i j)=tr g S:=by unfold tr eta;simp [mul_ite,mul_comm]
 unfold sewing pair
 simp only [E,sum_sub_distrib,←sum_div,←sum_mul]
 rw [A]

theorem actual_stress_sewing {n:ℕ}(g a b c d:Vec n)(hg:∀i,g i^2=1)(hn:2<n):
 sewing g (stress g a b) (stress g c d)=2*(dot g a c*dot g b d+dot g a d*dot g b c-dot g a b*dot g c d):=by
 rw [sewing_read _ _ _ (stress_sym g c d),source_pair _ _ _ _ _ hg,source_trace _ _ _ hg,source_trace _ _ _ hg]
 have HN:2<(n:ℝ):=by exact_mod_cast hn
 have N:(n:ℝ)-2≠0:=by linarith
 field_simp [N] <;>ring

def divergence {n:ℕ}(g q:Vec n)(T:Mat n)(j:Fin n):ℝ:=∑ i,g i*q i*T i j
lemma div_outer {n:ℕ}(g q a b:Vec n)(j:Fin n):divergence g q (outer a b) j=dot g q a*b j:=by
 unfold divergence outer dot;rw [sum_mul];apply sum_congr rfl;intro i _;ring
lemma div_eta {n:ℕ}(g q:Vec n)(hg:∀i,g i^2=1)(j:Fin n):divergence g q (eta g) j=q j:=by
 unfold divergence eta;simp [mul_ite]
 have E:g j*g j=1:=by simpa [pow_two] using hg j
 calc _= (g j*g j)*q j:=by ring
      _=_:=by rw [E,one_mul]
theorem actual_conservation {n:ℕ}(g a b:Vec n)(hg:∀i,g i^2=1)(ha:dot g a a=0)(hb:dot g b b=0)(j:Fin n):
 divergence g (a+b) (stress g a b) j=0:=by
 have A (X Y:Mat n):divergence g (a+b) (X+Y) j=divergence g (a+b) X j+divergence g (a+b) Y j:=by simp [divergence,Pi.add_apply,mul_add,sum_add_distrib]
 have S (X Y:Mat n):divergence g (a+b) (X-Y) j=divergence g (a+b) X j-divergence g (a+b) Y j:=by simp [divergence,Pi.sub_apply,mul_sub,sum_sub_distrib]
 have C (k:ℝ)(X:Mat n):divergence g (a+b) (k • X) j=k*divergence g (a+b) X j:=by unfold divergence;rw [mul_sum];apply sum_congr rfl;intro i _;simp [Pi.smul_apply,smul_eq_mul];ring
 rw [stress,S,A,C,div_outer,div_outer,div_eta _ _ hg j]
 have L (x:Vec n):dot g (a+b) x=dot g a x+dot g b x:=by rw [dot_comm,dot_add_right,dot_comm g x a,dot_comm g x b]
 rw [L,L,ha,hb,dot_comm g b a]
 simp only [Pi.add_apply];ring
#print axioms actual_projected
#print axioms actual_stress_sewing
#print axioms actual_conservation
end AdS5CFT4.Protected.TauFlat
