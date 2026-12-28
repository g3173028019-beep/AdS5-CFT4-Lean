import AdS5CFT4.Protected.EinsteinShearWard
import AdS5CFT4.Protected.MaxwellSourceMass
/-! # True differential stress/scalar/scalar Ward equations at separated boundary points
The conformal tensor is checked by four Cartesian partial derivatives. This
is a boundary result and does not identify a complete unprojected bulk graviton
three-point function. Its coefficient remains free until the dilation Ward test. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.StressScalar
open Real Set Filter MeasureTheory Contact
open scoped Topology
abbrev I:=Fin 4
def q (u a:E4):=dist u a^2
def A (u a:E4) (i:I):=(u i-a i)/q u a
def D (u a b:E4) (i:I):=A u a i-A u b i
def S (u a b:E4) (i:I):=A u a i+A u b i
def diff (u a b:E4):=(q u a)⁻¹-(q u b)⁻¹
def size (u a b:E4):=q a b/(q u a*q u b)
def W (u a b:E4):=1/(q a b*q u a*q u b)
def tensor (coef:ℝ) (u a b:E4) (i j:I):=
  coef*W u a b*(D u a b i*D u a b j-MaxwellSource.eta i j*size u a b/4)
lemma nsq (u a:E4): (∑ i:I,(u i-a i)^2)=q u a:=by simp [q,dist_eq_norm,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]
lemma qpos {u a:E4} (h:u≠a):0<q u a:=sq_pos_of_pos (dist_pos.mpr h)
private lemma AA {u a:E4} (h:u≠a): (∑ i:I,A u a i^2)=(q u a)⁻¹:=by
  simp only [A,div_pow,←Finset.sum_div,nsq];field_simp [(qpos h).ne']
private lemma AB (u a b:E4): (∑ i:I,A u a i*A u b i)=(q u a+q u b-q a b)/(2*(q u a*q u b)):=by
  simp only [A,div_mul_div_comm,←Finset.sum_div,Four.Derivative.polarization,q];ring
theorem norm_D {u a b:E4} (ha:u≠a) (hb:u≠b):
    (∑ i:I,(D u a b i)^2)=size u a b:=by
  have E (i:I):D u a b i^2=A u a i^2+A u b i^2-2*(A u a i*A u b i):=by unfold D;ring
  simp_rw [E,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [AA ha,AA hb,AB,size];field_simp [(qpos ha).ne',(qpos hb).ne'];ring
theorem dot_DS {u a b:E4} (ha:u≠a) (hb:u≠b):
    (∑ i:I,D u a b i*S u a b i)=diff u a b:=by
  have E (i:I):D u a b i*S u a b i=A u a i^2-A u b i^2:=by unfold D S;ring
  simp_rw [E,Finset.sum_sub_distrib,AA ha,AA hb,diff]

theorem no_trace {u a b:E4} (ha:u≠a) (hb:u≠b) (coef:ℝ):
    (∑ i:I,tensor coef u a b i i)=0:=by
  simp only [tensor,MaxwellSource.eta,if_true,one_mul,←sq,←Finset.mul_sum,Finset.sum_sub_distrib,norm_D ha hb]
  simp <;> ring_nf <;> simp

lemma step0 (i:I):step i 0=0:=by simp [step]
private lemma qderiv (i:I) (u a:E4):HasDerivAt (fun t=>q (u+step i t) a) (2*(u i-a i)) 0:=by
  simp only [q,step_dist];have H:=(((hasDerivAt_id (0:ℝ)).const_mul (2*(u i-a i))).const_add (dist u a^2)).add (hasDerivAt_pow 2 0)
  convert H using 1 <;> first | rfl | (simp <;> ring)
private lemma dx (k i:I) (u a:E4):HasDerivAt (fun t=>(u+step k t) i-a i) (MaxwellSource.eta k i) 0:=by
  by_cases e:i=k
  · subst i;simpa [step,PiLp.add_apply,EuclideanSpace.single,PiLp.single_apply,MaxwellSource.eta] using
      (((hasDerivAt_id (0:ℝ)).const_add (u k)).sub_const (a k))
  · simpa [step,PiLp.add_apply,EuclideanSpace.single,PiLp.single_apply,MaxwellSource.eta,e,Ne.symm e] using hasDerivAt_const (0:ℝ) (u i-a i)
lemma Ad (k i:I) {u a:E4} (ha:u≠a):
    HasDerivAt (fun t=>A (u+step k t) a i)
      (MaxwellSource.eta k i*(q u a)⁻¹-2*A u a k*A u a i) 0:=by
  have H:=(dx k i u a).div (qderiv k u a) (by simpa [step0] using (qpos ha).ne')
  unfold A;convert H using 1;simp [step0];field_simp [(qpos ha).ne'] <;> ring
lemma Dd (k i:I) {u a b:E4} (ha:u≠a) (hb:u≠b):
    HasDerivAt (fun t=>D (u+step k t) a b i)
      (MaxwellSource.eta k i*diff u a b-D u a b k*S u a b i-S u a b k*D u a b i) 0:=by
  apply ((Ad k i ha).sub (Ad k i hb)).congr_deriv
  unfold diff D S;ring
private lemma invd (k:I) {u a:E4} (ha:u≠a): HasDerivAt (fun t=>(q (u+step k t) a)⁻¹)
    (-2*A u a k*(q u a)⁻¹) 0:=by
  have H:=(qderiv k u a).inv (by simpa [step0] using (qpos ha).ne')
  convert H using 1;simp only [step0,add_zero];unfold A;field_simp [(qpos ha).ne'] <;> ring
lemma Wd (k:I) {u a b:E4} (ha:u≠a) (hb:u≠b): HasDerivAt (fun t=>W (u+step k t) a b)
    (-2*W u a b*S u a b k) 0:=by
  have E (x:E4):W x a b=(q a b)⁻¹*((q x a)⁻¹*(q x b)⁻¹):=by unfold W;simp only [one_div,mul_inv_rev];ring
  simp_rw [E];apply (((invd k ha).mul (invd k hb)).const_mul _).congr_deriv;simp only [step0,add_zero];unfold S;ring
lemma sized (k:I) {u a b:E4} (ha:u≠a) (hb:u≠b): HasDerivAt (fun t=>size (u+step k t) a b)
    (-2*size u a b*S u a b k) 0:=by
  have E (x:E4):size x a b=q a b*((q x a)⁻¹*(q x b)⁻¹):=by unfold size;simp [div_eq_mul_inv,mul_comm]
  simp_rw [E];apply (((invd k ha).mul (invd k hb)).const_mul _).congr_deriv;simp only [step0,add_zero];unfold S;ring
end AdS5CFT4.Protected.Witten.StressScalar
#print axioms AdS5CFT4.Protected.Witten.StressScalar.no_trace
