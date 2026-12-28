import AdS5CFT4.Protected.ChargeFourHarmonicProjection

/-! Original six-coordinate Fischer metric of the rank-four harmonic
projector, with both SO(6) trace subtractions. Its normalized exchange
tensor is obtained by actual Gaussian creation/annihilation and
Laplacian adjoints, not imposed as a guessed symmetric tensor. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.ChargeFour
open KK.Polarization RoundFive MvPolynomial Finset
open AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate

lemma direction_lin(u v:Six):dir u (lin v)=C (scalar u v):=by
 rw [ddir];simp only [dlin,Algebra.smul_def,MvPolynomial.algebraMap_eq,←map_mul,←map_sum,scalar]
lemma direction_constant(u:Six)(c:ℂ):dir u (C c)=0:=by simp [ddir,pderiv_C]

lemma pair2_read(a b c e:Six):Gaussian.inner (mark2 (bar a) (bar b)) (mark2 c e)=scalar a c*scalar b e+scalar a e*scalar b c:=by
 rw [mark2,adj_lin,←pow_one (lin (bar b)),reproduce 1 b _ (by simpa using dir_hom 2 a _ (mark2_hom c e))]
 norm_num only [Nat.factorial_one,Nat.cast_one,one_mul]
 unfold mark2
 simp only [dir_mul,direction_lin,map_add,map_mul,eval_C,read_lin,scalar_symm c b,scalar_symm e b]
 ring

lemma twice_direction_mark4(a b c e:Six):
 eval b (dir a (dir a (mark4 c e)))=
 2*(scalar a c)^2*(scalar b e)^2+8*scalar a c*scalar a e*scalar b c*scalar b e+2*(scalar a e)^2*(scalar b c)^2:=by
 unfold mark4
 simp only [pow_two,dir_mul,map_add,direction_lin,direction_constant,map_mul,map_zero,eval_C,read_lin,scalar_symm c b,scalar_symm e b]
 ring

lemma pair4_read(a b c e:Six):Gaussian.inner (mark4 (bar a) (bar b)) (mark4 c e)=
 4*((scalar a c)^2*(scalar b e)^2+4*scalar a c*scalar a e*scalar b c*scalar b e+(scalar a e)^2*(scalar b c)^2):=by
 rw [mark4,pow_two (lin (bar a)),mul_assoc,adj_lin,adj_lin]
 have H:(dir a (dir a (mark4 c e))).IsHomogeneous 2:=by simpa using dir_hom 3 a _ (dir_hom 4 a _ (mark4_hom c e))
 rw [reproduce 2 b _ H,twice_direction_mark4];norm_num [Nat.factorial_succ];ring

lemma lap_adjoint_right(F G:P):Gaussian.inner F (radiusSq*G)=Gaussian.inner (lap F) G:=by
 rw [←inner_conj,lap_adj,inner_conj]

lemma pair_radial_read(a b c e:Six)(ha:scalar a a=0)(hb:scalar b b=0):
 Gaussian.inner (mark4 (bar a) (bar b)) (radiusSq*mark2 c e)=8*scalar a b*(scalar a c*scalar b e+scalar a e*scalar b c):=by
 rw [lap_adjoint_right,lap_mark4 _ _ (bar_null ha) (bar_null hb),scale_left,pair2_read,barScalar,map_mul,Complex.conj_conj]
 have H:conj (8:ℂ)=8:=by rw [←Complex.ofReal_ofNat,Complex.conj_ofReal]
 rw [H] <;>ring

lemma lap2_mark(a b:Six)(ha:scalar a a=0)(hb:scalar b b=0):lap (lap (mark4 a b))=C (16*(scalar a b)^2):=by
 rw [lap_mark4 a b ha hb,C_mul',map_smul,lap_mark2 a b ha hb,←C_mul',←map_mul]
 congr 1;ring

lemma pair_radial4_read(a b:Six)(ha:scalar a a=0)(hb:scalar b b=0):
 Gaussian.inner (mark4 (bar a) (bar b)) (radiusSq*radiusSq)=16*(scalar a b)^2:=by
 rw [lap_adjoint_right,←mul_one radiusSq,lap_adjoint_right,lap2_mark _ _ (bar_null ha) (bar_null hb)]
 unfold Gaussian.inner
 simp [barScalar,show conj (16:ℂ)=16 by rw [←Complex.ofReal_ofNat,Complex.conj_ofReal]]

/-- The normalized degree-four inverse harmonic metric in null external
polarizations, including the second trace subtraction. -/
def tensor4(a b c e:Six):ℂ:=
 ((scalar a c)^2*(scalar b e)^2+4*scalar a c*scalar a e*scalar b c*scalar b e+(scalar a e)^2*(scalar b c)^2)/6-
 (2/15)*scalar a b*scalar c e*(scalar a c*scalar b e+scalar a e*scalar b c)+(scalar a b)^2*(scalar c e)^2/60

theorem actual_tensor4(a b c e:Six)(ha:scalar a a=0)(hb:scalar b b=0)(hc:scalar c c=0)(he:scalar e e=0):
 Gaussian.inner (slot4 (bar a) (bar b)) (slot4 c e)=24*tensor4 a b c e:=by
 rw [projection_metric a b _ (harmonic_slot4 c e hc he),slot4,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,scale_right,scale_right,
   pair4_read,pair_radial_read _ _ _ _ ha hb,pair_radial4_read _ _ ha hb]
 unfold tensor4;ring

theorem selected_tensor4:tensor4 em ep ep em=1/20:=by
 simp only [tensor4,tests.1,tests.2.1,tests.2.2.1,tests.2.2.2,one_pow,zero_pow (by decide:2≠0),one_mul,mul_one,mul_zero,zero_mul,add_zero,zero_add]
 norm_num

#print axioms actual_tensor4
#print axioms selected_tensor4
end AdS5CFT4.Protected.MixedExchange.ChargeFour
