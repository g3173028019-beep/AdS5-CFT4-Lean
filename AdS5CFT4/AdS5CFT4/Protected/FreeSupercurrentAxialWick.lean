import AdS5CFT4.Protected.FreeSupercurrentClifford
import AdS5CFT4.Gauge.FreeMaxwellShear

/-! Selected free vector-multiplet supercurrent axial separated
Wick kernel, with the actual ∂∂ photon propagator and actual
slash derivative of the canonical Euclidean Green function.
The independent Euclidean barred gamma convention is explicit;
this is not the complete N=4 interacting Noether current. -/
noncomputable section
namespace AdS5CFT4.Protected.RS5.FreeCurrent
open AdS5CFT4.SUSY.SchurKK AdS5CFT4.Gauge.FreeVector Matrix Finset
open scoped BigOperators
def pairs : Finset (D×D):=univ.filter fun p=>p.1<p.2
def flipSign(p:D×D)(a:D):ℂ:=if a=p.1∨a=p.2 then -1 else 1
lemma flip_sq(p:D×D)(a:D):flipSign p a^2=1:=by unfold flipSign;split_ifs <;>norm_num
lemma sign_pair_sum(a b:D):(∑p∈pairs,flipSign p a*flipSign p b)=if a=b then 6 else -2:=by
  fin_cases a <;>fin_cases b <;>norm_num [pairs,flipSign,Finset.sum_filter,Fintype.sum_prod_type,Fin.sum_univ_four]
lemma pair_square(p:D×D)(hp:p∈pairs):γ2 p.1 p.2*γ2 p.1 p.2= -1:=by
  have H:p.1≠p.2:=ne_of_lt ((mem_filter.mp hp).2)
  have E:γ2 p.1 p.2=γ p.1*γ p.2:=by unfold γ2 gamma2 γ;simp [H]
  rw [E]
  calc _=γ p.1*(γ p.2*γ p.1)*γ p.2:=by noncomm_ring
       _= -(γ p.1*γ p.1)*(γ p.2*γ p.2):=by rw [anti (Ne.symm H)];noncomm_ring
       _=_:=by rw [square,square,mul_one]
lemma conjugate_pair(p:D×D)(hp:p∈pairs)(a:D):
    γ2 p.1 p.2*γ a=flipSign p a • (γ a*γ2 p.1 p.2):=by
  have H:p.1≠p.2:=ne_of_lt ((mem_filter.mp hp).2)
  have E:=two_conjugation a p.1 p.2 H
  calc _=γ a*(γ a*γ2 p.1 p.2*γ a):=by rw [←mul_assoc,←mul_assoc,square,one_mul]
       _=_:=by rw [E,←show flipSign p a=(if a=p.1∨a=p.2 then -(1:ℂ) else 1) from rfl,mul_smul_comm]
lemma gamma_wick_pair(p:D×D)(hp:p∈pairs)(r a b:D):
    -flipSign p r • (γ2 p.1 p.2*γ a*γ r*γ b*γ2 p.1 p.2)=
      (flipSign p a*flipSign p b) • (γ a*γ r*γ b):=by
  let C:=γ2 p.1 p.2
  have J(q:D):C*γ q=flipSign p q • (γ q*C):=conjugate_pair p hp q
  have E:C*γ a*γ r*γ b=(flipSign p a*flipSign p r*flipSign p b) • (γ a*γ r*γ b*C):=by
    rw [J a,smul_mul_assoc,smul_mul_assoc]
    have F:(γ a*C)*γ r*γ b=γ a*(C*γ r)*γ b:=by noncomm_ring
    rw [F,J r,mul_smul_comm,smul_mul_assoc,smul_smul]
    have G:γ a*(γ r*C)*γ b=γ a*γ r*(C*γ b):=by noncomm_ring
    rw [G,J b,mul_smul_comm,smul_smul,mul_assoc]
    simp only [mul_assoc]
  change -flipSign p r • (C*γ a*γ r*γ b*C)=_
  rw [E,smul_mul_assoc,smul_smul]
  have K:(γ a*γ r*γ b*C)*C=γ a*γ r*γ b*(C*C):=by noncomm_ring
  rw [K,show C*C= -1 from pair_square p hp,mul_neg,mul_one,smul_neg,←neg_smul]
  have H: -(-flipSign p r*(flipSign p a*flipSign p r*flipSign p b))=flipSign p a*flipSign p b:=by
    linear_combination (flipSign p a*flipSign p b)*(flip_sq p r)
  rw [H]
def axialWickShape(r a b:D):Mat:=∑p∈pairs,-flipSign p r • (γ2 p.1 p.2*γ a*γ r*γ b*γ2 p.1 p.2)
theorem original_axial_shape(r a b:D):axialWickShape r a b=(if a=b then (6:ℂ) else -2) • (γ a*γ r*γ b):=by
  unfold axialWickShape
  rw [sum_congr rfl (fun p hp=>gamma_wick_pair p hp r a b)]
  rw [←sum_smul,sign_pair_sum]
/-- The projection is on an actual gamma-traceless source, not the
unprojected nonconserved vector-spinor kernel. -/
theorem axial_traceless_response(r a:D)(w:D→V)(h:∑b:D,γ b *ᵥw b=0):
    (∑b:D,axialWickShape r a b *ᵥw b)=
      (-8:ℂ) • (γ r *ᵥ((if a=r then -(1:ℂ) else 1) • w a)):=by
  simp_rw [original_axial_shape,Matrix.smul_mulVec,show ∀b:D,(if a=b then (6:ℂ) else -2)=(if a=b then 8 else 0)-2 from fun b=>by split_ifs <;>norm_num,sub_smul,sum_sub_distrib]
  have E:(∑b:D,(if a=b then (8:ℂ) else 0) • ((γ a*γ r*γ b) *ᵥw b))=(8:ℂ) • ((γ a*γ r*γ a) *ᵥw a):=by
    rw [sum_eq_single a]
    · simp
    · intro b hb h;simp [Ne.symm h]
    · simp
  rw [E]
  simp_rw [←smul_sum,←Matrix.mulVec_mulVec,←Matrix.mulVec_sum,h,Matrix.mulVec_zero,smul_zero,sub_zero]
  by_cases H:a=r
  · subst a;rw [Matrix.mulVec_mulVec,square,Matrix.one_mulVec];simp [Matrix.mulVec_neg] <;>module
  have E':γ a*γ r*γ a= -γ r:=by rw [anti H,neg_mul,mul_assoc,square,mul_one]
  simp_rw [Matrix.mulVec_mulVec]
  rw [←mul_assoc,E',Matrix.neg_mulVec,if_neg H,one_smul];module
lemma axial_second(κ t:ℝ)(ht:t≠0)(a b:D):
    -part a (part b (G κ)) (axis t)=(if a=b then (if a=0 then -6 else 2) else 0)*κ/t^4:=by
  rw [green_cross _ _ (by rw [axis_rSquare];exact pow_ne_zero _ ht),axis_rSquare]
  by_cases E:a=b
  · subst b;by_cases H:a=0 <;>simp [H,axis,AdS5CFT4.Gauge.delta] <;>field_simp [ht] <;>ring
  · by_cases H:a=0
    · subst a;simp [AdS5CFT4.Gauge.delta,axis,E,Ne.symm E]
    · simp [AdS5CFT4.Gauge.delta,axis,E,H,Ne.symm E]
lemma axial_pair_FF(κ t:ℝ)(ht:t≠0)(p q:D×D)(hp:p∈pairs)(hq:q∈pairs):
    (FF κ t p.1 p.2 q.1 q.2:ℂ)=if p=q then (4*κ/t^4:ℝ)*(flipSign p 0) else 0:=by
  have P:p.1<p.2:=(mem_filter.mp hp).2
  have Q:q.1<q.2:=(mem_filter.mp hq).2
  unfold FF photonD
  simp_rw [axial_second κ t ht]
  by_cases H:p=q
  · subst q
    simp only [AdS5CFT4.Gauge.delta,ite_true,ne_of_lt P,Ne.symm (ne_of_lt P),if_false]
    by_cases E:p.1=0
    · have J:p.2≠0:=ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) P)
      simp [flipSign,E,J,Ne.symm J] <;>ring
    · have J:p.2≠0:=ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) P)
      simp [flipSign,E,J,Ne.symm E,Ne.symm J] <;>ring
  · have N:¬(p.1=q.2∧p.2=q.1):=by
      rintro ⟨E,J⟩
      rw [←E,←J] at Q
      exact (not_lt_of_ge P.le) Q
    have M:¬(p.1=q.1∧p.2=q.2):=by intro E;exact H (Prod.ext E.1 E.2)
    simp only [AdS5CFT4.Gauge.delta,if_neg H]
    by_cases e:p.1=q.1 <;>by_cases f:p.2=q.2 <;>by_cases g:p.1=q.2 <;>by_cases h:p.2=q.1 <;>simp_all [eq_comm] <;>ring
/-- Canonical free Euclidean Dirac numerator derived as minus the
actual gradient of the scalar Green function G=κ/|x|². -/
def freeSpin(κ:ℝ)(x:AdS5CFT4.Gauge.Point):Mat:=∑a:D,(-(part a (G κ) x):ℂ) • γ a
lemma axial_spin(κ t:ℝ)(ht:t≠0):freeSpin κ (axis t)=((2*κ/t^3:ℝ):ℂ) • γ 0:=by
  unfold freeSpin
  simp_rw [green_first κ _ (by rw [axis_rSquare];exact pow_ne_zero _ ht)]
  rw [sum_eq_single 0]
  · simp [axis,axis_rSquare,←neg_smul] <;>field_simp [ht] <;>module
  · intro a ha H;simp [axis,H]
  · simp
/-- Original color-diagonal Gaussian Wick product, with the bar
matrix −γ_b γ² from adjoint of Hermitian Euclidean gammas. -/
def actualPairWick(κ t:ℝ)(a b:D):Mat:=∑p∈pairs,∑q∈pairs,
    -((FF κ t p.1 p.2 q.1 q.2:ℝ):ℂ) •
      (γ2 p.1 p.2*γ a*freeSpin κ (axis t)*γ b*γ2 q.1 q.2)
theorem actual_axial_wick(κ t:ℝ)(ht:t≠0)(a b:D):
    actualPairWick κ t a b=((8*κ^2/t^7:ℝ):ℂ) • axialWickShape 0 a b:=by
  unfold actualPairWick
  have E(p:D×D)(hp:p∈pairs):(∑q∈pairs,-((FF κ t p.1 p.2 q.1 q.2:ℝ):ℂ) •
      (γ2 p.1 p.2*γ a*freeSpin κ (axis t)*γ b*γ2 q.1 q.2))=
      ((8*κ^2/t^7:ℝ):ℂ) • (-flipSign p 0 • (γ2 p.1 p.2*γ a*γ 0*γ b*γ2 p.1 p.2)):=by
    rw [sum_eq_single p]
    · rw [axial_pair_FF κ t ht p p hp hp,if_pos rfl,axial_spin κ t ht]
      simp only [mul_smul_comm,smul_mul_assoc,smul_smul]
      congr 1;push_cast;ring
    · intro q hq H;rw [axial_pair_FF κ t ht p q hp hq,if_neg (Ne.symm H),neg_zero,zero_smul]
    · exact fun H=>False.elim (H hp)
  rw [sum_congr rfl E,←smul_sum]
  rfl
def colorWick(d:ℕ)(κ t:ℝ)(a b:D):Mat:=∑i:Fin d,∑j:Fin d,
    ((if i=j then (1:ℂ) else 0)^2) • actualPairWick κ t a b
lemma colorWick_read(d:ℕ)(κ t:ℝ)(a b:D):colorWick d κ t a b=(d:ℂ) • actualPairWick κ t a b:=by
  unfold colorWick
  have E(i:Fin d):(∑j:Fin d,((if i=j then (1:ℂ) else 0)^2) • actualPairWick κ t a b)=actualPairWick κ t a b:=by
    rw [sum_eq_single i]
    · simp
    · intro j hj h;simp [Ne.symm h]
    · simp
  simp_rw [E];simp [←Nat.cast_smul_eq_nsmul ℂ]
theorem canonical_vector_current_response(d:ℕ)(t:ℝ)(ht:t≠0)(a:D)(w:D→V)(h:∑b:D,γ b *ᵥw b=0):
    (∑b:D,colorWick d (1/(4*Real.pi^2)) t a b *ᵥw b)=
      ((-4*(d:ℝ)/(Real.pi^4*t^7):ℝ):ℂ) • (γ 0 *ᵥ((if a=0 then -(1:ℂ) else 1) • w a)):=by
  simp_rw [colorWick_read,actual_axial_wick _ t ht,Matrix.smul_mulVec,←smul_sum]
  rw [axial_traceless_response 0 a w h,smul_smul,smul_smul]
  congr 1;push_cast
  have T:(t:ℂ)≠0:=by exact_mod_cast ht
  have P:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  field_simp [T,P] <;>ring
#print axioms canonical_vector_current_response
#print axioms axial_pair_FF
#print axioms actual_axial_wick
#print axioms original_axial_shape
#print axioms axial_traceless_response
end AdS5CFT4.Protected.RS5.FreeCurrent
