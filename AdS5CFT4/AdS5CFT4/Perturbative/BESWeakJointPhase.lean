import AdS5CFT4.Perturbative.BESWeakJointCharge
import AdS5CFT4.Perturbative.BESWeakJointCoefficient

/-! Full physical BES dressing, all real momenta, at weak real g.
The joint Lipschitz coefficient tends to zero as g,h→0, uniformly in
the momenta. No charge truncation or assumption of analytic gluing. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MagnonRep Set Filter
open scoped Topology

theorem jointTerm_weak_diff {g:ℝ}(H:|g|≤1/4)(k:ℕ×ℕ)(p q:ℝ×ℝ):
    |jointTerm g k p-jointTerm g k q|≤pairMajor g k* ‖p-q‖:=by
  have A:=amp_weak H p.1
  have B:=amp_weak H p.2
  have C:=amp_weak H q.1
  have D:=amp_weak H q.2
  have L:|p.1-q.1|≤‖p-q‖:=norm_fst_le (p-q)
  have R:|p.2-q.2|≤‖p-q‖:=norm_snd_le (p-q)
  rcases k with ⟨n,m⟩
  unfold jointTerm allTerm
  split
  · rw [←mul_sub,abs_mul]
    unfold chargeWedge
    rw [sub_sub_sub_comm]
    have U:=product_charge_joint A B C D L R n m
    have V:=product_charge_joint B A D C R L n m
    refine (mul_le_mul (allCoefficient_bound g n m) ((abs_sub _ _).trans (add_le_add U V))
      (abs_nonneg _) (by positivity [(zetaPos (s:=2) (by decide)).le])).trans_eq ?_
    unfold pairMajor pairWeight
    ring
  · simp only [sub_self,abs_zero]
    exact mul_nonneg (pairMajor_nonneg g (n,m)) (norm_nonneg _)

theorem wedge_weak_abs {g:ℝ}(G:|g|≤1/4)(p q:ℝ)(n m:ℕ):
    |chargeWedge g p q n m|≤2*(1/2:ℝ)^n*(1/2:ℝ)^m:=by
  unfold chargeWedge
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have A:=charge_half_bound (amp_weak G p) n
  have B:=charge_half_bound (amp_weak G q) m
  have C:=charge_half_bound (amp_weak G q) n
  have D:=charge_half_bound (amp_weak G p) m
  exact (add_le_add (mul_le_mul A B (abs_nonneg _) (by positivity))
    (mul_le_mul C D (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem product_charge_g_difference {g h:ℝ}(G:|g|≤1/4)(H:|h|≤1/4)(p q:ℝ)(n m:ℕ):
    |chargeReal g p n*chargeReal g q m-chargeReal h p n*chargeReal h q m|≤
      32*(1/2:ℝ)^n*(1/2:ℝ)^m* |g-h|:=by
  let a:=chargeReal g p n
  let b:=chargeReal g q m
  let c:=chargeReal h p n
  let d:=chargeReal h q m
  change |a*b-c*d|≤_
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (charge_g_difference G H p n) (charge_half_bound (amp_weak G q) m)
    (abs_nonneg _) (by positivity)) (mul_le_mul (charge_half_bound (amp_weak H p) n)
    (charge_g_difference G H q m) (abs_nonneg _) (by positivity))).trans_eq (by ring)

def weakCap(g h:ℝ):ℝ:=16*(|g|+|h|)*zeta 2+512*h^2*zeta 2+32*g^2*(2*ampCap g+1)*zeta 2

theorem weakCap_nonneg(g h:ℝ):0≤weakCap g h:=by
  unfold weakCap ampCap
  positivity [(zetaPos (s:=2) (by decide)).le]

theorem weakCap_cont:Continuous (fun z:ℝ×ℝ=>weakCap z.1 z.2):=by unfold weakCap ampCap;fun_prop

theorem allTerm_g_weak_diff {g h:ℝ}(G:|g|≤1/4)(H:|h|≤1/4)(p q:ℝ)(k:ℕ×ℕ):
    |allTerm g p q k-allTerm h p q k|≤
      (16*(|g|+|h|)*zeta 2+512*h^2*zeta 2)*pairWeight k.1*pairWeight k.2* |g-h|:=by
  rcases k with ⟨n,m⟩
  have Z:0≤zeta 2:=(zetaPos (s:=2) (by decide)).le
  unfold allTerm
  dsimp only
  split
  · rw [show allCoefficient g n m*chargeWedge g p q n m-allCoefficient h n m*chargeWedge h p q n m=
      (allCoefficient g n m-allCoefficient h n m)*chargeWedge g p q n m+
        allCoefficient h n m*(chargeWedge g p q n m-chargeWedge h p q n m) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have E:|chargeWedge g p q n m-chargeWedge h p q n m|≤64*(1/2:ℝ)^n*(1/2:ℝ)^m* |g-h|:=by
      unfold chargeWedge
      rw [sub_sub_sub_comm]
      exact ((abs_sub _ _).trans (add_le_add (product_charge_g_difference G H p q n m)
        (product_charge_g_difference G H q p n m))).trans_eq (by ring)
    exact (add_le_add (mul_le_mul (allCoefficient_difference g h n m) (wedge_weak_abs G p q n m)
      (abs_nonneg _) (by positivity)) (mul_le_mul (allCoefficient_bound h n m) E
      (abs_nonneg _) (by positivity))).trans_eq (by unfold pairWeight;ring)
  · simp only [sub_self,abs_zero]
    unfold pairWeight
    positivity

theorem allTerm_weak_joint {g h:ℝ}(G:|g|≤1/4)(H:|h|≤1/4)(p q:ℝ×ℝ)(k:ℕ×ℕ):
    |allTerm g p.1 p.2 k-allTerm h q.1 q.2 k|≤
      weakCap g h*pairWeight k.1*pairWeight k.2* ‖(g,p)-(h,q)‖:=by
  have A:‖p-q‖≤‖(g,p)-(h,q)‖:=norm_snd_le ((g,p)-(h,q))
  have B:|g-h|≤‖(g,p)-(h,q)‖:=norm_fst_le ((g,p)-(h,q))
  have Z:0≤zeta 2:=(zetaPos (s:=2) (by decide)).le
  have T:=jointTerm_weak_diff G k p q
  have U:=allTerm_g_weak_diff G H q.1 q.2 k
  refine (abs_sub_le _ (allTerm g q.1 q.2 k) _).trans ?_
  change |jointTerm g k p-jointTerm g k q|+|allTerm g q.1 q.2 k-allTerm h q.1 q.2 k|≤_
  refine (add_le_add (T.trans (mul_le_mul_of_nonneg_left A (pairMajor_nonneg _ _)))
    (U.trans (mul_le_mul_of_nonneg_left B (by unfold pairWeight;positivity)))).trans_eq ?_
  unfold weakCap pairMajor
  ring

theorem pairWeight_summable:Summable pairWeight:=by
  have A:=summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1 (r:=1/2) (by norm_num)
  have B:=summable_geometric_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1)
  unfold pairWeight
  simpa only [pow_one,add_mul,one_mul] using A.add B

def weightSum:ℝ:=∑' k:ℕ×ℕ,pairWeight k.1*pairWeight k.2

theorem weak_joint_theta {g h:ℝ}(G:|g|≤1/4)(H:|h|≤1/4)(p q:ℝ×ℝ):
    |theta g p.1 p.2-theta h q.1 q.2|≤weakCap g h*weightSum* ‖(g,p)-(h,q)‖:=by
  have A:=pairWeight_summable.mul_of_nonneg pairWeight_summable (fun _=>by unfold pairWeight;positivity)
    (fun _=>by unfold pairWeight;positivity)
  have B:Summable (fun k:ℕ×ℕ=>weakCap g h*(pairWeight k.1*pairWeight k.2)* ‖(g,p)-(h,q)‖):=
    (A.mul_left _).mul_right _
  unfold theta weightSum
  rw [←Summable.tsum_sub (allPhase_summable _ _ _) (allPhase_summable _ _ _),←Real.norm_eq_abs]
  have E(k:ℕ×ℕ):‖allTerm g p.1 p.2 k-allTerm h q.1 q.2 k‖≤
      weakCap g h*(pairWeight k.1*pairWeight k.2)* ‖(g,p)-(h,q)‖:=by
    rw [Real.norm_eq_abs,←mul_assoc]
    exact allTerm_weak_joint G H p q k
  have S:=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) E B
  exact (norm_tsum_le_tsum_norm S).trans ((S.tsum_le_tsum E B).trans_eq (by rw [tsum_mul_right,tsum_mul_left]))

theorem actual_theta_strict_zero(p q:ℝ):HasStrictFDerivAt
    (fun z:ℝ×(ℝ×ℝ)=>theta z.1 z.2.1 z.2.2) (0 : (ℝ×(ℝ×ℝ)) →L[ℝ] ℝ) (0,(p,q)):=by
  rw [hasStrictFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c C
  have K:Continuous (fun z:(ℝ×(ℝ×ℝ))×(ℝ×(ℝ×ℝ))=>weakCap z.1.1 z.2.1*weightSum):=
    ((weakCap_cont.comp (continuous_fst.fst.prodMk continuous_snd.fst)).mul continuous_const)
  have Z:(fun z:(ℝ×(ℝ×ℝ))×(ℝ×(ℝ×ℝ))=>weakCap z.1.1 z.2.1*weightSum) ((0,(p,q)),(0,(p,q)))=0:=by
    simp [weakCap,ampCap]
  have A:∀ᶠ z:(ℝ×(ℝ×ℝ))×(ℝ×(ℝ×ℝ)) in 𝓝 ((0,(p,q)),(0,(p,q))),
      weakCap z.1.1 z.2.1*weightSum<c:=K.continuousAt.eventually_lt continuousAt_const (by simpa [weakCap,ampCap] using C)
  have B:∀ᶠ z:(ℝ×(ℝ×ℝ))×(ℝ×(ℝ×ℝ)) in 𝓝 ((0,(p,q)),(0,(p,q))),|z.1.1|≤1/4:=
    ((continuous_fst.fst.abs.continuousAt).eventually_lt continuousAt_const (by norm_num)).mono fun _ H=>H.le
  have D:∀ᶠ z:(ℝ×(ℝ×ℝ))×(ℝ×(ℝ×ℝ)) in 𝓝 ((0,(p,q)),(0,(p,q))),|z.2.1|≤1/4:=
    ((continuous_snd.fst.abs.continuousAt).eventually_lt continuousAt_const (by norm_num)).mono fun _ H=>H.le
  filter_upwards [A,B,D] with z U V W
  change ‖theta z.1.1 z.1.2.1 z.1.2.2-theta z.2.1 z.2.2.1 z.2.2.2-(0:ℝ)‖≤c* ‖z.1-z.2‖
  rw [sub_zero,Real.norm_eq_abs]
  exact (weak_joint_theta V W z.1.2 z.2.2).trans (mul_le_mul_of_nonneg_right U.le (norm_nonneg _))

#print axioms weak_joint_theta
#print axioms actual_theta_strict_zero
end AdS5CFT4.Perturbative.BES
