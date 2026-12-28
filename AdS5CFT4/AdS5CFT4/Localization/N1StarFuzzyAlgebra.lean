import AdS5CFT4.Localization.RankJumpNahm
/-! # Actual fuzzy adjoint operators
Spin-(k-1)/2 matrix generators have exact commutation relations.
The physical quadratic gauge fluctuation operator is the sum of
nested adjoint actions of the three Hermitian generators, times m².
Its Casimir form in raising/lowering coordinates is verified below,
along with commutation and the full finite ladder recursion.
-/
noncomputable section
open Matrix
namespace AdS5CFT4.Localization.N1StarFuzzyAlgebra
open RankJumpNahm
abbrev Mat(k:ℕ):=RankJumpNahm.M k
def ad{k:ℕ}(A:Mat k):Mat k→ₗ[ℂ] Mat k where
  toFun B:=RankJumpNahm.comm A B
  map_add' B C:=by unfold RankJumpNahm.comm;noncomm_ring
  map_smul' c B:=by simp [RankJumpNahm.comm,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
theorem ad_add{k:ℕ}(A B C:Mat k):ad (A+B) C=ad A C+ad B C:=by
  change RankJumpNahm.comm (A+B) C=RankJumpNahm.comm A C+RankJumpNahm.comm B C
  unfold RankJumpNahm.comm;noncomm_ring
theorem ad_sub{k:ℕ}(A B C:Mat k):ad (A-B) C=ad A C-ad B C:=by
  change RankJumpNahm.comm (A-B) C=RankJumpNahm.comm A C-ad B C
  change RankJumpNahm.comm (A-B) C=RankJumpNahm.comm A C-RankJumpNahm.comm B C
  unfold RankJumpNahm.comm;noncomm_ring
theorem ad_smul{k:ℕ}(s:ℂ)(A B:Mat k):ad (s • A) B=s • ad A B:=by
  change RankJumpNahm.comm (s • A) B=s • RankJumpNahm.comm A B
  simp [RankJumpNahm.comm,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
theorem ad_Jacobi{k:ℕ}(A B C:Mat k):
    ad A (ad B C)-ad B (ad A C)=ad (RankJumpNahm.comm A B) C:=by
  change RankJumpNahm.comm A (RankJumpNahm.comm B C)-RankJumpNahm.comm B (RankJumpNahm.comm A C)=_
  change RankJumpNahm.comm A (RankJumpNahm.comm B C)-RankJumpNahm.comm B (RankJumpNahm.comm A C)=
    RankJumpNahm.comm (RankJumpNahm.comm A B) C
  unfold RankJumpNahm.comm;noncomm_ring
def up{k:ℕ}:Mat k→ₗ[ℂ]Mat k:=ad (E k)
def down{k:ℕ}:Mat k→ₗ[ℂ]Mat k:=ad (RankJumpNahm.F k)
def weight{k:ℕ}:Mat k→ₗ[ℂ]Mat k:=ad (Z k)
theorem weight_up{k:ℕ}(A:Mat k):weight (up A)=up (weight A)+up A:=by
  have H:=ad_Jacobi (Z k) (E k) A
  rw [ZE] at H
  exact (sub_eq_iff_eq_add.mp H).trans (add_comm _ _)
theorem weight_down{k:ℕ}(A:Mat k):weight (down A)=down (weight A)-down A:=by
  have H:=ad_Jacobi (Z k) (RankJumpNahm.F k) A
  rw [ZF,show -(RankJumpNahm.F k)=(-1:ℂ)•RankJumpNahm.F k by simp,ad_smul,neg_one_smul] at H
  change weight (down A)-down (weight A)= -down A at H
  exact sub_eq_iff_eq_add.mp H |>.trans (by abel)
theorem up_down{k:ℕ}(A:Mat k):up (down A)=down (up A)+(2:ℂ) • weight A:=by
  have H:=ad_Jacobi (E k) (RankJumpNahm.F k) A
  rw [EF,ad_smul] at H
  exact (sub_eq_iff_eq_add.mp H).trans (add_comm _ _)

def lap{k:ℕ}:Mat k→ₗ[ℂ]Mat k:=
  weight.comp weight+down.comp up+weight
def physicalLap{k:ℕ}(A:Mat k):Mat k:=ad (X k) (ad (X k) A)+ad (Y k) (ad (Y k) A)+ad (Z k) (ad (Z k) A)
theorem ad_X{k:ℕ}(A:Mat k):ad (X k) A=(1/2:ℂ) • (up A+down A):=by
  rw [X,ad_smul,ad_add];rfl
theorem ad_Y{k:ℕ}(A:Mat k):ad (Y k) A=((-Complex.I)/2) • (up A-down A):=by
  rw [Y,ad_smul,ad_sub];rfl
theorem actual_laplacian{k:ℕ}(A:Mat k):physicalLap A=lap A:=by
  have E:((-Complex.I)/2)*((-Complex.I)/2)=(-1:ℂ)/4:=by
    calc _=Complex.I*Complex.I/4:=by ring
         _=_:=by rw [Complex.I_mul_I]
  simp only [physicalLap,ad_X,ad_Y,map_smul,map_add,map_sub,smul_add,smul_sub,smul_smul,E]
  change _+_+weight (weight A)=lap A
  rw [up_down]
  simp only [lap,LinearMap.add_apply,LinearMap.comp_apply,smul_add,smul_sub]
  module

theorem lap_down{k:ℕ}(A:Mat k):lap (down A)=down (lap A):=by
  simp only [lap,LinearMap.add_apply,LinearMap.comp_apply]
  rw [weight_down A,map_sub,weight_down (weight A),weight_down A,up_down A]
  simp only [map_add,map_sub,map_smul]
  module

theorem highest_weight{k:ℕ}(l:ℕ):weight ((E k)^l)=(l:ℂ) • (E k)^l:=by
  induction l with
  | zero => simp [weight,ad,RankJumpNahm.comm]
  | succ l ih =>
    rw [pow_succ]
    change RankJumpNahm.comm (Z k) ((E k)^l*E k)=(↑(l+1):ℂ) • ((E k)^l*E k)
    have L:RankJumpNahm.comm (Z k) ((E k)^l*E k)=
      RankJumpNahm.comm (Z k) ((E k)^l)*E k+(E k)^l*RankJumpNahm.comm (Z k) (E k):=by
      unfold RankJumpNahm.comm;noncomm_ring
    rw [L,show RankJumpNahm.comm (Z k) ((E k)^l)=(l:ℂ) • (E k)^l from ih,ZE,
      Matrix.smul_mul,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
theorem highest_up{k:ℕ}(l:ℕ):up ((E k)^l)=0:=by
  change RankJumpNahm.comm (E k) ((E k)^l)=0
  unfold RankJumpNahm.comm
  rw [(Commute.refl (E k)).pow_right l |>.eq,sub_self]
def ladder(k l:ℕ):ℕ→Mat k
  | 0 =>E k^l
  | r+1 =>down (ladder k l r)
theorem ladder_weight{k:ℕ}(l r:ℕ):weight (ladder k l r)=((l:ℂ)-r) • ladder k l r:=by
  induction r with
  | zero => simpa [ladder] using (highest_weight (k:=k) l)
  | succ r ih =>
    rw [ladder,weight_down,ih,map_smul,Nat.cast_succ]
    module
theorem ladder_lap{k:ℕ}(l r:ℕ):lap (ladder k l r)=((l:ℂ)*(l+1)) • ladder k l r:=by
  induction r with
  | zero =>
    simp only [ladder,lap,LinearMap.add_apply,LinearMap.comp_apply,highest_weight,highest_up,map_smul,map_zero,
      smul_smul,add_zero,←add_smul]
    congr 1;ring
  | succ r ih => rw [ladder,lap_down,ih,map_smul]
theorem ladder_raise{k:ℕ}(l r:ℕ):
    up (ladder k l (r+1))=((r+1:ℂ)*(2*l-r)) • ladder k l r:=by
  induction r with
  | zero =>
    change up (down (E k^l))=((0+1:ℂ)*(2*l-0)) • E k^l
    rw [up_down,highest_up,map_zero,zero_add,highest_weight,smul_smul]
    push_cast
    simp
  | succ r ih =>
    change up (down (ladder k l (r+1)))=_
    rw [up_down,ih,map_smul,ladder_weight,smul_smul,show down (ladder k l r)=ladder k l (r+1) from rfl,←add_smul]
    congr 1;push_cast;ring

#print axioms actual_laplacian
#print axioms ladder_lap
#print axioms ladder_raise
end AdS5CFT4.Localization.N1StarFuzzyAlgebra
