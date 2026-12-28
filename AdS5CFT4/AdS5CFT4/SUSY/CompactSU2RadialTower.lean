import AdS5CFT4.SUSY.CompactSU2RadialSew
import AdS5CFT4.SUSY.CompactMixedPureBridge
/-! Selected arbitrary radial charge two families at actual
finite color SU(2). The seed H=6 and genuine sewn commutator
J=[H,R] with J seed=4 R seed and [J,R]=0 give the full
tower, not an assumed radial ansatz. The second family uses
the independently derived exact one-loop flavor SUSY algebra. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false
def tower(k:ℕ):Mix 2:=(R^k) seed
def partner(k:ℕ):Mix 2:=(R^k) (V 2)
lemma tower_succ(k:ℕ):tower (k+1)=R (tower k):=by rw [tower,pow_succ'];rfl
lemma partner_succ(k:ℕ):partner (k+1)=R (partner k):=by rw [partner,pow_succ'];rfl
lemma seed_H:H 2 seed=(6:ℂ) • seed:=by
 have E:=pure_H_cubic (N:=2) (by decide)
 rw [show W 2=DerivativeFermion.W 1 2 from rfl,trace_top,map_smul,map_smul] at E
 change (3:ℂ) • H 2 seed=(6:ℂ) • ((3:ℂ) • seed) at E
 apply smul_right_injective (Mix 2) (by norm_num:(3:ℂ)≠0)
 change (3:ℂ) • H 2 seed=(3:ℂ) • ((6:ℂ) • seed)
 rwa [smul_comm (3:ℂ) (6:ℂ)]
lemma seed_S:S 2 seed=V 2:=by
 have E:=pure_S_cubic 2
 rw [show W 2=DerivativeFermion.W 1 2 from rfl,trace_top,map_smul,map_smul] at E
 exact smul_right_injective (Mix 2) (by norm_num:(3:ℂ)≠0) E
lemma J_tower(k:ℕ):J (tower k)=(4:ℂ) • R (tower k):=by
 induction k with
 | zero=>simpa [tower] using actual_J_top
 | succ k ih=>
   rw [tower_succ]
   have E:=LinearMap.congr_fun (comm_zero.mp J_R) (tower k)
   change J (R (tower k))=R (J (tower k)) at E
   rw [E,ih,map_smul]
theorem actual_radial_tower(k:ℕ):H 2 (tower k)=(6+4*(k:ℂ)) • tower k:=by
 induction k with
 | zero=>simpa [tower] using seed_H
 | succ k ih=>
   rw [tower_succ]
   have E:=LinearMap.congr_fun H_R (tower k)
   change H 2 (R (tower k))-R (H 2 (tower k))=J (tower k) at E
   rw [sub_eq_iff_eq_add.mp E,ih,J_tower,map_smul,←add_smul]
   congr 1
   push_cast
   ring
theorem actual_radial_partner_S(k:ℕ):S 2 (tower k)=partner k:=by
 induction k with
 | zero=>simpa [tower,partner] using seed_S
 | succ k ih=>
   rw [tower_succ,partner_succ]
   have E:=LinearMap.congr_fun (comm_zero.mp S_R) (tower k)
   change S 2 (R (tower k))=R (S 2 (tower k)) at E
   rw [E,ih]
theorem actual_radial_partner(k:ℕ):H 2 (partner k)=(6+4*(k:ℂ)) • partner k:=by
 rw [←actual_radial_partner_S]
 have E:=LinearMap.congr_fun (exact_S_H 2) (tower k)
 change S 2 (H 2 (tower k))=H 2 (S 2 (tower k)) at E
 rw [←E,actual_radial_tower,map_smul]
#print axioms actual_radial_tower
#print axioms actual_radial_partner
end AdS5CFT4.SUSY.CompactMixed
