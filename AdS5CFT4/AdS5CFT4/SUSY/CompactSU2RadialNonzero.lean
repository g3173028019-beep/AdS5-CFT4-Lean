import AdS5CFT4.SUSY.CompactSU2RadialTower
/-! Actual all-k nonvanishing of the radial states: evaluate
the true commuting scalar polynomial at the off-diagonal
unit matrix, keeping the full odd exterior coefficient.
Trace-free radial creation then multiplies this evaluation
by 2, while both original odd seed coefficients are nonzero. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
set_option backward.isDefEq.respectTransparency false
def evalChar(z:Color 2→ℂ)(t:Occ 2):ℂ:=∏p:Color 2,z p^(t p)
lemma eval_char_zero(z:Color 2→ℂ):evalChar z 0=1:=by simp [evalChar]
lemma eval_char_up(z:Color 2→ℂ)(p:Color 2)(t:Occ 2):evalChar z (up p t)=z p*evalChar z t:=by
 unfold evalChar
 rw [Fintype.prod_eq_mul_prod_compl p,Fintype.prod_eq_mul_prod_compl p]
 have E:(∏i∈({p}ᶜ:Finset (Color 2)),z i^((up p t) i))=
   ∏i∈({p}ᶜ:Finset (Color 2)),z i^(t i):=by
  apply Finset.prod_congr rfl;intro i hi
  have A:p≠i:=by simpa [eq_comm] using hi
  rw [up_read,if_neg A,add_zero]
 rw [E,up_read]
 simp [pow_succ]
 ring
def evalAt(z:Color 2→ℂ):Mix 2→ₗ[ℂ]F 2:=
 Finsupp.lsum ℂ (fun t=>evalChar z t • LinearMap.id)
lemma eval_single(z:Color 2→ℂ)(t:Occ 2)(a:F 2):
 evalAt z (Finsupp.single t a)=evalChar z t • a:=by rw [evalAt,Finsupp.lsum_single];rfl
lemma eval_BC(z:Color 2→ℂ)(p:Color 2)(a:Mix 2):evalAt z (BC p a)=z p • evalAt z a:=by
 have E:(evalAt z).comp (BC p)=z p • evalAt z:=by
  apply Finsupp.lhom_ext;intro t x
  change evalAt z (BC p (Finsupp.single t x))=z p • evalAt z (Finsupp.single t x)
  rw [BC_single,eval_single,eval_single,eval_char_up,smul_smul]
 exact LinearMap.congr_fun E a
def zTest(p:Color 2):ℂ:=if p.1=p.2 then 0 else 1
lemma eval_R(a:Mix 2):evalAt zTest (R a)=(2:ℂ) • evalAt zTest a:=by
 simp only [R,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,
  map_add,map_sub,map_smul,eval_BC]
 norm_num [zTest]
 module
lemma eval_seed:evalAt zTest seed=top:=by
 simp [seed,noZ,eval_single,eval_char_zero]
lemma eval_oneZ(i j:Fin 2)(a:F 2):evalAt zTest (oneZ i j a)=zTest (i,j) • a:=by
 rw [←BC_noZ,eval_BC]
 simp [noZ,eval_single,eval_char_zero]
lemma eval_V:evalAt zTest (V 2)=(X 2^2) 1 0+(X 2^2) 0 1:=by
 simp only [V,map_sum,map_add,eval_oneZ,Fin.sum_univ_two]
 norm_num [zTest]
lemma eval_V_nonzero:evalAt zTest (V 2)≠0:=by
 intro E
 rw [eval_V] at E
 have H:=congrArg (DerivativeFermion.A (mode (1,0))) E
 rw [map_add,map_zero,A_square,A_square] at H
 norm_num at H
 have J:=congrArg (DerivativeFermion.A (mode (0,0))) H
 rw [map_zero,map_sub,A_X,A_X] at J
 norm_num at J
lemma eval_tower(k:ℕ):evalAt zTest (tower k)=(2:ℂ)^k • top:=by
 induction k with
 | zero=>simpa [tower] using eval_seed
 | succ k ih=>rw [tower_succ,eval_R,ih,smul_smul,pow_succ']
lemma eval_partner(k:ℕ):evalAt zTest (partner k)=(2:ℂ)^k • evalAt zTest (V 2):=by
 induction k with
 | zero=>simp [partner]
 | succ k ih=>rw [partner_succ,eval_R,ih,smul_smul,pow_succ']
theorem radial_tower_nonzero(k:ℕ):tower k≠0:=by
 intro E
 have H:=eval_tower k
 rw [E,map_zero] at H
 exact smul_ne_zero (pow_ne_zero k (by norm_num : (2:ℂ)≠0)) top_nonzero H.symm
theorem radial_partner_nonzero(k:ℕ):partner k≠0:=by
 intro E
 have H:=eval_partner k
 rw [E,map_zero] at H
 exact smul_ne_zero (pow_ne_zero k (by norm_num : (2:ℂ)≠0)) eval_V_nonzero H.symm
#print axioms radial_tower_nonzero
#print axioms radial_partner_nonzero
end AdS5CFT4.SUSY.CompactMixed
