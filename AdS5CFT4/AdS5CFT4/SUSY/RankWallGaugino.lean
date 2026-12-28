import AdS5CFT4.SUSY.RankWallClifford
import AdS5CFT4.SUSY.RankWallFields
/-! Actual finite-color gaugino variation of the noncommuting
D3-D5 Nahm pole. Normal derivatives and commutators are both
present. A single diagonal color component is nonzero at every
positive z for every irreducible block dimension k+2, so the
Poincare four-gamma condition is necessary, not just sufficient.
-/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin.RankWall
open RankWallFields AdS5CFT4.Localization.RankJumpNahm

def rankP(k:ℕ)(z:ℝ)(a b:Fin k)(v:V32):V32:=
 ∑ i:Fin 3,(
  (fieldD k i z a b) • (prefΓ i *ᵥ v)+
  (((-Complex.I) • AdS5CFT4.Localization.RankJumpNahm.comm (field k (next i) z) (field k (next2 i) z)) a b) • (cyclicPair i *ᵥ v))
lemma color_pair_neg(k:ℕ)(z:ℝ)(i:Fin 3)(a b:Fin k):
 (((-Complex.I) • AdS5CFT4.Localization.RankJumpNahm.comm (field k (next i) z) (field k (next2 i) z)) a b)= -(fieldD k i z a b):=by
 simp [fieldD,neg_smul]
theorem rankP_factor(k:ℕ)(z:ℝ)(a b:Fin k)(v:V32):
 rankP k z a b v=∑i:Fin 3,(fieldD k i z a b) • (prefΓ i *ᵥ ((1+wallH) *ᵥ v)):=by
 unfold rankP
 apply Finset.sum_congr rfl
 intro i _
 rw [color_pair_neg,neg_smul,←sub_eq_add_neg,←smul_sub,←Matrix.sub_mulVec,
   variation_factor,←Matrix.mulVec_mulVec]
lemma rankP_add(k:ℕ)(z:ℝ)(a b:Fin k)(v w:V32):
 rankP k z a b (v+w)=rankP k z a b v+rankP k z a b w:=by
 simp only [rankP_factor,Matrix.mulVec_add,smul_add,Finset.sum_add_distrib]
lemma pref_inj(i:Fin 3):Function.Injective (fun v:V32=>prefΓ i *ᵥ v):=by
 intro v w E
 have Q:=congrArg (fun x:V32=>prefΓ i *ᵥ x) E
 rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,pref_square,Matrix.neg_mulVec,Matrix.one_mulVec,
   Matrix.neg_mulVec,Matrix.one_mulVec,neg_inj] at Q

theorem actual_P_iff(k:ℕ){z:ℝ}(hz:z≠0)(v:V32):
 (∀a b:Fin (k+2),rankP (k+2) z a b v=0)↔wallH *ᵥ v= -v:=by
 constructor
 · intro H
   have E:=H 0 0
   rw [rankP_factor,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one] at E
   change fieldD (k+2) 0 z 0 0 • (prefΓ 0 *ᵥ ((1+wallH) *ᵥ v))+
     (fieldD (k+2) 1 z 0 0 • (prefΓ 1 *ᵥ ((1+wallH) *ᵥ v))+
       fieldD (k+2) 2 z 0 0 • (prefΓ 2 *ᵥ ((1+wallH) *ᵥ v)))=0 at E
   obtain ⟨Z0,Z1,Z2⟩:=derivative00 k hz
   rw [Z0,Z1,zero_smul,zero_smul,zero_add,zero_add] at E
   have Q:prefΓ 2 *ᵥ ((1+wallH) *ᵥ v)=0:=(smul_eq_zero.mp E).resolve_left Z2
   have J:=pref_inj 2 (show prefΓ 2 *ᵥ ((1+wallH) *ᵥ v)=prefΓ 2 *ᵥ 0 by rw [Q,Matrix.mulVec_zero])
   rw [Matrix.add_mulVec,Matrix.one_mulVec] at J
   exact eq_neg_of_add_eq_zero_right J
 · intro E a b
   rw [rankP_factor,Matrix.add_mulVec,Matrix.one_mulVec,E,add_neg_cancel]
   simp

def wallSlash(t x y z:ℝ):M32:=(-(t:ℂ)) • GA 0+(x:ℂ) • GA 1+
 (y:ℂ) • GA 2+(z:ℂ) • N
def scalarTerm(k:ℕ)(z:ℝ)(a b:Fin k)(v:V32):V32:=
 ∑i:Fin 3,field k i z a b • (scalarΓ i *ᵥ v)
def rankS(k:ℕ)(t x y z:ℝ)(a b:Fin k)(v:V32):V32:=
 rankP k z a b (wallSlash t x y z *ᵥ v)-(2:ℂ) • scalarTerm k z a b v

lemma parallel_minus(j:Fin 5)(h:j≠3)(hr:j≠4)(v:V32)(H:wallH *ᵥ v= -v):
 wallH *ᵥ (GA j *ᵥ v)= -(GA j *ᵥ v):=by
 rw [Matrix.mulVec_mulVec,Hparallel_comm j h hr,←Matrix.mulVec_mulVec,H,Matrix.mulVec_neg]
lemma normal_plus(v:V32)(H:wallH *ᵥ v= -v):wallH *ᵥ (N *ᵥ v)=N *ᵥ v:=by
 rw [Matrix.mulVec_mulVec,Hnormal_anti,Matrix.neg_mulVec,←Matrix.mulVec_mulVec,H,Matrix.mulVec_neg,neg_neg]
lemma slash_project(t x y z:ℝ)(v:V32)(H:wallH *ᵥ v= -v):
 (1+wallH) *ᵥ (wallSlash t x y z *ᵥ v)=(2*(z:ℂ)) • (N *ᵥ v):=by
 rw [Matrix.add_mulVec,Matrix.one_mulVec,wallSlash]
 simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,
   parallel_minus 0 (by decide) (by decide) v H,parallel_minus 1 (by decide) (by decide) v H,
   parallel_minus 2 (by decide) (by decide) v H,normal_plus v H]
 module
theorem actual_S_suffices(k:ℕ)(t x y z:ℝ)(hz:z≠0)(a b:Fin k)(v:V32)(H:wallH *ᵥ v= -v):
 rankS k t x y z a b v=0:=by
 rw [rankS,rankP_factor,slash_project t x y z v H,scalarTerm,Finset.smul_sum]
 have E(i:Fin 3):(z:ℂ)*fieldD k i z a b= -(field k i z a b):=by
  simpa [Matrix.smul_apply,smul_eq_mul] using congrArg (fun M:AdS5CFT4.Localization.RankJumpNahm.M k=>M a b) (homogeneity k i hz)
 have Q(i:Fin 3):(fieldD k i z a b) • (prefΓ i *ᵥ ((2*(z:ℂ)) • (N *ᵥ v)))=
   (2:ℂ) • (field k i z a b • (scalarΓ i *ᵥ v)):=by
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,prefGamma_normal,Matrix.neg_mulVec,
   ]
  simp only [smul_neg,smul_smul,←neg_smul]
  congr 1
  calc
   _= -(2*((z:ℂ)*fieldD k i z a b)):=by ring
   _= _:=by rw [E];ring
 simp_rw [Q]
 exact sub_self _
lemma s_shift(k:ℕ)(z:ℝ)(a b:Fin k)(v:V32):
 rankS k 0 0 1 z a b v=rankS k 0 0 0 z a b v+rankP k z a b (GA 2 *ᵥ v):=by
 unfold rankS wallSlash
 simp only [Complex.ofReal_zero,Complex.ofReal_one,neg_zero,zero_smul,one_smul,zero_add,
  Matrix.add_mulVec,rankP_add]
 abel
lemma parallel_inj:Function.Injective (fun v:V32=>GA 2 *ᵥ v):=by
 intro u v E
 have Q:=congrArg (fun w:V32=>GA 2 *ᵥ w) E
 change W 4 *ᵥ (W 4 *ᵥ u)=W 4 *ᵥ (W 4 *ᵥ v) at Q
 rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,w_sq,Matrix.one_mulVec,Matrix.one_mulVec] at Q

theorem actual_PS_iff(k:ℕ)(z:ℝ)(hz:0<z)(u v:V32):
 (∀t x y:ℝ,∀a b:Fin (k+2),rankP (k+2) z a b u+rankS (k+2) t x y z a b v=0)↔
 wallH *ᵥ u= -u ∧ wallH *ᵥ v= -v:=by
 constructor
 · intro H
   have P:∀a b:Fin (k+2),rankP (k+2) z a b (GA 2 *ᵥ v)=0:=by
    intro a b
    have E:=H 0 0 1 a b
    rw [s_shift,←add_assoc,H 0 0 0 a b,zero_add] at E
    exact E
   have V:= (actual_P_iff k hz.ne' _).mp P
   rw [Matrix.mulVec_mulVec,Hparallel_comm 2 (by decide) (by decide),←Matrix.mulVec_mulVec,
    ←Matrix.mulVec_neg] at V
   have Vh:=parallel_inj V
   refine ⟨(actual_P_iff k hz.ne' u).mp ?_,Vh⟩
   intro a b
   have E:=H 0 0 0 a b
   rwa [actual_S_suffices (k+2) 0 0 0 z hz.ne' a b v Vh,add_zero] at E
 · rintro ⟨U,V⟩ t x y a b
   rw [(actual_P_iff k hz.ne' u).mpr U a b,actual_S_suffices (k+2) t x y z hz.ne' a b v V,zero_add]
#print axioms rankP_factor
#print axioms actual_P_iff
#print axioms actual_PS_iff
end AdS5CFT4.SUSY.IIBSpin.RankWall
