import AdS5CFT4.SUSY.TwistSpatialHolonomy
/-! At the smooth Poincaré-AdS quotient, the explicit R-spin
monodromy is applied to actual AdS Killing waves. The x³-dependent
conformal branch is excluded by the spatial-circle identification,
and the surviving SU(3) singlet has exactly two complex spinors.
We work in each eigen-sector of the actual complete R basis. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.SpatialTwist
open IIBSpin
def circ:Fin 4:=3
def gphi:M:=gLower circ.castSucc
lemma gphi_sq:gphi*gphi=1:=by
 have E:=ga_cliff circ.castSucc circ.castSucc
 rw [if_pos rfl,if_neg (show circ.castSucc≠0 by decide),two_smul] at E
 have Q:gphi=ga circ.castSucc:=by simp [gphi,gLower,η,circ]
 rw [Q]
 ext i j
 have H:=congrArg (fun A:M=>A i j) E
 simp [Matrix.add_apply] at H
 linear_combination H/2
lemma shift_base(a:V4)(P:ℝ):
 seedWave a (P • eaxis circ) 1=a+P • (gphi *ᵥ pPlus a):=by
 have H:=bx_shift (0:Boundary) circ (pPlus a) P
 have Z:bx (0:Boundary) (pPlus a)=0:=by simp [bx]
 rw [zero_add,Z,zero_add] at H
 unfold seedWave wave
 rw [H]
 simp only [Real.one_rpow,one_smul]
 rw [←add_assoc,pSum,gphi]
lemma plus_add(a b:V4):pPlus (a+b)=pPlus a+pPlus b:=by
 unfold pPlus;rw [Matrix.mulVec_add];module
lemma plus_csmul(c:ℂ)(a:V4):pPlus (c • a)=c • pPlus a:=by
 unfold pPlus
 rw [Matrix.mulVec_smul,←smul_add]
 exact smul_comm (1/2:ℝ) c _
lemma plus_rsmul(c:ℝ)(a:V4):pPlus (c • a)=c • pPlus a:=by
 unfold pPlus
 rw [Matrix.mulVec_smul,←smul_add]
 exact smul_comm _ _ _
lemma plus_minus(a:V4)(H:rGamma *ᵥ a= -a):pPlus a=0:=by simp [pPlus,H]
lemma plus_neg(a:V4):pPlus (-a)= -pPlus a:=by
 rw [←neg_one_smul ℂ a,plus_csmul,neg_one_smul]
lemma phi_flip(a:V4):rGamma *ᵥ (gphi *ᵥ pPlus a)= -(gphi *ᵥ pPlus a):=
 flip_action circ (pPlus a) (pPlus_eig a)
lemma plus_zero_iff(a:V4):pPlus a=0 ↔ rGamma *ᵥ a= -a:=by
 constructor
 · intro H
   unfold pPlus at H
   have E: a+rGamma *ᵥ a=0:=(smul_eq_zero.mp H).resolve_left (by norm_num)
   exact eq_neg_of_add_eq_zero_right E
 · exact plus_minus a
def AP(c:ℂ)(P:ℝ)(a:V4):Prop:=
 ∀x:Boundary,∀z:ℝ,0<z→ c • seedWave a (x+P • eaxis circ) z= -seedWave a x z
theorem AP_exact(c:ℂ){P:ℝ}(hP:0<P)(a:V4):
 AP c P a ↔ pPlus a=0 ∧ (c= -1 ∨ a=0):=by
 constructor
 · intro H
   have E:=H 0 1 one_pos
   rw [zero_add,shift_base,seedWave,full_initial] at E
   have F:=congrArg pPlus E
   rw [plus_csmul,plus_add,plus_rsmul,plus_minus _ (phi_flip a),smul_zero,add_zero,plus_neg] at F
   have S:(c+1) • pPlus a=0:=by rw [add_smul,F,one_smul,neg_add_cancel]
   by_cases C:c= -1
   · rw [C,neg_one_smul,neg_add] at E
     have V:P • (gphi *ᵥ pPlus a)=0:=by
      have Z:-(P • (gphi *ᵥ pPlus a))=0:=add_left_cancel (show -a+ -(P • (gphi *ᵥ pPlus a))= -a+0 by simpa only [add_zero] using E)
      exact neg_eq_zero.mp Z
     have U:gphi *ᵥ pPlus a=0:=(smul_eq_zero.mp V).resolve_left hP.ne'
     have W:=congrArg (fun v:V4=>gphi *ᵥ v) U
     rw [Matrix.mulVec_mulVec,gphi_sq,Matrix.one_mulVec,Matrix.mulVec_zero] at W
     exact ⟨W,Or.inl C⟩
   · have K:c+1≠0:=fun Z=>C (eq_neg_of_add_eq_zero_left Z)
     have A:pPlus a=0:=(smul_eq_zero.mp S).resolve_left K
     rw [A,Matrix.mulVec_zero,smul_zero,add_zero] at E
     have V:(c+1) • a=0:=by rw [add_smul,E,one_smul,neg_add_cancel]
     exact ⟨A,Or.inr ((smul_eq_zero.mp V).resolve_left K)⟩
 · rintro ⟨A,C|Z⟩ x z hz
   · rw [C,neg_one_smul]
     simp [seedWave,wave,A,bx]
   · subst a
     simp [seedWave,wave,pPlus,pMinus,bx]
def minusSeed(u:Fin 2→ℂ):V4:=Sum.elim u (fun i=> -Complex.I*u i)
lemma minusSeed_eig(u:Fin 2→ℂ):rGamma *ᵥ minusSeed u= -minusSeed u:=by
 ext i;rcases i with i|i <;>fin_cases i <;>
 norm_num [rGamma,rid,ga,scaleA,SchurKK.Γ,SchurKK.fourth,minusSeed,
  Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,←mul_assoc,Complex.I_mul_I]
theorem minusSeed_complete(a:V4):pPlus a=0 ↔ ∃u:Fin 2→ℂ,a=minusSeed u:=by
 rw [plus_zero_iff]
 constructor
 · intro H
   refine ⟨fun i=>a (Sum.inl i),?_⟩
   ext i;rcases i with i|i
   · rfl
   · have E:=congrFun H (Sum.inr i)
     simp [rGamma,rid,ga,scaleA,SchurKK.Γ,SchurKK.fourth,Matrix.mulVec,dotProduct,
       Fintype.sum_sum_type,Matrix.one_apply] at E
     simp [minusSeed]
     linear_combination E
 · rintro ⟨u,rfl⟩
   exact minusSeed_eig u
theorem preserved_set{P:ℝ}(hP:0<P)(seed:Bool→Bool→V4):
 (∀s t,AP (phase s t) P (seed s t)) ↔
 ∃u:Fin 2→ℂ,∀s t,seed s t=if s=true ∧ t=true then minusSeed u else 0:=by
 constructor
 · intro H
   obtain ⟨u,U⟩:∃u,seed true true=minusSeed u:=
      (minusSeed_complete _).mp ((AP_exact _ hP _).mp (H true true)).1
   refine ⟨u,?_⟩
   intro s t
   by_cases E:s=true ∧ t=true
   · obtain ⟨rfl,rfl⟩:=E;simpa using U
   · rw [if_neg E]
     have C:=((AP_exact _ hP _).mp (H s t)).2
     rw [phase,if_neg E] at C
     exact C.resolve_left m_nonminus
 · rintro ⟨u,H⟩ s t
   rw [AP_exact _ hP,H]
   by_cases E:s=true ∧ t=true
   · rw [if_pos E,phase,if_pos E]
     exact ⟨(plus_zero_iff _).mpr (minusSeed_eig u),Or.inl rfl⟩
   · rw [if_neg E];simp [pPlus]
theorem real_surviving_dim:Module.finrank ℝ (Fin 2→ℂ)=4:=by
 rw [Module.finrank_pi_fintype]
 norm_num [Complex.finrank_real_complex]
#print axioms AP_exact
#print axioms minusSeed_complete
#print axioms preserved_set
#print axioms real_surviving_dim
end AdS5CFT4.SUSY.SpatialTwist
