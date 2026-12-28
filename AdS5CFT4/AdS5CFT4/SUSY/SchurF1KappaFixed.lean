import AdS5CFT4.SUSY.SchurF1KappaVolume
/-! The local straight F1 κ projector has exactly 16 real fixed
components. Explicit conjugacy to the actual Majorana real structure,
rather than a trace-rank argument for a complex-linear operator
(which Q is not). This is a local tangent-space result. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.IIBSpin

def f1Plus(v:V16):V16:=(1/2:ℂ) • (v+f1J *ᵥ v)
def f1Minus(v:V16):V16:=(1/2:ℂ) • (v-f1J *ᵥ v)
lemma f1_pm(v:V16):f1Plus v+f1Minus v=v:=by
 unfold f1Plus f1Minus;module
lemma f1_plus_eigen(v:V16):f1J *ᵥ f1Plus v=f1Plus v:=by
 unfold f1Plus
 rw [Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_mulVec,
     f1J_square,Matrix.one_mulVec,add_comm]
lemma f1_minus_eigen(v:V16):f1J *ᵥ f1Minus v= -f1Minus v:=by
 unfold f1Minus
 rw [Matrix.mulVec_smul,Matrix.mulVec_sub,Matrix.mulVec_mulVec,
     f1J_square,Matrix.one_mulVec]
 module
lemma f1Plus_conj(v:V16):majorana16 (f1Plus v)=f1Plus (majorana16 v):=by
 unfold f1Plus
 rw [majorana16_smul,majorana16_add,f1J_real]
 simp
lemma f1Minus_conj(v:V16):majorana16 (f1Minus v)=f1Minus (majorana16 v):=by
 unfold f1Minus
 rw [majorana16_smul,majorana16_sub,f1J_real]
 simp

def f1U(v:V16):V16:=f1Plus v+Complex.I • f1Minus v
def f1V(v:V16):V16:=f1Plus v-Complex.I • f1Minus v
lemma f1_plus_U(v:V16):f1Plus (f1U v)=f1Plus v:=by
 unfold f1U
 change (1/2:ℂ) • (f1Plus v+Complex.I • f1Minus v+
   f1J *ᵥ (f1Plus v+Complex.I • f1Minus v))=f1Plus v
 rw [Matrix.mulVec_add,Matrix.mulVec_smul,f1_plus_eigen,f1_minus_eigen]
 module
lemma f1_minus_U(v:V16):f1Minus (f1U v)=Complex.I • f1Minus v:=by
 unfold f1U
 change (1/2:ℂ) • (f1Plus v+Complex.I • f1Minus v-
   f1J *ᵥ (f1Plus v+Complex.I • f1Minus v))=Complex.I • f1Minus v
 rw [Matrix.mulVec_add,Matrix.mulVec_smul,f1_plus_eigen,f1_minus_eigen]
 module
lemma f1_plus_V(v:V16):f1Plus (f1V v)=f1Plus v:=by
 unfold f1V
 change (1/2:ℂ) • (f1Plus v-Complex.I • f1Minus v+
   f1J *ᵥ (f1Plus v-Complex.I • f1Minus v))=f1Plus v
 rw [Matrix.mulVec_sub,Matrix.mulVec_smul,f1_plus_eigen,f1_minus_eigen]
 module
lemma f1_minus_V(v:V16):f1Minus (f1V v)= -(Complex.I • f1Minus v):=by
 unfold f1V
 change (1/2:ℂ) • (f1Plus v-Complex.I • f1Minus v-
   f1J *ᵥ (f1Plus v-Complex.I • f1Minus v))= -(Complex.I • f1Minus v)
 rw [Matrix.mulVec_sub,Matrix.mulVec_smul,f1_plus_eigen,f1_minus_eigen]
 module
lemma f1VU(v:V16):f1V (f1U v)=v:=by
 rw [f1V,f1_plus_U,f1_minus_U,smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add,f1_pm]
lemma f1UV(v:V16):f1U (f1V v)=v:=by
 rw [f1U,f1_plus_V,f1_minus_V,smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg,f1_pm]
theorem F1_majorana_intertwine(v:V16):f1Q (f1U v)=f1U (majorana16 v):=by
 unfold f1Q f1U
 rw [majorana16_add,majorana16_smul,f1Plus_conj,f1Minus_conj,
      Matrix.mulVec_add,Matrix.mulVec_smul,f1_plus_eigen,f1_minus_eigen]
 have H:star Complex.I= -Complex.I:=by simp
 rw [H,smul_neg,neg_smul,neg_neg]

def F1fixedEquiv:MWfixed≃ₗ[ℝ]f1Fixed where
 toFun v:=⟨f1U v.val,by
  change f1Q (f1U v.val)=f1U v.val
  rw [F1_majorana_intertwine,MWfixed_condition]⟩
 invFun v:=⟨f1V v.val,by
  change majorana16 (f1V v.val)=f1V v.val
  have H:f1Q v.val=v.val:=v.property
  have E:=F1_majorana_intertwine (f1V v.val)
  rw [f1UV,H] at E
  rw [←f1VU (majorana16 (f1V v.val)),←E]⟩
 left_inv:=by intro v;apply Subtype.ext;exact f1VU v.val
 right_inv:=by intro v;apply Subtype.ext;exact f1UV v.val
 map_add':=by
  intro u v;apply Subtype.ext
  change f1U (u.val+v.val)=f1U u.val+f1U v.val
  unfold f1U f1Plus f1Minus
  rw [Matrix.mulVec_add];module
 map_smul':=by
  intro r v;apply Subtype.ext
  change f1U (r • v.val)=r • f1U v.val
  unfold f1U f1Plus f1Minus
  rw [Matrix.mulVec_smul];module

theorem F1_fixed_dim:Module.finrank ℝ f1Fixed=16:=by
 rw [←LinearEquiv.finrank_eq F1fixedEquiv,MWfixed_real_dim]
#print axioms F1_majorana_intertwine
#print axioms F1_fixed_dim
end AdS5CFT4.SUSY.IIBSpin
