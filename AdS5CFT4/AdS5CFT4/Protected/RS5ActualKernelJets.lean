import AdS5CFT4.Protected.RS5KernelJet
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Actual derivatives of the bulk-to-boundary vector-spinor in the
five Poincare half-space coordinates: radial z and four Euclidean
boundary directions. This supplies literal jets to the original
covariant Rarita–Schwinger operator. -/
noncomputable section
namespace AdS5CFT4.Protected.RS5
open AdS5CFT4.SUSY.SchurKK Matrix Finset
open scoped BigOperators
abbrev R5:=I→ℝ
def CX(Y:R5):I→ℂ:=fun a=>Y a
def q(Y:R5):ℝ:=∑a:I,Y a^2
def shift(Y:R5)(b:I)(t:ℝ):R5:=fun a=>Y a+δ b a*t
lemma shift_zero(Y:R5)(b:I):shift Y b 0=Y:=by ext a;simp [shift]
lemma q_real(Y:R5):Q (CX Y)=(q Y:ℂ):=by unfold Q q CX;norm_cast
lemma q_positive(Y:R5)(hz:0<Y 0):0<q Y:=by
  unfold q
  exact sum_pos' (fun i hi=>sq_nonneg _) ⟨0,mem_univ _,sq_pos_of_pos hz⟩
lemma q_nonzero(Y:R5)(hz:0<Y 0):Q (CX Y)≠0:=by rw [q_real];exact_mod_cast (q_positive Y hz).ne'
lemma coord_deriv(Y:R5)(b a:I):HasDerivAt (fun t=>shift Y b t a) (δ b a) 0:=by
  simpa [shift] using (((hasDerivAt_id' (0:ℝ)).const_mul (δ b a)).const_add (Y a))
lemma coord_C_deriv(Y:R5)(b a:I):HasDerivAt (fun t=>CX (shift Y b t) a) (de b a) 0:=by
  have H:((δ b a:ℝ):ℂ)=de b a:=by unfold δ de;split_ifs <;>norm_num
  rw [←H];exact (coord_deriv Y b a).ofReal_comp
lemma q_jet(Y:R5)(b:I):HasDerivAt (fun t=>q (shift Y b t)) (2*Y b) 0:=by
  unfold q
  have H:HasDerivAt (fun t=>∑a:I,shift Y b t a^2) (∑a:I,2*Y a*δ b a) 0:=by
    apply HasDerivAt.fun_sum;intro a ha
    convert (coord_deriv Y b a).pow 2 using 1 <;>simp [shift_zero,shift] <;>ring
  convert H using 1
  rw [sum_eq_single b]
  · simp [δ]
  · intro a ha h;simp [δ,Ne.symm h]
  · simp
lemma Q_jet(Y:R5)(b:I):HasDerivAt (fun t=>Q (CX (shift Y b t))) (2*(Y b:ℂ)) 0:=by
  have H:=(q_jet Y b).ofReal_comp
  push_cast at H
  simpa only [q_real] using H
lemma dot_jet(Y:R5)(b:I)(w:VS)(j:Spin):
    HasDerivAt (fun t=>dotSource (CX (shift Y b t)) w j) (w b j) 0:=by
  have H:HasDerivAt (fun t=>∑a:I,CX (shift Y b t) a*w a j) (∑a:I,de b a*w a j) 0:=by
    apply HasDerivAt.fun_sum;intro a ha;exact (coord_C_deriv Y b a).mul_const _
  have E:(∑a:I,de b a*w a j)=w b j:=congrFun (de_sum_left b w) j
  simpa only [dotSource,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,E] using H
lemma slash_entry_jet(Y:R5)(b:I)(i j:Spin):HasDerivAt (fun t=>S (CX (shift Y b t)) i j) (Γ b i j) 0:=by
  have H:HasDerivAt (fun t=>∑a:I,CX (shift Y b t) a*Γ a i j) (∑a:I,de b a*Γ a i j) 0:=by
    apply HasDerivAt.fun_sum;intro a ha;exact (coord_C_deriv Y b a).mul_const _
  have E:(∑a:I,de b a*Γ a i j)=Γ b i j:=by
    rw [sum_eq_single b]
    · simp [de]
    · intro a ha h;simp [de,Ne.symm h]
    · simp
  simpa only [S,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,E] using H
lemma inverse_entry_jet(Y:R5)(hz:0<Y 0)(w:VS)(b a:I)(j:Spin):
    HasDerivAt (fun t=>invVector (CX (shift Y b t)) w a j) (dF (CX Y) w b a j) 0:=by
  have hQ:Q (CX (shift Y b 0))≠0:=by rw [shift_zero];exact q_nonzero Y hz
  have H:=(((coord_C_deriv Y b a).const_mul 2).div (Q_jet Y b) hQ).mul (dot_jet Y b w j)
  have J:HasDerivAt (fun t=>w a j-(2*CX (shift Y b t) a/Q (CX (shift Y b t)))*dotSource (CX (shift Y b t)) w j) _ 0:=
    (hasDerivAt_const 0 (w a j)).sub H
  convert J using 1
  · funext t;rfl
  · simp only [dF,Pi.div_apply,Pi.mul_apply,shift_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul,CX,zero_sub]
    have E:=q_nonzero Y hz
    change (-2/Q (CX Y))*(de b a*dotSource (CX Y) w j+(Y a:ℂ)*w b j)+
       (4*(Y a:ℂ)*(Y b:ℂ)/Q (CX Y)^2)*dotSource (CX Y) w j = _
    field_simp [E];ring
lemma numerator_entry_jet(Y:R5)(hz:0<Y 0)(w:VS)(b a:I)(j:Spin):
    HasDerivAt (fun t=>(S (CX (shift Y b t))*ᵥinvVector (CX (shift Y b t)) w a) j)
      ((Γ b *ᵥinvVector (CX Y) w a+S (CX Y)*ᵥdF (CX Y) w b a) j) 0:=by
  have H:HasDerivAt (fun t=>∑k:Spin,S (CX (shift Y b t)) j k*invVector (CX (shift Y b t)) w a k)
      (∑k:Spin,(Γ b j k*invVector (CX Y) w a k+S (CX Y) j k*dF (CX Y) w b a k)) 0:=by
    apply HasDerivAt.fun_sum;intro k hk
    simpa only [shift_zero,Pi.mul_apply] using ((slash_entry_jet Y b j k).fun_mul (inverse_entry_jet Y hz w b a k))
  simpa only [Matrix.mulVec, dotProduct,Pi.add_apply,sum_add_distrib] using H
#print axioms inverse_entry_jet
#print axioms numerator_entry_jet
end AdS5CFT4.Protected.RS5
