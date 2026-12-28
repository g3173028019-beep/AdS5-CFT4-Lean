import AdS5CFT4.Protected.HighSpinWickPlane

/-! Evaluation of every genuine mixed null-direction Green jet at
noncoincident axial separation. The proof uses the actual smooth
monomial derivative algebra rather than an assumed Taylor kernel.
D_plus never lowers the u power. At the transverse origin only the
unique all-lowering v branch survives; this enforces exact diagonal
contracting derivative orders in the all-spin Wick norm. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin
open AdS5CFT4.Gauge Finset Complex
open scoped BigOperators
lemma jet_reverse(z:D→ℂ)(a:ℕ)(f:F):jet z (a+1) f=jet z a (along z f):=by unfold jet;rw [pow_succ];rfl
lemma jet_sub(z:D→ℂ)(a:ℕ)(f g:F):jet z a (f-g)=jet z a f-jet z a g:=by unfold jet;rw [map_sub]
lemma jet_smul(z:D→ℂ)(a:ℕ)(c:ℂ)(f:F):jet z a (c • f)=c • jet z a f:=by unfold jet;rw [map_smul]
lemma u0:evaluate 0 uCoord=0:=by unfold uCoord;rw [map_add,map_smul];simp [eval_apply,coord_read]
lemma v0:evaluate 0 vCoord=0:=by unfold vCoord;rw [map_sub,map_smul];simp [eval_apply,coord_read]
lemma inv0(t:ℝ)(ht:t≠0):evaluate 0 (invQ t ht)=((t:ℂ)^2)⁻¹:=by
  change ((Qplane t).val 0)⁻¹=_
  rw [Qplane_read];norm_num
lemma term0(t:ℝ)(ht:t≠0)(p q r:ℕ):evaluate 0 (term t ht p q r)=
    if p=0∧q=0 then (((t:ℂ)^2)⁻¹)^r else 0:=by
  unfold term
  have M(f g:F):evaluate 0 (f*g)=evaluate 0 f*evaluate 0 g:=rfl
  have P(f:F)(n:ℕ):evaluate 0 (f^n)=(evaluate 0 f)^n:=map_pow (AdS5CFT4.Gauge.ev 0) f n
  rw [M,M,P,P,P,u0,v0,inv0]
  by_cases A:p=0 <;>by_cases B:q=0 <;>simp [A,B,zero_pow]
theorem plus_evaluate(t:ℝ)(ht:t≠0)(a p q r:ℕ):
    evaluate 0 (jet zPlus a (term t ht p q r))=
      if p=0∧q=a then (2:ℂ)^a*(a.factorial:ℂ)*(((t:ℂ)^2)⁻¹)^r else 0:=by
  induction a generalizing p q r with
  | zero=>rw [jet_zero,term0];simp
  | succ a ih=>
    rw [jet_reverse,Dplus_term,jet_sub,jet_smul,jet_smul,map_sub,map_smul,map_smul,ih,ih]
    simp only [smul_eq_mul,Nat.succ_ne_zero,false_and,if_false,mul_zero,sub_zero]
    by_cases A:p=0
    · by_cases B:q=a+1
      · subst q
        simp [A,Nat.factorial_succ,pow_succ];ring
      · by_cases C:q=0
        · simp [C]
        · have E:q-1≠a:=by omega
          simp [A,B,E]
    · simp [A]
theorem minus_closed(t:ℝ)(ht:t≠0)(b:ℕ):
    jet zMinus b (invQ t ht)=((-2:ℂ)^b*(b.factorial:ℂ)) • term t ht 0 b (b+1):=by
  induction b with
  | zero=>simp [jet_zero,term]
  | succ b ih=>
    rw [jet_succ,ih,map_smul,Dminus_term]
    simp only [Nat.cast_zero,mul_zero,zero_smul,zero_sub,smul_neg,smul_smul]
    simp only [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,←neg_smul]
    have E: -((-2:ℂ)^b*(b.factorial:ℂ)*(2*((b:ℂ)+1)))=
      (-2:ℂ)^b*(-2)*(((b:ℂ)+1)*(b.factorial:ℂ)):=by ring
    rw [E]
/-- Literal mixed null-derivative selection for every derivative
order a,b, with κ/r² the actual free two-point radial part. -/
theorem actual_mixed_green(t:ℝ)(ht:t≠0)(κ:ℂ)(a b:ℕ):
    evaluate 0 (jet zPlus a (jet zMinus b (κ • invQ t ht)))=
    if a=b then κ*(-4:ℂ)^a*(a.factorial:ℂ)^2/(t:ℂ)^(2*(a+1)) else 0:=by
  rw [jet_smul,minus_closed,jet_smul,jet_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,plus_evaluate]
  by_cases H:a=b
  · subst b
    simp only [true_and,if_true]
    have A:(-2:ℂ)^a*(2:ℂ)^a=(-4:ℂ)^a:=by rw [←mul_pow];norm_num
    have B:(((t:ℂ)^2)⁻¹)^(a+1)=((t:ℂ)^(2*(a+1)))⁻¹:=by rw [inv_pow,←pow_mul]
    rw [B,div_eq_mul_inv]
    calc _=κ*((-2:ℂ)^a*(2:ℂ)^a)*(a.factorial:ℂ)^2*((t:ℂ)^(2*(a+1)))⁻¹:=by ring
         _=_:=by rw [A]
  · simp [H,Ne.symm H]
#print axioms plus_evaluate
#print axioms actual_mixed_green
end AdS5CFT4.Protected.HighSpin
