import AdS5CFT4.Protected.HighSpinActualJets
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Genuine separated Euclidean Wick Green jet on the transverse real
2-plane with fixed nonzero axial separation t. The complex null
polarizations act as actual complex linear combinations of the
ordinary commuting real coordinate derivatives, not a complex
physical displacement. The denominator remains everywhere nonzero. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin
open AdS5CFT4.Gauge Finset Complex
open scoped BigOperators ContDiff
def coordCLM(a:D):Point→L[ℝ]ℂ:=Complex.ofRealCLM.comp (ContinuousLinearMap.proj a)
def coord(a:D):F:=⟨coordCLM a,show ContDiff ℝ ∞ (coordCLM a) from (coordCLM a).contDiff⟩
lemma coord_read(a:D)(x:Point):(coord a).val x=(x a:ℂ):=rfl
lemma d_coord(a b:D):d a (coord b)=algebraMap ℂ F (if a=b then 1 else 0):=by
  ext x
  change fderiv ℝ (coordCLM b) x (direction a)=_
  rw [(coordCLM b).fderiv]
  change ((direction a b:ℝ):ℂ)=(if a=b then 1 else 0)
  by_cases H:a=b
  · subst b;simp [direction,Pi.single_apply]
  · simp [direction,Pi.single_apply,H,Ne.symm H]
def con(c:ℂ):F:=algebraMap ℂ F c
def uCoord:F:=coord 1+I • coord 2
def vCoord:F:=coord 1-I • coord 2
def zPlus:D→ℂ:=![0,1,I,0]
def zMinus:D→ℂ:=![0,1,-I,0]
lemma along_constant(z:D→ℂ)(c:ℂ):along z (con c)=0:=by
  rw [along_apply];unfold con
  have E(a:D):d a (algebraMap ℂ F c)=0:=d_constant c a
  simp [E]
lemma along_u_plus:along zPlus uCoord=0:=by
  unfold uCoord;rw [map_add,map_smul,along_apply,along_apply]
  simp [zPlus,d_coord,Fin.sum_univ_four,Algebra.smul_def,←map_mul,←map_add,Complex.I_mul_I]
lemma along_v_plus:along zPlus vCoord=con 2:=by
  unfold vCoord;rw [map_sub,map_smul,along_apply,along_apply]
  simp [zPlus,d_coord,Fin.sum_univ_four,Algebra.smul_def,←map_mul,←map_sub,Complex.I_mul_I,con]
  rw [map_ofNat];norm_num
lemma along_u_minus:along zMinus uCoord=con 2:=by
  unfold uCoord;rw [map_add,map_smul,along_apply,along_apply]
  simp [zMinus,d_coord,Fin.sum_univ_four,Algebra.smul_def,←map_mul,←map_add,Complex.I_mul_I,con]
  ext x;change (1:ℂ)+I*(-I)=2;rw [mul_neg,Complex.I_mul_I];norm_num
lemma along_v_minus:along zMinus vCoord=0:=by
  unfold vCoord;rw [map_sub,map_smul,along_apply,along_apply]
  simp [zMinus,d_coord,Fin.sum_univ_four,Algebra.smul_def,←map_mul,←map_sub,Complex.I_mul_I]
  ext x;change (1:ℂ)-I*(-I)=0;rw [mul_neg,Complex.I_mul_I];norm_num
def Qplane(t:ℝ):F:=con (t^2:ℝ)+uCoord*vCoord
lemma Qplane_read(t:ℝ)(x:Point):(Qplane t).val x=((t^2+x 1^2+x 2^2:ℝ):ℂ):=by
  change ((t^2:ℝ):ℂ)+((x 1:ℂ)+I*(x 2:ℂ))*((x 1:ℂ)-I*(x 2:ℂ))=_
  push_cast;linear_combination -((x 2:ℂ)^2)*Complex.I_mul_I
lemma Q_nonzero(t:ℝ)(ht:t≠0)(x:Point):(Qplane t).val x≠0:=by rw [Qplane_read];exact_mod_cast (show 0<t^2+x 1^2+x 2^2 by positivity).ne'
def invQ(t:ℝ)(ht:t≠0):F:=⟨fun x=>((Qplane t).val x)⁻¹,by
  change ContDiff ℝ ∞ (fun x=>((Qplane t).val x)⁻¹)
  exact (show ContDiff ℝ ∞ (Qplane t).val from (Qplane t).property).inv (Q_nonzero t ht)⟩
lemma inverse_pair(t:ℝ)(ht:t≠0):Qplane t*invQ t ht=1:=by
  ext x;change (Qplane t).val x*((Qplane t).val x)⁻¹=1
  exact mul_inv_cancel₀ (Q_nonzero t ht x)
lemma Dplus_Q(t:ℝ):along zPlus (Qplane t)=2*uCoord:=by
  unfold Qplane;rw [map_add,along_constant,zero_add,along_product,along_u_plus,along_v_plus,zero_mul,zero_add,con,mul_comm]
  rw [map_ofNat]
lemma Dminus_Q(t:ℝ):along zMinus (Qplane t)=2*vCoord:=by
  unfold Qplane;rw [map_add,along_constant,zero_add,along_product,along_u_minus,along_v_minus,mul_zero,add_zero,con]
  rw [map_ofNat]
lemma along_pow(z:D→ℂ)(f:F)(n:ℕ):along z (f^n)=(n:ℂ) • ((f^(n-1))*along z f):=by
  induction n with
  | zero =>change along z (con 1)=_;rw [along_constant];simp
  | succ n ih=>
    rw [pow_succ,along_product,ih]
    by_cases H:n=0
    · subst n;simp
    · have E:n-1+1=n:=Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr H)
      have K:f^(n-1)*f=f^n:=by rw [←pow_succ,E]
      rw [smul_mul_assoc,show f^(n-1)*along z f*f=(f^(n-1)*f)*along z f by ring,K]
      simp [Nat.cast_succ,add_smul,Algebra.smul_def] <;>ring
lemma D_inverse(z:D→ℂ)(t:ℝ)(ht:t≠0):along z (invQ t ht)= -(invQ t ht)^2*along z (Qplane t):=by
  have H:=along_product z (Qplane t) (invQ t ht)
  rw [inverse_pair t ht,show (1:F)=con 1 from rfl,along_constant] at H
  have E:Qplane t*along z (invQ t ht)= -(along z (Qplane t)*invQ t ht):=by linear_combination -H
  calc _=(invQ t ht*Qplane t)*along z (invQ t ht):=by rw [mul_comm (invQ t ht),inverse_pair,one_mul]
       _=invQ t ht*(Qplane t*along z (invQ t ht)):=by ring
       _=_:=by rw [E];ring
lemma D_inv_pow(z:D→ℂ)(t:ℝ)(ht:t≠0)(n:ℕ):
    along z ((invQ t ht)^n)= -(n:ℂ) • ((invQ t ht)^(n+1)*along z (Qplane t)):=by
  rw [along_pow,D_inverse]
  by_cases H:n=0
  · subst n;simp
  · rw [show (invQ t ht)^(n+1)=(invQ t ht)^(n-1)*(invQ t ht)^2 by rw [←pow_add];congr 1;omega]
    simp [Algebra.smul_def] <;>ring
/-- Actual differential algebra of monomials in u,v and the inverse
quadratic denominator. It will be used with real evaluation at the
axial plane origin to force the even transverse Wick selection. -/
def term(t:ℝ)(ht:t≠0)(p q r:ℕ):F:=uCoord^p*vCoord^q*(invQ t ht)^r
lemma Dplus_term(t:ℝ)(ht:t≠0)(p q r:ℕ):
    along zPlus (term t ht p q r)=(2*(q:ℂ)) • term t ht p (q-1) r-(2*(r:ℂ)) • term t ht (p+1) q (r+1):=by
  unfold term
  rw [along_product,along_product,along_pow _ uCoord,along_pow _ vCoord,D_inv_pow]
  rw [along_u_plus,along_v_plus,Dplus_Q]
  simp only [con,Algebra.smul_def,pow_succ,map_mul,map_ofNat,zero_mul,mul_zero,zero_add,add_zero,map_neg] <;>ring
lemma Dminus_term(t:ℝ)(ht:t≠0)(p q r:ℕ):
    along zMinus (term t ht p q r)=(2*(p:ℂ)) • term t ht (p-1) q r-(2*(r:ℂ)) • term t ht p (q+1) (r+1):=by
  unfold term
  rw [along_product,along_product,along_pow _ uCoord,along_pow _ vCoord,D_inv_pow]
  rw [along_u_minus,along_v_minus,Dminus_Q]
  simp only [con,Algebra.smul_def,pow_succ,map_mul,map_ofNat,zero_mul,mul_zero,zero_add,add_zero,map_neg] <;>ring
#print axioms Qplane_read
#print axioms Dplus_term
#print axioms Dminus_term
end AdS5CFT4.Protected.HighSpin
