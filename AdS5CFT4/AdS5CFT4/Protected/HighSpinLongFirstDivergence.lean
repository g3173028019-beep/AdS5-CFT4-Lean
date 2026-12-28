import AdS5CFT4.Protected.HighSpinLongInversion

/-! Actual first divergence of the universal separated spin-s
primary two-point structure. We use s=k+2 (spin ≥2; spin 1 can be
read separately). Trace terms are already handled by the genuine
Thomas polynomial, not discarded from the differentiated second
descendant. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.Long
open AdS5CFT4.Protected.HighSpin.Polar MvPolynomial Finset
open scoped BigOperators
def primaryPoly(x:R4)(w:Vec)(k:ℕ)(Δ:ℝ):P:=weight x Δ • lin (inv x w)^(k+2)
def firstField(x:R4)(z w:Vec)(k:ℕ)(Δ:ℝ)(i:Fin 4):ℂ:=
  (k+2:ℂ)^2*weight x Δ*H x z w^(k+1)*inv x w i
lemma first_actual_polar(x:R4)(hQ:Q x≠0)(z w:Vec)(k:ℕ)(Δ:ℝ)(hw:dot w w=0)(i:Fin 4):
    eval z (thomas (k+2) i (primaryPoly x w k Δ))=firstField x z w k Δ i:=by
  have E:dot (inv x w) (inv x w)=0:=by rw [inv_norm x hQ w,hw]
  have S(p:P)(c:ℂ):thomas (k+2) i (c • p)=c • thomas (k+2) i p:=by
    unfold thomas
    rw [Derivation.map_smul,map_smul,mul_smul_comm,smul_comm (↑(k+2:ℕ):ℂ),smul_comm (1/2:ℂ),←smul_sub]
  unfold primaryPoly
  rw [S,show k+2=k+1+1 by omega,first_polar _ (k+1) _ E]
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,eval_C,map_pow,eval_lin,Nat.cast_add,Nat.cast_one]
  rw [dot_comm (inv x w) z,dot_z_inv]
  unfold firstField
  ring
def firstJet(x:R4)(z w:Vec)(k:ℕ)(Δ:ℝ)(i:Fin 4):ℂ:=
  (k+2:ℂ)^2*((-2*(Δ:ℂ)*cx x i/Q x)*weight x Δ*H x z w^(k+1)*inv x w i+
    weight x Δ*(k+1:ℂ)*H x z w^k*dH x z w i*inv x w i+
    weight x Δ*H x z w^(k+1)*dInv x w i i)
lemma actual_first_jet(x:R4)(h:0<qR x)(z w:Vec)(k:ℕ)(Δ:ℝ)(i:Fin 4):
    HasDerivAt (fun t=>firstField (step x i t) z w k Δ i) (firstJet x z w k Δ i) 0:=by
  have hQ:=Q_ne x h
  have E:=((((weight_jet x h Δ i).fun_mul ((H_jet x hQ z w i).fun_pow (k+1))).fun_mul (inv_jet x hQ w i i)).const_mul ((k+2:ℂ)^2))
  convert E using 1
  · funext t;unfold firstField;ring
  · simp only [firstJet,step0,Nat.succ_sub_one,Nat.cast_succ,Pi.mul_apply,Pi.pow_apply]
    ring
def firstResult(x:R4)(z w:Vec)(k:ℕ)(Δ:ℝ):ℂ:=
  2*(k+2:ℂ)^2*((Δ:ℂ)-(k+2)-2)*weight x (Δ+1)*b x w*H x z w^(k+1)
theorem first_divergence(x:R4)(h:0<qR x)(z w:Vec)(k:ℕ)(Δ:ℝ)(hw:dot w w=0):
    (∑i:Fin 4,deriv (fun t=>firstField (step x i t) z w k Δ i) 0)=firstResult x z w k Δ:=by
  have D(i:Fin 4):deriv (fun t=>firstField (step x i t) z w k Δ i) 0=firstJet x z w k Δ i:=(actual_first_jet x h z w k Δ i).deriv
  rw [show (∑i:Fin 4,deriv (fun t=>firstField (step x i t) z w k Δ i) 0)=∑i:Fin 4,firstJet x z w k Δ i by simp_rw [D]]
  unfold firstJet
  have E(i:Fin 4):(-2*(Δ:ℂ)*cx x i/Q x)*weight x Δ*H x z w^(k+1)*inv x w i=
      (-2*(Δ:ℂ)/Q x*weight x Δ*H x z w^(k+1))*(cx x i*inv x w i):=by ring
  have F(i:Fin 4):
      weight x Δ*(k+1:ℂ)*H x z w^k*dH x z w i*inv x w i=
      (weight x Δ*(k+1:ℂ)*H x z w^k)*(dH x z w i*inv x w i) :=by ring
  simp only [E,F,←mul_sum,sum_add_distrib]
  rw [show (∑i:Fin 4,cx x i*inv x w i)=dot (cx x) (inv x w) from rfl,dot_x_inv x (Q_ne x h),H_inv_dot x (Q_ne x h) z w hw,inv_div x (Q_ne x h) w]
  unfold firstResult
  rw [weight_succ x h]
  ring
theorem short_first_conserved(x:R4)(h:0<qR x)(z w:Vec)(k:ℕ)(hw:dot w w=0):
    (∑i:Fin 4,deriv (fun t=>firstField (step x i t) z w k (k+4:ℝ) i) 0)=0:=by
  rw [first_divergence x h z w k _ hw];unfold firstResult;push_cast;ring
#print axioms first_actual_polar
#print axioms actual_first_jet
#print axioms first_divergence
#print axioms short_first_conserved
end AdS5CFT4.Protected.HighSpin.Long
