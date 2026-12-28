import AdS5CFT4.Protected.HighSpinLongFirstDivergence

/-! True second divergence, retaining the Thomas trace correction.
At a noncoincident transverse-polarized separation, all terms
linear in z·x and w·x vanish before differentiation but not after.
Both real directional derivatives are taken before the transverse
restriction. The second insertion carries the displacement sign −. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.Long
open AdS5CFT4.Protected.HighSpin.Polar MvPolynomial Finset
open scoped BigOperators
def gapCoeff(k:ℕ)(Δ:ℝ):ℂ:=2*(k+2:ℂ)^2*((Δ:ℂ)-(k+2)-2)
def firstPoly(x:R4)(z:Vec)(k:ℕ)(Δ:ℝ):P:=
  (gapCoeff k Δ*weight x (Δ+1)) • (lin (cx x)*lin (inv x z)^(k+1))
lemma firstPoly_read(x:R4)(z w:Vec)(k:ℕ)(Δ:ℝ):
    eval w (firstPoly x z k Δ)=firstResult x z w k Δ:=by
  unfold firstPoly firstResult gapCoeff
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,eval_C,map_pow,eval_lin]
  rw [dot_comm (inv x z) w,dot_z_inv]
  have E:H x w z=H x z w:=by unfold H;rw [dot_comm w z];ring
  rw [E];unfold b;ring
def secondFrame(x:R4)(z w:Vec)(k:ℕ)(i:Fin 4):ℂ:=
  (k+2:ℂ)*cx x i*H x z w^(k+1)+
  ((k+2:ℂ)*(k+1))*b x w*inv x z i*H x z w^k+
  (k+1:ℂ)*b x z*w i*H x z w^k
def secondField(x:R4)(z w:Vec)(k:ℕ)(Δ:ℝ)(i:Fin 4):ℂ:=
  gapCoeff k Δ*weight x (Δ+1)*secondFrame x z w k i
lemma second_actual_polar(x:R4)(hQ:Q x≠0)(z w:Vec)(k:ℕ)(Δ:ℝ)(hz:dot z z=0)(i:Fin 4):
    eval w (thomas (k+2) i (firstPoly x z k Δ))=secondField x z w k Δ i:=by
  have E:dot (inv x z) (inv x z)=0:=by rw [inv_norm x hQ z,hz]
  have S(p:P)(c:ℂ):thomas (k+2) i (c • p)=c • thomas (k+2) i p:=by
    unfold thomas
    rw [Derivation.map_smul,map_smul,mul_smul_comm,smul_comm (↑(k+2:ℕ):ℂ),smul_comm (1/2:ℂ),←smul_sub]
  unfold firstPoly
  rw [S,second_polar _ _ _ _ E]
  simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,map_add,map_sub,eval_C,map_pow,eval_lin,eval_X]
  rw [dot_x_inv x hQ z,dot_comm (inv x z) w,dot_z_inv]
  have J:H x w z=H x z w:=by unfold H;rw [dot_comm w z];ring
  rw [J]
  unfold secondField secondFrame b
  ring
lemma secondFrame_axis(x:R4)(z w:Vec)(k:ℕ)(i:Fin 4)(hz:b x z=0)(hw:b x w=0):
    secondFrame x z w k i=(k+2:ℂ)*cx x i*H x z w^(k+1):=by simp [secondFrame,hz,hw]
lemma axis_frame_jet(x:R4)(hQ:Q x≠0)(z w:Vec)(k:ℕ)(i:Fin 4)(hz:b x z=0)(hw:b x w=0):
    HasDerivAt (fun t=>secondFrame (step x i t) z w k i)
      ((k+2:ℂ)*H x z w^(k+1)+((k+2:ℂ)*(k+1)+(k+1))*z i*w i*H x z w^k) 0:=by
  have E:=(((coord_jet x i i).const_mul (k+2:ℂ)).fun_mul ((H_jet x hQ z w i).fun_pow (k+1)))
  have F:=(((((dot_jet x i w).const_mul ((k+2:ℂ)*(k+1))).fun_mul (inv_jet x hQ z i i)).fun_mul ((H_jet x hQ z w i).fun_pow k)))
  have G:=((((dot_jet x i z).const_mul (k+1:ℂ)).mul_const (w i)).fun_mul ((H_jet x hQ z w i).fun_pow k))
  have J:=(E.add F).add G
  convert J using 1
  · rfl
  · simp only [step0,de,ite_true,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,H_axis_jet_zero x z w hz hw,inv_axis_read x z hz,show dot (cx x) z=0 from hz,show dot (cx x) w=0 from hw,
      mul_zero,zero_mul,zero_add,add_zero,mul_one,one_mul,Nat.cast_succ]
    ring
def secondJetAxis(x:R4)(z w:Vec)(k:ℕ)(Δ:ℝ)(i:Fin 4):ℂ:=
  gapCoeff k Δ*weight x (Δ+1)*(
    (-2*((Δ:ℂ)+1)*cx x i/Q x)*((k+2:ℂ)*cx x i*H x z w^(k+1))+
      (k+2:ℂ)*H x z w^(k+1)+((k+2:ℂ)*(k+1)+(k+1))*z i*w i*H x z w^k)
lemma actual_second_jet(x:R4)(h:0<qR x)(z w:Vec)(k:ℕ)(Δ:ℝ)(i:Fin 4)(hz:b x z=0)(hw:b x w=0):
    HasDerivAt (fun t=>secondField (step x i t) z w k Δ i) (secondJetAxis x z w k Δ i) 0:=by
  have E:=(((weight_jet x h (Δ+1) i).fun_mul (axis_frame_jet x (Q_ne x h) z w k i hz hw)).const_mul (gapCoeff k Δ))
  convert E using 1
  · funext t;unfold secondField;ring
  · simp only [step0,secondJetAxis,Pi.mul_apply,Pi.pow_apply,secondFrame_axis x z w k i hz hw,Complex.ofReal_add,Complex.ofReal_one]
    ring
lemma actual_negative_displacement(x:R4)(h:0<qR x)(z w:Vec)(k:ℕ)(Δ:ℝ)(i:Fin 4)(hz:b x z=0)(hw:b x w=0):
    HasDerivAt (fun t=>secondField (step x i (-t)) z w k Δ i) (-secondJetAxis x z w k Δ i) 0:=by
  have E:=(actual_second_jet x h z w k Δ i hz hw).scomp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).neg) (by simp)
  simpa only [neg_zero,Function.comp_def,neg_smul,one_smul,id_eq,Pi.neg_apply] using E
def secondResult(x:R4)(z w:Vec)(k:ℕ)(Δ:ℝ):ℂ:=
  gapCoeff k Δ*(2*(k+2:ℂ)*(Δ:ℂ)-(k+2:ℂ)^2-2*(k+2)+1)*
    weight x (Δ+1)*H x z w^(k+1)
theorem actual_double_divergence(x:R4)(h:0<qR x)(z w:Vec)(k:ℕ)(Δ:ℝ)(hz:b x z=0)(hw:b x w=0):
    -(∑i:Fin 4,deriv (fun t=>secondField (step x i t) z w k Δ i) 0)=secondResult x z w k Δ:=by
  have E(i:Fin 4):deriv (fun t=>secondField (step x i t) z w k Δ i) 0=secondJetAxis x z w k Δ i:=(actual_second_jet x h z w k Δ i hz hw).deriv
  simp_rw [E,secondJetAxis,←mul_sum,sum_add_distrib]
  have F(i:Fin 4):(-2*((Δ:ℂ)+1)*cx x i/Q x)*((k+2:ℂ)*cx x i*H x z w^(k+1))=
      (-2*((Δ:ℂ)+1)*(k+2:ℂ)*H x z w^(k+1)/Q x)*(cx x i*cx x i):=by ring
  simp_rw [F,←mul_sum,show ∀i:Fin 4,((k+2:ℂ)*(k+1)+(k+1))*z i*w i*H x z w^k=
      (((k+2:ℂ)*(k+1)+(k+1))*H x z w^k)*(z i*w i) from fun i=>by ring,←mul_sum]
  rw [show (∑i:Fin 4,cx x i*cx x i)=dot (cx x) (cx x) from rfl,q_dot,show (∑i:Fin 4,z i*w i)=dot z w from rfl,←H_axis_read x z w hz hw]
  unfold secondResult
  simp [Fintype.card_fin]
  field_simp [Q_ne x h]
  ring
#print axioms second_actual_polar
#print axioms actual_second_jet
#print axioms actual_double_divergence
#print axioms actual_negative_displacement
end AdS5CFT4.Protected.HighSpin.Long
