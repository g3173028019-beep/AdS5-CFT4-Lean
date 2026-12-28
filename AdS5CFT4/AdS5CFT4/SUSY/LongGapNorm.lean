import AdS5CFT4.SUSY.LongGapRepresentation

/-! True first- and second-level radial descendant norms. The
lower-spin first-level vector is scaled without dividing by j:
2j Q_1 v − Q_0 J_- v. The spinless case is the separate
second-level vector Q_0 Q_1 v. Positivity obtains the long
unitarity gap beyond the previously verified BPS walls. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.Gap
open scoped InnerProductSpace
open Complex
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {side:Bool}{R:Rep side V}{v:V}{k j:ℝ}(p:Primary R v k j)
include p

lemma norm_L:‖L R v‖^2=2*j*‖v‖^2:=by
 have E:=R.adjL v (L R v)
 change inner ℂ (L R v) (L R v)=inner ℂ v (J R (L R v)) at E
 rw [JL_primary p,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at E
 have A:=congrArg Complex.re E
 simpa [Complex.mul_re,pow_two] using A
lemma norm_Q1:‖Q R 1 v‖^2=(k-j)*‖v‖^2:=by
 have E:=R.adjQ 1 v (Q R 1 v)
 change inner ℂ (Q R 1 v) (Q R 1 v)=inner ℂ v (S R 1 (Q R 1 v)) at E
 rw [S1Q1_primary p,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at E
 have A:=congrArg Complex.re E
 simpa [Complex.mul_re,pow_two] using A
lemma norm_Q0:‖Q R 0 v‖^2=(k+j)*‖v‖^2:=by
 have E:=R.adjQ 0 v (Q R 0 v)
 change inner ℂ (Q R 0 v) (Q R 0 v)=inner ℂ v (S R 0 (Q R 0 v)) at E
 rw [S0Q0_primary p,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at E
 have A:=congrArg Complex.re E
 simpa [Complex.mul_re,pow_two] using A
lemma cross_Q:inner ℂ (Q R 1 v) (Q R 0 (L R v))=((2*j*‖v‖^2:ℝ):ℂ):=by
 have E:=R.adjQ 1 v (Q R 0 (L R v))
 change inner ℂ (Q R 1 v) (Q R 0 (L R v))=inner ℂ v (S R 1 (Q R 0 (L R v))) at E
 rw [S1Q0L_primary p,inner_smul_right,inner_self_eq_norm_sq_to_K] at E
 rw [E]
 apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,pow_two] <;> ring
lemma norm_Q0L:‖Q R 0 (L R v)‖^2=(k+j-1)*(2*j)*‖v‖^2:=by
 have E:=R.adjQ 0 (L R v) (Q R 0 (L R v))
 change inner ℂ (Q R 0 (L R v)) (Q R 0 (L R v))=
   inner ℂ (L R v) (S R 0 (Q R 0 (L R v))) at E
 rw [S0Q0L_primary p,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at E
 have Z:‖Q R 0 (L R v)‖^2=(k+j-1)*‖L R v‖^2:=by
  have A:=congrArg Complex.re E
  simpa [Complex.mul_re,pow_two] using A
 rw [Z,norm_L p];ring

def lowDesc(R:Rep side V)(v:V)(j:ℝ):V:=((2*j:ℝ):ℂ) • Q R 1 v-Q R 0 (L R v)
theorem low_highest:J R (lowDesc R v j)=0:=by
 have A:=JQ1 R v
 rw [p.highest,map_zero,sub_zero] at A
 have B:=JQ0 R (L R v)
 rw [JL_primary p,map_smul] at B
 unfold lowDesc
 rw [map_sub,map_smul,A]
 rw [sub_eq_zero.mp B,sub_self]

theorem low_norm:
 ‖lowDesc R v j‖^2=(2*j)*(2*j+1)*(k-j-1)*‖v‖^2:=by
 unfold lowDesc
 rw [@norm_sub_sq ℂ V _ _ _,norm_smul,inner_smul_left,cross_Q p,norm_Q0L p,mul_pow,norm_Q1 p]
 have C:RCLike.re ((starRingEnd ℂ) ((2*j:ℝ):ℂ)*((2*j*‖v‖^2:ℝ):ℂ))=(2*j)*(2*j*‖v‖^2):=by
  change Complex.re ((starRingEnd ℂ) ((2*j:ℝ):ℂ)*((2*j*‖v‖^2:ℝ):ℂ))=_
  simp [Complex.mul_re,pow_two]
 rw [C]
 simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
 ring


lemma L_scalar(hj:j=0):L R v=0:=by
 have E:=norm_L p
 rw [hj,mul_zero,zero_mul] at E
 exact norm_eq_zero.mp (by nlinarith [norm_nonneg (L R v)])

lemma scalar_S0Q0Q1(hj:j=0):
 S R 0 (Q R 0 (Q R 1 v))=((k-1:ℝ):ℂ) • Q R 1 v:=by
 have E:=SQdiag R 0 (Q R 1 v)
 rw [S0Q1_primary p,L_scalar p hj,map_zero,add_zero,H0Q1_primary p,hj,add_zero] at E
 exact E

theorem scalar_second_norm(hj:j=0):‖Q R 0 (Q R 1 v)‖^2=k*(k-1)*‖v‖^2:=by
 have E:=R.adjQ 0 (Q R 1 v) (Q R 0 (Q R 1 v))
 change inner ℂ (Q R 0 (Q R 1 v)) (Q R 0 (Q R 1 v))=
   inner ℂ (Q R 1 v) (S R 0 (Q R 0 (Q R 1 v))) at E
 rw [scalar_S0Q0Q1 p hj,inner_smul_right,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at E
 have Z:‖Q R 0 (Q R 1 v)‖^2=(k-1)*‖Q R 1 v‖^2:=by
  have A:=congrArg Complex.re E
  simpa [Complex.mul_re,pow_two] using A
 rw [Z,norm_Q1 p,hj,sub_zero];ring

theorem spinning_gap(hv:v≠0)(hj:0<j):j+1≤k:=by
 have E:=low_norm p
 have nv:0<‖v‖:=norm_pos_iff.mpr hv
 have pos:0<2*j*(2*j+1)*‖v‖^2:=by positivity
 have H:0≤(2*j*(2*j+1)*‖v‖^2)*(k-j-1):=by
  nlinarith only [E,sq_nonneg ‖lowDesc R v j‖]
 linarith [nonneg_of_mul_nonneg_right H pos]
theorem spinning_threshold(hv:v≠0)(hj:0<j):k=j+1↔lowDesc R v j=0:=by
 have E:=low_norm p
 have nv:0<‖v‖:=norm_pos_iff.mpr hv
 have pos:0<2*j*(2*j+1)*‖v‖^2:=by positivity
 constructor
 · intro H;rw [H] at E
   have z:‖lowDesc R v j‖^2=0:=by rw [E];ring
   exact norm_eq_zero.mp (by nlinarith only [z,norm_nonneg (lowDesc R v j)])
 · intro H;rw [H,norm_zero,zero_pow (by decide)] at E
   have T:(2*j*(2*j+1)*‖v‖^2)*(k-j-1)=0:=by linear_combination -E
   linarith [(mul_eq_zero.mp T).resolve_left pos.ne']

theorem scalar_gap(hv:v≠0)(hj:j=0):k=0∨1≤k:=by
 have E:=norm_Q1 p
 rw [hj,sub_zero] at E
 have nv:0<‖v‖:=norm_pos_iff.mpr hv
 have pos:0<‖v‖^2:=by positivity
 have kn:0≤k:=nonneg_of_mul_nonneg_left (by rw [←E];positivity) pos
 by_cases hk:k=0
 · exact Or.inl hk
 · right
   have E2:=scalar_second_norm p hj
   have hpos:0<k*‖v‖^2:=mul_pos (lt_of_le_of_ne kn (Ne.symm hk)) pos
   have H:0≤(k*‖v‖^2)*(k-1):=by nlinarith only [E2,sq_nonneg ‖Q R 0 (Q R 1 v)‖]
   linarith [nonneg_of_mul_nonneg_right H hpos]
theorem scalar_bps_iff(hv:v≠0)(hj:j=0):k=0↔Q R 0 v=0∧Q R 1 v=0:=by
 have E:=norm_Q0 p;have F:=norm_Q1 p
 rw [hj,add_zero] at E
 rw [hj,sub_zero] at F
 constructor
 · intro H
   rw [H,zero_mul] at E F
   exact ⟨norm_eq_zero.mp (by nlinarith only [E,norm_nonneg (Q R 0 v)]),
    norm_eq_zero.mp (by nlinarith only [F,norm_nonneg (Q R 1 v)])⟩
 · rintro ⟨_,H⟩
   rw [H,norm_zero,zero_pow (by decide)] at F
   exact (mul_eq_zero.mp F.symm).resolve_right (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne'

#print axioms low_norm
#print axioms scalar_second_norm
#print axioms spinning_gap
#print axioms scalar_gap
end AdS5CFT4.SUSY.Super.Gap
