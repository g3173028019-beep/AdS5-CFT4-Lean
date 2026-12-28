import AdS5CFT4.SUSY.LatitudeSlash
/-! Actual Lie-algebraic local variation of the unit-radius
Wilson loop; an arbitrary positive radius can be absorbed into
the conformal seed v. On the physical circle (a,b)=(cos t,sin t),
the conformal Killing parameter is u+X(a,b)v, and the scalar plus
gauge variation factor is D(s,a,b)+c C, where s=sin θ and c=cos θ.
Decompose parity under the literal antipodal map on the loop. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Latitude

def latResidual(s c a b:ℝ)(u v:V32):V32:=
 (D s a b+(c:ℂ) • C) *ᵥ (u+X a b *ᵥ v)
def latOdd(s c a b:ℝ)(u v:V32):V32:=
 D s a b *ᵥ u+(c:ℂ) • (C *ᵥ (X a b *ᵥ v))
def latEven(s c a b:ℝ)(u v:V32):V32:=
 (c:ℂ) • (C *ᵥ u)+D s a b *ᵥ (X a b *ᵥ v)

lemma lat_parity(s c a b:ℝ)(u v:V32):
 latResidual s c a b u v=latOdd s c a b u v+latEven s c a b u v:=by
 unfold latResidual latOdd latEven
 simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_add]
 abel
lemma D_antipode(s a b:ℝ):D s (-a) (-b)= -(D s a b):=by
 simp only [D,Complex.ofReal_neg,neg_smul,neg_add]
lemma X_antipode(a b:ℝ):X (-a) (-b)= -(X a b):=by
 simp only [X,Complex.ofReal_neg,neg_smul,neg_add]
lemma lat_antipode(s c a b:ℝ)(u v:V32):
 latResidual s c (-a) (-b) u v= -latOdd s c a b u v+latEven s c a b u v:=by
 rw [lat_parity,latOdd,latEven,D_antipode,X_antipode,Matrix.neg_mulVec,Matrix.neg_mulVec,
    Matrix.mulVec_neg,smul_neg,Matrix.neg_mulVec,Matrix.mulVec_neg,neg_neg,←neg_add]
 rfl
lemma odd_axes(s c a b:ℝ)(u v:V32):
 latOdd s c a b u v=
 (a:ℂ) • (D0 s *ᵥ u+(c:ℂ) • (C *ᵥ (P *ᵥ v)))+
 (b:ℂ) • (D1 s *ᵥ u+(c:ℂ) • (C *ᵥ (Q *ᵥ v))):=by
 unfold latOdd D X
 simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul]
 module

theorem odd_implies_even(s c a b:ℝ)(hs:s^2+c^2=1)(hxy:a^2+b^2=1)(hc:c≠0)(u v:V32)
 (h:latOdd s c a b u v=0):latEven s c a b u v=0:=by
 have hO:D s a b *ᵥ u= -((c:ℂ) • (C *ᵥ (X a b *ᵥ v))):=
  eq_neg_of_add_eq_zero_left h
 have E:=congrArg (fun w:V32=>D s a b *ᵥ w) hO
 rw [Matrix.mulVec_mulVec,D_sq s c a b hs hxy,Matrix.smul_mulVec,Matrix.one_mulVec,
   Matrix.mulVec_neg,Matrix.mulVec_smul,Matrix.mulVec_mulVec,D_anticomm_C,
   Matrix.neg_mulVec,smul_neg,neg_neg,←Matrix.mulVec_mulVec] at E
 have F:=congrArg (fun w:V32=>C *ᵥ w) E
 simp only [Matrix.mulVec_smul] at F
 rw [Matrix.mulVec_mulVec,lg_sq 4,Matrix.one_mulVec] at F
 have G:(c:ℂ) • latEven s c a b u v=0:=by
  rw [latEven,smul_add,smul_smul]
  rw [←F,neg_smul]
  rw [pow_two]
  abel
 have hC:(c:ℂ)≠0:=by exact_mod_cast hc
 exact (smul_eq_zero.mp G).resolve_left hC

def latCondition(s c:ℝ)(u v:V32):Prop:=
 ∀t:ℝ,latResidual s c (Real.cos t) (Real.sin t) u v=0
def odd0(s c:ℝ)(u v:V32):V32:=D0 s *ᵥ u+(c:ℂ) • (C *ᵥ (P *ᵥ v))
def odd1(s c:ℝ)(u v:V32):V32:=D1 s *ᵥ u+(c:ℂ) • (C *ᵥ (Q *ᵥ v))

lemma antipodal_cancel(s c a b:ℝ)(u v:V32)
 (h:latResidual s c a b u v=0)(h':latResidual s c (-a) (-b) u v=0):
 latOdd s c a b u v=0:=by
 rw [lat_parity] at h
 rw [lat_antipode] at h'
 have E:latOdd s c a b u v= -latOdd s c a b u v:=by
  apply add_right_cancel (b:=latEven s c a b u v)
  rw [h,h']
 have F:(2:ℂ) • latOdd s c a b u v=0:=by
  rw [two_smul]
  nth_rw 2 [E]
  abel
 exact (smul_eq_zero.mp F).resolve_left (by norm_num)

theorem actual_latitude_odd(s c:ℝ)(hs:s^2+c^2=1)(hc:c≠0)(u v:V32):
 latCondition s c u v↔odd0 s c u v=0 ∧ odd1 s c u v=0:=by
 constructor
 · intro h
   have A:=h 0
   have B:=h Real.pi
   rw [Real.cos_zero,Real.sin_zero] at A
   rw [Real.cos_pi,Real.sin_pi] at B
   have E:=antipodal_cancel s c 1 0 u v A (by simpa only [neg_zero] using B)
   rw [odd_axes] at E
   simp only [Complex.ofReal_one,one_smul,Complex.ofReal_zero,zero_smul,add_zero] at E
   have Cc:=h (Real.pi/2)
   have Dd:=h (-(Real.pi/2))
   rw [Real.cos_pi_div_two,Real.sin_pi_div_two] at Cc
   rw [Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two] at Dd
   have F:=antipodal_cancel s c 0 1 u v Cc (by simpa only [neg_zero] using Dd)
   rw [odd_axes] at F
   simp only [Complex.ofReal_zero,zero_smul,Complex.ofReal_one,one_smul,zero_add] at F
   exact ⟨E,F⟩
 · rintro ⟨E,F⟩ t
   have O:latOdd s c (Real.cos t) (Real.sin t) u v=0:=by
    rw [odd_axes,←odd0,←odd1,E,F,smul_zero,smul_zero,add_zero]
   have J:=odd_implies_even s c (Real.cos t) (Real.sin t) hs
     (by rw [add_comm];exact Real.sin_sq_add_cos_sq t) hc u v O
   rw [lat_parity,O,J,add_zero]
#print axioms odd_implies_even
#print axioms actual_latitude_odd
end AdS5CFT4.SUSY.IIBSpin.Latitude
