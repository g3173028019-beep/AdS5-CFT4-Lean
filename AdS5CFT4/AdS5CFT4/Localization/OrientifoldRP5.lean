import AdS5CFT4.Protected.S5SpectralHarmonicRank
/-! # Actual free antipodal quotient of the measured round S5
Define RP5 as the literal two-point-orbit quotient of the six-real
sphere (three complex Cartesian coordinates). The antipodal map
is an actual isometry and has no fixed point. The quotient angular
measure is normalized pushforward divided by the genuine covering
degree two, exactly as the covering-volume convention used for
lens spaces in the old 4/3 project. This is not a postulated
unrelated volume. Then check descent of the original measured
homogeneous scalar harmonics, with their verified actual norm
and multiplicity. Only ordinary untwisted scalar harmonics are
projected this way; additional orientifold action on tensor,
fermion and twisted fields is physical data not inferred here.
-/
noncomputable section
open Real Complex MeasureTheory Set
namespace AdS5CFT4.Localization.OrientifoldRP5
open Protected.RoundFive
open Protected.S5Spectral

def antipode(s:S):S:=⟨-s.val,by
  change dist (-s.val) 0=1
  rw [dist_zero_right,norm_neg,norm_eq_of_mem_sphere s]⟩
theorem anti_inv(s:S):antipode (antipode s)=s:=by apply Subtype.ext;simp [antipode]
theorem anti_free(s:S):antipode s≠s:=by
  intro H
  have E: -s.val=s.val:=congrArg Subtype.val H
  have Z:(2:ℝ)•s.val=0:=by rw [two_smul];calc _ = -s.val+s.val := by rw [E]
                                                        _ = _ := neg_add_cancel _
  have F:s.val=0:=(smul_eq_zero.mp Z).resolve_left (by norm_num)
  have Q:=norm_eq_of_mem_sphere s
  simp [F] at Q
theorem anti_isometry:Isometry antipode:=by
  apply Isometry.of_dist_eq
  intro s t
  change dist (-s.val) (-t.val)=dist s.val t.val
  simp
def projectiveSetoid:Setoid S where
  r s t := s=t∨s=antipode t
  iseqv:=⟨fun s↦Or.inl rfl,by
    intro a b H
    rcases H with H|H
    · exact Or.inl H.symm
    · right;rw [H,anti_inv],
    by
      intro a b c H K
      rcases H with H|H <;> rcases K with K|K
      · exact Or.inl (H.trans K)
      · exact Or.inr (H.trans K)
      · exact Or.inr (H.trans (congrArg antipode K))
      · exact Or.inl ((H.trans (congrArg antipode K)).trans (anti_inv c))⟩
abbrev RP5:=Quotient projectiveSetoid
def quotientMap(s:S):RP5:=Quotient.mk _ s
theorem fibre_exact(s t:S):quotientMap s=quotientMap t↔s=t∨s=antipode t:=by
  unfold quotientMap
  constructor
  · intro H
    exact @Quotient.exact _ projectiveSetoid _ _ H
  · intro H
    exact @Quotient.sound _ projectiveSetoid _ _ H
theorem two_lifts(t:S):quotientMap t=quotientMap (antipode t)∧t≠antipode t:=
  ⟨(fibre_exact t (antipode t)).2 (Or.inr (anti_inv t).symm),(anti_free t).symm⟩

def rpAngular:Measure RP5:=(1/2:ENNReal) • Measure.map quotientMap angular
theorem sphere_measured:angular.real univ=Real.pi^3:=by
  have H:=sphere_volume
  rw [integral_const,Complex.real_smul,mul_one] at H
  exact_mod_cast H
theorem actual_rp_area:rpAngular.real univ=Real.pi^3/2:=by
  have M:Measurable quotientMap:=measurable_quotient_mk''
  unfold rpAngular
  simp only [measureReal_def,smul_apply,smul_eq_mul,Measure.map_apply M,
    MeasurableSet.univ,Set.preimage_univ,ENNReal.toReal_mul]
  rw [←measureReal_def,sphere_measured]
  norm_num
  <;>ring

theorem real6_anti(s:S):real6 (antipode s)=(-1:ℂ)•real6 s:=by
  funext i;fin_cases i <;> simp [real6,antipode,PiLp.neg_apply,Complex.neg_re,Complex.neg_im]

theorem actual_scalar_parity(k:ℕ)(p:Harmonic k)(s:S):
    angularField k p (antipode s)=(-1:ℂ)^(k+2)*angularField k p s:=by
  unfold angularField
  rw [real6_anti,p.val.property.eval_smul]

theorem actual_even(k:ℕ)(E:Even (k+2))(p:Harmonic k)(s:S):
    angularField k p (antipode s)=angularField k p s:=by
  rw [actual_scalar_parity]
  simp [E.neg_one_pow]

def projectField(k:ℕ)(E:Even (k+2))(p:Harmonic k):RP5→ℂ:=
  Quotient.lift (angularField k p) (fun s t H↦by
    rcases H with H|H
    · rw [H]
    · rw [H,actual_even k E])
theorem projected_read(k:ℕ)(E:Even (k+2))(p:Harmonic k)(s:S):
    projectField k E p (quotientMap s)=angularField k p s:=rfl

theorem odd_no_descent(k:ℕ)(E:Odd (k+2))(p:Harmonic k)(P:p≠0):
    ¬∃ f:RP5→ℂ,∀s:S,f (quotientMap s)=angularField k p s:=by
  rintro ⟨f,F⟩
  apply actual_restriction_nonzero k p P
  funext s
  have H:(angularField k p s)=angularField k p (antipode s):=by
    rw [←F,←F,(two_lifts s).1]
  rw [actual_scalar_parity,E.neg_one_pow,neg_one_mul] at H
  simp only [Pi.zero_apply]
  linear_combination H/2

def projected(k:ℕ)(E:Even (k+2)):Harmonic k→ₗ[ℂ](RP5→ℂ) where
  toFun p:=projectField k E p
  map_add' p q:=by
    funext y;induction y using Quotient.inductionOn with | _ s =>
      exact congrFun ((angularRead k).map_add p q) s
  map_smul' c p:=by
    funext y;induction y using Quotient.inductionOn with | _ s =>
      exact congrFun ((angularRead k).map_smul c p) s
theorem projected_injective(k:ℕ)(E:Even (k+2)):Function.Injective (projected k E):=by
  intro p q H
  apply restriction_injective k
  funext s
  exact congrFun H (quotientMap s)
theorem projected_even_multiplicity(k:ℕ)(E:Even (k+2)):
    12*(Module.finrank ℂ (LinearMap.range (projected k E)):ℚ)=((k:ℚ)+3)*(k+4)^2*(k+5):=by
  have F:Module.finrank ℂ (LinearMap.range (projected k E))=Module.finrank ℂ (Harmonic k):=
    (LinearEquiv.ofInjective (projected k E) (projected_injective k E)).finrank_eq.symm
  rw [F,true_harmonic_multiplicity]
#print axioms anti_isometry
#print axioms fibre_exact
#print axioms actual_rp_area
#print axioms odd_no_descent
#print axioms projected_even_multiplicity
end AdS5CFT4.Localization.OrientifoldRP5
