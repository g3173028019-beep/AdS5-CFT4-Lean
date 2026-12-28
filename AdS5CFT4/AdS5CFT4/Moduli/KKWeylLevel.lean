import AdS5CFT4.Moduli.KKWeylField
/-! Massive and massless KK level sums evaluated from each actual mode.
The p≥4 theorem is a symbolic polynomial identity; no sampling or
assumption of SUSY cancellation. The p=2 and p=3 table truncations
are evaluated with the same physical field formulas and ghosts. -/
namespace AdS5CFT4.Moduli.KKWeyl

theorem generic_a (p:ℚ):genericCoeff aPlus p=p/4:=by
  norm_num [genericCoeff,fromTwo,fromThree,fromFour,weightedMassive,multiplicity,
    su4Dimension,delta,aPlus,spinTrace] <;> ring

theorem generic_c (p:ℚ):genericCoeff cPlus p=p/4:=by
  norm_num [genericCoeff,fromTwo,fromThree,fromFour,weightedMassive,multiplicity,
    su4Dimension,delta,cPlus,spinTrace] <;> ring

theorem generic_energy (p:ℚ):genericCoeff energyPlus p=3*p/16:=by
  norm_num [genericCoeff,fromTwo,fromThree,fromFour,weightedMassive,multiplicity,
    su4Dimension,delta,energyPlus,spinTrace] <;> ring

theorem generic_c_slope (p:ℚ):genericCoeff cSlope p=0:=by
  norm_num [genericCoeff,fromTwo,fromThree,fromFour,weightedMassive,multiplicity,
    su4Dimension,delta,cSlope,spinTrace] <;> ring

theorem massless_two :
    levelCoeff aPlus 2=1/2 ∧ levelCoeff cPlus 2=1/2 ∧
    levelCoeff energyPlus 2=3/8 ∧ levelCoeff cSlope 2=0:=by
  norm_num [levelCoeff,rowsAt,fromTwo,weightedPhysical,weightedMassive,multiplicity,
    su4Dimension,delta,aPlus,cPlus,energyPlus,cSlope,spinTrace]

theorem shortened_three :
    levelCoeff aPlus 3=3/4 ∧ levelCoeff cPlus 3=3/4 ∧
    levelCoeff energyPlus 3=9/16 ∧ levelCoeff cSlope 3=0:=by
  norm_num [levelCoeff,rowsAt,fromTwo,fromThree,weightedPhysical,weightedMassive,
    multiplicity,su4Dimension,delta,aPlus,cPlus,energyPlus,cSlope,spinTrace]

theorem all_levels {p:ℕ}(hp:2≤p):
    levelCoeff aPlus p=(p:ℚ)/4 ∧ levelCoeff cPlus p=(p:ℚ)/4 ∧
    levelCoeff energyPlus p=3*(p:ℚ)/16 ∧ levelCoeff cSlope p=0:=by
  by_cases p2:p=2
  · subst p
    norm_num
    exact massless_two
  by_cases p3:p=3
  · subst p
    norm_num
    exact shortened_three
  have h4:4≤p:=by omega
  simp only [massive_eq_generic _ h4,generic_a,generic_c,generic_energy,
    generic_c_slope,and_self]

/-- The independently supplied c−a ambiguity within Appendix D's
one-parameter ansatz cancels in each complete physical KK level. -/
theorem weighted_affine (r_b:ℚ)(p:ℕ)(r:Row):
    weightedPhysical (cPlusFamily r_b) p r =
    weightedPhysical cPlus p r+(r_b+1)*weightedPhysical cSlope p r:=by
  unfold weightedPhysical weightedMassive cPlusFamily
  by_cases h:p=2 ∧ r.gaugeAtTwo=true <;> simp [h] <;> ring

private theorem list_affine (r_b:ℚ)(p:ℕ)(rows:List Row):
    (rows.map (weightedPhysical (cPlusFamily r_b) p)).sum =
    (rows.map (weightedPhysical cPlus p)).sum+(r_b+1)*(rows.map (weightedPhysical cSlope p)).sum:=by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    simp only [List.map_cons,List.sum_cons,weighted_affine,ih]
    ring

theorem complete_level_c_family {p:ℕ}(hp:2≤p)(r_b:ℚ):
    levelCoeff (cPlusFamily r_b) p=(p:ℚ)/4:=by
  calc
    levelCoeff (cPlusFamily r_b) p =
      levelCoeff cPlus p+(r_b+1)*levelCoeff cSlope p := list_affine _ _ _
    _=_:=by rw [(all_levels hp).2.1,(all_levels hp).2.2.2]; ring

#print axioms all_levels
#print axioms complete_level_c_family
end AdS5CFT4.Moduli.KKWeyl
