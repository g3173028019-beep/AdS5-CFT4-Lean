import AdS5CFT4.Moduli.CoulombYukawaWinding
/-! The two opposite color roots of a separated probe have
the same winding, not opposite cancellation. Their actual
radius-normalized Yukawa matrix is the mass map (or its
minus) from the original scalar-difference vertex. -/
noncomputable section
namespace AdS5CFT4.Moduli.YukawaWinding
open SUSY.Scalar Matrix MeasureTheory
open scoped Matrix BigOperators

theorem actual_mass_neg(n:E6):massMap (-n)= -massMap n:=massLinear.map_neg n
theorem actual_mass_smul(r:ℝ)(n:E6):massMap (r•n)=r•massMap n:=massLinear.map_smul r n

theorem opposite_root_maurer(n v:E6):leftMaurer (-n) (-v)=leftMaurer n v:=by
  unfold leftMaurer
  rw [actual_mass_neg,actual_mass_neg,Matrix.conjTranspose_neg,neg_mul_neg]

theorem opposite_root_five_form(n:E6)(v:Fin 5→E6):
    tracedFiveForm (-n) (fun i=> -v i)=tracedFiveForm n v:=by
  unfold tracedFiveForm
  simp_rw [opposite_root_maurer]

theorem opposite_root_period:
    (∫ω:MassSphere,tracedFiveForm (-(ω:E6)) (fun i=> -transformedTangent (properFrame ω) i)
      ∂massSphereMeasure)=massMapPeriod:=by
  simp_rw [opposite_root_five_form]
  rfl

def actualSeparatedPositions(N:ℕ)(r:ℝ)(n:E6):Fin (N+1)→E6:=
  fun a=>if a=0 then r•n else 0

def normalizedRootMap {N:ℕ}(r:ℝ)(n:E6)(a b:Fin (N+1)):FourByFour:=
  r⁻¹ • massMap (actualSeparatedPositions N r n a-actualSeparatedPositions N r n b)

theorem actual_two_mass_maps {N:ℕ}{r:ℝ}(rp:0<r)(n:E6)(j:Fin N):
    normalizedRootMap r n 0 j.succ=massMap n ∧
      normalizedRootMap r n j.succ 0= -massMap n:=by
  have e:0≠j.succ:= (Fin.succ_ne_zero j).symm
  constructor
  · unfold normalizedRootMap actualSeparatedPositions
    simp only [ite_true,if_neg (Fin.succ_ne_zero j),sub_zero,actual_mass_smul,smul_smul,inv_mul_cancel₀ rp.ne',one_smul]
  · unfold normalizedRootMap actualSeparatedPositions
    simp only [ite_true,if_neg (Fin.succ_ne_zero j),zero_sub,actual_mass_neg,actual_mass_smul,smul_neg,smul_smul,inv_mul_cancel₀ rp.ne',one_smul]

def pairWindingSum(N:ℕ):ℂ:=∑_:Fin N,oddWinding
theorem actual_pair_count(N:ℕ):pairWindingSum N=N:=by
  unfold pairWindingSum
  simp [actual_unit_winding]

#print axioms opposite_root_period
#print axioms actual_two_mass_maps
#print axioms actual_pair_count
end AdS5CFT4.Moduli.YukawaWinding
