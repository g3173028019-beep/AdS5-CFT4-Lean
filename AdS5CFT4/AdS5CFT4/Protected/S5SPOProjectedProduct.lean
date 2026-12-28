import AdS5CFT4.Protected.S5ActualProductProjection
import AdS5CFT4.Protected.ThreeEdgeAngularLocality

/-! Selected half-BPS primitive OPE angular projection, now using the
actual normalized finite-color states. The scalar coefficient remains
their measured three-edge Wick color join. The angular product is the
actual compact sphere harmonic projection, read out by the original
CFT Gaussian overlap with the independently constructed point operator.
-/ 
noncomputable section
namespace AdS5CFT4.Protected.ThreeEdgeAngular
open MvPolynomial Finset MeasureTheory RoundFive RoundFive.GeneralMoment KK.Polarization MixedExchange OneBridge S5Packet TenGreen.Zonal
open scoped Classical ComplexConjugate
variable {N:ℕ}

def unitColor (N i:ℕ):Col N:=
 C (normScale (SingleParticle.projectedSingle N (i+2)) (i+2):ℂ)*SingleParticle.projectedSingle N (i+2)
lemma unitColor_hom (N i:ℕ):(unitColor N i).IsHomogeneous (i+2):=
 (SingleParticle.projected_homogeneous N (i+2)).C_mul _
lemma unitColor_packet (N i:ℕ)(A:H i):
 colorSum (unitColor N i) (rep i A)=actualSPO N i A:=by
 unfold colorSum unitColor actualSPO normalizedLift
 rw [LinearMap.smul_apply,smul_eq_C_mul]
 change (∑v∈(rep i A).support,C (rep i A v)*weightedLift v.val (C (normScale _ _ :ℂ)*_))=
  C (normScale _ _ :ℂ)*(∑v∈(rep i A).support,C (rep i A v)*weightedLift v.val (SingleParticle.projectedSingle N (i+2)))
 rw [mul_sum]
 apply sum_congr rfl;intro v hv
 rw [map_mul]
 have E(c:ℂ):weightedLift v.val (C c:Col N)=C c:=by
  simpa only [MvPolynomial.algebraMap_eq] using (weightedLift (E:=Edge N) v.val).commutes c
 rw [E];ring

def conjugateH(i:ℕ)(A:H i):H i:=⟨⟨conjPoly A.val.val,conj_hom _ _ A.val.property⟩,by
 apply Subtype.ext
 change lap (conjPoly A.val.val)=0
 rw [conj_lap,show lap A.val.val=0 from congrArg Subtype.val A.property,map_zero]⟩
lemma conjugate_read(i:ℕ)(A:H i)(s:S):
 eval (real6 s) (conjugateH i A).val.val=conj (eval (real6 s) A.val.val):=real_eval_conj _ _

def physicalSPOTri(N k i j l:ℕ)(A:H i)(B:H j)(D:H l):ℂ:=
 packetThree k (unitColor N i) (unitColor N j) (unitColor N l) (rep i A) (rep j B) (rep l D)

lemma physical_normalized_angular(N k q r i j l:ℕ)(ha:i+2=k+r)(hb:j+2=k+q)(hd:l+2=q+r)(A:H i)(B:H j)(D:H l):
 (sphereTriple k q r:ℂ)*physicalSPOTri N k i j l A B D=
 multiJoinedWick k (unitColor N i) (unitColor N j) (unitColor N l)*
 (∫s:S,eval (real6 s) A.val.val*eval (real6 s) B.val.val*eval (real6 s) D.val.val ∂angular):=by
 have HS:=unitColor_hom N i
 have HF:=unitColor_hom N j
 rw [ha] at HS
 rw [hb] at HF
 have E:=full_packets_local k q r _ _ (unitColor N l) HS HF (rep i A) (rep j B) (rep l D)
 rw [←ha,←hb,←hd,rep_read,rep_read,rep_read] at E
 exact E

def coupling(N k q r i j l:ℕ):ℂ:=
 multiJoinedWick k (unitColor N i) (unitColor N j) (unitColor N l)/(sphereTriple k q r:ℂ)

def projectedOutput(N k q r i j l:ℕ)(A:H i)(B:H j):Poly (Axis×(Fin N×Fin N)):=
 C (coupling N k q r i j l)*actualSPO N l (angularProduct l i j A B)

theorem actual_projected_point(N k q r i j l:ℕ)(ha:i+2=k+r)(hb:j+2=k+q)(hd:l+2=q+r)
 (hN:l+2≤N)(A:H i)(B:H j)(s:S):
 Gaussian.inner (pointOp N l s) (projectedOutput N k q r i j l A B)=
 physicalSPOTri N k i j l A B (conjugateH l (pointH l s)):=by
 unfold projectedOutput pointOp
 rw [WickReal.Frame.inner_scalarR,finite_rank_harmonic_isometry hN]
 simp_rw [point_read]
 rw [projector_all_degrees _ _ _ _ (angularProduct l i j A B).val.property
  (show lap (angularProduct l i j A B).val.val=0 from congrArg Subtype.val (angularProduct l i j A B).property),if_pos rfl,angularProduct_read]
 have E:=physical_normalized_angular N k q r i j l ha hb hd A B (conjugateH l (pointH l s))
 simp_rw [conjugate_read,point_read,show ∀a b c:ℂ,a*b*c=c*(a*b) from fun a b c=>by ring] at E
 have Z:(sphereTriple k q r:ℂ)≠0:=by
  have P:0<sphereTriple k q r:=by unfold sphereTriple magnitude;positivity
  exact_mod_cast P.ne'
 unfold coupling
 apply (mul_left_cancel₀ Z)
 rw [E]
 field_simp [Z]

#print axioms unitColor_packet
#print axioms actual_projected_point
end AdS5CFT4.Protected.ThreeEdgeAngular
