import AdS5CFT4.Protected.RoundFiveHarmonicFischer
import AdS5CFT4.Protected.S5HighestWeight
/-! Genuine complete homogeneous scalar harmonic space at each
degree k≥2. The earlier SO(6) traceless dual-tensor dimension
is not simply assumed to be the restriction spectrum. Instead
the actual Cartesian Laplacian is surjective onto the lower
homogeneous space by positive measured Gaussian Fischer
adjoint, rank-nullity, and a real round S5 restriction norm
that rules out an additional null kernel on the sphere.
This counts the harmonic polynomial sector; it is not an
input proving higher-dimensional spacetime is forced by SYM. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Spectral
open KK.Polarization MixedExchange RoundFive MvPolynomial Finset
open scoped BigOperators ComplexConjugate
open MeasureTheory
def homogeneousLap(k:ℕ):Shell (k+2)→ₗ[ℂ]Shell k where
 toFun p:=⟨lap p.val,lap_hom k p.val p.property⟩
 map_add' p q:=Subtype.ext (lap.map_add p.val q.val)
 map_smul' c p:=Subtype.ext (lap.map_smul c p.val)
def Harmonic(k:ℕ):Submodule ℂ (Shell (k+2)):=(homogeneousLap k).ker
def radialLap(k:ℕ):Shell k→ₗ[ℂ]Shell k:=(homogeneousLap k).comp (metricInsert k)
lemma radialLap_read(k:ℕ)(p:Shell k):
 (radialLap k p:P)=lap (radiusSq*(p:P)):=by unfold radialLap homogeneousLap metricInsert;change lap (p.val*radiusSq)=_;rw [mul_comm]
lemma radialLap_trivial(k:ℕ)(p:Shell k)(h:radialLap k p=0):p=0:=by
 have E:lap (radiusSq*(p:P))=0:=by rw [←radialLap_read,h];rfl
 have D:Gaussian.inner (radiusSq*(p:P)) (radiusSq*(p:P))=0:=by
   rw [lap_adj,E];unfold Gaussian.inner;simp
 have Z:radiusSq*(p:P)=0:=(Gaussian.inner_self_zero_iff _).mp D
 apply Subtype.ext
 exact (mul_eq_zero.mp Z).resolve_left radiusSq_ne
theorem radialLap_injective(k:ℕ):Function.Injective (radialLap k):=by
 intro p q h
 have E:radialLap k (p-q)=0:=by rw [map_sub,h,sub_self]
 exact sub_eq_zero.mp (radialLap_trivial k _ E)
lemma shell_finite(k:ℕ):Module.Finite ℂ (Shell k):=
 Module.finite_of_finrank_pos (by rw [shell_rank];exact Nat.choose_pos (by omega))
theorem actual_Lap_surjective(k:ℕ):Function.Surjective (homogeneousLap k):=by
 letI:=shell_finite k
 have H:Function.Surjective (radialLap k):=LinearMap.injective_iff_surjective.mp (radialLap_injective k)
 intro p
 obtain ⟨q,hq⟩:=H p
 exact ⟨metricInsert k q,hq⟩
theorem actual_harmonic_rank(k:ℕ):
 Module.finrank ℂ (Harmonic k)+(k+5).choose 5=(k+7).choose 5:=by
 letI:=shell_finite (k+2)
 have H:=(homogeneousLap k).finrank_range_add_finrank_ker
 rw [LinearMap.range_eq_top.mpr (actual_Lap_surjective k),finrank_top,shell_rank,shell_rank,show k+2+5=k+7 by omega] at H
 unfold Harmonic
 omega
theorem true_same_traceless_count(k:ℕ):
 Module.finrank ℂ (Harmonic k)=Module.finrank ℂ (tracelessTensors k):=by
 have A:=actual_harmonic_rank k
 have B:=tensor_rank_add k
 omega
theorem true_harmonic_multiplicity(k:ℕ):
 12*(Module.finrank ℂ (Harmonic k):ℚ)=((k:ℚ)+3)*(k+4)^2*(k+5):=by rw [true_same_traceless_count,SO6_multiplicity]
def angularField(k:ℕ)(p:Harmonic k):RoundFive.S→ℂ:=fun s=>eval (real6 s) p.val.val
lemma harmonic_jet(k:ℕ)(p:Harmonic k):lap p.val.val=0:=by
 have A:homogeneousLap k p.val=0:=p.property
 exact congrArg Subtype.val A
theorem literal_angular_casimir(k:ℕ)(p:Harmonic k):
 AdS4CFT3.AngularCasimir.sphereCasimir p.val.val=((k:P)+2)*((k:P)+6)*p.val.val:=by
 have H:AdS4CFT3.AngularCasimir.flatLaplacian p.val.val=0:=by
   have E:=harmonic_jet k p
   rw [dlap] at E
   exact E
 rw [AdS4CFT3.AngularCasimir.sphereCasimir_harmonic_homogeneous (k+2) _ H p.val.property]
 simp only [Fintype.card_fin,Nat.cast_ofNat,Nat.cast_add]
 ring
theorem actual_restriction_nonzero(k:ℕ)(p:Harmonic k)(hp:p≠0):angularField k p≠0:=by
 intro E
 have H:=RoundFive.GeneralMoment.measured_harmonic (k+2) p.val.val p.val.val p.val.property p.val.property (harmonic_jet k p)
 have F(s:RoundFive.S):eval (real6 s) p.val.val=0:=congrFun E s
 simp_rw [F,map_zero,zero_mul,integral_zero] at H
 have M:(RoundFive.GeneralMoment.harmonicScale (k+2):ℂ)≠0:=by
   unfold RoundFive.GeneralMoment.harmonicScale
   exact_mod_cast (show 2*Real.pi^3/((2:ℝ)^(k+2)*((k+2+2).factorial:ℝ))≠0 by positivity)
 have A:Gaussian.inner p.val.val p.val.val=0:=(mul_eq_zero.mp H.symm).resolve_left M
 have Z: p.val.val=0:=(Gaussian.inner_self_zero_iff _).mp A
 exact hp (Subtype.ext (Subtype.ext Z))
def angularRead(k:ℕ):Harmonic k→ₗ[ℂ](RoundFive.S→ℂ) where
 toFun:=angularField k
 map_add' p q:=by ext s;unfold angularField;simp
 map_smul' c p:=by ext s;unfold angularField;simp
theorem restriction_injective(k:ℕ):Function.Injective (angularRead k):=by
 intro p q E
 have H:angularRead k (p-q)=0:=by
   calc _=angularRead k p-angularRead k q:=(angularRead k).map_sub p q
        _=0:=sub_eq_zero.mpr E
 by_contra h
 exact actual_restriction_nonzero k (p-q) (sub_ne_zero.mpr h) H
theorem measured_spherical_eigenspace_rank(k:ℕ):
 Module.finrank ℂ (LinearMap.range (angularRead k))=Module.finrank ℂ (Harmonic k):=
 (LinearEquiv.ofInjective (angularRead k) (restriction_injective k)).finrank_eq.symm
end AdS5CFT4.Protected.S5Spectral
#print axioms AdS5CFT4.Protected.S5Spectral.actual_Lap_surjective
#print axioms AdS5CFT4.Protected.S5Spectral.true_harmonic_multiplicity
#print axioms AdS5CFT4.Protected.S5Spectral.literal_angular_casimir
#print axioms AdS5CFT4.Protected.S5Spectral.measured_spherical_eigenspace_rank
