import AdS5CFT4.Moduli.CoulombThresholdPolarRead
import AdS5CFT4.Moduli.CoulombDistanceHomometric
/-! The previously certified collinear homometric SU(6) vacua also
have identical *all-polarization* selected Gaussian pair spectra.
Their failure of distance-matrix permutation is already independently
certified; measuring a root direction does not label its endpoints. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open StaticForce DistanceGeometry MultiPhoton Finset Real
open scoped BigOperators
lemma line_root_vector(p:Fin 6→ℝ)(r:RootPair 6):
 rootD (lineVac p) r=fun I=>if I=0 then p r.val.1-p r.val.2 else 0:=by
 ext I
 unfold rootD displacement lineVac
 by_cases h:I=0 <;>simp [h]
lemma line_root_nonzero(p:Fin 6→ℝ)(hp:Function.Injective p)(r:RootPair 6):
 rootD (lineVac p) r≠0:=by
 intro H
 have E:=congrFun H (0:Fin 6)
 rw [line_root_vector] at E
 simp only [if_true,Pi.zero_apply,sub_eq_zero] at E
 exact r.property.ne (hp E)
lemma actual_line_weight(p:Fin 6→ℝ)(r:RootPair 6)(h:rootD (lineVac p) r≠0)(u:RealSix):
 transverseWeight (rootD (lineVac p) r) u=(massSq u-u 0 ^2)^2:=by
 let c:=p r.val.1-p r.val.2
 have C:c≠0:=by
  intro H
  apply h
  rw [line_root_vector]
  funext I;change (if I=0 then c else 0)=0
  simp [H]
 have Q:massSq (rootD (lineVac p) r)=c^2:=by
  rw [line_root_vector]
  simp [massSq,c,ite_pow]
 have E:dot (unitD (rootD (lineVac p) r)) u=(c/|c|)*u 0:=by
  unfold unitD dot
  rw [Q,Real.sqrt_sq_eq_abs,line_root_vector]
  simp [c,ite_div,ite_mul]
 rw [transverseWeight_formula h,E,mul_pow,div_pow,sq_abs,div_self (pow_ne_zero _ C),one_mul]
def linePairEmbedding:RootPair 6↪Fin 6×Fin 6:=⟨Subtype.val,Subtype.val_injective⟩
lemma actual_pairs_finset:(univ:Finset (RootPair 6)).map linePairEmbedding=unorderedPairs.toFinset:=by
 ext ab
 rw [List.mem_toFinset,unorderedPairs_complete]
 constructor
 · intro H
   obtain ⟨r,_,E⟩:=mem_map.mp H
   rw [←E]
   exact r.property
 · intro H
   exact mem_map.mpr ⟨⟨ab,H⟩,mem_univ _,rfl⟩
theorem actual_line_spectral_sum(p:Fin 6→ℝ)(s:ℝ):
 (∑r:RootPair 6,threshold (rootMass 1 (lineVac p) r) s)=
 ((massRead p).map (fun m=>threshold m s)).sum:=by
 have H:(∑r:RootPair 6,threshold (rootMass 1 (lineVac p) r) s)=
    ∑ab∈(univ:Finset (RootPair 6)).map linePairEmbedding,
      threshold (physicalMass 1 (lineVac p) ab.1 ab.2) s:=by
  rw [sum_map]
  rfl
 rw [H,actual_pairs_finset]
 unfold massRead
 rw [List.map_map,List.sum_toFinset _ unorderedPairs_unique]
 rfl
theorem line_weight_spectrum(p:Fin 6→ℝ)(sep:∀r:RootPair 6,rootD (lineVac p) r≠0)
 (B:RootPair 6→FullScalarFrame)(hB:framesAdapted (lineVac p) B)(u:RealSix)(c s:ℝ):
 polarizedSpectrum 1 (lineVac p) B u c s=c+(massSq u-u 0^2)^2*((massRead p).map (fun m=>threshold m s)).sum:=by
 rw [actual_polarized_spectrum 1 (lineVac p) sep B hB]
 unfold weightedSpectrum
 have H(r:RootPair 6):transverseWeight (rootD (lineVac p) r) u=(massSq u-u 0^2)^2:=actual_line_weight p r (sep r) u
 simp_rw [H]
 rw [←mul_sum,actual_line_spectral_sum]
theorem homometric_polarized_spectra
 (aInjective:Function.Injective aLine)(bInjective:Function.Injective bLine)
 (B C:RootPair 6→FullScalarFrame)(hB:framesAdapted (lineVac aLine) B)
 (hC:framesAdapted (lineVac bLine) C)(u:RealSix)(c s:ℝ):
 polarizedSpectrum 1 (lineVac aLine) B u c s=polarizedSpectrum 1 (lineVac bLine) C u c s:=by
 rw [line_weight_spectrum aLine (line_root_nonzero aLine aInjective) B hB,
   line_weight_spectrum bLine (line_root_nonzero bLine bInjective) C hC]
 rw [(identical_unlabelled_masses.map (fun m=>threshold m s)).sum_eq]
theorem lineA_injective:Function.Injective aLine:=by
 intro a b E
 fin_cases a <;>fin_cases b <;>norm_num [aLine] at E <;>rfl
theorem lineB_injective:Function.Injective bLine:=by
 intro a b E
 fin_cases a <;>fin_cases b <;>norm_num [bLine] at E <;>rfl
theorem actual_homometric_polarized_pair:
 ∃B C:RootPair 6→FullScalarFrame, framesAdapted (lineVac aLine) B ∧
  framesAdapted (lineVac bLine) C ∧
  (∀u:RealSix,∀c s,polarizedSpectrum 1 (lineVac aLine) B u c s=
      polarizedSpectrum 1 (lineVac bLine) C u c s) ∧
  ¬∃ σ:Equiv.Perm (Fin 6),∀a b:Fin 6,
    physicalMass 1 (lineVac aLine) a b=physicalMass 1 (lineVac bLine) (σ a) (σ b):=by
 obtain ⟨B,hB⟩:=actual_frames_exist (lineVac aLine) (line_root_nonzero aLine lineA_injective)
 obtain ⟨C,hC⟩:=actual_frames_exist (lineVac bLine) (line_root_nonzero bLine lineB_injective)
 exact ⟨B,C,hB,hC,homometric_polarized_spectra lineA_injective lineB_injective B C hB hC,no_relabelled_distance_match⟩
#print axioms actual_line_weight
#print axioms actual_homometric_polarized_pair
end AdS5CFT4.Moduli.CoulombThreshold
