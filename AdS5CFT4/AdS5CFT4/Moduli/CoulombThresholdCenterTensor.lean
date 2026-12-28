import AdS5CFT4.Moduli.CoulombThresholdNormalTensor
import AdS5CFT4.Moduli.CoulombThresholdCenter
import AdS5CFT4.Moduli.CoulombThresholdCuspMoment
import Mathlib.LinearAlgebra.Matrix.Rank
/-! Recover the full center-relative Cartesian second-moment matrix,
not merely its trace. The physical massive W-normal tensor equals
the Gram of actual unordered root displacements. The rank is the
dimension of the vacuum's affine displacement span. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open StaticForce MultiPhoton Matrix Finset Real
open scoped BigOperators
def centeredTensor{N:ℕ}(x:Positions N):Matrix (Fin 6) (Fin 6) ℝ:=fun I J=>
  (N:ℝ)*(∑a:Fin N,x a I*x a J)-(∑a:Fin N,x a I)*(∑a:Fin N,x a J)
def rootDisplacementMatrix{N:ℕ}(x:Positions N):Matrix (RootPair N) (Fin 6) ℝ:=fun r I=>rootD x r I
lemma ordered_two_coordinate_sum{N:ℕ}(f h:Fin N→ℝ):
 (∑a:Fin N,∑b:Fin N,(f a-f b)*(h a-h b))=
  2*((N:ℝ)*(∑a:Fin N,f a*h a)-(∑a:Fin N,f a)*(∑a:Fin N,h a)):=by
 have E(a:Fin N):(∑b:Fin N,(f a-f b)*(h a-h b))=
   N*f a*h a-f a*(∑b,h b)-(∑b,f b)*h a+(∑b,f b*h b):=by
  simp only [sub_mul,mul_sub,sum_sub_distrib,sum_add_distrib,←sum_mul,←mul_sum]
  simp [nsmul_eq_mul]
  ring
 simp_rw [E,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum]
 simp [nsmul_eq_mul]
 have K:(∑a:Fin N,(N:ℝ)*f a*h a)=(N:ℝ)*(∑a:Fin N,f a*h a):=by
  simp only [mul_assoc,←mul_sum]
 rw [K]
 ring
theorem actual_centered_tensor{N:ℕ}(x:Positions N)(I J:Fin 6):
 (∑r:RootPair N,rootD x r I*rootD x r J)=centeredTensor x I J:=by
 have E:=root_double_sum (fun a b=>displacement x a b I*displacement x a b J)
  (fun a b=>by unfold displacement;ring) (fun a=>by simp [displacement])
 have F:=ordered_two_coordinate_sum (fun a:Fin N=>x a I) (fun a:Fin N=>x a J)
 change 2*(∑r:RootPair N,rootD x r I*rootD x r J)=
   ∑a:Fin N,∑b:Fin N,(x a I-x b I)*(x a J-x b J) at E
 unfold centeredTensor
 linarith only [E,F]
theorem actual_mass_normal_component{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N)
 (sep:∀r:RootPair N,rootD x r≠0)(r:RootPair N)(I J:Fin 6):
 (rootMass g x r)^2*unitD (rootD x r) I*unitD (rootD x r) J=
    g^2*rootD x r I*rootD x r J:=by
 have P:0<massSq (rootD x r):=mass_pos (sep r)
 have D:Real.sqrt (massSq (rootD x r))≠0:=(sqrt_pos.mpr P).ne'
 unfold rootMass
 rw [physical_mass_exact gp]
 change (g*sqrt (massSq (rootD x r)))^2*unitD (rootD x r) I*unitD (rootD x r) J=_
 unfold unitD
 field_simp [D] <;>ring
theorem actual_mass_center_tensor{N:ℕ}{g:ℝ}(gp:0<g)(x:Positions N)
 (sep:∀r:RootPair N,rootD x r≠0)(I J:Fin 6):
 normalTensor (rootD x) (fun r=>(rootMass g x r)^2) I J=g^2*centeredTensor x I J:=by
 unfold normalTensor
 simp_rw [actual_mass_normal_component gp x sep]
 simp_rw [mul_assoc,←mul_sum]
 rw [actual_centered_tensor]
theorem actual_tensor_gram{N:ℕ}(x:Positions N):
 centeredTensor x=(rootDisplacementMatrix x)ᵀ*rootDisplacementMatrix x:=by
 ext I J
 rw [←actual_centered_tensor x I J]
 rfl
theorem actual_affine_rank{N:ℕ}(x:Positions N):
 (centeredTensor x).rank=Module.finrank ℝ (Submodule.span ℝ (Set.range (rootD x))) :=by
 rw [actual_tensor_gram,rank_transpose_mul_self,←finrank_span_range_row]
 rfl
def groupMark{N:ℕ}(g:ℝ)(x:Positions N)(S:ℝ)(r:RootPair N):ℝ:=
 if 4*(rootMass g x r)^2=S then 1 else 0
lemma group_quartic_matches{N:ℕ}(g:ℝ)(x:Positions N)(S:ℝ)(u:RealSix):
 weightedQuartic (rootD x) (groupMark g x S) u=
   weightedAt (rootMass g x) (fun r=>transverseWeight (rootD x r) u) S:=by
 unfold weightedQuartic groupMark weightedAt
 apply sum_congr rfl;intro r _
 by_cases H:4*(rootMass g x r)^2=S <;>simp [H]
theorem actual_degenerate_group_tensor{N M:ℕ}(g h:ℝ)(x:Positions N)(y:Positions M)
 (sx:∀r:RootPair N,rootD x r≠0)(sy:∀r:RootPair M,rootD y r≠0)
 (B:RootPair N→FullScalarFrame)(C:RootPair M→FullScalarFrame)
 (hB:framesAdapted x B)(hC:framesAdapted y C)(c d:RealSix→ℝ){S:ℝ}(HS:0<S)
 (E:∀u:RealSix,∀s>0,polarizedSpectrum g x B u (c u) s=polarizedSpectrum h y C u (d u) s)
 (I J:Fin 6):
 normalTensor (rootD x) (groupMark g x S) I J=normalTensor (rootD y) (groupMark h y S) I J:=by
 apply actual_tensor_from_quartic (rootD x) (rootD y) sx sy _ _ _ I J
 intro u
 rw [group_quartic_matches,group_quartic_matches]
 apply unique_weighted_at _ _ _ _ (c u) (d u) _ HS
 intro s S0
 simpa only [actual_polarized_spectrum g x sx B hB,actual_polarized_spectrum h y sy C hC] using E u s S0
theorem actual_spectral_center_covariance{N M:ℕ}{g h:ℝ}(gp:0<g)(hp:0<h)(x:Positions N)(y:Positions M)
 (sx:∀r:RootPair N,rootD x r≠0)(sy:∀r:RootPair M,rootD y r≠0)
 (B:RootPair N→FullScalarFrame)(C:RootPair M→FullScalarFrame)
 (hB:framesAdapted x B)(hC:framesAdapted y C)(c d:RealSix→ℝ)
 (E:∀u:RealSix,∀s>0,polarizedSpectrum g x B u (c u) s=polarizedSpectrum h y C u (d u) s):
 g^2 • centeredTensor x=h^2 • centeredTensor y:=by
 have H:∀u:RealSix,weightedQuartic (rootD x) (fun r=>(rootMass g x r)^2) u=
      weightedQuartic (rootD y) (fun r=>(rootMass h y r)^2) u:=by
  intro u
  exact actual_polarized_moment_eq gp hp x y sx sy B C hB hC u (c u) (d u) (E u)
 ext I J
 have A:=actual_tensor_from_quartic (rootD x) (rootD y) sx sy _ _ H I J
 rw [actual_mass_center_tensor gp x sx,actual_mass_center_tensor hp y sy] at A
 exact A
theorem actual_spectral_affine_rank{N M:ℕ}{g h:ℝ}(gp:0<g)(hp:0<h)(x:Positions N)(y:Positions M)
 (sx:∀r:RootPair N,rootD x r≠0)(sy:∀r:RootPair M,rootD y r≠0)
 (B:RootPair N→FullScalarFrame)(C:RootPair M→FullScalarFrame)
 (hB:framesAdapted x B)(hC:framesAdapted y C)(c d:RealSix→ℝ)
 (E:∀u:RealSix,∀s>0,polarizedSpectrum g x B u (c u) s=polarizedSpectrum h y C u (d u) s):
 Module.finrank ℝ (Submodule.span ℝ (Set.range (rootD x)))=
 Module.finrank ℝ (Submodule.span ℝ (Set.range (rootD y))):=by
 rw [←actual_affine_rank,←actual_affine_rank]
 have H:=congrArg Matrix.rank (actual_spectral_center_covariance gp hp x y sx sy B C hB hC c d E)
 rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ gp.ne')),
     rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ hp.ne'))] at H
 exact H
#print axioms actual_mass_center_tensor
#print axioms actual_affine_rank
#print axioms actual_degenerate_group_tensor
#print axioms actual_spectral_center_covariance
#print axioms actual_spectral_affine_rank
end AdS5CFT4.Moduli.CoulombThreshold
