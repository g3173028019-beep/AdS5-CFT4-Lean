import AdS5CFT4.Protected.FiniteColorPlanarEigenResidual
import Mathlib.Analysis.Matrix.Spectrum
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset Matrix WithLp
open AdS5CFT4.SUSY.FullMixed (Label H scalarPairDensity scalarCoeffCap)
open scoped Classical BigOperators InnerProductSpace
/-- Parseval with actual Hermitian eigenbasis, keeping nonzero spectral overlap. -/
theorem measured_hermitian_residual_witness {I:Type*}[Fintype I][DecidableEq I](M:Matrix I I ℂ)(hM:M.IsHermitian)(x:EuclideanSpace ℂ I)(X:x≠0)(e eps:ℝ)
 (B:‖M.toEuclideanLin x-(e:ℂ)•x‖^2≤eps^2*‖x‖^2):
 ∃i:I,inner ℂ (hM.eigenvectorBasis i) x≠0∧(hM.eigenvalues i-e)^2≤eps^2:=by
 let b:=hM.eigenvectorBasis
 let w:=M.toEuclideanLin x-(e:ℂ)•x
 have S:=Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
 have Ev(i:I):M.toEuclideanLin (b i)=(hM.eigenvalues i:ℂ)•b i:=by
   apply PiLp.ext;intro j
   have E:=congrFun (hM.mulVec_eigenvectorBasis i) j
   change ((M*ᵥ⇑(b i)) j)=(hM.eigenvalues i:ℝ)•b i j at E
   change ((M*ᵥ⇑(b i)) j)=(hM.eigenvalues i:ℂ)*b i j
   rw [Complex.real_smul] at E;exact E
 have coef (i:I):inner ℂ (b i) w=(((hM.eigenvalues i-e):ℝ):ℂ)*inner ℂ (b i) x:=by
   unfold w
   rw [inner_sub_right,←S (b i) x,Ev i,inner_smul_left,inner_smul_right]
   simp only [Complex.star_def,Complex.conj_ofReal,Complex.ofReal_sub];ring
 have PX:=b.sum_sq_norm_inner_right x
 have PW:=b.sum_sq_norm_inner_right w
 simp_rw [coef,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at PW
 have E0:∃i:I,inner ℂ (b i) x≠0:=by
   by_contra! Z
   have E:(∑i:I,‖inner ℂ (b i) x‖^2)=0:=sum_eq_zero (fun i _=>by rw [Z i];simp)
   rw [E] at PX
   linarith [pow_pos (norm_pos_iff.mpr X) 2]
 change ∃i:I,inner ℂ (b i) x≠0∧(hM.eigenvalues i-e)^2≤eps^2
 by_contra! H
 have LT:(∑i:I,eps^2*‖inner ℂ (b i) x‖^2)<∑i:I,(hM.eigenvalues i-e)^2*‖inner ℂ (b i) x‖^2:=by
   apply sum_lt_sum
   · intro i _;by_cases A:inner ℂ (b i) x=0
     · simp [A]
     · exact mul_le_mul_of_nonneg_right (H i A).le (sq_nonneg _)
   · obtain ⟨i,A⟩:=E0
     exact ⟨i,mem_univ _,mul_lt_mul_of_pos_right (H i A) (pow_pos (norm_pos_iff.mpr A) 2)⟩
 rw [←mul_sum,PX,PW] at LT
 exact (not_lt_of_ge B) LT
variable {K N m:ℕ}
theorem actual_physical_spectral_enclosure(hN:0<N)(hr:rowRatio N (m+2)<2)(a:Fin (m+2)→Label K 0)(v:P (m+2)→ℂ)(e:ℝ)
 (V:scalarFockPacket N a v≠0)(E:H (scalarPairDensity K) (scalarFockPacket N a v)=(e:ℂ)•scalarFockPacket N a v):
 ∃μ:ℝ,(μ-e)^2≤(scalarCoeffCap m/(N:ℝ))^2∧∃u:P (m+2)→ℂ,orbitInvariant a u∧scalarFockPacket N a u≠0∧canonicalScalarPlanar N a u=(μ:ℂ)•scalarFockPacket N a u:=by
 obtain ⟨w,W0,WI,WF,WR⟩:=actual_physical_eigen_canonical hN hr a v e V E
 let M:=canonicalPlanarMatrix a
 have hM:M.IsHermitian:=actual_canonical_matrix_hermitian a
 let x:EuclideanSpace ℂ (P (m+2)):=WithLp.toLp 2 w
 have X:x≠0:=by
   intro X0;apply W0;funext j
   have J:=congrArg (fun t:EuclideanSpace ℂ (P (m+2))=>t j) X0
   simpa [x] using J
 have B:‖M.toEuclideanLin x-(e:ℂ)•x‖^2≤(scalarCoeffCap m/(N:ℝ))^2*‖x‖^2:=by
   simp only [PiLp.norm_sq_eq_of_L2]
   change eNormSq (canonicalPlanarMatrix a*ᵥw-(e:ℂ)•w)≤(scalarCoeffCap m/(N:ℝ))^2*eNormSq w
   exact WR
 obtain ⟨i,I0,D⟩:=measured_hermitian_residual_witness M hM x X e (scalarCoeffCap m/(N:ℝ)) B
 let y:P (m+2)→ℂ:=⇑(hM.eigenvectorBasis i)
 let u:=orbitCoefficientMatrix a*ᵥy
 have UI:orbitInvariant a u:=by unfold u;rw [actual_orbit_matrix_read];exact actual_average_invariant a y
 have AX:(orbitCoefficientMatrix a).toEuclideanLin x=x:=by
   apply PiLp.ext;intro j
   change (orbitCoefficientMatrix a*ᵥw) j=w j
   rw [actual_orbit_matrix_read,actual_average_fixed a w WI]
 have U0:u≠0:=by
   intro U
   have Y0:(orbitCoefficientMatrix a).toEuclideanLin (hM.eigenvectorBasis i)=0:=by
     apply PiLp.ext;intro j;change u j=0;exact congrFun U j
   have Q:=(Matrix.isSymmetric_toEuclideanLin_iff.mpr (actual_orbit_matrix_hermitian a)) (hM.eigenvectorBasis i) x
   rw [Y0,AX,inner_zero_left] at Q
   exact I0 Q.symm
 have UF:scalarFockPacket N a u≠0:=by
   intro F0
   have Z:=(actual_scalar_fock_kernel hN hr a u).mp F0
   rw [actual_average_fixed a u UI] at Z;exact U0 Z
 have Y:M*ᵥy=(hM.eigenvalues i:ℂ)•y:=by
   funext j
   have J:=congrFun (hM.mulVec_eigenvectorBasis i) j
   change (M*ᵥy) j=(hM.eigenvalues i:ℝ)•y j at J
   change (M*ᵥy) j=(hM.eigenvalues i:ℂ)*y j
   rw [Complex.real_smul] at J;exact J
 have Ueig:M*ᵥu=(hM.eigenvalues i:ℂ)•u:=by
   unfold u
   rw [Matrix.mulVec_mulVec,show M*orbitCoefficientMatrix a=M from actual_canonical_matrix_right a]
   rw [←Matrix.mulVec_smul,←Y,Matrix.mulVec_mulVec,show orbitCoefficientMatrix a*M=M from actual_canonical_matrix_left a]
 refine ⟨hM.eigenvalues i,D,u,UI,UF,?_⟩
 have P:canonicalScalarPlanar N a u=scalarFockPacket N a (M*ᵥu):=by
   unfold M canonicalScalarPlanar
   rw [actual_canonical_matrix_read,actual_scalar_fock_average]
 rw [P,Ueig,scalar_fock_smul]
#print axioms measured_hermitian_residual_witness
#print axioms actual_physical_spectral_enclosure
end AdS5CFT4.Protected.MultiFlavorJM
