import AdS5CFT4.Moduli.CoulombThresholdCenterTensor
import AdS5CFT4.Moduli.CoulombThresholdBrane
/-! Absolute physical D3 center-coordinate normalization of the full
affine covariance tensor, as independently fixed by the prior
stretched F1 mass dictionary. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open StaticForce MultiPhoton Matrix Finset
open scoped BigOperators
def actualD3Coordinates{N:ℕ}(α g:ℝ)(x:Positions N):Positions N:=fun a I=>
 centerD3 α g x a I
theorem actual_D3_coordinate_scale{N:ℕ}(α g:ℝ)(x:Positions N)(a:Fin N)(I:Fin 6):
 actualD3Coordinates α g x a I=stringScale α*(g*x a I):=by
 rfl
theorem centered_tensor_scale{N:ℕ}(k:ℝ)(x:Positions N):
 centeredTensor (fun a I=>k*x a I)=k^2 • centeredTensor x:=by
 ext I J
 unfold centeredTensor
 change (N:ℝ)*(∑a:Fin N,k*x a I*(k*x a J))-
   (∑a:Fin N,k*x a I)*(∑a:Fin N,k*x a J)=
   k^2*((N:ℝ)*(∑a:Fin N,x a I*x a J)-(∑a:Fin N,x a I)*(∑a:Fin N,x a J))
 have E(a:Fin N):k*x a I*(k*x a J)=k^2*(x a I*x a J):=by ring
 simp_rw [E,←mul_sum]
 ring
theorem actual_D3_tensor_scale{N:ℕ}(α g:ℝ)(x:Positions N):
 centeredTensor (actualD3Coordinates α g x)=stringScale α^2 • (g^2 • centeredTensor x):=by
 have E:actualD3Coordinates α g x=fun a I=>(stringScale α*g)*x a I:=by
  funext a I;rw [actual_D3_coordinate_scale];ring
 rw [E,centered_tensor_scale,mul_pow,smul_smul]
theorem actual_spectrum_physical_D3_tensor{N M:ℕ}(α:ℝ){g h:ℝ}(gp:0<g)(hp:0<h)
 (x:Positions N)(y:Positions M)
 (sx:∀r:RootPair N,rootD x r≠0)(sy:∀r:RootPair M,rootD y r≠0)
 (B:RootPair N→FullScalarFrame)(C:RootPair M→FullScalarFrame)
 (hB:framesAdapted x B)(hC:framesAdapted y C)(c d:RealSix→ℝ)
 (E:∀u:RealSix,∀s>0,polarizedSpectrum g x B u (c u) s=polarizedSpectrum h y C u (d u) s):
 centeredTensor (actualD3Coordinates α g x)=centeredTensor (actualD3Coordinates α h y):=by
 rw [actual_D3_tensor_scale,actual_D3_tensor_scale,
   actual_spectral_center_covariance gp hp x y sx sy B C hB hC c d E]
#print axioms actual_D3_tensor_scale
#print axioms actual_spectrum_physical_D3_tensor
end AdS5CFT4.Moduli.CoulombThreshold
