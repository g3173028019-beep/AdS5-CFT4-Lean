import AdS5CFT4.Moduli.TenS5ChiralE6CubicDWeights
import AdS5CFT4.Moduli.TenS5ChiralE6CubicPreserve
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Finset Real ChiralTTGeometry
open scoped Matrix BigOperators
lemma actual_d_weighted(d:Vec)(tp:∀i,0<d i)(dt:∏i:Axis,d i=1)(i j k:Idx):dR i j k*Dweight d i*Dweight d j*Dweight d k=dR i j k:=by
 by_cases H:dSymbolZ i j k=0
 · simp [dR,H]
 · calc _=dR i j k*(Dweight d i*Dweight d j*Dweight d k):=by ring
        _=_:=by rw [actual_nonzero_Dweights d tp dt i j k H,mul_one]
lemma actual_d_invWeighted(d:Vec)(tp:∀i,0<d i)(dt:∏i:Axis,d i=1)(i j k:Idx):dR i j k*(Dweight d i)⁻¹*(Dweight d j)⁻¹*(Dweight d k)⁻¹=dR i j k:=by
 by_cases H:dSymbolZ i j k=0
 · simp [dR,H]
 · have E: (Dweight d i)⁻¹*(Dweight d j)⁻¹*(Dweight d k)⁻¹=1:=by
     have P:=actual_nonzero_Dweights d tp dt i j k H
     calc _=(Dweight d i*Dweight d j*Dweight d k)⁻¹:=by field_simp [(actual_Dpos d i).ne',(actual_Dpos d j).ne',(actual_Dpos d k).ne'] <;>ring
          _=_:=by rw [P,inv_one]
   calc _=dR i j k*((Dweight d i)⁻¹*(Dweight d j)⁻¹*(Dweight d k)⁻¹):=by ring
        _=_:=by rw [E,mul_one]
/-- Literal M=D A D contraction, using true cubic slot weight
support rather than asserting an unverified coset product identity. -/
theorem actual_scaled_Dtransform(w:Idx→ℝ)(A:M27)(H:∀i j k,dR i j k*w i*w j*w k=dR i j k)(i j k:Idx):transformedD (diagonal w*A*diagonal w) i j k=w i*w j*w k*transformedD A i j k:=by
 unfold transformedD
 simp only [Matrix.mul_diagonal,Matrix.diagonal_mul]
 simp_rw [Finset.sum_mul,Finset.mul_sum]
 apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _;apply sum_congr rfl;intro z _
 calc _=(dR u v z*w u*w v*w z)*(A z k*A v j*A u i)*(w i*w j*w k):=by ring
      _=_:=by rw [H];ring
/-- Full actual selected anisotropic upper/lower BHS coset paths
preserve the physical cubic, with real det-one D and finite χ. -/
theorem actual_upper_preserves_d(d:Vec)(tp:∀i,0<d i)(dt:∏i:Axis,d i=1)(χ:ℝ)(i j k:Idx):transformedPhysicalD (upper d χ) i j k=physicalD i j k:=by
 rw [actual_physical_d_read];unfold upper Dmat
 rw [actual_scaled_Dtransform (Dweight d) _ (actual_d_weighted d tp dt),actual_boost_preserves_d]
 have E:Dweight d i*Dweight d j*Dweight d k*dR i j k=dR i j k:=by
   calc
     _=dR i j k*Dweight d i*Dweight d j*Dweight d k:=by ring
     _=_:=actual_d_weighted d tp dt i j k
 rw [E];rfl
theorem actual_lower_preserves_d(d:Vec)(tp:∀i,0<d i)(dt:∏i:Axis,d i=1)(χ:ℝ)(i j k:Idx):transformedPhysicalD (lower d χ) i j k=physicalD i j k:=by
 rw [actual_physical_d_read];unfold lower Dinv
 rw [actual_scaled_Dtransform (fun n=>(Dweight d n)⁻¹) _ (actual_d_invWeighted d tp dt),actual_boost_preserves_d]
 have E:(Dweight d i)⁻¹*(Dweight d j)⁻¹*(Dweight d k)⁻¹*dR i j k=dR i j k:=by
   calc
     _=dR i j k*(Dweight d i)⁻¹*(Dweight d j)⁻¹*(Dweight d k)⁻¹:=by ring
     _=_:=actual_d_invWeighted d tp dt i j k
 rw [E];rfl
#print axioms actual_scaled_Dtransform
#print axioms actual_upper_preserves_d
#print axioms actual_lower_preserves_d
end AdS5CFT4.Moduli.ChiralE6
