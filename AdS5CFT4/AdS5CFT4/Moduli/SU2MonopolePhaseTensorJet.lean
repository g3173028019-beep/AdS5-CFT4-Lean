import AdS5CFT4.Moduli.SU2MonopolePhaseGauss
/-! The selected reduced PS tensor really has the angular and
radial Cartesian derivative used in the Gauss calculation.
The old pending identification of D_iPhi from the original
spatial A,Phi profile is not assumed in this independent step. -/
noncomputable section
namespace AdS5CFT4.Moduli.SU2Monopole.Phase
open Real
open AdS5CFT4.Moduli.D3BornInfeld (Vec cross)
open scoped BigOperators

def tensorField(v:ℝ)(x:Vec)(i:Fin 3):Vec:=
    radialTensor (normal x) (radialA v (radius x)) (radialC v (radius x)) i

theorem selected_tensor_jet {v:ℝ}(vp:0<v){x:Vec}(xp:x≠0)(i j a:Fin 3):
    HasDerivAt (fun t=>tensorField v (coordinate x i t) j a)
      (tensorJet (normal x) (radialA v (radius x)) (radialC v (radius x))
        (radialAp v (radius x)) (radialCp v (radius x)) (radius x) i j a) 0:=by
  let r:=radius x
  have rp:0<r:=radius_pos xp
  have HA:HasDerivAt (radialA v) (radialAp v r) (radius (coordinate x i 0)):=by
    rw [coordinate_zero];exact radial_A_derivative vp rp
  have HC:HasDerivAt (radialC v) (radialCp v r) (radius (coordinate x i 0)):=by
    rw [coordinate_zero];exact radial_C_derivative vp rp
  have A:=HA.comp 0 (actual_radius_jet xp i)
  have C:=HC.comp 0 (actual_radius_jet xp i)
  have N:=(actual_normal_jet xp i j).fun_mul (actual_normal_jet xp i a)
  have H:HasDerivAt (fun t=>δ j a-normal (coordinate x i t) j*normal (coordinate x i t) a)
      (-( (δ i j-normal x i*normal x j)/r*normal (coordinate x i 0) a+
        normal (coordinate x i 0) j*((δ i a-normal x i*normal x a)/r))) 0:=by
    exact N.const_sub _
  have R:HasDerivAt
    (fun t=>radialA v (radius (coordinate x i t))*
      (normal (coordinate x i t) j*normal (coordinate x i t) a)+
      radialC v (radius (coordinate x i t))*
      (δ j a-normal (coordinate x i t) j*normal (coordinate x i t) a))
    _ 0:=(A.fun_mul N).fun_add (C.fun_mul H)
  apply R.congr_deriv
  simp only [Function.comp_def,coordinate_zero,tensorJet,normalDerivative,nJet]
  unfold r
  ring

theorem selected_tensor_actual_div {v:ℝ}(vp:0<v){x:Vec}(xp:x≠0)(a:Fin 3):
    (∑i:Fin 3, (deriv (fun t=>tensorField v (coordinate x i t) i a) 0+
      cross (actualA (PSK v) x i) (tensorField v x i) a))=0:=by
  simp_rw [(selected_tensor_jet vp xp _ _ _).deriv]
  change covDivergence (normal x) (gaugeProfile (PSK v) (radius x))
    (radialA v (radius x)) (radialC v (radius x)) (radialAp v (radius x))
      (radialCp v (radius x)) (radius x) a=0
  exact true_PS_reduced_Gauss (radius_pos xp) _ (normalized xp) _

#print axioms selected_tensor_jet
#print axioms selected_tensor_actual_div
end AdS5CFT4.Moduli.SU2Monopole.Phase
