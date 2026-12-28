import AdS5CFT4.Gauge.TensorMomentumConnection
/-! Actual transverse fibre Ricci and original Fourier tensor equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Moduli.Black AdS5CFT4.Gauge.HotShear
open Ix
/-- ∂zΓ^z_{ii}, i=0,1; the z metric itself is untouched. -/
def zDerivative (P:JetZ) (i:Fin 3):ℝ:=
  -spaceG P.toJet i/spaceG P.toJet 2*(2*uz P i^2+uzz P i)
def zFibreRic (P:JetZ) (i:Fin 3):ℝ:=
  (dGammaFibre P.toJet i+zDerivative P i+sum5 fun a=>sum5 fun b=>
    zConnection P a (x i) (x i)*zConnection P b a b-
    zConnection P b (x i) a*zConnection P a (x i) b)/(spaceG P.toJet i)
/-- For the two directions transverse to momentum, all z-gradient-square
terms cancel against actual connection self-contractions. -/
theorem transverse_ricci (P:JetZ) (hL:0<P.L) (hr:0<P.r) (i:Fin 2):
    zFibreRic P i.castSucc=fibreRic P.toJet i.castSucc-uzz P i.castSucc/spaceG P.toJet 2:=by
  have ng (l:Fin 3):spaceG P.toJet l≠0:=by unfold spaceG;positivity
  unfold zFibreRic fibreRic
  simp only [z_connection P hL hr,connection_expansion P.toJet hL hr]
  fin_cases i <;>norm_num [zDerivative,zCorrection,symb,sum5,Fin.sum_univ_three,uz,uzz,σ] <;>field_simp [ng] <;>ring
theorem tensor_original_equation (P:JetZ) (hL:0<P.L) (hr:0<P.r):
    zFibreRic P 0-zFibreRic P 1=-(wave P.toJet+(P.L/P.r)^2*P.zz2):=by
  have h0:=transverse_ricci P hL hr 0
  have h1:=transverse_ricci P hL hr 1
  norm_num at h0 h1
  rw [h0,h1]
  have D:=fibre_anisotropy P.toJet hL hr
  have G:spaceG P.toJet 2=(P.r/P.L)^2:=by norm_num [spaceG,σ]
  rw [G]
  norm_num [uzz,σ]
  field_simp [hr.ne',hL.ne']
  linear_combination (2*P.r^2)*D
#print axioms z_connection
#print axioms tensor_original_equation
end AdS5CFT4.Gauge.TensorMomentum

