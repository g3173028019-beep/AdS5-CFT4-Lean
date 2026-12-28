import AdS5CFT4.Gauge.HotShearGeometry
/-! Actual nonzero-spatial-momentum tensor channel. The shear
polarization in the x,y plane varies along the third boundary
direction z. The determinant remains independent of the polarization,
but the genuine z-Christoffel terms must be retained. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum
open AdS5CFT4.Moduli.Black AdS5CFT4.Gauge.HotShear
open Ix
structure JetZ extends Jet where
  z1:ℝ
  zz2:ℝ
def uz (P:JetZ) (i:Fin 3):ℝ:=σ i*P.z1/2
def uzz (P:JetZ) (i:Fin 3):ℝ:=σ i*P.zz2/2
def zPerturb (P:JetZ) (a b c:Ix):ℝ:=
  match a,b,c with
  | x k,x i,x j => if k=2 ∧ i=j then 2*spaceG P.toJet i*uz P i else 0
  | _,_,_ => 0
def zMetric (P:JetZ) (a b c:Ix):ℝ:=dmetric P.toJet a b c+zPerturb P a b c
def zConnection (P:JetZ) (i j k:Ix):ℝ:=
  sum5 fun a=>inv P.toJet i a/2*(zMetric P j a k+zMetric P k a j-zMetric P a j k)
def zCorrection (P:JetZ):Ix→Ix→Ix→ℝ
  | x a,x i,x j =>
      if a=2 ∧ i=j then -spaceG P.toJet i/spaceG P.toJet 2*uz P i
      else if i=2 ∧ a=j then uz P a
      else if j=2 ∧ a=i then uz P a
      else 0
  | _,_,_=>0
def addedConnection (P:JetZ) (i j k:Ix):ℝ:=
  sum5 fun a=>inv P.toJet i a/2*(zPerturb P j a k+zPerturb P k a j-zPerturb P a j k)
theorem sum5_add (f g:Ix→ℝ):sum5 (fun x=>f x+g x)=sum5 f+sum5 g:=by
  unfold sum5;rw [Finset.sum_add_distrib];ring
theorem connection_split (P:JetZ) (i j k:Ix):
    zConnection P i j k=connection P.toJet i j k+addedConnection P i j k:=by
  unfold zConnection connection addedConnection zMetric
  rw [←sum5_add]
  congr 1;funext a;ring
/- Every added connection component is derived from the actual third
coordinate derivative of the diagonal metric. -/
set_option maxHeartbeats 500000 in
theorem z_connection (P:JetZ) (hL:0<P.L) (hr:0<P.r) (i j k:Ix):
    zConnection P i j k=symb P.toJet i j k+zCorrection P i j k:=by
  rw [connection_split,connection_expansion P.toJet hL hr i j k]
  congr 1
  have ng (l:Fin 3):spaceG P.toJet l≠0:=by unfold spaceG;positivity
  cases i with
  | v => cases j <;>cases k <;>
      simp [addedConnection,zPerturb,zCorrection,sum5,inv,inverse,Fin.sum_univ_three]
  | r => cases j <;>cases k <;>
      simp [addedConnection,zPerturb,zCorrection,sum5,inv,inverse,Fin.sum_univ_three]
  | x i =>
      cases j with
      | v => cases k <;>simp [addedConnection,zPerturb,zCorrection,sum5,inv,inverse,Fin.sum_univ_three]
      | r => cases k <;>simp [addedConnection,zPerturb,zCorrection,sum5,inv,inverse,Fin.sum_univ_three]
      | x j =>
        cases k with
        | v => simp [addedConnection,zPerturb,zCorrection,sum5,inv,inverse,Fin.sum_univ_three]
        | r => simp [addedConnection,zPerturb,zCorrection,sum5,inv,inverse,Fin.sum_univ_three]
        | x k =>
            fin_cases i <;>fin_cases j <;>fin_cases k <;>
              norm_num [addedConnection,zPerturb,zCorrection,sum5,inv,inverse,Fin.sum_univ_three,uz,σ] <;>
              field_simp [ng] <;>ring
#print axioms z_connection
end AdS5CFT4.Gauge.TensorMomentum
